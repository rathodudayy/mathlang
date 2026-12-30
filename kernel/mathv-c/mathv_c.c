/*
 * mathv_c.c — MathLang Layer 0 Frozen Verification Kernel (Pure C11)
 * Zero external deps, zero malloc, zero file I/O, zero recursion.
 * Arena-backed hash-consing + iterative memoized substitution + linear gas.
 */
#include "../include/mathv_abi.h"
#include "mathv_sha256.h"
#include <string.h>

#define ID_NONE UINT32_MAX
#define OP_DECL_DUMMY   0x01u
#define OP_PUSH_VAR     0x02u
#define OP_PUSH_TERM    0x03u
#define OP_STORE_EXPR   0x04u
#define OP_LOAD_EXPR    0x05u
#define OP_PUSH_HYP     0x06u
#define OP_STORE_PROOF  0x07u
#define OP_LOAD_PROOF   0x08u
#define OP_APPLY_AXIOM  0x09u
#define OP_APPLY_THM    0x0Au
#define OP_CAST_CONV    0x0Bu
#define OP_CONV_REFL    0x0Cu
#define OP_CONV_SYM     0x0Du
#define OP_CONV_TRANS   0x0Eu
#define OP_CONV_CONG    0x0Fu
#define OP_CONV_UNFOLD  0x10u
#define OP_END_PROOF    0x11u

#define DECL_SORT       1u
#define DECL_PRIM_TERM  2u
#define DECL_DEF        3u
#define DECL_AXIOM      4u
#define DECL_IMPORT_THM 5u
#define DECL_TARGET_THM 6u

typedef struct { uint8_t flags; uint8_t hash[32]; } SortRec;
typedef struct { uint8_t is_bound; uint16_t sort_idx; int8_t slot; uint64_t dep_mask; } BinderRec;
typedef struct {
    uint8_t kind, hash[32]; uint16_t ret_sort; uint64_t ret_deps;
    uint32_t binder_off, binder_count, dummy_off, dummy_count, body_node;
} TermRec;
typedef struct {
    uint8_t kind, hash[32];
    uint32_t binder_off, binder_count, hyp_off, hyp_count, concl_node;
    uint32_t bound_count;
} StmtRec;
typedef struct {
    uint16_t sort_idx; uint8_t is_var; uint32_t id;
    uint64_t deps; uint32_t arg_off, arg_count;
} NodeRec;
typedef struct { uint32_t lhs, rhs; } ConvItem;
typedef struct { uint32_t id; uint8_t used; } HeapSlot;
typedef struct { uint32_t node, stage; } SubFrame;
typedef struct {
    uint8_t kind; uint32_t term_idx, arg_count, filled, args_off;
} ParseFrame;
typedef struct { uint32_t node, stage; } HashFrame;

typedef struct {
    const uint8_t *spec, *mpb;
    size_t spec_len, mpb_len;
    const VerifyLimits *lim;
    VerifyReceipt *rc;
    uint8_t *arena;
    size_t arena_cap, arena_pos;
    uint64_t gas;

    const uint8_t *dep_hashes, *axiom_hashes;
    uint32_t dep_count, axiom_count;
    uint8_t *dep_used, *axiom_used;

    SortRec   *sorts;      uint32_t sort_cap, sort_len;
    BinderRec *binders;    uint32_t binder_cap, binder_len;
    uint16_t  *dummies;    uint32_t dummy_cap, dummy_len;
    TermRec   *terms;      uint32_t term_cap, term_len;
    StmtRec   *stmts;      uint32_t stmt_cap, stmt_len;
    uint32_t  *stmt_hyps;  uint32_t shyp_cap, shyp_len;
    NodeRec   *snodes;     uint32_t snode_cap, snode_len;
    uint32_t  *sargs;      uint32_t sarg_cap, sarg_len;
    uint32_t   target_idx; uint8_t has_target;

    /* Arena hash-consed runtime proof Expr table */
    NodeRec   *pnodes;     uint32_t pnode_cap, pnode_len;
    uint32_t  *pargs;      uint32_t parg_cap, parg_len;
    uint32_t  *buckets;    uint32_t bucket_mask; /* bucket_count = mask+1 pow2 */

    /* Proof context */
    BinderRec *locals;     uint32_t local_cap, local_len, local_bound;
    uint32_t  *target_hyps; uint32_t target_concl;
    uint32_t  *expr_stk;   uint32_t expr_sp;
    uint32_t  *proof_stk;  uint32_t proof_sp;
    ConvItem  *conv_stk;   uint32_t conv_sp;
    HeapSlot  *expr_heap;  uint32_t eheap_cap, eheap_len;
    HeapSlot  *proof_heap; uint32_t pheap_cap, pheap_len;
    uint32_t  *memo;       uint32_t *memo_touched;
    SubFrame  *sub_ws;
    uint32_t  *tmp_args;
} Ctx;

static mathv_error_t fail(Ctx *c, mathv_error_t code, uint64_t off) {
    c->rc->verdict = MATHV_VERDICT_REJECT;
    c->rc->error_code = code;
    c->rc->error_offset = off;
    c->rc->step_gas_used = c->gas;
    return code;
}

static mathv_error_t charge(Ctx *c, uint64_t amt, uint64_t off) {
    if (amt > c->lim->max_steps - c->gas) return fail(c, MATHV_ERR_LIMIT_STEPS, off);
    c->gas += amt;
    return MATHV_OK;
}

static void *arena_alloc(Ctx *c, size_t count, size_t elem_size, uint64_t off) {
    if (count == 0) return c->arena + c->arena_pos;
    if (elem_size != 0 && count > SIZE_MAX / elem_size) { fail(c, MATHV_ERR_LIMIT_ARENA, off); return NULL; }
    size_t bytes = count * elem_size;
    size_t aligned = (c->arena_pos + 7u) & ~(size_t)7u;
    if (aligned < c->arena_pos || aligned > c->arena_cap || bytes > c->arena_cap - aligned) {
        fail(c, MATHV_ERR_LIMIT_ARENA, off);
        return NULL;
    }
    void *ptr = c->arena + aligned;
    memset(ptr, 0, bytes);
    c->arena_pos = aligned + bytes;
    return ptr;
}

static uint16_t rd_u16le(const uint8_t *p) {
    return (uint16_t)p[0] | ((uint16_t)p[1] << 8);
}
static uint32_t rd_u32le(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static uint64_t rd_u64le(const uint8_t *p) {
    return (uint64_t)rd_u32le(p) | ((uint64_t)rd_u32le(p + 4) << 32);
}
static void wr_u32le(uint8_t b[4], uint32_t v) {
    b[0]=(uint8_t)v; b[1]=(uint8_t)(v>>8); b[2]=(uint8_t)(v>>16); b[3]=(uint8_t)(v>>24);
}
static void wr_u64le(uint8_t b[8], uint64_t v) {
    wr_u32le(b, (uint32_t)v); wr_u32le(b + 4, (uint32_t)(v >> 32));
}

static mathv_error_t rd_uvar(Ctx *c, const uint8_t *buf, size_t len, size_t *pos, uint64_t *out) {
    uint64_t val = 0; uint32_t shift = 0; size_t start = *pos;
    for (int i = 0; i < 10; i++) {
        if (*pos >= len) return fail(c, MATHV_ERR_TRUNCATED, (uint64_t)*pos);
        uint8_t b = buf[(*pos)++];
        if (i == 9 && b > 0x01u) return fail(c, MATHV_ERR_NON_CANONICAL_VARINT, (uint64_t)start);
        if (i > 0 && b == 0x00u) return fail(c, MATHV_ERR_NON_CANONICAL_VARINT, (uint64_t)start);
        val |= ((uint64_t)(b & 0x7Fu)) << shift;
        if ((b & 0x80u) == 0u) { *out = val; return MATHV_OK; }
        shift += 7u;
    }
    return fail(c, MATHV_ERR_NON_CANONICAL_VARINT, (uint64_t)start);
}

static int valid_utf8_nonul(const uint8_t *s, size_t n) {
    size_t i = 0;
    while (i < n) {
        uint8_t b0 = s[i];
        if (b0 == 0) return 0;
        if (b0 < 0x80u) { i++; continue; }
        if (b0 >= 0xC2u && b0 <= 0xDFu) {
            if (i + 1 >= n || (s[i+1] & 0xC0u) != 0x80u) return 0;
            i += 2;
        } else if (b0 >= 0xE0u && b0 <= 0xEFu) {
            if (i + 2 >= n) return 0;
            uint8_t b1 = s[i+1], b2 = s[i+2];
            if ((b1 & 0xC0u) != 0x80u || (b2 & 0xC0u) != 0x80u) return 0;
            if (b0 == 0xE0u && b1 < 0xA0u) return 0;
            if (b0 == 0xEDu && b1 >= 0xA0u) return 0;
            i += 3;
        } else if (b0 >= 0xF0u && b0 <= 0xF4u) {
            if (i + 3 >= n) return 0;
            uint8_t b1 = s[i+1], b2 = s[i+2], b3 = s[i+3];
            if ((b1 & 0xC0u) != 0x80u || (b2 & 0xC0u) != 0x80u || (b3 & 0xC0u) != 0x80u) return 0;
            if (b0 == 0xF0u && b1 < 0x90u) return 0;
            if (b0 == 0xF4u && b1 >= 0x90u) return 0;
            i += 4;
        } else return 0;
    }
    return 1;
}

static int find_sorted_hash(const uint8_t *table, uint32_t count, const uint8_t h[32]) {
    uint32_t lo = 0, hi = count;
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo) / 2u;
        int cmp = memcmp(table + (size_t)mid * 32u, h, 32u);
        if (cmp == 0) return (int)mid;
        if (cmp < 0) lo = mid + 1u; else hi = mid;
    }
    return -1;
}

static mathv_error_t check_sorted_hashes(Ctx *c, const uint8_t *buf, size_t len, size_t *pos,
                                         const uint8_t **out_ptr, uint32_t *out_cnt) {
    uint64_t cnt = 0;
    size_t cnt_off = *pos;
    if (rd_uvar(c, buf, len, pos, &cnt) != MATHV_OK) return c->rc->error_code;
    if (cnt > (len - *pos) / 32u) return fail(c, MATHV_ERR_TRUNCATED, (uint64_t)cnt_off);
    if (cnt > UINT32_MAX) return fail(c, MATHV_ERR_LIMIT_ARENA, (uint64_t)cnt_off);
    const uint8_t *base = buf + *pos;
    for (uint32_t i = 0; i < (uint32_t)cnt; i++) {
        if (charge(c, 1u, (uint64_t)(*pos + (size_t)i * 32u)) != MATHV_OK) return c->rc->error_code;
        if (i > 0) {
            int cmp = memcmp(base + (size_t)(i - 1u) * 32u, base + (size_t)i * 32u, 32u);
            if (cmp == 0) return fail(c, MATHV_ERR_DUPLICATE_HASH, (uint64_t)(*pos + (size_t)i * 32u));
            if (cmp > 0)  return fail(c, MATHV_ERR_UNSORTED_TABLE, (uint64_t)(*pos + (size_t)i * 32u));
        }
    }
    *pos += (size_t)cnt * 32u;
    *out_ptr = base;
    *out_cnt = (uint32_t)cnt;
    return MATHV_OK;
}

static void sha_tag(MathvSha256 *s, const char tag[4]) {
    static const uint8_t pfx[9] = {'M','A','T','H','L','A','N','G',1};
    mathv_sha256_update(s, pfx, 9);
    mathv_sha256_update(s, (const uint8_t *)tag, 4);
}
static void sha_u32(MathvSha256 *s, uint32_t v) { uint8_t b[4]; wr_u32le(b, v); mathv_sha256_update(s, b, 4); }
static void sha_u64(MathvSha256 *s, uint64_t v) { uint8_t b[8]; wr_u64le(b, v); mathv_sha256_update(s, b, 8); }
static void sha_lp(MathvSha256 *s, const uint8_t *p, uint32_t n) { sha_u32(s, n); mathv_sha256_update(s, p, n); }

static void sha_binders(Ctx *c, MathvSha256 *s, uint32_t off, uint32_t cnt) {
    sha_u32(s, cnt);
    for (uint32_t i = 0; i < cnt; i++) {
        const BinderRec *b = &c->binders[off + i];
        mathv_sha256_update(s, &b->is_bound, 1);
        mathv_sha256_update(s, c->sorts[b->sort_idx].hash, 32);
        sha_u64(s, b->dep_mask);
    }
}

static mathv_error_t sha_spec_expr(Ctx *c, MathvSha256 *s, uint32_t root, HashFrame *ws, uint64_t off) {
    uint32_t sp = 0;
    if (c->lim->max_stack_depth == 0) return fail(c, MATHV_ERR_LIMIT_STACK, off);
    ws[sp++] = (HashFrame){ root, 0 };
    while (sp > 0) {
        HashFrame f = ws[--sp];
        const NodeRec *nd = &c->snodes[f.node];
        if (nd->is_var) {
            uint8_t k = 0; mathv_sha256_update(s, &k, 1); sha_u32(s, nd->id);
        } else {
            uint8_t k = 1; mathv_sha256_update(s, &k, 1);
            mathv_sha256_update(s, c->terms[nd->id].hash, 32);
            sha_u32(s, nd->arg_count);
            for (uint32_t i = nd->arg_count; i > 0; i--) {
                if (sp >= c->lim->max_stack_depth) return fail(c, MATHV_ERR_LIMIT_STACK, off);
                ws[sp++] = (HashFrame){ c->sargs[nd->arg_off + i - 1u], 0 };
            }
        }
    }
    return MATHV_OK;
}

static uint64_t expand_dep_mask(uint64_t mask, const uint8_t slot_map[64]) {
    uint64_t out = 0;
    for (uint32_t s = 0; s < 64u; s++) {
        if ((mask >> s) & 1ULL) out |= (1ULL << slot_map[s]);
    }
    return out;
}

static mathv_error_t check_app_sig(Ctx *c, const TermRec *t, const NodeRec *nodes,
                                   const uint32_t *arg_ids, uint32_t argc,
                                   const BinderRec *locals, uint32_t local_len,
                                   uint64_t *out_deps, uint64_t off) {
    if (argc != t->binder_count) return fail(c, MATHV_ERR_BAD_TERM_REF, off);
    uint8_t slot_map[64]; memset(slot_map, 0, sizeof(slot_map));
    uint64_t used_bound = 0;
    for (uint32_t i = 0; i < argc; i++) {
        const BinderRec *p = &c->binders[t->binder_off + i];
        const NodeRec *a = &nodes[arg_ids[i]];
        if (a->sort_idx != p->sort_idx) return fail(c, MATHV_ERR_SORT_MISMATCH, off);
        if (p->is_bound) {
            if (!a->is_var || a->id >= local_len || !locals[a->id].is_bound)
                return fail(c, MATHV_ERR_BOUND_ARG_NOT_VAR, off);
            uint8_t ls = (uint8_t)locals[a->id].slot;
            if ((used_bound >> ls) & 1ULL) return fail(c, MATHV_ERR_BOUND_VAR_COLLISION, off);
            used_bound |= (1ULL << ls);
            slot_map[(uint8_t)p->slot] = ls;
        }
    }
    uint64_t res_deps = expand_dep_mask(t->ret_deps, slot_map);
    for (uint32_t i = 0; i < argc; i++) {
        const BinderRec *p = &c->binders[t->binder_off + i];
        if (!p->is_bound) {
            uint64_t allowed = expand_dep_mask(p->dep_mask, slot_map);
            uint64_t forbidden = used_bound & ~allowed;
            uint64_t ad = nodes[arg_ids[i]].deps;
            if ((ad & forbidden) != 0ULL) return fail(c, MATHV_ERR_DEP_DISJOINT_FAIL, off);
            res_deps |= (ad & ~allowed);
        }
    }
    *out_deps = res_deps;
    return MATHV_OK;
}

static uint64_t fnv_mix(uint64_t h, uint64_t v) {
    h ^= v; h *= 1099511628211ULL; return h;
}

static mathv_error_t p_intern_var(Ctx *c, uint32_t var_idx, uint32_t *out_id, uint64_t off) {
    if (var_idx >= c->local_len) return fail(c, MATHV_ERR_BAD_VAR_REF, off);
    const BinderRec *lv = &c->locals[var_idx];
    uint64_t deps = lv->is_bound ? (1ULL << (uint8_t)lv->slot) : lv->dep_mask;
    uint64_t h = 14695981039346656037ULL;
    h = fnv_mix(h, 1u); h = fnv_mix(h, lv->sort_idx); h = fnv_mix(h, var_idx); h = fnv_mix(h, deps);
    uint32_t idx = (uint32_t)h & c->bucket_mask;
    while (c->buckets[idx] != ID_NONE) {
        uint32_t id = c->buckets[idx];
        const NodeRec *nd = &c->pnodes[id];
        if (nd->is_var && nd->id == var_idx && nd->sort_idx == lv->sort_idx && nd->deps == deps) {
            *out_id = id; return MATHV_OK;
        }
        idx = (idx + 1u) & c->bucket_mask;
    }
    if (c->pnode_len >= c->pnode_cap) return fail(c, MATHV_ERR_LIMIT_ARENA, off);
    uint32_t id = c->pnode_len++;
    c->pnodes[id] = (NodeRec){ lv->sort_idx, 1u, var_idx, deps, 0, 0 };
    c->buckets[idx] = id;
    *out_id = id;
    return MATHV_OK;
}

static mathv_error_t p_intern_app(Ctx *c, uint32_t term_idx, const uint32_t *args, uint32_t argc,
                                  uint32_t *out_id, uint64_t off) {
    if (term_idx >= c->term_len) return fail(c, MATHV_ERR_BAD_TERM_REF, off);
    const TermRec *t = &c->terms[term_idx];
    uint64_t deps = 0;
    if (check_app_sig(c, t, c->pnodes, args, argc, c->locals, c->local_len, &deps, off) != MATHV_OK)
        return c->rc->error_code;
    uint64_t h = 14695981039346656037ULL;
    h = fnv_mix(h, 2u); h = fnv_mix(h, t->ret_sort); h = fnv_mix(h, term_idx);
    h = fnv_mix(h, deps); h = fnv_mix(h, argc);
    for (uint32_t i = 0; i < argc; i++) h = fnv_mix(h, args[i]);
    uint32_t idx = (uint32_t)h & c->bucket_mask;
    while (c->buckets[idx] != ID_NONE) {
        uint32_t id = c->buckets[idx];
        const NodeRec *nd = &c->pnodes[id];
        if (!nd->is_var && nd->id == term_idx && nd->sort_idx == t->ret_sort &&
            nd->deps == deps && nd->arg_count == argc) {
            int eq = 1;
            for (uint32_t i = 0; i < argc; i++) if (c->pargs[nd->arg_off + i] != args[i]) { eq = 0; break; }
            if (eq) { *out_id = id; return MATHV_OK; }
        }
        idx = (idx + 1u) & c->bucket_mask;
    }
    if (c->pnode_len >= c->pnode_cap || argc > c->parg_cap - c->parg_len)
        return fail(c, MATHV_ERR_LIMIT_ARENA, off);
    uint32_t aoff = c->parg_len;
    for (uint32_t i = 0; i < argc; i++) c->pargs[c->parg_len++] = args[i];
    uint32_t id = c->pnode_len++;
    c->pnodes[id] = (NodeRec){ t->ret_sort, 0u, term_idx, deps, aoff, argc };
    c->buckets[idx] = id;
    *out_id = id;
    return MATHV_OK;
}

static mathv_error_t subst_spec(Ctx *c, uint32_t root, const uint32_t *sub, uint32_t sub_cnt,
                                uint32_t *touched_len, uint32_t *out_id, uint64_t off) {
    if (c->memo[root] != ID_NONE) {
        if (charge(c, 1u, off) != MATHV_OK) return c->rc->error_code;
        *out_id = c->memo[root]; return MATHV_OK;
    }
    uint32_t sp = 0;
    if (c->lim->max_stack_depth == 0) return fail(c, MATHV_ERR_LIMIT_STACK, off);
    c->sub_ws[sp++] = (SubFrame){ root, 0 };
    while (sp > 0) {
        SubFrame f = c->sub_ws[--sp];
        const NodeRec *nd = &c->snodes[f.node];
        if (f.stage == 0) {
            if (c->memo[f.node] != ID_NONE) {
                if (charge(c, 1u, off) != MATHV_OK) return c->rc->error_code;
                continue;
            }
            if (nd->is_var) {
                if (charge(c, 1u, off) != MATHV_OK) return c->rc->error_code;
                if (nd->id >= sub_cnt) return fail(c, MATHV_ERR_BAD_VAR_REF, off);
                c->memo[f.node] = sub[nd->id];
                c->memo_touched[(*touched_len)++] = f.node;
            } else {
                if (sp >= c->lim->max_stack_depth) return fail(c, MATHV_ERR_LIMIT_STACK, off);
                c->sub_ws[sp++] = (SubFrame){ f.node, 1 };
                for (uint32_t i = nd->arg_count; i > 0; i--) {
                    uint32_t ch = c->sargs[nd->arg_off + i - 1u];
                    if (c->memo[ch] != ID_NONE) {
                        if (charge(c, 1u, off) != MATHV_OK) return c->rc->error_code;
                    } else {
                        if (sp >= c->lim->max_stack_depth) return fail(c, MATHV_ERR_LIMIT_STACK, off);
                        c->sub_ws[sp++] = (SubFrame){ ch, 0 };
                    }
                }
            }
        } else {
            if (charge(c, 1u + (uint64_t)nd->arg_count, off) != MATHV_OK) return c->rc->error_code;
            if (nd->arg_count > c->lim->max_stack_depth) return fail(c, MATHV_ERR_LIMIT_STACK, off);
            for (uint32_t i = 0; i < nd->arg_count; i++) {
                uint32_t ch = c->sargs[nd->arg_off + i];
                c->tmp_args[i] = c->memo[ch];
            }
            uint32_t res = 0;
            if (p_intern_app(c, nd->id, c->tmp_args, nd->arg_count, &res, off) != MATHV_OK)
                return c->rc->error_code;
            c->memo[f.node] = res;
            c->memo_touched[(*touched_len)++] = f.node;
        }
    }
    *out_id = c->memo[root];
    return MATHV_OK;
}

static void clear_memo(Ctx *c, uint32_t touched_len) {
    for (uint32_t i = 0; i < touched_len; i++) c->memo[c->memo_touched[i]] = ID_NONE;
}

static mathv_error_t parse_binders(Ctx *c, size_t *pos, uint32_t *out_off, uint32_t *out_cnt,
                                   uint32_t *out_bcnt, uint64_t *out_bmask) {
    uint64_t cnt = 0;
    size_t cnt_off = *pos;
    if (rd_uvar(c, c->spec, c->spec_len, pos, &cnt) != MATHV_OK) return c->rc->error_code;
    if (cnt > (c->spec_len - *pos) / 10u) return fail(c, MATHV_ERR_TRUNCATED, (uint64_t)cnt_off);
    if (cnt > c->binder_cap - c->binder_len) return fail(c, MATHV_ERR_LIMIT_ARENA, (uint64_t)cnt_off);
    uint32_t off = c->binder_len, bcnt = 0; uint64_t bmask = 0;
    for (uint64_t i = 0; i < cnt; i++) {
        size_t boff = *pos;
        if (*pos >= c->spec_len) return fail(c, MATHV_ERR_TRUNCATED, (uint64_t)boff);
        uint8_t is_b = c->spec[(*pos)++];
        if (is_b > 1u) return fail(c, MATHV_ERR_NON_CANONICAL_BOOL, (uint64_t)boff);
        uint64_t sidx = 0; size_t soff = *pos;
        if (rd_uvar(c, c->spec, c->spec_len, pos, &sidx) != MATHV_OK) return c->rc->error_code;
        if (sidx >= c->sort_len) return fail(c, MATHV_ERR_BAD_SORT_REF, (uint64_t)soff);
        if (c->spec_len - *pos < 8u) return fail(c, MATHV_ERR_TRUNCATED, (uint64_t)*pos);
        uint64_t dmask = rd_u64le(c->spec + *pos); *pos += 8u;
        int8_t slot = -1;
        if (is_b) {
            if (c->sorts[sidx].flags & MATHV_SORT_STRICT) return fail(c, MATHV_ERR_STRICT_SORT_BOUND, (uint64_t)soff);
            if (dmask != 0ULL) return fail(c, MATHV_ERR_BAD_DEP_MASK, (uint64_t)(*pos - 8u));
            if (bcnt >= MATHV_MAX_BOUND_VARS) return fail(c, MATHV_ERR_TOO_MANY_BOUND_VARS, (uint64_t)boff);
            slot = (int8_t)bcnt;
            bmask |= (1ULL << bcnt);
            bcnt++;
        } else {
            if ((dmask & ~bmask) != 0ULL) return fail(c, MATHV_ERR_BAD_DEP_MASK, (uint64_t)(*pos - 8u));
        }
        c->binders[c->binder_len++] = (BinderRec){ is_b, (uint16_t)sidx, slot, dmask };
    }
    *out_off = off; *out_cnt = (uint32_t)cnt; *out_bcnt = bcnt; *out_bmask = bmask;
    return MATHV_OK;
}

static mathv_error_t parse_expr(Ctx *c, size_t *pos, const BinderRec *bnds, uint32_t bcnt,
                                ParseFrame *ws, uint32_t *out_node) {
    uint32_t sp = 0;
    uint32_t root_res = ID_NONE;
    do {
        if (sp > 0 && ws[sp - 1u].filled == ws[sp - 1u].arg_count) {
            ParseFrame f = ws[--sp];
            const TermRec *t = &c->terms[f.term_idx];
            uint64_t deps = 0;
            if (check_app_sig(c, t, c->snodes, c->sargs + f.args_off, f.arg_count,
                              bnds, bcnt, &deps, (uint64_t)*pos) != MATHV_OK)
                return c->rc->error_code;
            if (c->snode_len >= c->snode_cap) return fail(c, MATHV_ERR_LIMIT_ARENA, (uint64_t)*pos);
            uint32_t id = c->snode_len++;
            c->snodes[id] = (NodeRec){ t->ret_sort, 0u, f.term_idx, deps, f.args_off, f.arg_count };
            if (sp == 0) root_res = id;
            else c->sargs[ws[sp - 1u].args_off + ws[sp - 1u].filled++] = id;
            continue;
        }
        size_t eoff = *pos;
        if (*pos >= c->spec_len) return fail(c, MATHV_ERR_TRUNCATED, (uint64_t)eoff);
        uint8_t tag = c->spec[(*pos)++];
        if (charge(c, 1u, (uint64_t)eoff) != MATHV_OK) return c->rc->error_code;
        if (tag == 0x00u) {
            uint64_t vidx = 0; size_t voff = *pos;
            if (rd_uvar(c, c->spec, c->spec_len, pos, &vidx) != MATHV_OK) return c->rc->error_code;
            if (vidx >= bcnt) return fail(c, MATHV_ERR_BAD_VAR_REF, (uint64_t)voff);
            const BinderRec *b = &bnds[vidx];
            uint64_t deps = b->is_bound ? (1ULL << (uint8_t)b->slot) : b->dep_mask;
            if (c->snode_len >= c->snode_cap) return fail(c, MATHV_ERR_LIMIT_ARENA, (uint64_t)voff);
            uint32_t id = c->snode_len++;
            c->snodes[id] = (NodeRec){ b->sort_idx, 1u, (uint32_t)vidx, deps, 0, 0 };
            if (sp == 0) root_res = id;
            else c->sargs[ws[sp - 1u].args_off + ws[sp - 1u].filled++] = id;
        } else if (tag == 0x01u) {
            uint64_t tidx = 0, argc = 0; size_t toff = *pos;
            if (rd_uvar(c, c->spec, c->spec_len, pos, &tidx) != MATHV_OK) return c->rc->error_code;
            if (tidx >= c->term_len) return fail(c, MATHV_ERR_BAD_TERM_REF, (uint64_t)toff);
            size_t aoff_pos = *pos;
            if (rd_uvar(c, c->spec, c->spec_len, pos, &argc) != MATHV_OK) return c->rc->error_code;
            if (argc != c->terms[tidx].binder_count) return fail(c, MATHV_ERR_BAD_TERM_REF, (uint64_t)aoff_pos);
            if (argc > (c->spec_len - *pos) / 2u) return fail(c, MATHV_ERR_TRUNCATED, (uint64_t)aoff_pos);
            if (argc > c->sarg_cap - c->sarg_len) return fail(c, MATHV_ERR_LIMIT_ARENA, (uint64_t)aoff_pos);
            if (sp >= c->lim->max_stack_depth) return fail(c, MATHV_ERR_LIMIT_STACK, (uint64_t)eoff);
            uint32_t aoff = c->sarg_len;
            c->sarg_len += (uint32_t)argc;
            ws[sp++] = (ParseFrame){ 1u, (uint32_t)tidx, (uint32_t)argc, 0u, aoff };
        } else {
            return fail(c, MATHV_ERR_BAD_TERM_KIND, (uint64_t)eoff);
        }
    } while (sp > 0);
    *out_node = root_res;
    return MATHV_OK;
}

static mathv_error_t parse_spec(Ctx *c, ParseFrame *pws, HashFrame *hws) {
    const uint8_t *b = c->spec; size_t n = c->spec_len;
    if (n < MATHV_MSP_HEADER_LEN) return fail(c, MATHV_ERR_TRUNCATED, (uint64_t)n);
    if (memcmp(b, "MSP1", 4) != 0) return fail(c, MATHV_ERR_BAD_MAGIC, 0);
    if (rd_u16le(b + 4) != MATHV_ABI_VERSION) return fail(c, MATHV_ERR_BAD_ABI_VERSION, 4);
    if (rd_u16le(b + 6) != 0u) return fail(c, MATHV_ERR_NONZERO_FLAGS, 6);
    uint32_t tlen = rd_u32le(b + 8);
    if (tlen < MATHV_MSP_HEADER_LEN || (size_t)tlen > n) return fail(c, MATHV_ERR_BAD_TOTAL_LEN, 8);
    if ((size_t)tlen < n) return fail(c, MATHV_ERR_TRAILING_BYTES, (uint64_t)tlen);

    size_t pos = MATHV_MSP_HEADER_LEN;
    uint64_t decl_cnt = 0; size_t dcnt_off = pos;
    if (rd_uvar(c, b, n, &pos, &decl_cnt) != MATHV_OK) return c->rc->error_code;
    if (decl_cnt == 0) return fail(c, MATHV_ERR_TARGET_NOT_FOUND, (uint64_t)dcnt_off);

    for (uint64_t di = 0; di < decl_cnt; di++) {
        if (c->has_target) return fail(c, MATHV_ERR_BAD_DECL_ORDER, (uint64_t)pos);
        size_t doff = pos;
        if (pos >= n) return fail(c, MATHV_ERR_TRUNCATED, (uint64_t)doff);
        uint8_t kind = b[pos++];
        if (charge(c, 1u, (uint64_t)doff) != MATHV_OK) return c->rc->error_code;

        if (kind == DECL_SORT) {
            if (c->sort_len >= MATHV_MAX_SORTS) return fail(c, MATHV_ERR_TOO_MANY_SORTS, (uint64_t)doff);
            if (pos >= n) return fail(c, MATHV_ERR_TRUNCATED, (uint64_t)pos);
            uint8_t fl = b[pos++];
            if (fl & ~MATHV_SORT_VALID_MASK) return fail(c, MATHV_ERR_BAD_SORT_FLAGS, (uint64_t)(pos - 1u));
            uint64_t idlen = 0; size_t loff = pos;
            if (rd_uvar(c, b, n, &pos, &idlen) != MATHV_OK) return c->rc->error_code;
            if (idlen > n - pos) return fail(c, MATHV_ERR_TRUNCATED, (uint64_t)loff);
            if (!valid_utf8_nonul(b + pos, (size_t)idlen)) return fail(c, MATHV_ERR_BAD_UTF8, (uint64_t)pos);
            MathvSha256 sh; mathv_sha256_init(&sh); sha_tag(&sh, "SORT");
            mathv_sha256_update(&sh, &fl, 1); sha_lp(&sh, b + pos, (uint32_t)idlen);
            SortRec *sr = &c->sorts[c->sort_len++]; sr->flags = fl; mathv_sha256_final(&sh, sr->hash);
            pos += (size_t)idlen;
        } else if (kind == DECL_PRIM_TERM || kind == DECL_DEF) {
            if (c->term_len >= c->term_cap) return fail(c, MATHV_ERR_LIMIT_ARENA, (uint64_t)doff);
            uint64_t rsort = 0; size_t rsoff = pos;
            if (rd_uvar(c, b, n, &pos, &rsort) != MATHV_OK) return c->rc->error_code;
            if (rsort >= c->sort_len) return fail(c, MATHV_ERR_BAD_SORT_REF, (uint64_t)rsoff);
            if (n - pos < 8u) return fail(c, MATHV_ERR_TRUNCATED, (uint64_t)pos);
            size_t rdoff = pos; uint64_t rdeps = rd_u64le(b + pos); pos += 8u;
            uint32_t boff = 0, bcnt = 0, bvars = 0; uint64_t bmask = 0;
            if (parse_binders(c, &pos, &boff, &bcnt, &bvars, &bmask) != MATHV_OK) return c->rc->error_code;
            if ((rdeps & ~bmask) != 0ULL) return fail(c, MATHV_ERR_BAD_DEP_MASK, (uint64_t)rdoff);
            if (c->sorts[rsort].flags & MATHV_SORT_PURE) {
                if (bvars != 0u) return fail(c, MATHV_ERR_PURE_SORT_BINDER, (uint64_t)doff);
                for (uint32_t k = 0; k < bcnt; k++)
                    if (c->binders[boff + k].dep_mask != 0ULL) return fail(c, MATHV_ERR_PURE_SORT_BINDER, (uint64_t)doff);
            }
            TermRec *tr = &c->terms[c->term_len];
            memset(tr, 0, sizeof(*tr));
            tr->kind = (kind == DECL_DEF) ? 1u : 0u;
            tr->ret_sort = (uint16_t)rsort; tr->ret_deps = rdeps;
            tr->binder_off = boff; tr->binder_count = bcnt;
            if (kind == DECL_PRIM_TERM) {
                uint64_t tlen2 = 0; size_t loff = pos;
                if (rd_uvar(c, b, n, &pos, &tlen2) != MATHV_OK) return c->rc->error_code;
                if (tlen2 > n - pos) return fail(c, MATHV_ERR_TRUNCATED, (uint64_t)loff);
                if (!valid_utf8_nonul(b + pos, (size_t)tlen2)) return fail(c, MATHV_ERR_BAD_UTF8, (uint64_t)pos);
                MathvSha256 sh; mathv_sha256_init(&sh); sha_tag(&sh, "TERM");
                mathv_sha256_update(&sh, c->sorts[rsort].hash, 32); sha_u64(&sh, rdeps);
                sha_binders(c, &sh, boff, bcnt); sha_lp(&sh, b + pos, (uint32_t)tlen2);
                mathv_sha256_final(&sh, tr->hash);
                pos += (size_t)tlen2;
            } else {
                uint64_t dcnt = 0; size_t dcoff = pos;
                if (rd_uvar(c, b, n, &pos, &dcnt) != MATHV_OK) return c->rc->error_code;
                if (dcnt > n - pos) return fail(c, MATHV_ERR_TRUNCATED, (uint64_t)dcoff);
                if (dcnt > c->dummy_cap - c->dummy_len || dcnt > c->binder_cap - c->binder_len)
                    return fail(c, MATHV_ERR_LIMIT_ARENA, (uint64_t)dcoff);
                if (bvars + dcnt > MATHV_MAX_BOUND_VARS)
                    return fail(c, MATHV_ERR_TOO_MANY_BOUND_VARS, (uint64_t)dcoff);
                tr->dummy_off = c->dummy_len; tr->dummy_count = (uint32_t)dcnt;
                uint32_t saved_blen = c->binder_len;
                uint64_t dmask = 0; uint32_t cur_slot = bvars;
                for (uint64_t j = 0; j < dcnt; j++) {
                    uint64_t ds = 0; size_t dsoff = pos;
                    if (rd_uvar(c, b, n, &pos, &ds) != MATHV_OK) return c->rc->error_code;
                    if (ds >= c->sort_len) return fail(c, MATHV_ERR_BAD_SORT_REF, (uint64_t)dsoff);
                    if (c->sorts[ds].flags & (MATHV_SORT_STRICT | MATHV_SORT_FREE))
                        return fail(c, MATHV_ERR_DEF_BAD_DUMMY, (uint64_t)dsoff);
                    c->dummies[c->dummy_len++] = (uint16_t)ds;
                    c->binders[c->binder_len++] = (BinderRec){ 1u, (uint16_t)ds, (int8_t)cur_slot, 0ULL };
                    dmask |= (1ULL << cur_slot); cur_slot++;
                }
                uint32_t body = 0; size_t body_off = pos;
                if (parse_expr(c, &pos, c->binders + boff, bcnt + (uint32_t)dcnt, pws, &body) != MATHV_OK)
                    return c->rc->error_code;
                c->binder_len = saved_blen; /* dummies are local to body */
                if (c->snodes[body].sort_idx != rsort) return fail(c, MATHV_ERR_SORT_MISMATCH, (uint64_t)body_off);
                if ((c->snodes[body].deps & dmask) != 0ULL) return fail(c, MATHV_ERR_DEF_BAD_DUMMY, (uint64_t)body_off);
                if ((c->snodes[body].deps & ~rdeps) != 0ULL) return fail(c, MATHV_ERR_BAD_DEP_MASK, (uint64_t)body_off);
                tr->body_node = body;
                MathvSha256 sh; mathv_sha256_init(&sh); sha_tag(&sh, "DEFF");
                mathv_sha256_update(&sh, c->sorts[rsort].hash, 32); sha_u64(&sh, rdeps);
                sha_binders(c, &sh, boff, bcnt);
                sha_u32(&sh, (uint32_t)dcnt);
                for (uint32_t j = 0; j < (uint32_t)dcnt; j++)
                    mathv_sha256_update(&sh, c->sorts[c->dummies[tr->dummy_off + j]].hash, 32);
                if (sha_spec_expr(c, &sh, body, hws, (uint64_t)body_off) != MATHV_OK) return c->rc->error_code;
                mathv_sha256_final(&sh, tr->hash);
            }
            c->term_len++;
        } else if (kind == DECL_AXIOM || kind == DECL_IMPORT_THM || kind == DECL_TARGET_THM) {
            if (c->stmt_len >= c->stmt_cap) return fail(c, MATHV_ERR_LIMIT_ARENA, (uint64_t)doff);
            uint32_t boff = 0, bcnt = 0, bvars = 0; uint64_t bmask = 0;
            if (parse_binders(c, &pos, &boff, &bcnt, &bvars, &bmask) != MATHV_OK) return c->rc->error_code;
            uint64_t hcnt = 0; size_t hcoff = pos;
            if (rd_uvar(c, b, n, &pos, &hcnt) != MATHV_OK) return c->rc->error_code;
            if (hcnt > (n - pos) / 2u) return fail(c, MATHV_ERR_TRUNCATED, (uint64_t)hcoff);
            if (hcnt > c->shyp_cap - c->shyp_len) return fail(c, MATHV_ERR_LIMIT_ARENA, (uint64_t)hcoff);
            uint32_t hoff = c->shyp_len;
            for (uint64_t j = 0; j < hcnt; j++) {
                uint32_t hn = 0; size_t hp = pos;
                if (parse_expr(c, &pos, c->binders + boff, bcnt, pws, &hn) != MATHV_OK) return c->rc->error_code;
                if (!(c->sorts[c->snodes[hn].sort_idx].flags & MATHV_SORT_PROVABLE))
                    return fail(c, MATHV_ERR_NOT_PROVABLE_SORT, (uint64_t)hp);
                c->stmt_hyps[c->shyp_len++] = hn;
            }
            uint32_t cn = 0; size_t cp = pos;
            if (parse_expr(c, &pos, c->binders + boff, bcnt, pws, &cn) != MATHV_OK) return c->rc->error_code;
            if (!(c->sorts[c->snodes[cn].sort_idx].flags & MATHV_SORT_PROVABLE))
                return fail(c, MATHV_ERR_NOT_PROVABLE_SORT, (uint64_t)cp);
            StmtRec *st = &c->stmts[c->stmt_len];
            st->kind = kind; st->binder_off = boff; st->binder_count = bcnt;
            st->hyp_off = hoff; st->hyp_count = (uint32_t)hcnt; st->concl_node = cn;
            st->bound_count = bvars;
            MathvSha256 sh; mathv_sha256_init(&sh);
            sha_tag(&sh, (kind == DECL_AXIOM) ? "AXIO" : "THRM");
            sha_binders(c, &sh, boff, bcnt);
            sha_u32(&sh, (uint32_t)hcnt);
            for (uint32_t j = 0; j < (uint32_t)hcnt; j++)
                if (sha_spec_expr(c, &sh, c->stmt_hyps[hoff + j], hws, (uint64_t)hcoff) != MATHV_OK)
                    return c->rc->error_code;
            if (sha_spec_expr(c, &sh, cn, hws, (uint64_t)cp) != MATHV_OK) return c->rc->error_code;
            mathv_sha256_final(&sh, st->hash);
            if (kind == DECL_TARGET_THM) { c->target_idx = c->stmt_len; c->has_target = 1u; }
            c->stmt_len++;
        } else {
            return fail(c, MATHV_ERR_BAD_DECL_KIND, (uint64_t)doff);
        }
    }
    if (pos != n) return fail(c, MATHV_ERR_TRAILING_BYTES, (uint64_t)pos);
    if (!c->has_target) return fail(c, MATHV_ERR_TARGET_NOT_FOUND, (uint64_t)pos);
    return MATHV_OK;
}

static uint32_t next_pow2_u32(uint32_t x) {
    uint32_t p = 16u;
    while (p < x && p < (1u << 30)) p <<= 1u;
    return p;
}

static mathv_error_t run_proof(Ctx *c, size_t pos, size_t proof_end) {
    const uint8_t *b = c->mpb;
    const StmtRec *tgt = &c->stmts[c->target_idx];
    if (tgt->binder_count > c->local_cap) return fail(c, MATHV_ERR_LIMIT_ARENA, (uint64_t)pos);
    for (uint32_t i = 0; i < tgt->binder_count; i++) c->locals[i] = c->binders[tgt->binder_off + i];
    c->local_len = tgt->binder_count;
    c->local_bound = tgt->bound_count;

    uint32_t *id_sub = c->tmp_args; /* identity mapping 0..binder_count-1 */
    if (tgt->binder_count > c->lim->max_stack_depth) return fail(c, MATHV_ERR_LIMIT_STACK, (uint64_t)pos);
    for (uint32_t i = 0; i < tgt->binder_count; i++) {
        uint32_t vid = 0;
        if (p_intern_var(c, i, &vid, (uint64_t)pos) != MATHV_OK) return c->rc->error_code;
        id_sub[i] = vid;
    }
    /* Copy identity sub to dedicated local slice via expr_stk scratch temporarily */
    for (uint32_t i = 0; i < tgt->binder_count; i++) c->expr_stk[i] = id_sub[i];
    uint32_t *tgt_sub = c->expr_stk;
    for (uint32_t j = 0; j < tgt->hyp_count; j++) {
        uint32_t tl = 0, rid = 0;
        if (subst_spec(c, c->stmt_hyps[tgt->hyp_off + j], tgt_sub, tgt->binder_count, &tl, &rid, (uint64_t)pos) != MATHV_OK) {
            clear_memo(c, tl); return c->rc->error_code;
        }
        clear_memo(c, tl); c->target_hyps[j] = rid;
    }
    {
        uint32_t tl = 0, rid = 0;
        if (subst_spec(c, tgt->concl_node, tgt_sub, tgt->binder_count, &tl, &rid, (uint64_t)pos) != MATHV_OK) {
            clear_memo(c, tl); return c->rc->error_code;
        }
        clear_memo(c, tl); c->target_concl = rid;
    }
    /* Reclaim scratch gas: note target init charged node visits deterministically. */
    c->expr_sp = 0;

    int saw_end = 0;
    while (pos < proof_end) {
        size_t op_off = pos;
        uint8_t op = b[pos++];
        if (op == OP_DECL_DUMMY) {
            if (charge(c, 1u, (uint64_t)op_off) != MATHV_OK) return c->rc->error_code;
            uint64_t sidx = 0; size_t soff = pos;
            if (rd_uvar(c, b, proof_end, &pos, &sidx) != MATHV_OK) return c->rc->error_code;
            if (sidx >= c->sort_len) return fail(c, MATHV_ERR_BAD_SORT_REF, (uint64_t)soff);
            if (c->sorts[sidx].flags & MATHV_SORT_STRICT) return fail(c, MATHV_ERR_STRICT_SORT_BOUND, (uint64_t)soff);
            if (c->sorts[sidx].flags & MATHV_SORT_FREE) return fail(c, MATHV_ERR_DEF_BAD_DUMMY, (uint64_t)soff);
            if (c->local_bound >= MATHV_MAX_BOUND_VARS) return fail(c, MATHV_ERR_TOO_MANY_BOUND_VARS, (uint64_t)op_off);
            if (c->local_len >= c->local_cap) return fail(c, MATHV_ERR_LIMIT_ARENA, (uint64_t)op_off);
            c->locals[c->local_len++] = (BinderRec){ 1u, (uint16_t)sidx, (int8_t)c->local_bound, 0ULL };
            c->local_bound++;
        } else if (op == OP_PUSH_VAR) {
            if (charge(c, 1u, (uint64_t)op_off) != MATHV_OK) return c->rc->error_code;
            uint64_t vidx = 0; size_t voff = pos;
            if (rd_uvar(c, b, proof_end, &pos, &vidx) != MATHV_OK) return c->rc->error_code;
            if (vidx >= c->local_len) return fail(c, MATHV_ERR_BAD_VAR_REF, (uint64_t)voff);
            if (c->expr_sp >= c->lim->max_stack_depth) return fail(c, MATHV_ERR_LIMIT_STACK, (uint64_t)op_off);
            uint32_t id = 0;
            if (p_intern_var(c, (uint32_t)vidx, &id, (uint64_t)op_off) != MATHV_OK) return c->rc->error_code;
            c->expr_stk[c->expr_sp++] = id;
        } else if (op == OP_PUSH_TERM) {
            uint64_t tidx = 0; size_t toff = pos;
            if (rd_uvar(c, b, proof_end, &pos, &tidx) != MATHV_OK) return c->rc->error_code;
            if (tidx >= c->term_len) return fail(c, MATHV_ERR_BAD_TERM_REF, (uint64_t)toff);
            uint32_t ar = c->terms[tidx].binder_count;
            if (charge(c, 1u + (uint64_t)ar, (uint64_t)op_off) != MATHV_OK) return c->rc->error_code;
            if (c->expr_sp < ar) return fail(c, MATHV_ERR_STACK_UNDERFLOW, (uint64_t)op_off);
            c->expr_sp -= ar;
            uint32_t id = 0;
            if (p_intern_app(c, (uint32_t)tidx, c->expr_stk + c->expr_sp, ar, &id, (uint64_t)op_off) != MATHV_OK)
                return c->rc->error_code;
            if (c->expr_sp >= c->lim->max_stack_depth) return fail(c, MATHV_ERR_LIMIT_STACK, (uint64_t)op_off);
            c->expr_stk[c->expr_sp++] = id;
        } else if (op == OP_STORE_EXPR) {
            if (charge(c, 1u, (uint64_t)op_off) != MATHV_OK) return c->rc->error_code;
            if (c->expr_sp == 0) return fail(c, MATHV_ERR_STACK_UNDERFLOW, (uint64_t)op_off);
            if (c->eheap_len >= c->eheap_cap) return fail(c, MATHV_ERR_LIMIT_ARENA, (uint64_t)op_off);
            c->expr_heap[c->eheap_len++] = (HeapSlot){ c->expr_stk[--c->expr_sp], 0u };
        } else if (op == OP_LOAD_EXPR) {
            if (charge(c, 1u, (uint64_t)op_off) != MATHV_OK) return c->rc->error_code;
            uint64_t sl = 0; size_t loff = pos;
            if (rd_uvar(c, b, proof_end, &pos, &sl) != MATHV_OK) return c->rc->error_code;
            if (sl >= c->eheap_len) return fail(c, MATHV_ERR_BAD_HEAP_REF, (uint64_t)loff);
            if (c->expr_sp >= c->lim->max_stack_depth) return fail(c, MATHV_ERR_LIMIT_STACK, (uint64_t)op_off);
            c->expr_heap[sl].used = 1u;
            c->expr_stk[c->expr_sp++] = c->expr_heap[sl].id;
        } else if (op == OP_PUSH_HYP) {
            if (charge(c, 1u, (uint64_t)op_off) != MATHV_OK) return c->rc->error_code;
            uint64_t hi = 0; size_t hoff = pos;
            if (rd_uvar(c, b, proof_end, &pos, &hi) != MATHV_OK) return c->rc->error_code;
            if (hi >= tgt->hyp_count) return fail(c, MATHV_ERR_BAD_HYP_REF, (uint64_t)hoff);
            if (c->proof_sp >= c->lim->max_stack_depth) return fail(c, MATHV_ERR_LIMIT_STACK, (uint64_t)op_off);
            c->proof_stk[c->proof_sp++] = c->target_hyps[hi];
        } else if (op == OP_STORE_PROOF) {
            if (charge(c, 1u, (uint64_t)op_off) != MATHV_OK) return c->rc->error_code;
            if (c->proof_sp == 0) return fail(c, MATHV_ERR_STACK_UNDERFLOW, (uint64_t)op_off);
            if (c->pheap_len >= c->pheap_cap) return fail(c, MATHV_ERR_LIMIT_ARENA, (uint64_t)op_off);
            c->proof_heap[c->pheap_len++] = (HeapSlot){ c->proof_stk[--c->proof_sp], 0u };
        } else if (op == OP_LOAD_PROOF) {
            if (charge(c, 1u, (uint64_t)op_off) != MATHV_OK) return c->rc->error_code;
            uint64_t sl = 0; size_t loff = pos;
            if (rd_uvar(c, b, proof_end, &pos, &sl) != MATHV_OK) return c->rc->error_code;
            if (sl >= c->pheap_len) return fail(c, MATHV_ERR_BAD_HEAP_REF, (uint64_t)loff);
            if (c->proof_sp >= c->lim->max_stack_depth) return fail(c, MATHV_ERR_LIMIT_STACK, (uint64_t)op_off);
            c->proof_heap[sl].used = 1u;
            c->proof_stk[c->proof_sp++] = c->proof_heap[sl].id;
        } else if (op == OP_APPLY_AXIOM || op == OP_APPLY_THM) {
            uint8_t want = (op == OP_APPLY_AXIOM) ? DECL_AXIOM : DECL_IMPORT_THM;
            uint64_t si = 0; size_t soff = pos;
            if (rd_uvar(c, b, proof_end, &pos, &si) != MATHV_OK) return c->rc->error_code;
            if (si >= c->stmt_len || c->stmts[si].kind != want)
                return fail(c, (op == OP_APPLY_AXIOM) ? MATHV_ERR_UNDECLARED_AXIOM : MATHV_ERR_UNDECLARED_DEP, (uint64_t)soff);
            const StmtRec *st = &c->stmts[si];
            int hidx = (op == OP_APPLY_AXIOM)
                ? find_sorted_hash(c->axiom_hashes, c->axiom_count, st->hash)
                : find_sorted_hash(c->dep_hashes, c->dep_count, st->hash);
            if (hidx < 0)
                return fail(c, (op == OP_APPLY_AXIOM) ? MATHV_ERR_UNDECLARED_AXIOM : MATHV_ERR_UNDECLARED_DEP, (uint64_t)soff);
            if (op == OP_APPLY_AXIOM) c->axiom_used[hidx] = 1u; else c->dep_used[hidx] = 1u;

            if (charge(c, 2u + (uint64_t)st->binder_count + (uint64_t)st->hyp_count, (uint64_t)op_off) != MATHV_OK)
                return c->rc->error_code;
            if (c->expr_sp < st->binder_count || c->proof_sp < st->hyp_count)
                return fail(c, MATHV_ERR_STACK_UNDERFLOW, (uint64_t)op_off);
            const uint32_t *sub = c->expr_stk + (c->expr_sp - st->binder_count);
            uint8_t slot_map[64]; memset(slot_map, 0, sizeof(slot_map));
            uint64_t used_bound = 0;
            for (uint32_t i = 0; i < st->binder_count; i++) {
                const BinderRec *p = &c->binders[st->binder_off + i];
                const NodeRec *a = &c->pnodes[sub[i]];
                if (a->sort_idx != p->sort_idx) return fail(c, MATHV_ERR_SORT_MISMATCH, (uint64_t)op_off);
                if (p->is_bound) {
                    if (!a->is_var || a->id >= c->local_len || !c->locals[a->id].is_bound)
                        return fail(c, MATHV_ERR_BOUND_ARG_NOT_VAR, (uint64_t)op_off);
                    uint8_t ls = (uint8_t)c->locals[a->id].slot;
                    if ((used_bound >> ls) & 1ULL) return fail(c, MATHV_ERR_BOUND_VAR_COLLISION, (uint64_t)op_off);
                    used_bound |= (1ULL << ls); slot_map[(uint8_t)p->slot] = ls;
                }
            }
            for (uint32_t i = 0; i < st->binder_count; i++) {
                const BinderRec *p = &c->binders[st->binder_off + i];
                if (!p->is_bound) {
                    uint64_t forbidden = used_bound & ~expand_dep_mask(p->dep_mask, slot_map);
                    if ((c->pnodes[sub[i]].deps & forbidden) != 0ULL)
                        return fail(c, MATHV_ERR_DEP_DISJOINT_FAIL, (uint64_t)op_off);
                }
            }
            uint32_t tl = 0;
            uint32_t pbase = c->proof_sp - st->hyp_count;
            for (uint32_t j = 0; j < st->hyp_count; j++) {
                uint32_t exp_id = 0;
                if (subst_spec(c, c->stmt_hyps[st->hyp_off + j], sub, st->binder_count, &tl, &exp_id, (uint64_t)op_off) != MATHV_OK) {
                    clear_memo(c, tl); return c->rc->error_code;
                }
                if (c->proof_stk[pbase + j] != exp_id) {
                    clear_memo(c, tl); return fail(c, MATHV_ERR_HYP_MISMATCH, (uint64_t)op_off);
                }
            }
            uint32_t concl_id = 0;
            if (subst_spec(c, st->concl_node, sub, st->binder_count, &tl, &concl_id, (uint64_t)op_off) != MATHV_OK) {
                clear_memo(c, tl); return c->rc->error_code;
            }
            clear_memo(c, tl);
            c->expr_sp -= st->binder_count;
            c->proof_sp = pbase;
            if (c->proof_sp >= c->lim->max_stack_depth) return fail(c, MATHV_ERR_LIMIT_STACK, (uint64_t)op_off);
            c->proof_stk[c->proof_sp++] = concl_id;
        } else if (op == OP_CAST_CONV) {
            if (charge(c, 2u, (uint64_t)op_off) != MATHV_OK) return c->rc->error_code;
            if (c->expr_sp == 0 || c->proof_sp == 0) return fail(c, MATHV_ERR_STACK_UNDERFLOW, (uint64_t)op_off);
            uint32_t target_e = c->expr_stk[--c->expr_sp];
            uint32_t proved_p = c->proof_stk[--c->proof_sp];
            uint16_t ts = c->pnodes[target_e].sort_idx;
            if (!(c->sorts[ts].flags & MATHV_SORT_PROVABLE)) return fail(c, MATHV_ERR_NOT_PROVABLE_SORT, (uint64_t)op_off);
            if (ts != c->pnodes[proved_p].sort_idx) return fail(c, MATHV_ERR_SORT_MISMATCH, (uint64_t)op_off);
            if (c->conv_sp >= c->lim->max_stack_depth) return fail(c, MATHV_ERR_LIMIT_STACK, (uint64_t)op_off);
            c->proof_stk[c->proof_sp++] = target_e;
            c->conv_stk[c->conv_sp++] = (ConvItem){ proved_p, target_e };
        } else if (op == OP_CONV_REFL) {
            if (charge(c, 1u, (uint64_t)op_off) != MATHV_OK) return c->rc->error_code;
            if (c->conv_sp == 0) return fail(c, MATHV_ERR_STACK_UNDERFLOW, (uint64_t)op_off);
            ConvItem cv = c->conv_stk[--c->conv_sp];
            if (cv.lhs != cv.rhs) return fail(c, MATHV_ERR_CONV_MISMATCH, (uint64_t)op_off);
        } else if (op == OP_CONV_SYM) {
            if (charge(c, 1u, (uint64_t)op_off) != MATHV_OK) return c->rc->error_code;
            if (c->conv_sp == 0) return fail(c, MATHV_ERR_STACK_UNDERFLOW, (uint64_t)op_off);
            uint32_t tmp = c->conv_stk[c->conv_sp - 1u].lhs;
            c->conv_stk[c->conv_sp - 1u].lhs = c->conv_stk[c->conv_sp - 1u].rhs;
            c->conv_stk[c->conv_sp - 1u].rhs = tmp;
        } else if (op == OP_CONV_TRANS) {
            if (charge(c, 2u, (uint64_t)op_off) != MATHV_OK) return c->rc->error_code;
            if (c->expr_sp == 0 || c->conv_sp == 0) return fail(c, MATHV_ERR_STACK_UNDERFLOW, (uint64_t)op_off);
            uint32_t mid = c->expr_stk[--c->expr_sp];
            ConvItem cv = c->conv_stk[--c->conv_sp];
            if (c->pnodes[mid].sort_idx != c->pnodes[cv.lhs].sort_idx) return fail(c, MATHV_ERR_SORT_MISMATCH, (uint64_t)op_off);
            if (c->conv_sp + 2u > c->lim->max_stack_depth) return fail(c, MATHV_ERR_LIMIT_STACK, (uint64_t)op_off);
            c->conv_stk[c->conv_sp++] = (ConvItem){ mid, cv.rhs };
            c->conv_stk[c->conv_sp++] = (ConvItem){ cv.lhs, mid };
        } else if (op == OP_CONV_CONG) {
            if (c->conv_sp == 0) return fail(c, MATHV_ERR_STACK_UNDERFLOW, (uint64_t)op_off);
            ConvItem cv = c->conv_stk[--c->conv_sp];
            const NodeRec *l = &c->pnodes[cv.lhs], *r = &c->pnodes[cv.rhs];
            if (l->is_var || r->is_var || l->id != r->id) return fail(c, MATHV_ERR_CONV_MISMATCH, (uint64_t)op_off);
            if (charge(c, 1u + (uint64_t)l->arg_count, (uint64_t)op_off) != MATHV_OK) return c->rc->error_code;
            if (c->conv_sp + l->arg_count > c->lim->max_stack_depth) return fail(c, MATHV_ERR_LIMIT_STACK, (uint64_t)op_off);
            for (uint32_t i = l->arg_count; i > 0; i--) {
                c->conv_stk[c->conv_sp++] = (ConvItem){ c->pargs[l->arg_off + i - 1u], c->pargs[r->arg_off + i - 1u] };
            }
        } else if (op == OP_CONV_UNFOLD) {
            uint64_t dcnt = 0; size_t dcoff = pos;
            if (rd_uvar(c, b, proof_end, &pos, &dcnt) != MATHV_OK) return c->rc->error_code;
            if (charge(c, 2u + dcnt, (uint64_t)op_off) != MATHV_OK) return c->rc->error_code;
            if (c->conv_sp == 0) return fail(c, MATHV_ERR_STACK_UNDERFLOW, (uint64_t)op_off);
            ConvItem cv = c->conv_stk[--c->conv_sp];
            const NodeRec *l = &c->pnodes[cv.lhs];
            if (l->is_var || c->terms[l->id].kind != 1u) return fail(c, MATHV_ERR_CONV_NOT_DEF, (uint64_t)op_off);
            const TermRec *d = &c->terms[l->id];
            if (dcnt != d->dummy_count) return fail(c, MATHV_ERR_BAD_DUMMY_COUNT, (uint64_t)dcoff);
            if (d->binder_count + (uint32_t)dcnt > c->lim->max_stack_depth)
                return fail(c, MATHV_ERR_LIMIT_STACK, (uint64_t)op_off);
            uint64_t arg_bound_mask = 0, arg_free_deps = 0;
            for (uint32_t i = 0; i < d->binder_count; i++) {
                uint32_t aid = c->pargs[l->arg_off + i];
                const NodeRec *an = &c->pnodes[aid];
                if (c->binders[d->binder_off + i].is_bound) {
                    arg_bound_mask |= (1ULL << (uint8_t)c->locals[an->id].slot);
                }
                arg_free_deps |= an->deps;
                c->tmp_args[i] = aid;
            }
            uint64_t seen_dummy = 0;
            for (uint32_t j = 0; j < (uint32_t)dcnt; j++) {
                uint64_t dv = 0; size_t dvoff = pos;
                if (rd_uvar(c, b, proof_end, &pos, &dv) != MATHV_OK) return c->rc->error_code;
                if (dv >= c->local_len) return fail(c, MATHV_ERR_BAD_VAR_REF, (uint64_t)dvoff);
                const BinderRec *lv = &c->locals[dv];
                if (!lv->is_bound) return fail(c, MATHV_ERR_BOUND_ARG_NOT_VAR, (uint64_t)dvoff);
                if (lv->sort_idx != c->dummies[d->dummy_off + j]) return fail(c, MATHV_ERR_SORT_MISMATCH, (uint64_t)dvoff);
                uint64_t dbit = (1ULL << (uint8_t)lv->slot);
                if (seen_dummy & dbit) return fail(c, MATHV_ERR_BOUND_VAR_COLLISION, (uint64_t)dvoff);
                if ((arg_bound_mask & dbit) || (arg_free_deps & dbit))
                    return fail(c, MATHV_ERR_DUMMY_CAPTURE, (uint64_t)dvoff);
                seen_dummy |= dbit;
                uint32_t dvid = 0;
                if (p_intern_var(c, (uint32_t)dv, &dvid, (uint64_t)dvoff) != MATHV_OK) return c->rc->error_code;
                c->tmp_args[d->binder_count + j] = dvid;
            }
            /* Save sub_args on expr_stk scratch temporarily? NO: tmp_args is overwritten inside subst_spec!
               Copy into a dedicated stack-safe region at top of expr_stk above expr_sp. */
            uint32_t sub_tot = d->binder_count + (uint32_t)dcnt;
            if (c->expr_sp + sub_tot > c->lim->max_stack_depth) return fail(c, MATHV_ERR_LIMIT_STACK, (uint64_t)op_off);
            uint32_t *sub = c->expr_stk + c->expr_sp;
            for (uint32_t i = 0; i < sub_tot; i++) sub[i] = c->tmp_args[i];
            uint32_t tl = 0, unfolded = 0;
            if (subst_spec(c, d->body_node, sub, sub_tot, &tl, &unfolded, (uint64_t)op_off) != MATHV_OK) {
                clear_memo(c, tl); return c->rc->error_code;
            }
            clear_memo(c, tl);
            c->conv_stk[c->conv_sp++] = (ConvItem){ unfolded, cv.rhs };
        } else if (op == OP_END_PROOF) {
            if (charge(c, 1u, (uint64_t)op_off) != MATHV_OK) return c->rc->error_code;
            if (pos != proof_end) return fail(c, MATHV_ERR_TRAILING_BYTES, (uint64_t)pos);
            if (c->expr_sp != 0) return fail(c, MATHV_ERR_STACK_RESIDUAL, (uint64_t)op_off);
            if (c->conv_sp != 0) return fail(c, MATHV_ERR_CONV_OPEN, (uint64_t)op_off);
            if (c->proof_sp != 1) return fail(c, MATHV_ERR_STACK_RESIDUAL, (uint64_t)op_off);
            if (c->proof_stk[0] != c->target_concl) return fail(c, MATHV_ERR_CONCL_MISMATCH, (uint64_t)op_off);
            for (uint32_t i = 0; i < c->dep_count; i++)
                if (!c->dep_used[i]) return fail(c, MATHV_ERR_UNUSED_DEP, (uint64_t)op_off);
            for (uint32_t i = 0; i < c->axiom_count; i++)
                if (!c->axiom_used[i]) return fail(c, MATHV_ERR_UNUSED_AXIOM, (uint64_t)op_off);
            for (uint32_t i = 0; i < c->eheap_len; i++)
                if (!c->expr_heap[i].used) return fail(c, MATHV_ERR_UNUSED_HEAP_SLOT, (uint64_t)op_off);
            for (uint32_t i = 0; i < c->pheap_len; i++)
                if (!c->proof_heap[i].used) return fail(c, MATHV_ERR_UNUSED_HEAP_SLOT, (uint64_t)op_off);
            saw_end = 1;
            break;
        } else {
            return fail(c, MATHV_ERR_UNKNOWN_OPCODE, (uint64_t)op_off);
        }
    }
    if (!saw_end) return fail(c, MATHV_ERR_TRUNCATED, (uint64_t)proof_end);
    return MATHV_OK;
}

mathv_verdict_t mathv_verify(const uint8_t *spec_bytes, size_t spec_len,
                             const uint8_t *mpb_bytes, size_t mpb_len,
                             uint32_t strict_flags, const VerifyLimits *limits,
                             uint8_t *arena, size_t arena_len, VerifyReceipt *out_receipt) {
    if (!out_receipt) return MATHV_VERDICT_REJECT;
    uint8_t (*ax_buf)[32] = out_receipt->axiom_hashes;
    uint32_t ax_cap = out_receipt->axiom_hashes_cap;
    uint8_t (*dp_buf)[32] = out_receipt->dependency_hashes;
    uint32_t dp_cap = out_receipt->dependency_hashes_cap;
    memset(out_receipt, 0, sizeof(*out_receipt));
    out_receipt->verdict = MATHV_VERDICT_REJECT;
    out_receipt->kernel_abi_version = MATHV_ABI_VERSION;
    out_receipt->kernel_id = MATHV_KERNEL_C11;
    out_receipt->axiom_hashes = ax_buf; out_receipt->axiom_hashes_cap = ax_cap;
    out_receipt->dependency_hashes = dp_buf; out_receipt->dependency_hashes_cap = dp_cap;
    out_receipt->byte_size = (uint64_t)mpb_len;

    Ctx c; memset(&c, 0, sizeof(c));
    c.spec = spec_bytes; c.spec_len = spec_len;
    c.mpb = mpb_bytes; c.mpb_len = mpb_len;
    c.lim = limits; c.rc = out_receipt;

    if (!limits) { fail(&c, MATHV_ERR_NULL_ARG, 0); return MATHV_VERDICT_REJECT; }
    if (limits->_reserved != 0u || strict_flags != 0u) { fail(&c, MATHV_ERR_RESERVED_BITS, 0); return MATHV_VERDICT_REJECT; }
    if (!spec_bytes || spec_len == 0) { fail(&c, MATHV_ERR_SPEC_REQUIRED, 0); return MATHV_VERDICT_REJECT; }
    if (!mpb_bytes) { fail(&c, MATHV_ERR_NULL_ARG, 0); return MATHV_VERDICT_REJECT; }
    if (!arena && arena_len > 0) { fail(&c, MATHV_ERR_NULL_ARG, 0); return MATHV_VERDICT_REJECT; }
    if (mpb_len > limits->max_bytes || spec_len > limits->max_bytes) {
        fail(&c, MATHV_ERR_LIMIT_BYTES, 0); return MATHV_VERDICT_REJECT;
    }
    c.arena = arena;
    c.arena_cap = (arena_len < limits->max_arena_bytes) ? arena_len : (size_t)limits->max_arena_bytes;

    /* Hash spec_bytes and mpb_bytes directly (domain-separated) */
    {
        MathvSha256 sh; mathv_sha256_init(&sh); sha_tag(&sh, "PROF");
        mathv_sha256_update(&sh, mpb_bytes, mpb_len); mathv_sha256_final(&sh, out_receipt->proof_hash);
        mathv_sha256_init(&sh); sha_tag(&sh, "SPEC");
        mathv_sha256_update(&sh, spec_bytes, spec_len); mathv_sha256_final(&sh, out_receipt->spec_hash);
    }

    /* Step A: MPB1 header */
    if (mpb_len < MATHV_MPB_HEADER_LEN) { fail(&c, MATHV_ERR_TRUNCATED, (uint64_t)mpb_len); return MATHV_VERDICT_REJECT; }
    if (memcmp(mpb_bytes, "MPB1", 4) != 0) { fail(&c, MATHV_ERR_BAD_MAGIC, 0); return MATHV_VERDICT_REJECT; }
    if (rd_u16le(mpb_bytes + 4) != MATHV_ABI_VERSION) { fail(&c, MATHV_ERR_BAD_ABI_VERSION, 4); return MATHV_VERDICT_REJECT; }
    if (rd_u16le(mpb_bytes + 6) != 0u) { fail(&c, MATHV_ERR_NONZERO_FLAGS, 6); return MATHV_VERDICT_REJECT; }
    memcpy(out_receipt->theorem_hash, mpb_bytes + 40, 32);
    if (memcmp(mpb_bytes + 8, out_receipt->spec_hash, 32) != 0) { fail(&c, MATHV_ERR_SPEC_HASH_MISMATCH, 8); return MATHV_VERDICT_REJECT; }
    uint32_t mlen = rd_u32le(mpb_bytes + 72);
    if (mlen < MATHV_MPB_HEADER_LEN || (size_t)mlen > mpb_len) { fail(&c, MATHV_ERR_BAD_TOTAL_LEN, 72); return MATHV_VERDICT_REJECT; }
    if ((size_t)mlen < mpb_len) { fail(&c, MATHV_ERR_TRAILING_BYTES, (uint64_t)mlen); return MATHV_VERDICT_REJECT; }

    /* Step B-D: dep_hashes, axiom_hashes, proof framing */
    size_t pos = MATHV_MPB_HEADER_LEN;
    if (check_sorted_hashes(&c, mpb_bytes, mpb_len, &pos, &c.dep_hashes, &c.dep_count) != MATHV_OK) return MATHV_VERDICT_REJECT;
    if (check_sorted_hashes(&c, mpb_bytes, mpb_len, &pos, &c.axiom_hashes, &c.axiom_count) != MATHV_OK) return MATHV_VERDICT_REJECT;
    uint64_t plen = 0; size_t ploff = pos;
    if (rd_uvar(&c, mpb_bytes, mpb_len, &pos, &plen) != MATHV_OK) return MATHV_VERDICT_REJECT;
    if (plen > mpb_len - pos) { fail(&c, MATHV_ERR_TRUNCATED, (uint64_t)mpb_len); return MATHV_VERDICT_REJECT; }
    if (pos + (size_t)plen < mpb_len) { fail(&c, MATHV_ERR_TRAILING_BYTES, (uint64_t)(pos + plen)); return MATHV_VERDICT_REJECT; }
    size_t proof_start = pos, proof_end = pos + (size_t)plen;

    /* Allocate deterministic arena tables */
    uint32_t s_est = (uint32_t)(spec_len + 16u);
    uint32_t p_est = (uint32_t)(mpb_len + 16u);
    c.sort_cap = MATHV_MAX_SORTS;
    c.binder_cap = s_est + 64u;
    c.dummy_cap = s_est + 64u;
    c.term_cap = s_est;
    c.stmt_cap = s_est;
    c.shyp_cap = s_est;
    c.snode_cap = s_est * 2u;
    c.sarg_cap = s_est * 2u;
    c.pnode_cap = p_est * 4u + s_est;
    if (c.pnode_cap > 65536u) c.pnode_cap = 65536u;
    c.parg_cap = c.pnode_cap * 2u;
    uint32_t bcnt = next_pow2_u32(c.pnode_cap * 2u);
    c.bucket_mask = bcnt - 1u;
    c.local_cap = s_est + MATHV_MAX_BOUND_VARS + 64u;
    c.eheap_cap = p_est; c.pheap_cap = p_est;
    if (limits->max_stack_depth > UINT32_MAX - 128u) {
        fail(&c, MATHV_ERR_LIMIT_STACK, 0); return MATHV_VERDICT_REJECT;
    }
    uint32_t stcap = limits->max_stack_depth + 128u;

    c.dep_used   = (uint8_t *)arena_alloc(&c, c.dep_count, 1, 0);
    c.axiom_used = (uint8_t *)arena_alloc(&c, c.axiom_count, 1, 0);
    c.sorts      = (SortRec *)arena_alloc(&c, c.sort_cap, sizeof(SortRec), 0);
    c.binders    = (BinderRec *)arena_alloc(&c, c.binder_cap, sizeof(BinderRec), 0);
    c.dummies    = (uint16_t *)arena_alloc(&c, c.dummy_cap, sizeof(uint16_t), 0);
    c.terms      = (TermRec *)arena_alloc(&c, c.term_cap, sizeof(TermRec), 0);
    c.stmts      = (StmtRec *)arena_alloc(&c, c.stmt_cap, sizeof(StmtRec), 0);
    c.stmt_hyps  = (uint32_t *)arena_alloc(&c, c.shyp_cap, sizeof(uint32_t), 0);
    c.snodes     = (NodeRec *)arena_alloc(&c, c.snode_cap, sizeof(NodeRec), 0);
    c.sargs      = (uint32_t *)arena_alloc(&c, c.sarg_cap, sizeof(uint32_t), 0);
    c.pnodes     = (NodeRec *)arena_alloc(&c, c.pnode_cap, sizeof(NodeRec), 0);
    c.pargs      = (uint32_t *)arena_alloc(&c, c.parg_cap, sizeof(uint32_t), 0);
    c.buckets    = (uint32_t *)arena_alloc(&c, bcnt, sizeof(uint32_t), 0);
    c.locals     = (BinderRec *)arena_alloc(&c, c.local_cap, sizeof(BinderRec), 0);
    c.target_hyps= (uint32_t *)arena_alloc(&c, c.shyp_cap, sizeof(uint32_t), 0);
    c.expr_stk   = (uint32_t *)arena_alloc(&c, stcap, sizeof(uint32_t), 0);
    c.proof_stk  = (uint32_t *)arena_alloc(&c, stcap, sizeof(uint32_t), 0);
    c.conv_stk   = (ConvItem *)arena_alloc(&c, stcap, sizeof(ConvItem), 0);
    c.expr_heap  = (HeapSlot *)arena_alloc(&c, c.eheap_cap, sizeof(HeapSlot), 0);
    c.proof_heap = (HeapSlot *)arena_alloc(&c, c.pheap_cap, sizeof(HeapSlot), 0);
    c.memo       = (uint32_t *)arena_alloc(&c, c.snode_cap, sizeof(uint32_t), 0);
    c.memo_touched = (uint32_t *)arena_alloc(&c, c.snode_cap, sizeof(uint32_t), 0);
    c.sub_ws     = (SubFrame *)arena_alloc(&c, stcap, sizeof(SubFrame), 0);
    c.tmp_args   = (uint32_t *)arena_alloc(&c, stcap, sizeof(uint32_t), 0);
    ParseFrame *pws = (ParseFrame *)arena_alloc(&c, stcap, sizeof(ParseFrame), 0);
    HashFrame  *hws = (HashFrame *)arena_alloc(&c, stcap, sizeof(HashFrame), 0);
    (void)ploff;
    if (c.rc->error_code != MATHV_OK) return MATHV_VERDICT_REJECT;
    for (uint32_t i = 0; i < bcnt; i++) c.buckets[i] = ID_NONE;
    for (uint32_t i = 0; i < c.snode_cap; i++) c.memo[i] = ID_NONE;

    /* Step E-F: parse & validate MSP1 spec_bytes and match target theorem_hash */
    if (parse_spec(&c, pws, hws) != MATHV_OK) return MATHV_VERDICT_REJECT;
    if (memcmp(c.stmts[c.target_idx].hash, mpb_bytes + 40, 32) != 0) {
        fail(&c, MATHV_ERR_THM_HASH_MISMATCH, 40); return MATHV_VERDICT_REJECT;
    }

    /* Step H-I: execute canonical .mpb proof stream */
    if (run_proof(&c, proof_start, proof_end) != MATHV_OK) return MATHV_VERDICT_REJECT;

    /* Populate direct-only receipt output slices */
    out_receipt->axiom_hashes_len = c.axiom_count;
    out_receipt->dependency_hashes_len = c.dep_count;
    if ((c.axiom_count > 0 && ax_buf != NULL && ax_cap < c.axiom_count) || (ax_buf == NULL && ax_cap > 0)) {
        fail(&c, MATHV_ERR_OUTPUT_CAP, 0); return MATHV_VERDICT_REJECT;
    }
    if ((c.dep_count > 0 && dp_buf != NULL && dp_cap < c.dep_count) || (dp_buf == NULL && dp_cap > 0)) {
        fail(&c, MATHV_ERR_OUTPUT_CAP, 0); return MATHV_VERDICT_REJECT;
    }
    if (ax_buf && c.axiom_count > 0) memcpy(ax_buf, c.axiom_hashes, (size_t)c.axiom_count * 32u);
    if (dp_buf && c.dep_count > 0) memcpy(dp_buf, c.dep_hashes, (size_t)c.dep_count * 32u);

    out_receipt->verdict = MATHV_VERDICT_ACCEPT;
    out_receipt->error_code = MATHV_OK;
    out_receipt->error_offset = 0;
    out_receipt->step_gas_used = c.gas;
    return MATHV_VERDICT_ACCEPT;
}

uint32_t mathv_abi_version(void) { return MATHV_ABI_VERSION; }
uint32_t mathv_kernel_id(void)   { return MATHV_KERNEL_C11; }

const char *mathv_error_name(mathv_error_t e) {
    switch (e) {
    case MATHV_OK: return "MATHV_OK";
    case MATHV_ERR_NULL_ARG: return "MATHV_ERR_NULL_ARG";
    case MATHV_ERR_LIMIT_BYTES: return "MATHV_ERR_LIMIT_BYTES";
    case MATHV_ERR_LIMIT_STEPS: return "MATHV_ERR_LIMIT_STEPS";
    case MATHV_ERR_LIMIT_STACK: return "MATHV_ERR_LIMIT_STACK";
    case MATHV_ERR_LIMIT_ARENA: return "MATHV_ERR_LIMIT_ARENA";
    case MATHV_ERR_OUTPUT_CAP: return "MATHV_ERR_OUTPUT_CAP";
    case MATHV_ERR_SPEC_REQUIRED: return "MATHV_ERR_SPEC_REQUIRED";
    case MATHV_ERR_TRUNCATED: return "MATHV_ERR_TRUNCATED";
    case MATHV_ERR_BAD_MAGIC: return "MATHV_ERR_BAD_MAGIC";
    case MATHV_ERR_BAD_ABI_VERSION: return "MATHV_ERR_BAD_ABI_VERSION";
    case MATHV_ERR_NONZERO_FLAGS: return "MATHV_ERR_NONZERO_FLAGS";
    case MATHV_ERR_BAD_TOTAL_LEN: return "MATHV_ERR_BAD_TOTAL_LEN";
    case MATHV_ERR_TRAILING_BYTES: return "MATHV_ERR_TRAILING_BYTES";
    case MATHV_ERR_NON_CANONICAL_VARINT: return "MATHV_ERR_NON_CANONICAL_VARINT";
    case MATHV_ERR_BAD_UTF8: return "MATHV_ERR_BAD_UTF8";
    case MATHV_ERR_UNSORTED_TABLE: return "MATHV_ERR_UNSORTED_TABLE";
    case MATHV_ERR_DUPLICATE_HASH: return "MATHV_ERR_DUPLICATE_HASH";
    case MATHV_ERR_RESERVED_BITS: return "MATHV_ERR_RESERVED_BITS";
    case MATHV_ERR_UNKNOWN_OPCODE: return "MATHV_ERR_UNKNOWN_OPCODE";
    case MATHV_ERR_BAD_SECTION_LEN: return "MATHV_ERR_BAD_SECTION_LEN";
    case MATHV_ERR_SPEC_HASH_MISMATCH: return "MATHV_ERR_SPEC_HASH_MISMATCH";
    case MATHV_ERR_THM_HASH_MISMATCH: return "MATHV_ERR_THM_HASH_MISMATCH";
    case MATHV_ERR_TOO_MANY_SORTS: return "MATHV_ERR_TOO_MANY_SORTS";
    case MATHV_ERR_BAD_SORT_FLAGS: return "MATHV_ERR_BAD_SORT_FLAGS";
    case MATHV_ERR_BAD_SORT_REF: return "MATHV_ERR_BAD_SORT_REF";
    case MATHV_ERR_BAD_TERM_KIND: return "MATHV_ERR_BAD_TERM_KIND";
    case MATHV_ERR_BAD_TERM_REF: return "MATHV_ERR_BAD_TERM_REF";
    case MATHV_ERR_TOO_MANY_BOUND_VARS: return "MATHV_ERR_TOO_MANY_BOUND_VARS";
    case MATHV_ERR_BAD_DEP_MASK: return "MATHV_ERR_BAD_DEP_MASK";
    case MATHV_ERR_UNDECLARED_AXIOM: return "MATHV_ERR_UNDECLARED_AXIOM";
    case MATHV_ERR_UNDECLARED_DEP: return "MATHV_ERR_UNDECLARED_DEP";
    case MATHV_ERR_UNUSED_AXIOM: return "MATHV_ERR_UNUSED_AXIOM";
    case MATHV_ERR_UNUSED_DEP: return "MATHV_ERR_UNUSED_DEP";
    case MATHV_ERR_BAD_DECL_ORDER: return "MATHV_ERR_BAD_DECL_ORDER";
    case MATHV_ERR_DEF_BAD_DUMMY: return "MATHV_ERR_DEF_BAD_DUMMY";
    case MATHV_ERR_BAD_DECL_KIND: return "MATHV_ERR_BAD_DECL_KIND";
    case MATHV_ERR_STACK_UNDERFLOW: return "MATHV_ERR_STACK_UNDERFLOW";
    case MATHV_ERR_STACK_RESIDUAL: return "MATHV_ERR_STACK_RESIDUAL";
    case MATHV_ERR_BAD_VAR_REF: return "MATHV_ERR_BAD_VAR_REF";
    case MATHV_ERR_BAD_HYP_REF: return "MATHV_ERR_BAD_HYP_REF";
    case MATHV_ERR_BAD_HEAP_REF: return "MATHV_ERR_BAD_HEAP_REF";
    case MATHV_ERR_UNUSED_HEAP_SLOT: return "MATHV_ERR_UNUSED_HEAP_SLOT";
    case MATHV_ERR_SORT_MISMATCH: return "MATHV_ERR_SORT_MISMATCH";
    case MATHV_ERR_STRICT_SORT_BOUND: return "MATHV_ERR_STRICT_SORT_BOUND";
    case MATHV_ERR_BOUND_ARG_NOT_VAR: return "MATHV_ERR_BOUND_ARG_NOT_VAR";
    case MATHV_ERR_BOUND_VAR_COLLISION: return "MATHV_ERR_BOUND_VAR_COLLISION";
    case MATHV_ERR_DEP_DISJOINT_FAIL: return "MATHV_ERR_DEP_DISJOINT_FAIL";
    case MATHV_ERR_HYP_MISMATCH: return "MATHV_ERR_HYP_MISMATCH";
    case MATHV_ERR_NOT_PROVABLE_SORT: return "MATHV_ERR_NOT_PROVABLE_SORT";
    case MATHV_ERR_CONV_MISMATCH: return "MATHV_ERR_CONV_MISMATCH";
    case MATHV_ERR_CONV_NOT_DEF: return "MATHV_ERR_CONV_NOT_DEF";
    case MATHV_ERR_CONV_OPEN: return "MATHV_ERR_CONV_OPEN";
    case MATHV_ERR_CONCL_MISMATCH: return "MATHV_ERR_CONCL_MISMATCH";
    case MATHV_ERR_BAD_DUMMY_COUNT: return "MATHV_ERR_BAD_DUMMY_COUNT";
    case MATHV_ERR_DUMMY_CAPTURE: return "MATHV_ERR_DUMMY_CAPTURE";
    case MATHV_ERR_TARGET_NOT_FOUND: return "MATHV_ERR_TARGET_NOT_FOUND";
    case MATHV_ERR_NON_CANONICAL_BOOL: return "MATHV_ERR_NON_CANONICAL_BOOL";
    case MATHV_ERR_PURE_SORT_BINDER: return "MATHV_ERR_PURE_SORT_BINDER";
    default: return "MATHV_ERR_UNKNOWN";
    }
}
