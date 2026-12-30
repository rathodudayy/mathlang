/*
 * mathrt.h - MathLang Standalone C11 Runtime (Layer 1 - Untrusted)
 * Portable pure C11, zero external libs, zero __int128 dependency.
 *   - ml_int: dynamic base-2^32 arbitrary-precision integer (zero silent overflow)
 *   - ml_rat: exact reduced rational (num, den > 0, gcd == 1)
 *   - checked i64 / u64 arithmetic trapping identically to mathvm (exit code 2)
 *   - bounds-checked dynamic arrays & UTF-8 strings
 */
#ifndef MATHLANG_MATHRT_H
#define MATHLANG_MATHRT_H

#include <inttypes.h>
#include <limits.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static inline void ml_trap(const char *msg) {
    fprintf(stderr, "MATHLANG RUNTIME TRAP: %s\n", msg);
    exit(2);
}

static inline void *ml_xmalloc(size_t n) {
    void *p = malloc(n ? n : 1u);
    if (!p) ml_trap("out of memory");
    return p;
}
static inline void *ml_xcalloc(size_t c, size_t s) {
    void *p = calloc(c ? c : 1u, s ? s : 1u);
    if (!p) ml_trap("out of memory");
    return p;
}
static inline void *ml_xrealloc(void *old, size_t n) {
    void *p = realloc(old, n ? n : 1u);
    if (!p) ml_trap("out of memory");
    return p;
}

/* =========================================================================
 * 1. CHECKED i64 / u64 ARITHMETIC
 * ========================================================================= */
static inline int64_t ml_i64_neg(int64_t a) {
    if (a == INT64_MIN) ml_trap("i64 negation overflow");
    return -a;
}
static inline int64_t ml_i64_add(int64_t a, int64_t b) {
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) ml_trap("i64 add overflow");
    return a + b;
}
static inline int64_t ml_i64_sub(int64_t a, int64_t b) {
    if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b)) ml_trap("i64 sub overflow");
    return a - b;
}
static inline int64_t ml_i64_mul(int64_t a, int64_t b) {
    if (a == 0 || b == 0) return 0;
    if (a > 0) {
        if (b > 0) { if (a > INT64_MAX / b) ml_trap("i64 mul overflow"); }
        else       { if (b < INT64_MIN / a) ml_trap("i64 mul overflow"); }
    } else {
        if (b > 0) { if (a < INT64_MIN / b) ml_trap("i64 mul overflow"); }
        else       { if (a < INT64_MAX / b) ml_trap("i64 mul overflow"); }
    }
    return a * b;
}
static inline int64_t ml_i64_div(int64_t a, int64_t b) {
    if (b == 0) ml_trap("i64 division by zero");
    if (a == INT64_MIN && b == -1) ml_trap("i64 div overflow");
    return a / b;
}
static inline int64_t ml_i64_mod(int64_t a, int64_t b) {
    if (b == 0) ml_trap("i64 modulo by zero");
    if (a == INT64_MIN && b == -1) return 0;
    return a % b;
}
static inline int64_t ml_i64_pow(int64_t base, int64_t exp) {
    if (exp < 0) ml_trap("i64 negative exponent");
    int64_t res = 1;
    while (exp > 0) {
        if (exp & 1) res = ml_i64_mul(res, base);
        exp >>= 1;
        if (exp > 0) base = ml_i64_mul(base, base);
    }
    return res;
}
static inline uint64_t ml_u64_add(uint64_t a, uint64_t b) {
    if (a > UINT64_MAX - b) ml_trap("u64 add overflow");
    return a + b;
}
static inline uint64_t ml_u64_sub(uint64_t a, uint64_t b) {
    if (a < b) ml_trap("u64 sub underflow");
    return a - b;
}
static inline uint64_t ml_u64_mul(uint64_t a, uint64_t b) {
    if (b != 0 && a > UINT64_MAX / b) ml_trap("u64 mul overflow");
    return a * b;
}
static inline uint64_t ml_u64_div(uint64_t a, uint64_t b) {
    if (b == 0) ml_trap("u64 division by zero");
    return a / b;
}
static inline uint64_t ml_u64_mod(uint64_t a, uint64_t b) {
    if (b == 0) ml_trap("u64 modulo by zero");
    return a % b;
}
static inline uint64_t ml_u64_pow(uint64_t base, uint64_t exp) {
    uint64_t res = 1;
    while (exp > 0) {
        if (exp & 1u) res = ml_u64_mul(res, base);
        exp >>= 1u;
        if (exp > 0) base = ml_u64_mul(base, base);
    }
    return res;
}

/* =========================================================================
 * 2. ARBITRARY-PRECISION ml_int (Dynamic base-2^32 limbs)
 *    Represented as immutable refcounted buffer for clean value semantics.
 * ========================================================================= */
typedef struct {
    int sign;         /* +1 or -1 (0 is always +1, len == 0) */
    size_t len;
    uint32_t *d;      /* little-endian base-2^32 limbs */
} ml_int;

static inline void ml_int_norm(ml_int *a) {
    while (a->len > 0 && a->d[a->len - 1] == 0) a->len--;
    if (a->len == 0) a->sign = 1;
}
static inline ml_int ml_int_zero(void) { ml_int r = { 1, 0, NULL }; return r; }
static inline ml_int ml_int_clone(ml_int a) {
    ml_int r = { a.sign, a.len, NULL };
    if (a.len > 0) {
        r.d = (uint32_t *)ml_xmalloc(a.len * sizeof(uint32_t));
        memcpy(r.d, a.d, a.len * sizeof(uint32_t));
    }
    return r;
}
static inline void ml_int_free(ml_int *a) { free(a->d); a->d = NULL; a->len = 0; a->sign = 1; }
static inline ml_int ml_int_from_u64(uint64_t v) {
    ml_int r = { 1, 0, NULL };
    if (v == 0) return r;
    r.d = (uint32_t *)ml_xmalloc(2 * sizeof(uint32_t));
    r.d[r.len++] = (uint32_t)(v & 0xFFFFFFFFu);
    if (v >> 32) r.d[r.len++] = (uint32_t)(v >> 32);
    return r;
}
static inline ml_int ml_int_from_i64(int64_t v) {
    if (v < 0) {
        uint64_t mag = (v == INT64_MIN) ? ((uint64_t)INT64_MAX + 1u) : (uint64_t)(-v);
        ml_int r = ml_int_from_u64(mag); r.sign = -1; return r;
    }
    return ml_int_from_u64((uint64_t)v);
}
static inline ml_int ml_int_from_dec(const char *s) {
    int neg = 0;
    if (*s == '-') { neg = 1; s++; }
    else if (*s == '+') s++;
    ml_int r = ml_int_zero();
    if (s[0] == '0' && (s[1] == 'x' || s[1] == 'X' || s[1] == 'b' || s[1] == 'B')) {
        uint64_t base = (s[1] == 'x' || s[1] == 'X') ? 16u : 2u;
        s += 2;
        for (; *s; s++) {
            if (*s == '_') continue;
            uint64_t dig = 0;
            if (*s >= '0' && *s <= '9') dig = (uint64_t)(*s - '0');
            else if (*s >= 'a' && *s <= 'f') dig = (uint64_t)(*s - 'a' + 10);
            else if (*s >= 'A' && *s <= 'F') dig = (uint64_t)(*s - 'A' + 10);
            else ml_trap("invalid integer literal");
            if (dig >= base) ml_trap("invalid integer digit");
            uint64_t carry = dig;
            for (size_t i = 0; i < r.len; i++) {
                uint64_t cur = (uint64_t)r.d[i] * base + carry;
                r.d[i] = (uint32_t)(cur & 0xFFFFFFFFu);
                carry = cur >> 32;
            }
            if (carry > 0) {
                r.d = (uint32_t *)ml_xrealloc(r.d, (r.len + 1) * sizeof(uint32_t));
                r.d[r.len++] = (uint32_t)carry;
            }
        }
        r.sign = neg ? -1 : 1;
        ml_int_norm(&r);
        return r;
    }
    for (; *s; s++) {
        if (*s == '_') continue;
        if (*s < '0' || *s > '9') ml_trap("invalid decimal integer");
        uint64_t carry = (uint64_t)(*s - '0');
        for (size_t i = 0; i < r.len; i++) {
            uint64_t cur = (uint64_t)r.d[i] * 10u + carry;
            r.d[i] = (uint32_t)(cur & 0xFFFFFFFFu);
            carry = cur >> 32;
        }
        if (carry > 0) {
            r.d = (uint32_t *)ml_xrealloc(r.d, (r.len + 1) * sizeof(uint32_t));
            r.d[r.len++] = (uint32_t)carry;
        }
    }
    r.sign = neg ? -1 : 1;
    ml_int_norm(&r);
    return r;
}
static inline int ml_int_cmp_abs(ml_int a, ml_int b) {
    if (a.len != b.len) return (a.len < b.len) ? -1 : 1;
    for (size_t i = a.len; i > 0; i--) {
        if (a.d[i - 1] != b.d[i - 1]) return (a.d[i - 1] < b.d[i - 1]) ? -1 : 1;
    }
    return 0;
}
static inline int ml_int_cmp(ml_int a, ml_int b) {
    if (a.len == 0 && b.len == 0) return 0;
    if (a.sign != b.sign) return (a.sign < b.sign) ? -1 : 1;
    int c = ml_int_cmp_abs(a, b);
    return (a.sign > 0) ? c : -c;
}
static inline bool ml_int_is_zero(ml_int a) { return a.len == 0; }
static inline ml_int ml_int_neg(ml_int a) {
    ml_int r = ml_int_clone(a);
    if (r.len > 0) r.sign = -r.sign;
    return r;
}
static inline ml_int ml_int_abs(ml_int a) {
    ml_int r = ml_int_clone(a); r.sign = 1; return r;
}
static inline ml_int ml_int_add_abs(ml_int a, ml_int b) {
    size_t n = (a.len > b.len) ? a.len : b.len;
    ml_int r = { 1, n, (uint32_t *)ml_xcalloc(n + 1, sizeof(uint32_t)) };
    uint64_t carry = 0;
    for (size_t i = 0; i < n; i++) {
        uint64_t s = carry + (i < a.len ? a.d[i] : 0u) + (i < b.len ? b.d[i] : 0u);
        r.d[i] = (uint32_t)(s & 0xFFFFFFFFu);
        carry = s >> 32;
    }
    if (carry) r.d[r.len++] = (uint32_t)carry;
    ml_int_norm(&r);
    return r;
}
static inline ml_int ml_int_sub_abs(ml_int a, ml_int b) { /* requires |a| >= |b| */
    ml_int r = { 1, a.len, (uint32_t *)ml_xcalloc(a.len, sizeof(uint32_t)) };
    int64_t borrow = 0;
    for (size_t i = 0; i < a.len; i++) {
        int64_t diff = (int64_t)a.d[i] - (i < b.len ? (int64_t)b.d[i] : 0) - borrow;
        if (diff < 0) { diff += ((int64_t)1 << 32); borrow = 1; } else borrow = 0;
        r.d[i] = (uint32_t)diff;
    }
    ml_int_norm(&r);
    return r;
}
static inline ml_int ml_int_add(ml_int a, ml_int b) {
    if (a.sign == b.sign) { ml_int r = ml_int_add_abs(a, b); r.sign = a.sign; ml_int_norm(&r); return r; }
    int c = ml_int_cmp_abs(a, b);
    if (c == 0) return ml_int_zero();
    if (c > 0) { ml_int r = ml_int_sub_abs(a, b); r.sign = a.sign; ml_int_norm(&r); return r; }
    ml_int r = ml_int_sub_abs(b, a); r.sign = b.sign; ml_int_norm(&r); return r;
}
static inline ml_int ml_int_sub(ml_int a, ml_int b) {
    ml_int nb = b; if (nb.len > 0) nb.sign = -nb.sign;
    return ml_int_add(a, nb);
}
static inline ml_int ml_int_mul(ml_int a, ml_int b) {
    if (a.len == 0 || b.len == 0) return ml_int_zero();
    size_t n = a.len + b.len;
    ml_int r = { (a.sign == b.sign) ? 1 : -1, n, (uint32_t *)ml_xcalloc(n, sizeof(uint32_t)) };
    for (size_t i = 0; i < a.len; i++) {
        uint64_t carry = 0;
        for (size_t j = 0; j < b.len; j++) {
            uint64_t cur = (uint64_t)r.d[i + j] + (uint64_t)a.d[i] * (uint64_t)b.d[j] + carry;
            r.d[i + j] = (uint32_t)(cur & 0xFFFFFFFFu);
            carry = cur >> 32;
        }
        size_t k = i + b.len;
        while (carry > 0) {
            uint64_t cur = (uint64_t)r.d[k] + carry;
            r.d[k] = (uint32_t)(cur & 0xFFFFFFFFu);
            carry = cur >> 32; k++;
        }
    }
    ml_int_norm(&r);
    return r;
}
static inline void ml_int_shl1(ml_int *a, uint32_t bit) {
    uint64_t carry = bit & 1u;
    for (size_t i = 0; i < a->len; i++) {
        uint64_t cur = ((uint64_t)a->d[i] << 1) | carry;
        a->d[i] = (uint32_t)(cur & 0xFFFFFFFFu);
        carry = cur >> 32;
    }
    if (carry) {
        a->d = (uint32_t *)ml_xrealloc(a->d, (a->len + 1) * sizeof(uint32_t));
        a->d[a->len++] = (uint32_t)carry;
    }
    ml_int_norm(a);
}
static inline void ml_int_divmod_abs(ml_int a, ml_int b, ml_int *out_q, ml_int *out_r) {
    if (b.len == 0) ml_trap("Int division by zero");
    if (ml_int_cmp_abs(a, b) < 0) {
        if (out_q) *out_q = ml_int_zero();
        if (out_r) *out_r = ml_int_abs(a);
        return;
    }
    ml_int q = { 1, a.len, (uint32_t *)ml_xcalloc(a.len, sizeof(uint32_t)) };
    ml_int r = ml_int_zero();
    for (size_t i = a.len; i > 0; i--) {
        uint32_t limb = a.d[i - 1];
        for (int bit = 31; bit >= 0; bit--) {
            ml_int_shl1(&r, (limb >> bit) & 1u);
            if (ml_int_cmp_abs(r, b) >= 0) {
                ml_int nr = ml_int_sub_abs(r, b);
                ml_int_free(&r); r = nr;
                q.d[i - 1] |= (1u << bit);
            }
        }
    }
    ml_int_norm(&q); ml_int_norm(&r);
    if (out_q) *out_q = q; else ml_int_free(&q);
    if (out_r) *out_r = r; else ml_int_free(&r);
}
static inline ml_int ml_int_div(ml_int a, ml_int b) {
    ml_int q; ml_int_divmod_abs(a, b, &q, NULL);
    if (q.len > 0) q.sign = (a.sign == b.sign) ? 1 : -1;
    return q;
}
static inline ml_int ml_int_mod(ml_int a, ml_int b) {
    ml_int r; ml_int_divmod_abs(a, b, NULL, &r);
    if (r.len > 0) r.sign = a.sign;
    return r;
}
static inline ml_int ml_int_pow(ml_int base, ml_int exp) {
    if (exp.sign < 0) ml_trap("Int negative exponent");
    if (exp.len > 2) ml_trap("Int exponent too large");
    uint64_t e = 0;
    if (exp.len >= 1) e |= (uint64_t)exp.d[0];
    if (exp.len == 2) e |= ((uint64_t)exp.d[1] << 32);
    ml_int res = ml_int_from_u64(1), cur = ml_int_clone(base);
    while (e > 0) {
        if (e & 1u) { ml_int t = ml_int_mul(res, cur); ml_int_free(&res); res = t; }
        e >>= 1u;
        if (e > 0) { ml_int t = ml_int_mul(cur, cur); ml_int_free(&cur); cur = t; }
    }
    ml_int_free(&cur);
    return res;
}
static inline ml_int ml_int_gcd(ml_int a, ml_int b) {
    ml_int x = ml_int_abs(a), y = ml_int_abs(b);
    while (y.len > 0) {
        ml_int r; ml_int_divmod_abs(x, y, NULL, &r);
        ml_int_free(&x); x = y; y = r;
    }
    ml_int_free(&y);
    return x;
}
static inline uint32_t ml_int_div_u32(ml_int *a, uint32_t d) {
    uint64_t rem = 0;
    for (size_t i = a->len; i > 0; i--) {
        uint64_t cur = (rem << 32) | (uint64_t)a->d[i - 1];
        a->d[i - 1] = (uint32_t)(cur / d);
        rem = cur % d;
    }
    ml_int_norm(a);
    return (uint32_t)rem;
}
static inline char *ml_int_to_cstr(ml_int a) {
    if (a.len == 0) { char *s = (char *)ml_xmalloc(2); s[0] = '0'; s[1] = '\0'; return s; }
    ml_int tmp = ml_int_abs(a);
    size_t cap = a.len * 11u + 4u;
    uint32_t *chunks = (uint32_t *)ml_xmalloc((cap / 8u + 4u) * sizeof(uint32_t));
    size_t nc = 0;
    while (tmp.len > 0) chunks[nc++] = ml_int_div_u32(&tmp, 1000000000u);
    ml_int_free(&tmp);
    char *out = (char *)ml_xmalloc(nc * 9u + 3u);
    size_t pos = 0;
    if (a.sign < 0) out[pos++] = '-';
    pos += (size_t)sprintf(out + pos, "%" PRIu32, chunks[nc - 1]);
    for (size_t i = nc - 1; i > 0; i--) pos += (size_t)sprintf(out + pos, "%09" PRIu32, chunks[i - 1]);
    out[pos] = '\0';
    free(chunks);
    return out;
}

/* =========================================================================
 * 3. EXACT REDUCED RATIONAL ml_rat
 * ========================================================================= */
typedef struct { ml_int num, den; } ml_rat;
static inline void ml_rat_free(ml_rat *r) { ml_int_free(&r->num); ml_int_free(&r->den); }
static inline ml_rat ml_rat_clone(ml_rat r) { ml_rat c = { ml_int_clone(r.num), ml_int_clone(r.den) }; return c; }
static inline ml_rat ml_rat_new(ml_int n, ml_int d) {
    if (d.len == 0) ml_trap("Rat division by zero");
    if (n.len == 0) { ml_rat z = { ml_int_zero(), ml_int_from_u64(1) }; return z; }
    int sgn = (n.sign == d.sign) ? 1 : -1;
    ml_int an = ml_int_abs(n), ad = ml_int_abs(d);
    ml_int g = ml_int_gcd(an, ad);
    ml_int rn = ml_int_div(an, g), rd = ml_int_div(ad, g);
    ml_int_free(&an); ml_int_free(&ad); ml_int_free(&g);
    rn.sign = sgn; rd.sign = 1;
    ml_rat r = { rn, rd }; return r;
}
static inline ml_rat ml_rat_add(ml_rat a, ml_rat b) {
    ml_int t1 = ml_int_mul(a.num, b.den), t2 = ml_int_mul(b.num, a.den);
    ml_int n = ml_int_add(t1, t2), d = ml_int_mul(a.den, b.den);
    ml_rat r = ml_rat_new(n, d);
    ml_int_free(&t1); ml_int_free(&t2); ml_int_free(&n); ml_int_free(&d);
    return r;
}
static inline ml_rat ml_rat_sub(ml_rat a, ml_rat b) {
    ml_int t1 = ml_int_mul(a.num, b.den), t2 = ml_int_mul(b.num, a.den);
    ml_int n = ml_int_sub(t1, t2), d = ml_int_mul(a.den, b.den);
    ml_rat r = ml_rat_new(n, d);
    ml_int_free(&t1); ml_int_free(&t2); ml_int_free(&n); ml_int_free(&d);
    return r;
}
static inline ml_rat ml_rat_mul(ml_rat a, ml_rat b) {
    ml_int n = ml_int_mul(a.num, b.num), d = ml_int_mul(a.den, b.den);
    ml_rat r = ml_rat_new(n, d); ml_int_free(&n); ml_int_free(&d); return r;
}
static inline ml_rat ml_rat_div(ml_rat a, ml_rat b) {
    if (b.num.len == 0) ml_trap("Rat division by zero");
    ml_int n = ml_int_mul(a.num, b.den), d = ml_int_mul(a.den, b.num);
    ml_rat r = ml_rat_new(n, d); ml_int_free(&n); ml_int_free(&d); return r;
}
static inline int ml_rat_cmp(ml_rat a, ml_rat b) {
    ml_int l = ml_int_mul(a.num, b.den), r = ml_int_mul(b.num, a.den);
    int c = ml_int_cmp(l, r); ml_int_free(&l); ml_int_free(&r); return c;
}
static inline char *ml_rat_to_cstr(ml_rat a) {
    if (a.den.len == 1 && a.den.d[0] == 1) return ml_int_to_cstr(a.num);
    char *ns = ml_int_to_cstr(a.num), *ds = ml_int_to_cstr(a.den);
    size_t nl = strlen(ns), dl = strlen(ds);
    char *out = (char *)ml_xmalloc(nl + dl + 2);
    memcpy(out, ns, nl); out[nl] = '/'; memcpy(out + nl + 1, ds, dl + 1);
    free(ns); free(ds); return out;
}

/* =========================================================================
 * 4. STRINGS & FORMATTING
 * ========================================================================= */
typedef struct { size_t len; char *data; } ml_str;
static inline ml_str ml_str_from_owned(char *s) { ml_str r = { strlen(s), s }; return r; }
static inline ml_str ml_str_lit(const char *s) {
    size_t n = strlen(s); char *c = (char *)ml_xmalloc(n + 1);
    memcpy(c, s, n + 1); ml_str r = { n, c }; return r;
}
static inline ml_str ml_str_clone(ml_str s) {
    char *c = (char *)ml_xmalloc(s.len + 1);
    memcpy(c, s.data, s.len + 1); ml_str r = { s.len, c }; return r;
}
static inline void ml_str_free(ml_str *s) { free(s->data); s->data = NULL; s->len = 0; }
static inline ml_str ml_str_cat(ml_str a, ml_str b) {
    char *c = (char *)ml_xmalloc(a.len + b.len + 1);
    memcpy(c, a.data, a.len); memcpy(c + a.len, b.data, b.len + 1);
    ml_str r = { a.len + b.len, c }; return r;
}
static inline bool ml_str_eq(ml_str a, ml_str b) {
    return a.len == b.len && memcmp(a.data, b.data, a.len) == 0;
}
static inline ml_str ml_str_i64(int64_t v) { char b[32]; sprintf(b, "%" PRId64, v); return ml_str_lit(b); }
static inline ml_str ml_str_u64(uint64_t v) { char b[32]; sprintf(b, "%" PRIu64, v); return ml_str_lit(b); }
static inline ml_str ml_str_bool(bool v) { return ml_str_lit(v ? "true" : "false"); }
static inline ml_str ml_str_f64(double v) { char b[64]; sprintf(b, "%.12g", v); return ml_str_lit(b); }
static inline ml_str ml_str_int(ml_int v) { return ml_str_from_owned(ml_int_to_cstr(v)); }
static inline ml_str ml_str_rat(ml_rat v) { return ml_str_from_owned(ml_rat_to_cstr(v)); }
static inline void ml_print(ml_str s) { fwrite(s.data, 1, s.len, stdout); }
static inline void ml_println(ml_str s) { fwrite(s.data, 1, s.len, stdout); fputc('\n', stdout); }

static inline size_t ml_chk_idx(int64_t idx, size_t len) {
    if (idx < 0 || (uint64_t)idx >= (uint64_t)len) ml_trap("array index out of bounds");
    return (size_t)idx;
}

typedef struct { size_t len, cap; bool *d; } ml_arr_bool;
static inline ml_arr_bool ml_arr_bool_rep(int64_t n, bool v) {
    if (n < 0) ml_trap("negative array length");
    ml_arr_bool a = { (size_t)n, (size_t)n, (bool *)ml_xmalloc((size_t)(n ? n : 1)) };
    for (size_t i = 0; i < (size_t)n; i++) a.d[i] = v;
    return a;
}
static inline void ml_arr_bool_push(ml_arr_bool *a, bool v) {
    if (a->len == a->cap) { a->cap = a->cap ? a->cap * 2 : 8; a->d = (bool *)ml_xrealloc(a->d, a->cap * sizeof(bool)); }
    a->d[a->len++] = v;
}

typedef struct { size_t len, cap; int64_t *d; } ml_arr_i64;
static inline void ml_arr_i64_push(ml_arr_i64 *a, int64_t v) {
    if (a->len == a->cap) { a->cap = a->cap ? a->cap * 2 : 8; a->d = (int64_t *)ml_xrealloc(a->d, a->cap * sizeof(int64_t)); }
    a->d[a->len++] = v;
}

typedef struct { size_t len, cap; ml_int *d; } ml_arr_int;
static inline ml_arr_int ml_arr_int_rep(int64_t n, ml_int v) {
    if (n < 0) ml_trap("negative array length");
    ml_arr_int a = { (size_t)n, (size_t)n, (ml_int *)ml_xmalloc((size_t)(n ? n : 1) * sizeof(ml_int)) };
    for (size_t i = 0; i < (size_t)n; i++) a.d[i] = ml_int_clone(v);
    return a;
}
static inline void ml_arr_int_push(ml_arr_int *a, ml_int v) {
    if (a->len == a->cap) { a->cap = a->cap ? a->cap * 2 : 8; a->d = (ml_int *)ml_xrealloc(a->d, a->cap * sizeof(ml_int)); }
    a->d[a->len++] = ml_int_clone(v);
}

#endif /* MATHLANG_MATHRT_H */
