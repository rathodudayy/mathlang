/*
 * asan_fuzz_harness.c - Pure C11 adversarial & sanitizer fuzz harness for frozen libmathv-c.
 *
 * Build on Linux CI with ASan + UBSan:
 *   gcc -std=c11 -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined \
 *       -Wall -Wextra -Wpedantic -Werror -Ikernel/include \
 *       kernel/mathv-c/mathv_c.c kernel/mathv-c/mathv_sha256.c \
 *       tests/kernel_fuzz/asan_fuzz_harness.c -o /tmp/mathv_asan_fuzz
 *   /tmp/mathv_asan_fuzz [optional_valid.mspb optional_valid.mpb]
 *
 * Build locally on Windows (strict warnings, linked against frozen libmathv-c.a):
 *   gcc -std=c11 -O2 -Wall -Wextra -Wpedantic -Werror -Wconversion -Wshadow \
 *       -Ikernel/include tests/kernel_fuzz/asan_fuzz_harness.c \
 *       kernel/mathv-c/build/libmathv-c.a -o /tmp/mathv_fuzz.exe
 */
#include "mathv_abi.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t g_rng = 0x9E3779B97F4A7C15ULL;

static uint64_t xorshift64(void) {
    uint64_t x = g_rng;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    g_rng = x;
    return x;
}

static void init_receipt(VerifyReceipt *r, uint8_t (*ax)[32], uint8_t (*dp)[32]) {
    memset(r, 0, sizeof(*r));
    r->axiom_hashes = ax;
    r->axiom_hashes_cap = 64u;
    r->dependency_hashes = dp;
    r->dependency_hashes_cap = 64u;
}

static int read_file_all(const char *path, uint8_t **out_buf, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) return 0;
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return 0; }
    long sz = ftell(f);
    if (sz < 0 || sz > 16 * 1024 * 1024) { fclose(f); return 0; }
    if (fseek(f, 0, SEEK_SET) != 0) { fclose(f); return 0; }
    size_t n = (size_t)sz;
    uint8_t *b = (uint8_t *)malloc(n > 0 ? n : 1u);
    if (!b) { fclose(f); return 0; }
    if (n > 0 && fread(b, 1u, n, f) != n) { free(b); fclose(f); return 0; }
    fclose(f);
    *out_buf = b;
    *out_len = n;
    return 1;
}

/* Guarded check that every valid return obeys receipt invariants. */
static void check_invariants(mathv_verdict_t v, const VerifyReceipt *r, size_t mp_len) {
    if (v != MATHV_VERDICT_ACCEPT && v != MATHV_VERDICT_REJECT) {
        fprintf(stderr, "FATAL: invalid verdict %d\n", (int)v);
        exit(2);
    }
    if (v != r->verdict) {
        fprintf(stderr, "FATAL: return verdict != receipt.verdict\n");
        exit(2);
    }
    if (r->kernel_abi_version != MATHV_ABI_VERSION) {
        fprintf(stderr, "FATAL: bad kernel_abi_version %u\n", r->kernel_abi_version);
        exit(2);
    }
    if (r->kernel_id != MATHV_KERNEL_C11) {
        fprintf(stderr, "FATAL: bad kernel_id %u\n", r->kernel_id);
        exit(2);
    }
    if (v == MATHV_VERDICT_ACCEPT) {
        if (r->error_code != MATHV_OK || r->error_offset != 0u) {
            fprintf(stderr, "FATAL: ACCEPT with error_code=%d offset=%llu\n",
                    (int)r->error_code, (unsigned long long)r->error_offset);
            exit(2);
        }
        if (r->byte_size != (uint64_t)mp_len) {
            fprintf(stderr, "FATAL: ACCEPT byte_size mismatch\n");
            exit(2);
        }
    } else {
        if (r->error_code == MATHV_OK) {
            fprintf(stderr, "FATAL: REJECT with MATHV_OK\n");
            exit(2);
        }
    }
    if (!mathv_error_name(r->error_code)) {
        fprintf(stderr, "FATAL: NULL error_name for code %d\n", (int)r->error_code);
        exit(2);
    }
}

int main(int argc, char **argv) {
    enum { ARENA_SZ = 2 * 1024 * 1024 };
    uint8_t *arena = (uint8_t *)malloc(ARENA_SZ);
    if (!arena) return 3;

    uint8_t ax_buf[64][32];
    uint8_t dp_buf[64][32];
    VerifyReceipt rc;
    VerifyLimits lim = { 1024u * 1024u, 200000u, 256u, 0u, ARENA_SZ };

    uint64_t cases = 0u;
    uint64_t accepts = 0u;
    uint64_t rejects = 0u;

    /* 1. NULL argument & ABI edge cases */
    {
        uint8_t dummy[16];
        memset(dummy, 0, sizeof(dummy));
        if (mathv_abi_version() != MATHV_ABI_VERSION) return 4;
        if (mathv_kernel_id() != MATHV_KERNEL_C11) return 4;

        init_receipt(&rc, ax_buf, dp_buf);
        mathv_verdict_t v = mathv_verify(NULL, 0u, dummy, 16u, 0u, &lim, arena, ARENA_SZ, &rc);
        if (v != MATHV_VERDICT_REJECT) return 5;
        cases++; rejects++;

        init_receipt(&rc, ax_buf, dp_buf);
        v = mathv_verify(dummy, 16u, NULL, 0u, 0u, &lim, arena, ARENA_SZ, &rc);
        if (v != MATHV_VERDICT_REJECT) return 5;
        cases++; rejects++;

        init_receipt(&rc, ax_buf, dp_buf);
        v = mathv_verify(dummy, 16u, dummy, 16u, 0u, NULL, arena, ARENA_SZ, &rc);
        if (v != MATHV_VERDICT_REJECT) return 5;
        cases++; rejects++;

        init_receipt(&rc, ax_buf, dp_buf);
        v = mathv_verify(dummy, 16u, dummy, 16u, 0u, &lim, NULL, 0u, &rc);
        if (v != MATHV_VERDICT_REJECT) return 5;
        cases++; rejects++;

        /* Reserved field nonzero */
        VerifyLimits bad_lim = lim;
        bad_lim._reserved = 1u;
        init_receipt(&rc, ax_buf, dp_buf);
        v = mathv_verify(dummy, 16u, dummy, 16u, 0u, &bad_lim, arena, ARENA_SZ, &rc);
        if (v != MATHV_VERDICT_REJECT) return 5;
        cases++; rejects++;

        /* Nonzero strict_flags */
        init_receipt(&rc, ax_buf, dp_buf);
        v = mathv_verify(dummy, 16u, dummy, 16u, 1u, &lim, arena, ARENA_SZ, &rc);
        if (v != MATHV_VERDICT_REJECT) return 5;
        cases++; rejects++;
    }

    /* 2. Synthetic crafted framing / varint / opcode / DAG-bomb tests */
    {
        uint8_t sp[128];
        uint8_t mp[256];
        for (size_t op = 0u; op < 256u; op++) {
            memset(sp, 0, sizeof(sp));
            memcpy(sp, "MSP1", 4u);
            sp[4] = 1u; sp[8] = 12u;
            memset(mp, 0, sizeof(mp));
            memcpy(mp, "MPB1", 4u);
            mp[4] = 1u; mp[72] = 80u;
            mp[76] = 0u; mp[77] = 0u; mp[78] = 1u; mp[79] = (uint8_t)op;
            init_receipt(&rc, ax_buf, dp_buf);
            mathv_verdict_t v = mathv_verify(sp, 12u, mp, 80u, 0u, &lim, arena, ARENA_SZ, &rc);
            check_invariants(v, &rc, 80u);
            if (v == MATHV_VERDICT_ACCEPT) accepts++; else rejects++;
            cases++;
        }

        /* Non-canonical ULEB128 varints (leading 0x80 continuation byte) */
        for (size_t k = 0u; k < 16u; k++) {
            memset(sp, 0, sizeof(sp));
            memcpy(sp, "MSP1", 4u);
            sp[4] = 1u;
            sp[8] = (uint8_t)(12u + 2u + k);
            sp[12] = 0x80u;
            sp[13] = 0x00u;
            memset(mp, 0, sizeof(mp));
            memcpy(mp, "MPB1", 4u);
            mp[4] = 1u;
            mp[72] = 79u;
            mp[76] = 0x80u; mp[77] = 0x00u; mp[78] = 0x00u;
            init_receipt(&rc, ax_buf, dp_buf);
            mathv_verdict_t v = mathv_verify(sp, 14u + k, mp, 79u, 0u, &lim, arena, ARENA_SZ, &rc);
            check_invariants(v, &rc, 79u);
            if (v != MATHV_VERDICT_REJECT) {
                fprintf(stderr, "FATAL: non-canonical varint accepted!\n");
                return 6;
            }
            cases++; rejects++;
        }
    }

    /* 3. Optional real valid bundle: exact ACCEPT + boundary sweep + 20,000 byte mutations */
    uint8_t *v_sp = NULL, *v_mp = NULL;
    size_t v_sp_len = 0u, v_mp_len = 0u;
    if (argc >= 3 && read_file_all(argv[1], &v_sp, &v_sp_len) && read_file_all(argv[2], &v_mp, &v_mp_len)) {
        init_receipt(&rc, ax_buf, dp_buf);
        mathv_verdict_t v = mathv_verify(v_sp, v_sp_len, v_mp, v_mp_len, 0u, &lim, arena, ARENA_SZ, &rc);
        check_invariants(v, &rc, v_mp_len);
        if (v != MATHV_VERDICT_ACCEPT) {
            fprintf(stderr, "FATAL: valid input bundle rejected: %s\n", mathv_error_name(rc.error_code));
            return 7;
        }
        uint64_t exact_gas = rc.step_gas_used;
        accepts++; cases++;

        /* Exact limit boundaries: max_steps == exact_gas ACCEPT, max_steps - 1 REJECT */
        VerifyLimits l_eq = lim;
        l_eq.max_steps = exact_gas;
        init_receipt(&rc, ax_buf, dp_buf);
        v = mathv_verify(v_sp, v_sp_len, v_mp, v_mp_len, 0u, &l_eq, arena, ARENA_SZ, &rc);
        check_invariants(v, &rc, v_mp_len);
        if (v != MATHV_VERDICT_ACCEPT) { fprintf(stderr, "FATAL: exact max_steps failed\n"); return 8; }
        accepts++; cases++;

        if (exact_gas > 0u) {
            VerifyLimits l_m1 = lim;
            l_m1.max_steps = exact_gas - 1u;
            init_receipt(&rc, ax_buf, dp_buf);
            v = mathv_verify(v_sp, v_sp_len, v_mp, v_mp_len, 0u, &l_m1, arena, ARENA_SZ, &rc);
            check_invariants(v, &rc, v_mp_len);
            if (v != MATHV_VERDICT_REJECT || rc.error_code != MATHV_ERR_LIMIT_STEPS) {
                fprintf(stderr, "FATAL: max_steps-1 did not reject with LIMIT_STEPS\n");
                return 8;
            }
            rejects++; cases++;
        }

        /* Tight arena sweep: 0..2048 step 64 */
        for (size_t az = 0u; az <= 2048u; az += 64u) {
            VerifyLimits la = lim;
            la.max_arena_bytes = (uint64_t)az;
            init_receipt(&rc, ax_buf, dp_buf);
            v = mathv_verify(v_sp, v_sp_len, v_mp, v_mp_len, 0u, &la, arena, az, &rc);
            check_invariants(v, &rc, v_mp_len);
            if (v == MATHV_VERDICT_ACCEPT) accepts++; else rejects++;
            cases++;
        }

        /* Stack depth sweep: 0..32 */
        for (uint32_t sd = 0u; sd <= 32u; sd++) {
            VerifyLimits ls = lim;
            ls.max_stack_depth = sd;
            init_receipt(&rc, ax_buf, dp_buf);
            v = mathv_verify(v_sp, v_sp_len, v_mp, v_mp_len, 0u, &ls, arena, ARENA_SZ, &rc);
            check_invariants(v, &rc, v_mp_len);
            if (v == MATHV_VERDICT_ACCEPT) accepts++; else rejects++;
            cases++;
        }

        /* Trailing byte rejection */
        uint8_t *mp_tr = (uint8_t *)malloc(v_mp_len + 1u);
        if (mp_tr) {
            memcpy(mp_tr, v_mp, v_mp_len);
            mp_tr[v_mp_len] = 0x00u;
            init_receipt(&rc, ax_buf, dp_buf);
            v = mathv_verify(v_sp, v_sp_len, mp_tr, v_mp_len + 1u, 0u, &lim, arena, ARENA_SZ, &rc);
            check_invariants(v, &rc, v_mp_len + 1u);
            if (v != MATHV_VERDICT_REJECT) { fprintf(stderr, "FATAL: trailing byte accepted\n"); return 9; }
            rejects++; cases++;
            free(mp_tr);
        }

        /* 20,000 deterministic mutations across valid spec + valid mpb */
        uint8_t *ms = (uint8_t *)malloc(v_sp_len + 16u);
        uint8_t *mm = (uint8_t *)malloc(v_mp_len + 16u);
        if (!ms || !mm) return 3;
        for (size_t i = 0u; i < 20000u; i++) {
            memcpy(ms, v_sp, v_sp_len);
            memcpy(mm, v_mp, v_mp_len);
            size_t sl = v_sp_len;
            size_t ml = v_mp_len;
            uint64_t r = xorshift64();
            if ((r & 3u) == 0u) {
                /* Mutate 1-4 bytes in proof */
                size_t flips = 1u + (size_t)((r >> 2) & 3u);
                for (size_t f = 0u; f < flips; f++) {
                    size_t pos = (size_t)(xorshift64() % ml);
                    mm[pos] ^= (uint8_t)(1u << (xorshift64() & 7u));
                }
            } else if ((r & 3u) == 1u) {
                /* Mutate 1-4 bytes in spec */
                size_t flips = 1u + (size_t)((r >> 2) & 3u);
                for (size_t f = 0u; f < flips; f++) {
                    size_t pos = (size_t)(xorshift64() % sl);
                    ms[pos] ^= (uint8_t)(1u << (xorshift64() & 7u));
                }
            } else if ((r & 3u) == 2u) {
                /* Truncate proof or spec */
                if ((r & 4u) != 0u && ml > 1u) ml = (size_t)(xorshift64() % ml);
                else if (sl > 1u) sl = (size_t)(xorshift64() % sl);
            } else {
                /* Splice/extend random bytes */
                size_t ex = 1u + (size_t)(xorshift64() % 8u);
                for (size_t e = 0u; e < ex; e++) mm[ml + e] = (uint8_t)(xorshift64() & 0xFFu);
                ml += ex;
            }
            init_receipt(&rc, ax_buf, dp_buf);
            v = mathv_verify(ms, sl, mm, ml, 0u, &lim, arena, ARENA_SZ, &rc);
            check_invariants(v, &rc, ml);
            if (v == MATHV_VERDICT_ACCEPT) accepts++; else rejects++;
            cases++;
        }
        free(ms);
        free(mm);
    }

    /* 4. 30,000 pure random fuzz buffers (MSP1/MPB1 headers + pure garbage) */
    {
        uint8_t rs[512];
        uint8_t rm[512];
        for (size_t i = 0u; i < 30000u; i++) {
            size_t sl = (size_t)(xorshift64() % sizeof(rs));
            size_t ml = (size_t)(xorshift64() % sizeof(rm));
            for (size_t j = 0u; j < sl; j++) rs[j] = (uint8_t)(xorshift64() & 0xFFu);
            for (size_t j = 0u; j < ml; j++) rm[j] = (uint8_t)(xorshift64() & 0xFFu);
            if ((i & 1u) == 0u && sl >= 12u) {
                memcpy(rs, "MSP1", 4u);
                rs[4] = 1u; rs[5] = 0u; rs[6] = 0u; rs[7] = 0u;
                rs[8] = (uint8_t)(sl & 0xFFu);
                rs[9] = (uint8_t)((sl >> 8) & 0xFFu);
                rs[10] = 0u; rs[11] = 0u;
            }
            if ((i & 1u) == 0u && ml >= 76u) {
                memcpy(rm, "MPB1", 4u);
                rm[4] = 1u; rm[5] = 0u; rm[6] = 0u; rm[7] = 0u;
                rm[72] = (uint8_t)(ml & 0xFFu);
                rm[73] = (uint8_t)((ml >> 8) & 0xFFu);
                rm[74] = 0u; rm[75] = 0u;
            }
            init_receipt(&rc, ax_buf, dp_buf);
            mathv_verdict_t v = mathv_verify(rs, sl, rm, ml, 0u, &lim, arena, ARENA_SZ, &rc);
            check_invariants(v, &rc, ml);
            if (v == MATHV_VERDICT_ACCEPT) accepts++; else rejects++;
            cases++;
        }
    }

    free(v_sp);
    free(v_mp);
    free(arena);
    printf("PASS: asan_fuzz_harness completed %llu cases (accept=%llu, reject=%llu)\n",
           (unsigned long long)cases, (unsigned long long)accepts, (unsigned long long)rejects);
    return 0;
}
