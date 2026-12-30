/* fuzz_driver_c.c — Fast batch stdin/stdout driver linked to frozen libmathv-c.a */
#include "../../kernel/include/mathv_abi.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

static uint32_t rd32(FILE *fp, int *ok) {
    uint8_t b[4]; if (fread(b, 1, 4, fp) != 4) { *ok = 0; return 0; }
    return (uint32_t)b[0] | ((uint32_t)b[1]<<8) | ((uint32_t)b[2]<<16) | ((uint32_t)b[3]<<24);
}
static uint64_t rd64(FILE *fp, int *ok) {
    uint32_t lo = rd32(fp, ok), hi = rd32(fp, ok);
    return (uint64_t)lo | ((uint64_t)hi << 32);
}
static void ph(const uint8_t h[32]) { for (int i = 0; i < 32; i++) printf("%02x", h[i]); }

int main(void) {
#ifdef _WIN32
    _setmode(_fileno(stdin), _O_BINARY);
#endif
    static uint8_t arena[4u * 1024u * 1024u];
    static uint8_t ax_out[256][32], dp_out[256][32];
    uint8_t *sbuf = NULL, *mbuf = NULL;
    for (;;) {
        int ok = 1;
        uint32_t slen = rd32(stdin, &ok);
        if (!ok) break;
        uint32_t mlen = rd32(stdin, &ok);
        uint64_t max_bytes = rd64(stdin, &ok);
        uint64_t max_steps = rd64(stdin, &ok);
        uint32_t max_stack = rd32(stdin, &ok);
        uint64_t max_arena = rd64(stdin, &ok);
        if (!ok) break;
        sbuf = (uint8_t *)malloc(slen + 1u);
        mbuf = (uint8_t *)malloc(mlen + 1u);
        if (!sbuf || !mbuf) { free(sbuf); free(mbuf); return 2; }
        if (slen > 0 && fread(sbuf, 1, slen, stdin) != slen) { free(sbuf); free(mbuf); return 2; }
        if (mlen > 0 && fread(mbuf, 1, mlen, stdin) != mlen) { free(sbuf); free(mbuf); return 2; }

        VerifyLimits lim = { max_bytes, max_steps, max_stack, 0u, max_arena };
        VerifyReceipt r; memset(&r, 0, sizeof(r));
        r.axiom_hashes = ax_out; r.axiom_hashes_cap = 256;
        r.dependency_hashes = dp_out; r.dependency_hashes_cap = 256;
        mathv_verify(sbuf, slen, mbuf, mlen, 0u, &lim, arena, sizeof(arena), &r);
        printf("%d %d %llu %llu %llu ", r.verdict, r.error_code,
               (unsigned long long)r.error_offset,
               (unsigned long long)r.step_gas_used,
               (unsigned long long)r.byte_size);
        ph(r.spec_hash); putchar(' '); ph(r.theorem_hash); putchar(' '); ph(r.proof_hash);
        printf(" %u ", (unsigned)r.axiom_hashes_len);
        if (r.axiom_hashes_len == 0) putchar('-');
        else for (uint32_t i = 0; i < r.axiom_hashes_len; i++) { if (i) putchar(','); ph(r.axiom_hashes[i]); }
        printf(" %u ", (unsigned)r.dependency_hashes_len);
        if (r.dependency_hashes_len == 0) putchar('-');
        else for (uint32_t i = 0; i < r.dependency_hashes_len; i++) { if (i) putchar(','); ph(r.dependency_hashes[i]); }
        putchar('\n');
        free(sbuf); free(mbuf); sbuf = NULL; mbuf = NULL;
    }
    return 0;
}
