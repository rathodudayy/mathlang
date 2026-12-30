/*
 * mpb_disasm.c — Canonical .mpb Inspector & VerifyReceipt JSON Printer
 * Links against frozen libmathv-c.a (read-only tool; never alters Layer 0).
 */
#include "../include/mathv_abi.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint8_t *read_all(const char *path, size_t *out_len) {
    FILE *fp = fopen(path, "rb");
    if (!fp) return NULL;
    if (fseek(fp, 0, SEEK_END) != 0) { fclose(fp); return NULL; }
    long sz = ftell(fp);
    if (sz < 0) { fclose(fp); return NULL; }
    if (fseek(fp, 0, SEEK_SET) != 0) { fclose(fp); return NULL; }
    uint8_t *buf = (uint8_t *)malloc((size_t)sz + 1u);
    if (!buf) { fclose(fp); return NULL; }
    size_t rd = (sz > 0) ? fread(buf, 1, (size_t)sz, fp) : 0;
    fclose(fp);
    if (rd != (size_t)sz) { free(buf); return NULL; }
    *out_len = rd;
    return buf;
}

static uint16_t rd16(const uint8_t *p) { return (uint16_t)p[0] | ((uint16_t)p[1] << 8); }
static uint32_t rd32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static int rd_uvar(const uint8_t *b, size_t n, size_t *pos, uint64_t *out) {
    uint64_t val = 0; uint32_t sh = 0;
    for (int i = 0; i < 10; i++) {
        if (*pos >= n) return 0;
        uint8_t c = b[(*pos)++];
        if ((i == 9 && c > 1u) || (i > 0 && c == 0u)) return 0;
        val |= ((uint64_t)(c & 0x7Fu)) << sh;
        if (!(c & 0x80u)) { *out = val; return 1; }
        sh += 7u;
    }
    return 0;
}
static void phex(const uint8_t h[32]) { for (int i = 0; i < 32; i++) printf("%02x", h[i]); }

static const char *op_name(uint8_t op) {
    switch (op) {
    case 0x01: return "DECL_DUMMY";
    case 0x02: return "PUSH_VAR";
    case 0x03: return "PUSH_TERM";
    case 0x04: return "STORE_EXPR";
    case 0x05: return "LOAD_EXPR";
    case 0x06: return "PUSH_HYP";
    case 0x07: return "STORE_PROOF";
    case 0x08: return "LOAD_PROOF";
    case 0x09: return "APPLY_AXIOM";
    case 0x0A: return "APPLY_THM";
    case 0x0B: return "CAST_CONV";
    case 0x0C: return "CONV_REFL";
    case 0x0D: return "CONV_SYM";
    case 0x0E: return "CONV_TRANS";
    case 0x0F: return "CONV_CONG";
    case 0x10: return "CONV_UNFOLD";
    case 0x11: return "END_PROOF";
    default:   return "INVALID_OP";
    }
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <proof.mpb> [spec.mspb]\n", argv[0]);
        return 2;
    }
    size_t mlen = 0;
    uint8_t *m = read_all(argv[1], &mlen);
    if (!m || mlen < MATHV_MPB_HEADER_LEN) { free(m); fprintf(stderr, "Invalid or truncated MPB1 file.\n"); return 4; }
    printf("magic        : %.4s\n", (const char *)m);
    printf("abi_version  : %u\n", (unsigned)rd16(m + 4));
    printf("flags        : %u\n", (unsigned)rd16(m + 6));
    printf("spec_hash    : "); phex(m + 8); printf("\n");
    printf("theorem_hash : "); phex(m + 40); printf("\n");
    printf("total_len    : %u (actual=%zu)\n", (unsigned)rd32(m + 72), mlen);

    size_t pos = MATHV_MPB_HEADER_LEN;
    uint64_t dcnt = 0, acnt = 0, plen = 0;
    if (!rd_uvar(m, mlen, &pos, &dcnt) || dcnt > (mlen - pos) / 32u) { free(m); printf("ERR: bad dep_hashes\n"); return 4; }
    printf("\nDirect dependency_hashes (%llu):\n", (unsigned long long)dcnt);
    for (uint64_t i = 0; i < dcnt; i++) { printf("  [%llu] ", (unsigned long long)i); phex(m + pos + i * 32u); printf("\n"); }
    pos += (size_t)dcnt * 32u;

    if (!rd_uvar(m, mlen, &pos, &acnt) || acnt > (mlen - pos) / 32u) { free(m); printf("ERR: bad axiom_hashes\n"); return 4; }
    printf("\nDirect axiom_hashes (%llu):\n", (unsigned long long)acnt);
    for (uint64_t i = 0; i < acnt; i++) { printf("  [%llu] ", (unsigned long long)i); phex(m + pos + i * 32u); printf("\n"); }
    pos += (size_t)acnt * 32u;

    if (!rd_uvar(m, mlen, &pos, &plen) || plen > mlen - pos) { free(m); printf("ERR: bad proof_len\n"); return 4; }
    printf("\nProof bytecode stream (%llu bytes):\n", (unsigned long long)plen);
    size_t end = pos + (size_t)plen;
    while (pos < end) {
        size_t off = pos;
        uint8_t op = m[pos++];
        printf("  @%-4zu 0x%02x %-12s", off, op, op_name(op));
        if (op == 0x01 || op == 0x02 || op == 0x03 || op == 0x05 ||
            op == 0x06 || op == 0x08 || op == 0x09 || op == 0x0A) {
            uint64_t a = 0;
            if (!rd_uvar(m, end, &pos, &a)) { printf(" <truncated>\n"); break; }
            printf(" %llu", (unsigned long long)a);
        } else if (op == 0x10) {
            uint64_t dc = 0;
            if (!rd_uvar(m, end, &pos, &dc)) { printf(" <truncated>\n"); break; }
            printf(" dummies=%llu [", (unsigned long long)dc);
            for (uint64_t j = 0; j < dc; j++) {
                uint64_t dv = 0;
                if (!rd_uvar(m, end, &pos, &dv)) { printf("?"); break; }
                printf("%s%llu", j ? "," : "", (unsigned long long)dv);
            }
            printf("]");
        }
        printf("\n");
    }
    if (pos != mlen) printf("TRAILING_BYTES: %zu bytes starting at offset %zu\n", mlen - pos, pos);

    int rc_exit = 0;
    if (argc >= 3) {
        size_t slen = 0;
        uint8_t *s = read_all(argv[2], &slen);
        if (!s) { free(m); fprintf(stderr, "Failed to read spec.\n"); return 2; }
        VerifyLimits lim = { 16u * 1024u * 1024u, 10000000ULL, 4096u, 0u, 16u * 1024u * 1024u };
        uint8_t *arena = (uint8_t *)malloc((size_t)lim.max_arena_bytes);
        uint8_t ax_out[1024][32], dp_out[1024][32];
        VerifyReceipt r; memset(&r, 0, sizeof(r));
        r.axiom_hashes = ax_out; r.axiom_hashes_cap = 1024;
        r.dependency_hashes = dp_out; r.dependency_hashes_cap = 1024;
        mathv_verdict_t v = mathv_verify(s, slen, m, mlen, 0u, &lim, arena, (size_t)lim.max_arena_bytes, &r);
        printf("\nVerifyReceipt:\n{\n");
        printf("  \"verdict\": \"%s\",\n  \"error_code\": %d,\n  \"error_name\": \"%s\",\n  \"error_offset\": %llu,\n",
               v == MATHV_VERDICT_ACCEPT ? "ACCEPT" : "REJECT", (int)r.error_code, mathv_error_name(r.error_code), (unsigned long long)r.error_offset);
        printf("  \"kernel_abi_version\": %u,\n  \"kernel_id\": %u,\n", (unsigned)r.kernel_abi_version, (unsigned)r.kernel_id);
        printf("  \"spec_hash\": \""); phex(r.spec_hash); printf("\",\n  \"theorem_hash\": \""); phex(r.theorem_hash); printf("\",\n  \"proof_hash\": \""); phex(r.proof_hash); printf("\",\n");
        printf("  \"axiom_hashes_len\": %u,\n  \"dependency_hashes_len\": %u,\n", (unsigned)r.axiom_hashes_len, (unsigned)r.dependency_hashes_len);
        printf("  \"step_gas_used\": %llu,\n  \"byte_size\": %llu\n}\n", (unsigned long long)r.step_gas_used, (unsigned long long)r.byte_size);
        free(arena); free(s);
        rc_exit = (v == MATHV_VERDICT_ACCEPT) ? 0 : 4;
    }
    free(m);
    return rc_exit;
}
