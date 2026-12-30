/* mathv_cli.c — Thin CLI wrapper over frozen zero-IO libmathv-c */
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

static void print_hex(const uint8_t h[32]) {
    for (int i = 0; i < 32; i++) printf("%02x", h[i]);
}

static void print_json(const VerifyReceipt *r) {
    printf("{\n");
    printf("  \"verdict\": \"%s\",\n", r->verdict == MATHV_VERDICT_ACCEPT ? "ACCEPT" : "REJECT");
    printf("  \"error_code\": %d,\n", (int)r->error_code);
    printf("  \"error_name\": \"%s\",\n", mathv_error_name(r->error_code));
    printf("  \"error_offset\": %llu,\n", (unsigned long long)r->error_offset);
    printf("  \"kernel_abi_version\": %u,\n", (unsigned)r->kernel_abi_version);
    printf("  \"kernel_id\": %u,\n", (unsigned)r->kernel_id);
    printf("  \"spec_hash\": \""); print_hex(r->spec_hash); printf("\",\n");
    printf("  \"theorem_hash\": \""); print_hex(r->theorem_hash); printf("\",\n");
    printf("  \"proof_hash\": \""); print_hex(r->proof_hash); printf("\",\n");
    printf("  \"axiom_hashes\": [");
    for (uint32_t i = 0; i < r->axiom_hashes_len; i++) {
        printf("%s\"", i ? ", " : ""); print_hex(r->axiom_hashes[i]); printf("\"");
    }
    printf("],\n  \"dependency_hashes\": [");
    for (uint32_t i = 0; i < r->dependency_hashes_len; i++) {
        printf("%s\"", i ? ", " : ""); print_hex(r->dependency_hashes[i]); printf("\"");
    }
    printf("],\n  \"step_gas_used\": %llu,\n", (unsigned long long)r->step_gas_used);
    printf("  \"byte_size\": %llu\n", (unsigned long long)r->byte_size);
    printf("}\n");
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <spec.mspb> <proof.mpb> [--json] [--max-steps N] [--max-stack N] [--max-arena N]\n", argv[0]);
        return 2;
    }
    VerifyLimits lim = { 16u * 1024u * 1024u, 10000000ULL, 4096u, 0u, 16u * 1024u * 1024u };
    int as_json = 0;
    for (int i = 3; i < argc; i++) {
        if (strcmp(argv[i], "--json") == 0) as_json = 1;
        else if (strcmp(argv[i], "--max-steps") == 0 && i + 1 < argc) lim.max_steps = strtoull(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--max-stack") == 0 && i + 1 < argc) lim.max_stack_depth = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--max-arena") == 0 && i + 1 < argc) lim.max_arena_bytes = strtoull(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--max-bytes") == 0 && i + 1 < argc) lim.max_bytes = strtoull(argv[++i], NULL, 10);
        else { fprintf(stderr, "Unknown arg: %s\n", argv[i]); return 2; }
    }
    size_t slen = 0, mlen = 0;
    uint8_t *sbuf = read_all(argv[1], &slen);
    uint8_t *mbuf = read_all(argv[2], &mlen);
    if (!sbuf || !mbuf) { free(sbuf); free(mbuf); fprintf(stderr, "Failed to read input files.\n"); return 2; }
    uint8_t *arena = (uint8_t *)malloc((size_t)lim.max_arena_bytes);
    uint8_t ax_out[1024][32], dp_out[1024][32];
    if (!arena) { free(sbuf); free(mbuf); fprintf(stderr, "OOM arena.\n"); return 2; }

    VerifyReceipt r; memset(&r, 0, sizeof(r));
    r.axiom_hashes = ax_out; r.axiom_hashes_cap = 1024;
    r.dependency_hashes = dp_out; r.dependency_hashes_cap = 1024;

    mathv_verdict_t v = mathv_verify(sbuf, slen, mbuf, mlen, 0u, &lim, arena, (size_t)lim.max_arena_bytes, &r);
    if (as_json) print_json(&r);
    else {
        printf("%s (%s) offset=%llu gas=%llu bytes=%llu axioms=%u deps=%u\n",
               v == MATHV_VERDICT_ACCEPT ? "ACCEPT" : "REJECT",
               mathv_error_name(r.error_code),
               (unsigned long long)r.error_offset,
               (unsigned long long)r.step_gas_used,
               (unsigned long long)r.byte_size,
               (unsigned)r.axiom_hashes_len,
               (unsigned)r.dependency_hashes_len);
    }
    free(arena); free(sbuf); free(mbuf);
    return (v == MATHV_VERDICT_ACCEPT) ? 0 : 4;
}
