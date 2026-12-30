/* mathv_sha256.h — Self-contained zero-allocation FIPS 180-4 SHA-256 */
#ifndef MATHV_SHA256_H
#define MATHV_SHA256_H

#include <stddef.h>
#include <stdint.h>

typedef struct MathvSha256 {
    uint32_t h[8];
    uint64_t total_len;
    uint8_t  buf[64];
    size_t   buf_len;
} MathvSha256;

void mathv_sha256_init(MathvSha256 *ctx);
void mathv_sha256_update(MathvSha256 *ctx, const uint8_t *data, size_t len);
void mathv_sha256_final(MathvSha256 *ctx, uint8_t out[32]);

#endif /* MATHV_SHA256_H */
