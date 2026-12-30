/*
 * mathv_abi.h — MathLang Layer 0 Verification Kernel C ABI (v1)
 *
 * Pure C11, zero external dependencies (only <stdint.h> and <stddef.h>).
 * Identical ABI contract implemented by both:
 *   - libmathv-c  (pure C11, zero heap malloc, zero file I/O, native + WASM)
 *   - libmathv-rs (independent Rust twin, no_std core, native + WASM)
 *
 * CANONICAL RECEIPT EQUIVALENCE RULE:
 *   Differential fuzzing and external consensus/CI adapters compare every
 *   field of VerifyReceipt EXCEPT `kernel_id` (1 = C11, 2 = Rust):
 *     verdict, error_code, error_offset, kernel_abi_version,
 *     spec_hash, theorem_hash, proof_hash,
 *     axiom_hashes[0..len], dependency_hashes[0..len],
 *     step_gas_used, byte_size
 *   must match byte-for-byte identically across both kernels.
 *
 * DIRECT-ONLY TRUST BOUNDARY:
 *   libmathv verifies ONE proof at a time against caller-supplied canonical
 *   binary `spec_bytes` (MSP1 format). Output `axiom_hashes[]` are DIRECT
 *   axioms invoked by APPLY_AXIOM only; output `dependency_hashes[]` are
 *   DIRECT imported theorems invoked by APPLY_THM only. Transitive axiom
 *   closure is computed strictly outside Layer 0 (in .mathlang/store/ or
 *   an external adapter) using already-verified receipts of dependencies.
 */

#ifndef MATHV_ABI_H
#define MATHV_ABI_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 1. ABI & KERNEL IDENTIFIERS
 * ========================================================================= */
#define MATHV_ABI_VERSION          1U
#define MATHV_HASH_LEN             32U
#define MATHV_MPB_HEADER_LEN       76U
#define MATHV_MSP_HEADER_LEN       12U
#define MATHV_MAX_SORTS            128U
#define MATHV_MAX_BOUND_VARS       64U
#define MATHV_OPCODE_COUNT         17U

/* Kernel implementation identifiers (excluded from cross-kernel equivalence) */
#define MATHV_KERNEL_C11           1U
#define MATHV_KERNEL_RUST          2U

/* Verification strictness flags (bit 0 reserved for strict mode; 0 = default) */
#define MATHV_FLAG_STRICT_DEFAULT  0U

/* Sort modifier flags (8-bit field in MSP1 sort table) */
#define MATHV_SORT_PROVABLE        (1U << 0) /* usable as hypothesis/conclusion */
#define MATHV_SORT_STRICT          (1U << 1) /* never allowed as bound variable */
#define MATHV_SORT_FREE            (1U << 2) /* no dummy binders in def/proof   */
#define MATHV_SORT_PURE            (1U << 3) /* return sort cannot bind vars    */
#define MATHV_SORT_VALID_MASK      0x0FU

/* =========================================================================
 * 2. VERDICT & DETERMINISTIC ERROR CODES
 *    Both libmathv-c and libmathv-rs MUST return identical error_code AND
 *    error_offset for every invalid input.
 * ========================================================================= */
typedef int32_t mathv_verdict_t;
#define MATHV_VERDICT_REJECT       0
#define MATHV_VERDICT_ACCEPT       1

typedef int32_t mathv_error_t;
enum {
    MATHV_OK                       = 0,

    /* Caller / ABI / Limit errors (1..19) */
    MATHV_ERR_NULL_ARG             = 1,
    MATHV_ERR_LIMIT_BYTES          = 2,
    MATHV_ERR_LIMIT_STEPS          = 3,
    MATHV_ERR_LIMIT_STACK          = 4,
    MATHV_ERR_LIMIT_ARENA          = 5,
    MATHV_ERR_OUTPUT_CAP           = 6,
    MATHV_ERR_SPEC_REQUIRED        = 7,

    /* Framing & Canonical Encoding errors (20..39) */
    MATHV_ERR_TRUNCATED            = 20,
    MATHV_ERR_BAD_MAGIC            = 21,
    MATHV_ERR_BAD_ABI_VERSION      = 22,
    MATHV_ERR_NONZERO_FLAGS        = 23,
    MATHV_ERR_BAD_TOTAL_LEN        = 24,
    MATHV_ERR_TRAILING_BYTES       = 25,
    MATHV_ERR_NON_CANONICAL_VARINT = 26,
    MATHV_ERR_BAD_UTF8             = 27,
    MATHV_ERR_UNSORTED_TABLE       = 28,
    MATHV_ERR_DUPLICATE_HASH       = 29,
    MATHV_ERR_RESERVED_BITS        = 30,
    MATHV_ERR_UNKNOWN_OPCODE       = 31,
    MATHV_ERR_BAD_SECTION_LEN      = 32,

    /* Spec & Hash-Binding errors (40..59) */
    MATHV_ERR_SPEC_HASH_MISMATCH   = 40,
    MATHV_ERR_THM_HASH_MISMATCH    = 41,
    MATHV_ERR_TOO_MANY_SORTS       = 42,
    MATHV_ERR_BAD_SORT_FLAGS       = 43,
    MATHV_ERR_BAD_SORT_REF         = 44,
    MATHV_ERR_BAD_TERM_KIND        = 45,
    MATHV_ERR_BAD_TERM_REF         = 46,
    MATHV_ERR_TOO_MANY_BOUND_VARS  = 47,
    MATHV_ERR_BAD_DEP_MASK         = 48,
    MATHV_ERR_UNDECLARED_AXIOM     = 49,
    MATHV_ERR_UNDECLARED_DEP       = 50,
    MATHV_ERR_UNUSED_AXIOM         = 51,
    MATHV_ERR_UNUSED_DEP           = 52,
    MATHV_ERR_BAD_DECL_ORDER       = 53,
    MATHV_ERR_DEF_BAD_DUMMY        = 55,
    MATHV_ERR_BAD_DECL_KIND        = 56,

    /* Proof Execution & Soundness errors (60..89) */
    MATHV_ERR_STACK_UNDERFLOW      = 60,
    MATHV_ERR_STACK_RESIDUAL       = 61,
    MATHV_ERR_BAD_VAR_REF          = 62,
    MATHV_ERR_BAD_HYP_REF          = 63,
    MATHV_ERR_BAD_HEAP_REF         = 64,
    MATHV_ERR_UNUSED_HEAP_SLOT     = 65,
    MATHV_ERR_SORT_MISMATCH        = 66,
    MATHV_ERR_STRICT_SORT_BOUND    = 67,
    MATHV_ERR_BOUND_ARG_NOT_VAR    = 68,
    MATHV_ERR_BOUND_VAR_COLLISION  = 69,
    MATHV_ERR_DEP_DISJOINT_FAIL    = 70,
    MATHV_ERR_HYP_MISMATCH         = 71,
    MATHV_ERR_NOT_PROVABLE_SORT    = 72,
    MATHV_ERR_CONV_MISMATCH        = 73,
    MATHV_ERR_CONV_NOT_DEF         = 74,
    MATHV_ERR_CONV_OPEN            = 76,
    MATHV_ERR_CONCL_MISMATCH       = 77,
    MATHV_ERR_BAD_DUMMY_COUNT      = 78,
    MATHV_ERR_DUMMY_CAPTURE        = 79,
    MATHV_ERR_TARGET_NOT_FOUND     = 81,
    MATHV_ERR_NON_CANONICAL_BOOL   = 82,
    MATHV_ERR_PURE_SORT_BINDER     = 83
};

/* =========================================================================
 * 3. LIMITS & RECEIPT STRUCTS (fixed-layout, WASM-safe, zero malloc)
 * ========================================================================= */
typedef struct VerifyLimits {
    uint64_t max_bytes;       /* max accepted .mpb byte length             */
    uint64_t max_steps;       /* max linear node/opcode step gas allowed   */
    uint32_t max_stack_depth; /* max Expr/Proof/Conv/workstack depth       */
    uint32_t _reserved;       /* MUST be 0                                 */
    uint64_t max_arena_bytes; /* max bytes kernel may consume from arena   */
} VerifyLimits;

typedef struct VerifyReceipt {
    mathv_verdict_t verdict;              /* MATHV_VERDICT_ACCEPT or REJECT */
    mathv_error_t   error_code;           /* MATHV_OK iff ACCEPT            */
    uint32_t        kernel_abi_version;   /* MATHV_ABI_VERSION              */
    uint32_t        kernel_id;            /* MATHV_KERNEL_C11 or RUST       */
    uint64_t        error_offset;         /* failing byte offset (0 if OK)  */

    uint8_t         spec_hash[MATHV_HASH_LEN];
    uint8_t         theorem_hash[MATHV_HASH_LEN];
    uint8_t         proof_hash[MATHV_HASH_LEN];

    /* Direct-only axioms used via APPLY_AXIOM (strictly sorted asc) */
    uint8_t       (*axiom_hashes)[MATHV_HASH_LEN];
    uint32_t        axiom_hashes_cap;
    uint32_t        axiom_hashes_len;

    /* Direct-only imported theorems used via APPLY_THM (strictly sorted asc) */
    uint8_t       (*dependency_hashes)[MATHV_HASH_LEN];
    uint32_t        dependency_hashes_cap;
    uint32_t        dependency_hashes_len;

    uint64_t        step_gas_used;
    uint64_t        byte_size;
} VerifyReceipt;

/* =========================================================================
 * 4. FROZEN LAYER 0 ENTRYPOINTS (zero heap allocation, zero I/O)
 *
 * `spec_bytes` MUST be the canonical binary MSP1 spec blob (mandatory).
 * `libmathv` hashes `spec_bytes` directly as:
 *   spec_hash = SHA-256("MATHLANG\x01SPEC" || spec_bytes)
 * and rejects with MATHV_ERR_SPEC_HASH_MISMATCH if it differs from
 * `mpb_bytes` header.spec_hash.
 * ========================================================================= */
mathv_verdict_t mathv_verify(
    const uint8_t      *spec_bytes,
    size_t              spec_len,
    const uint8_t      *mpb_bytes,
    size_t              mpb_len,
    uint32_t            strict_flags,
    const VerifyLimits *limits,
    uint8_t            *arena,
    size_t              arena_len,
    VerifyReceipt      *out_receipt
);

uint32_t    mathv_abi_version(void);
uint32_t    mathv_kernel_id(void);
const char *mathv_error_name(mathv_error_t error_code);

#ifdef __cplusplus
}
#endif

#endif /* MATHV_ABI_H */
