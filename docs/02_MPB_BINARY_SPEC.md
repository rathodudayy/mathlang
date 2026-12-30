# 02 - Canonical `.mpb` / `.mspb` Binary Formats & Verification ABI (v1)

**Status:** Frozen Spec (v1) · **ABI Header:** [`kernel/include/mathv_abi.h`](../kernel/include/mathv_abi.h)

> **Reading guide:** This document specifies the exact byte layout of `MSP1` spec blobs, `MPB1` proof files, all 17 primitive opcodes (`0x01`-`0x11`), deterministic gas rules, and `VerifyReceipt` cross-kernel equality.

---

## 1. Non-Malleability & Anti-DoS Invariants

1. **Exact byte framing:** Both `spec_bytes` (`MSP1`) and `mpb_bytes` (`MPB1`) enforce `header.total_len == len`. Zero trailing bytes allowed (`MATHV_ERR_TRAILING_BYTES`).
2. **Minimal canonical ULEB128:** Every variable-length unsigned integer (`uvar`) uses minimal little-endian base-128 (max 10 bytes, final byte `<= 0x01`, no redundant leading `0x80` continuation bytes → `MATHV_ERR_NON_CANONICAL_VARINT`).
3. **Zero reserved bits:** `header.flags == 0`, `VerifyLimits._reserved == 0`, sort flag upper bits `0xF0 == 0`, boolean fields strictly `0` or `1`.
4. **No padding / no `NOP`:** Opcodes `0x00` and `0x12..0xFF` are strictly invalid (`MATHV_ERR_UNKNOWN_OPCODE`).
5. **Strictly sorted hash tables:** `dep_hashes[]` and `axiom_hashes[]` MUST be strictly ascending raw unsigned 32-byte lexicographic order (`MATHV_ERR_UNSORTED_TABLE`, `MATHV_ERR_DUPLICATE_HASH`).
6. **Exact usage accounting:** Every declared `dep_hash`, `axiom_hash`, `expr_heap` slot, and `proof_heap` slot MUST be used at least once.
7. **Strict UTF-8:** All `sort_id` and `nominal_tag` strings must be valid minimal UTF-8 with no NUL bytes (`MATHV_ERR_BAD_UTF8`).
8. **Mandatory Arena Hash-Consing (DAG-Explosion DoS Defense):**
   - `libmathv` stores every `Expr` node in an arena-allocated **hash-consed table** keyed by `(sort_idx, is_var, var_or_term, deps, arg_count, arg_ids[0..arg_count-1])`.
   - Structurally identical expressions share **one canonical `expr_id: uint32_t`**, making equality checks (`CONV_REFL`, `APPLY_AXIOM`, `APPLY_THM`, `END_PROOF`) **$O(1)$ integer comparisons**.
   - **Substitution & unfolding MUST be iterative (explicit arena workstack) and memoized by `expr_id`** so a tiny `STORE_EXPR`/`LOAD_EXPR` DAG representing a $2^{50}$-node tree is processed in $O(U)$ unique nodes - never exponential time or C call-stack overflow.
9. **Linear Gas Accounting:** `step_gas_used` charges **1 gas per node allocated/interned/visited/substituted** (never a flat `1` gas for $O(N)$ work), deterministically enforcing `max_steps` before memory/CPU exhaustion.

---

## 2. Canonical Binary Spec Blob (`spec_bytes`, `"MSP1"`)

Layer 0 takes `spec_bytes` **directly from the caller** (zero text parsing inside `libmathv`), hashes it verbatim as `spec_hash = SHA-256("MATHLANG\x01SPEC" || spec_bytes)`, and rejects with `MATHV_ERR_SPEC_HASH_MISMATCH` if it differs from `.mpb`'s `header.spec_hash`.

### 2.1 `MSP1` Header (12 bytes)
| Offset | Size | Field | Rule |
|---|---|---|---|
| `0` | `4` | `magic` | Exact ASCII `"MSP1"` (`0x4D 0x53 0x50 0x31`) |
| `4` | `2` | `abi_version` | `u16le`, MUST equal `1` |
| `6` | `2` | `flags` | `u16le`, MUST equal `0` |
| `8` | `4` | `total_len` | `u32le`, MUST equal exact `spec_len` |

### 2.2 `MSP1` Declarations
```text
spec_decl_count: uvar
spec_decls[0..spec_decl_count-1]:
  decl_kind: u8
    1 = SORT        : flags: u8, id_len: uvar, id_utf8[id_len]
    2 = PRIM_TERM   : ret_sort_idx: uvar, ret_deps: u64le,
                      binder_count: uvar, binders[],
                      tag_len: uvar, tag_utf8[tag_len]
    3 = DEF         : ret_sort_idx: uvar, ret_deps: u64le,
                      binder_count: uvar, binders[],
                      dummy_count: uvar, dummy_sort_idx[dummy_count],
                      body: ExprBin
    4 = AXIOM       : binder_count: uvar, binders[],
                      hyp_count: uvar, hyps: ExprBin[hyp_count],
                      concl: ExprBin
    5 = IMPORT_THM  : binder_count: uvar, binders[],
                      hyp_count: uvar, hyps: ExprBin[hyp_count],
                      concl: ExprBin
    6 = TARGET_THM  : binder_count: uvar, binders[],
                      hyp_count: uvar, hyps: ExprBin[hyp_count],
                      concl: ExprBin
```
Where:
```text
binder  = is_bound: u8 (0|1), sort_idx: uvar, dep_mask: u64le (0 if is_bound==1)
ExprBin = 0x00, var_idx: uvar
        | 0x01, term_idx: uvar, arg_count: uvar, args: ExprBin[arg_count]
```
**Constraints:**
- Exactly **one** `TARGET_THM` MUST appear, and it MUST be the **last** declaration.
- `IMPORT_THM` carries **NO** self-reported axiom closure. Transitive axioms are computed strictly outside Layer 0 in `.mathlang/store/` from each imported theorem's own verified `VerifyReceipt`.
- `SORT` count `<= 128`; bound vars per declaration (incl. dummies) `<= 64`; strictly acyclic references only.
- Dummy sorts in `DEF` and `DECL_DUMMY` may NOT carry `MATHV_SORT_STRICT` or `MATHV_SORT_FREE` (syntactic MM0 rule: all other sorts are assumed inhabited).

---

## 3. Canonical Binary Proof File (`mpb_bytes`, `"MPB1"`)

### 3.1 Fixed Header (76 bytes)
| Offset | Size | Field | Rule |
|---|---|---|---|
| `0` | `4` | `magic` | Exact ASCII `"MPB1"` (`0x4D 0x50 0x42 0x31`) |
| `4` | `2` | `abi_version` | `u16le`, MUST equal `1` |
| `6` | `2` | `flags` | `u16le`, MUST equal `0` |
| `8` | `32` | `spec_hash` | MUST equal `SHA-256("MATHLANG\x01SPEC" \|\| spec_bytes)` |
| `40` | `32` | `theorem_hash` | MUST equal alpha-normalized structural SHA-256 of `TARGET_THM` |
| `72` | `4` | `total_len` | `u32le`, MUST equal exact `mpb_len` |

### 3.2 Section 1 - Direct Dependency Hashes (`dep_hashes`)
```text
dep_count: uvar
dep_hashes[0..dep_count-1]: [32]u8   (strictly ascending, no duplicates)
```
Exact set of **direct** `IMPORT_THM` hashes invoked by `APPLY_THM`. Every listed hash must be used >= 1 time.

### 3.3 Section 2 - Direct Axiom Hashes (`axiom_hashes`)
```text
axiom_count: uvar
axiom_hashes[0..axiom_count-1]: [32]u8   (strictly ascending, no duplicates)
```
Exact set of **direct** `AXIOM` hashes invoked by `APPLY_AXIOM` only. Every listed hash must be used >= 1 time.

### 3.4 Section 3 - Proof Bytecode Stream
```text
proof_len: uvar
proof_bytes[proof_len]   (must end at exact byte offset header.total_len)
```

---

## 4. `.mpb` Primitive Opcode Table (17 Opcodes: `0x01`-`0x11`)

**Zero domain-specific opcodes.** Opcodes `0x00` and `0x12..0xFF` are rejected.

| Opcode | Mnemonic | Operands (`uvar`) | Stack Effect & Verification Rule | Linear Gas |
|---|---|---|---|---:|
| `0x01` | `DECL_DUMMY` | `sort_idx` | Allocate fresh local bound variable (not `strict`, not `free`, max 64 bound slots). | `1` |
| `0x02` | `PUSH_VAR` | `var_idx` | `Expr: -> e`. Intern/push local variable `var_idx`. | `1` |
| `0x03` | `PUSH_TERM` | `term_idx` | `Expr: a_0..a_{m-1} -> T(a)`. Check sorts, bound singletons & distinctness, `dep_mask`; hash-cons `T(a)`. | `1 + m` |
| `0x04` | `STORE_EXPR` | *(none)* | `Expr: e ->`. Pop `expr_id` into `expr_heap[next++]` (`used = 0`). | `1` |
| `0x05` | `LOAD_EXPR` | `slot` | `Expr: -> heap[slot]`. Push `expr_heap[slot]`; set `used = 1`. | `1` |
| `0x06` | `PUSH_HYP` | `hyp_idx` | `Proof: -> target.hyps[hyp_idx]`. | `1` |
| `0x07` | `STORE_PROOF` | *(none)* | `Proof: p ->`. Pop `expr_id` into `proof_heap[next++]` (`used = 0`). | `1` |
| `0x08` | `LOAD_PROOF` | `slot` | `Proof: -> proof_heap[slot]`. Push `proof_heap[slot]`; set `used = 1`. | `1` |
| `0x09` | `APPLY_AXIOM` | `spec_axiom_idx` | Pop `|binders|` substitution `expr_id`s; check sorts/bound-distinctness/`dep_mask`; memoized iterative subst on `hyps` & `concl`; pop matching `Proof` IDs (`O(1)` compare); push `concl` ID; mark direct axiom hash used. | `2 + |sub| + |hyps| + subst_nodes_visited` |
| `0x0A` | `APPLY_THM` | `spec_import_idx` | Same as `APPLY_AXIOM` using `IMPORT_THM`; mark direct `dep_hash` used. | `2 + |sub| + |hyps| + subst_nodes_visited` |
| `0x0B` | `CAST_CONV` | *(none)* | Pop `target_e` from `Expr` (`provable` sort) and `proved_p` from `Proof`; same sort; push `target_e` to `Proof` and `(proved_p ≡ target_e)` to `Conv`. | `2` |
| `0x0C` | `CONV_REFL` | *(none)* | Pop `(lhs ≡ rhs)` from `Conv`; succeed iff `lhs_id == rhs_id` (`O(1)`). | `1` |
| `0x0D` | `CONV_SYM` | *(none)* | Pop `(lhs ≡ rhs)` from `Conv`; push `(rhs ≡ lhs)`. | `1` |
| `0x0E` | `CONV_TRANS` | *(none)* | Pop `mid` from `Expr` and `(lhs ≡ rhs)` from `Conv` (same sort); push `(lhs ≡ mid)` then `(mid ≡ rhs)`. | `2` |
| `0x0F` | `CONV_CONG` | *(none)* | Pop `(T(a) ≡ T(b))` from `Conv` (same `term_idx`); push `(a_i ≡ b_i)` for `i = m-1..0`. | `1 + m` |
| `0x10` | `CONV_UNFOLD` | `dummy_count`, `dummy_vars[dummy_count]` | Pop `(D(a) ≡ rhs)` (`D` must be `DEF`); verify `dummy_vars` are pairwise distinct bound vars of matching sorts, disjoint from bound vars in `a` AND free vars (`dep_mask`) of `a`; memoized iterative subst of `D.body`; push `(unfolded ≡ rhs)`. | `2 + r + subst_nodes_visited` |
| `0x11` | `END_PROOF` | *(none)* | Must be at exact EOF of `proof_bytes`. Checks: `Expr == 0`, `Conv == 0`, `Proof == [target.concl_id]`, all declared `dep_hashes[]` & `axiom_hashes[]` used, all `expr_heap`/`proof_heap` slots used. | `1` |

*(Preamble gas: `1` gas per `MSP1` declaration + `1` gas per `ExprBin` node interned during spec validation + `1` gas per hash entry checked in `dep_hashes`/`axiom_hashes`.)*

### Canonical `subst_nodes_visited` Gas Formula
During iterative memoized substitution over a spec/def DAG expression `root`:
- Each **unique** DAG node `u` visited by the workstack charges **`1 + u.arg_count`** gas (once per `subst` call when `memo[u]` is populated; `1` gas on each subsequent DAG-shared hit).
- Because both `libmathv-c` and `libmathv-rs` traverse `hyps[0..hyp_count-1]` then `concl` in the exact same order, `step_gas_used` matches identically across both kernels.

---

## 5. `VerifyReceipt` & Canonical Equivalence

Defined in [`kernel/include/mathv_abi.h`](../kernel/include/mathv_abi.h) (`MATHV_ABI_VERSION = 1`).
Added in M0 patch: **`uint64_t error_offset;`** (exact byte offset of rejection in `spec_bytes` or `mpb_bytes`; `0` on `ACCEPT`).

**Cross-kernel equality rule:** Comparing receipts from `libmathv-c` (`kernel_id = 1`) and `libmathv-rs` (`kernel_id = 2`) **ignores `kernel_id`** and asserts exact byte-for-byte equality on every other field:
`verdict`, `error_code`, `error_offset`, `kernel_abi_version`, `spec_hash`, `theorem_hash`, `proof_hash`, `axiom_hashes[0..len]`, `dependency_hashes[0..len]`, `step_gas_used`, `byte_size`.

### WASM Target Notes
- Both `libmathv-c` and `libmathv-rs` compile to standalone `wasm32` libraries with zero WASI imports; caller passes linear-memory slices for `spec_bytes`, `mpb_bytes`, `arena`, and `out_receipt`.
