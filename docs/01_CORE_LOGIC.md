# 01 - MathLang Core Logic & Structural Hashing (Layer 0)

**Status:** Frozen Spec (v1) · **Dependencies:** None (standalone, zero Lean dependency)

> **Reading guide:** Start with [AUDIT.md](AUDIT.md) for a quick overview of the two-lock trust model. This document defines the exact foundational rules implemented identically by `libmathv-c` and `libmathv-rs`.

---

## 1. Design Philosophy: Iron Trust Wall

MathLang separates **proof checking** from **proof authoring and computation** (the Metamath Zero / MM0 model):

- **Layer 0 (`libmathv-c` & `libmathv-rs`)** is a small, frozen, foundational proof checker (pure C11 + independent Rust `no_std`-core twin). It performs **zero** file I/O, **zero** heap `malloc`, **zero** wall-clock calls, and **zero** text parsing.
- **Layer 0 contains NO domain-specific rules.** There is no `POLY_ZERO`, `CHAMBER_CEILING`, `BALL_INEQ`, matrix solver, or BigInt shortcut inside `libmathv`. All mathematical domains - including arithmetic, modular theory, analysis, and `std/gps` - live strictly in `.mspec`/`.math` libraries built from Layer 0 primitives.

---

## 2. File Separation

| Extension | Role | Trust Level |
|---|---|---|
| `.mspec` | Contract / specification: sorts, primitive term constructors, conservative definitions, axioms, imports, and target theorem statements (ZERO proofs) | Contract input (hashed to `spec_hash`) |
| `.math` | Source: proofs, tactics, helper lemmas, `pure fn`, and `fn` executable code | Completely untrusted |
| `.mpb` | Canonical, non-malleable, base-2 binary proof bytecode emitted by `mathc` | Verified by Layer 0 (`libmathv-c` + `libmathv-rs`) |

---

## 3. Sorts & Sort Modifier Flags

A MathLang specification declares up to `128` sorts (`sort_idx` in `0..127`). Each sort carries an 8-bit `flags` field; upper bits `0xF0` MUST be `0`:

| Bit | Flag | Constant | Soundness Rule |
|---|---|---|---|
| `0x01` | `provable` | `MATHV_SORT_PROVABLE` | Expressions of this sort may appear as theorem/axiom hypotheses, conclusions, and on the `Proof` stack. |
| `0x02` | `strict` | `MATHV_SORT_STRICT` | Variables of this sort may **never** be declared as bound variables in any binder, `def`, `axiom`, `theorem`, or `DECL_DUMMY`. |
| `0x04` | `free` | `MATHV_SORT_FREE` | Dummy bound variables of this sort may **never** be introduced in a `def` body or `DECL_DUMMY` (prevents assuming an empty sort is inhabited). |
| `0x08` | `pure` | `MATHV_SORT_PURE` | A term constructor whose return sort is `pure` may **not** declare bound-variable binders or have arguments with non-zero `dep_mask` (prevents syntactic binding leakage). |

### Sort Inhabitation Rule (Purely Syntactic - MM0 Model)
Consistent with Metamath Zero, **all non-`strict` sorts are assumed inhabited** unless marked `free`:
- A `def` body or `DECL_DUMMY` may introduce a dummy bound variable of sort `s` **iff** `s` has neither `MATHV_SORT_STRICT` nor `MATHV_SORT_FREE`.
- This rule is purely syntactic and fixed inside Layer 0 (no witness-search heuristic required). Sorts intended to allow empty models MUST be marked `free`.

---

## 4. Binders, Free vs. Bound Variables & Dependency Masks

Every `term`, `def`, `axiom`, and `theorem` has an ordered parameter list `b_0, ..., b_{k-1}`:

- **Bound variable binder** `(is_bound = 1, sort_idx, dep_mask = 0)`:
  - `sort_idx` MUST NOT have `MATHV_SORT_STRICT`.
  - Assigned the next sequential bound-slot bit `slot` in `0..63` (max **64** bound variables per declaration, including dummies in a `def` or `DECL_DUMMY` inside a proof).
- **Free (meta) variable binder** `(is_bound = 0, sort_idx, dep_mask)`:
  - May have any sort (including `strict` sorts like `prop`).
  - `dep_mask` is a 64-bit mask where bit `j` may be `1` **only if** `j` corresponds to an **earlier** bound-variable slot in the same declaration.
  - Interpretation: free parameter `v` is permitted to mention bound variable `slot j` **iff** `(v.dep_mask >> j) & 1 == 1`. Any bound slot NOT in `v.dep_mask` is strictly **disjoint** from `v`.

### Local Expression Dependency Computation
Every expression node `e` on the verifier's `Expr` stack carries `(sort_idx, deps: u64, is_var: bool, var_idx)`:
- **Variable `v_i`**:
  - If `v_i` is bound with slot `s`: `deps(v_i) = (1ULL << s)`.
  - If `v_i` is free with mask `m`: `deps(v_i) = m`.
- **Compound term `T(e_0, ..., e_{m-1})`** (where `T` has binders `p_0..p_{m-1}` and `ret_deps`):
  1. For every `i`, `e_i.sort_idx == p_i.sort_idx`.
  2. For every bound parameter `p_i`:
     - `e_i` MUST be a **single local bound variable** (`e_i.is_var && local[e_i.var_idx].is_bound`).
     - Let `map[slot(p_i)] = local[e_i.var_idx].bound_slot`.
     - All mapped slots `map[slot(p_i)]` MUST be **pairwise distinct** (prevents accidental variable aliasing/capture).
  3. For every free parameter `p_a`:
     - Compute `allowed_i = expand(p_a.dep_mask, map)` (the union of `1ULL << map[s]` for every `s` set in `p_a.dep_mask`).
     - Compute `forbidden_i = all_bound_params_mapped & ~allowed_i` (every bound parameter of `T` NOT permitted inside `p_a`).
     - **Disjointness check:** `(e_a.deps & forbidden_i) == 0`. Otherwise reject with `MATHV_ERR_DEP_DISJOINT_FAIL`.
  4. **Result dependency mask:**
     ```text
     deps(T(e_0..e_{m-1})) =
         UNION over free params p_a of (e_a.deps & ~expand(p_a.dep_mask, map))
         UNION expand(T.ret_deps, map)
     ```
     *Note:* Any bound parameter `p_i` appearing in `p_a.dep_mask` is treated as **bound** (scoped out) for `e_a`, while any enclosing bound variable `z` not bound by `T` propagates outward.

---

## 5. Declarations: Terms, Conservative Definitions, Axioms, Theorems

All declarations form a strict **acyclic DAG** - forward references and recursion are rejected (`MATHV_ERR_BAD_DECL_ORDER`).

1. **Primitive Term (`term`, `kind = 0`)**:
   - Signature: `(binders[], ret_sort, ret_deps, nominal_tag)`.
   - If `ret_sort` has `pure`, `binders` must have 0 bound variables and all `dep_mask == 0`.
2. **Conservative Definition (`def`, `kind = 1`)**:
   - Signature: `(binders[], ret_sort, ret_deps, dummy_sorts[], body_expr)`.
   - `body_expr` is typed using `binders[]` followed by `dummy_sorts[]` (each dummy is a bound variable; total bound slots `<= 64`).
   - Every dummy sort must satisfy the **Sort Inhabitation Rule** (§3).
   - `body_expr.sort_idx == ret_sort`.
   - `body_expr` may only reference earlier terms/defs (strictly acyclic - guarantees strong normalization and conservativity).
   - **No leakage of dummies:** `(body_expr.deps & dummy_mask) == 0`, and `(body_expr.deps & ~declared_ret_deps) == 0`.
   - Definitions introduce **zero new axioms**.
3. **Axiom (`axiom`)**:
   - Signature: `(binders[], hyps[], concl)`.
   - Every `h` in `hyps[]` and `concl` must have a `MATHV_SORT_PROVABLE` sort.
4. **Theorem (`theorem`)**:
   - Signature: `(binders[], hyps[], concl, declared_axiom_closure[])`.
   - Every `h` in `hyps[]` and `concl` must have a `MATHV_SORT_PROVABLE` sort.
   - A `.mpb` file proves one target theorem using `APPLY_AXIOM`, `APPLY_THM`, `PUSH_HYP`, and conversion opcodes (`CAST_CONV`, `CONV_*`).

### Substitution Soundness in `APPLY_AXIOM` / `APPLY_THM`
When applying a statement `S` with binders `p_0..p_{k-1}` to expressions `e_0..e_{k-1}`:
1. Sorts match: `e_i.sort_idx == p_i.sort_idx`.
2. Every bound `p_i` maps to a single local bound variable; all mapped slots are **pairwise distinct**.
3. For every free `p_a`, every bound `p_i` **not** in `p_a.dep_mask` must satisfy `(e_a.deps & (1ULL << map[slot(p_i)])) == 0`.
4. Substitution `subst(expr, e[])` replaces bound variable `p_i` by `e_i` and free variable `p_a` by `e_a` structurally (capture-free by rules 2 & 3).
5. **Direct-only axiom boundary (Layer 0 never trusts transitive claims):** `libmathv` verifies ONE proof at a time and therefore tracks and outputs **only** direct `axiom_hashes` (from `APPLY_AXIOM`) and direct `dependency_hashes` (from `APPLY_THM`). An untrusted `.mpb` can NEVER declare transitive axioms on behalf of imported theorems. Full transitive axiom closure is computed strictly outside Layer 0 inside `.mathlang/store/` (and any external adapter/ledger) by inspecting the already-verified `VerifyReceipt` of each `dependency_hash` (see `05_CLI_AND_STORE.md`).

### Conversion & `CONV_UNFOLD` Capture-Avoidance Hygiene
- A `CONV_UNFOLD` step rewrites `D(a_0..a_{m-1})` to `body(D)[a/binders, dummy_vars/dummies]` using explicit local bound variables `dummy_vars[0..r-1]`.
- `libmathv` MUST reject (`MATHV_ERR_DUMMY_CAPTURE` / `MATHV_ERR_BOUND_VAR_COLLISION` / `MATHV_ERR_SORT_MISMATCH`) unless **all** of the following hold:
  1. `r == D.dummy_count`.
  2. Every `dummy_vars[j]` is a valid local **bound** variable whose `sort_idx == D.dummy_sorts[j]`.
  3. All `dummy_vars[0..r-1]` are **pairwise distinct** bound slots.
  4. No `dummy_vars[j]` collides with any bound variable passed as a bound argument in `a_0..a_{m-1}` (`arg_bound_mask`).
  5. No `dummy_vars[j]` appears in the free-variable dependency mask (`a_i.deps`) of **any** argument `a_0..a_{m-1}` (`arg_free_deps`).
- Failure to enforce (4) and (5) permits variable capture (allowing proofs of `0 == 1`). With arena hash-consing, every unfolded node is interned with its exact computed `deps` bitmask.

---

## 6. Canonical Alpha-Normalized Structural SHA-256 Hashing

Every SHA-256 hash uses a fixed ASCII domain separator (`"MATHLANG\x01"` + 4-byte kind tag) and little-endian integers (`u32le`, `u64le`), with length-prefixed UTF-8 bytes (`lp(s) = u32le(len(s)) || s`). Whitespace, comments, formatting, and local/bound variable names are **completely excluded**.

### Nominal vs. Pure Structural Identity
Uninterpreted foundations (`sort`, primitive `term`) cannot be distinguished purely by signature (e.g., `zero : nat` vs. `one : nat`, or `add` vs. `mul`). Therefore:
- **Sorts & primitive terms** include their canonical namespace-scoped tag (`nominal_tag`).
- **Conservative `def`s, `axiom`s, and `theorem`s** are **100% pure structural** - renaming the declaration or any local/bound variable produces the **exact same SHA-256 hash**.

### Exact Preimage Formulas

```text
PREFIX = "MATHLANG\x01"   (9 bytes)

enc_binder(b) =
    is_bound: u8 (0 or 1)
 || sort_hash[32]
 || dep_mask: u64le          (0 if is_bound == 1)

enc_expr(e) =
    if variable referring to binder index idx (0-based positional, alpha-normalized):
        0x00 || idx: u32le
    if term/def application T(a_0..a_{m-1}):
        0x01 || term_hash(T)[32] || m: u32le || enc_expr(a_0) || ... || enc_expr(a_{m-1})

sort_hash(s) =
    SHA-256(PREFIX || "SORT" || s.flags: u8 || lp(s.canonical_id))

term_hash(T) [kind = 0, primitive] =
    SHA-256(PREFIX || "TERM"
         || sort_hash(T.ret_sort)[32]
         || T.ret_deps: u64le
         || len(T.binders): u32le || enc_binder(T.binders[0..])
         || lp(T.nominal_tag))

term_hash(D) [kind = 1, conservative def - NO name] =
    SHA-256(PREFIX || "DEFF"
         || sort_hash(D.ret_sort)[32]
         || D.ret_deps: u64le
         || len(D.binders): u32le || enc_binder(D.binders[0..])
         || len(D.dummy_sorts): u32le || sort_hash(D.dummy_sorts[0..])
         || enc_expr(D.body))

axiom_hash(A) [pure structural - NO name] =
    SHA-256(PREFIX || "AXIO"
         || len(A.binders): u32le || enc_binder(A.binders[0..])
         || len(A.hyps): u32le    || enc_expr(A.hyps[0..])
         || enc_expr(A.concl))

theorem_hash(Th) [pure structural - NO name] =
    SHA-256(PREFIX || "THRM"
         || len(Th.binders): u32le || enc_binder(Th.binders[0..])
         || len(Th.hyps): u32le    || enc_expr(Th.hyps[0..])
         || enc_expr(Th.concl))

spec_hash(spec_bytes) [canonical binary MSP1 blob hashed directly by libmathv] =
    SHA-256(PREFIX || "SPEC" || spec_bytes)

proof_hash(mpb_bytes) =
    SHA-256(PREFIX || "PROF" || mpb_bytes)
```

*(Note: `spec_bytes` is the canonical binary `MSP1` spec blob supplied directly to `libmathv`; hashing `spec_bytes` directly guarantees zero discrepancy between caller contract and declarations parsed by Layer 0. `theorem_hash` remains pure alpha-normalized structural SHA-256 of `TARGET_THM` and excludes names/formatting.)*

---

## 7. Deliberate Non-Goals for Layer 0
- No alpha-equivalence magic rule inside `CONV_REFL` - alpha-renaming of bound variables in `forall x, P(x)` vs `forall y, P(y)` is proved as a 3-line theorem in `std/core`.
- No built-in `Int`/`Rat`/`f64`, no `POLY_ZERO`, no `CHAMBER_CEILING`, no regex/string parsing.
- No proof-local definitions (`def` belongs in `.mspec`, proof-local expression/lemma sharing uses `STORE_EXPR`/`STORE_PROOF`).
