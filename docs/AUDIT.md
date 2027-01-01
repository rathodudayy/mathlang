# MathLang Maintainer Audit Guide (`v0.4.0-dev`)

This guide helps an independent reviewer audit MathLang's trust boundaries in roughly 30 minutes without reading the whole compiler.

## 1. The Two-Lock Model

| Lock | Directory | Trust Status | Role |
| --- | --- | --- | --- |
| **Lock 1: Layer 0** | `kernel/` + `studio/wasm/libmathv.wasm` | **Trusted (frozen)** | Verifies canonical `MSP1` + `MPB1` proof streams (17 opcodes, `0x01`-`0x11`) with deterministic gas, arena hash-consing, and direct-only axiom/dep reporting. |
| **Lock 2: Sentinel** | `sentinel/` | **Audit policy** | Independent zero-dependency Node harness checking Layer 0 SHA-256 locks, axiom ceilings, cold 3-way `C11 == Rust == WASM` replay, `import_mm` fidelity, negative controls, and notebook empirical walls. |
| **Layer 1 / 2 / 3** | `compiler/`, `studio/`, `site/` | **Untrusted** | Parser, tactics (`induction`, `ring`, `nat_ring`, `decide_finite`), `import_mm`, `MathIR`, notebook lowerer, VM, C11 codegen, UI. Bugs here cannot forge an accepted `.mpb` past Lock 1. |

## 2. Reading Order for Layer 0 (~30 minutes)

1. **`kernel/include/mathv_abi.h`** (`8,430 B`): frozen ABI v1, `VerifyLimits`, `VerifyReceipt`, error codes. Notice `kernel_id` is excluded from cross-kernel hash parity comparisons.
2. **`kernel/mathv-c/mathv_c.c`** (`64,747 B`): pure C11, zero `malloc`, zero file I/O. Key spots to inspect:
   - `check_app_sig` (bound-var slot uniqueness + left-to-right `dep_mask` checking).
   - `parse_binders` (strict sorts cannot be bound; `dmask` only references earlier bound vars).
   - `OP_CONV_UNFOLD` (dummy variable capture hygiene).
   - `OP_APPLY_AXIOM` / `OP_APPLY_THM` (undeclared/unused axiom & dep rejection, linear gas metering).
   - `OP_END_PROOF` (exact EOF, zero trailing bytes, zero unused heap slots).
3. **`kernel/mathv-rs/src/lib.rs`** (`66,580 B`): independent Rust `no_std`-core twin compiled to native `mathv-rs.exe` and `53,281 B` zero-import `studio/wasm/libmathv.wasm`.
4. **`compiler/src/store/store.cpp`**: verify that transitive axiom closure is computed strictly from re-verified cached `.mspb`/`.mpb` artifacts (not trusted receipt JSON), and that `CYCLE DETECTED` rejects any self-referential proof dependency (`T -> T`).

## 3. Minimal Peano Transition (`v0.2.0` -> `v0.3.0`)

In `v0.2.0`, `std/core/nat.mspec` postulated `24` axioms, including `9` full semiring laws (`zero_add`, `add_comm`, `add_assoc`, `mul_comm`, `mul_assoc`, `mul_add_left`, `mul_add_right`, `mul_one`, `one_mul`) plus `rec_zero`/`rec_succ`/`the_spec`.

In `v0.3.0`:
- `std/core/ext.mspec` isolates the `3` extensibility axioms (`rec_zero`, `rec_succ`, `the_spec`) outside the core arithmetic spec.
- `std/core/nat.mspec` postulates `18` axioms total:
  - **9 minimal Peano axioms** (`succ_ne_zero`, `succ_inj`, `nat_ind_eq`, `add_zero`, `add_succ`, `mul_zero`, `mul_succ`, `pow_zero`, `pow_succ`) with **0 postulated semiring laws**.
  - **9 explicit MM0 plumbing axioms** (`sb_succ`, `sb_add`, `sb_mul`, `eq_imp_trans`, `eq_imp_succ`, `eq_imp_add_l`, `eq_imp_add_r`, `eq_cong_mul`, `eq_cong_pow`), required because frozen Layer 0 has no built-in lambda beta-reduction and no built-in Deduction Theorem.
- All `16` congruence and semiring laws (`eq_cong_succ`, `eq_cong_add_l`, `eq_cong_add_r`, `eq_cong_add`, `zero_add`, `succ_add`, `add_assoc`, `add_comm`, `zero_mul`, `succ_mul`, `mul_comm`, `mul_add_left`, `mul_add_right`, `mul_assoc`, `mul_one`, `one_mul`) are now proved as theorems inside `std/core/nat.math` using the Layer 1 `induction` tactic.
- **Honest transitive-count tradeoff:** Because proving those `9` semiring laws by induction explicitly pulls in `nat_ind_eq`, `ax_k/s/mp`, `sb_*`, and `eq_imp_*`, the raw `transitive_axiom_hashes.length` on `std/gps/chamber.gnomon_identity` moved from `14` (`v0.2.0`) to `23` (`v0.3.0`). The foundational assumption set is strictly weaker (0 semiring laws postulated), even though the explicit plumbing count is higher.

## 4. What `sentinel/` Guarantees (and What Still Needs Human Review)

`node sentinel/sentinel.js --strict` checks:
- Exact SHA-256 locks on all 6 Layer 0 artifacts (`kernel/` + `studio/wasm/libmathv.wasm`).
- Axiom ceilings for every `std/` module and drift checks for `.mnb` notebook proofs.
- Cold uncached 3-way `C11 == Rust == WASM` replay across all compiled bundles.
- `import_mm` skip bounds and seeded raw-token statement fidelity against `examples/imported_mm/set_mm_prefix.mm`.
- Mutation/negative controls (1-bit flipped `.mpb`, forged `0 = 1`, circular cross-file `def` cycle, tampered cached store `.mpb`, `@mathml` XSS, Studio `../` traversal).
- Notebook empirical-wall labeling (`EMPIRICAL` vs. `DUAL-VERIFIED`).

- **Metamath `spec_non_dv` & closed Proof-DAG:** Out of `5,340` imported `set.mm` theorems, `61` standalone specialized helper proofs (`__u_*`, e.g., `2exnaln__u_2tox` for `exexw`) are recursively replayed and dual-verified (`5,401` total closed proofs, **`dangling_thrm_imp = 0`**, **`cycles = 0`**, **`extra_axioms = 0`**). Two non-`$d` Metamath axiom schemas hit diagonally during recursive replay are proved strictly as derived theorems with zero extra axioms: `ax-12__u_2tox` (from `ax-1`, `alimi`, `a1i`) and `ax-11__u_2tox` (from `id`). Every other `$a` axiom unification is rejected.
- **Sentinel lock status:** `sentinel/policy.lock.json` is promoted to `0.3.0` (`min_verified_count: 5340`, `max_skipped_dv: 0`, `max_skipped_syn: 0`, `max_skipped_other: 0`, `max_dangling_thrm_imp: 0`). Check 4 verifies all `61/61` specialized helpers 3-way (`C11 == Rust == WASM`) and runs a negative drop control confirming that removing one helper receipt fails DAG closure.
- **Store self-cycle fix:** `v0.3.0` added explicit cycle rejection (`CYCLE DETECTED`) and immutable receipt preservation in `compiler/src/store/store.cpp` after discovering that re-proving a theorem with the same `theorem_hash` via `apply` of itself could overwrite an earlier acyclic receipt.
- **CI & live verifier:** Both `ubuntu-latest` and `windows-latest` CI pass on `main` (build + 12 test suites + `sentinel.js --strict` `6/6`), and the static browser WASM verifier is live at [https://rathodudayy.github.io/mathlang/](https://rathodudayy.github.io/mathlang/).
- **No external audit yet:** Layer 0 is small, differentially fuzz-tested (`10,500` differential cases + `3,864` 1-bit flips + `50,000+` C11 adversarial/boundary cases via `tests/kernel_fuzz/asan_fuzz_harness.c`), and compiler/UI plumbing leaned heavily on AI coding agents. It has not yet undergone a third-party human audit.
- **Formal Lean 4 soundness proof (`formal/MathLangLayer0.lean`):** The 17-opcode abstract machine (`0x01`-`0x11`) is formalized and proved sound in Lean 4 (`v4.36.0`) with zero `sorry` and zero custom axioms (`mathv_layer0_soundness`, `opcodeTag_injective`, `unfold_capture_counterexample`). Binary wire parsing (ULEB128, SHA-256) and C11/Rust memory safety are NOT proved in Lean; those are hardened by `tests/kernel_fuzz/asan_fuzz_harness.c` and the Ubuntu CI `asan-ubsan` job in `.github/workflows/ci.yml` (Windows MinGW lacks `libasan`).
- **One-command external audit:** Run `node scripts/audit_layer0.js` to verify frozen 7/7 SHA-256 hashes (including zero-import `studio/wasm == site/wasm`), re-check `formal/MathLangLayer0.lean` and its `#print axioms`, and run the strict `-Wpedantic -Wconversion -Wshadow -Werror` C11 fuzz harness.
- **Pillars 1 & 2 status:** Pillar 1 adds hash-invariant `@idea("...")` annotations, `step` milestones, compiled `mathlang-spine-v1` Proof Spines, hash-pinned 3-state `reviews.lock.json` (honestly empty at repo root so all compiled proofs default to `MACHINE_PROVED_UNREAD`), Sentinel Check 8, and the generic Spine Viewer in `site/`. Pillar 2 adds `std/algebra/ordered_{ring,field}` with `linarith;`, `ordered_ring;`, `field_simp;`, and Sentinel Check 9. Note: `sentinel/constitution.lock.json` stays frozen, so ordered-ring/field axioms currently show as `CUSTOM AXIOMS (+K unknown)` until promoted by the maintainer.
- **Not dependent types / HoTT:** MathLang Layer 0 intentionally targets MM0-style first-order foundations, not Cubical Agda, Rocq-HoTT, or Lean 4 dependent type theory.
