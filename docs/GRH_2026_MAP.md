# GRH 2026 Concept Audit, Proof Map, and MathLang Stress Report

Local-only study of the November 20, 2026 Alpoge-Claude / Sernau GRH Lean 4 proof (`grh-lean-main`).
This document does **not** claim to replay the Lean 4 kernel or prove GRH inside MathLang.
Every section separates four distinct trust levels:

- **STATIC_SCAN**: Regex/AST import-DAG and hazard scan of Lean source files (not Lean kernel replay).
- **NATIVE_PROVED**: Exact algebraic, Peano, modular, or parity identity proved in MathLang with zero new axioms and verified by frozen Layer 0 (`libmathv-c` + `libmathv-rs`, plus `libmathv.wasm` spot checks).
- **CONDITIONAL_SKELETON**: Exact algebraic implication taking deep analytic/automorphic theorems as explicit theorem hypotheses (never axioms).
- **EMPIRICAL_CHECK**: Finite integer tests in notebook mode (explicitly labeled `NOT A FORMAL PROOF`).
- **ISLAND**: Deep Lean 4 subsystems (`Lib/`, automorphic/Shimura/Galois/Bessel machinery) left unported and marked openly.

## 1. Repository-Wide Static Concept Audit

Generated read-only by `scripts/audit_grh_concepts.js` into `docs/GRH_2026_CONCEPT_AUDIT.json`.

| Metric | `grh/` (Full Edition) | `grh-compact/` (Compact Edition) |
| --- | ---: | ---: |
| Lean files | 803 | 794 |
| Total lines | 477,927 | 113,621 |
| Code lines (non-blank/non-comment) | 299,902 | 76,149 |
| Declarations (approx.) | 23,698 | 9,833 |
| External imports | 7 | 1 |
| Reachable from `Main.lean` | 803 / 803 | 794 / 794 |
| Unreachable files | 0 | 0 |
| Import DAG cycles | 0 | 0 |
| Max import depth | 54 | 55 |
| `sorry` / `admit` / `axiom` / `unsafe` | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| `native_decide` / `implemented_by` / `extern` / `partial` | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |

Comment- and string-stripped hazard scans returned zero hits across both editions. Note that static scanning cannot detect subtle logical mistakes in statement definitions or Lean kernel bugs; it confirms import hygiene and absence of obvious escape hatches.

### Proportional Breakdown of `grh/` (803 files, 299,902 code LOC)

| Subsystem | Files | Total Lines | Code Lines | Share | Decls | MathLang Status |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `Main.lean` + `Statements.lean` | 2 | 40 | 19 | 0.0% | 9 | `TOP_THEOREM_STATEMENTS` |
| `New/Reduction` | 17 | 6,170 | 3,527 | 1.2% | 448 | `PARTIAL_NATIVE_AND_EMPIRICAL` |
| `New/Spanning` | 91 | 59,342 | 39,368 | 13.1% | 2,790 | `ISLAND_BESSEL_AND_SECOND_MOMENT` |
| `New/Congruences` | 53 | 34,864 | 22,283 | 7.4% | 1,430 | `ISLAND_GALOIS_SELMER_KISIN` |
| `New/UpperBound` | 55 | 35,373 | 21,744 | 7.3% | 1,839 | `ISLAND_AUTOMORPHIC_SEESAW` |
| `New/Determinant` | 33 | 21,740 | 13,759 | 4.6% | 940 | `ISLAND_SIEGEL_WEIL_EXCHANGE` |
| `New/OneLift` | 24 | 17,347 | 10,681 | 3.6% | 720 | `ISLAND_HECKE_LVALUES` |
| `New/Derivatives` | 23 | 12,414 | 7,669 | 2.6% | 695 | `ISLAND_THETA_AND_FORMAL_GROUPS` |
| `New/Appendix` | 9 | 4,988 | 3,328 | 1.1% | 264 | `ISLAND_DISCRETE_SERIES` |
| `New/Main.lean` | 1 | 66 | 32 | 0.0% | 2 | `OTHER` |
| `Lib/` (18 subtrees combined) | 495 | 285,623 | 177,492 | 59.2% | 14,561 | `ISLAND_MATHLIB_BACKGROUND` |

Key structural takeaway: `New/Reduction` is only **1.2%** of the codebase (17 files, 3,527 code LOC), while the remaining `New/` proof engines account for **39.6%** (288 files, 118,861 code LOC) and `Lib/` background accounts for **59.2%** (495 files, 177,492 code LOC).

Highest fan-in modules in `grh/`:
- `Lib.Base` (fan-in 20, 18 lines)
- `Lib.General.NumberTheory.PadicLimitsValuation` (fan-in 11, 370 lines)
- `Lib.Shimura.Uniformisation.HolomorphicFamilies` (fan-in 11, 979 lines)
- `Lib.General.Groups.CongruenceSubgroups` (fan-in 10, 482 lines)
- `Lib.Cohomology.Etale.Basic` (fan-in 10, 1,212 lines)
- `New.UpperBound.Objects.Rows` (fan-in 9, 875 lines)

Highest fan-in modules in `grh-compact/`:
- `Lib.General.LinearAlgebra.Base` (fan-in 11, 156 lines)
- `Lib.Cohomology.Etale.TestRings` (fan-in 7, 80 lines)
- `Lib.General.Analysis.OstrowskiTaussky` (fan-in 6, 107 lines)
- `Lib.Adelic.Witt.FrameAction` (fan-in 6, 191 lines)
- `Lib.General.LinearAlgebra.CommonEigenvectors` (fan-in 6, 134 lines)
- `Lib.Shimura.IntegralModel.NeatLevel` (fan-in 6, 339 lines)

### `grh-compact/` Folder Summary (794 files, 76,149 code LOC)

| Group | Files | Code Lines | Notes |
| --- | ---: | ---: | --- |
| `Main.lean` + `Statements.lean` | 2 | 19 | Top theorem statements |
| `New/` (22 subfolders + `New/Main.lean`) | 219 | 24,850 | Largest: `Filling` (4,780), `Selmer` (3,054), `Exchange` (3,012), `RealPlace` (2,328), `Rows` (2,252), `Seesaw` (2,102) |
| `Lib/` | 573 | 51,280 | Compacted reusable library |

## 2. Human-Readable Heart of the Reduction (`New/Reduction/`)

Stripped of the automorphic/Shimura engine, the reduction works as a clean algebraic covolume trap:

1. **Parameter spine (`Data/Sizes.lean`, `FieldsAndPlaces.lean`):** Choose conductor scale $q_0$ divisible by $18480 = 16 \cdot 3 \cdot 5 \cdot 7 \cdot 11$ (and $q_1$ divisible by $5040 = 7!$), with $2(d + 1) = q_0 (2v + 1)$ so $d \equiv 7 \pmod{8}$. Build a dyadic tower of degree $3 \ell_0 2^s$ so place counts and parity conditions (`rank_n`, `gap`, `f`) stay even.
2. **Main inequality cancellation (`MainInequality.lean:134-156`):**
   - Theorem C (integral forms are long, plus index from Theorem A) gives:
     $$\dim \cdot (\text{mainA} - 3\,\text{loss}) + s_1 = n \cdot (\text{mainA} - m\,\text{rem} + \text{loss}) + 2 \cdot (\dim \cdot \text{idx})$$
   - Theorem B (enough forms) gives:
     $$n \cdot (\text{mainA} + \text{loss}) + s_2 = \dim \cdot (\text{mainA} + \text{loss})$$
   - Adding the two cancels $\dim \cdot \text{mainA}$ exactly, leaving:
     $$n(m\,\text{rem}) + (s_1 + s_2) = \dim (4\,\text{loss} + 2\,\text{idx})$$
   - Half-dimension ($\dim + t = 2n$) turns that into:
     $$n(m\,\text{rem}) + (s + t\,\text{err}) = n(2\,\text{err})$$
   - Consolidating the error table gives $2(4 f a \log^4 b + 2 \cdot 10 \log_2 b \cdot f a \log^3 b) = f a \log^3 b (8 \log b + 40 \log_2 b)$.
3. **Why index enters as $+2\delta$ (`Lattices/TwistedLattice.lean`, `Heights.lean`):**
   Under basis change $U$ on a symmetric Gram matrix $G$,
   $$\det(U G U^T) = (\det U)^2 \det(G).$$
   In log space that squaring produces the factor $2$ on the determinant penalty (`twist_bound_sum`). Meanwhile, the product formula cancels infinite and finite height contributions: $(a_\infty + h_1 + h_2) + (-a_\infty - h_1 - h_2) = 0$.
4. **One-sided prime-sum bound (`OneSidedBound.lean`, `PrimeSums.lean`):**
   Clearing denominators on $R_{q_0}(x) = \text{totalRem}/(a p_b) + R_{q_0}(x_1) - (p_a/p_b) R_1(x_1)$ converts the covolume inequality directly into the prime-sum bound with exponent doubling $6(2\varepsilon) - 1 = 12\varepsilon - 1$.
5. **Critical-line reflection (`Zeros/`):**
   For $\text{re}' = 1 - \text{re}$, the offset from $1/2$ flips sign: $2(1 - \text{re}) - 1 = -(2\,\text{re} - 1)$, with unique fixed point $2\,\text{re} = 1$.

## 3. Formalized MathLang Modules (42 Theorems, Zero New Axioms)

All three modules were checked with standalone `compiler/build/math.exe` (MSYS2 stripped) against frozen Layer 0 (`libmathv-c` + `libmathv-rs`). Zero custom axioms were added to `std/` or `examples/`.

### 3.1 `examples/grh_2026_reduction.{mspec,math}` (13 / 13 Dual-Verified)

Runtime: `546 ms` (initial check), `810 ms` (post-fix rebuild). Scope: `CONDITIONAL_SKELETON` and `NATIVE_PROVED` ring identities over `std/algebra/ring.mspec`.

| Theorem | `thm` hash | Direct / Trans Ax | Bytes (Raw) | Gas |
| --- | --- | ---: | ---: | ---: |
| `eq_cong_succ` | `3fd7a941425e` | 5 / 5 | 310 (324) | 1,222 |
| `r_add_succ` | `3754758fc735` | 6 / 6 | 380 (428) | 1,291 |
| `r_mul_succ` | `42acd339c193` | 7 / 7 | 417 (450) | 1,310 |
| `r_add_10` | `dc25ea38e727` | 2 / 7 | 1,129 (3,209) | 3,098 |
| `star_cancel_exact` | `3748332e5911` | 21 / 21 | 10,928 (43,375) | 26,675 |
| `star_half_step` | `6b4067f5058c` | 12 / 12 | 2,190 (5,251) | 5,644 |
| `error_table_exact` | `7669406dc555` | 14 / 15 | 6,328 (40,382) | 15,269 |
| `one_sided_total_rem_eq` | `f09c5e11a13f` | 20 / 20 | 2,730 (7,919) | 6,222 |
| `one_sided_bound_alg` | `9d299748bf48` | 14 / 20 | 2,637 (6,838) | 6,374 |
| `prime_sum_pospart_alg` | `c6dfb8ea4f2a` | 10 / 10 | 1,223 (2,547) | 3,146 |
| `critical_line_reflect_offset` | `dca337023de3` | 21 / 21 | 2,310 (5,469) | 5,118 |
| `critical_line_fixed_point` | `cc8e6fd5f00d` | 19 / 19 | 1,800 (3,203) | 3,972 |
| `one_sided_exp_doubled` | `6f6720afd3c7` | 14 / 15 | 3,301 (12,510) | 8,883 |

### 3.2 `examples/grh_2026_lattices.{mspec,math}` (12 / 12 Dual-Verified)

Runtime: `513 ms` (initial check), `3,835 ms` (post-fix rebuild). Scope: `NATIVE_PROVED` polynomial and determinant identities over `std/algebra/ring.mspec`.

| Theorem | `thm` hash | Direct / Trans Ax | Bytes (Raw) | Gas |
| --- | --- | ---: | ---: | ---: |
| `eq_cong_succ` | `3fd7a941425e` | 5 / 5 | 310 (324) | 1,050 |
| `r_add_succ` | `3754758fc735` | 6 / 6 | 380 (428) | 1,119 |
| `r_mul_succ` | `42acd339c193` | 7 / 7 | 417 (450) | 1,138 |
| `r_add_10` | `dc25ea38e727` | 2 / 7 | 1,129 (3,209) | 2,926 |
| `gram_2x2_det_congruence` | `6c853c09866d` | 24 / 24 | 30,345 (274,196, -88.9%) | 63,392 |
| `gram_2x2_hadamard` | `c05f0c844a75` | 18 / 18 | 1,549 (2,982) | 3,195 |
| `gram_2x2_cauchy_binet` | `ddc722dc18e8` | 23 / 23 | 6,870 (28,140) | 15,307 |
| `carry_block_3x3_det` | `40a3d9787d60` | 16 / 16 | 2,618 (5,999) | 6,405 |
| `twist_factor_cancel` | `1ea903e9ed28` | 6 / 6 | 750 (1,156) | 2,101 |
| `twist_bound_sum` | `c4605e4545ef` | 12 / 12 | 1,843 (5,032) | 4,538 |
| `height_product_formula_cancel` | `7f75d0a19383` | 17 / 17 | 2,592 (5,235) | 5,856 |
| `height_mul_add` | `faa9dea016ad` | 6 / 6 | 1,168 (2,169) | 3,128 |

### 3.3 `examples/grh_2026_scales.{mspec,math}` (17 / 17 Dual-Verified)

Runtime: `5,663 ms` total (`C11: ACCEPT | Rust: ACCEPT` on all 17). Scope: `NATIVE_PROVED` Peano arithmetic, parity witnesses, modular congruences, and scale-exponent algebra over `std/core/nat.mspec`.

| Theorem | `thm` hash | Direct / Trans Ax | Bytes (Raw) | Gas |
| --- | --- | ---: | ---: | ---: |
| `pow_add_2` | `42d947c07eae` | 7 / 24 | 670 (837) | 6,198 |
| `const_22_mul_27_eq_594` | `7df6424e324b` | 7 / 21 | 10,594 (109,282, -90.3%) | 30,172 |
| `const_18480_eq` | `786f0ef90d0b` | 7 / 21 | 23,640 (284,810, -91.7%) | 62,776 |
| `const_5040_eq` | `3d71e44f6a06` | 7 / 21 | 20,264 (282,795, -92.8%) | 52,856 |
| `d_add_one_mod8` | `cc71c33d54fd` | 7 / 21 | 7,306 (44,726) | 22,795 |
| `m_pow_22_of_sq_chain` | `e4f2f7292b16` | 1 / 1 | 140 (142) | 5,643 |
| `r_le_two_mul_k_witness` | `d3cb8e7e81fe` | 6 / 21 | 6,155 (125,448, -95.1%) | 19,104 |
| `rank_n_even_witness` | `2a99ff58262e` | 12 / 23 | 3,792 (10,532) | 13,676 |
| `rank_n_m_expand` | `95762ae788da` | 1 / 1 | 188 (205) | 5,694 |
| `gap_even_witness` | `c0c74e0d71a8` | 9 / 9 | 643 (1,327) | 6,115 |
| `f_even_witness` | `b2fdb49b474e` | 14 / 25 | 4,005 (14,822) | 13,936 |
| `log_x_to_b_chain` | `5dfb52e67a3a` | 4 / 20 | 320 (336) | 5,757 |
| `a_div_x1_lower_log` | `2195fab096b1` | 3 / 17 | 6,593 (62,961) | 14,449 |
| `a_div_x1_upper_log` | `f4de7fe6775d` | 4 / 21 | 6,860 (115,286, -94.0%) | 14,761 |
| `log_M_div_omega_lower_log` | `124c8db320dc` | 2 / 16 | 371 (441) | 5,876 |
| `tower_deg_succ` | `e9586423ee90` | 9 / 23 | 2,948 (9,769) | 11,736 |
| `card_places_total` | `901d8b21b18e` | 3 / 20 | 273 (280) | 5,718 |

Note on content-addressed caching: in the shared scratch store, earlier valid proofs of `const_18480_eq` (`63,851 B`, `gas=156,672`) and `const_22_mul_27_eq_594` (`75,028 B`, `gas=173,088`) remained stored as the first immutable receipt for their `theorem_hash`, while the latest `math check` run emitted the smaller proofs listed above (`23,640 B` and `10,594 B`) and both cleared `libmathv.wasm` cleanly.

### 3.4 Three-Way Kernel Check (`C11 == Rust == 52 KB WASM`)

Spot-checked directly against `site/wasm/libmathv.wasm` (`53,281 B`, zero imports):

| Theorem | `thm` hash | Bytes | Gas | WASM Time | Match |
| --- | --- | ---: | ---: | ---: | --- |
| `gram_2x2_det_congruence` | `6c853c09866d` | 30,345 | 63,392 | 8.77 ms | 3-way exact |
| `star_cancel_exact` | `3748332e5911` | 10,928 | 26,675 | 2.02 ms | 3-way exact |
| `one_sided_bound_alg` | `9d299748bf48` | 2,637 | 6,374 | 0.78 ms | 3-way exact |
| `const_18480_eq` (cached receipt) | `786f0ef90d0b` | 63,851 | 156,672 | 10.16 ms | 3-way exact |
| `const_18480_eq` (latest `.mpb`) | `786f0ef90d0b` | 23,640 | 62,776 | 5.66 ms | 3-way exact |
| `const_22_mul_27_eq_594` (latest `.mpb`) | `7df6424e324b` | 10,594 | 30,172 | 3.75 ms | 3-way exact |
| `const_5040_eq` | `3d71e44f6a06` | 20,264 | 52,855 | 4.78 ms | 3-way exact |
| `a_div_x1_upper_log` | `f4de7fe6775d` | 6,860 | 14,761 | 3.43 ms | 3-way exact |
| `pow_add_2` | `42d947c07eae` | 670 | 6,197 | 2.84 ms | 3-way exact |
| `rank_n_even_witness` | `2a99ff58262e` | 3,792 | 13,675 | 3.13 ms | 3-way exact |
| `f_even_witness` | `b2fdb49b474e` | 4,005 | 13,935 | 3.20 ms | 3-way exact |

(The 1-gas difference on `grh_2026_scales` receipts between `6,197`/`62,775` and `6,198`/`62,776` reflects the extra `succ` node added when correcting `999` to `1000` in `a_div_x1_lower_log` in the `MSP1` spec bytes.)

### 3.5 Interactive Notebook (`examples/notebooks/grh_2026_lab.mnb`)

- **EMPIRICAL CHECKS (NOT A FORMAL PROOF):**
  - `d_from_k(0) = 9239` (`is_prime = true`, `9239 % 8 = 7`, `2*(d+1) % 18480 = 0`, `(d+1) % 18480 = 9240`, `22 * 27 = 594`, `7! = 5040`)
  - `test#1`: `31/31` pass for `k in 0..30`
  - `test#2`: `6/6` pass for `e in 1..6`
  - `test#3`: `13/13` pass for `u in -6..6`
- **DUAL-VERIFIED FORMAL CELLS (exact hash convergence to `examples.grh_2026_reduction`):**
  - `error_table_nb`: `thm=7669406dc555`, `direct_ax=14`, `trans_ax=15`, `gas=25,030`, `bytes=9,646` (`raw=68,790`)
  - `critical_line_reflect_nb`: `thm=dca337023de3`, `direct_ax=21`, `trans_ax=21`, `gas=11,002`, `bytes=4,136` (`raw=12,775`)
  - `prime_sum_pospart_nb`: `thm=c6dfb8ea4f2a`, `direct_ax=10`, `trans_ax=10`, `gas=4,719`, `bytes=1,697` (`raw=4,267`)

## 4. Real Bugs, Spec Gaps, and Typos Caught Under Load

This stress exercise surfaced three concrete findings without modifying Layer 0, `std/`, or `sentinel/`:

1. **Real Layer 1 compiler bug fixed (`compiler/src/elaborator/elaborator.cpp:391-409`):**
   `detect_eq_helpers()` previously matched any 4-binder, 2-hypothesis theorem whose conclusion had the shape `f(x, y) = f(z, w)` (and any 2-binder, 1-hypothesis `f(x) = f(y)`) without checking exact binder positions. As a result, `d_add_one_mod8` hijacked `eq_cong_mul`, causing `pow_add_2` to fail Layer 0 verification with `MATHV_ERR_HYP_MISMATCH at offset 530`. Fixed by requiring exact structural equality (`v0 = v1`, `v2 = v3`, `f(v0, v2) = f(v1, v3)`, and unary `v0 = v1`, `f(v0) = f(v1)`). Rebuilt with `-Wall -Wextra -Werror` (0 warnings); regression checks passed `math.exe test` (`12/12`), 10,500-case C11-vs-Rust fuzz (`0` diffs), and `sentinel.js --strict` (`6/6`).
2. **Real `std/core/nat.mspec` gap documented (NOT patched):**
   `std/core/nat.mspec` supplies `sb_succ`, `sb_add`, and `sb_mul`, **not `sb_pow`**. Therefore general inductive exponent laws (`a^(m+n) = a^m * a^n`, `(a^m)^n = a^(m*n)`) fail closed with `cannot reduce substitution sb_nat(k, zero, pow(a, add(m, k))) with available sb_* axioms`. Fixed-exponent laws (`pow_add_2`) and `f_even_witness` still go through with zero new axioms.
3. **Authored-spec typo caught by verifier (`a_div_x1_lower_log`):**
   Our first draft of `examples/grh_2026_scales.mspec` wrote `lx + lb = 999 * lx + (lx + v + u)` given `lx1 = 1000 * lx + u` and `lb = lx1 + v` (off by `1 * lx`: `1001 * lx` vs `1000 * lx`). `nat_ring` rejected it loudly (and also stalled expanding `1000` in unary Peano). Corrected to `1000 * lx + (lx + v + u)` and proved in O(1) rewrite steps via `add_one_eq_succ(999)` without expanding `999` or `1000`.
4. **Unary Peano `nat_ring` ceiling:**
   Because `std/core/nat.mspec` has no base-10 numeral combinator (`add_10`), calling `nat_ring` directly on constants `>= 500` expands deep `succ(...)` trees and stalls. Decomposing base-10 steps keeps every `nat_ring` call below 100 and compresses `const_18480_eq` by -91.7% (`284,810 B -> 23,640 B`).

## 5. Adversarial Negative Controls & `RingProver` Load Stress

All six adversarial/gap probes failed closed as required:

| Control | Expected | Result |
| --- | --- | --- |
| `neg1_star_sign_flip` | Reject wrong sign in `star_cancel_exact` | `PASS [FAIL-CLOSED]` (`exit=1`) |
| `neg2_drop_factor_2_delta` | Reject missing factor `2` on `idx` | `PASS [FAIL-CLOSED]` (`exit=1`) |
| `neg3_gram_no_square` | Reject unsquared `det(U)` in Gram congruence | `PASS [FAIL-CLOSED]` (`exit=1`) |
| `neg4_drop_b_denom` | Reject dropped `pb` denominator | `PASS [FAIL-CLOSED]` (`exit=1`) |
| `neg5_wrong_d_mod8` | Reject wrong `d mod 8` congruence | `PASS [FAIL-CLOSED]` (`exit=1`) |
| `gap_sb_pow_check` | Reject missing `sb_pow` reduction | `PASS [FAIL-CLOSED]` (`exit=1`) |

Polynomial `RingProver` load stress (all `C11: ACCEPT | Rust: ACCEPT`):

| Case | Shape | Time | Gas |
| --- | --- | ---: | ---: |
| `load_lin_20` | 20 vars, deg 1 | 258 ms | 75,105 |
| `load_lin_40` | 40 vars, deg 1 | 447 ms | 237,245 |
| `load_quad_8` | 8 vars, deg 2 | 409 ms | 132,396 |
| `load_quad_12` | 12 vars, deg 2 | 2,516 ms | 474,064 |
| `load_quad_16` | 16 vars, deg 2 (136 monomials) | 16,258 ms | 1,270,148 |

(Console output wrapped the trailing `bytes=` column on the load-stress runner, so byte sizes are omitted here rather than guessed.)

## 6. Frozen Layer 0 & Repository Integrity

- All 7 frozen Layer 0 artifacts matched baseline SHA-256 byte-for-byte:
  - `kernel/include/mathv_abi.h` (8,430 B): `838ca1dbdc79934c327c4ab80666415eda78b18948edabff5b090bdb6fa6da53`
  - `kernel/mathv-c/mathv_c.c` (64,747 B): `45831c0023b16ebce685cce85982f48eea050a98cfc0e790641d378174692c55`
  - `kernel/mathv-c/build/libmathv-c.a` (49,954 B): `dffbf9d4d31b3b6dc304418d8f4310ac39e6c0215cc9d5adf15f358143187838`
  - `kernel/mathv-rs/src/lib.rs` (66,580 B): `8ebc06813158e420e27112758f335d71bbaa4e41f382cbe9f8e670a2134306bc`
  - `kernel/mathv-rs/target/release/mathv-rs.exe` (403,897 B): `294109a27837961fcee841a1cca4e49c2e2a87de599d1eb6222f4031f685f5fb`
  - `studio/wasm/libmathv.wasm` (53,281 B): `03d94a3449d982aa5eb344b84bb15f66b3ef401bc1744bd010484a0dbdd608d3`
  - `site/wasm/libmathv.wasm` (53,281 B): `03d94a3449d982aa5eb344b84bb15f66b3ef401bc1744bd010484a0dbdd608d3`
- `std/`, `sentinel/policy.lock.json`, `sentinel/sentinel.js`, and published tag `v0.3.0` remain untouched.
- Everything in this report is kept local only; `main` remains at `b6b2a645a369f3b9c8d2bb9e0123909ddaa7e394`.

## 7. Honest Limitations

1. **No Lean 4 kernel replay:** `elan` has `leanprover/lean4:v4.36.0` installed (no default toolchain configured), whereas `grh/lean-toolchain` targets `leanprover/lean4:v4.35.0` and neither edition has a `.lake/` Mathlib build cache. `grh/comparator.json` permits only `propext`, `Quot.sound`, and `Classical.choice` with `enable_nanoda: true`. The 803-file `grh/` and 794-file `grh-compact/` audits are static scans, not independent Lean replay.
2. **Deep analytic/automorphic layers remain `ISLAND`s:** Real/complex analysis, $p$-adic Hodge theory, Shimura varieties, Siegel-Weil exchange, Galois deformation/patching, and Bessel second moments (`98.8%` of `grh/` by code LOC) are not translated into MathLang.
3. **Only algebraic skeletons and parameter arithmetic are proved here:** Theorems A, B, and C enter strictly as explicit hypotheses in `examples/grh_2026_reduction.mspec`. Zero truth value is assigned to GRH itself by MathLang.
4. **Clearing denominators:** `RingProver` works over commutative rings without division or order inequalities, so `<=` is represented via non-negative slack variables (`s1, s2, t`) and fractions are cleared explicitly.

## 8. Pass 2: `Statements.lean`, `Main.lean`, `Zeros/`, and Deep `New/` Subsystem Survey

All top-level theorem statements and the remaining reduction/engine entry points were inspected directly:

- **`Statements.lean` and `Main.lean` (`grh/` and `grh-compact/`):** Definitions of `RiemannZetaZerosOnLine`, `DirichletLNonvanishingRightOfHalf`, `DirichletLZerosOnLine`, and `PrimitiveDirichletLZerosOnLine` are byte-for-byte identical across both editions and match Mathlib's `RiemannHypothesis` (excluding trivial zeros `-2(n+1)` and `s = 1`, handling principal characters cleanly).
- **`grh/src/New/Main.lean` & `grh/src/New/Reduction/Zeros/`:**
  - `New.zeros_on_line` and `New.zeta_zeros_on_line` deduce critical-line placement from half-plane non-vanishing via the functional equation `s -> 1 - s`.
  - `Criterion.lean` uses Landau's theorem on the Laplace transform of `primeRemainder d q0 (exp v)`, picking an auxiliary prime `d = d0 (mod q0)` with no twisted zeros in `beta <= re s, |im s| <= |im rho|`.
  - `PrimeError.lean` defines `lambda(n) = Lambda(n) * (1 - (n/d))` (bounded in `[0, 2 * Lambda(n)]`), and `PrimeNumberTheorem.lean` proves slow variation and Siegel-Walfisz decay.
  - `grh-compact/src/New/Main.lean` lays out the complete proof spine (`short_forms`, `enough_forms`, `heightPerRow_le`, `exists_isFitFamily`, `volume_iota_eq_prod_liftVolume`, `heightLe_liftVolume_ratio`, `integral_forms_long`, `exists_data`, `IsPolar.exists_window_sub_mul_le`, `entireL_ne_zero_of_primeError_le`).
- **All 7 deep `New/` subsystems inventoried:**
  - `New/Determinant/` (33 files): `Exchange` (12), `AuxiliaryForms` (11), `Chain` (6), `Twist` (2), `Norms` (2). Headline: `Chain/NormOfChain.lean`.
  - `New/UpperBound/` (55 files): `Seesaw` (15), `Objects` (12), `Divisibility` (11), `ElementaryDivisors` (10), `Size` (4), `Kernels` (3). Headline: `Seesaw/SeesawIdentity.lean`.
  - `New/Spanning/` (91 files): `RemainingTerms` (23), `Frames` (22), `Unfolding` (19), `Bessel` (12), `MainTerm` (10), `SecondMoment` (3), `Multiplicities` (2). Headline: `SecondMoment/SpanningTheorem.lean`.
  - `New/Congruences/` (53 files): `Selmer` (16), `FirstOrder` (15), `Lifting` (11), `LocalLoss` (5), `GaloisRepresentations` (5), `FitTwistsExist.lean` (1).
  - `New/OneLift/` (24 files): `ComparisonOperator` (11), `HeckeValues` (8), `FalseLifts` (3), `LiftVolumeHeight.lean` + `TestedForms.lean` (2).
  - `New/Derivatives/` (23 files): `Vacuum` (7), `Sharpness` (6), `FormalGroup` (4), `Divisibility` (3), `Field` (3). Headline: `Divisibility/Count.lean`.
  - `New/Appendix/` (9 files): `DiscreteSeries` (9). Headlines: `OneMinor.lean`, `MinorSecondOrder.lean`.

No suspicious escape hatches, vacuous hypotheses, or sign errors were observed in any inspected theorem statement.

## 9. `examples/grh_2026_engines.{mspec,math}` (20 / 20 Dual-Verified, 0 New Axioms)

Bringing the local GRH suite to **62 dual-verified theorems** (`13 + 12 + 17 + 20`) with zero custom axioms. Runtime: `890 ms` (`C11: ACCEPT | Rust: ACCEPT` on all 20; re-verified `20/20` after final compiler build).

| Theorem | Source Subsystem | `thm` hash | Direct / Trans Ax | Bytes (Raw) | Gas |
| --- | --- | --- | ---: | ---: | ---: |
| `eq_cong_succ` | helper | `3fd7a941425e` | 5 / 5 | 310 (324) | 1,516 |
| `r_add_succ` | helper | `3754758fc735` | 6 / 6 | 380 (428) | 1,585 |
| `r_mul_succ` | helper | `42acd339c193` | 7 / 7 | 417 (450) | 1,604 |
| `r_add_10` | helper | `dc25ea38e727` | 2 / 7 | 1,129 (3,209) | 3,392 |
| `zeros_strip_quad_id` | `Zeros/Criterion.lean` | `481887beb630` | 24 / 24 | 5,564 (18,663) | 13,224 |
| `zeros_functional_eq_squeeze` | `New/Main.lean` | `2a11359dac8f` | 22 / 22 | 3,720 (10,107) | 9,177 |
| `prime_rem_kernel_step` | `Zeros/PrimeNumberTheorem.lean` | `fb033a8f9995` | 18 / 18 | 2,143 (4,477) | 5,039 |
| `colength_mat2_det_mul` | `Lattices/Colength.lean` | `6c4dcce98f4a` | 20 / 20 | 5,612 (25,795) | 13,117 |
| `norm_det_scalar_2x2` | `Determinant/Chain/NormOfChain.lean` | `16725c19b0de` | 14 / 14 | 1,568 (2,953) | 3,981 |
| `norm_det_scalar_3x3` | `Determinant/Chain/NormOfChain.lean` | `6b4ed4cce3ff` | 17 / 17 | 7,676 (27,148) | 17,268 |
| `det_3x3_swap_rows_antisym` | `Determinant` (3x3 antisymmetry) | `4037c1e6b64a` | 16 / 16 | 5,144 (22,122) | 12,157 |
| `compression_det_2x2` | `OneLift/LiftVolumeHeight.lean` | `c3f6efb2c62f` | 24 / 24 | 36,323 (426,436, -91.5%) | 74,484 |
| `norm_lie_sq_eq_two_cross_2x2` | `Appendix/DiscreteSeries/OneMinor.lean` | `784b60371c73` | 23 / 23 | 3,624 (9,183) | 9,238 |
| `cross_block_gram_2x2` | `Appendix/DiscreteSeries/OneMinor.lean` | `3e3e4975b7ed` | 20 / 20 | 1,854 (3,773) | 4,320 |
| `resolvent_taylor_rem` | `Appendix/DiscreteSeries/MinorSecondOrder.lean` | `54a860e81d0a` | 19 / 19 | 3,098 (10,013) | 7,636 |
| `minor_det_expand_2x2` | `Appendix/DiscreteSeries/OneMinor.lean` | `794134c8cad0` | 13 / 13 | 1,500 (3,312) | 3,899 |
| `spanning_share_complement` | `Spanning/SecondMoment/SpanningTheorem.lean` | `c0e3cfd956b8` | 18 / 18 | 1,577 (2,750) | 3,679 |
| `mass_class_sum_scale` | `Spanning/SecondMoment/SpanningTheorem.lean` | `29e1d273ef2e` | 6 / 6 | 520 (671) | 1,984 |
| `crystalline_interval_width` | `Congruences/FitTwistsExist.lean` | `ebda37d93d8d` | 22 / 23 | 3,547 (30,960, -88.5%) | 8,643 |
| `gamma_prime_cleared` | `Derivatives/Divisibility/Count.lean` | `ea3d384773fb` | 20 / 20 | 3,036 (7,399) | 7,542 |

Three-way WASM spot check (`C11 == Rust == 53,281 B libmathv.wasm`): **9 / 9 exact match** (`compression_det_2x2` `11.60 ms`, `norm_det_scalar_3x3` `1.76 ms`, `det_3x3_swap_rows_antisym` `1.32 ms`, `colength_mat2_det_mul` `2.05 ms`, `zeros_strip_quad_id` `1.77 ms`, `resolvent_taylor_rem` `1.36 ms`, `crystalline_interval_width` `1.55 ms`, `gamma_prime_cleared` `1.11 ms`, and `opt_load_quad_20` `32.80 ms`).

## 10. Layer 1 `RingProver` & `nat_ring` Upgrades, Sentinel Catch, and Stress Curve

All improvements live strictly in untrusted Layer 1 (`compiler/src/elaborator/elaborator.cpp`), with zero changes to Layer 0, `std/`, or `sentinel/`:

1. **`O(|Q|)` `pf_term_mul_poly`:** Exploits translation invariance of `vars_less` so multiplying a sorted polynomial by a single monomial skips redundant `pf_poly_add` insertion when `vars_less(r0.vars, r1[0].vars)` holds.
2. **Balanced divide-and-conquer `pf_poly_mul`:** Added `pf_poly_split(P, mid)` and split products with `|P| >= 4`, lowering asymptotic proof generation from `O(|P|^2 * |Q|)` to `O(|P| log |P| * |Q|)`.
3. **Fail-fast unary Peano guard in `nat_ring`:** When `add_10` is absent, `pf_add_pos` rejects `b > 250` and `pf_mul_pos` rejects `b > 200` with an actionable error instead of hanging (`300 + 300 = 600` rejected in `172 ms`).
4. **Sentinel caught a real axiom-footprint regression:** Initially enabling `a < b` commutativity swaps unconditionally inside `pf_add_pos`/`pf_mul_pos` passed `math.exe test` (`12/12`), yet `sentinel/sentinel.js --strict` caught `r_add_comm` leaking into 4 `std/algebra/identities` theorems (`binom_cube_add`, `binom_cube_sub`, `binom_fourth_add`, `binom_fourth_sub`, each `+1` axiom on `1 + 2`). Gated the swap to `(c.add_10 || b > 10)`. Rebuilt with `-Wall -Wextra -Werror` (`0` warnings): `sentinel.js --strict` returned **`6 / 6 PASS`**, `math.exe test` returned **`12 / 12 PASS`**, `grh_2026_engines` `20/20`, `grh_2026_scales` `17/17`, and Layer 0 `7/7`.

### Pass 2 Adversarial Controls (`5 / 5 FAIL-CLOSED`)

| Control | Expected | Result |
| --- | --- | --- |
| `neg6_det3_swap_no_sign` | Reject missing minus sign on 3x3 row swap | `PASS [FAIL-CLOSED]` (`145 ms`) |
| `neg7_compression_no_sq` | Reject unsquared `det(U)` in `compression_det_2x2` | `PASS [FAIL-CLOSED]` (`184 ms`) |
| `neg8_zeros_quad_wrong_sign` | Reject flipped sign in `zeros_strip_quad_id` | `PASS [FAIL-CLOSED]` (`145 ms`) |
| `neg9_resolvent_wrong_order` | Reject `n` instead of `n^2` in `resolvent_taylor_rem` | `PASS [FAIL-CLOSED]` (`143 ms`) |
| `neg10_nat_ring_guard_500` | Reject `300 + 300 = 600` without `add_10` | `PASS [FAIL-CLOSED]` (`172 ms`) |

### `RingProver` Optimization Benchmark (Before vs. After)

| Case | Shape | Before (ms / gas) | After (ms / gas) | Compressed Bytes (Raw) |
| --- | --- | --- | --- | ---: |
| `load_quad_8` | 8 vars, deg 2 | `409 ms` / `132,396` | `287 ms` / `92,706` (**-30.0%**) | `42,681` (`612,464`) |
| `load_quad_12` | 12 vars, deg 2 | `2,516 ms` / `474,064` | `895 ms` / `230,674` (**-51.3%**) | `110,438` (`3,084,776`) |
| `load_quad_16` | 16 vars, deg 2 (136 terms) | `16,258 ms` / `1,270,148` | `3,252 ms` / `434,240` (**-65.8%**, **5.0x faster**) | `209,960` (`9,527,756`, `-97.8%`) |
| `opt_load_quad_20` | 20 vars, deg 2 (210 terms) | not run | `10,562 ms` / `711,896` | `345,813` (`23,599,828`, **`-98.53%`**) |

(On linear sums `opt_load_lin_20` / `opt_load_lin_40`, the new run harness included `eq_cong_succ`, `r_add_succ`, and `r_add_10` in the spec header, reporting `226 ms / 91,250 gas` and `460 ms / 309,390 gas` respectively, compressing `1.13 MB` raw to `140,072 B`.)

## 11. Pass 3: `ShortAndEnough`, `Determinant/Seesaw`, and `New/Reduction` MathIR Blueprint

Total local GRH dual-verified suite is now **102 theorems** (`13 + 12 + 17 + 20 + 21 + 19`) across 6 modules, all `C11: ACCEPT | Rust: ACCEPT` with **0 new axioms** and **0 `sorry`**, plus **16 / 16** adversarial and gap controls failing closed.

### 11.1 `examples/grh_2026_short_enough.{mspec,math}` (21 / 21 Dual-Verified)

Covers `ShortAndEnough.lean`, `MainInequality.lean`, `AdmissibleData.lean`, `Sizes.lean`, `Existence.lean`, and `grh-compact/src/New/Main.lean`:

| Theorem | Source | `thm` hash | Direct / Trans Ax | Bytes (Raw) | Gas |
| --- | --- | --- | ---: | ---: | ---: |
| `span_short_gain_cancel` | `ShortAndEnough.lean:262` | `5007b3f60db2` | 21 / 21 | 7,797 (27,057) | 22,025 |
| `log_inv_gain_factor_term` | `ShortAndEnough.lean:133` | `23f85e014a37` | 15 / 15 | 2,384 (5,008) | 9,524 |
| `finrank_source_half` | `ShortAndEnough.lean:287` | `b645433b3505` | 0 / 0 | 82 (82) | 4,789 |
| `index_le_two_mul_src` | `ShortAndEnough.lean:336` | `0201504b0215` | 9 / 9 | 1,570 (3,713) | 7,966 |
| `theorem_b_eps_cancel` | `ShortAndEnough.lean:366` | `ad432a3ed026` | 18 / 18 | 2,407 (10,097) | 9,140 |
| `theorem_b_log_arg_slack` | `ShortAndEnough.lean:366` | `fa1e0174e8ed` | 18 / 18 | 2,206 (5,458) | 8,732 |
| `theorem_b_span_share` | `ShortAndEnough.lean:395` | `c88ef5c673bd` | 15 / 15 | 1,372 (3,003) | 6,719 |
| `star_compact_error_sum` | `grh-compact/New/Main.lean:119` | `20221945d349` | 22 / 22 | 14,959 (62,686) | 39,041 |
| `one_sided_thick_cancel` | `grh-compact/New/Main.lean:146` | `b5e69b5dbc4a` | 21 / 21 | 7,097 (29,250) | 20,395 |
| `grh_eps_51_upper` | `grh-compact/New/Main.lean:155` | `235e1130be6c` | 20 / 20 | 4,793 (41,669) | 15,150 |
| `grh_eps_51_beta_gap` | `grh-compact/New/Main.lean:155` | `39cdaacab1f0` | 21 / 21 | 3,796 (54,229) | 11,603 |
| `log_level_min_upper_slack` | `AdmissibleData.lean` | `314193489e68` | 21 / 21 | 5,104 (39,579) | 15,951 |
| `log_N_upper_30` | `LevelAndTwists.lean` | `2659db899ca2` | 11 / 12 | 2,516 (17,515) | 10,171 |
| `a_div_x1_lower_exp` | `Sizes.lean:177` | `2018739332b0` | 18 / 18 | 1,476 (2,264) | 8,865 |
| `a_div_x1_upper_exp` | `Sizes.lean:177` | `5d788cd5e169` | 21 / 21 | 9,949 (678,918, **`-98.53%`**) | 19,713 |
| `log_M_div_omega_exp` | `Sizes.lean:215` | `221e07e14375` | 13 / 13 | 1,751 (8,366) | 8,069 |
| `behrend_strict_convexity` | `Existence.lean:71` | `5b3c4eb9f676` | 25 / 25 | 6,748 (27,380) | 18,608 |

(Plus the 4 shared derived helpers `eq_cong_succ`, `r_add_succ`, `r_mul_succ`, `r_add_10`.)

Checks caught live during authoring:
- Layer 0 caught an unused `have hr:` inside `star_compact_error_sum` (`MATHV_ERR_UNUSED_HEAP_SLOT at offset 19339`), enforcing canonical minimal proof encoding.
- `RingProver` caught a `-1` coefficient slip in our draft `log_level_min_upper_slack` (`22 * lb` vs exact `23 * lb`, since `m * lb + 22 * (m - 1) * lb + (m - 1) * lb = 24 * m * lb - 23 * lb`).
- All exponent and constant checks inside the actual Lean files (`eps = (min(re, 1) - 1/2) / 51`, `logLevelMin <= 24 * m * logB`, `log N <= 30 * m * logB`, `1 - 2/b^2 - 2/b^2 = 1 - 4/b^2`, `2 * gainSum` cancellation, Behrend strict convexity) checked out algebraically with zero sign or off-by-one errors.

### 11.2 `examples/grh_2026_determinant_seesaw.{mspec,math}` (19 / 19 Dual-Verified)

Covers `NormOfChain.lean`, `Colength.lean`, `OneMinor.lean` (3x3 crossing blocks), `ShortAndEnough.lean` (seesaw scaling), and `Derivatives/Divisibility/Count.lean` (Legendre bound):

| Theorem | Source | `thm` hash | Direct / Trans Ax | Bytes (Raw) | Gas |
| --- | --- | --- | ---: | ---: | ---: |
| `chain_group_order_cancel` | `NormOfChain.lean:224` | `f931909f123f` | 6 / 6 | 877 (1,518) | 2,787 |
| `chain_lift_rallis_cancel` | `NormOfChain.lean:369` | `d05e7b8d0acc` | 7 / 7 | 1,379 (2,556) | 4,035 |
| `chain_det_ratio_cancel` | `NormOfChain.lean:388` | `be67ca3736f5` | 6 / 6 | 994 (1,701) | 3,105 |
| `card_pairs_le_sq` | `NormOfChain.lean:248` | `5b6ce52d1f94` | 22 / 22 | 2,011 (3,446) | 4,379 |
| `colength_mat2_assoc_00` | `Colength.lean:51` | `0f8c5bf2cad0` | 10 / 10 | 1,569 (4,230) | 4,299 |
| `colength_mat2_snf_det` | `Colength.lean:155` | `3bddaacda12a` | 20 / 20 | 8,267 (41,807) | 18,675 |
| `det_3x3_row1_add_linear` | 3x3 multilinearity (12 vars) | `123a5188905a` | 15 / 15 | 6,286 (37,319) | 15,586 |
| `det_3x3_col1_scale` | 3x3 column scaling (10 vars) | `241a07770261` | 15 / 15 | 4,535 (17,191) | 10,915 |
| `det_3x3_zero_row` | 3x3 zero row | `118ac2ae3f72` | 13 / 13 | 1,881 (6,721) | 4,823 |
| `det_3x3_two_eq_rows` | 3x3 alternating property | `c88cd06a6df4` | 20 / 20 | 3,705 (12,576) | 8,784 |
| `det_3x3_row1_add_mul_row2` | 3x3 Gaussian row op | `9da843d4ffc6` | 20 / 20 | 7,517 (37,077) | 17,066 |
| `m_star_m_3x3_cross` | `OneMinor.lean:74` (3x3) | `1b06cbed3ce4` | 20 / 20 | 2,183 (4,886) | 5,125 |
| `norm_lie_sq_3x3_cross` | `OneMinor.lean:74` (3x3) | `6316cff5ad9d` | 23 / 23 | 5,191 (14,887) | 13,563 |
| `seesaw_period_factor_cancel` | `ShortAndEnough.lean:212` | `993e24a74d33` | 7 / 7 | 724 (957) | 2,341 |
| `legendre_sum_slack` | `Count.lean:67` | `e1c1cf7aa24b` | 19 / 19 | 3,065 (7,334) | 7,373 |

(Plus the 4 shared derived helpers `eq_cong_succ`, `r_add_succ`, `r_mul_succ`, `r_add_10`.)

### 11.3 Pass 3 Verification & MathIR Blueprint

- **3-way WASM check (`C11 == Rust == 53,281 B libmathv.wasm`):** **10 / 10 exact match** (`span_short_gain_cancel` `7.91 ms`, `star_compact_error_sum` `4.53 ms`, `one_sided_thick_cancel` `3.52 ms`, `grh_eps_51_upper` `3.80 ms`, `a_div_x1_upper_exp` `3.88 ms`, `behrend_strict_convexity` `3.38 ms`, `colength_mat2_snf_det` `1.70 ms`, `det_3x3_row1_add_linear` `1.60 ms`, `det_3x3_row1_add_mul_row2` `1.87 ms`, `norm_lie_sq_3x3_cross` `1.62 ms`).
- **Pass 3 adversarial controls (`5 / 5 FAIL-CLOSED`):**
  - `neg11_behrend_wrong_sign` (`140 ms`)
  - `neg12_span_gain_no_factor2` (`136 ms`)
  - `neg13_legendre_flip_sign` (`138 ms`)
  - `neg14_det3_eq_rows_nonzero` (`138 ms`)
  - `neg15_grh_eps_wrong_100` (`171 ms`)
- **MathIR Reduction Blueprint (`scripts/export_grh_mathir.js` -> `docs/GRH_2026_REDUCTION_MATHIR.json`):**
  - **17 files**, **382 extracted Lean declarations**: **`6` `NATIVE_PROVED`**, **`18` `CONDITIONAL_SKELETON`**, **`358` explicit `ISLAND`s**, `fake_axioms_added = 0`, `sorry_count = 0`.
  - Complete links on `MainInequality.lean` (`1/1`), `Zeros/Criterion.lean` (`1/1`), `OneSidedBound.lean` (`4/9`), `ShortAndEnough.lean` (`7/30`), `Sizes.lean` (`5/20`), `Colength.lean` (`2/15`), `Existence.lean` (`1/40`), `LevelAndTwists.lean` (`1/30`), `PrimeSums.lean` (`1/22`), `PrimeNumberTheorem.lean` (`1/12`).
- **Frozen Layer 0 SHA-256:** **7 / 7 exact match** (`std/`, `sentinel/`, and tag `v0.3.0` untouched; kept strictly local).

## 12. Pass 4: `Heights`, `FieldsAndPlaces`, `Magnitudes`, `Vacuum`, and `ElementaryDivisors` (Zero Core Edits)

With `kernel/`, `std/`, and `sentinel/` strictly untouched, Pass 4 adds **41 more dual-verified theorems** across two modules, raising the local GRH suite to **143 / 143 dual-verified theorems** (`13 + 12 + 17 + 20 + 21 + 19 + 22 + 19`, `0` new axioms, `0` `sorry`) and **21 / 21** fail-closed adversarial/gap controls.

### 12.1 `examples/grh_2026_fields_heights_magnitudes.{mspec,math}` (22 / 22 Dual-Verified)

Covers `Heights.lean`, `FieldsAndPlaces.lean`, and `Magnitudes.lean`:

| Theorem | Source | `thm` hash | Direct / Trans Ax | Bytes (Raw) | Gas |
| --- | --- | --- | ---: | ---: | ---: |
| `height_prod_formula_term` | `Heights.lean:54` | `ece9b7ddd6f8` | 18 / 18 | 1,981 (3,402) | 4,388 |
| `height_mul_sum_bound` | `Heights.lean:141` | `d325aecc5977` | 6 / 6 | 1,227 (2,345) | 3,446 |
| `height_neg_le_from_one` | `Heights.lean:225` | `61bc53a88253` | 16 / 16 | 1,117 (1,605) | 2,372 |
| `height_rpow_cancel` | `Heights.lean:94` | `4d4b20d6b4a2` | 5 / 5 | 340 (382) | 1,308 |
| `height_mono_slack` | `Heights.lean:77` | `d0b15aa8a3a8` | 5 / 5 | 673 (1,073) | 2,165 |
| `d_mod_eight_factor` | `FieldsAndPlaces.lean:117` | `fab72beb06a9` | 14 / 14 | 3,927 (20,211) | 10,220 |
| `d_add_one_div_four_even` | `FieldsAndPlaces.lean:117` | `e666451f5392` | 14 / 14 | 2,579 (9,169) | 6,378 |
| `chiK_jacobi_shift_id` | `FieldsAndPlaces.lean:143` | `ac6a2c6554eb` | 5 / 5 | 355 (436) | 1,350 |
| `sixty_four_lt_d_witness` | `FieldsAndPlaces.lean:128` | `b4a8a2c14c40` | 22 / 22 | 5,951 (18,205) | 15,821 |
| `q1_mul_d_dvd_q2_exp` | `FieldsAndPlaces.lean:161` | `55a036c4cb26` | 10 / 10 | 835 (1,813) | 2,109 |
| `tower_deg_rec` | `FieldsAndPlaces.lean:104` | `1e649000e70f` | 8 / 8 | 1,217 (3,218) | 3,410 |
| `magnitudes_const_bound_ge_d` | `Magnitudes.lean:53` | `004daeab7a5b` | 13 / 13 | 2,249 (6,339) | 5,407 |
| `magnitudes_lift_weight_eq` | `Magnitudes.lean:127` | `8e7e8e585645` | 12 / 12 | 1,860 (4,566) | 4,716 |
| `magnitudes_weight_choice_zero` | `Magnitudes.lean:107` | `16020b7a4e42` | 16 / 16 | 1,471 (2,797) | 3,275 |
| `magnitudes_mem_icc_upper` | `Magnitudes.lean:180` | `ef34686670d8` | 5 / 5 | 466 (646) | 1,653 |
| `magnitudes_pow_exp` | `Magnitudes.lean:226` | `5ed731553f19` | 6 / 6 | 490 (711) | 1,634 |
| `magnitudes_sqrt_exp` | `Magnitudes.lean:226` | `e5584ce573cb` | 10 / 10 | 1,535 (4,031) | 4,350 |
| `magnitudes_mul_exp` | `Magnitudes.lean:226` | `1d4f7f1bd94f` | 6 / 6 | 663 (1,002) | 2,046 |

(Plus the 4 shared derived helpers `eq_cong_succ`, `r_add_succ`, `r_mul_succ`, `r_add_10`.)

### 12.2 `examples/grh_2026_vacuum_elemdiv.{mspec,math}` (19 / 19 Dual-Verified)

Covers `Vacuum/Divisibility.lean`, `ElementaryDivisorTheorem.lean`, `Depth.lean`, and `DefectCount.lean`:

| Theorem | Source | `thm` hash | Direct / Trans Ax | Bytes (Raw) | Gas |
| --- | --- | --- | ---: | ---: | ---: |
| `vacuum_jet_scale_factor` | `Vacuum/Divisibility.lean:99` | `4dceaf4f95df` | 5 / 5 | 602 (986) | 1,959 |
| `vacuum_area_scale_assoc` | `Vacuum/Divisibility.lean:73` | `60d217471708` | 6 / 6 | 679 (1,000) | 2,017 |
| `elemdiv_proj_complement_id` | `ElementaryDivisorTheorem.lean:69` | `9388e48a4c93` | 17 / 17 | 1,504 (3,401) | 3,179 |
| `elemdiv_proj_ker_zero` | `ElementaryDivisorTheorem.lean:69` | `908dbc1ade39` | 18 / 18 | 2,089 (4,447) | 4,691 |
| `elemdiv_smith_reconstruct` | `ElementaryDivisorTheorem.lean:69` | `abed1792ee42` | 19 / 19 | 4,151 (11,996) | 10,253 |
| `elemdiv_smith_left_apply` | `ElementaryDivisorTheorem.lean:69` | `d690aeafa542` | 12 / 12 | 1,352 (2,503) | 3,328 |
| `depth_sum_deep_indicator` | `Depth.lean:60` | `5592988824f1` | 11 / 11 | 966 (1,808) | 2,435 |
| `depth_deep_order_exp_sum` | `Depth.lean:102` | `aca2a269eb1f` | 11 / 11 | 3,034 (8,047) | 7,827 |
| `depth_deep_order_le_q` | `Depth.lean:102` | `6bf7f790f4a5` | 5 / 5 | 348 (484) | 1,231 |
| `depth_odd_even_index` | `Depth.lean:73` | `a4a420274a0b` | 15 / 15 | 1,646 (4,170) | 3,949 |
| `defect_borel_flag_cancel` | `DefectCount.lean:104` | `051bbcb9fec9` | 5 / 5 | 330 (364) | 1,226 |
| `defect_flag_factor_q2` | `DefectCount.lean:104` | `ccf5d751caaf` | 21 / 21 | 2,110 (3,909) | 4,525 |
| `defect_flag_factor_q3` | `DefectCount.lean:104` | `da612747e23a` | 21 / 21 | 3,321 (8,586) | 7,747 |
| `defect_gl2_borel_size` | `DefectCount.lean:104` | `5b4ac885cc85` | 23 / 23 | 6,065 (19,248) | 15,064 |
| `defect_gl3_borel_size` | `DefectCount.lean:104` | `a218b0848d10` | 24 / 24 | 24,398 (157,421, `-84.5%`) | 54,946 |

(Plus the 4 shared derived helpers `eq_cong_succ`, `r_add_succ`, `r_mul_succ`, `r_add_10`.)

### 12.3 Pass 4 Verification & Updated MathIR Blueprint

- **3-way WASM check (`C11 == Rust == 53,281 B libmathv.wasm`):** **10 / 10 exact match** (`height_prod_formula_term` `5.26 ms`, `d_mod_eight_factor` `1.34 ms`, `sixty_four_lt_d_witness` `1.59 ms`, `magnitudes_const_bound_ge_d` `0.83 ms`, `magnitudes_lift_weight_eq` `0.76 ms`, `elemdiv_smith_reconstruct` `1.04 ms`, `elemdiv_smith_left_apply` `0.62 ms`, `depth_deep_order_exp_sum` `0.80 ms`, `defect_gl2_borel_size` `1.19 ms`, `defect_gl3_borel_size` `3.66 ms`).
- **Pass 4 adversarial controls (`5 / 5 FAIL-CLOSED`):**
  - `neg16_gl3_flag_wrong_sign` (`143 ms`)
  - `neg17_elemdiv_no_cancel` (`138 ms`)
  - `neg18_depth_drop_factor2` (`139 ms`)
  - `neg19_d_mod8_wrong_div4` (`140 ms`)
  - `neg20_prod_formula_same_sign` (`139 ms`)
- **Updated MathIR Blueprint (`docs/GRH_2026_REDUCTION_MATHIR.json`):**
  - **17 files**, **382 extracted Lean declarations**: **`13` `NATIVE_PROVED`**, **`25` `CONDITIONAL_SKELETON`**, **`344` explicit `ISLAND`s**, `fake_axioms_added = 0`, `sorry_count = 0`.
  - Newly linked files: `Heights.lean` (`5/14`), `FieldsAndPlaces.lean` (`5/45`), `Magnitudes.lean` (`4/42`).
- **Frozen Layer 0 SHA-256:** **7 / 7 exact match** (`kernel/`, `std/`, `sentinel/`, and tag `v0.3.0` untouched; kept strictly local).

