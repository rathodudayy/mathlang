'use strict';
/**
 * Human-readable textbook projections for preloaded proof bundles in site/index.json.
 * Pure presentation metadata: Layer 0 (libmathv.wasm) verifies only canonical MSP1 + MPB1 bytes.
 */
const READABLE_PROOFS = {
  // ===== Jacobian 2026 (Alpoge-Fable counterexample, dim >= 3) =====
  det_row3_cofactor: {
    statement: 'det(A) = a31·M31 − a32·M32 + a33·M33',
    summary: 'Generic Laplace expansion along row 3 for any 3×3 matrix over a commutative ring.',
    steps: [
      { expr: 'a11(a22·a33 − a23·a32) − a12(a21·a33 − a23·a31) + a13(a21·a32 − a22·a31)', note: 'Row-1 expansion' },
      { expr: '= a31(a12·a23 − a13·a22) − a32(a11·a23 − a13·a21) + a33(a11·a22 − a12·a21)', note: 'Regroup by ring laws (row 3)' },
    ],
  },
  m31_ts: {
    statement: 'M31 = u²·(3su² − 1 − t + 12t² + 9t³)',
    summary: 'Factors the first row-3 minor in invariants t = xy, u = 1 + xy, s = x²z.',
    steps: [
      { expr: 'M31 = J12·J23 − J13·J22', note: 'Definition of minor M31' },
      { expr: '= u²·(3su² − 1 − t + 12t² + 9t³)', note: 'Substitute t = xy, u = 1 + t, s = x²z and normalize in R' },
    ],
  },
  neg_j32_m32_ts: {
    statement: '−J32·M32 = −9u²·(su² + t²(4 + 3t))',
    summary: 'Multiplies minor M32 by −J32 = 3x² and factors in t, u, s.',
    steps: [
      { expr: '−(−3x²)·(J11·J23 − J13·J21)', note: 'Second row-3 cofactor term' },
      { expr: '= −9u²·(su² + t²(4 + 3t))', note: 'Factor u² and collect in t = xy, s = x²z' },
    ],
  },
  j33_m33_ts: {
    statement: 'J33·M33 = −(3tu²s + t³(7+6t))(1+6su+24t+27t²) + (3su²+t(8+21t+12t²))(3su(1+3t)+6t²(2+3t))',
    summary: 'Distributes x³ from J33 = −x³ across both terms of M33 using entry lemmas j11_ts..j21_ts.',
    steps: [
      { expr: '(−x³)·(J11·J22 − J12·J21)', note: 'Third row-3 cofactor term' },
      { expr: '= −((x³·J11)·J22) + (x·J12)·(x²·J21)', note: 'j33_distrib' },
      { expr: '= −(3tu²s + t³(7+6t))(1+6su+24t+27t²) + (3su²+t(8+21t+12t²))(3su(1+3t)+6t²(2+3t))', note: 'Apply j11_ts, j22_ts, j12_ts, j21_ts' },
    ],
  },
  collapse_ts: {
    statement: 'J31·M31 + (−J32·M32) + J33·M33 = −2',
    summary: 'Full 2-variable (t, s) collapse proving all coefficients of s², s¹, and tᵏ (k ≥ 1) vanish, leaving −2. Compresses 16.5 MB raw to 288 KB (−98.3%).',
    steps: [
      { expr: '(2 − 6t − 3s)·u²·(3su² − 1 − t + 12t² + 9t³)', note: 'Row-3 term 1 (J31·M31)' },
      { expr: '  − 9u²·(su² + t²(4 + 3t))', note: 'Row-3 term 2 (−J32·M32)' },
      { expr: '  + J33·M33(t, s)', note: 'Row-3 term 3' },
      { expr: '= 0·s² + 0·s + (−2)', note: 'Degree-in-s normalization in commutative ring R' },
      { expr: '= −2', note: 'All higher terms cancel identically' },
    ],
  },
  jacobian_det_eq_neg2: {
    statement: '∀ x, y, z ∈ R: det J(F)(x, y, z) = −2',
    summary: 'Top-level constant nonzero Jacobian theorem for the July 2026 Alpoge-Fable map (dim ≥ 3). Note: checking J_ij = ∂F_i/∂x_j is by inspection.',
    steps: [
      { expr: 'det J(x, y, z)', note: 'Un-abbreviated 3×3 determinant of explicit J_ij' },
      { expr: '= J31·M31 − J32·M32 + J33·M33', note: 'det_row3_cofactor' },
      { expr: '= J31·M31(t,u,s) + (−J32·M32)(t,u,s) + (J33·M33)(t,u,s)', note: 'm31_ts, neg_sub_mul_l, neg_j32_m32_ts, j33_m33_ts' },
      { expr: '= −2', note: 'collapse_ts (16.5 MB raw -> 288 KB DAG)' },
    ],
  },
  eval_p1_f1: {
    statement: 'F1(0, 0, −h²) = −h²',
    summary: 'Unconditional evaluation of F1 at collision point p1 = (0, 0, −h²).',
    steps: [
      { expr: '(1 + 0·0)³·(−h²) + 0²·(1 + 0·0)·(4 + 3·0·0)', note: 'Substitute x = 0, y = 0, z = −h²' },
      { expr: '= −h²', note: 'ring normalization' },
    ],
  },
  eval_p1_f2: {
    statement: 'F2(0, 0, −h²) = 0',
    summary: 'Unconditional evaluation of F2 at collision point p1 = (0, 0, −h²).',
    steps: [
      { expr: '0 + 3·0·(1 + 0·0)²·(−h²) + 3·0·0²·(4 + 3·0·0)', note: 'Substitute x = 0, y = 0, z = −h²' },
      { expr: '= 0', note: 'ring normalization' },
    ],
  },
  eval_p1_f3: {
    statement: 'F3(0, 0, −h²) = 0',
    summary: 'Unconditional evaluation of F3 at collision point p1 = (0, 0, −h²).',
    steps: [
      { expr: '2·0 − 3·0²·0 − 0³·(−h²)', note: 'Substitute x = 0, y = 0, z = −h²' },
      { expr: '= 0', note: 'ring normalization' },
    ],
  },
  collision_p2_f1: {
    statement: '2h = 1  ⇒  F1(1, −3h, 13h) = −h²',
    summary: 'First coordinate of the 3-to-1 collision at p2 = (1, −3h, 13h), matching F1(p1).',
    steps: [
      { expr: 'F1(1, −3h, 13h) + h² = h·(13 − 54h + 54h²)·(1 − 2h)', note: 'rem_p2_f1 (exact factorization)' },
      { expr: '= h·(13 − 54h + 54h²)·(1 − 1) = 0', note: 'Substitute hypothesis 2h = 1' },
      { expr: 'F1(1, −3h, 13h) = −h²', note: 'Subtract h² from both sides' },
    ],
  },
  collision_p2_f2: {
    statement: '2h = 1  ⇒  F2(1, −3h, 13h) = 0',
    summary: 'Second coordinate of the 3-to-1 collision at p2 = (1, −3h, 13h), matching F2(p1).',
    steps: [
      { expr: 'F2(1, −3h, 13h) = 18h·(2 − 3h)·(1 − 2h)', note: 'rem_p2_f2 (exact factorization)' },
      { expr: '= 18h·(2 − 3h)·(1 − 1) = 0', note: 'Substitute hypothesis 2h = 1' },
    ],
  },
  collision_p2_f3: {
    statement: '2h = 1  ⇒  F3(1, −3h, 13h) = 0',
    summary: 'Third coordinate of the 3-to-1 collision at p2 = (1, −3h, 13h), matching F3(p1).',
    steps: [
      { expr: 'F3(1, −3h, 13h) = −2·(2h − 1)', note: 'rem_p2_f3 (exact factorization)' },
      { expr: '= −2·(1 − 1) = 0', note: 'Substitute hypothesis 2h = 1' },
    ],
  },
  collision_p3_f1: {
    statement: '2h = 1  ⇒  F1(−1, 3h, 13h) = −h²',
    summary: 'First coordinate of the 3-to-1 collision at p3 = (−1, 3h, 13h), matching F1(p1).',
    steps: [
      { expr: 'F1(−1, 3h, 13h) + h² = h·(13 − 54h + 54h²)·(1 − 2h)', note: 'rem_p3_f1 (exact factorization)' },
      { expr: '= 0  ⇒  F1(−1, 3h, 13h) = −h²', note: 'Substitute hypothesis 2h = 1' },
    ],
  },
  collision_p3_f2: {
    statement: '2h = 1  ⇒  F2(−1, 3h, 13h) = 0',
    summary: 'Second coordinate of the 3-to-1 collision at p3 = (−1, 3h, 13h), matching F2(p1).',
    steps: [
      { expr: 'F2(−1, 3h, 13h) = −18h·(2 − 3h)·(1 − 2h)', note: 'rem_p3_f2 (exact factorization)' },
      { expr: '= −18h·(2 − 3h)·(1 − 1) = 0', note: 'Substitute hypothesis 2h = 1' },
    ],
  },
  collision_p3_f3: {
    statement: '2h = 1  ⇒  F3(−1, 3h, 13h) = 0',
    summary: 'Third coordinate of the 3-to-1 collision at p3 = (−1, 3h, 13h), matching F3(p1).',
    steps: [
      { expr: 'F3(−1, 3h, 13h) = 2·(2h − 1)', note: 'rem_p3_f3 (exact factorization)' },
      { expr: '= 2·(1 − 1) = 0', note: 'Substitute hypothesis 2h = 1' },
    ],
  },

  // ===== Brocard-Ramanujan 2026 (Tariolle, arXiv:2612.26449; finite range only) =====
  brocard_sol_4: {
    statement: '4·3·2·1 + 1 = 5·5',
    summary: 'Ramanujan solution n = 4 (4! + 1 = 25 = 5²). Scope: finite range & modular sieve; n ≥ 10⁶ bound lives in Lean 4.',
    steps: [
      { expr: '4·3·2·1 + 1 = 24 + 1 = 25', note: 'Direct ring normalization' },
      { expr: '= 5·5', note: 'Matches 5²' },
    ],
  },
  brocard_sol_5: {
    statement: '5·4·3·2·1 + 1 = 11·11',
    summary: 'Ramanujan solution n = 5 (5! + 1 = 121 = 11²).',
    steps: [
      { expr: '5·4·3·2·1 + 1 = 120 + 1 = 121', note: 'Direct ring normalization' },
      { expr: '= 11·11', note: 'Matches 11²' },
    ],
  },
  fact_7_eq: {
    statement: '7·6·5·4·3·2·1 = 10·(10·50 + 4)',
    summary: 'Factors 7! = 5040 in base 10 via small steps (1.66 MB raw compressed to 33.8 KB, −98%).',
    steps: [
      { expr: '7·6·5·4·3·2·1 = (((42·5)·4)·3)·2', note: 'r_mul_one + 7·6 = 42' },
      { expr: '= (((10·21)·4)·3)·2 = 10·((84·3)·2)', note: '42·5 = 10·21 + r_mul_assoc + 21·4 = 84' },
      { expr: '= 10·((10·25 + 2)·2) = 10·(10·50 + 4)', note: '84·3 = 252, 252·2 = 504' },
    ],
  },
  ten_50_plus_4: {
    statement: '10·50 + 4 = 10·(7·7) + (7·1 + 1·7)',
    summary: 'Rewrites 504 into the cross-term form used by scale10_step(7, 1, 7, 1).',
    steps: [
      { expr: '10·50 + 4 = 504', note: 'Expand tens digit' },
      { expr: '= 490 + 14 = 10·(7·7) + (7·1 + 1·7)', note: 'Ring normalization' },
    ],
  },
  ten_7_plus_1: {
    statement: '10·7 + 1 = 71',
    summary: 'Small base-10 identity used to close brocard_sol_7.',
    steps: [
      { expr: '10·7 + 1 = 70 + 1 = 71', note: 'Ring normalization' },
    ],
  },
  brocard_sol_7: {
    statement: '7·6·5·4·3·2·1 + 1 = 71·71',
    summary: 'Ramanujan solution n = 7 (7! + 1 = 5041 = 71²) in 1,057 B via factored base-10 steps. Note: n ≥ 10⁶ bound lives in Lean 4.',
    steps: [
      { expr: '7! + 1 = 10·(10·50 + 4) + 1', note: 'fact_7_eq' },
      { expr: '= 10·(10·(7·7) + (7·1 + 1·7)) + 1', note: 'ten_50_plus_4' },
      { expr: '= 10·(10·(7·7) + (7·1 + 1·7)) + 1·1', note: 'r_mul_one' },
      { expr: '= (10·7 + 1)·(10·7 + 1)', note: 'scale10_step(7, 1, 7, 1)' },
      { expr: '= 71·71', note: 'ten_7_plus_1' },
    ],
  },
  brocard_excl_6_mod7: {
    statement: '6·5·4·3·2·1 + 1 = 7·103',
    summary: 'Shows 6! + 1 = 721 is divisible by 7 (also ruled out strictly between 26² and 27²).',
    steps: [
      { expr: '6! + 1 = 10·72 + 1', note: 'fact_6_eq' },
      { expr: '= 10·(7·10 + 2) + 1 = 7·(10·10) + (10·2 + 1)', note: 'r_mul_add_l + mul_swap_l' },
      { expr: '= 7·(10·10 + 3) = 7·103', note: '21 = 7·3 + r_mul_add_l' },
    ],
  },
  brocard_mod_n2_p7: {
    statement: '2·1 + 1 + 2² = 7·1',
    summary: 'Modular obstruction witness at n = 2, p = 7 ≡ 3 (mod 4), a = 2.',
    steps: [
      { expr: '2! + 1 + 2² = 2 + 1 + 4 = 7 = 7·1', note: 'Since −1 is non-square mod 7, 2! + 1 cannot be a square' },
    ],
  },
  brocard_mod_n8_p11: {
    statement: '8! + 1 + 4² = 11·3667',
    summary: 'Stepwise modular certificate at n = 8, p = 11 ≡ 3 (mod 4), a = 4 (direct_ax = 0, trans_ax = 17).',
    steps: [
      { expr: '8! = 11·3665 + 5', note: 'mf_p11_k8 (stepwise mod 11 chain from 2! to 8!)' },
      { expr: '5 + 1 + 4² = 22 = 11·2', note: 'mc_n8_p11' },
      { expr: '8! + 1 + 4² = 11·(3665 + 2) = 11·3667', note: 'mod_close (since −1 is non-square mod 11)' },
    ],
  },
  brocard_mod_n9_p11: {
    statement: '9! + 1 + 3² = 11·32990',
    summary: 'Stepwise modular certificate at n = 9, p = 11 ≡ 3 (mod 4), a = 3 (direct_ax = 0, trans_ax = 17).',
    steps: [
      { expr: '9! = 11·32989 + 1', note: 'mf_p11_k9 (reuses mf_p11_k8; 5·9 = 11·4 + 1)' },
      { expr: '1 + 1 + 3² = 11 = 11·1', note: 'mc_n9_p11' },
      { expr: '9! + 1 + 3² = 11·(32989 + 1) = 11·32990', note: 'mod_close' },
    ],
  },
  brocard_mod_n10_p19: {
    statement: '10! + 1 + 3² = 19·190990',
    summary: 'Stepwise modular certificate at n = 10, p = 19 ≡ 3 (mod 4), a = 3 (direct_ax = 0, trans_ax = 17).',
    steps: [
      { expr: '10! = 19·190989 + 9', note: 'mf_p19_k10 (stepwise mod 19 chain from 2! to 10!)' },
      { expr: '9 + 1 + 3² = 19 = 19·1', note: 'mc_n10_p19' },
      { expr: '10! + 1 + 3² = 19·(190989 + 1) = 19·190990', note: 'mod_close (since −1 is non-square mod 19)' },
    ],
  },
  brocard_mod_n15_p43: {
    statement: '15! + 1 + 1² = 43·30411031814',
    summary: 'Stepwise modular certificate at n = 15, p = 43 ≡ 3 (mod 4), a = 1 (direct_ax = 0, trans_ax = 17).',
    steps: [
      { expr: '15! = 43·30411031813 + 41', note: 'mf_p43_k15 (stepwise mod 43 chain from 2! to 15!)' },
      { expr: '41 + 1 + 1² = 43 = 43·1', note: 'mc_n15_p43' },
      { expr: '15! + 1 + 1² = 43·(30411031813 + 1) = 43·30411031814', note: 'mod_close' },
    ],
  },
  z4_sq_rem_3: {
    statement: '∀ k ∈ R: (4k + 3)² = 4·(4k² + 6k + 2) + 1',
    summary: 'Representative residue class (full mod-4 cover r = 0..3 proved in examples/brocard_ramanujan_2026.math; zero new axioms). Squares are only 0 or 1 mod 4.',
    steps: [
      { expr: '(4k + 3)² = 16k² + 24k + 9', note: 'Expand square' },
      { expr: '= 4·(4k² + 6k + 2) + 1', note: 'Remainder is 1 ≠ 3 (rules out n! + 1 ≡ 3 mod 4)' },
    ],
  },
  z7_neg1_nsq_3: {
    statement: '∀ k ∈ R: (7k + 3)² + 1 = 7·(7k² + 6k + 1) + 3',
    summary: 'Representative residue class (full mod-7 cover r = 0..3 proved in examples/brocard_ramanujan_2026.math; zero new axioms). Remainders of x² + 1 mod 7 are {1, 2, 5, 3}, never 0.',
    steps: [
      { expr: '(7k + 3)² + 1 = 49k² + 42k + 10', note: 'Expand square + 1' },
      { expr: '= 7·(7k² + 6k + 1) + 3', note: 'Non-zero remainder 3 mod 7' },
    ],
  },
  z11_neg1_nsq_4: {
    statement: '∀ k ∈ R: (11k + 4)² + 1 = 11·(11k² + 8k + 1) + 6',
    summary: 'Representative residue class (full mod-11 cover r = 0..5 proved in examples/brocard_ramanujan_2026.math; zero new axioms). Remainders of x² + 1 mod 11 are {1, 2, 5, 10, 6, 4}, never 0.',
    steps: [
      { expr: '(11k + 4)² + 1 = 121k² + 88k + 17', note: 'Expand square + 1' },
      { expr: '= 11·(11k² + 8k + 1) + 6', note: 'Non-zero remainder 6 mod 11' },
    ],
  },
  z19_neg1_nsq_3: {
    statement: '∀ k ∈ R: (19k + 3)² + 1 = 19·(19k² + 6k + 0) + 10',
    summary: 'Representative residue class (full mod-19 cover r = 0..9 proved in examples/brocard_ramanujan_2026.math; zero new axioms). Remainders of x² + 1 mod 19 are {1, 2, 5, 10, 17, 7, 18, 12, 8, 6}, never 0.',
    steps: [
      { expr: '(19k + 3)² + 1 = 361k² + 114k + 10', note: 'Expand square + 1' },
      { expr: '= 19·(19k² + 6k + 0) + 10', note: 'Non-zero remainder 10 mod 19' },
    ],
  },

  // ===== zf_157 Core (Alex Gu / google-deepmind/cryptids, Dec 12, 2026) =====
  cantor_base_zero: {
    statement: 'D(0, 0) = 0',
    summary: 'Base value of doubled Cantor pairing D(x, y) = (x+y)(x+y+1) + 2y. Scope: core arithmetization only; full 157-state TM & BB(157) live in Lean 4.',
    steps: [
      { expr: 'D(0, 0) = (0 + 0)·(0 + 0 + 1) + 2·0', note: 'Unfold cantor_d' },
      { expr: '= 0', note: 'nat_ring' },
    ],
  },
  cantor_even_ex_even: {
    statement: '∀ q, y ∈ ℕ: ∃ k ∈ ℕ, (2q)(2q + 1) + 2y = 2k',
    summary: 'Existential evenness witness on even-sum diagonals (x + y = 2q) proved via ex_intro with zero new axioms.',
    steps: [
      { expr: '(2q)(2q + 1) + 2y = 2·(q(2q + 1) + y)', note: 'cantor_even_even_sum' },
      { expr: 'witness k := q(2q + 1) + y', note: 'sb_mul, sb_const, sb_var, sb_eq_intro' },
      { expr: '∃ k ∈ ℕ, (2q)(2q + 1) + 2y = 2k', note: 'ex_intro' },
    ],
  },
  cantor_diag_wrap: {
    statement: '∀ y ∈ ℕ: D(y + 1, 0) = D(0, y) + 2',
    summary: 'Wrapping from the end of diagonal y to the start of diagonal y + 1 advances D by exactly 2.',
    steps: [
      { expr: 'D(y + 1, 0) = (y + 1)(y + 2) + 0', note: 'Unfold cantor_d' },
      { expr: '= y² + 3y + 2 = y(y + 1) + 2y + 2', note: 'nat_ring' },
      { expr: '= D(0, y) + 2', note: 'Fold cantor_d' },
    ],
  },
  tag_mem_ne_zero: {
    statement: '∀ a, b ∈ ℕ: tag_mem(a, b) ≠ 0',
    summary: 'Universal separation of membership tags using 4·D(a, b) + 1 = S(4·D(a, b)) as a division-free mod-4 carrier via succ_ne_zero (note: D = 2·C, so zf_157\'s 4·C + r = 2·D + r).',
    steps: [
      { expr: 'tag_mem(a, b) = S(4·D(a, b))', note: 'Unfold tag_mem' },
      { expr: 'S(4·D(a, b)) ≠ 0', note: 'succ_ne_zero (zero new axioms)' },
    ],
  },
  imp_base_zero: {
    statement: '(tag_imp(0, 0) = 3) ∧ (tag_imp(0, 0) ≠ 0)',
    summary: 'Implication tag base equals 3 and is distinct from 0 (tag_eq(0, 0) = 0); uses 4·D + r as a division-free mod-4 carrier (D = 2·C, so 4·C + r = 2·D + r).',
    steps: [
      { expr: 'tag_imp(0, 0) = 4·D(0, 0) + 3 = 3', note: 'tag_imp_base' },
      { expr: 'tag_imp(0, 0) = S(S(S(4·D(0, 0)))) ≠ 0', note: 'tag_imp_ne_zero (succ_ne_zero)' },
      { expr: '(tag_imp(0, 0) = 3) ∧ (tag_imp(0, 0) ≠ 0)', note: 'and_intro' },
    ],
  },
  zf_imp_self: {
    statement: '∀ p ∈ Prop: p → p',
    summary: 'Minimal Hilbert identity proof (exact SHA-256 hash f8f31b4ca74a converges identically with std.core.logic.imp_self).',
    steps: [
      { expr: 'h1: p → ((p → p) → p)', note: 'ax_k(p, p → p)' },
      { expr: 'h2: (p → ((p → p) → p)) → ((p → (p → p)) → (p → p))', note: 'ax_s(p, p → p, p)' },
      { expr: 'h3: (p → (p → p)) → (p → p)', note: 'ax_mp(h1, h2)' },
      { expr: 'h4: p → (p → p)', note: 'ax_k(p, p)' },
      { expr: 'p → p', note: 'ax_mp(h4, h3)' },
    ],
  },

  // ===== Selected std/ highlights =====
  gnomon_identity: {
    statement: '∀ s ∈ ℕ: s² + gnomon(s) = (s + 1)²',
    summary: 'Adding the L-shaped gnomon (2s + 1) advances the square chamber [s², (s+1)²] with zero custom GPS axioms.',
    steps: [
      { expr: 's² + gnomon(s) = s² + (2s + 1)', note: 'Unfold gnomon' },
      { expr: '= s·s + ((s + s) + 1) = (s·s + s) + (s + 1)', note: 'pow_two, two_mul, add_assoc' },
      { expr: '= s(s + 1) + 1·(s + 1) = (s + 1)(s + 1)', note: 'mul_add_left, mul_add_right' },
      { expr: '= (s + 1)²', note: 'Fold pow_two' },
    ],
  },
  pronic_chamber_split: {
    statement: '∀ s ∈ ℕ: pronic(s) + (s + 1) = (s + 1)²',
    summary: 'Splits the upper edge of chamber [s², (s+1)²] at the pronic midpoint s(s + 1).',
    steps: [
      { expr: 'pronic(s) + (s + 1) = s(s + 1) + 1·(s + 1)', note: 'Unfold pronic, one_mul' },
      { expr: '= (s + 1)(s + 1) = (s + 1)²', note: 'mul_add_right, pow_two' },
    ],
  },
  euclid_pythagorean: {
    statement: '∀ m, n ∈ R: (m² + n²)² = (m² − n²)² + (2mn)²',
    summary: 'Euclid parameterization of Pythagorean triples proved in any commutative ring.',
    steps: [
      { expr: '(m² − n²)² + (2mn)² = (m⁴ − 2m²n² + n⁴) + 4m²n²', note: 'Expand squares' },
      { expr: '= m⁴ + 2m²n² + n⁴ = (m² + n²)²', note: 'Combine middle terms' },
    ],
  },

  // ===== Canonical Binary Peano (O((log N)^2), zero new axioms) =====
  bin_ramanujan_7: {
    statement: '5040 + 1 = 71 · 71',
    summary: 'Proves 7! + 1 = 71² directly in Canonical Peano using derived binary numerals (bit0/bit1) and the nat_bin; tactic, with zero new axioms.',
    steps: [
      { expr: '5040 = bit0^4(bit1(bit0(bit1(bit1(bit0(bit0(1)))))))', note: 'Lower decimal literal to canonical binary tree' },
      { expr: '5040 + 1 = bit1(bit0^3(...)) = 5041', note: 'O(log N) binary addition with zero unary succ chains' },
      { expr: '71 · 71 = 5041', note: 'O((log N)^2) binary shift-and-add multiplication' },
    ],
  },
  bin_big_mul: {
    statement: '12345 · 67890 = 838102050',
    summary: 'Verifies ~838 million multiplication directly in Canonical Peano (zero new axioms) in ~6.2 KB MPB1 and < 1.2 ms in WASM.',
    steps: [
      { expr: '12345 = 11000000111001₂, 67890 = 10000100100110010₂', note: 'Canonical bit0/bit1 representation' },
      { expr: '12345 · 67890 = 838102050', note: 'Derived mul_bit0_l/r and mul_bit1_bit1 reduction' },
    ],
  },

  // ===== Core Logic =====
  imp_self: {
    statement: '∀ p ∈ Prop: p → p',
    summary: 'Proves that every proposition implies itself using only the Hilbert K and S axioms and Modus Ponens.',
    steps: [
      { expr: 'p → ((p → p) → p)', note: 'Instance of ax_k' },
      { expr: '(p → ((p → p) → p)) → ((p → (p → p)) → (p → p))', note: 'Instance of ax_s' },
      { expr: '(p → (p → p)) → (p → p)', note: 'Modus Ponens (ax_mp)' },
      { expr: 'p → (p → p)', note: 'Instance of ax_k' },
      { expr: 'p → p', note: 'Modus Ponens (ax_mp)' },
    ],
  },
  imp_trans: {
    statement: '∀ p, q, r ∈ Prop: (p → q) → ((q → r) → (p → r))',
    summary: 'Transitivity of implication derived in Hilbert propositional calculus without extra axioms.',
    steps: [
      { expr: '(q → r) → (p → (q → r))', note: 'ax_k' },
      { expr: '(p → (q → r)) → ((p → q) → (p → r))', note: 'ax_s' },
      { expr: '(p → q) → ((q → r) → (p → r))', note: 'Chain via ax_mp and ax_s' },
    ],
  },

  // ===== Minimal Peano =====
  add_comm: {
    statement: '∀ a, b ∈ ℕ: a + b = b + a',
    summary: 'Commutativity of natural number addition proved strictly by Peano induction (zero postulated semiring axioms).',
    steps: [
      { expr: 'Base (b = 0): a + 0 = a = 0 + a', note: 'add_zero and zero_add' },
      { expr: 'Step (b = S(k)): a + S(k) = S(a + k) = S(k + a) = S(k) + a', note: 'add_succ, IH, and succ_add' },
    ],
  },
  mul_assoc: {
    statement: '∀ a, b, c ∈ ℕ: (a · b) · c = a · (b · c)',
    summary: 'Associativity of natural number multiplication proved by Peano induction using distributivity.',
    steps: [
      { expr: 'Base (c = 0): (a · b) · 0 = 0 = a · (b · 0)', note: 'mul_zero' },
      { expr: 'Step (c = S(k)): (a · b) · S(k) = (a · b) · k + a · b', note: 'mul_succ' },
      { expr: '= a · (b · k) + a · b = a · (b · k + b) = a · (b · S(k))', note: 'IH, mul_add_left, and mul_succ' },
    ],
  },
  mul_add_left: {
    statement: '∀ a, b, c ∈ ℕ: a · (b + c) = a · b + a · c',
    summary: 'Left distributivity of multiplication over addition proved by Peano induction on c.',
    steps: [
      { expr: 'Base (c = 0): a · (b + 0) = a · b = a · b + a · 0', note: 'add_zero and mul_zero' },
      { expr: 'Step (c = S(k)): a · (b + S(k)) = a · S(b + k) = a · (b + k) + a', note: 'add_succ and mul_succ' },
      { expr: '= (a · b + a · k) + a = a · b + (a · k + a) = a · b + a · S(k)', note: 'IH, add_assoc, and mul_succ' },
    ],
  },

  // ===== Number Theory & GPS =====
  div_trans: {
    statement: '∀ a, b, c ∈ ℕ: (a ∣ b) ∧ (b ∣ c) → (a ∣ c)',
    summary: 'If a divides b and b divides c, then a divides c.',
    steps: [
      { expr: 'b = a · k₁ and c = b · k₂', note: 'Unfold divisibility witnesses' },
      { expr: 'c = (a · k₁) · k₂ = a · (k₁ · k₂)', note: 'mul_assoc gives witness k₁ · k₂' },
    ],
  },
  pronic_eq_sq_add: {
    statement: '∀ s ∈ ℕ: pronic(s) = s² + s',
    summary: 'Connects the pronic midpoint s(s + 1) to s² + s inside the GPS chamber [s², (s + 1)²].',
    steps: [
      { expr: 'pronic(s) = s · (s + 1) = s · s + s · 1', note: 'Unfold pronic and mul_add_left' },
      { expr: '= s² + s', note: 'pow_two and mul_one' },
    ],
  },
  double_chamber_span: {
    statement: '∀ s ∈ ℕ: s² + (gnomon(s) + gnomon(s + 1)) = (s + 2)²',
    summary: 'Advancing across two consecutive gnomons spans the double chamber from s² to (s + 2)².',
    steps: [
      { expr: 's² + gnomon(s) = (s + 1)²', note: 'gnomon_identity at s' },
      { expr: '(s + 1)² + gnomon(s + 1) = (s + 2)²', note: 'gnomon_identity at s + 1' },
      { expr: 's² + (gnomon(s) + gnomon(s + 1)) = (s + 2)²', note: 'add_assoc' },
    ],
  },

  // ===== Certified Magma Countermodels =====
  cm_left_id_not_comm: {
    statement: '∃ M, (∀ x, e ⋆ x = x) ∧ ¬(∀ x y, x ⋆ y = y ⋆ x)',
    summary: 'Finite 2-element magma witness proving that having a left identity does not imply commutativity.',
    steps: [
      { expr: 'Left-projection magma: x ⋆ y = y on {0, 1}', note: '0 ⋆ x = x holds for all x' },
      { expr: '0 ⋆ 1 = 1 ≠ 0 = 1 ⋆ 0', note: 'decide_finite exhaustive check' },
    ],
  },
  cm_comm_not_assoc: {
    statement: '∃ M, (∀ x y, x ⋆ y = y ⋆ x) ∧ ¬(∀ x y z, (x ⋆ y) ⋆ z = x ⋆ (y ⋆ z))',
    summary: 'Finite magma witness proving that commutativity does not imply associativity.',
    steps: [
      { expr: 'Symmetric operation table on finite carrier', note: 'x ⋆ y = y ⋆ x verified for all pairs' },
      { expr: '(a ⋆ b) ⋆ c ≠ a ⋆ (b ⋆ c) at witness triple', note: 'decide_finite exhaustive check' },
    ],
  },
  cm_idemp_not_comm: {
    statement: '∃ M, (∀ x, x ⋆ x = x) ∧ ¬(∀ x y, x ⋆ y = y ⋆ x)',
    summary: 'Finite magma witness proving that idempotence (x ⋆ x = x) does not imply commutativity.',
    steps: [
      { expr: 'Left-band table: x ⋆ y = x on {0, 1}', note: 'x ⋆ x = x holds for all x' },
      { expr: '0 ⋆ 1 = 0 ≠ 1 = 1 ⋆ 0', note: 'decide_finite exhaustive check' },
    ],
  },
  cm_assoc_not_comm: {
    statement: '∃ M, (∀ x y z, (x ⋆ y) ⋆ z = x ⋆ (y ⋆ z)) ∧ ¬(∀ x y, x ⋆ y = y ⋆ x)',
    summary: 'Finite semigroup witness proving that associativity does not imply commutativity.',
    steps: [
      { expr: 'Verify (x ⋆ y) ⋆ z = x ⋆ (y ⋆ z) over all 2³ triples', note: 'decide_finite associative check' },
      { expr: '0 ⋆ 1 ≠ 1 ⋆ 0', note: 'decide_finite non-commutativity witness' },
    ],
  },

  // ===== Ring Identities =====
  sophie_germain: {
    statement: '∀ a, b ∈ R: a⁴ + 4b⁴ = (a² + 2b² + 2ab)(a² + 2b² − 2ab)',
    summary: 'Sophie Germain factorization proved in any commutative ring via difference of squares.',
    steps: [
      { expr: 'a⁴ + 4b⁴ = (a² + 2b²)² − (2ab)²', note: 'Complete the square' },
      { expr: '= (a² + 2b² + 2ab)(a² + 2b² − 2ab)', note: 'diff_of_squares + ring' },
    ],
  },
  brahmagupta_pos: {
    statement: '∀ a, b, c, d ∈ R: (a² + b²)(c² + d²) = (ac − bd)² + (ad + bc)²',
    summary: 'Brahmagupta-Fibonacci identity showing sums of two squares are closed under multiplication.',
    steps: [
      { expr: '(ac − bd)² + (ad + bc)² = a²c² − 2abcd + b²d² + a²d² + 2abcd + b²c²', note: 'Expand squares' },
      { expr: '= (a² + b²)(c² + d²)', note: 'Middle terms ±2abcd cancel via ring' },
    ],
  },
  lagrange_3sq_id: {
    statement: '∀ a, b, c, x, y, z ∈ R: (a² + b² + c²)(x² + y² + z²) − (ax + by + cz)² = (ay − bx)² + (az − cx)² + (bz − cy)²',
    summary: 'Lagrange identity in 3D relating dot product and cross product norms in any commutative ring.',
    steps: [
      { expr: 'Expand LHS: (a² + b² + c²)(x² + y² + z²) − (ax + by + cz)²', note: '9 products minus 6 cross/square terms' },
      { expr: '= (ay − bx)² + (az − cx)² + (bz − cy)²', note: 'Exact polynomial normalization via ring' },
    ],
  },

  // ===== Notebook & Additional Highlights =====
  tri_step: {
    statement: '∀ n ∈ ℕ: T(n) + (n + 1) = T(n + 1)',
    summary: 'Recurrence step for triangular numbers T(n) = n(n + 1)/2 proved in Peano arithmetic.',
    steps: [
      { expr: '2·T(n) + 2·(n + 1) = n(n + 1) + 2(n + 1)', note: 'Unfold doubled triangular number' },
      { expr: '= (n + 1)(n + 2) = 2·T(n + 1)', note: 'Factor (n + 1) via nat_ring' },
    ],
  },

  // ===== Metamath set.mm (ZFC) =====
  'set.mm:id': {
    statement: '⊢ (φ → φ)',
    summary: 'Metamath propositional identity theorem imported directly from set.mm and dual-verified in C11, Rust, and WASM.',
    steps: [
      { expr: '⊢ (φ → ((φ → φ) → φ))', note: 'ax-1' },
      { expr: '⊢ ((φ → ((φ → φ) → φ)) → ((φ → (φ → φ)) → (φ → φ)))', note: 'ax-2' },
      { expr: '⊢ (φ → φ)', note: 'Detached via ax-mp (identical hash to std.core.logic.imp_self)' },
    ],
  },
  'set.mm:equid': {
    statement: '⊢ x = x',
    summary: 'Reflexivity of set-theoretic equality in Metamath predicate calculus (set.mm).',
    steps: [
      { expr: '⊢ (∃ z (z = x ∧ z = x))', note: 'From ax-6 / equid chain' },
      { expr: '⊢ x = x', note: 'Closed acyclic proof DAG verified in WASM' },
    ],
  },
  'set.mm:exexw': {
    statement: '⊢ (∃ x ∃ y φ → ∃ y ∃ x φ)',
    summary: 'Existential quantifier commutation theorem in Metamath predicate calculus (set.mm).',
    steps: [
      { expr: 'Assume ∃ x ∃ y φ', note: 'Predicate calculus swap' },
      { expr: '⊢ ∃ y ∃ x φ', note: 'Verified via 0-skip Metamath RPN replay' },
    ],
  },
  'set.mm:disjxiun': {
    statement: '⊢ (∀ x ∈ A, ∀ y ∈ A, (x ≠ y → (F(x) ∩ F(y)) = ∅)) → ...',
    summary: 'ZFC indexed disjoint union theorem from set.mm (largest 4,199 B WASM-verified Metamath showcase).',
    steps: [
      { expr: 'Pairwise disjointness on indexed family F(x)', note: 'ZFC set-builder & union axioms' },
      { expr: 'Closed acyclic MPB1 DAG (4,199 B)', note: 'Verified identically in C11, Rust, and WASM' },
    ],
  },
  det2_shear: {
    statement: '∀ a, b, c, d, k ∈ R: a(d + kb) − b(c + ka) = ad − bc',
    summary: 'Proves that shearing one basis vector by any multiple k of the other leaves the signed 2x2 determinant unchanged in any commutative ring.',
    steps: [
      { expr: 'a(d + kb) − b(c + ka) = ad + akb − bc − bka', note: 'Distribute a and b' },
      { expr: '= ad − bc', note: 'akb − bka = 0 via ring' },
    ],
  },
};

module.exports = { READABLE_PROOFS };
