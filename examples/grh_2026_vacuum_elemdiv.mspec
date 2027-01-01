spec examples.grh_2026_vacuum_elemdiv;
import "std/algebra/ring.mspec";

// Exact scaling, Smith-normal-form complement projection, deep-order exponent sum,
// and GL_k / Borel flag-variety order identities extracted from:
//   - grh/src/New/Derivatives/Vacuum/Divisibility.lean
//   - grh/src/New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean
//   - grh/src/New/UpperBound/ElementaryDivisors/Depth.lean
//   - grh/src/New/UpperBound/ElementaryDivisors/DefectCount.lean
//
// HONEST SCOPE:
// - ZERO new axioms; zero edits to kernel/, std/, or sentinel/.
// - Theta series, p-adic valuation rings, and Haar measures remain explicit ISLANDs.

theorem eq_cong_succ (a: R) (b: R) [h: a = b] |- succ(a) = succ(b);
theorem r_add_succ (a: R) (b: R) |- a + succ(b) = succ(a + b);
theorem r_mul_succ (a: R) (b: R) |- a * succ(b) = a * b + a;
theorem r_add_10 (a: R)
    |- a + 10 = succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(a))))))))));

// Vacuum/Divisibility.lean:73, 99 (norm_jet_jetSeries_le_one / _pow)
theorem vacuum_jet_scale_factor (c_div: R) (d_conj: R) (d_nat: R) (js: R) (c: R)
    [hc: c_div * (d_conj * d_nat) = c]
    |- c_div * (d_conj * d_nat * js) = c * js;

theorem vacuum_area_scale_assoc (d_nat: R) (pf: R) (d_conj: R) (as_val: R)
    |- (d_nat * pf) * (d_conj * as_val) = (d_conj * d_nat) * (pf * as_val);

// ElementaryDivisorTheorem.lean:69 (exists_elementary_divisors_mod_summand, scalar model)
theorem elemdiv_proj_complement_id (A: R) (Q: R) (R_inv: R)
    |- Q * (R_inv * A) + (A - Q * R_inv * A) = A;

theorem elemdiv_proj_ker_zero (A: R) (Q: R) (R_inv: R) [hR: R_inv * Q = 1]
    |- R_inv * (A - Q * R_inv * A) = 0;

theorem elemdiv_smith_reconstruct (A: R) (Q: R) (R_inv: R) (U: R) (D: R) (P: R)
    [hR: R_inv * Q = 1]
    [hS: (A - Q * R_inv * A) * R_inv = U * D * P]
    |- Q * (R_inv * A) + (U * D) * (P * Q) = A;

theorem elemdiv_smith_left_apply (R_inv: R) (Q: R) (R_A: R) (U_D: R) (P_Q: R)
    [hR: R_inv * Q = 1] [hz: R_inv * U_D = 0]
    |- R_inv * (Q * R_A + U_D * P_Q) = R_A;

// Depth.lean:60, 73, 102 (sum_deepIndicator, prod_deepOrder_le)
theorem depth_sum_deep_indicator (N: R) (N_half: R) (rem: R) [hN: 2 * N_half + rem = N]
    |- N_half + N_half + rem = N;

theorem depth_deep_order_exp_sum (r: R) (m: R) (N_half: R)
    |- 2 * r * N_half + m * (N_half * (2 * r)) = (N_half * 2) * (r * (m + 1));

theorem depth_deep_order_le_q (N: R) (N_half: R) (rem: R) (r: R) (m: R)
    [hN: 2 * N_half + rem = N]
    |- (2 * N_half) * (r * (m + 1)) + rem * (r * (m + 1)) = N * (r * (m + 1));

theorem depth_odd_even_index (i: R) (b: R)
    |- (i - 2 * b) - 1 = i - (2 * b + 1);

// DefectCount.lean:104 (index_borel_le: GL_k / B flag-variety orders)
theorem defect_borel_flag_cancel (q_i: R) (q_i1_m1: R) (qm1: R)
    |- (q_i * q_i1_m1) = q_i1_m1 * q_i;

theorem defect_flag_factor_q2 (q: R) |- q^2 - 1 = (q - 1) * (q + 1);

theorem defect_flag_factor_q3 (q: R) |- q^3 - 1 = (q - 1) * (q^2 + q + 1);

theorem defect_gl2_borel_size (q: R)
    |- ((q - 1) * ((q - 1) * q)) * (q + 1) = (q - 1) * (q * (q^2 - 1));

theorem defect_gl3_borel_size (q: R)
    |- ((q - 1) * ((q - 1) * q) * ((q - 1) * q^2)) * ((q + 1) * (q^2 + q + 1))
       = (q - 1) * (q * (q^2 - 1)) * (q^2 * (q^3 - 1));
