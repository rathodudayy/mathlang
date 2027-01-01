spec examples.grh_2026_fields_heights_magnitudes;
import "std/algebra/ring.mspec";

// Exact algebraic, modular, height-calculus, and parameter-magnitude identities from:
//   - grh/src/New/Reduction/Lattices/Heights.lean
//   - grh/src/New/Reduction/Data/FieldsAndPlaces.lean
//   - grh/src/New/Reduction/Data/Magnitudes.lean
//
// HONEST SCOPE:
// - ZERO new axioms; zero edits to kernel/, std/, or sentinel/.
// - Analytic p-adic norms, Galois embeddings, and cyclotomic irreducibility remain ISLANDs.

theorem eq_cong_succ (a: R) (b: R) [h: a = b] |- succ(a) = succ(b);
theorem r_add_succ (a: R) (b: R) |- a + succ(b) = succ(a + b);
theorem r_mul_succ (a: R) (b: R) |- a * succ(b) = a * b + a;
theorem r_add_10 (a: R)
    |- a + 10 = succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(a))))))))));

// Heights.lean:54 (log_product_formula)
theorem height_prod_formula_term (log_num: R) (log_den: R) (vp_num: R) (vp_den: R)
    [hn: log_num = vp_num] [hd: log_den = vp_den]
    |- (log_num - log_den) + (vp_den - vp_num) = 0;

// Heights.lean:141 (HeightLe.mul)
theorem height_mul_sum_bound (a1: R) (h1: R) (s1: R) (c1: R) (a2: R) (h2: R) (s2: R) (c2: R)
    [hb1: a1 + h1 + s1 = c1] [hb2: a2 + h2 + s2 = c2]
    |- (a1 + a2) + (h1 + h2) + (s1 + s2) = c1 + c2;

// Heights.lean:225 (HeightLe.neg_le_of_norm_map_le)
theorem height_neg_le_from_one (cp: R) (c: R) (s: R) [h1: cp + c = s]
    |- (cp + c) - s = 0;

// Heights.lean:94 (HeightLe.rpow_mul)
theorem height_rpow_cancel (e_den: R) (q_num: R) (e_num: R) [h: e_den * q_num = e_num]
    |- q_num * e_den = e_num;

// Heights.lean:77 (HeightLe.mono)
theorem height_mono_slack (a: R) (h: R) (s1: R) (s2: R) (c: R) (cp: R)
    [h1: a + h + s1 = c] [h2: c + s2 = cp]
    |- a + h + (s1 + s2) = cp;

// FieldsAndPlaces.lean:117 (dvd_d_add_one_div_four_of_dvd_q1)
theorem d_mod_eight_factor (d: R) (t: R) [hd: d = 8 * t + 7]
    |- 2 * (d + 1) = 8 * (2 * (t + 1));

theorem d_add_one_div_four_even (d: R) (t: R) [hd: d = 8 * t + 7]
    |- d + 1 = 4 * (2 * (t + 1));

// FieldsAndPlaces.lean:143 (chiK_eq_one_of_dvd)
theorem chiK_jacobi_shift_id (p: R) (k: R) [hk: k + 1 = 4 * p]
    |- 1 + k = 4 * p;

// FieldsAndPlaces.lean:128 (sixty_four_lt_d: 2*(d+1) = 2*q_half*u, u = 1 + v => d - (q_half - 1) = q_half*v)
theorem sixty_four_lt_d_witness (d: R) (q_half: R) (u: R) (v: R)
    [hd: 2 * (d + 1) = (2 * q_half) * u] [hu: u = 1 + v]
    |- 2 * (d - (q_half - 1)) = (2 * q_half) * v;

// FieldsAndPlaces.lean:161 (q1_mul_d_dvd_q2)
theorem q1_mul_d_dvd_q2_exp (s: R) |- (s + 5) + 1 = s + 6;

// FieldsAndPlaces.lean:104 (towerDeg_eq)
theorem tower_deg_rec (p3: R) (p2: R) |- 3 * (p3 * p2) = (3 * p3) * p2;

// Magnitudes.lean:53 (le_constantBound)
theorem magnitudes_const_bound_ge_d (vac: R) (d: R) (q0: R) (abs_cs: R) (sum_w: R) (c: R)
    [hc: c = vac + (2 * d + 6) + (q0 + abs_cs + sum_w)]
    |- c = d + (vac + d + 6 + q0 + abs_cs + sum_w);

// Magnitudes.lean:127 (liftWeight_eq)
theorem magnitudes_lift_weight_eq (kappa: R) (j: R) (hg: R)
    |- kappa + j * (2 * hg) + hg = kappa + (2 * j + 1) * hg;

// Magnitudes.lean:107 (weight_eq_ite algebraic encoding: w = nb => (w - nb)*(w - ow) = 0)
theorem magnitudes_weight_choice_zero (w: R) (nb: R) (ow: R) [hw: w = nb]
    |- (w - nb) * (w - ow) = 0;

// Magnitudes.lean:180 (HasLogBound.of_mem_Icc)
theorem magnitudes_mem_icc_upper (F: R) (H: R) (E: R) (s1: R) (s2: R)
    [h1: H = F + s1] [h2: E = H + s2]
    |- E = F + (s1 + s2);

// Magnitudes.lean:226 (HasLogBound power, sqrt, mul exponent rules)
theorem magnitudes_pow_exp (A: R) (l: R) (s: R) |- A * l + A * s = A * (l + s);
theorem magnitudes_sqrt_exp (lh: R) (sh: R) (l: R) (s: R)
    [hl: 2 * lh = l] [hs: 2 * sh = s]
    |- 2 * (lh + sh) = l + s;
theorem magnitudes_mul_exp (l1: R) (l2: R) (s1: R) (s2: R)
    |- (l1 + l2) + (s1 + s2) = (l1 + s1) + (l2 + s2);
