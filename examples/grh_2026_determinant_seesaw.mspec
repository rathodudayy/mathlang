spec examples.grh_2026_determinant_seesaw;
import "std/algebra/ring.mspec";

// Exact group-order cancellations, determinant factorization, Smith-normal-form /
// ColengthDvd matrix algebra (2x2 & 3x3), seesaw scaling, 3x3 orthogonal projection
// commutator norms, and Legendre bound identities extracted from:
//   - grh/src/New/Determinant/Chain/NormOfChain.lean
//   - grh/src/New/Reduction/Lattices/Colength.lean
//   - grh/src/New/Appendix/DiscreteSeries/OneMinor.lean
//   - grh/src/New/Derivatives/Divisibility/Count.lean
//   - grh/src/New/Reduction/ShortAndEnough.lean
//
// HONEST SCOPE: ZERO new axioms; pure commutative-ring identities.

theorem eq_cong_succ (a: R) (b: R) [h: a = b] |- succ(a) = succ(b);
theorem r_add_succ (a: R) (b: R) |- a + succ(b) = succ(a + b);
theorem r_mul_succ (a: R) (b: R) |- a * succ(b) = a * b + a;
theorem r_add_10 (a: R)
    |- a + 10 = succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(a))))))))));

// NormOfChain.lean:224 (exists_inner_chain_eq): N0, N1^m, Nm cancel identically!
theorem chain_group_order_cancel
    (idx: R) (gamma_Nl: R) (gf_m: R) (Nm: R) (N0: R) (N1_m: R)
    (matC_m: R) (cf_m: R) (tf_m: R)
    [hidx: idx * (N0 * N1_m) = gamma_Nl * gf_m * Nm]
    [hfac: gf_m = matC_m * cf_m * tf_m]
    |- idx * (N0 * N1_m) = gamma_Nl * Nm * matC_m * (cf_m * tf_m);

// NormOfChain.lean:369 (chainDet = c * cQ^m * rallisDet, liftDet_prod = A * cQ^m * rallisDet)
theorem chain_lift_rallis_cancel
    (c: R) (cQ_m: R) (rallisDet: R) (A_inv: R) (A_prod: R)
    [hA: A_inv * A_prod = 1]
    |- c * cQ_m * rallisDet = (c * A_inv) * (A_prod * cQ_m * rallisDet);

// NormOfChain.lean:388 (exists_div_chainDeterminant_one_eq): C cancels cleanly!
theorem chain_det_ratio_cancel (C: R) (r_t: R) (r_1: R) (lift_t: R) (lift_1: R)
    |- (C * r_t * lift_t) * (r_1 * lift_1) = (C * r_1 * lift_1) * (r_t * lift_t);

// NormOfChain.lean:248 (card_sigma_Ioc_le): 2 * (m*(m-1)/2) + m = m^2
theorem card_pairs_le_sq (m: R) |- m * (m - 1) + m = m^2;

// Colength.lean:51 (ColengthDvd.trans): 2x2 matrix associativity entry (0, 0)
theorem colength_mat2_assoc_00
    (a11: R) (a12: R)
    (b11: R) (b12: R) (b21: R) (b22: R)
    (c11: R) (c21: R)
    |- (a11 * b11 + a12 * b21) * c11 + (a11 * b12 + a12 * b22) * c21
       = a11 * (b11 * c11 + b12 * c21) + a12 * (b21 * c11 + b22 * c21);

// Colength.lean:155 (Smith normal form: det(g * diag(d1, d2) * h) = det(g) * (d1 * d2) * det(h))
theorem colength_mat2_snf_det
    (g11: R) (g12: R) (g21: R) (g22: R)
    (d1: R) (d2: R)
    (h11: R) (h12: R) (h21: R) (h22: R)
    |- ((g11 * d1) * h11 + (g12 * d2) * h21) * ((g21 * d1) * h12 + (g22 * d2) * h22)
       - ((g11 * d1) * h12 + (g12 * d2) * h22) * ((g21 * d1) * h11 + (g22 * d2) * h21)
       = (g11 * g22 - g12 * g21) * (d1 * d2) * (h11 * h22 - h12 * h21);

// 3x3 determinant multilinearity, scaling, zero row, alternating, and row elimination
theorem det_3x3_row1_add_linear
    (a1: R) (a2: R) (a3: R) (b1: R) (b2: R) (b3: R)
    (r21: R) (r22: R) (r23: R) (r31: R) (r32: R) (r33: R)
    |- (a1 + b1) * (r22 * r33 - r23 * r32) - (a2 + b2) * (r21 * r33 - r23 * r31) + (a3 + b3) * (r21 * r32 - r22 * r31)
       = (a1 * (r22 * r33 - r23 * r32) - a2 * (r21 * r33 - r23 * r31) + a3 * (r21 * r32 - r22 * r31))
         + (b1 * (r22 * r33 - r23 * r32) - b2 * (r21 * r33 - r23 * r31) + b3 * (r21 * r32 - r22 * r31));

theorem det_3x3_col1_scale
    (c: R) (a11: R) (a12: R) (a13: R) (a21: R) (a22: R) (a23: R) (a31: R) (a32: R) (a33: R)
    |- (c * a11) * (a22 * a33 - a23 * a32) - a12 * ((c * a21) * a33 - a23 * (c * a31)) + a13 * ((c * a21) * a32 - a22 * (c * a31))
       = c * (a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31));

theorem det_3x3_zero_row
    (r21: R) (r22: R) (r23: R) (r31: R) (r32: R) (r33: R)
    |- 0 * (r22 * r33 - r23 * r32) - 0 * (r21 * r33 - r23 * r31) + 0 * (r21 * r32 - r22 * r31) = 0;

theorem det_3x3_two_eq_rows
    (r1: R) (r2: R) (r3: R) (s1: R) (s2: R) (s3: R)
    |- r1 * (r2 * s3 - r3 * s2) - r2 * (r1 * s3 - r3 * s1) + r3 * (r1 * s2 - r2 * s1) = 0;

theorem det_3x3_row1_add_mul_row2
    (c: R) (a1: R) (a2: R) (a3: R)
    (b1: R) (b2: R) (b3: R) (d1: R) (d2: R) (d3: R)
    |- (a1 + c * b1) * (b2 * d3 - b3 * d2) - (a2 + c * b2) * (b1 * d3 - b3 * d1) + (a3 + c * b3) * (b1 * d2 - b2 * d1)
       = a1 * (b2 * d3 - b3 * d2) - a2 * (b1 * d3 - b3 * d1) + a3 * (b1 * d2 - b2 * d1);

// OneMinor.lean:74 (3x3 orthogonal projection P = diag(1,0,0), crossing blocks)
theorem m_star_m_3x3_cross (k11: R) (k21: R) (k31: R) [hcol: k11^2 + k21^2 + k31^2 = 1]
    |- 1 - k11^2 = k21^2 + k31^2;

theorem norm_lie_sq_3x3_cross (k11: R) (k12: R) (k13: R) (k21: R) (k31: R)
    [hrow: k11^2 + k12^2 + k13^2 = 1]
    [hcol: k11^2 + k21^2 + k31^2 = 1]
    |- (k12^2 + k13^2) + (k21^2 + k31^2) = 2 * (k21^2 + k31^2);

// ShortAndEnough.lean:212 (seesaw scaling cancellation)
theorem seesaw_period_factor_cancel (css: R) (css_inv: R) (comp: R) (low: R)
    [hinv: css_inv * css = 1]
    [hs: low = css * comp]
    |- css_inv * low = comp;

// Derivatives/Divisibility/Count.lean:67 (Legendre valuation bound, cleared of p - 1)
theorem legendre_sum_slack (p1: R) (card_s: R) (log_p: R) (deg: R) (val_sum: R) (s: R)
    [h: deg + s = p1 * (val_sum + card_s * (log_p + 1))]
    |- p1 * (card_s * (log_p + 1)) - deg = s - p1 * val_sum;
