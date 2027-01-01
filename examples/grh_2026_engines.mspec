spec examples.grh_2026_engines;
import "std/algebra/ring.mspec";

// Exact algebraic cores extracted from all 7 deep `New/` subsystems plus `New/Main.lean`
// and `New/Reduction/Zeros/` of the Nov 2026 Alpoge-Claude / Sernau GRH Lean 4 proof.
//
// HONEST SCOPE:
// - Every theorem below is an exact polynomial/matrix identity over any commutative ring R
//   with ZERO new axioms.
// - Analytic, p-adic, adelic, Shimura, Galois, and Bessel theorems remain explicit ISLANDs;
//   this file checks the algebraic mechanics and stress-tests MathLang's RingProver.

theorem eq_cong_succ (a: R) (b: R) [h: a = b] |- succ(a) = succ(b);
theorem r_add_succ (a: R) (b: R) |- a + succ(b) = succ(a + b);
theorem r_mul_succ (a: R) (b: R) |- a * succ(b) = a * b + a;
theorem r_add_10 (a: R)
    |- a + 10 = succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(a))))))))));

// 1. New/Reduction/Zeros/Criterion.lean & New/Main.lean
theorem zeros_strip_quad_id (x: R) |- 4 * x * (1 - x) + (2 * x - 1)^2 = 1;
theorem zeros_functional_eq_squeeze (re: R) (s1: R) (s2: R)
    [h1: 2 * re + s1 = 1]
    [h2: 2 * (1 - re) + s2 = 1]
    |- s1 + s2 = 0;
theorem prime_rem_kernel_step (n: R) (y: R) (z: R)
    |- n * (z - y) = y * (z - n) - z * (y - n);

// 2. New/Reduction/Lattices/Colength.lean & New/Determinant/Chain/NormOfChain.lean
theorem colength_mat2_det_mul
    (a11: R) (a12: R) (a21: R) (a22: R)
    (b11: R) (b12: R) (b21: R) (b22: R)
    |- (a11 * b11 + a12 * b21) * (a21 * b12 + a22 * b22)
       - (a11 * b12 + a12 * b22) * (a21 * b11 + a22 * b21)
       = (a11 * a22 - a12 * a21) * (b11 * b22 - b12 * b21);

theorem norm_det_scalar_2x2 (a: R) (s11: R) (s12: R) (s21: R) (s22: R)
    |- (a * s11) * (a * s22) - (a * s12) * (a * s21)
       = a^2 * (s11 * s22 - s12 * s21);

theorem norm_det_scalar_3x3
    (a: R)
    (s11: R) (s12: R) (s13: R)
    (s21: R) (s22: R) (s23: R)
    (s31: R) (s32: R) (s33: R)
    |- (a * s11) * ((a * s22) * (a * s33) - (a * s23) * (a * s32))
       - (a * s12) * ((a * s21) * (a * s33) - (a * s23) * (a * s31))
       + (a * s13) * ((a * s21) * (a * s32) - (a * s22) * (a * s31))
       = a^3 * (s11 * (s22 * s33 - s23 * s32)
                - s12 * (s21 * s33 - s23 * s31)
                + s13 * (s21 * s32 - s22 * s31));

theorem det_3x3_swap_rows_antisym
    (s11: R) (s12: R) (s13: R)
    (s21: R) (s22: R) (s23: R)
    (s31: R) (s32: R) (s33: R)
    |- s21 * (s12 * s33 - s13 * s32)
       - s22 * (s11 * s33 - s13 * s31)
       + s23 * (s11 * s32 - s12 * s31)
       = -(s11 * (s22 * s33 - s23 * s32)
           - s12 * (s21 * s33 - s23 * s31)
           + s13 * (s21 * s32 - s22 * s31));

// 3. New/OneLift/LiftVolumeHeight.lean (normDet_sq_mul_det_compression, non-symmetric 2x2 T)
theorem compression_det_2x2
    (u11: R) (u12: R) (u21: R) (u22: R)
    (t11: R) (t12: R) (t21: R) (t22: R)
    |- ((u11 * t11 + u21 * t21) * u11 + (u11 * t12 + u21 * t22) * u21)
         * ((u12 * t11 + u22 * t21) * u12 + (u12 * t12 + u22 * t22) * u22)
       - ((u11 * t11 + u21 * t21) * u12 + (u11 * t12 + u21 * t22) * u22)
         * ((u12 * t11 + u22 * t21) * u11 + (u12 * t12 + u22 * t22) * u21)
       = (u11 * u22 - u12 * u21)^2 * (t11 * t22 - t12 * t21);

// 4. New/Appendix/DiscreteSeries/OneMinor.lean & MinorSecondOrder.lean
theorem norm_lie_sq_eq_two_cross_2x2 (k11: R) (k12: R) (k21: R) (k22: R)
    [hrow: k11^2 + k12^2 = 1]
    [hcol: k11^2 + k21^2 = 1]
    |- k12^2 + k21^2 = 2 * k21^2;

theorem cross_block_gram_2x2 (k11: R) (k21: R) [hcol: k11^2 + k21^2 = 1]
    |- 1 - k11^2 = k21^2;

theorem resolvent_taylor_rem (n: R) (v: R) (m: R) [hv: (1 + n) * v = 1]
    |- v * m - (m - n * m) = n * (n * (v * m));

theorem minor_det_expand_2x2 (a11: R) (a12: R) (a21: R) (a22: R)
    |- (1 + a11) * (1 + a22) - a12 * a21
       = 1 + (a11 + a22) + (a11 * a22 - a12 * a21);

// 5. New/Spanning/SecondMoment/SpanningTheorem.lean
theorem spanning_share_complement (alpha: R)
    |- (1 + alpha) + (1 - alpha) = 2;

theorem mass_class_sum_scale (g: R) (m_r: R) (deg: R)
    |- g * deg * m_r = (g * m_r) * deg;

// 6. New/Congruences/FitTwistsExist.lean (prod_Ioc_natB_le_pow)
theorem crystalline_interval_width (b: R) (h: R) (u: R)
    [hb: b = 30 * h^3 + u]
    |- (b + 30 * h^3) - u = 60 * h^3;

// 7. New/Derivatives/Divisibility/Count.lean (gammaPrime cleared denominator)
theorem gamma_prime_cleared (p: R) (gp: R) (rp: R)
    [hg: (p - 1) * gp = 1 - (p - 1) * rp]
    |- (p - 1) * (gp + rp) = 1;
