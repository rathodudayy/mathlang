spec examples.grh_2026_reduction;
import "std/algebra/ring.mspec";

// Algebraic cancellation & reduction skeleton of the Nov 2026 Alpoge-Claude / Sernau
// GRH Lean 4 proof (grh/src/New/Reduction/MainInequality.lean, OneSidedBound.lean,
// PrimeSums.lean, and Zeros/).
//
// HONEST SCOPE:
// - Theorems A (short forms + index), B (enough forms), and C (integral forms are long)
//   are NOT assumed as axioms. Every theorem here takes them (plus non-negative slack
//   variables s1, s2, t representing <= inequalities) as EXPLICIT HYPOTHESES.
// - Proves the exact algebraic cancellations (zero new axioms). Does NOT prove GRH.

theorem eq_cong_succ (a: R) (b: R) [h: a = b] |- succ(a) = succ(b);
theorem r_add_succ (a: R) (b: R) |- a + succ(b) = succ(a + b);
theorem r_mul_succ (a: R) (b: R) |- a * succ(b) = a * b + a;
theorem r_add_10 (a: R)
    |- a + 10 = succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(a))))))))));

// Exact MainInequality.lean:134-142 cancellation of dim * mainAmount:
//   h_long: dim*(mainA - 3*loss) + s1 = n*(mainA - m*rem + loss) + 2*(dim*idx)
//   h_main: n*(mainA + loss) + s2 = dim*(mainA + loss)
//   => n*(m*rem) + (s1 + s2) = dim*(4*loss + 2*idx)
theorem star_cancel_exact
    (dim: R) (n: R) (mainA: R) (m: R) (rem: R) (loss: R) (idx: R) (s1: R) (s2: R)
    [h_long: dim * (mainA - 3 * loss) + s1 = n * (mainA - m * rem + loss) + 2 * (dim * idx)]
    [h_main: n * (mainA + loss) + s2 = dim * (mainA + loss)]
    |- n * (m * rem) + (s1 + s2) = dim * (4 * loss + 2 * idx);

// Exact MainInequality.lean:145-156 half-dimension step (dim <= 2*n via slack t >= 0):
theorem star_half_step
    (dim: R) (n: R) (m: R) (rem: R) (err: R) (s: R) (t: R)
    [h_both: n * (m * rem) + s = dim * err]
    [h_half: dim + t = 2 * n]
    |- n * (m * rem) + (s + t * err) = n * (2 * err);

// Exact MainInequality.lean error table consolidation:
//   loss = f * a * logB^4, errUnit = f * a * logB^3, idxPerDim = 10 * logB2 * errUnit
theorem error_table_exact (f: R) (a: R) (logB: R) (logB2: R)
    |- 2 * (4 * (f * a * logB^4) + 2 * (10 * logB2 * (f * a * logB^3)))
       = f * a * logB^3 * (8 * logB + 40 * logB2);

// Exact OneSidedBound.lean:53-62 cleared-denominator identity for totalRemainder_eq:
//   R_q0_x = totalRem / (a * pb) + R_q0_x1 - (pa / pb) * R_1_x1
theorem one_sided_total_rem_eq
    (a: R) (pa: R) (pb: R) (r_x: R) (r_x1: R) (r1_x1: R) (t_rem: R)
    [h_def: t_rem = a * pb * (r_x - r_x1) + pa * a * r1_x1]
    |- a * pb * r_x = t_rem + a * pb * r_x1 - pa * a * r1_x1;

// Exact OneSidedBound.lean:64-67 division by m * a * pb (cleared denominators, f = pa * phi_q0):
theorem one_sided_bound_alg
    (m: R) (a: R) (pa: R) (pb: R) (phi: R) (logB: R) (r_x: R) (r_x1: R) (r1_x1: R) (t_rem: R) (sl: R)
    [h_star: m * t_rem + sl = (pa * phi) * a * logB^5]
    [h_def: t_rem = a * pb * (r_x - r_x1) + pa * a * r1_x1]
    |- m * a * pb * r_x + sl = (pa * phi) * a * logB^5 + m * a * pb * r_x1 - m * pa * a * r1_x1;

// Exact PrimeSums.lean:45 algebra (cleared of division by phi):
//   sum_n = A * (R + L/phi + c)
theorem prime_sum_pospart_alg (A: R) (phi: R) (R_val: R) (L: R) (c: R)
    |- phi * (A * R_val) + A * L + phi * (A * c) = A * (phi * R_val + L + phi * c);

// Critical-line reflection symmetry (Zeros/ reduction):
//   For real part re with reflected partner re' = 1 - re, offsets from 1/2 are negatives.
theorem critical_line_reflect_offset (re: R)
    |- (2 * (1 - re) - 1) = -(2 * re - 1);

// Fixed-point identity: if re = 1 - re then 2 * re = 1 (the critical line Re(s) = 1/2).
theorem critical_line_fixed_point (re: R) [h: re = 1 - re] |- 2 * re = 1;

// Exponent arithmetic for R_q0(x) <= x^(-1/2 + 6*eps): 2 * (6*eps - 1/2) = 12*eps - 1.
theorem one_sided_exp_doubled (eps: R)
    |- (2 * eps) + (2 * eps) + (2 * eps) + (2 * eps) + (2 * eps) + (2 * eps) - 1
       = 12 * eps - 1;
