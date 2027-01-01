spec examples.grh_2026_short_enough;
import "std/algebra/ring.mspec";

// Exact algebraic cancellations, slack inequalities, scale-exponent checks, and
// Behrend strict convexity extracted from:
//   - grh/src/New/Reduction/ShortAndEnough.lean
//   - grh/src/New/Reduction/MainInequality.lean
//   - grh/src/New/Reduction/Data/AdmissibleData.lean
//   - grh/src/New/Reduction/Data/Sizes.lean
//   - grh/src/New/Reduction/Data/Existence.lean
//   - grh-compact/src/New/Main.lean
//
// HONEST SCOPE:
// - ZERO new axioms; inequalities represented with explicit non-negative slack variables.
// - Analytic bounds (positivity, log monotonicity, Siegel-Walfisz) remain external hypotheses.

theorem eq_cong_succ (a: R) (b: R) [h: a = b] |- succ(a) = succ(b);
theorem r_add_succ (a: R) (b: R) |- a + succ(b) = succ(a + b);
theorem r_mul_succ (a: R) (b: R) |- a * succ(b) = a * b + a;
theorem r_add_10 (a: R)
    |- a + 10 = succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(a))))))))));

// ShortAndEnough.lean:262 (span_short_integralRamified_eq_top): 2 * gainSum cancels!
theorem span_short_gain_cancel
    (mainA: R) (m: R) (rem: R) (gainSum: R) (errU: R) (x99: R) (b: R)
    (logCB: R) (beta: R) (target: R) (s1: R) (s2: R) (f_a_lb4: R)
    [hb: beta = mainA - m * rem + 2 * gainSum + errU]
    [ht: target = x99 + (errU + beta)]
    [hc: logCB + s1 = errU + b - gainSum]
    [he: x99 + 4 * errU + 2 * b + s2 = f_a_lb4]
    |- (2 * logCB + target) + (2 * s1 + s2) = mainA - m * rem + f_a_lb4;

// ShortAndEnough.lean:133 (log_invGainFactor_le, per-term bound)
theorem log_inv_gain_factor_term
    (g_l: R) (gain_l: R) (err_l: R) (log_l: R) (s: R)
    [hg: gain_l - err_l = g_l + s]
    |- (-g_l) * log_l + (1 - s) * log_l = (-gain_l + err_l + 1) * log_l;

// ShortAndEnough.lean:287 (finrank_sourceForm_le_two_mul, cleared of 2)
theorem finrank_source_half (dx: R) (dsrc: R) (s: R)
    [h: dx + s = 2 * dsrc]
    |- dx + s = 2 * dsrc;

// ShortAndEnough.lean:336 (indexLe_of_mem_image_normalizedPoincare)
theorem index_le_two_mul_src (dx: R) (dsrc: R) (errU: R) (s: R)
    [h: dx + s = 2 * dsrc]
    |- dx * errU + s * errU = dsrc * (2 * errU);

// ShortAndEnough.lean:366 (five_halves_mul_one_add_log_le, cleared algebra)
theorem theorem_b_eps_cancel (b_sq: R)
    |- 16 * b_sq - 2 * (8 * b_sq) = 0;

theorem theorem_b_log_arg_slack (b_sq: R)
    |- (2 * (1 + 2 * b_sq)) - b_sq = 2 + 3 * b_sq;

// ShortAndEnough.lean:395 (exists_le_finrank_iSup_range_normalizedPoincare, cleared of b^2)
theorem theorem_b_span_share (b_sq: R)
    |- (b_sq - 2) - 2 = b_sq - 4;

// grh-compact/src/New/Main.lean:119 (compact star_inequality cancellation of d * mainA)
theorem star_compact_error_sum
    (d: R) (n: R) (mainA: R) (m: R) (rem: R) (L: R) (delta: R) (h: R) (s1: R) (s2: R)
    [hdef: h = mainA - m * rem + L]
    [hlong: d * (mainA - 3 * L) + s1 = d * h + (d - n) * (-h) + 2 * delta]
    [hpos: n * (mainA + L) + s2 = d * (mainA + L)]
    |- n * (m * rem) + (s1 + s2) = 4 * d * L + 2 * delta;

// grh-compact/src/New/Main.lean:146 (one-sided thick-place cancellation)
theorem one_sided_thick_cancel (logB: R) (tops: R) (phi: R) (a: R) (m: R) (thick: R)
    [ht: tops = thick * logB]
    |- logB^2 * (tops * a * logB^3 * phi) = (m * a * thick) * (phi * logB^6) - (m - 1) * (a * thick * phi * logB^6);

// grh-compact/src/New/Main.lean:155 (New.grh: eps = (min(re,1) - 1/2) / 51)
theorem grh_eps_51_upper (eps: R) (min_re: R) (s: R)
    [he: 2 * min_re = 1 + 102 * eps]
    [hm: min_re + s = 1]
    |- 102 * eps + 2 * s = 1;

theorem grh_eps_51_beta_gap (eps: R) (min_re: R)
    [he: 2 * min_re = 1 + 102 * eps]
    |- 2 * min_re - (1 + 16 * eps) = 86 * eps;

// AdmissibleData.lean & LevelAndTwists.lean (logLevelMin <= 24 * m * logB, log N <= 30 * m * logB)
theorem log_level_min_upper_slack (m: R) (lb: R)
    |- m * lb + 22 * (m - 1) * lb + (m - 1) * lb + 23 * lb = 24 * m * lb;

theorem log_N_upper_30 (m: R) (lb: R)
    |- 24 * m * lb + 6 * m * lb = 30 * m * lb;

// Sizes.lean:177 (a_div_x1_mem_Icc, explicit scale slacks)
theorem a_div_x1_lower_exp (lx: R) (lx1: R) (lb: R) (s1: R) (s2: R)
    [h1: lx1 = 1000 * lx + s1]
    [h2: lb = lx1 + s2]
    |- (lx + lb) - lx1 = lx + s2;

theorem a_div_x1_upper_exp (lx: R) (lx1: R) (lb: R) (s1: R)
    [h1: lx1 = 1000 * lx + s1]
    |- (lx + lb) - lx1 + 999 * lx + s1 = lb;

// Sizes.lean:215 (log_M_div_bigOmega_mem_Icc)
theorem log_M_div_omega_exp (lM: R) (l_inv_om: R) (lb: R) (sM: R) (so: R)
    [hM: lM + sM = 22 * lb]
    [ho: l_inv_om + so = lb]
    |- (lM + l_inv_om) + (sM + so) = 23 * lb;

// Existence.lean:71 (eq_of_add_mul_eq_of_sum_sq_eq: Behrend sphere strict convexity)
theorem behrend_strict_convexity (a: R) (ap: R) (u: R) (v: R) (w: R)
    [hc: (a + ap) * v = a * u + ap * w]
    |- (a + ap) * (a * u^2 + ap * w^2) - ((a + ap) * v)^2 = a * ap * (u - w)^2;
