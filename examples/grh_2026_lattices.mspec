spec examples.grh_2026_lattices;
import "std/algebra/ring.mspec";

// Algebraic core of TwistedLattice.lean and Heights.lean (grh/src/New/Reduction/Lattices/):
// Gram determinant congruence (why index enters MainInequality as +2*delta), Hadamard/Cauchy-Schwarz
// slack, block-diagonal carrying matrix determinant, twist factorization in covolume_add_index_nonneg,
// and additive product-formula height cancellation.
//
// HONEST SCOPE:
// - Proves exact polynomial/determinant identities over any commutative ring R (ZERO new axioms).
// - Does NOT prove real logarithm monotonicity, p-adic absolute values, or complex inner spaces.

theorem eq_cong_succ (a: R) (b: R) [h: a = b] |- succ(a) = succ(b);
theorem r_add_succ (a: R) (b: R) |- a + succ(b) = succ(a + b);
theorem r_mul_succ (a: R) (b: R) |- a * succ(b) = a * b + a;
theorem r_add_10 (a: R)
    |- a + 10 = succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(a))))))))));

// det(U * G * U^T) = det(U)^2 * det(G) for arbitrary 2x2 matrix U and symmetric Gram matrix G.
// This explains why a clearing matrix U with |det U| >= l^(-delta) contributes +2*delta in log space.
theorem gram_2x2_det_congruence
    (u11: R) (u12: R) (u21: R) (u22: R)
    (g11: R) (g12: R) (g22: R)
    |- ((u11 * g11 + u12 * g12) * u11 + (u11 * g12 + u12 * g22) * u12)
         * ((u21 * g11 + u22 * g12) * u21 + (u21 * g12 + u22 * g22) * u22)
       - ((u11 * g11 + u12 * g12) * u21 + (u11 * g12 + u12 * g22) * u22)^2
       = (u11 * u22 - u12 * u21)^2 * (g11 * g22 - g12^2);

// Hadamard bound slack: det(G_2x2) + g12^2 = g11 * g22 (off-diagonal squared is non-negative).
theorem gram_2x2_hadamard (g11: R) (g12: R) (g22: R)
    |- (g11 * g22 - g12^2) + g12^2 = g11 * g22;

// Lagrange / Cauchy-Binet identity for two 2D vectors: det(V V^T) = (det V)^2.
theorem gram_2x2_cauchy_binet (a: R) (b: R) (c: R) (d: R)
    |- (a^2 + b^2) * (c^2 + d^2) - (a * c + b * d)^2 = (a * d - b * c)^2;

// Block-diagonal carrying matrix determinant (TwistedLattice.lean:94 Carries.fromBlocks, 2x2 + 1x1).
theorem carry_block_3x3_det (u11: R) (u12: R) (u21: R) (u22: R) (g: R)
    |- u11 * (u22 * g - 0 * 0) - u12 * (u21 * g - 0 * 0) + 0 * (u21 * 0 - u22 * 0)
       = (u11 * u22 - u12 * u21) * g;

// Cleared-denominator factorization inside covolume_add_index_nonneg (TwistedLattice.lean:501):
//   Gram(1) = (gamma^2 * Gram(theta)) * (1 / gamma^2) * (Z(1) / Z(theta))
theorem twist_factor_cancel (g_sq: R) (z1: R) (zt: R) (gr1: R) (grt: R) (d: R)
    [h1: gr1 = z1 * d] [ht: grt = zt * d]
    |- (g_sq * grt) * z1 = (g_sq * gr1) * zt;

// Exact additive bound combination in covolume_add_index_nonneg (TwistedLattice.lean:513).
theorem twist_bound_sum (c: R) (d: R) (n_p: R) (b_short: R) (b_denom: R) (b_vol: R)
    |- (c + n_p * b_short) + (2 * d + n_p * b_denom + b_vol)
       = c + 2 * d + n_p * (b_short + b_denom) + b_vol;

// Height product-formula cancellation over infinity + 2 finite primes (Heights.lean:54).
theorem height_product_formula_cancel (a_inf: R) (h1: R) (h2: R)
    |- (a_inf + h1 + h2) + (-(a_inf) - h1 - h2) = 0;

// Height subadditivity under multiplication (HeightLe.mul).
theorem height_mul_add (a1: R) (h1p: R) (h1q: R) (a2: R) (h2p: R) (h2q: R)
    |- (a1 + h1p + h1q) + (a2 + h2p + h2q) = (a1 + a2) + (h1p + h2p) + (h1q + h2q);
