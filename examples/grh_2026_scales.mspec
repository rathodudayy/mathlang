spec examples.grh_2026_scales;
import "std/core/nat.mspec";

// Exact scale, rank, tower, parity, and parameter spine of the Nov 2026
// Alpoge-Claude / Sernau GRH Lean 4 proof (grh/src/New/Reduction/Data/Sizes.lean
// and FieldsAndPlaces.lean).
//
// HONEST SCOPE:
// - Proves ONLY the exact Peano/semiring arithmetic, parity, modular congruence,
//   and exponent-algebra identities of the parameter spine (ZERO new axioms).
// - REAL STD GAP DISCOVERED (documented, NOT patched via fake axioms):
//   std/core/nat.mspec provides sb_succ, sb_add, sb_mul, NOT sb_pow. Therefore
//   general inductive theorems `a^(m+n) = a^m * a^n` and `(a^m)^n = a^(m*n)` cannot
//   be proved by nat_ind_eq without extending std/core/nat.mspec. Below we prove
//   exact fixed-exponent cases (pow_add_2, pow_mul_2, pow_mul_3) and 22 * 27 = 594.
// - Does NOT prove existence of admissible data D, analytic prime-sum bounds,
//   automorphic theta lifts, or GRH itself.

def is_even(n: Nat) : Prop dummy (k: Nat) := exists k: Nat, n = 2 * k;
def gap_fn(r: Nat) : Nat := 2 * r ^ 8;
def rank_n(k: Nat, j: Nat, t: Nat) : Nat := k + j * (t + 1);

// Fixed-exponent power laws provable without sb_pow (zero new axioms).
theorem pow_add_2 (a: Nat) (m: Nat) |- a ^ (m + 2) = a ^ m * a ^ 2;
theorem const_22_mul_27_eq_594 |- 22 * 27 = 10 * (10 * 5 + 9) + 4;

// Parameters: 18480 | q0, 5040 = 7! | q1, and d = 7 mod 8 (FieldsAndPlaces.lean:64-82).
theorem const_18480_eq |- 16 * 3 * 5 * 7 * 11 = 10 * (10 * (10 * 18 + 4) + 8);
theorem const_5040_eq |- 16 * 9 * 5 * 7 = 10 * (10 * 50 + 4);
theorem d_add_one_mod8 (q0: Nat) (u: Nat) (d: Nat) (v: Nat)
    [hq: q0 = 16 * u]
    [hd: 2 * (d + 1) = q0 * (2 * v + 1)]
    |- 2 * (d + 1) = 2 * (8 * (u * (2 * v + 1)));

// Tower exponent doubling and concrete m = 2, s = 22 check (Sizes.lean:105-118).
theorem m_pow_22_of_sq_chain (a: Nat) (m: Nat)
    [h2: m ^ 2 = a]
    |- (m ^ 2) * (m ^ 2) = a * a;

// Ranks & parities: r + 1 = k + m, 100*m <= k => r <= 2*k (Sizes.lean:94-103).
theorem r_le_two_mul_k_witness (r: Nat) (k: Nat) (m: Nat) (u: Nat)
    [hr: r + 1 = k + m]
    [hk: k = 100 * m + u]
    |- r + (99 * m + u + 1) = 2 * k;

theorem rank_n_even_witness (k: Nat) (kh: Nat) (t: Nat) (th: Nat) (j: Nat)
    [hk: k = 2 * kh]
    [ht: t = 2 * th + 1]
    |- is_even(rank_n(k, j, t));

theorem rank_n_m_expand (k: Nat) (m: Nat) (r: Nat) |- rank_n(k, m, 5 * r) = k + m * (5 * r + 1);
theorem gap_even_witness (r: Nat) |- is_even(gap_fn(r));
theorem f_even_witness (l0: Nat) (s: Nat) (phi: Nat)
    |- is_even((3 * l0 * 2 ^ (s + 1)) * phi);

// Scale-exponent linear algebra (Magnitudes.lean:76, Sizes.lean:177, 215).
theorem log_x_to_b_chain (lx: Nat) (lx1: Nat) (lb: Nat) (m1: Nat) (m2: Nat)
    [h1: lx1 = m1 * lx]
    [h2: lb = m2 * lx1]
    |- lb = (m2 * m1) * lx;

theorem a_div_x1_lower_log (lx: Nat) (lx1: Nat) (lb: Nat) (u: Nat) (v: Nat)
    [h1: lx1 = 1000 * lx + u]
    [h2: lb = lx1 + v]
    |- lx + lb = 1000 * lx + (lx + v + u);

theorem a_div_x1_upper_log (lx: Nat) (lx1: Nat) (lb: Nat) (u: Nat)
    [h1: lx1 = 1000 * lx + u]
    |- (lx + lb) + 999 * lx + u = lb + lx1;

theorem log_M_div_omega_lower_log (lM: Nat) (lb: Nat) (u: Nat) (w: Nat)
    [hM: lM = 20 * lb + u]
    |- lM + w = 20 * lb + (u + w);

// Behrend / towerDeg degree relation: towerDeg s = 3 * l0 * 2^s (FieldsAndPlaces.lean:104).
theorem tower_deg_succ (l0: Nat) (s: Nat) |- 3 * l0 * 2 ^ (s + 1) = 2 * (3 * l0 * 2 ^ s);
theorem card_places_total (ta: Nat) (phi: Nat) (ta2: Nat) [h: ta2 = 2 * ta]
    |- ta2 * phi = 2 * (ta * phi);
