spec std.algebra.ordered_ring;
import "std/algebra/ring.mspec";

// Linearly ordered commutative ring (R, +, -, *, ^, 0, 1, <=, <).
// Imports std.algebra.ring without modifying it.
// NOTE: ord_sq_nonneg is a direct consequence of le_total + mul_nonneg in any
// LinearOrderedCommRing; stated directly here because ring.mspec does not
// import classical disjunction connectives.

term le(a: R, b: R) : Prop @latex("{0} \\le {1}")
    @kbd(tab="Order", label="<=", template="{#0} \\le {#1}");
term lt(a: R, b: R) : Prop @latex("{0} < {1}")
    @kbd(tab="Order", label="<", template="{#0} < {#1}");

infix 20 "<=" => le;
infix 20 "<"  => lt;

// Partial order axioms
axiom ord_refl    (a: R) |- a <= a;
axiom ord_trans   (a: R) (b: R) (c: R) [h1: a <= b] [h2: b <= c] |- a <= c;
axiom ord_antisym (a: R) (b: R) [h1: a <= b] [h2: b <= a] |- a = b;

// Compatibility with equality
axiom ord_eq_le   (a: R) (b: R) [h: a = b] |- a <= b;
axiom ord_le_cong (a: R) (b: R) (c: R) (d: R) [h1: a = b] [h2: c = d] [h3: a <= c] |- b <= d;
axiom ord_lt_cong (a: R) (b: R) (c: R) (d: R) [h1: a = b] [h2: c = d] [h3: a < c] |- b < d;

// Compatibility with ring operations
axiom ord_add_l      (a: R) (b: R) (c: R) [h: a <= b] |- c + a <= c + b;
axiom ord_mul_nonneg (a: R) (b: R) [h1: 0 <= a] [h2: 0 <= b] |- 0 <= a * b;

// Strict order axioms
axiom ord_zero_lt_one |- 0 < 1;
axiom ord_lt_imp_le   (a: R) (b: R) [h: a < b] |- a <= b;
axiom ord_lt_trans_l  (a: R) (b: R) (c: R) [h1: a < b] [h2: b <= c] |- a < c;
axiom ord_lt_trans_r  (a: R) (b: R) (c: R) [h1: a <= b] [h2: b < c] |- a < c;
axiom ord_lt_add_l    (a: R) (b: R) (c: R) [h: a < b] |- c + a < c + b;
axiom ord_lt_mul_pos  (a: R) (b: R) [h1: 0 < a] [h2: 0 < b] |- 0 < a * b;

// Difference characterization (avoids needing Deduction Theorem in Layer 0)
axiom ord_le_of_sub_nonneg (a: R) (b: R) [h: 0 <= b - a] |- a <= b;
axiom ord_sub_nonneg_of_le (a: R) (b: R) [h: a <= b] |- 0 <= b - a;
axiom ord_lt_of_pos_sub    (a: R) (b: R) [h: 0 < b - a] |- a < b;
axiom ord_pos_sub_of_lt    (a: R) (b: R) [h: a < b] |- 0 < b - a;

// Derived from totality (le_total + mul_nonneg) in any LinearOrderedCommRing
axiom ord_sq_nonneg (a: R) |- 0 <= a * a;

// Derived ordered-ring theorems proved in std/algebra/ordered_ring.math
theorem ord_zero_le_one |- 0 <= 1;
theorem ord_add_nonneg (a: R) (b: R) [h1: 0 <= a] [h2: 0 <= b] |- 0 <= a + b;
theorem ord_pos_add_pos (a: R) (b: R) [h1: 0 < a] [h2: 0 < b] |- 0 < a + b;
theorem ord_lt_trans (a: R) (b: R) (c: R) [h1: a < b] [h2: b < c] |- a < c;
theorem ord_sq_pow_nonneg (a: R) |- 0 <= a ^ 2;
theorem ord_sq_add_one_pos (x: R) |- 0 < x ^ 2 + 1;
theorem ord_am_gm (a: R) (b: R) |- 2 * a * b <= a ^ 2 + b ^ 2;
theorem ord_cauchy_schwarz_2 (a: R) (b: R) (c: R) (d: R)
    |- (a * c + b * d) ^ 2 <= (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2);
theorem ord_cyc_sq_3_doubled (a: R) (b: R) (c: R)
    |- 2 * (a * b + b * c + c * a) <= 2 * (a ^ 2 + b ^ 2 + c ^ 2);
theorem ord_lin_combo_example (x: R) (y: R) (z: R)
    [h1: x <= 2 * y + 1] [h2: y <= z - 3]
    |- x <= 2 * z - 5;
theorem ord_lin_strict_example (x: R) (y: R)
    [h1: x < y] [h2: y <= x + 5]
    |- 0 < 5;
