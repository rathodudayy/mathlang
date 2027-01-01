spec std.algebra.ordered_field;
import "std/algebra/ordered_ring.mspec";

// Ordered field extension over std.algebra.ordered_ring.
// Enforces explicit nonzero / positivity side conditions (no division by zero!).

term ne(a: R, b: R) : Prop @latex("{0} \\neq {1}")
    @kbd(tab="Order", label="!=", template="{#0} \\neq {#1}");
term inv(a: R) : R @latex("{0}^{-1}");
term div(a: R, b: R) : R @latex("\\frac{{0}}{{1}}")
    @kbd(tab="Order", label="a/b", template="\\frac{#0}{#1}");

infix  20 "!=" => ne;
infixl 60 "/"  => div;

// Ordered field axioms (division by zero is strictly unprovable)
axiom f_mul_inv_r      (a: R) [h: a != 0] |- a * inv(a) = 1;
axiom f_div_def        (a: R) (b: R) |- a / b = a * inv(b);
axiom f_ne_zero_of_pos (a: R) [h: 0 < a] |- a != 0;
axiom f_ne_zero_of_neg (a: R) [h: a < 0] |- a != 0;
axiom f_mul_ne_zero    (a: R) (b: R) [h1: a != 0] [h2: b != 0] |- a * b != 0;
axiom f_inv_pos        (a: R) [h: 0 < a] |- 0 < inv(a);
axiom f_inv_ne_zero    (a: R) [h: a != 0] |- inv(a) != 0;
axiom f_ne_symm        (a: R) (b: R) [h: a != b] |- b != a;

// Derived ordered-field theorems proved in std/algebra/ordered_field.math
theorem f_mul_cancel_l (c: R) (a: R) (b: R) [hc: c != 0] [h: c * a = c * b] |- a = b;
theorem f_div_mul_cancel (a: R) (b: R) [hb: b != 0] |- (a / b) * b = a;
theorem f_div_add_div (a: R) (b: R) (c: R) (d: R) [hb: b != 0] [hd: d != 0]
    |- a / b + c / d = (a * d + c * b) / (b * d);
theorem f_div_sub_div (a: R) (b: R) (c: R) (d: R) [hb: b != 0] [hd: d != 0]
    |- a / b - c / d = (a * d - c * b) / (b * d);
theorem f_rat_half_plus_third |- 1 / 2 + 1 / 3 = 5 / 6;
theorem f_bound_inv_sq_plus_one (x: R) |- 1 / (x ^ 2 + 1) <= 1;
theorem f_am_gm_frac (a: R) (b: R) |- a * b <= (a ^ 2 + b ^ 2) / 2;
theorem f_hm_le_am (a: R) (b: R) [ha: 0 < a] [hb: 0 < b]
    |- 2 / (1 / a + 1 / b) <= (a + b) / 2;
theorem f_cyc_sq_3 (a: R) (b: R) (c: R)
    |- a * b + b * c + c * a <= a ^ 2 + b ^ 2 + c ^ 2;
theorem f_lin_scaled_half (x: R) (y: R)
    [h1: 2 * x <= 3] [h2: 2 * y <= 5]
    |- x + y <= 4;
