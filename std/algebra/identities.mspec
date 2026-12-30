spec std.algebra.identities;

// 54 Classic Polynomial, Number-Theory & Multi-Chamber GPS Identities
// Verified via the Layer 1 `ring` proof factory -> canonical 17-opcode MPB1.
// ZERO custom ring opcodes in Layer 0!
sort Prop : provable strict;
sort R;

term zero : R @latex("0");
term succ(a: R) : R @latex("{0} + 1");
term add(a: R, b: R) : R @latex("{0} + {1}");
term sub(a: R, b: R) : R @latex("{0} - {1}");
term neg(a: R) : R @latex("-{0}");
term mul(a: R, b: R) : R @latex("{0} \\cdot {1}");
term pow(a: R, n: R) : R @latex("{0}^{{{1}}}");
term eq(a: R, b: R) : Prop @latex("{0} = {1}");

infix  20 "=" => eq;
infixl 50 "+" => add;
infixl 50 "-" => sub;
prefix 75 "-" => neg;
infixl 60 "*" => mul;
infixr 70 "^" => pow;

axiom eq_refl     (x: R) |- x = x;
axiom eq_symm     (x: R) (y: R) [h: x = y] |- y = x;
axiom eq_trans    (x: R) (y: R) (z: R) [h1: x = y] [h2: y = z] |- x = z;
axiom eq_cong_add (a: R) (b: R) (c: R) (d: R) [h1: a = b] [h2: c = d] |- a + c = b + d;
axiom eq_cong_sub (a: R) (b: R) (c: R) (d: R) [h1: a = b] [h2: c = d] |- a - c = b - d;
axiom eq_cong_neg (a: R) (b: R) [h: a = b] |- -a = -b;
axiom eq_cong_mul (a: R) (b: R) (c: R) (d: R) [h1: a = b] [h2: c = d] |- a * c = b * d;
axiom eq_cong_pow (a: R) (b: R) (c: R) (d: R) [h1: a = b] [h2: c = d] |- a ^ c = b ^ d;

axiom r_add_zero    (a: R) |- a + 0 = a;
axiom r_zero_add    (a: R) |- 0 + a = a;
axiom r_add_comm    (a: R) (b: R) |- a + b = b + a;
axiom r_add_assoc   (a: R) (b: R) (c: R) |- (a + b) + c = a + (b + c);
axiom r_add_neg_r   (a: R) |- a + (-a) = 0;
axiom r_sub_def     (a: R) (b: R) |- a - b = a + (-b);
axiom r_neg_neg     (a: R) |- -(-a) = a;
axiom r_mul_one     (a: R) |- a * 1 = a;
axiom r_one_mul     (a: R) |- 1 * a = a;
axiom r_mul_comm    (a: R) (b: R) |- a * b = b * a;
axiom r_mul_assoc   (a: R) (b: R) (c: R) |- (a * b) * c = a * (b * c);
axiom r_mul_add_l   (a: R) (b: R) (c: R) |- a * (b + c) = a * b + a * c;
axiom r_mul_add_r   (a: R) (b: R) (c: R) |- (a + b) * c = a * c + b * c;
axiom r_mul_neg_r   (a: R) (b: R) |- a * (-b) = -(a * b);
axiom r_mul_neg_l   (a: R) (b: R) |- (-a) * b = -(a * b);
axiom r_neg_mul_neg (a: R) (b: R) |- (-a) * (-b) = a * b;
axiom r_succ_eq     (a: R) |- succ(a) = a + 1;
axiom r_pow_zero    (a: R) |- a ^ 0 = 1;
axiom r_pow_succ    (a: R) (n: R) |- a ^ succ(n) = a ^ n * a;

theorem add_comm_id            (a: R) (b: R) |- a + b = b + a;
theorem mul_comm_id            (a: R) (b: R) |- a * b = b * a;
theorem add_cancel_pair        (a: R) (b: R) |- (a + b) - b = a;
theorem add_sub_cancel         (a: R) (b: R) |- (a - b) + b = a;
theorem sub_self_zero          (a: R) |- a - a = 0;
theorem neg_add_dist           (a: R) (b: R) |- -(a + b) = (-a) + (-b);
theorem neg_sub_flip           (a: R) (b: R) |- -(a - b) = b - a;
theorem sub_sub_cancel         (a: R) (b: R) |- a - (a - b) = b;
theorem sub_add_sub            (a: R) (b: R) (c: R) |- (a - b) + (b - c) = a - c;
theorem double_eq              (a: R) |- a + a = 2 * a;
theorem triple_eq              (a: R) |- a + a + a = 3 * a;
theorem diff_sq_1              (a: R) (b: R) |- (a + b) * (a - b) = a^2 - b^2;
theorem binom_sq_add           (a: R) (b: R) |- (a + b)^2 = a^2 + 2 * a * b + b^2;
theorem binom_sq_sub           (a: R) (b: R) |- (a - b)^2 = a^2 - 2 * a * b + b^2;
theorem parallelogram_law      (a: R) (b: R) |- (a + b)^2 + (a - b)^2 = 2 * (a^2 + b^2);
theorem polarization_id        (a: R) (b: R) |- (a + b)^2 - (a - b)^2 = 4 * a * b;
theorem binom_sq_shift_1       (a: R) |- (a + 1)^2 = a^2 + 2 * a + 1;
theorem binom_sq_shift_2       (a: R) |- (a + 2)^2 = a^2 + 4 * a + 4;
theorem binom_sq_shift_3       (a: R) |- (a + 3)^2 = a^2 + 6 * a + 9;
theorem binom_sq_sub_1         (a: R) |- (a - 1)^2 = a^2 - 2 * a + 1;
theorem diff_consec_sq         (a: R) |- (a + 1)^2 - a^2 = 2 * a + 1;
theorem diff_consec_sq_2       (a: R) |- (a + 2)^2 - a^2 = 4 * a + 4;
theorem sq_trinomial           (a: R) (b: R) (c: R) |- (a + b + c)^2 = a^2 + b^2 + c^2 + 2 * a * b + 2 * b * c + 2 * a * c;
theorem trinomial_sub          (a: R) (b: R) (c: R) |- (a + b - c)^2 = a^2 + b^2 + c^2 + 2 * a * b - 2 * a * c - 2 * b * c;
theorem diff_sq_shift          (a: R) |- (a + 1) * (a - 1) = a^2 - 1;
theorem binom_cube_add         (a: R) (b: R) |- (a + b)^3 = a^3 + 3 * a^2 * b + 3 * a * b^2 + b^3;
theorem binom_cube_sub         (a: R) (b: R) |- (a - b)^3 = a^3 - 3 * a^2 * b + 3 * a * b^2 - b^3;
theorem diff_of_cubes          (a: R) (b: R) |- (a - b) * (a^2 + a * b + b^2) = a^3 - b^3;
theorem sum_of_cubes           (a: R) (b: R) |- (a + b) * (a^2 - a * b + b^2) = a^3 + b^3;
theorem diff_consec_cubes      (a: R) |- (a + 1)^3 - a^3 = 3 * a^2 + 3 * a + 1;
theorem sum_cube_diff_cube     (a: R) (b: R) |- (a + b)^3 - (a - b)^3 = 6 * a^2 * b + 2 * b^3;
theorem add_cube_diff_cube     (a: R) (b: R) |- (a + b)^3 + (a - b)^3 = 2 * a^3 + 6 * a * b^2;
theorem cube_shift_1           (a: R) |- (a + 1)^3 = a^3 + 3 * a^2 + 3 * a + 1;
theorem diff_of_fourth         (a: R) (b: R) |- (a - b) * (a + b) * (a^2 + b^2) = a^4 - b^4;
theorem diff_of_fourth_2       (a: R) (b: R) |- (a - b) * (a^3 + a^2 * b + a * b^2 + b^3) = a^4 - b^4;
theorem binom_fourth_add       (a: R) (b: R) |- (a + b)^4 = a^4 + 4 * a^3 * b + 6 * a^2 * b^2 + 4 * a * b^3 + b^4;
theorem binom_fourth_sub       (a: R) (b: R) |- (a - b)^4 = a^4 - 4 * a^3 * b + 6 * a^2 * b^2 - 4 * a * b^3 + b^4;
theorem sophie_germain         (a: R) (b: R) |- a^4 + 4 * b^4 = (a^2 + 2 * b^2 + 2 * a * b) * (a^2 + 2 * b^2 - 2 * a * b);
theorem diff_of_fifth          (a: R) (b: R) |- (a - b) * (a^4 + a^3 * b + a^2 * b^2 + a * b^3 + b^4) = a^5 - b^5;
theorem sum_of_fifth           (a: R) (b: R) |- (a + b) * (a^4 - a^3 * b + a^2 * b^2 - a * b^3 + b^4) = a^5 + b^5;
theorem brahmagupta_pos        (a: R) (b: R) (c: R) (d: R) |- (a^2 + b^2) * (c^2 + d^2) = (a * c - b * d)^2 + (a * d + b * c)^2;
theorem brahmagupta_alt        (a: R) (b: R) (c: R) (d: R) |- (a^2 + b^2) * (c^2 + d^2) = (a * c + b * d)^2 + (a * d - b * c)^2;
theorem euclid_pythagorean     (m: R) (n: R) |- (m^2 + n^2)^2 = (m^2 - n^2)^2 + (2 * m * n)^2;
theorem lagrange_3sq_id        (a: R) (b: R) (c: R) (x: R) (y: R) (z: R)
    |- (a^2 + b^2 + c^2) * (x^2 + y^2 + z^2) - (a * x + b * y + c * z)^2
       = (a * y - b * x)^2 + (b * z - c * y)^2 + (c * x - a * z)^2;
theorem gauss_cubic_factor     (a: R) (b: R) (c: R)
    |- a^3 + b^3 + c^3 - 3 * a * b * c = (a + b + c) * (a^2 + b^2 + c^2 - a * b - b * c - a * c);
theorem vandermonde_3          (a: R) (b: R) (c: R)
    |- (b - a) * (c - a) * (c - b) = a^2 * c - a^2 * b + a * b^2 - a * c^2 - b^2 * c + b * c^2;
theorem euler_four_diff_sq     (a: R) (b: R) (c: R) (d: R)
    |- (a^2 - b^2) * (c^2 - d^2) = (a * c + b * d)^2 - (a * d + b * c)^2;
theorem gps_ring_chamber_1     (s: R) |- s^2 + (2 * s + 1) = (s + 1)^2;
theorem gps_ring_chamber_2     (s: R) |- s^2 + (2 * s + 1) + (2 * (s + 1) + 1) = (s + 2)^2;
theorem gps_ring_chamber_3     (s: R) |- s^2 + (2 * s + 1) + (2 * (s + 1) + 1) + (2 * (s + 2) + 1) = (s + 3)^2;
theorem gps_pronic_diff        (s: R) |- (s + 1) * (s + 2) - s * (s + 1) = 2 * (s + 1);
theorem gps_chamber_mid_sq     (s: R) |- (s^2 + s)^2 + 2 * (s^2 + s) * (s + 1) + (s + 1)^2 = (s + 1)^4;
theorem gps_gnomon_sq          (s: R) |- (2 * s + 1)^2 = 4 * (s * (s + 1)) + 1;
theorem prod_four_consec_p1    (a: R) |- a * (a + 1) * (a + 2) * (a + 3) + 1 = (a^2 + 3 * a + 1)^2;
