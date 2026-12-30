spec std.algebra.ring;

// Commutative Ring with Unity (R, +, -, *, ^, 0, 1).
// Used for exact algebraic identities including Brahmagupta-Fibonacci and Euclid's Pythagorean identity.
sort Prop : provable strict;
sort R;

term zero : R @latex("0");
term succ(a: R) : R @latex("{0} + 1");
term add(a: R, b: R) : R @latex("{0} + {1}")
    @kbd(tab="Algebra", label="a+b", template="{#0} + {#1}");
term sub(a: R, b: R) : R @latex("{0} - {1}")
    @kbd(tab="Algebra", label="a-b", template="{#0} - {#1}");
term neg(a: R) : R @latex("-{0}");
term mul(a: R, b: R) : R @latex("{0} \\cdot {1}");
term pow(a: R, n: R) : R @latex("{0}^{{{1}}}")
    @kbd(tab="Algebra", label="a^n", template="#@^{#?}");
term eq(a: R, b: R) : Prop @latex("{0} = {1}");

infix  20 "=" => eq;
infixl 50 "+" => add;
infixl 50 "-" => sub;
prefix 75 "-" => neg;
infixl 60 "*" => mul;
infixr 70 "^" => pow;

// Equality & congruence rules
axiom eq_refl     (x: R) |- x = x;
axiom eq_symm     (x: R) (y: R) [h: x = y] |- y = x;
axiom eq_trans    (x: R) (y: R) (z: R) [h1: x = y] [h2: y = z] |- x = z;
axiom eq_cong_add (a: R) (b: R) (c: R) (d: R) [h1: a = b] [h2: c = d] |- a + c = b + d;
axiom eq_cong_sub (a: R) (b: R) (c: R) (d: R) [h1: a = b] [h2: c = d] |- a - c = b - d;
axiom eq_cong_neg (a: R) (b: R) [h: a = b] |- -a = -b;
axiom eq_cong_mul (a: R) (b: R) (c: R) (d: R) [h1: a = b] [h2: c = d] |- a * c = b * d;
axiom eq_cong_pow (a: R) (b: R) (c: R) (d: R) [h1: a = b] [h2: c = d] |- a ^ c = b ^ d;

// Commutative ring axioms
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

// Helper lemmas
theorem r_pow_one   (a: R) |- a ^ 1 = a;
theorem r_pow_two   (a: R) |- a ^ 2 = a * a;
theorem r_pow_three (a: R) |- a ^ 3 = (a * a) * a;
theorem r_two_mul   (a: R) |- 2 * a = a + a;
theorem r_add_neg_l (a: R) |- (-a) + a = 0;

// Classic commutative ring identities
theorem diff_of_squares       (a: R) (b: R) |- (a + b) * (a - b) = a^2 - b^2;
theorem binomial_sq_add       (a: R) (b: R) |- (a + b)^2 = a^2 + 2 * a * b + b^2;
theorem binomial_sq_sub       (a: R) (b: R) |- (a - b)^2 = a^2 - 2 * a * b + b^2;
theorem sum_of_cubes          (a: R) (b: R) |- (a + b) * (a^2 - a * b + b^2) = a^3 + b^3;
theorem brahmagupta_fibonacci (a: R) (b: R) (c: R) (d: R)
    |- (a^2 + b^2) * (c^2 + d^2) = (a * c - b * d)^2 + (a * d + b * c)^2;
theorem euclid_pythagorean    (m: R) (n: R)
    |- (m^2 + n^2)^2 = (m^2 - n^2)^2 + (2 * m * n)^2;
