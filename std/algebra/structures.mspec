spec std.algebra.structures;

// Algebraic hierarchy: Monoid -> Group on a shared carrier sort G.
// Because Layer 0 tracks direct axioms and .mathlang/store/ computes transitive closures,
// `monoid_id_unique` uses ZERO inverse axioms while Group theorems explicitly track `inv_mul`/`mul_inv`.
sort Prop : provable strict;
sort G;

term e : G @latex("e")
    @kbd(tab="Algebra", label="e", template="e");
term mul(a: G, b: G) : G @latex("{0} \\cdot {1}")
    @kbd(tab="Algebra", label="a*b", template="{#0} \\cdot {#1}");
term inv(a: G) : G @latex("{0}^{-1}")
    @kbd(tab="Algebra", label="a^-1", template="{#0}^{-1}");
term eq(a: G, b: G) : Prop @latex("{0} = {1}");

infix  20 "=" => eq;
infixl 60 "*" => mul;

// Equality & congruence rules
axiom eq_refl     (x: G) |- x = x;
axiom eq_symm     (x: G) (y: G) [h: x = y] |- y = x;
axiom eq_trans    (x: G) (y: G) (z: G) [h1: x = y] [h2: y = z] |- x = z;
axiom eq_cong_mul (a: G) (b: G) (c: G) (d: G) [h1: a = b] [h2: c = d] |- a * c = b * d;
axiom eq_cong_inv (a: G) (b: G) [h: a = b] |- inv(a) = inv(b);

// Monoid axioms
axiom mul_assoc (a: G) (b: G) (c: G) |- (a * b) * c = a * (b * c);
axiom mul_one   (a: G) |- a * e = a;
axiom one_mul   (a: G) |- e * a = a;

// Group inverse axioms (unused by Monoid theorems!)
axiom inv_mul   (a: G) |- inv(a) * a = e;
axiom mul_inv   (a: G) |- a * inv(a) = e;

// Monoid theorem (zero inverse axioms in VerifyReceipt!)
theorem monoid_id_unique (u: G) [hu: u * e = e] |- u = e;

// Group theorems
theorem group_left_cancel  (a: G) (b: G) (c: G) [h: a * b = a * c] |- b = c;
theorem group_right_cancel (a: G) (b: G) (c: G) [h: b * a = c * a] |- b = c;
theorem group_inv_unique   (a: G) (b: G) [h: a * b = e] |- b = inv(a);
theorem group_inv_inv      (a: G) |- inv(inv(a)) = a;
theorem group_inv_mul      (a: G) (b: G) |- inv(a * b) = inv(b) * inv(a);
