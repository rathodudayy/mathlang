spec std.algebra.equational;

// Magma Equational Implication Mini-Grid (inspired by the Equational Theories Project).
// Each theorem isolates exact law assumptions via `VerifyReceipt` direct & transitive axioms.
sort Prop : provable strict;
sort M;

term op(a: M, b: M) : M @latex("{0} \\diamond {1}")
    @kbd(tab="Algebra", label="a<>b", template="{#0} \\diamond {#1}");
term id_elem : M @latex("e");
term eq(a: M, b: M) : Prop @latex("{0} = {1}");

infix  20 "=" => eq;
infixl 60 "*" => op;

axiom eq_refl    (x: M) |- x = x;
axiom eq_symm    (x: M) (y: M) [h: x = y] |- y = x;
axiom eq_trans   (x: M) (y: M) (z: M) [h1: x = y] [h2: y = z] |- x = z;
axiom eq_cong_op (a: M) (b: M) (c: M) (d: M) [h1: a = b] [h2: c = d] |- a * c = b * d;

// Optional semigroup laws (used ONLY by eq_medial_from_comm_assoc)
axiom law_assoc (a: M) (b: M) (c: M) |- (a * b) * c = a * (b * c);
axiom law_comm  (a: M) (b: M) |- a * b = b * a;

// Law 2 (constant magma) => Law 43 (associativity)
theorem eq_const_implies_assoc (a: M) (b: M) (c: M) (k: M)
    [h1: a * b = k] [h2: k * c = k] [h3: b * c = k] [h4: a * k = k]
    |- (a * b) * c = a * (b * c);

// Commutativity + left identity => right identity
theorem eq_comm_lid_implies_rid (a: M)
    [hcomm: a * id_elem = id_elem * a] [hlid: id_elem * a = a]
    |- a * id_elem = a;

// Left-projection (x * y = x) => associativity
theorem eq_left_proj_implies_assoc (a: M) (b: M) (c: M)
    [h1: a * b = a] [h2: a * c = a] [h3: a * (b * c) = a]
    |- (a * b) * c = a * (b * c);

// Left-projection => rectangular band law (a * b) * a = a
theorem eq_left_proj_rectangular (a: M) (b: M)
    [h1: a * b = a] [h2: a * a = a]
    |- (a * b) * a = a;

// Commutative semigroup (law_assoc + law_comm) => medial law
theorem eq_medial_from_comm_assoc (a: M) (b: M) (c: M) (d: M)
    |- (a * b) * (c * d) = (a * c) * (b * d);
