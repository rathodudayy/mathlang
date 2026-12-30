spec std.algebra.countermodels;

// Certified Finite Magma Countermodels (proving equational NON-implications!).
// Every theorem is certified via explicit table lookups + congruence + finite case splits
// compiled to canonical 17-opcode MPB1 and verified by frozen C11 + Rust + WASM kernels.
// Zero trusted evaluator in Layer 0!
sort Prop : provable strict;
sort E;

term e0 : E @latex("0");
term e1 : E @latex("1");

// Three classic 2-element magma tables:
//   op_rp(a, b)   = b          (right-projection: LeftIdentity, Idempotent, Assoc, NOT Comm)
//   op_lp(a, b)   = a          (left-projection:  RightIdentity, Idempotent, Assoc, NOT Comm)
//   op_nand(a, b) = !(a && b)  (NAND:             Comm, NOT Assoc, NOT Idempotent)
term op_rp(a: E, b: E) : E @latex("{0} \\triangleright {1}");
term op_lp(a: E, b: E) : E @latex("{0} \\triangleleft {1}");
term op_nand(a: E, b: E) : E @latex("{0} \\uparrow {1}");

term eq(a: E, b: E) : Prop @latex("{0} = {1}");
term neg(p: Prop) : Prop @latex("\\neg {0}");
term conj(p: Prop, q: Prop) : Prop @latex("{0} \\land {1}");
term forall_e({x}: E, p: Prop {x}) : Prop @latex("\\forall {0},\\; {1}");

infix  20 "="   => eq;
infixr 25 "/\\" => conj;
binder 10 forall => forall_e;

// Standard equality, negation & conjunction rules
axiom eq_refl      (x: E) |- x = x;
axiom eq_symm      (x: E) (y: E) [h: x = y] |- y = x;
axiom eq_trans     (x: E) (y: E) (z: E) [h1: x = y] [h2: y = z] |- x = z;
axiom eq_cong_rp   (a: E) (b: E) (c: E) (d: E) [h1: a = b] [h2: c = d] |- op_rp(a, c) = op_rp(b, d);
axiom eq_cong_lp   (a: E) (b: E) (c: E) (d: E) [h1: a = b] [h2: c = d] |- op_lp(a, c) = op_lp(b, d);
axiom eq_cong_nand (a: E) (b: E) (c: E) (d: E) [h1: a = b] [h2: c = d] |- op_nand(a, c) = op_nand(b, d);
axiom and_intro    (p: Prop) (q: Prop) [hp: p] [hq: q] |- p /\ q;
axiom neq_cast     (a: E) (b: E) (c: E) (d: E) [h: neg(b = d)] [h1: a = b] [h2: c = d] |- neg(a = c);

// Distinct carrier elements {0, 1}
axiom e0_ne_e1 |- neg(e0 = e1);
axiom e1_ne_e0 |- neg(e1 = e0);

// Exhaustive Cayley table axioms for op_rp (a * b = b)
axiom rp_00 |- op_rp(e0, e0) = e0;
axiom rp_01 |- op_rp(e0, e1) = e1;
axiom rp_10 |- op_rp(e1, e0) = e0;
axiom rp_11 |- op_rp(e1, e1) = e1;

// Exhaustive Cayley table axioms for op_lp (a * b = a)
axiom lp_00 |- op_lp(e0, e0) = e0;
axiom lp_01 |- op_lp(e0, e1) = e0;
axiom lp_10 |- op_lp(e1, e0) = e1;
axiom lp_11 |- op_lp(e1, e1) = e1;

// Exhaustive Cayley table axioms for op_nand (0*0=1, 0*1=1, 1*0=1, 1*1=0)
axiom nand_00 |- op_nand(e0, e0) = e1;
axiom nand_01 |- op_nand(e0, e1) = e1;
axiom nand_10 |- op_nand(e1, e0) = e1;
axiom nand_11 |- op_nand(e1, e1) = e0;

// Finite carrier {e0, e1} quantifier introduction & refutation schemas (arity 1, 2, 3)
axiom fa1_rp_lid ({x}: E)
    [h0: op_rp(e0, e0) = e0] [h1: op_rp(e0, e1) = e1]
    |- forall x: E, op_rp(e0, x) = x;
axiom fa1_lp_idemp ({x}: E)
    [h0: op_lp(e0, e0) = e0] [h1: op_lp(e1, e1) = e1]
    |- forall x: E, op_lp(x, x) = x;
axiom fa2_nand_comm ({x}: E) ({y}: E)
    [h00: op_nand(e0, e0) = op_nand(e0, e0)]
    [h01: op_nand(e0, e1) = op_nand(e1, e0)]
    [h10: op_nand(e1, e0) = op_nand(e0, e1)]
    [h11: op_nand(e1, e1) = op_nand(e1, e1)]
    |- forall x: E, forall y: E, op_nand(x, y) = op_nand(y, x);
axiom fa3_lp_assoc ({x}: E) ({y}: E) ({z}: E)
    [h000: op_lp(op_lp(e0, e0), e0) = op_lp(e0, op_lp(e0, e0))]
    [h001: op_lp(op_lp(e0, e0), e1) = op_lp(e0, op_lp(e0, e1))]
    [h010: op_lp(op_lp(e0, e1), e0) = op_lp(e0, op_lp(e1, e0))]
    [h011: op_lp(op_lp(e0, e1), e1) = op_lp(e0, op_lp(e1, e1))]
    [h100: op_lp(op_lp(e1, e0), e0) = op_lp(e1, op_lp(e0, e0))]
    [h101: op_lp(op_lp(e1, e0), e1) = op_lp(e1, op_lp(e0, e1))]
    [h110: op_lp(op_lp(e1, e1), e0) = op_lp(e1, op_lp(e1, e0))]
    [h111: op_lp(op_lp(e1, e1), e1) = op_lp(e1, op_lp(e1, e1))]
    |- forall x: E, forall y: E, forall z: E, op_lp(op_lp(x, y), z) = op_lp(x, op_lp(y, z));

axiom nfa_rp_comm ({x}: E) ({y}: E) [h: neg(op_rp(e0, e1) = op_rp(e1, e0))]
    |- neg(forall x: E, forall y: E, op_rp(x, y) = op_rp(y, x));
axiom nfa_lp_comm ({x}: E) ({y}: E) [h: neg(op_lp(e0, e1) = op_lp(e1, e0))]
    |- neg(forall x: E, forall y: E, op_lp(x, y) = op_lp(y, x));
axiom nfa_nand_assoc ({x}: E) ({y}: E) ({z}: E)
    [h: neg(op_nand(op_nand(e0, e0), e1) = op_nand(e0, op_nand(e0, e1)))]
    |- neg(forall x: E, forall y: E, forall z: E, op_nand(op_nand(x, y), z) = op_nand(x, op_nand(y, z)));
axiom nfa_nand_idemp ({x}: E) [h: neg(op_nand(e0, e0) = e0)]
    |- neg(forall x: E, op_nand(x, x) = x);

// 5 Certified Magma Non-Implications (dual-verified by frozen C11 + Rust + WASM!)
theorem cm_left_id_not_comm ({x}: E) ({y}: E)
    |- (forall x: E, op_rp(e0, x) = x) /\ neg(forall x: E, forall y: E, op_rp(x, y) = op_rp(y, x));
theorem cm_comm_not_assoc ({x}: E) ({y}: E) ({z}: E)
    |- (forall x: E, forall y: E, op_nand(x, y) = op_nand(y, x))
       /\ neg(forall x: E, forall y: E, forall z: E, op_nand(op_nand(x, y), z) = op_nand(x, op_nand(y, z)));
theorem cm_idemp_not_comm ({x}: E) ({y}: E)
    |- (forall x: E, op_lp(x, x) = x) /\ neg(forall x: E, forall y: E, op_lp(x, y) = op_lp(y, x));
theorem cm_assoc_not_comm ({x}: E) ({y}: E) ({z}: E)
    |- (forall x: E, forall y: E, forall z: E, op_lp(op_lp(x, y), z) = op_lp(x, op_lp(y, z)))
       /\ neg(forall x: E, forall y: E, op_lp(x, y) = op_lp(y, x));
theorem cm_comm_not_idemp ({x}: E) ({y}: E)
    |- (forall x: E, forall y: E, op_nand(x, y) = op_nand(y, x)) /\ neg(forall x: E, op_nand(x, x) = x);
