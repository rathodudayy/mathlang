spec std.core.logic;

// Core sorts: Prop (assertable, non-bindable), Nat (bindable, inhabited), Interval (closed pairs)
sort Prop : provable strict;
sort Nat;
sort Interval;

// Core propositional connectives & first-order quantifiers
term neg(p: Prop) : Prop @latex("\\neg {0}")
    @kbd(tab="Logic", label="not", template="\\neg {#0}");
term conj(p: Prop, q: Prop) : Prop @latex("{0} \\land {1}")
    @kbd(tab="Logic", label="and", template="{#0} \\land {#1}");
term disj(p: Prop, q: Prop) : Prop @latex("{0} \\lor {1}")
    @kbd(tab="Logic", label="or", template="{#0} \\lor {#1}");
term imp(p: Prop, q: Prop) : Prop @latex("{0} \\to {1}")
    @kbd(tab="Logic", label="->", template="{#0} \\to {#1}");
term iff(p: Prop, q: Prop) : Prop @latex("{0} \\leftrightarrow {1}")
    @kbd(tab="Logic", label="<->", template="{#0} \\leftrightarrow {#1}");

term forall_nat({x}: Nat, p: Prop {x}) : Prop @latex("\\forall {0},\\; {1}")
    @kbd(tab="Logic", label="forall", template="\\forall {#0}, {#1}");
term exists_nat({x}: Nat, p: Prop {x}) : Prop @latex("\\exists {0},\\; {1}")
    @kbd(tab="Logic", label="exists", template="\\exists {#0}, {#1}");

// First-order equality on Nat
term eq(a: Nat, b: Nat) : Prop @latex("{0} = {1}")
    @kbd(tab="Logic", label="=", template="{#0} = {#1}");

// Explicit capture-free substitution (MM0 style - zero Layer 0 hacks; t may reference x for induction step x := succ(x))
term sb_nat({x}: Nat, t: Nat {x}, e: Nat {x}) : Nat;
term sb_prop(t: Nat, {x}: Nat, p: Prop {x}) : Prop;

// Symbol-first declarative notations
prefix 80 "~"   => neg;
infixr 25 "/\\" => conj;
infixr 22 "\\/" => disj;
infixr 18 "==>" => imp;
infix  15 "<=>" => iff;
infix  20 "="   => eq;
binder 10 forall => forall_nat;
binder 10 exists => exists_nat;

// Minimal classical FOL & equality axioms (all isolated inside std/core)
axiom ax_mp   (p: Prop) (q: Prop) [h1: p] [h2: p ==> q] |- q;
axiom ax_k    (p: Prop) (q: Prop) |- p ==> (q ==> p);
axiom ax_s    (p: Prop) (q: Prop) (r: Prop) |- (p ==> (q ==> r)) ==> ((p ==> q) ==> (p ==> r));
axiom and_intro (p: Prop) (q: Prop) [hp: p] [hq: q] |- p /\ q;
axiom and_left  (p: Prop) (q: Prop) [h: p /\ q] |- p;
axiom and_right (p: Prop) (q: Prop) [h: p /\ q] |- q;
axiom iff_intro (p: Prop) (q: Prop) [h1: p ==> q] [h2: q ==> p] |- p <=> q;

axiom eq_refl  (x: Nat) |- x = x;
axiom eq_symm  (x: Nat) (y: Nat) [h: x = y] |- y = x;
axiom eq_trans (x: Nat) (y: Nat) (z: Nat) [h1: x = y] [h2: y = z] |- x = z;

// Substitution axioms for existential witness introduction & Peano induction
axiom sb_var   ({x}: Nat) (t: Nat {x}) |- sb_nat(x, t, x) = t;
axiom sb_const ({x}: Nat) (t: Nat {x}) (c: Nat) |- sb_nat(x, t, c) = c;
axiom sb_eq_intro ({x}: Nat) (t: Nat) (a: Nat {x}) (b: Nat {x})
    [h: sb_nat(x, t, a) = sb_nat(x, t, b)] |- sb_prop(t, x, a = b);
axiom ex_intro ({x}: Nat) (p: Prop {x}) (t: Nat)
    [h: sb_prop(t, x, p)] |- exists x: Nat, p;

// Derived logic & equality helper theorems proved in std/core/logic.math
theorem imp_self (p: Prop) |- p ==> p;
theorem imp_trans (p: Prop) (q: Prop) (r: Prop) [h1: p ==> q] [h2: q ==> r] |- p ==> r;
theorem eq_symm_thm (a: Nat) (b: Nat) [h: a = b] |- b = a;
