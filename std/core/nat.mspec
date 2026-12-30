spec std.core.nat;
import "std/core/logic.mspec";

// Minimal Peano / semiring arithmetic constructors
term zero : Nat @latex("0");
term succ(n: Nat) : Nat @latex("S({0})");
term add(a: Nat, b: Nat) : Nat @latex("{0} + {1}")
    @kbd(tab="Math", label="+", template="{#0} + {#1}");
term mul(a: Nat, b: Nat) : Nat @latex("{0} \\cdot {1}")
    @kbd(tab="Math", label="*", template="{#0} \\cdot {#1}");
term pow(a: Nat, b: Nat) : Nat @latex("{0}^{{{1}}}")
    @kbd(tab="Math", label="x^y", template="#@^{#?}");
term le(a: Nat, b: Nat) : Prop @latex("{0} \\le {1}");
term lt(a: Nat, b: Nat) : Prop @latex("{0} < {1}");
term pair(a: Nat, b: Nat) : Interval @latex("[{0}, {1}]");

// Concept-extensibility primitives (strictly in std/core, NEVER in Layer 0):
// 1. Definite description (iota): unique-existence implicit definitions
term the_nat({x}: Nat, p: Prop {x}) : Nat @latex("\\iota {0},\\; {1}")
    @kbd(tab="Logic", label="iota", template="\\iota {#0}, {#1}");
// 2. Primitive recursion combinator: non-circular recursive definitions (fact, sum, isqrt)
term rec_nat(base: Nat, {n}: Nat, {acc}: Nat, step: Nat {n, acc}, k: Nat) : Nat
    @latex("\\mathrm{rec}({0}, {3}, {4})");

infixl 50 "+"  => add;
infixl 60 "*"  => mul;
infixr 70 "^"  => pow;
infix  20 "<=" => le;
infix  20 "<"  => lt;
circumfix "[" "]" sep "," => pair;

// Congruence rules for equality rewriting
axiom eq_cong_succ (a: Nat) (b: Nat) [h: a = b] |- succ(a) = succ(b);
axiom eq_cong_add  (a: Nat) (b: Nat) (c: Nat) (d: Nat) [h1: a = b] [h2: c = d] |- a + c = b + d;
axiom eq_cong_mul  (a: Nat) (b: Nat) (c: Nat) (d: Nat) [h1: a = b] [h2: c = d] |- a * c = b * d;
axiom eq_cong_pow  (a: Nat) (b: Nat) (c: Nat) (d: Nat) [h1: a = b] [h2: c = d] |- a ^ c = b ^ d;

// Substitution propagation over arithmetic
axiom sb_add ({x}: Nat) (t: Nat) (a: Nat {x}) (b: Nat {x})
    |- sb_nat(t, x, a + b) = sb_nat(t, x, a) + sb_nat(t, x, b);
axiom sb_mul ({x}: Nat) (t: Nat) (a: Nat {x}) (b: Nat {x})
    |- sb_nat(t, x, a * b) = sb_nat(t, x, a) * sb_nat(t, x, b);

// Semiring & Peano arithmetic axioms (all isolated inside std/core/nat)
axiom add_zero      (a: Nat) |- a + 0 = a;
axiom zero_add      (a: Nat) |- 0 + a = a;
axiom add_succ      (a: Nat) (b: Nat) |- a + succ(b) = succ(a + b);
axiom add_comm      (a: Nat) (b: Nat) |- a + b = b + a;
axiom add_assoc     (a: Nat) (b: Nat) (c: Nat) |- (a + b) + c = a + (b + c);
axiom mul_zero      (a: Nat) |- a * 0 = 0;
axiom mul_succ      (a: Nat) (b: Nat) |- a * succ(b) = a * b + a;
axiom mul_comm      (a: Nat) (b: Nat) |- a * b = b * a;
axiom mul_assoc     (a: Nat) (b: Nat) (c: Nat) |- (a * b) * c = a * (b * c);
axiom mul_add_left  (a: Nat) (b: Nat) (c: Nat) |- a * (b + c) = a * b + a * c;
axiom mul_add_right (a: Nat) (b: Nat) (c: Nat) |- (a + b) * c = a * c + b * c;
axiom mul_one       (a: Nat) |- a * 1 = a;
axiom one_mul       (a: Nat) |- 1 * a = a;
axiom pow_zero      (a: Nat) |- a ^ 0 = 1;
axiom pow_succ      (a: Nat) (b: Nat) |- a ^ succ(b) = a ^ b * a;

// Primitive recursion defining equations
axiom rec_zero (base: Nat) ({n}: Nat) ({acc}: Nat) (step: Nat {n, acc})
    |- rec_nat(base, n, acc, step, 0) = base;
axiom rec_succ (base: Nat) ({n}: Nat) ({acc}: Nat) (step: Nat {n, acc}) (k: Nat)
    |- rec_nat(base, n, acc, step, succ(k)) = sb_nat(rec_nat(base, n, acc, step, k), acc, sb_nat(k, n, step));

// Definite description specification (requires unique existence)
def exists_unique({x}: Nat, p: Prop {x}) : Prop dummy (y: Nat)
    := exists x: Nat, (p /\ (forall y: Nat, sb_prop(y, x, p) ==> (y = x)));
axiom the_spec ({x}: Nat) (p: Prop {x}) [hu: exists_unique(x, p)]
    |- sb_prop(the_nat(x, p), x, p);

// Derived arithmetic lemmas proved strictly from std/core/nat axioms
theorem add_one_eq_succ (a: Nat) |- a + 1 = succ(a);
theorem pow_one         (a: Nat) |- a ^ 1 = a;
theorem pow_two         (a: Nat) |- a ^ 2 = a * a;
theorem two_mul         (a: Nat) |- 2 * a = a + a;
