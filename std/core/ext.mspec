spec std.core.ext;
import "std/core/nat.mspec";

// Concept-extensibility primitives isolated outside minimal Peano core:
// 1. Definite description (iota): unique-existence implicit definitions
term the_nat({x}: Nat, p: Prop {x}) : Nat @latex("\\iota {0},\\; {1}")
    @kbd(tab="Logic", label="iota", template="\\iota {#0}, {#1}");
// 2. Primitive recursion combinator: non-circular recursive definitions (fact, sum, isqrt)
term rec_nat(base: Nat, {n}: Nat, {acc}: Nat, step: Nat {n, acc}, k: Nat) : Nat
    @latex("\\mathrm{rec}({0}, {3}, {4})");

// Primitive recursion defining equations
axiom rec_zero (base: Nat) ({n}: Nat) ({acc}: Nat) (step: Nat {n, acc})
    |- rec_nat(base, n, acc, step, 0) = base;
axiom rec_succ (base: Nat) ({n}: Nat) ({acc}: Nat) (step: Nat {n, acc}) (k: Nat)
    |- rec_nat(base, n, acc, step, succ(k)) = sb_nat(acc, rec_nat(base, n, acc, step, k), sb_nat(n, k, step));

// Definite description specification (requires unique existence)
def exists_unique({x}: Nat, p: Prop {x}) : Prop dummy (y: Nat)
    := exists x: Nat, (p /\ (forall y: Nat, sb_prop(y, x, p) ==> (y = x)));
axiom the_spec ({x}: Nat) (p: Prop {x}) [hu: exists_unique(x, p)]
    |- sb_prop(the_nat(x, p), x, p);
