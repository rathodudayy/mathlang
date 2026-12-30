spec proof_tests.thm_a;

sort Prop : provable strict;
sort Nat;

term zero : Nat @latex("0");
term succ(n: Nat) : Nat @latex("S({0})");
term add(a: Nat, b: Nat) : Nat @latex("{0} + {1}");
term mul(a: Nat, b: Nat) : Nat @latex("{0} \\cdot {1}");
term eq(a: Nat, b: Nat) : Prop @latex("{0} = {1}");

infix  20 "=" => eq;
infixl 50 "+" => add;
infixl 60 "*" => mul;

def sq(n: Nat) : Nat := n * n @latex("{0}^{2}");

axiom eq_refl (x: Nat) |- x = x;

theorem sq_def (s: Nat) |- sq(s) = s * s;
