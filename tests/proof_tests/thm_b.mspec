spec proof_tests.thm_b;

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

axiom eq_refl  (x: Nat) |- x = x;
axiom eq_trans (x: Nat) (y: Nat) (z: Nat) [h1: x = y] [h2: y = z] |- x = z;
axiom ax_test  (n: Nat) |- zero + n = n;

// Imported Theorem A (its hash matches thm_a's VerifyReceipt.theorem_hash identically)
theorem sq_def (s: Nat) |- sq(s) = s * s;

// Target Theorem B: multi-step calc block using rw ax_test + apply sq_def
theorem zero_sq_add (s: Nat) |- zero + sq(s) = s * s;
