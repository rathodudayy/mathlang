spec proof_tests.thm_c;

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
def wrap(n: Nat) : Nat := zero + sq(n) @latex("\\mathrm{wrap}({0})");

// Imported Theorem B (its structural hash matches thm_b's VerifyReceipt.theorem_hash identically!)
// Notice zero axioms are declared here - Theorem C has direct_axiom_hashes = []!
theorem zero_sq_add (s: Nat) |- zero + sq(s) = s * s;

// Target Theorem C: unfolds wrap and applies B directly (0 direct axioms, 1 direct dep = [B])
theorem wrapped_sq (s: Nat) |- wrap(s) = s * s;
