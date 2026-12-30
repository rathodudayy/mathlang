spec bridges.lean_nat_bridge;
import "std/core/nat.mspec";

// Bridge obligation spec: certifies MathLang std/core/nat satisfies the exact
// defining equations of Lean 4's Nat.add and Nat.mul recursors (zero new axioms).
theorem bridge_nat_add_zero (a: Nat) |- a + 0 = a;
theorem bridge_nat_add_succ (a: Nat) (b: Nat) |- a + succ(b) = succ(a + b);
theorem bridge_nat_mul_zero (a: Nat) |- a * 0 = 0;
theorem bridge_nat_mul_succ (a: Nat) (b: Nat) |- a * succ(b) = a * b + a;
theorem bridge_nat_zero_add (a: Nat) |- 0 + a = a;
theorem bridge_nat_mul_one  (a: Nat) |- a * 1 = a;
