-- Small live Lean v4.36.0 demo module for MathIR v0.1 lifting verification

def mysteryOp (n : Nat) : Nat := n + 7

theorem imp_self_demo (p : Prop) : p -> p := fun h => h

theorem ax_k_demo (p q : Prop) : p -> q -> p := fun hp _ => hp

theorem eq_symm_nat_demo (a b : Nat) (h : a = b) : b = a := Eq.symm h

theorem gnomon_id_demo (s : Nat) : s ^ 2 + (2 * s + 1) = (s + 1) ^ 2 := by
  rw [Nat.pow_two s, Nat.pow_two (s + 1), Nat.mul_add, Nat.add_mul, Nat.add_mul,
      Nat.one_mul, Nat.mul_one, Nat.two_mul]
  ac_rfl

theorem binom_sq_demo (a b : Nat) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  rw [Nat.pow_two (a + b), Nat.pow_two a, Nat.pow_two b,
      Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm b a,
      Nat.two_mul a, Nat.add_mul]
  ac_rfl

theorem hybrid_island_demo (n : Nat) : mysteryOp n = mysteryOp n := rfl
