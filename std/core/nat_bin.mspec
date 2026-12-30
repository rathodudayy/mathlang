spec std.core.nat_bin;
import "std/core/nat.mspec";

// Conservative binary numeral definitions (zero new axioms!)
def bit0(n: Nat) : Nat := n + n;
def bit1(n: Nat) : Nat := succ(n + n);

// Congruence helpers
theorem eq_cong_bit0(a: Nat, b: Nat) [h: a = b] |- bit0(a) = bit0(b);
theorem eq_cong_bit1(a: Nat, b: Nat) [h: a = b] |- bit1(a) = bit1(b);
theorem eq_cong_mul_l(a: Nat, b: Nat, c: Nat) [h: a = b] |- a * c = b * c;
theorem eq_cong_mul_r(a: Nat, b: Nat, c: Nat) [h: b = c] |- a * b = a * c;

// Normalization
theorem bit0_zero |- bit0(0) = 0;
theorem bit1_zero |- bit1(0) = succ(0);

// Successor rules
theorem succ_bit0(n: Nat) |- succ(bit0(n)) = bit1(n);
theorem succ_bit1(n: Nat) |- succ(bit1(n)) = bit0(succ(n));

// Addition rules (zero, carry-free, and carry-in)
theorem add_bit0_bit0(a: Nat, b: Nat) |- bit0(a) + bit0(b) = bit0(a + b);
theorem add_bit0_bit1(a: Nat, b: Nat) |- bit0(a) + bit1(b) = bit1(a + b);
theorem add_bit1_bit0(a: Nat, b: Nat) |- bit1(a) + bit0(b) = bit1(a + b);
theorem add_bit1_bit1(a: Nat, b: Nat) |- bit1(a) + bit1(b) = bit0(succ(a + b));

theorem succ_add_zero_l(b: Nat) |- succ(0 + b) = succ(b);
theorem succ_add_zero_r(a: Nat) |- succ(a + 0) = succ(a);
theorem succ_add_bit0_bit0(a: Nat, b: Nat) |- succ(bit0(a) + bit0(b)) = bit1(a + b);
theorem succ_add_bit0_bit1(a: Nat, b: Nat) |- succ(bit0(a) + bit1(b)) = bit0(succ(a + b));
theorem succ_add_bit1_bit0(a: Nat, b: Nat) |- succ(bit1(a) + bit0(b)) = bit0(succ(a + b));
theorem succ_add_bit1_bit1(a: Nat, b: Nat) |- succ(bit1(a) + bit1(b)) = bit1(succ(a + b));

// Multiplication rules
theorem mul_bit0_l(a: Nat, b: Nat) |- bit0(a) * b = bit0(a * b);
theorem mul_bit0_r(a: Nat, b: Nat) |- a * bit0(b) = bit0(a * b);
theorem mul_bit1_l(a: Nat, b: Nat) |- bit1(a) * b = b + bit0(a * b);
theorem mul_bit1_bit1(a: Nat, b: Nat) |- bit1(a) * bit1(b) = bit1((a + b) + bit0(a * b));

// Decimal / unary bridge lemmas (0..10)
theorem dec_2_bin  |- 2 = bit0(1);
theorem dec_3_bin  |- 3 = bit1(1);
theorem dec_4_bin  |- 4 = bit0(bit0(1));
theorem dec_5_bin  |- 5 = bit1(bit0(1));
theorem dec_6_bin  |- 6 = bit0(bit1(1));
theorem dec_7_bin  |- 7 = bit1(bit1(1));
theorem dec_8_bin  |- 8 = bit0(bit0(bit0(1)));
theorem dec_9_bin  |- 9 = bit1(bit0(bit0(1)));
theorem dec_10_bin |- 10 = bit0(bit1(bit0(1)));
