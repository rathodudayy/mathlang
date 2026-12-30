spec examples.zf_157_core;
import "std/core/nat.mspec";

// Core arithmetization primitives inspired by the Dec 12, 2026 zf_157
// 157-state ZF consistency Turing machine (Alex Gu / google-deepmind/cryptids).
//
// HONEST SCOPE:
// - Formally verifies the doubled Cantor pairing identities, evenness
//   witnesses (even and odd diagonal sums), mod-4 syntax tag offsets,
//   universal non-zero proofs (via Peano succ_ne_zero), same-tag stripping
//   (via succ_inj), offset-reduction lemmas, and minimal Hilbert/propositional
//   tautologies strictly over std.core.nat and std.core.logic (ZERO new axioms).
// - The full 157-state Turing machine simulation and BB(157) unprovability
//   result live in google-deepmind/cryptids (Lean 4) and are NOT proved here.

// Doubled Cantor pairing D(x, y) = (x + y) * (x + y + 1) + 2 * y (always even on Nat).
def cantor_d(x: Nat, y: Nat) : Nat := (x + y) * (x + y + 1) + 2 * y;

// Mod-4 syntax tags encoded via succ so Peano succ_ne_zero and succ_inj apply directly (ZERO new axioms).
// Factor-of-2 note: since D(x, y) = 2 * C(x, y) for standard Cantor pair C(x, y), zf_157's
// 4*C + r equals 2*D + r. Here we use 4*D + r as a division-free mod-4 carrier (valid for any
// Peano natural payload k, including C once D = 2*C is witnessed via cantor_even_ex_even/odd).
// Theorems tag_mem_eq_add / tag_neg_eq_add / tag_imp_eq_add prove exact equality to 4*D+1, 4*a+2, 4*D+3.
def tag_eq(a: Nat, b: Nat) : Nat := 4 * cantor_d(a, b);
def tag_mem(a: Nat, b: Nat) : Nat := succ(4 * cantor_d(a, b));
def tag_neg(a: Nat) : Nat := succ(succ(4 * a));
def tag_imp(a: Nat, b: Nat) : Nat := succ(succ(succ(4 * cantor_d(a, b))));
def is_even(n: Nat) : Prop dummy (k: Nat) := exists k: Nat, n = 2 * k;

// Part A: Doubled Cantor pairing identities and evenness witnesses.
theorem cantor_base_zero |- cantor_d(0, 0) = 0;
theorem cantor_diag_step (x: Nat) (y: Nat) |- cantor_d(x, y + 1) = cantor_d(x + 1, y) + 2;
theorem cantor_diag_wrap (y: Nat) |- cantor_d(y + 1, 0) = cantor_d(0, y) + 2;
theorem cantor_swap_diff (x: Nat) (y: Nat) |- cantor_d(x, y) + 2 * x = cantor_d(y, x) + 2 * y;
theorem cantor_even_even_sum (q: Nat) (y: Nat) |- (2 * q) * (2 * q + 1) + 2 * y = 2 * (q * (2 * q + 1) + y);
theorem cantor_even_odd_sum (q: Nat) (y: Nat) |- (2 * q + 1) * (2 * q + 2) + 2 * y = 2 * ((2 * q + 1) * (q + 1) + y);
theorem cantor_even_ex_even (q: Nat) (y: Nat) |- is_even((2 * q) * (2 * q + 1) + 2 * y);
theorem cantor_even_ex_odd (q: Nat) (y: Nat) |- is_even((2 * q + 1) * (2 * q + 2) + 2 * y);

// Part B: Mod-4 syntax tag bases, universal non-zero separation, stripping, and offsets.
theorem tag_eq_base |- tag_eq(0, 0) = 0;
theorem tag_mem_base |- tag_mem(0, 0) = 1;
theorem tag_neg_base |- tag_neg(0) = 2;
theorem tag_imp_base |- tag_imp(0, 0) = 3;
theorem tag_mem_eq_add (a: Nat) (b: Nat) |- tag_mem(a, b) = 4 * cantor_d(a, b) + 1;
theorem tag_neg_eq_add (a: Nat) |- tag_neg(a) = 4 * a + 2;
theorem tag_imp_eq_add (a: Nat) (b: Nat) |- tag_imp(a, b) = 4 * cantor_d(a, b) + 3;
theorem tag_mem_ne_zero (a: Nat) (b: Nat) |- neg(tag_mem(a, b) = 0);
theorem tag_neg_ne_zero (a: Nat) |- neg(tag_neg(a) = 0);
theorem tag_imp_ne_zero (a: Nat) (b: Nat) |- neg(tag_imp(a, b) = 0);
theorem imp_base_zero |- (tag_imp(0, 0) = 3) /\ neg(tag_imp(0, 0) = 0);

theorem tag_step_eq_mem (a: Nat) (b: Nat) |- tag_mem(a, b) = tag_eq(a, b) + 1;
theorem tag_step_mem_neg (a: Nat) (b: Nat) |- tag_neg(cantor_d(a, b)) = tag_mem(a, b) + 1;
theorem tag_step_neg_imp (a: Nat) (b: Nat) |- tag_imp(a, b) = tag_neg(cantor_d(a, b)) + 1;
theorem tag_step_wrap (a: Nat) (b: Nat) |- tag_eq(a, b) + 4 = 4 * (cantor_d(a, b) + 1);

theorem tag_mem_strip (a: Nat) (b: Nat) (c: Nat) (d: Nat)
    [h: tag_mem(a, b) = tag_mem(c, d)]
    |- 4 * cantor_d(a, b) = 4 * cantor_d(c, d);
theorem tag_neg_strip (a: Nat) (b: Nat)
    [h: tag_neg(a) = tag_neg(b)]
    |- 4 * a = 4 * b;
theorem tag_imp_strip (a: Nat) (b: Nat) (c: Nat) (d: Nat)
    [h: tag_imp(a, b) = tag_imp(c, d)]
    |- 4 * cantor_d(a, b) = 4 * cantor_d(c, d);

theorem z4_offset_12_reduce (m: Nat) (n: Nat) [h: 4 * m + 1 = 4 * n + 2] |- 4 * m = 4 * n + 1;
theorem z4_offset_13_reduce (m: Nat) (n: Nat) [h: 4 * m + 1 = 4 * n + 3] |- 4 * m = 4 * n + 2;
theorem z4_offset_23_reduce (m: Nat) (n: Nat) [h: 4 * m + 2 = 4 * n + 3] |- 4 * m = 4 * n + 1;

// Part C: Minimal propositional / Hilbert logic tautologies (zero new axioms).
theorem zf_imp_self (p: Prop) |- p ==> p;
theorem zf_imp_trans (p: Prop) (q: Prop) (r: Prop) [h1: p ==> q] [h2: q ==> r] |- p ==> r;
theorem zf_and_comm_rule (p: Prop) (q: Prop) [h: p /\ q] |- q /\ p;
theorem zf_and_assoc_l (p: Prop) (q: Prop) (r: Prop) [h: (p /\ q) /\ r] |- p /\ (q /\ r);
theorem zf_iff_refl (p: Prop) |- p <=> p;
theorem zf_mp_chain (p: Prop) (q: Prop) (r: Prop) [hp: p] [h1: p ==> q] [h2: q ==> r] |- r;
