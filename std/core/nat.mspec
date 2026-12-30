spec std.core.nat;
import "std/core/logic.mspec";

// Minimal Peano arithmetic constructors (extensibility primitives live in std/core/ext.mspec)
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

infixl 50 "+"  => add;
infixl 60 "*"  => mul;
infixr 70 "^"  => pow;
infix  20 "<=" => le;
infix  20 "<"  => lt;
circumfix "[" "]" sep "," => pair;

// Minimal Peano axioms (9 total - ZERO postulated semiring laws!)
// 1-2. Peano constructor axioms
axiom succ_ne_zero (n: Nat) |- neg(succ(n) = 0);
axiom succ_inj     (a: Nat) (b: Nat) [h: succ(a) = succ(b)] |- a = b;

// 3. Equational Peano induction schema (fresh dummy {k} guaranteed disjoint from outer hypotheses)
axiom nat_ind_eq ({k}: Nat) (lhs: Nat {k}) (rhs: Nat {k}) (n: Nat)
    [h0: sb_nat(k, 0, lhs) = sb_nat(k, 0, rhs)]
    [hs: (lhs = rhs) ==> (sb_nat(k, succ(k), lhs) = sb_nat(k, succ(k), rhs))]
    |- sb_nat(k, n, lhs) = sb_nat(k, n, rhs);

// 4-9. Recursive defining equations for +, *, ^
axiom add_zero (a: Nat) |- a + 0 = a;
axiom add_succ (a: Nat) (b: Nat) |- a + succ(b) = succ(a + b);
axiom mul_zero (a: Nat) |- a * 0 = 0;
axiom mul_succ (a: Nat) (b: Nat) |- a * succ(b) = a * b + a;
axiom pow_zero (a: Nat) |- a ^ 0 = 1;
axiom pow_succ (a: Nat) (b: Nat) |- a ^ succ(b) = a ^ b * a;

// Explicit MM0-style substitution & congruence plumbing (needed because Layer 0 has no beta-reduction or Deduction Theorem)
axiom sb_succ ({x}: Nat) (t: Nat {x}) (a: Nat {x})
    |- sb_nat(x, t, succ(a)) = succ(sb_nat(x, t, a));
axiom sb_add ({x}: Nat) (t: Nat {x}) (a: Nat {x}) (b: Nat {x})
    |- sb_nat(x, t, a + b) = sb_nat(x, t, a) + sb_nat(x, t, b);
axiom sb_mul ({x}: Nat) (t: Nat {x}) (a: Nat {x}) (b: Nat {x})
    |- sb_nat(x, t, a * b) = sb_nat(x, t, a) * sb_nat(x, t, b);

axiom eq_imp_trans (a: Nat) (b: Nat) (c: Nat) |- (a = b) ==> ((b = c) ==> (a = c));
axiom eq_imp_succ  (a: Nat) (b: Nat) |- (a = b) ==> (succ(a) = succ(b));
axiom eq_imp_add_l (a: Nat) (b: Nat) (c: Nat) |- (a = b) ==> (a + c = b + c);
axiom eq_imp_add_r (a: Nat) (b: Nat) (c: Nat) |- (b = c) ==> (a + b = a + c);
axiom eq_cong_mul  (a: Nat) (b: Nat) (c: Nat) (d: Nat) [h1: a = b] [h2: c = d] |- a * c = b * d;
axiom eq_cong_pow  (a: Nat) (b: Nat) (c: Nat) (d: Nat) [h1: a = b] [h2: c = d] |- a ^ c = b ^ d;

// ALL semiring laws and congruence rules below are THEOREMS proved in std/core/nat.math!
theorem eq_cong_succ    (a: Nat) (b: Nat) [h: a = b] |- succ(a) = succ(b);
theorem eq_cong_add_l   (a: Nat) (b: Nat) (c: Nat) [h: a = b] |- a + c = b + c;
theorem eq_cong_add_r   (a: Nat) (b: Nat) (c: Nat) [h: b = c] |- a + b = a + c;
theorem eq_cong_add     (a: Nat) (b: Nat) (c: Nat) (d: Nat) [h1: a = b] [h2: c = d] |- a + c = b + d;

theorem zero_add        (a: Nat) |- 0 + a = a;
theorem succ_add        (a: Nat) (b: Nat) |- succ(a) + b = succ(a + b);
theorem add_assoc       (a: Nat) (b: Nat) (c: Nat) |- (a + b) + c = a + (b + c);
theorem add_comm        (a: Nat) (b: Nat) |- a + b = b + a;
theorem zero_mul        (a: Nat) |- 0 * a = 0;
theorem succ_mul        (a: Nat) (b: Nat) |- succ(a) * b = a * b + b;
theorem mul_comm        (a: Nat) (b: Nat) |- a * b = b * a;
theorem mul_add_left    (a: Nat) (b: Nat) (c: Nat) |- a * (b + c) = a * b + a * c;
theorem mul_add_right   (a: Nat) (b: Nat) (c: Nat) |- (a + b) * c = a * c + b * c;
theorem mul_assoc       (a: Nat) (b: Nat) (c: Nat) |- (a * b) * c = a * (b * c);
theorem mul_one         (a: Nat) |- a * 1 = a;
theorem one_mul         (a: Nat) |- 1 * a = a;

theorem add_one_eq_succ (a: Nat) |- a + 1 = succ(a);
theorem pow_one         (a: Nat) |- a ^ 1 = a;
theorem pow_two         (a: Nat) |- a ^ 2 = a * a;
theorem two_mul         (a: Nat) |- 2 * a = a + a;
