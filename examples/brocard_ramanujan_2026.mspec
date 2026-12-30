spec examples.brocard_ramanujan_2026;
import "std/algebra/ring.mspec";

// Finite-range modular certificate mechanism and positive solutions for
// Brocard-Ramanujan / Erdos #398 (Tariolle, Dec 16, 2026, arXiv:2612.26449).
//
// HONEST SCOPE:
// - Formally verifies Ramanujan solutions (n = 4, 5, 7), small exclusions
//   (n = 0, 1, 2, 3, 6), stepwise modular witnesses n! + 1 + a^2 = p * k
//   (p == 3 mod 4) for n = 2 and n = 8..15, and zero-axiom universal ring
//   quadratic-residue obstructions for Z_4, Z_7, Z_11, Z_19.
// - The large-n asymptotic bound (n >= 10^6, degree-6 cyclic spectral height
//   inequality) lives in Tariolle's Lean 4 proof and is NOT proved here.
// - Note on decide_finite: elaborator.cpp supports decide_finite for arbitrary
//   finite carriers with binary operations, but requires declaring new table
//   axioms. To keep this module strictly at ZERO new axioms, Part C proves the
//   stronger universal ring congruence identities (p*k + r)^2 + 1 = p*Q + rem
//   with 1 <= rem < p strictly over std.algebra.ring.

// Conservative factorial definitions (keeps canonical MSP1 compact inside Layer 0 arena).
def f2 : R := 2 * 1;
def f3 : R := f2 * 3;
def f4 : R := f3 * 4;
def f5 : R := f4 * 5;
def f6 : R := f5 * 6;
def f7 : R := f6 * 7;
def f8 : R := f7 * 8;
def f9 : R := f8 * 9;
def f10 : R := f9 * 10;
def f11 : R := f10 * 11;
def f12 : R := f11 * 12;
def f13 : R := f12 * 13;
def f14 : R := f13 * 14;
def f15 : R := f14 * 15;

// Zero-axiom derived arithmetic helpers (activates compact RingProver mode).
theorem eq_cong_succ (a: R) (b: R) [h: a = b] |- succ(a) = succ(b);
theorem r_add_succ (a: R) (b: R) |- a + succ(b) = succ(a + b);
theorem r_mul_succ (a: R) (b: R) |- a * succ(b) = a * b + a;
theorem r_add_10 (a: R) |- a + 10 = succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(a))))))))));
theorem mod_step (a: R) (b: R) (p: R) (q1: R) (r1: R) (q2: R) (r2: R)
    [h1: a = p * q1 + r1] [h2: r1 * b = p * q2 + r2]
    |- a * b = p * (q1 * b + q2) + r2;
theorem mod_close (f: R) (p: R) (q: R) (r: R) (a: R) (s: R)
    [h1: f = p * q + r] [h2: r + 1 + a * a = p * s]
    |- f + 1 + a * a = p * (q + s);
theorem scale10_step (a: R) (b: R) (c: R) (d: R) |- (10 * a + b) * (10 * c + d) = 10 * (10 * (a * c) + (a * d + b * c)) + b * d;
theorem mul_swap_l (a: R) (b: R) (c: R) |- a * (b * c) = b * (a * c);
theorem mul_eq_r (a: R) (b: R) (c: R) [h: b = c] |- a * b = a * c;
theorem add_eq_l (a: R) (b: R) (c: R) [h: a = b] |- a + c = b + c;

// Part A: Ramanujan solutions (n = 4, 5, 7) and small exclusions (n = 0, 1, 2, 3, 6).
theorem brocard_sol_4 |- 4 * 3 * 2 * 1 + 1 = 5 * 5;
theorem brocard_sol_5 |- 5 * 4 * 3 * 2 * 1 + 1 = 11 * 11;
theorem fact_5_eq |- 5 * 4 * 3 * 2 * 1 = 10 * 12;
theorem fact_6_eq |- 6 * 5 * 4 * 3 * 2 * 1 = 10 * 72;
theorem fact_7_eq |- 7 * 6 * 5 * 4 * 3 * 2 * 1 = 10 * (10 * 50 + 4);
theorem ten_50_plus_4 |- 10 * 50 + 4 = 10 * (7 * 7) + (7 * 1 + 1 * 7);
theorem ten_7_plus_1 |- 10 * 7 + 1 = 71;
theorem brocard_sol_7 |- 7 * 6 * 5 * 4 * 3 * 2 * 1 + 1 = 71 * 71;
theorem brocard_excl_0_low |- 1 * 1 + 1 = 1 + 1;
theorem brocard_excl_0_high |- (1 + 1) + 2 = 2 * 2;
theorem brocard_excl_2_mod4 |- 2 * 1 + 1 = 4 * 0 + 3;
theorem brocard_excl_3_mod4 |- 3 * 2 * 1 + 1 = 4 * 1 + 3;
theorem brocard_excl_6_low |- 26 * 26 + 45 = 6 * 5 * 4 * 3 * 2 * 1 + 1;
theorem brocard_excl_6_high |- (6 * 5 * 4 * 3 * 2 * 1 + 1) + 8 = 27 * 27;
theorem brocard_excl_6_mod7 |- 6 * 5 * 4 * 3 * 2 * 1 + 1 = 7 * 103;

// Part B: Stepwise modular witnesses n! + 1 + a^2 = p * k (p == 3 mod 4).
theorem brocard_mod_n2_p7 |- 2 * 1 + 1 + 2 * 2 = 7 * 1;
theorem mf_p11_k2 |- f2 = 11 * 0 + 2;
theorem ms_p11_k3 |- 2 * 3 = 11 * 0 + 6;
theorem mf_p11_k3 |- f3 = 11 * 0 + 6;
theorem ms_p11_k4 |- 6 * 4 = 11 * 2 + 2;
theorem mf_p11_k4 |- f4 = 11 * 2 + 2;
theorem ms_p11_k5 |- 2 * 5 = 11 * 0 + 10;
theorem mf_p11_k5 |- f5 = 11 * (2 * 5) + 10;
theorem ms_p11_k6 |- 10 * 6 = 11 * 5 + 5;
theorem mf_p11_k6 |- f6 = 11 * ((2 * 5) * 6 + 5) + 5;
theorem ms_p11_k7 |- 5 * 7 = 11 * 3 + 2;
theorem mf_p11_k7 |- f7 = 11 * (((2 * 5) * 6 + 5) * 7 + 3) + 2;
theorem ms_p11_k8 |- 2 * 8 = 11 * 1 + 5;
theorem mf_p11_k8 |- f8 = 11 * ((((2 * 5) * 6 + 5) * 7 + 3) * 8 + 1) + 5;
theorem mc_n8_p11 |- 5 + 1 + 4 * 4 = 11 * 2;
theorem brocard_mod_n8_p11 |- f8 + 1 + 4 * 4 = 11 * (((((2 * 5) * 6 + 5) * 7 + 3) * 8 + 1) + 2);
theorem ms_p11_k9 |- 5 * 9 = 11 * 4 + 1;
theorem mf_p11_k9 |- f9 = 11 * (((((2 * 5) * 6 + 5) * 7 + 3) * 8 + 1) * 9 + 4) + 1;
theorem mc_n9_p11 |- 1 + 1 + 3 * 3 = 11 * 1;
theorem brocard_mod_n9_p11 |- f9 + 1 + 3 * 3 = 11 * ((((((2 * 5) * 6 + 5) * 7 + 3) * 8 + 1) * 9 + 4) + 1);
theorem mf_p19_k2 |- f2 = 19 * 0 + 2;
theorem ms_p19_k3 |- 2 * 3 = 19 * 0 + 6;
theorem mf_p19_k3 |- f3 = 19 * 0 + 6;
theorem ms_p19_k4 |- 6 * 4 = 19 * 1 + 5;
theorem mf_p19_k4 |- f4 = 19 * 1 + 5;
theorem ms_p19_k5 |- 5 * 5 = 19 * 1 + 6;
theorem mf_p19_k5 |- f5 = 19 * (1 * 5 + 1) + 6;
theorem ms_p19_k6 |- 6 * 6 = 19 * 1 + 17;
theorem mf_p19_k6 |- f6 = 19 * ((1 * 5 + 1) * 6 + 1) + 17;
theorem ms_p19_k7 |- 17 * 7 = 19 * 6 + 5;
theorem mf_p19_k7 |- f7 = 19 * (((1 * 5 + 1) * 6 + 1) * 7 + 6) + 5;
theorem ms_p19_k8 |- 5 * 8 = 19 * 2 + 2;
theorem mf_p19_k8 |- f8 = 19 * ((((1 * 5 + 1) * 6 + 1) * 7 + 6) * 8 + 2) + 2;
theorem ms_p19_k9 |- 2 * 9 = 19 * 0 + 18;
theorem mf_p19_k9 |- f9 = 19 * (((((1 * 5 + 1) * 6 + 1) * 7 + 6) * 8 + 2) * 9) + 18;
theorem ms_p19_k10 |- 18 * 10 = 19 * 9 + 9;
theorem mf_p19_k10 |- f10 = 19 * ((((((1 * 5 + 1) * 6 + 1) * 7 + 6) * 8 + 2) * 9) * 10 + 9) + 9;
theorem mc_n10_p19 |- 9 + 1 + 3 * 3 = 19 * 1;
theorem brocard_mod_n10_p19 |- f10 + 1 + 3 * 3 = 19 * (((((((1 * 5 + 1) * 6 + 1) * 7 + 6) * 8 + 2) * 9) * 10 + 9) + 1);
theorem mf_p31_k2 |- f2 = 31 * 0 + 2;
theorem ms_p31_k3 |- 2 * 3 = 31 * 0 + 6;
theorem mf_p31_k3 |- f3 = 31 * 0 + 6;
theorem ms_p31_k4 |- 6 * 4 = 31 * 0 + 24;
theorem mf_p31_k4 |- f4 = 31 * 0 + 24;
theorem ms_p31_k5 |- 24 * 5 = 31 * 3 + 27;
theorem mf_p31_k5 |- f5 = 31 * 3 + 27;
theorem ms_p31_k6 |- 27 * 6 = 31 * 5 + 7;
theorem mf_p31_k6 |- f6 = 31 * (3 * 6 + 5) + 7;
theorem ms_p31_k7 |- 7 * 7 = 31 * 1 + 18;
theorem mf_p31_k7 |- f7 = 31 * ((3 * 6 + 5) * 7 + 1) + 18;
theorem ms_p31_k8 |- 18 * 8 = 31 * 4 + 20;
theorem mf_p31_k8 |- f8 = 31 * (((3 * 6 + 5) * 7 + 1) * 8 + 4) + 20;
theorem ms_p31_k9 |- 20 * 9 = 31 * 5 + 25;
theorem mf_p31_k9 |- f9 = 31 * ((((3 * 6 + 5) * 7 + 1) * 8 + 4) * 9 + 5) + 25;
theorem ms_p31_k10 |- 25 * 10 = 31 * 8 + 2;
theorem mf_p31_k10 |- f10 = 31 * (((((3 * 6 + 5) * 7 + 1) * 8 + 4) * 9 + 5) * 10 + 8) + 2;
theorem ms_p31_k11 |- 2 * 11 = 31 * 0 + 22;
theorem mf_p31_k11 |- f11 = 31 * ((((((3 * 6 + 5) * 7 + 1) * 8 + 4) * 9 + 5) * 10 + 8) * 11) + 22;
theorem mc_n11_p31 |- 22 + 1 + 15 * 15 = 31 * 8;
theorem brocard_mod_n11_p31 |- f11 + 1 + 15 * 15 = 31 * (((((((3 * 6 + 5) * 7 + 1) * 8 + 4) * 9 + 5) * 10 + 8) * 11) + 8);
theorem ms_p31_k12 |- 22 * 12 = 31 * 8 + 16;
theorem mf_p31_k12 |- f12 = 31 * (((((((3 * 6 + 5) * 7 + 1) * 8 + 4) * 9 + 5) * 10 + 8) * 11) * 12 + 8) + 16;
theorem mc_n12_p31 |- 16 + 1 + 13 * 13 = 31 * 6;
theorem brocard_mod_n12_p31 |- f12 + 1 + 13 * 13 = 31 * ((((((((3 * 6 + 5) * 7 + 1) * 8 + 4) * 9 + 5) * 10 + 8) * 11) * 12 + 8) + 6);
theorem ms_p31_k13 |- 16 * 13 = 31 * 6 + 22;
theorem mf_p31_k13 |- f13 = 31 * ((((((((3 * 6 + 5) * 7 + 1) * 8 + 4) * 9 + 5) * 10 + 8) * 11) * 12 + 8) * 13 + 6) + 22;
theorem ms_p31_k14 |- 22 * 14 = 31 * 9 + 29;
theorem mf_p31_k14 |- f14 = 31 * (((((((((3 * 6 + 5) * 7 + 1) * 8 + 4) * 9 + 5) * 10 + 8) * 11) * 12 + 8) * 13 + 6) * 14 + 9) + 29;
theorem mc_n14_p31 |- 29 + 1 + 1 * 1 = 31 * 1;
theorem brocard_mod_n14_p31 |- f14 + 1 + 1 * 1 = 31 * ((((((((((3 * 6 + 5) * 7 + 1) * 8 + 4) * 9 + 5) * 10 + 8) * 11) * 12 + 8) * 13 + 6) * 14 + 9) + 1);
theorem mf_p23_k2 |- f2 = 23 * 0 + 2;
theorem ms_p23_k3 |- 2 * 3 = 23 * 0 + 6;
theorem mf_p23_k3 |- f3 = 23 * 0 + 6;
theorem ms_p23_k4 |- 6 * 4 = 23 * 1 + 1;
theorem mf_p23_k4 |- f4 = 23 * 1 + 1;
theorem ms_p23_k5 |- 1 * 5 = 23 * 0 + 5;
theorem mf_p23_k5 |- f5 = 23 * (1 * 5) + 5;
theorem ms_p23_k6 |- 5 * 6 = 23 * 1 + 7;
theorem mf_p23_k6 |- f6 = 23 * ((1 * 5) * 6 + 1) + 7;
theorem ms_p23_k7 |- 7 * 7 = 23 * 2 + 3;
theorem mf_p23_k7 |- f7 = 23 * (((1 * 5) * 6 + 1) * 7 + 2) + 3;
theorem ms_p23_k8 |- 3 * 8 = 23 * 1 + 1;
theorem mf_p23_k8 |- f8 = 23 * ((((1 * 5) * 6 + 1) * 7 + 2) * 8 + 1) + 1;
theorem ms_p23_k9 |- 1 * 9 = 23 * 0 + 9;
theorem mf_p23_k9 |- f9 = 23 * (((((1 * 5) * 6 + 1) * 7 + 2) * 8 + 1) * 9) + 9;
theorem ms_p23_k10 |- 9 * 10 = 23 * 3 + 21;
theorem mf_p23_k10 |- f10 = 23 * ((((((1 * 5) * 6 + 1) * 7 + 2) * 8 + 1) * 9) * 10 + 3) + 21;
theorem ms_p23_k11 |- 21 * 11 = 23 * 10 + 1;
theorem mf_p23_k11 |- f11 = 23 * (((((((1 * 5) * 6 + 1) * 7 + 2) * 8 + 1) * 9) * 10 + 3) * 11 + 10) + 1;
theorem ms_p23_k12 |- 1 * 12 = 23 * 0 + 12;
theorem mf_p23_k12 |- f12 = 23 * ((((((((1 * 5) * 6 + 1) * 7 + 2) * 8 + 1) * 9) * 10 + 3) * 11 + 10) * 12) + 12;
theorem ms_p23_k13 |- 12 * 13 = 23 * 6 + 18;
theorem mf_p23_k13 |- f13 = 23 * (((((((((1 * 5) * 6 + 1) * 7 + 2) * 8 + 1) * 9) * 10 + 3) * 11 + 10) * 12) * 13 + 6) + 18;
theorem mc_n13_p23 |- 18 + 1 + 2 * 2 = 23 * 1;
theorem brocard_mod_n13_p23 |- f13 + 1 + 2 * 2 = 23 * ((((((((((1 * 5) * 6 + 1) * 7 + 2) * 8 + 1) * 9) * 10 + 3) * 11 + 10) * 12) * 13 + 6) + 1);
theorem mf_p43_k2 |- f2 = 43 * 0 + 2;
theorem ms_p43_k3 |- 2 * 3 = 43 * 0 + 6;
theorem mf_p43_k3 |- f3 = 43 * 0 + 6;
theorem ms_p43_k4 |- 6 * 4 = 43 * 0 + 24;
theorem mf_p43_k4 |- f4 = 43 * 0 + 24;
theorem ms_p43_k5 |- 24 * 5 = 43 * 2 + 34;
theorem mf_p43_k5 |- f5 = 43 * 2 + 34;
theorem ms_p43_k6 |- 34 * 6 = 43 * 4 + 32;
theorem mf_p43_k6 |- f6 = 43 * (2 * 6 + 4) + 32;
theorem ms_p43_k7 |- 32 * 7 = 43 * 5 + 9;
theorem mf_p43_k7 |- f7 = 43 * ((2 * 6 + 4) * 7 + 5) + 9;
theorem ms_p43_k8 |- 9 * 8 = 43 * 1 + 29;
theorem mf_p43_k8 |- f8 = 43 * (((2 * 6 + 4) * 7 + 5) * 8 + 1) + 29;
theorem ms_p43_k9 |- 29 * 9 = 43 * 6 + 3;
theorem mf_p43_k9 |- f9 = 43 * ((((2 * 6 + 4) * 7 + 5) * 8 + 1) * 9 + 6) + 3;
theorem ms_p43_k10 |- 3 * 10 = 43 * 0 + 30;
theorem mf_p43_k10 |- f10 = 43 * (((((2 * 6 + 4) * 7 + 5) * 8 + 1) * 9 + 6) * 10) + 30;
theorem ms_p43_k11 |- 30 * 11 = 43 * 7 + 29;
theorem mf_p43_k11 |- f11 = 43 * ((((((2 * 6 + 4) * 7 + 5) * 8 + 1) * 9 + 6) * 10) * 11 + 7) + 29;
theorem ms_p43_k12 |- 29 * 12 = 43 * 8 + 4;
theorem mf_p43_k12 |- f12 = 43 * (((((((2 * 6 + 4) * 7 + 5) * 8 + 1) * 9 + 6) * 10) * 11 + 7) * 12 + 8) + 4;
theorem ms_p43_k13 |- 4 * 13 = 43 * 1 + 9;
theorem mf_p43_k13 |- f13 = 43 * ((((((((2 * 6 + 4) * 7 + 5) * 8 + 1) * 9 + 6) * 10) * 11 + 7) * 12 + 8) * 13 + 1) + 9;
theorem ms_p43_k14 |- 9 * 14 = 43 * 2 + 40;
theorem mf_p43_k14 |- f14 = 43 * (((((((((2 * 6 + 4) * 7 + 5) * 8 + 1) * 9 + 6) * 10) * 11 + 7) * 12 + 8) * 13 + 1) * 14 + 2) + 40;
theorem ms_p43_k15 |- 40 * 15 = 43 * 13 + 41;
theorem mf_p43_k15 |- f15 = 43 * ((((((((((2 * 6 + 4) * 7 + 5) * 8 + 1) * 9 + 6) * 10) * 11 + 7) * 12 + 8) * 13 + 1) * 14 + 2) * 15 + 13) + 41;
theorem mc_n15_p43 |- 41 + 1 + 1 * 1 = 43 * 1;
theorem brocard_mod_n15_p43 |- f15 + 1 + 1 * 1 = 43 * (((((((((((2 * 6 + 4) * 7 + 5) * 8 + 1) * 9 + 6) * 10) * 11 + 7) * 12 + 8) * 13 + 1) * 14 + 2) * 15 + 13) + 1);

// Part C: Universal zero-axiom ring quadratic-residue obstructions.
theorem z4_sq_rem_0 (k: R) |- (4 * k + 0) * (4 * k + 0) = 4 * (4 * k * k + 0 * k + 0) + 0;
theorem z4_sq_rem_1 (k: R) |- (4 * k + 1) * (4 * k + 1) = 4 * (4 * k * k + 2 * k + 0) + 1;
theorem z4_sq_rem_2 (k: R) |- (4 * k + 2) * (4 * k + 2) = 4 * (4 * k * k + 4 * k + 1) + 0;
theorem z4_sq_rem_3 (k: R) |- (4 * k + 3) * (4 * k + 3) = 4 * (4 * k * k + 6 * k + 2) + 1;
theorem z7_neg1_nsq_0 (k: R) |- (7 * k + 0) * (7 * k + 0) + 1 = 7 * (7 * k * k + 0 * k + 0) + 1;
theorem z7_neg1_nsq_1 (k: R) |- (7 * k + 1) * (7 * k + 1) + 1 = 7 * (7 * k * k + 2 * k + 0) + 2;
theorem z7_neg1_nsq_2 (k: R) |- (7 * k + 2) * (7 * k + 2) + 1 = 7 * (7 * k * k + 4 * k + 0) + 5;
theorem z7_neg1_nsq_3 (k: R) |- (7 * k + 3) * (7 * k + 3) + 1 = 7 * (7 * k * k + 6 * k + 1) + 3;
theorem z11_neg1_nsq_0 (k: R) |- (11 * k + 0) * (11 * k + 0) + 1 = 11 * (11 * k * k + 0 * k + 0) + 1;
theorem z11_neg1_nsq_1 (k: R) |- (11 * k + 1) * (11 * k + 1) + 1 = 11 * (11 * k * k + 2 * k + 0) + 2;
theorem z11_neg1_nsq_2 (k: R) |- (11 * k + 2) * (11 * k + 2) + 1 = 11 * (11 * k * k + 4 * k + 0) + 5;
theorem z11_neg1_nsq_3 (k: R) |- (11 * k + 3) * (11 * k + 3) + 1 = 11 * (11 * k * k + 6 * k + 0) + 10;
theorem z11_neg1_nsq_4 (k: R) |- (11 * k + 4) * (11 * k + 4) + 1 = 11 * (11 * k * k + 8 * k + 1) + 6;
theorem z11_neg1_nsq_5 (k: R) |- (11 * k + 5) * (11 * k + 5) + 1 = 11 * (11 * k * k + 10 * k + 2) + 4;
theorem z19_neg1_nsq_0 (k: R) |- (19 * k + 0) * (19 * k + 0) + 1 = 19 * (19 * k * k + 0 * k + 0) + 1;
theorem z19_neg1_nsq_1 (k: R) |- (19 * k + 1) * (19 * k + 1) + 1 = 19 * (19 * k * k + 2 * k + 0) + 2;
theorem z19_neg1_nsq_2 (k: R) |- (19 * k + 2) * (19 * k + 2) + 1 = 19 * (19 * k * k + 4 * k + 0) + 5;
theorem z19_neg1_nsq_3 (k: R) |- (19 * k + 3) * (19 * k + 3) + 1 = 19 * (19 * k * k + 6 * k + 0) + 10;
theorem z19_neg1_nsq_4 (k: R) |- (19 * k + 4) * (19 * k + 4) + 1 = 19 * (19 * k * k + 8 * k + 0) + 17;
theorem z19_neg1_nsq_5 (k: R) |- (19 * k + 5) * (19 * k + 5) + 1 = 19 * (19 * k * k + 10 * k + 1) + 7;
theorem z19_neg1_nsq_6 (k: R) |- (19 * k + 6) * (19 * k + 6) + 1 = 19 * (19 * k * k + 12 * k + 1) + 18;
theorem z19_neg1_nsq_7 (k: R) |- (19 * k + 7) * (19 * k + 7) + 1 = 19 * (19 * k * k + 14 * k + 2) + 12;
theorem z19_neg1_nsq_8 (k: R) |- (19 * k + 8) * (19 * k + 8) + 1 = 19 * (19 * k * k + 16 * k + 3) + 8;
theorem z19_neg1_nsq_9 (k: R) |- (19 * k + 9) * (19 * k + 9) + 1 = 19 * (19 * k * k + 18 * k + 4) + 6;
