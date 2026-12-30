spec examples.visual_proof_lemmas;
import "std/algebra/ring.mspec";

theorem det2_shear(a: R, b: R, c: R, d: R, k: R) |- a * (d + k * b) - b * (c + k * a) = a * d - b * c;
theorem z11_neg1_nsq_6(k: R) |- (11 * k + 6) * (11 * k + 6) + 1 = 11 * (11 * k * k + 12 * k + 3) + 4;
theorem z11_neg1_nsq_7(k: R) |- (11 * k + 7) * (11 * k + 7) + 1 = 11 * (11 * k * k + 14 * k + 4) + 6;
theorem z11_neg1_nsq_8(k: R) |- (11 * k + 8) * (11 * k + 8) + 1 = 11 * (11 * k * k + 16 * k + 5) + 10;
theorem z11_neg1_nsq_9(k: R) |- (11 * k + 9) * (11 * k + 9) + 1 = 11 * (11 * k * k + 18 * k + 7) + 5;
theorem z11_neg1_nsq_10(k: R) |- (11 * k + 10) * (11 * k + 10) + 1 = 11 * (11 * k * k + 20 * k + 9) + 2;
