spec examples.readable_spines;
import "std/algebra/ring.mspec";

// Four flagship textbook-chunked proofs authored directly in MathLang with
// compiler-extracted Proof Spines and hash-invariant @idea prose.
// Zero new axioms: every theorem depends strictly on std/algebra/ring.mspec.

@idea("Gnomon square identity: adding the L-shaped odd band 2s + 1 to an s x s square yields the (s + 1) x (s + 1) square.")
theorem gnomon_identity_spine (s: R) |- s * s + (2 * s + 1) = (s + 1) * (s + 1);

@idea("2x2 determinant shear invariance: adding k times one column to the other leaves ad - bc unchanged over any commutative ring.")
theorem det2_shear_spine (a: R) (b: R) (c: R) (d: R) (k: R)
    |- a * (d + k * b) - b * (c + k * a) = a * d - b * c;

@idea("Brahmagupta-Fibonacci identity: the product of two sums of squares is itself a sum of two squares.")
theorem brahmagupta_spine (a: R) (b: R) (c: R) (d: R)
    |- (a * a + b * b) * (c * c + d * d)
       = (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c);

@idea("Sophie Germain identity: a^4 + 4b^4 factors non-trivially over any commutative ring by completing the square and splitting a difference of squares.")
theorem sophie_germain_spine (a: R) (b: R)
    |- a ^ 4 + 4 * b ^ 4
       = (a ^ 2 + 2 * b ^ 2 + 2 * a * b) * (a ^ 2 + 2 * b ^ 2 - 2 * a * b);
