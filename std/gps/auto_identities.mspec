spec std.gps.auto_identities;
import "std/gps/chamber.mspec";

// Auto-proved Nat semiring & GPS identities via 1-line `nat_ring;` (ZERO custom axioms!)
theorem auto_gnomon_id      (s: Nat) |- s^2 + gnomon(s) = (s + 1)^2;
theorem auto_gnomon_step    (s: Nat) |- gnomon(s + 1) = gnomon(s) + 2;
theorem auto_pronic_step    (s: Nat) |- pronic(s + 1) = pronic(s) + 2 * (s + 1);
theorem auto_triple_chamber (s: Nat) |- s^2 + gnomon(s) + gnomon(s + 1) + gnomon(s + 2) = (s + 3)^2;
theorem auto_gnomon_sq      (s: Nat) |- gnomon(s)^2 = 4 * pronic(s) + 1;
theorem auto_tri_sum        (n: Nat) |- tri_double(n) + 2 * (n + 1) = tri_double(n + 1);
