spec std.gps.chamber;
import "std/math/number_theory.mspec";

// Geometric Prime Square (GPS) definitions — ZERO custom GPS axioms!
def gnomon(s: Nat) : Nat := 2 * s + 1
    @latex("\\mathrm{gnomon}({0})")
    @kbd(tab="GPS", label="W(S)", template="\\mathrm{gnomon}({#0})");

def chamber(s: Nat) : Interval := [s^2, (s + 1)^2]
    @latex("\\left[{0}^{2},\\, ({0}+1)^{2}\\right]")
    @kbd(tab="GPS", label="C_S", template="\\left[{#0}^{2}, ({#0}+1)^{2}\\right]");

def lower_half_width(s: Nat) : Nat := s
    @latex("W_{-}({0})")
    @kbd(tab="GPS", label="W-", template="W_{-}({#0})");

def upper_half_width(s: Nat) : Nat := s + 1
    @latex("W_{+}({0})")
    @kbd(tab="GPS", label="W+", template="W_{+}({#0})");

// Core machine-verified GPS chamber theorems (std/core axioms only!)
theorem gnomon_identity      (s: Nat) |- s^2 + gnomon(s) = (s + 1)^2;
theorem pronic_chamber_split (s: Nat) |- pronic(s) + (s + 1) = (s + 1)^2;
theorem pronic_div_left      (s: Nat) |- s | pronic(s);
theorem pronic_div_right     (s: Nat) |- (s + 1) | pronic(s);
theorem gnomon_step          (s: Nat) |- gnomon(s + 1) = gnomon(s) + 2;
theorem pronic_step          (s: Nat) |- pronic(s + 1) = pronic(s) + 2 * (s + 1);
theorem double_chamber_span  (s: Nat) |- s^2 + gnomon(s) + gnomon(s + 1) = (s + 2)^2;
