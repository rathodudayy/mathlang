spec std.math.number_theory;
import "std/core/nat.mspec";

// Textbook number-theory definitions (zero new axioms!)
def divides(a: Nat, b: Nat) : Prop dummy (k: Nat) := exists k: Nat, b = a * k
    @latex("{0} \\mid {1}")
    @kbd(tab="Math", label="a|b", template="{#0} \\mid {#1}");

def sq(n: Nat) : Nat := n * n
    @latex("{0}^{2}")
    @kbd(tab="Math", label="x2", template="#@^{2}");

def pronic(s: Nat) : Nat := s * (s + 1)
    @latex("\\mathrm{pronic}({0})")
    @kbd(tab="GPS", label="pronic", template="\\mathrm{pronic}({#0})");

def tri_double(n: Nat) : Nat := n * (n + 1)
    @latex("2 T_{0}")
    @kbd(tab="Math", label="2T_n", template="2 T_{#0}");

def even(n: Nat) : Prop := divides(2, n)
    @latex("\\mathrm{even}({0})");

def odd(n: Nat) : Prop dummy (k: Nat) := exists k: Nat, n = 2 * k + 1
    @latex("\\mathrm{odd}({0})");

infix 30 "|" => divides;

// Proved theorems (transitive closure strictly within std/core axioms!)
theorem div_refl         (a: Nat) |- a | a;
theorem div_mul_right    (a: Nat) (b: Nat) |- a | (a * b);
theorem div_mul_left     (a: Nat) (b: Nat) |- b | (a * b);
theorem div_trans        (a: Nat) (b: Nat) (c: Nat) (k1: Nat) (k2: Nat)
    [h1: b = a * k1] [h2: c = b * k2] |- a | c;
theorem div_add          (a: Nat) (b: Nat) (c: Nat) (k1: Nat) (k2: Nat)
    [h1: b = a * k1] [h2: c = a * k2] |- a | (b + c);
theorem pronic_eq_sq_add (s: Nat) |- pronic(s) = s^2 + s;
theorem tri_step         (n: Nat) |- tri_double(n) + 2 * (n + 1) = (n + 1) * (n + 2);
