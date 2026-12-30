spec std.gps.chamber_demo;

sort Prop : provable strict;
sort Nat;

term zero : Nat @latex("0");
term succ(n: Nat) : Nat @latex("S({0})");
term add(a: Nat, b: Nat) : Nat @latex("{0} + {1}");
term mul(a: Nat, b: Nat) : Nat @latex("{0} \\cdot {1}");
term pow(a: Nat, b: Nat) : Nat @latex("{0}^{{{1}}}")
    @kbd(tab="Math", label="x^y", template="#@^{#?}");
term eq(a: Nat, b: Nat) : Prop @latex("{0} = {1}");
term pair(a: Nat, b: Nat) : Nat @latex("[{0}, {1}]");
term exists_nat({x}: Nat, p: Prop {x}) : Prop @latex("\\exists {0},\\; {1}")
    @kbd(tab="Logic", label="E", template="\\exists {#0}, {#1}");
term forall_nat({x}: Nat, p: Prop {x}) : Prop @latex("\\forall {0},\\; {1}")
    @kbd(tab="Logic", label="A", template="\\forall {#0}, {#1}");

infix  20 "="  => eq;
infixl 50 "+"  => add;
infixl 60 "*"  => mul;
infixr 70 "^"  => pow;
circumfix "[" "]" sep "," => pair;
binder 10 forall => forall_nat;
binder 10 exists => exists_nat;

def sq(n: Nat) : Nat := n * n
    @latex("{0}^{2}")
    @kbd(tab="GPS", label="x2", template="#@^{2}");

def gnomon(s: Nat) : Nat := 2 * s + 1
    @latex("\\mathrm{gnomon}({0})")
    @kbd(tab="GPS", label="gnomon", template="\\mathrm{gnomon}({#0})");

def chamber(s: Nat) : Nat := [s^2, (s + 1)^2]
    @latex("\\left[{0}^{2},\\, ({0}+1)^{2}\\right]")
    @kbd(tab="GPS", label="C_s", template="\\left[{#0}^{2}, ({#0}+1)^{2}\\right]");

def divides(a: Nat, b: Nat) : Prop dummy (k: Nat) := exists k: Nat, b = a * k
    @latex("{0} \\mid {1}")
    @kbd(tab="GPS", label="a|b", template="{#0} \\mid {#1}");

theorem sq_def ({s}: Nat) |- forall s: Nat, sq(s) = s * s;
theorem gnomon_diff ({s}: Nat) |- forall s: Nat, s^2 + gnomon(s) = (s + 1)^2;
