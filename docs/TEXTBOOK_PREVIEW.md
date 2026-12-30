# MathLang Textbook Preview

This page shows how MathLang definitions and verified proofs read as standard mathematical notation (matching what **MathLang Studio** displays via native MathML Core and what `math export --latex` emits for papers).

Every theorem below is machine-checked into canonical `.mpb` bytecode and independently verified with `C11: ACCEPT | Rust: ACCEPT` (zero `sorry`, zero Layer 0 domain shortcuts).

---

## 1. Geometric Prime Square (`std/gps/chamber`)

**Definitions** (no custom GPS axioms):

$$\mathrm{gnomon}(s) := 2s + 1, \qquad \mathrm{pronic}(s) := s(s + 1), \qquad \mathrm{chamber}(s) := \left[s^2,\; (s+1)^2\right]$$

$$\text{lower\_half\_width}(s) := s, \qquad \text{upper\_half\_width}(s) := s + 1$$

**Theorem (`gnomon_identity`):** For every natural number $s$,

$$s^2 + \mathrm{gnomon}(s) = (s + 1)^2$$

**Proof (step-by-step `calc` from `std/gps/chamber.math`, verified in 922 bytes):**

$$\begin{aligned}
s^2 + \mathrm{gnomon}(s)
  &= s^2 + (2s + 1) && \text{(definition of gnomon)} \\
  &= s \cdot s + (2s + 1) && \text{(} s^2 = s \cdot s \text{)} \\
  &= s \cdot s + ((s + s) + 1) && \text{(} 2s = s + s \text{)} \\
  &= (s \cdot s + (s + s)) + 1 && \text{(associativity of } + \text{)} \\
  &= ((s \cdot s + s) + s) + 1 && \text{(associativity of } + \text{)} \\
  &= (s \cdot s + s) + (s + 1) && \text{(associativity of } + \text{)} \\
  &= (s \cdot s + s \cdot 1) + (s + 1) && \text{(} s = s \cdot 1 \text{)} \\
  &= s(s + 1) + (s + 1) && \text{(left distributivity)} \\
  &= s(s + 1) + 1 \cdot (s + 1) && \text{(} s + 1 = 1 \cdot (s + 1) \text{)} \\
  &= (s + 1)(s + 1) && \text{(right distributivity)} \\
  &= (s + 1)^2 && \text{(} (s + 1)^2 = (s + 1)(s + 1) \text{)}
\end{aligned}$$

**Additional verified GPS theorems (0 custom GPS axioms):**

$$\mathrm{pronic}(s) + (s + 1) = (s + 1)^2 \qquad (\texttt{pronic\_chamber\_split})$$

$$s \mid \mathrm{pronic}(s) \qquad (\texttt{pronic\_div\_left}), \qquad (s + 1) \mid \mathrm{pronic}(s) \qquad (\texttt{pronic\_div\_right})$$

$$\mathrm{gnomon}(s + 1) = \mathrm{gnomon}(s) + 2 \qquad (\texttt{gnomon\_step})$$

$$\mathrm{pronic}(s + 1) = \mathrm{pronic}(s) + 2(s + 1) \qquad (\texttt{pronic\_step})$$

$$s^2 + \mathrm{gnomon}(s) + \mathrm{gnomon}(s + 1) = (s + 2)^2 \qquad (\texttt{double\_chamber\_span})$$

---

## 2. Number Theory (`std/math/number_theory`)

**Definitions:**

$$a \mid b \;:\iff\; \exists k,\; b = a \cdot k, \qquad \mathrm{sq}(n) := n \cdot n, \qquad T_2(n) := n(n + 1)$$

**Verified theorems (`std/core` axioms only):**

- **Reflexivity:** $a \mid a$
- **Multiples:** $a \mid a b$ and $b \mid a b$
- **Transitivity:** if $a \mid b$ and $b \mid c$, then $a \mid c$
- **Linearity:** if $a \mid b$ and $a \mid c$, then $a \mid (b + c)$
- **Pronic form:** $\mathrm{pronic}(s) = s^2 + s$
- **Triangular step:** $2 T(n) + 2(n + 1) = (n + 1)(n + 2)$

---

## 3. Commutative Ring Identities (`std/algebra/ring` & `std/algebra/identities`)

Manual `calc` proofs (`std/algebra/ring`):

$$(a + b)(a - b) = a^2 - b^2$$

$$(a + b)^2 = a^2 + 2ab + b^2, \qquad (a - b)^2 = a^2 - 2ab + b^2$$

$$(a + b)(a^2 - ab + b^2) = a^3 + b^3$$

$$(a^2 + b^2)(c^2 + d^2) = (ac - bd)^2 + (ad + bc)^2 \qquad (\text{Brahmagupta-Fibonacci})$$

$$(m^2 + n^2)^2 = (m^2 - n^2)^2 + (2mn)^2 \qquad (\text{Euclid Pythagorean})$$

Selected 1-line `by { ring; }` identities (`std/algebra/identities`, 54 verified total):

$$a^4 + 4b^4 = (a^2 + 2b^2 + 2ab)(a^2 + 2b^2 - 2ab) \qquad (\text{Sophie Germain})$$

$$(a - b)(a^4 + a^3 b + a^2 b^2 + a b^3 + b^4) = a^5 - b^5$$

$$(a^2 + b^2 + c^2)(x^2 + y^2 + z^2) - (ax + by + cz)^2 = (ay - bx)^2 + (bz - cy)^2 + (cx - az)^2$$

*(The 6-variable degree-4 identity above compiles to **`17,154 B`** of `.mpb` bytecode, down from `38,074 B` in `v0.2.0` and `99,768 B` raw, and verifies in milliseconds inside the 52 KB browser WASM kernel.)*

$$a^3 + b^3 + c^3 - 3abc = (a + b + c)(a^2 + b^2 + c^2 - ab - bc - ac)$$

$$a(a + 1)(a + 2)(a + 3) + 1 = (a^2 + 3a + 1)^2$$

---

## 4. Abstract Algebra & Equational Implication Grid (`std/algebra/structures`, `std/algebra/equational`)

- **Monoid** (0 inverse axioms used): if $u \cdot e = e$, then $u = e$ (`monoid_id_unique`).
- **Group:** left cancellation ($a b = a c \implies b = c$), right cancellation ($b a = c a \implies b = c$), unique inverses, double inverse $(a^{-1})^{-1} = a$, and socks-and-shoes $(a b)^{-1} = b^{-1} a^{-1}$.
- **Equational Implication Mini-Grid:** each theorem's exact axiom footprint is audited automatically from its `VerifyReceipt` (e.g. `eq_const_implies_assoc` reports zero `law_assoc` / `law_comm` axioms, while `eq_medial_from_comm_assoc` reports both).

---

## 5. Try It Live (Browser or Local Studio)

- **Zero install:** Open [https://rathodudayy.github.io/mathlang/](https://rathodudayy.github.io/mathlang/) to inspect and verify 28 preloaded certificates offline in your browser.
- **Local Studio:**

```powershell
.\math.exe studio
```

Open `http://127.0.0.1:8765` to browse all 30 auto-discovered modules rendered in native MathML Core, enter formulas with the clickable keyboard, edit `.mnb` notebooks, run scripts, and click **Verify in Browser (WASM)**.
