# Human-Readable Proof Walkthroughs (2026 Showcases)

Every theorem below pairs a **textbook mathematical walkthrough** with a **canonical binary `.mpb` proof certificate** verified identically across `libmathv-c` (C11), `libmathv-rs` (Rust), and the 52 KB zero-import WebAssembly kernel (`libmathv.wasm`) on the [live browser verifier](https://rathodudayy.github.io/mathlang/).

> **Trust-wall note:** These Markdown walkthroughs are the human-readable presentation layer. The frozen 17-opcode Layer 0 verifier checks only the canonical binary `MSP1` + `MPB1` bytes, never prose or LaTeX. Zero new axioms were added for either showcase: every proof below runs strictly over `std/algebra/ring.mspec`.

---

## 1. Alpoge-Fable Jacobian Conjecture Counterexample (dim >= 3, July 2026)

Source modules: [jacobian_2026.mspec](../examples/jacobian_2026.mspec), [jacobian_2026.math](../examples/jacobian_2026.math), [jacobian_2026_rat.math](../examples/jacobian_2026_rat.math), [jacobian_2026.mnb](../examples/notebooks/jacobian_2026.mnb).

> **Honest scope:** MathLang formally proves (a) the full un-abbreviated $3 \times 3$ determinant of the explicit partial-derivative matrix $J_{ij}$ equals $-2$ over any commutative ring, and (b) the 3-to-1 collision under $2h = 1$. Verifying that $J_{ij} = \partial F_i / \partial x_j$ matches $F_1, F_2, F_3$ is done by inspection, because symbolic differentiation is not yet part of `std/`.

### 1.1 The Polynomial Map $F = (F_1, F_2, F_3)$

Over any commutative ring $R$, let $t = xy$, $u = 1 + xy$, and $s = x^2 z$:

$$F_1(x, y, z) = (1 + xy)^3 z + y^2(1 + xy)(4 + 3xy)$$

$$F_2(x, y, z) = y + 3x(1 + xy)^2 z + 3xy^2(4 + 3xy)$$

$$F_3(x, y, z) = 2x - 3x^2 y - x^3 z$$

Its explicit partial-derivative matrix $J_{ij} = \partial F_i / \partial x_j$ is:

$$J_{11} = 3y(1 + xy)^2 z + y^3(7 + 6xy), \quad J_{12} = 3x(1 + xy)^2 z + y(8 + 21xy + 12x^2 y^2), \quad J_{13} = (1 + xy)^3$$

$$J_{21} = 3(1 + xy)(1 + 3xy) z + 6y^2(2 + 3xy), \quad J_{22} = 1 + 6x^2(1 + xy) z + 24xy + 27x^2 y^2, \quad J_{23} = 3x(1 + xy)^2$$

$$J_{31} = 2 - 6xy - 3x^2 z, \quad J_{32} = -3x^2, \quad J_{33} = -x^3$$

### 1.2 Why $\det J(F) = -2$ Identically

Expanding a degree-14 3-variable determinant in one shot blows up proof size. Instead, MathLang splits the proof into 5 small ring lemmas that factor through the invariants $t = xy$, $u = 1 + t$, and $s = x^2 z$:

1. **Row-3 cofactor expansion (`det_row3_cofactor`, `thm=917a5829addf`):** For any $3 \times 3$ matrix over a commutative ring,

   $$\det J = J_{31} M_{31} - J_{32} M_{32} + J_{33} M_{33}$$

   where $M_{31} = J_{12} J_{23} - J_{13} J_{22}$, $M_{32} = J_{11} J_{23} - J_{13} J_{21}$, and $M_{33} = J_{11} J_{22} - J_{12} J_{21}$.

2. **First cofactor (`m31_ts`, `thm=54ccd5ffec5c`):** Substitute $t = xy$, $u = 1 + t$, $s = x^2 z$:

   $$M_{31} = u^2 \bigl(3su^2 - 1 - t + 12t^2 + 9t^3\bigr)$$

3. **Second cofactor term (`neg_j32_m32_ts`, `thm=b6e0f73b2d8d`):** Multiply $M_{32}$ by $-J_{32} = 3x^2$:

   $$-J_{32} M_{32} = -9u^2 \bigl(su^2 + t^2(4 + 3t)\bigr)$$

4. **Third cofactor term (`j33_m33_ts`, `thm=b2bb184547a6`):** Push $x^3$ from $J_{33} = -x^3$ across both products using entry lemmas `j11_ts`, `j22_ts`, `j12_ts`, `j21_ts`:

   $$J_{33} M_{33} = -\bigl(3tu^2 s + t^3(7 + 6t)\bigr)(1 + 6su + 24t + 27t^2) + \bigl(3su^2 + t(8 + 21t + 12t^2)\bigr)\bigl(3su(1 + 3t) + 6t^2(2 + 3t)\bigr)$$

5. **Two-variable collapse (`collapse_ts`, `thm=85af46898266`):** Combining all three terms reduces the entire expression to a 2-variable polynomial in $(t, s)$ where every coefficient of $s^2$, $s^1$, and positive powers of $t$ cancels to $0$, leaving $-2$. With hash-consed DAG sharing (`STORE_EXPR` / `LOAD_EXPR`), the `16,524,041 B` raw certificate compresses to **`288,172 B` (-98.3%)** and verifies inside the 52 KB WASM kernel.

6. **Composition (`jacobian_det_eq_neg2`, `thm=feb1b56c12e4`):** Chains steps 1-5 directly onto the un-abbreviated $3 \times 3$ determinant in `2,240 B` (`95.6%` saved vs. `50,505 B` raw).

### 1.3 Why $F$ Is Not Injective (3-to-1 Collision When $2h = 1$)

Over any commutative ring containing $h$ with $2h = 1$ (such as $\mathbb{Z}[1/2]$, $\mathbb{Q}$, $\mathbb{R}$, or $\mathbb{C}$), the three distinct points

$$p_1 = (0, 0, -h^2), \qquad p_2 = (1, -3h, 13h), \qquad p_3 = (-1, 3h, 13h)$$

all map to $(-h^2, 0, 0)$:

- At $p_1$ (unconditional, `eval_p1_f1..f3`): $F_1(p_1) = -h^2$, $F_2(p_1) = 0$, $F_3(p_1) = 0$.
- At $p_2$ (`collision_p2_f1..f3`): every discrepancy factors through $(1 - 2h)$ or $(2h - 1)$:
  - $F_1(p_2) + h^2 = h(13 - 54h + 54h^2)(1 - 2h) = 0$
  - $F_2(p_2) = 18h(2 - 3h)(1 - 2h) = 0$
  - $F_3(p_2) = -2(2h - 1) = 0$
- At $p_3$ (`collision_p3_f1..f3`): symmetric $(1 - 2h)$ / $(2h - 1)$ factorizations give $F(p_3) = (-h^2, 0, 0)$.

At $h = 1/2$ in exact `BigRat` ([jacobian_2026_rat.math](../examples/jacobian_2026_rat.math)): $p_1 = (0, 0, -1/4)$, $p_2 = (1, -3/2, 13/2)$, $p_3 = (-1, 3/2, 13/2)$ all map to $(-1/4, 0, 0)$.

### 1.4 Verified Certificate Index (Jacobian 2026)

| Theorem | `theorem_hash` (prefix) | Direct / Trans Axioms | MPB Bytes (Raw, Saved) | Gas |
| --- | --- | --- | --- | --- |
| `det_row3_cofactor` | `917a5829addf` | `16 / 16` | `3,879` (`13,613`, `-71.5%`) | `13,252` |
| `m31_ts` | `54ccd5ffec5c` | `23 / 23` | `99,863` (`2,507,092`, `-96%`) | `231,165` |
| `neg_j32_m32_ts` | `b6e0f73b2d8d` | `24 / 24` | `112,038` (`2,102,410`, `-94.7%`) | `255,532` |
| `j33_m33_ts` | `b2bb184547a6` | `7 / 20` | `1,532` (`22,491`, `-93.2%`) | `8,720` |
| `collapse_ts` | `85af46898266` | `24 / 24` | `288,172` (`16,524,041`, `-98.3%`) | `693,689` |
| `jacobian_det_eq_neg2` | `feb1b56c12e4` | `6 / 26` | `2,240` (`50,505`, `-95.6%`) | `11,503` |
| `eval_p1_f1` | `d22d51557995` | `14 / 14` | `3,417` (`9,763`, `-65%`) | `13,164` |
| `eval_p1_f2` | `ee016229e979` | `15 / 15` | `3,664` (`11,827`, `-69%`) | `13,708` |
| `eval_p1_f3` | `59b83838fe30` | `16 / 16` | `3,069` (`8,687`, `-64.7%`) | `11,783` |
| `collision_p2_f1` | `0afcd646ce90` | `22 / 25` | `4,359` (`63,539`, `-93.1%`) | `13,462` |
| `collision_p2_f2` | `94bfdc6e807d` | `20 / 25` | `4,653` (`43,525`, `-89.3%`) | `14,347` |
| `collision_p2_f3` | `b6eb7ecee997` | `15 / 26` | `1,516` (`3,203`, `-52.7%`) | `7,278` |
| `collision_p3_f1` | `d7a948211413` | `22 / 25` | `4,342` (`63,527`, `-93.2%`) | `13,454` |
| `collision_p3_f2` | `86fbc2d66744` | `20 / 25` | `4,782` (`44,593`, `-89.3%`) | `14,648` |
| `collision_p3_f3` | `e9537e388878` | `15 / 25` | `1,488` (`3,009`, `-50.5%`) | `7,221` |

---

## 2. Brocard-Ramanujan / Erdos #398 Finite Range & Modular Sieve (Dec 16, 2026)

Source modules: [brocard_ramanujan_2026.mspec](../examples/brocard_ramanujan_2026.mspec), [brocard_ramanujan_2026.math](../examples/brocard_ramanujan_2026.math), [brocard_ramanujan_2026.mnb](../examples/notebooks/brocard_ramanujan_2026.mnb). Reference: Florent Tariolle (`arXiv:2612.26449`).

> **Honest scope:** This showcase formally verifies Ramanujan's three solutions ($n = 4, 5, 7$), small exclusions ($n = 0, 1, 2, 3, 6$), stepwise modular witnesses $n! + 1 + a^2 = p k$ ($p \equiv 3 \pmod 4$) for $n = 2$ and $n = 8..15$, and universal ring quadratic-residue obstructions for $\mathbb{Z}_4, \mathbb{Z}_7, \mathbb{Z}_{11}, \mathbb{Z}_{19}$. The large-$n$ asymptotic bound ($n \ge 10^6$, using a degree-6 cyclic spectral height inequality) lives in Tariolle's Lean 4 proof and is **not** claimed to be proved here.

### 2.1 Ramanujan's Three Solutions ($n = 4, 5, 7$)

- $n = 4$ (`brocard_sol_4`, `thm=5049a0e6a1ec`): $4! + 1 = 24 + 1 = 25 = 5^2$.
- $n = 5$ (`brocard_sol_5`, `thm=a5203d95790f`): $5! + 1 = 120 + 1 = 121 = 11^2$.
- $n = 7$ (`brocard_sol_7`, `thm=f0b0530497d4`, `1,057 B`): factored cleanly using base-10 steps so no monolithic expansion of $5041$ is needed:

```math
\begin{aligned}
7! + 1
  &= 10 \cdot (10 \cdot 50 + 4) + 1 && \text{(step 1)} \\
  &= 10 \cdot (10 \cdot 7^2 + (7 \cdot 1 + 1 \cdot 7)) + 1 && \text{(step 2)} \\
  &= 10 \cdot (10 \cdot 7^2 + (7 \cdot 1 + 1 \cdot 7)) + 1 \cdot 1 && \text{(step 3)} \\
  &= (10 \cdot 7 + 1)(10 \cdot 7 + 1) && \text{(step 4)} \\
  &= 71^2 && \text{(step 5)}
\end{aligned}
```

Step lemmas: (1) `fact_7_eq`, (2) `ten_50_plus_4`, (3) `r_mul_one`, (4) `scale10_step`, (5) `ten_7_plus_1`.

### 2.2 Small Exclusions ($n = 0, 1, 2, 3, 6$)

- $n = 0, 1$: $0! + 1 = 1! + 1 = 2$, strictly between $1^2 = 1$ and $2^2 = 4$ (`brocard_excl_0_low`, `brocard_excl_0_high`).
- $n = 2$: $2! + 1 = 3 \equiv 3 \pmod 4$, impossible since every square is $0$ or $1 \pmod 4$ (`brocard_excl_2_mod4`, `z4_sq_rem_0..3`).
- $n = 3$: $3! + 1 = 7 = 4 \cdot 1 + 3 \equiv 3 \pmod 4$ (`brocard_excl_3_mod4`).
- $n = 6$: $6! + 1 = 721$, strictly between $26^2 = 676$ and $27^2 = 729$ (`brocard_excl_6_low`, `brocard_excl_6_high`), and also $721 = 7 \cdot 103$ (`brocard_excl_6_mod7`).

### 2.3 Why Stepwise Modular Witnesses Rule Out $n! + 1 = m^2$

For any prime $p \equiv 3 \pmod 4$, $-1$ is a quadratic non-residue modulo $p$: there is no integer $x$ with $x^2 + 1 \equiv 0 \pmod p$. If we find an integer $a$ such that

$$n! + 1 + a^2 = p \cdot k,$$

then $n! + 1 \equiv -a^2 \pmod p$. If $n! + 1 = m^2$ held with $p \nmid a$, then $(m a^{-1})^2 + 1 \equiv 0 \pmod p$, contradiction.

To keep every proof step tiny in `RingProver`, MathLang computes $n! \bmod p$ step by step via `mod_step` (`a = p*q1 + r1`, `r1*b = p*q2 + r2` implies `a*b = p*(q1*b + q2) + r2`), then closes with `mod_close` (`r + 1 + a^2 = p*s` implies `f + 1 + a^2 = p*(q + s)`):

| $n$ | Prime $p \equiv 3 \pmod 4$ | $a$ | $n! \bmod p$ | Exact Witness $n! + 1 + a^2 = p \cdot k$ | `theorem_hash` (prefix) | MPB Bytes |
| --- | --- | --- | --- | --- | --- | --- |
| `2` | `7` | `2` | `2` | $2! + 1 + 2^2 = 7 \cdot 1$ | `23a67b64f4bd` | `1,524 B` |
| `8` | `11` | `4` | `5` | $8! + 1 + 4^2 = 11 \cdot 3667$ | `bd6eaf588424` | `274 B` |
| `9` | `11` | `3` | `1` | $9! + 1 + 3^2 = 11 \cdot 32990$ | `ffccefb102f4` | `285 B` |
| `10` | `19` | `3` | `9` | $10! + 1 + 3^2 = 19 \cdot 190990$ | `c3f7dbafc632` | `313 B` |
| `11` | `31` | `15` | `22` | $11! + 1 + 15^2 = 31 \cdot 1287646$ | `792e481f4bc9` | `373 B` |
| `12` | `31` | `13` | `16` | $12! + 1 + 13^2 = 31 \cdot 15451670$ | `7c8738388eb2` | `363 B` |
| `13` | `23` | `2` | `18` | $13! + 1 + 2^2 = 23 \cdot 270740035$ | `94031aaf72fc` | `363 B` |
| `14` | `31` | `1` | `29` | $14! + 1 + 1^2 = 31 \cdot 2812202942$ | `1a51dff47f99` | `420 B` |
| `15` | `43` | `1` | `41` | $15! + 1 + 1^2 = 43 \cdot 30411031814$ | `e15160d809d6` | `488 B` |

*(Each `brocard_mod_n*` theorem has `direct_ax=0`, `direct_deps=3`, and `trans_ax=17`, composing its `mf_p*_k*` remainder chain, `mc_n*_p*` closing check, and `mod_close`.)*

### 2.4 Universal Zero-Axiom Ring Obstructions ($\mathbb{Z}_4, \mathbb{Z}_7, \mathbb{Z}_{11}, \mathbb{Z}_{19}$)

Instead of adding finite Cayley-table axioms required by `decide_finite`, Part C proves the stronger universal ring identities for every $k \in R$ strictly over `std/algebra/ring.mspec` (the four bundles exported to `site/` are representative residue classes, while the full `0..p-1` residue covers are proved across all 173 theorems in `examples/brocard_ramanujan_2026.math`):

- **Mod 4 (`z4_sq_rem_0..3`):** Every residue class gives remainder $0$ or $1$: e.g., $(4k + 3)^2 = 4(4k^2 + 6k + 2) + 1$ (`thm=8aa944262328`, `7,729 B`).
- **Mod 7 (`z7_neg1_nsq_0..3`):** Covering $r = 0..3$ (and $(-r)^2 \equiv r^2$): remainders of $(7k+r)^2 + 1$ are $\lbrace 1, 2, 5, 3 \rbrace$, never $0$.
- **Mod 11 (`z11_neg1_nsq_0..5`):** Remainders are $\lbrace 1, 2, 5, 10, 6, 4 \rbrace$, never $0$.
- **Mod 19 (`z19_neg1_nsq_0..9`):** Remainders are $\lbrace 1, 2, 5, 10, 17, 7, 18, 12, 8, 6 \rbrace$, never $0$.

### 2.5 Empirical Notebook Scan (`NOT A FORMAL PROOF`)

In [brocard_ramanujan_2026.mnb](../examples/notebooks/brocard_ramanujan_2026.mnb), exact arbitrary-precision `Int` executable cells check:

- `n in 0..60`: `is_brocard(n)` holds exclusively for `{4, 5, 7}` (`EMPIRICAL PASS test#1 (61/61 - NOT A FORMAL PROOF)`).
- `n in 8..60`: every `n` has a prime witness $p \equiv 3 \pmod 4$ with $p \le 83$ and $0 < a < p$ satisfying $(n! + 1 + a^2) \bmod p = 0$ (`EMPIRICAL PASS test#2 (53/53 - NOT A FORMAL PROOF)`).

*(These empirical checks are strictly separated from the 4 formal `prove` cells in the same notebook, which compile to dual-verified `.mpb` certificates.)*

---

## 3. `zf_157` Core Arithmetization Primitives (Dec 12, 2026)

Source modules: [zf_157_core.mspec](../examples/zf_157_core.mspec), [zf_157_core.math](../examples/zf_157_core.math), [zf_157_core.mnb](../examples/notebooks/zf_157_core.mnb). Inspiration: Alex Gu / `google-deepmind/cryptids`.

> **Honest scope:** This module formally verifies core arithmetization building blocks (doubled Cantor pairing, diagonal wrap/step/swap symmetry, existential evenness witnesses, mod-4 syntax tag bases, universal non-zero separation via Peano `succ_ne_zero`, same-tag stripping via `succ_inj`, offset reductions, and minimal Hilbert/propositional tautologies) strictly over `std/core/nat.mspec` and `std/core/logic.mspec` with **zero new axioms**. The full 157-state Turing machine simulation and `BB(157)` unprovability theorem live in `google-deepmind/cryptids` (Lean 4) and are **not** claimed to be proved here.

### 3.1 Doubled Cantor Pairing $D(x, y)$

$$D(x, y) = (x + y)(x + y + 1) + 2y$$

- `cantor_base_zero` (`thm=df80d7d10ba3`, `585 B`): $D(0, 0) = 0$.
- `cantor_diag_step` (`thm=c97f7dd9eda4`, `8,009 B`): $D(x, y + 1) = D(x + 1, y) + 2$.
- `cantor_diag_wrap` (`thm=044b3caf066b`, `2,871 B`): $D(y + 1, 0) = D(0, y) + 2$.
- `cantor_swap_diff` (`thm=fb83039cfe07`, `4,488 B`): $D(x, y) + 2x = D(y, x) + 2y$.
- `cantor_even_ex_even` (`thm=0aaa5bd0d021`, `671 B`): on even-sum diagonals $x + y = 2q$, $\exists k,\; (2q)(2q + 1) + 2y = 2k$ via `ex_intro`.
- `cantor_even_ex_odd` (`thm=49dbb6bdd37c`, `685 B`): on odd-sum diagonals $x + y = 2q + 1$, $\exists k,\; (2q + 1)(2q + 2) + 2y = 2k$ via `ex_intro`.

### 3.2 Mod-4 Syntax Tags & Peano Separation

Encoding formulas with `succ`-wrapped offsets lets Peano's `succ_ne_zero` and `succ_inj` apply directly with zero new axioms (while `tag_mem_eq_add`, `tag_neg_eq_add`, and `tag_imp_eq_add` prove exact equality to $4D + 1$, $4a + 2$, and $4D + 3$). Note the factor of 2 relative to the standard Cantor pair $C(x, y)$: since $D(x, y) = 2 \cdot C(x, y)$, `zf_157`'s $4C + r$ equals $2D + r$. This module uses $4D + r$ directly as a division-free mod-4 carrier (the same tag-separation proofs hold for any Peano natural payload $k$, including $C$ once $D = 2C$ is witnessed via `cantor_even_ex_even` / `cantor_even_ex_odd`):

- `tag_eq(a, b) = 4 * D(a, b)` (`tag_eq(0, 0) = 0`)
- `tag_mem(a, b) = S(4 * D(a, b))` (`tag_mem(0, 0) = 1`, `tag_mem(a, b) != 0` universally in `152 B`)
- `tag_neg(a) = S(S(4 * a))` (`tag_neg(0) = 2`, `tag_neg(a) != 0` universally in `148 B`)
- `tag_imp(a, b) = S(S(S(4 * D(a, b))))` (`tag_imp(0, 0) = 3` and `!= 0`, `imp_base_zero` in `219 B`)
- Same-tag stripping (`tag_mem_strip`, `tag_neg_strip`, `tag_imp_strip`) recovers `4 * D(a, b) = 4 * D(c, d)` or `4 * a = 4 * b` via `succ_inj`.
- Offset reductions (`z4_offset_12_reduce`, `z4_offset_13_reduce`, `z4_offset_23_reduce`) peel shared `succ` layers via `succ_inj`.

### 3.3 Minimal Hilbert Tautologies & Hash Convergence

Proving `zf_imp_self` (`p -> p`) and `zf_imp_trans` inline from `ax_k`, `ax_s`, and `ax_mp` yields the **exact same SHA-256 `theorem_hash`** as `std.core.logic` (`f8f31b4ca74a` and `f5f4d3707c2f`), demonstrating cross-module structural hash convergence across independent specs.

### 3.4 Empirical Notebook Scan (`NOT A FORMAL PROOF`)

In [zf_157_core.mnb](../examples/notebooks/zf_157_core.mnb), exact `Int` checks verify evenness, swap symmetry, mod-4 tag round-tripping, and diagonal stepping across finite ranges (`13/13`, `13/13`, `21/21` `EMPIRICAL PASS - NOT A FORMAL PROOF`), cleanly separated from 4 dual-verified `prove` cells (`cantor_diag_step_nb`, `cantor_diag_wrap_nb`, `cantor_swap_diff_nb`, `tag_step_wrap_nb`, each matching its module `theorem_hash` identically).
