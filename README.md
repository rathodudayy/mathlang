# MathLang `v0.4.0-dev`

**Try it right now (no install):** [Open the live browser WASM verifier &amp; Math Lab](https://rathodudayy.github.io/mathlang/) to explore **90 preloaded proof certificates**, inspect [receipt-backed Visual Proofs](https://rathodudayy.github.io/mathlang/#visuals), or compile &amp; verify new Peano proofs live in your browser using a **52 KB zero-import WebAssembly kernel**.

**MathLang** is a standalone programming language and formal proof verifier built from scratch (zero Lean or Mathlib dependency). You can write everyday exact-arithmetic programs, explore ideas in math-first notebooks (`.mnb`), write readable symbolic proofs (`.mspec` / `.math`), and compile proofs to tiny canonical `.mpb` certificates checked identically by **two independent verifiers**:

- **`libmathv-c`:** pure C11, zero `malloc`, zero file I/O, caller-supplied arena.
- **`libmathv-rs`:** independent Rust `no_std`-core twin compiled to native `mathv-rs` and a **52 KB zero-import WASM binary** (`studio/wasm/libmathv.wasm` and `site/wasm/libmathv.wasm`).

> **Scope in one sentence:** MathLang's trusted core is a tiny **17-opcode** MM0-inspired verifier (`0x01`-`0x11`, zero domain-specific rules). It is **not** a dependent-type or HoTT proof assistant like Lean 4 or Agda; it optimizes for a small auditable core, canonical SHA-256 hashing, deterministic gas metering, and fast dual-kernel verification.
>
> **CI & Releases:** Both `ubuntu-latest` and `windows-latest` CI pass on `main` (build + all 12 test suites + strict `sentinel.js` `7/7`). Grab the latest packaged Windows zip from [Releases (`v0.3.0`)](https://github.com/rathodudayy/mathlang/releases/tag/v0.3.0), or build `v0.4.0-dev` on Linux/macOS with `./scripts/build.sh`.
>
> **See the math rendered:** Browse [docs/TEXTBOOK_PREVIEW.md](docs/TEXTBOOK_PREVIEW.md) (`std/` libraries), [docs/SHOWCASES_2026.md](docs/SHOWCASES_2026.md) (Jacobian 2026, Brocard-Ramanujan 2026 & `zf_157` core walkthroughs), or run `.\math.exe studio` locally.

---

## What's New on `main` (`v0.4.0-dev`)

- **Layer 0.5 Constitutional Math Roots (`sentinel/constitution.lock.json`):** Deterministic trust-tier classification (`CANONICAL (PEANO)`, `CANONICAL (ZFC)`, `PARAMETRIC (RING)`, `CUSTOM AXIOMS (+K unknown)`) wired into CLI receipts, `sentinel.js --strict` (Check 7 + 2 anti-cheat negative controls), and live Browser WASM Studio badges.
- **Derived Binary Peano (`std/core/nat_bin.{mspec,math}` + `nat_bin;` tactic):** Conservative `bit0`/`bit1` numerals with **0 new axioms**, eliminating the unary `succ(...)` cliff (`12,345 * 67,890 = 838,102,050` in **6,231 B** MPB1 and **1.16 ms** WASM strictly under `CANONICAL (PEANO)`).
- **Interactive Browser Verifier, Visual Proofs &amp; Math Lab (`site/`):** Grouped problem gallery, 3-tab modal Proof Inspector, [receipt-backed SVG Visual Proofs](https://rathodudayy.github.io/mathlang/#visuals) (with live 1-byte tamper detection), and an in-browser Peano proof compiler (`Prove & Verify (WASM)`) with textbook math rendering.

---

## Architecture (3-Layer Projection)

```mermaid
flowchart TD
    subgraph L3["Layer 3 - Presentation & Zero-Install Web Demo (Untrusted)"]
        Studio["MathLang Studio (studio/)\nMathML Core + MathLive + Auto @kbd Tabs"]
        Site["Static WASM Verifier (site/)\n0.28 MB · GitHub Pages Ready"]
        Exports["Exporters (--latex / --mathml / --mathjson)"]
    end

    subgraph L2["Layer 2 - Unified Compiler & Execution (C++20, Untrusted)"]
        Parser["Symbol-First Pratt Parser\n(strips @latex / @mathml / @kbd)"]
        VM["mathvm (.mxb bytecode)\nmath run"]
        CGen["C11 Codegen + mathrt.h\nmath build"]
        Elab["Proof Elaborator + Tactics\ninduction / calc / rw / ring / decide_finite"]
        MM["Metamath Bridge\nmath import-mm (set.mm)"]
        MIR["MathIR v0.1 Lifter\nmath lift-lean / lift-mm"]
        Store[".mathlang/store/\nSHA-256 DAG · Cycle-Free Closure"]
    end

    subgraph L0["Layer 0 - Frozen Dual Verification Kernels (17 Opcodes)"]
        KC["libmathv-c (pure C11)\nZero malloc · Zero I/O"]
        KR["libmathv-rs (Rust no_std)\nNative + 52 KB zero-import WASM"]
        Rcpt["Deterministic VerifyReceipt\n(direct axioms + direct deps + gas + hashes)"]
    end

    Studio <-->|"MathJSON <-> AST"| Parser
    Site --> KR
    Parser --> Exports
    Parser --> VM
    Parser --> CGen
    Parser --> Elab
    Elab -->|"Canonical MSP1 + MPB1"| KC
    Elab -->|"Canonical MSP1 + MPB1"| KR
    MM -->|"Canonical MSP1 + MPB1"| KC
    MM -->|"Canonical MSP1 + MPB1"| KR
    MIR --> Elab
    KC --> Rcpt
    KR --> Rcpt
    Rcpt --> Store
```

Every `.mspec` presentation annotation (`@latex`, `@mathml`, `@kbd`) is **stripped strictly before computing SHA-256 structural hashes** and is never serialized into `.mpb`.

---

## Try It in 60 Seconds

- **Zero install:** Open [https://rathodudayy.github.io/mathlang/](https://rathodudayy.github.io/mathlang/) and click **Verify WASM** on any theorem, magma countermodel, notebook proof, or `set.mm` ZFC proof.
- **Windows:** Download and unzip `mathlang-v0.3.0-windows-x64.zip` from [Releases](https://github.com/rathodudayy/mathlang/releases/tag/v0.3.0) (no MSYS2 needed).
- **Linux / macOS:** Run `./scripts/build.sh` (requires `gcc`, `g++`, Rust `cargo`, and Node.js), then use `./compiler/build/math`.

```powershell
# 1. Check version & run an exact arbitrary-precision program (no overflow!)
.\math.exe --version
.\math.exe run examples/collatz_exact.math

# 2. Verify minimal Peano core (all semiring laws proved by induction)
.\math.exe check std/core/logic.math --spec std/core/logic.mspec
.\math.exe check std/core/nat.math --spec std/core/nat.mspec

# 3. Verify certified finite magma countermodels (5/5 non-implications)
.\math.exe check std/algebra/countermodels.math --spec std/algebra/countermodels.mspec

# 4. Run, check, bundle, and verify a math-first notebook offline
.\math.exe notebook run examples/notebooks/gps_oppermann_exploration.mnb
.\math.exe notebook check examples/notebooks/gps_oppermann_exploration.mnb
.\math.exe notebook bundle examples/notebooks/gps_oppermann_exploration.mnb -o .mathlang/gps_bundle
.\math.exe verify-bundle .mathlang/gps_bundle

# 5. Import & dual-verify 5,340 Metamath set.mm theorems + 61 helpers (5,401 closed proofs)
.\math.exe import-mm examples/imported_mm/set_mm_prefix.mm --out .mathlang/mm_out --limit 6000

# 6. Open MathLang Studio (http://127.0.0.1:8765) or run all 12 test suites
.\math.exe studio
.\math.exe test
```

New here? Start with [docs/QUICKSTART.md](docs/QUICKSTART.md) (5 minutes). Reviewing soundness? Start with [docs/AUDIT.md](docs/AUDIT.md) (30 minutes).

---

## Math-First Notebook Mode (`.mnb`)

Write pure-math formulas, empirical hypothesis checks, and step-by-step formal proofs without memorizing internal lemma names. Every `.mnb` notebook transparently desugars into ordinary `.mspec` + `.math` (`math notebook emit`).

From [examples/notebooks/gps_oppermann_exploration.mnb](examples/notebooks/gps_oppermann_exploration.mnb):

```mathlang
notebook gps_oppermann_exploration;
use std.gps.chamber;

define prime_count(lo, hi) = count p in (lo, hi) where is_prime(p)
test for s in 2..200: prime_count(s^2, s^2 + s) >= 1

prove gnomon_identity_nb (s: Nat): s^2 + gnomon(s) = (s + 1)^2:
  = s^2 + (2 * s + 1) (definition of gnomon)
  = s^2 + 2 * s + 1     (regroup terms)
  = (s + 1)^2           (factor square)
```

In `v0.3.0`, step 2 closes cleanly via `rw <- add_assoc;` and Gate 4's `pf_term_mul` optimization cuts `gnomon_identity_nb` from `5,217 B` / `14,371` gas down to **`1,897 B` / `4,157` gas** (**-63.6%** bytes / **-71.1%** gas), and exported Proof Bundles verify standalone offline via **`math verify-bundle <bundle_dir>`** with strict separation between `EMPIRICAL` test outputs and `DUAL-VERIFIED` formal proofs.

---

## Minimal Peano Foundation (`std/core/nat`, `v0.3.0`)

`std/core/nat.mspec` no longer postulates semiring laws. All `16` congruence and semiring laws (`eq_cong_succ`, `eq_cong_add_l`, `eq_cong_add_r`, `eq_cong_add`, `zero_add`, `succ_add`, `add_assoc`, `add_comm`, `zero_mul`, `succ_mul`, `mul_comm`, `mul_add_left`, `mul_add_right`, `mul_assoc`, `mul_one`, `one_mul`) are now machine-checked theorems proved via the Layer 1 `induction` tactic in [std/core/nat.math](std/core/nat.math). Extensibility primitives (`the_nat`, `rec_nat`, `exists_unique`, `rec_zero`, `rec_succ`, `the_spec`) live cleanly in [std/core/ext.mspec](std/core/ext.mspec).

| Metric | `v0.2.0` (`std/core/nat.mspec`) | `v0.3.0` (`std/core/nat.mspec`) |
| --- | ---: | ---: |
| Total axioms in `nat.mspec` | 24 | **18** (`3` ext axioms moved to `ext.mspec`) |
| Postulated semiring laws | 9 | **0** (all proved by `induction`) |
| Minimal Peano axioms (`succ_ne_zero`, `succ_inj`, `nat_ind_eq`, `+/-/*/^` defs) | 6 | **9** |
| Explicit MM0 `sb_*` / `eq_imp_*` / `eq_cong_mul` / `eq_cong_pow` plumbing | 6 | **9** |
| Theorems proved in `std/core/nat.math` | 4 | **20** |
| `gnomon_identity` raw transitive axiom count | 14 | 23 (7 Peano + 6 FOL/eq + 10 explicit MM0 plumbing) |

Because frozen Layer 0 has no built-in lambda beta-reduction or Deduction Theorem, explicit `sb_*` and `eq_imp_*` axioms appear transparently in `VerifyReceipt` rather than being hidden inside the kernel.

---

## Libraries, Countermodels, Proof Factory & Deep `set.mm` Import

**5,525 dual-verified closed proofs** (`C11: ACCEPT | Rust: ACCEPT`, zero `sorry`): **124 native `std/` theorems** across 10 modules plus **5,340 imported Metamath `set.mm` base theorems + 61 verified specialized helpers (`5,401` closed proofs, `dangling_thrm_imp = 0`, `cycles = 0`, `extra_axioms = 0`)** across propositional logic, predicate calculus, and ZFC sets.

| Domain | Module | Theorems | Highlights |
| --- | --- | ---: | --- |
| **Core** | `std/core/logic` | 3 | Classical FOL (`imp_self`, `imp_trans`, `eq_symm_thm`), `Interval` sort, `sb_nat`/`sb_prop` |
| **Core** | `std/core/nat` | 20 | Minimal Peano (0 postulated semiring laws) + `induction` proofs + `pow_one`/`pow_two`/`two_mul` |
| **Core** | `std/core/ext` | - | Isolated `the_nat` (definite description) and `rec_nat` (primitive recursion) axioms |
| **Algebra** | `std/algebra/structures` | 6 | Monoid (`monoid_id_unique`, 0 inverse axioms) + Group cancellation/inverse laws |
| **Algebra** | `std/algebra/equational` | 5 | Positive magma implication mini-grid (`eq_const_implies_assoc`, `eq_medial_from_comm_assoc`, etc.) |
| **Algebra** | `std/algebra/countermodels` | 5 | Certified finite non-implications via `decide_finite`: `cm_left_id_not_comm`, `cm_comm_not_assoc`, `cm_idemp_not_comm`, `cm_assoc_not_comm`, `cm_comm_not_idemp` |
| **Algebra** | `std/algebra/ring` | 11 | Manual `calc` proofs: `diff_of_squares`, `binomial_sq_add/sub`, `sum_of_cubes`, `brahmagupta_fibonacci`, `euclid_pythagorean` |
| **Algebra (Auto)** | `std/algebra/identities` | 54 | 1-line `by { ring; }` identities (`lagrange_3sq_id`: **`17,154 B`**, **-82.8%** vs `99,768 B` raw; total **`263,974 B`**, **-74.0%** vs `1,014,706 B` raw) |
| **Number Theory** | `std/math/number_theory` | 7 | `div_refl`, `div_mul_right/left`, `div_trans`, `div_add`, `pronic_eq_sq_add`, `tri_step` + `pure fn` helpers |
| **GPS** | `std/gps/chamber` | 7 | `gnomon_identity`, `pronic_chamber_split`, `pronic_div_left/right`, `gnomon_step`, `pronic_step`, `double_chamber_span` (0 custom GPS axioms) |
| **GPS (Auto)** | `std/gps/auto_identities` | 6 | 1-line `nat_ring;` GPS proofs |
| **Metamath** | `examples/imported_mm/` | **5,401** | `2.35 MB` CC0/PD `set.mm` slice (`5,340` base + `61` replayed `__u_*` helpers; `prop` ~1,795 + `pred/eq` `ax-4`..`ax-13`/`19.*` ~898 + `ZFC` `ax-ext`..`disjxiun` ~2,647). **`skipped(dv=0, syn=0, other=0)`**, **`dangling_thrm_imp=0`**, **`cycles=0`**, **`extra_axioms=0`** |

---

## Proof Compression & Benchmarks (`v0.3.0`)

| Benchmark | Previous (`v0.2.0`) | Current (`v0.3.0`) | Improvement |
| --- | ---: | ---: | ---: |
| `lagrange_3sq_id` `.mpb` size | 38,074 B | **17,154 B** (raw 99,768 B) | **-54.9%** (`-82.8%` vs raw) |
| `lagrange_3sq_id` step gas | 86,270 | **38,164** | **-55.8%** |
| `identities.math` (54 theorems) total `.mpb` | 490,440 B | **263,974 B** (raw 1,014,706 B) | **-46.2%** (`-74.0%` vs raw) |
| `gnomon_identity_nb` `.mpb` size / gas | 5,217 B / 14,371 | **1,897 B / 4,157** | **-63.6% B / -71.1% gas** |
| `set.mm` import & closed DAG verify | 1,000 thms (63/69 ms) | **5,340 base + 61 helpers = 5,401 (415 ms C11 / 426 ms Rust, 0 diffs)** | **0 dangling, 0 cycles, 0 skipped** |
| `set.mm` WASM top-30 largest | 20/20 (6 ms) | **30/30 EXACT (max 4,199 B `disjxiun`, 29 ms)** | **+10 largest ZFC proofs** |
| Static `site/` WASM demo total | - | **0.28 MB (28/28 WASM ACCEPT, 0 404s)** | Zero-install GitHub Pages ready |
| Dual-kernel differential fuzz | 10,500 cases | **10,500 cases, 0 disagreements** | Frozen Layer 0 unchanged |
| `MathIR` v0.1 live Lean v4.36.0 + `set.mm` audit | 9/9 PASS | **9/9 PASS** (exact cross-frontend hashes) | Convergence preserved |

---

## Known Limitations & Audit Status

- **Sentinel lock status:** `sentinel/policy.lock.json` is promoted to the `v0.3.0` minimal Peano baseline (`min_verified_count: 5340`, `max_skipped_dv: 0`, `max_skipped_syn: 0`, `max_skipped_other: 0`, `max_dangling_thrm_imp: 0`). All 6/6 strict Sentinel checks pass with `EXIT=0`. See [docs/AUDIT.md](docs/AUDIT.md).
- **Non-`$d` specializations in `set.mm`:** All `61` specialized helpers (including diagonal proofs `ax-12__u_2tox` from `ax-1`/`alimi`/`a1i` and `ax-11__u_2tox` from `id`, zero extra axioms) are recursively replayed, dual-verified across C11 and Rust (plus 3-way WASM in Sentinel), and checked for full DAG closure (`dangling_thrm_imp = 0`, `cycles = 0`). Real `$d` violations and all other `$a` unifications are strictly rejected.
- **No external third-party audit yet:** Layer 0 is small, frozen, and fuzz-tested (`10,500` differential cases + `3,864` 1-bit flips), and compiler plumbing/UI were built with heavy AI coding-agent assistance. It has not yet been audited by an independent formal-methods reviewer.
- **Platform notes:** Windows x64 standalone binaries (`math.exe`, `mathv-rs.exe`, `mpb-disasm.exe`) are packaged in the release zip with zero MSYS2 DLL dependency. Both Linux (`ubuntu-latest`) and Windows (`windows-latest`) are built and tested on every push via `.github/workflows/ci.yml`.

---

## Documentation

- [docs/AUDIT.md](docs/AUDIT.md) - 30-minute maintainer audit guide and Peano transition report
- [docs/QUICKSTART.md](docs/QUICKSTART.md) - 5-minute hands-on guide
- [docs/MATHIR_SPEC.md](docs/MATHIR_SPEC.md) - `MathIR` v0.1 cross-prover lifting specification
- [docs/01_CORE_LOGIC.md](docs/01_CORE_LOGIC.md) - Foundational logic, sorts, variable hygiene, SHA-256 hashing
- [docs/02_MPB_BINARY_SPEC.md](docs/02_MPB_BINARY_SPEC.md) - Canonical `MSP1`/`MPB1` layout, 17 opcodes, `VerifyLimits`/`VerifyReceipt`
- [docs/03_MATHLANG_SYNTAX.md](docs/03_MATHLANG_SYNTAX.md) - Symbol-first grammar and presentation annotations
- [docs/04_RUNTIME_AND_ABI.md](docs/04_RUNTIME_AND_ABI.md) - Exact `Int`/`Rat`, purity boundary, `.mxb` VM & `mathrt.h`
- [docs/05_CLI_AND_STORE.md](docs/05_CLI_AND_STORE.md) - CLI reference and `.mathlang/store/`

## License & Attribution

- **MathLang:** MIT - Copyright (c) 2026 Udaybhansinh Rathore. See [LICENSE](LICENSE).
- **Vendored Metamath prefix (`examples/imported_mm/set_mm_prefix.mm`):** Adapted from [metamath/set.mm](https://github.com/metamath/set.mm), created by Norman Dwight Megill (1950-2021) and maintained by the Metamath `set.mm` contributors, dedicated to the public domain under the [CC0 1.0 Universal Public Domain Dedication](https://creativecommons.org/publicdomain/zero/1.0/). Reproduce or adjust the prefix with `examples/imported_mm/fetch_set_mm.ps1`.
