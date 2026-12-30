# MathLang `v0.1.0`

**MathLang** is a 100% standalone, Lean-independent programming language, dual-kernel formal proof verifier, and browser-based textbook Studio.

Write everyday exact-arithmetic programs (`pure fn` / `fn`), author textbook symbolic proofs (`.mspec` / `.math` with `calc` blocks), compile proofs into canonical non-malleable `.mpb` bytecode, and verify them identically across **two independent Layer 0 kernels**:

- **`libmathv-c`** - pure C11, zero `malloc`, zero file I/O, caller-supplied arena hash-consing.
- **`libmathv-rs`** - independent Rust `no_std`-core twin compiled to both native `mathv-rs.exe` and a **~52 KB zero-import WebAssembly module** (`studio/wasm/libmathv.wasm`) for client-side browser verification.

> **Scope & Non-Goals:** Layer 0 is intentionally a minimal, MM0-inspired symbolic verification kernel (**17 primitive opcodes**, `0x01`-`0x11`, zero domain-specific rules). It is **not** a dependent-type / HoTT proof assistant like Lean 4 or Coq; it optimizes for tiny auditable trust boundaries, canonical binary hashing, deterministic gas metering, and fast dual-kernel verification.
>
> **Want to see the math rendered like a textbook?** Open [docs/TEXTBOOK_PREVIEW.md](docs/TEXTBOOK_PREVIEW.md) (GitHub-rendered LaTeX equations and step-by-step proofs) or launch **MathLang Studio** locally with `.\math.exe studio`.

---

## Architecture (3-Layer Projection)

```mermaid
flowchart TD
    subgraph L3["Layer 3 - Presentation & Visual Input (Untrusted)"]
        Studio["MathLang Studio (studio/)\nMathML Core + MathLive + Auto @kbd Tabs"]
        Exports["Exporters (--latex / --mathml / --mathjson)"]
    end

    subgraph L2["Layer 2 - Unified Compiler & Execution (C++20, Untrusted)"]
        Parser["Symbol-First Pratt Parser\n(strips @latex / @mathml / @kbd)"]
        VM["mathvm (.mxb bytecode)\nmath run"]
        CGen["C11 Codegen + mathrt.h\nmath build"]
        Elab["Proof Elaborator + Proof Factory\ncalc / rw / ring / nat_ring / DAG sharing"]
        MM["Metamath Bridge\nmath import-mm (set.mm)"]
        Store[".mathlang/store/\nSHA-256 DAG · Tamper-Evident Closure"]
    end

    subgraph L0["Layer 0 - Frozen Dual Verification Kernels (17 Opcodes)"]
        KC["libmathv-c (pure C11)\nZero malloc · Zero I/O"]
        KR["libmathv-rs (Rust no_std)\nNative + 52 KB zero-import WASM"]
        Rcpt["Deterministic VerifyReceipt\n(direct axioms + direct deps + gas + hashes)"]
    end

    Studio <-->|"MathJSON <-> AST"| Parser
    Parser --> Exports
    Parser --> VM
    Parser --> CGen
    Parser --> Elab
    Elab -->|"Canonical MSP1 + MPB1"| KC
    Elab -->|"Canonical MSP1 + MPB1"| KR
    MM -->|"Canonical MSP1 + MPB1"| KC
    MM -->|"Canonical MSP1 + MPB1"| KR
    KC --> Rcpt
    KR --> Rcpt
    Rcpt --> Store
```

Every `.mspec` presentation annotation (`@latex`, `@mathml`, `@kbd`) is **stripped strictly before computing SHA-256 structural hashes** and is never serialized into `.mpb`.

---

## Quickstart

From the repo root (or an unpacked `mathlang-v0.1.0-windows-x64.zip`):

```powershell
# 1. Run exact arbitrary-precision code on mathvm (or compile natively with `math build`)
.\math.exe run examples/collatz_exact.math

# 2. Elaborate & dual-verify formal GPS proofs through C11 + Rust kernels
.\math.exe check std/gps/chamber.math --spec std/gps/chamber.mspec

# 3. Launch MathLang Studio (zero npm install required; opens http://127.0.0.1:8765)
.\math.exe studio

# 4. Import & C11-verify 1,000 real Metamath set.mm theorems (CC0 prefix included)
.\math.exe import-mm examples/imported_mm/set_mm_prefix.mm --out .mathlang/mm_out --limit 1000

# 5. Run the full verification suite (Phases 0-5 + 10,500 fuzz + QA 9/9 + 1,102 theorems)
.\math.exe test
```

See [docs/QUICKSTART.md](docs/QUICKSTART.md) for a 5-minute tutorial.

---

## Side-by-Side Example: Specification, Proof & `VerifyReceipt`

From [std/gps/chamber.mspec](std/gps/chamber.mspec):

```mathlang
def gnomon(s: Nat) : Nat := 2 * s + 1
    @latex("\\mathrm{gnomon}({0})")
    @kbd(tab="GPS", label="W(S)", template="\\mathrm{gnomon}({#0})");

def chamber(s: Nat) : Interval := [s^2, (s + 1)^2]
    @latex("\\left[{0}^{2},\\, ({0}+1)^{2}\\right]")
    @kbd(tab="GPS", label="C_S", template="\\left[{#0}^{2}, ({#0}+1)^{2}\\right]");

theorem gnomon_identity (s: Nat) |- s^2 + gnomon(s) = (s + 1)^2;
```

From [std/gps/chamber.math](std/gps/chamber.math):

```mathlang
proof std.gps.chamber.gnomon_identity (s: Nat) |- s^2 + gnomon(s) = (s + 1)^2 := by {
    unfold gnomon;
    calc {
        s^2 + (2 * s + 1)     = s * s + (2 * s + 1)       by { rw pow_two; };
                              = s * s + ((s + s) + 1)     by { rw two_mul; };
                              = (s * s + (s + s)) + 1     by { rw <- add_assoc; };
                              = ((s * s + s) + s) + 1     by { rw <- add_assoc; };
                              = (s * s + s) + (s + 1)     by { rw add_assoc; };
                              = (s * s + s * 1) + (s + 1) by { rw <- mul_one; };
                              = s * (s + 1) + (s + 1)     by { rw <- mul_add_left; };
                              = s * (s + 1) + 1 * (s + 1) by { rw <- one_mul; };
                              = (s + 1) * (s + 1)         by { rw <- mul_add_right; };
                              = (s + 1)^2                 by { rw <- pow_two; };
    };
};
```

Resulting `VerifyReceipt` (dual-verified by both C11 and Rust, `922` bytes vs. `1,860` raw - **50.4%** DAG compression):

```json
{
  "verdict": "ACCEPT",
  "error_code": 0,
  "error_name": "MATHV_OK",
  "error_offset": 0,
  "kernel_abi_version": 1,
  "kernel_c11": "ACCEPT",
  "kernel_rust": "ACCEPT",
  "spec_hash": "37c63756a7e58a00d736240787b9d40356aded21687dc57ef2ea6fef04b904fa",
  "theorem_hash": "b7f3f244e3548a6ccc09ef25df7332a32a183e8cf4dd67150072c046a8aa677b",
  "proof_hash": "79a5bb25088404000cc7faf06eadf2eaf7875419db024376ff09f7c2f49b679b",
  "axiom_hashes": ["... (9 direct std/core axioms)"],
  "dependency_hashes": ["... (two_mul, pow_two)"],
  "transitive_axiom_hashes": ["... (14 total std/core axioms, 0 custom GPS axioms)"],
  "step_gas_used": 1902,
  "byte_size": 922
}
```

---

## Explore the Libraries, Proof Factory & Metamath Bridge

**1,102 dual-verified theorems** (`C11: ACCEPT | Rust: ACCEPT`, zero `sorry`) - **102 native `std/` theorems** across 9 modules plus **1,000 imported Metamath `set.mm` theorems**:

| Domain | Module | Theorems | Highlights & Axiom Footprint |
| --- | --- | ---: | --- |
| **Core** | `std/core/logic` | 2 | Classical FOL, equality, `Interval` sort, capture-free `sb_nat`/`sb_prop` |
| **Core** | `std/core/nat` | 4 | Peano/semiring axioms + `the_nat` (definite description) & `rec_nat` (primitive recursion) |
| **Algebra** | `std/algebra/structures` | 6 | Monoid (`monoid_id_unique`, **0 inverse axioms**) + Group (`group_left_cancel`, `group_right_cancel`, `group_inv_unique`, `group_inv_inv`, `group_inv_mul`) |
| **Algebra** | `std/algebra/equational` | 5 | Magma equational implication grid (`eq_const_implies_assoc`, `eq_comm_lid_implies_rid`, `eq_left_proj_implies_assoc`, `eq_left_proj_rectangular`, `eq_medial_from_comm_assoc`) |
| **Algebra** | `std/algebra/ring` | 11 | Manual `calc` proofs: `diff_of_squares`, `binomial_sq_add`, `binomial_sq_sub`, `sum_of_cubes`, `brahmagupta_fibonacci`, `euclid_pythagorean` |
| **Algebra (Auto)** | `std/algebra/identities` | 54 | 1-line `by { ring; }` identities: Sophie Germain, `diff_of_fifth`/`sum_of_fifth`, `binom_fourth_add/sub`, `lagrange_3sq_id` (6-var deg-4, WASM-verified in `12.83 ms`), `gauss_cubic_factor`, `vandermonde_3`, `euler_four_diff_sq`, `prod_four_consec_p1`, GPS ring identities (**−70.5%** DAG compression) |
| **Number Theory** | `std/math/number_theory` | 7 | `div_refl`, `div_mul_right`, `div_mul_left`, `div_trans`, `div_add`, `pronic_eq_sq_add`, `tri_step` (**std/core axioms only**) + `pure fn` `isqrt`, `nt_gcd`, `is_prime`, `mod_pow`, `is_square`, `euler_totient` |
| **GPS** | `std/gps/chamber` | 7 | `gnomon_identity`, `pronic_chamber_split`, `pronic_div_left`, `pronic_div_right`, `gnomon_step`, `pronic_step`, `double_chamber_span` (**0 custom GPS axioms**) + chamber prime probes |
| **GPS (Auto)** | `std/gps/auto_identities` | 6 | 1-line `nat_ring;` identities: `auto_gnomon_id`, `auto_gnomon_step`, `auto_pronic_step`, `auto_triple_chamber`, `auto_gnomon_sq`, `auto_tri_sum` (**−66.8%** DAG compression) |
| **Metamath** | `examples/imported_mm/` | 1,000 | Genuine CC0/PD `set.mm` propositional prefix (`idi` .. `pm4.44`), `$d`-faithful translation via `math import-mm` (`373.9 thm/s` import, `63 ms` C11 / `69 ms` Rust dual verify, top-20 largest exact on `libmathv.wasm`) |

> **Zero Layer 0 shortcuts:** The `ring`, `nat_ring`, and `ac_refl` tactics live strictly in Layer 1 (`compiler/src/elaborator/`). They normalize polynomial equalities and emit primitive ring/semiring axiom applications into canonical 17-opcode `.mpb` bytecode checked identically by frozen `libmathv-c`, `libmathv-rs`, and `libmathv.wasm`.

**6 standalone runnable examples** (all verified VM == native C11 byte-for-byte):

| Example | What It Demonstrates |
| --- | --- |
| `examples/hello.math` | Basic MathLang program on VM and native C11 |
| `examples/prime_sieve.math` | Sieve up to `200,000`, `2^128 + 1`, `50!`, and exact `Rat` arithmetic |
| `examples/gps_chamber_demo.math` | Exact GPS chamber scan `S = 1..200`, Oppermann check, `isqrt(10^36)`, and formal proof |
| `examples/pythagorean_explorer.math` | Euclid primitive triples (including `m = 10^12`), `mod_pow`, `is_square`, `euler_totient` |
| `examples/equational_explorer.math` | Exhaustive scan of all 16 order-2 magmas + `Z/3Z` associativity check |
| `examples/collatz_exact.math` | Exact arbitrary-precision Collatz trajectories on `2^100 - 1` and `2^128 + 1` |

---

## Measured Benchmarks & Security Verification

| Metric | Measured Result |
| --- | --- |
| **Dual-kernel differential fuzz** (`tests/kernel_fuzz/dual_c_rs.js`) | `10,500` cases (`27 ACCEPT`, `10,473 REJECT`) - **`0` disagreements** (`gasOnly=0, nonGas=0`) |
| **Dual-kernel batch throughput** | C11: `234 ms` · Rust: `254 ms` (`10,500` proofs) |
| **1-bit malleability sweep** | `3,864` single-bit mutations - **`0` accepted** |
| **QA adversarial audit** (`tests/qa_suite/run_qa.js`) | **9/9 PASS**: cross-file `def` cycles, nested `CONV_UNFOLD` capture (`err=79, off=101` C11==Rust==WASM), exact `VerifyLimits` boundaries, tamper-evident `.mathlang/store/`, `BigInt`/`BigRat`/`INT64_MIN`/OOB traps, `@latex`/`@mathml` XSS sanitization, Studio HTTP `400`/`403`/`413` hardening |
| **Metamath `set.mm` import** (`math import-mm`) | `1,000/1,000` **ACCEPT** (`373.9 thm/s` import, `63 ms` C11 / `69 ms` Rust, `181,811 B` total, `avg_gas=141`, top-20 largest exact on WASM in `6 ms`, **`0` diffs**) |
| **Browser WASM kernel** (`studio/wasm/libmathv.wasm`) | `52.0 KB`, **`0` external imports**, `16 MB` arena, exact `C11 == Rust == WASM` parity (including `lagrange_3sq_id`: `gas=86,270` in `12.83 ms`) |
| **DAG `.mpb` compression** (`STORE_EXPR` / `LOAD_EXPR`) | `gnomon_identity`: `1,860 -> 922 B` (**−50.4%**) · `euclid_pythagorean`: `11,076 -> 1,906 B` (**−82.8%**) · 54 `ring;` proofs: `1,660,946 -> 490,440 B` (**−70.5%**) · 6 `nat_ring;` proofs: `92,746 -> 30,834 B` (**−66.8%**) |
| **`prime_sieve.math` (VM vs. native C11)** | VM `653.8 ms` vs. native `75.4 ms` (note: tiny examples' native timings in `run_release_tests.js` include Windows process launch / unsigned `.exe` scan overhead) |
| **Legacy `gps_kernel.c` exploit regressions** (`tests/legacy_exploits/`) | **5/5** reproduced on baseline and structurally eliminated: `POLY_ZERO` garbage pass, `MAX_LIMBS=128` silent truncation, `uint16_t` exponent wraparound, vacuous inverted complex box, and `fgets(8192)` comment smuggling |

---

## Documentation & Specifications

- [docs/QUICKSTART.md](docs/QUICKSTART.md) - 5-minute hands-on guide
- [docs/01_CORE_LOGIC.md](docs/01_CORE_LOGIC.md) - Foundational logic, sorts, variable hygiene, structural SHA-256 hashing
- [docs/02_MPB_BINARY_SPEC.md](docs/02_MPB_BINARY_SPEC.md) - Canonical `MSP1`/`MPB1` layout, 17-opcode table, `VerifyLimits`, `VerifyReceipt` ABI
- [docs/03_MATHLANG_SYNTAX.md](docs/03_MATHLANG_SYNTAX.md) - Symbol-first grammar, dynamic notations, presentation annotations
- [docs/04_RUNTIME_AND_ABI.md](docs/04_RUNTIME_AND_ABI.md) - Exact `Int`/`Rat`, checked integers, purity boundary, `.mxb` VM & `mathrt.h`
- [docs/05_CLI_AND_STORE.md](docs/05_CLI_AND_STORE.md) - CLI reference, content-addressed `.mathlang/store/`, external-adapter boundary

`studio/wasm/libmathv.wasm` is kept tracked so MathLang Studio runs client-side WASM verification out of the box on a fresh clone.

---

## External Adapters & Roadmap

MathLang is intentionally independent of any network, token, or registry layer. External systems - CI pipelines, theorem registries, proof-bounty platforms, or future decentralised ledgers - can snap on cleanly as separate outer repositories that embed `libmathv-c` / `libmathv-rs` / `libmathv.wasm` and consume canonical `VerifyReceipt` JSON without modifying MathLang syntax, `.mpb` bytecode, or Layer 0.

## License & Attribution

- **MathLang:** MIT - Copyright (c) 2026 Udaybhansinh Rathore. See [LICENSE](LICENSE).
- **Vendored Metamath prefix (`examples/imported_mm/set_mm_prefix.mm`):** Adapted from [metamath/set.mm](https://github.com/metamath/set.mm), created by Norman Dwight Megill (1950–2021) and maintained by the Metamath `set.mm` contributors, dedicated to the public domain under the [CC0 1.0 Universal Public Domain Dedication](https://creativecommons.org/publicdomain/zero/1.0/).
