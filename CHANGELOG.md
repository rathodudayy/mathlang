# Changelog

All notable changes to **MathLang** are documented in this file.

## v0.1.0 - 2026-12-30

First public release of **MathLang**, a 100% standalone, Lean-independent programming language, dual-kernel formal proof verifier, and browser-based textbook Studio.

### Added
- **Frozen Layer 0 Dual Verification Kernels (`mathv_abi.h` v1, 17 opcodes `0x01`–`0x11`):**
  - `libmathv-c` (pure C11, zero `malloc`, zero file I/O, caller-supplied arena hash-consing, linear step gas).
  - `libmathv-rs` (independent Rust `no_std`-core twin, 0 compiler warnings, native `mathv-rs.exe` + `53 KB` zero-import `studio/wasm/libmathv.wasm`).
  - `mpb-disasm` canonical `.mpb` bytecode inspector.
  - Permanent 10,500-case live C11-vs-Rust differential fuzz suite (`tests/kernel_fuzz/dual_c_rs.js`) wired directly into `math test` (**0 disagreements**).
- **Standalone Compiler, Bytecode VM & Native C11 Backend (`compiler/`):**
  - Symbol-first Pratt parser supporting `prefix`, `infix`, `infixl`, `infixr`, `postfix`, `circumfix`, and `binder` notations; bans implicit multiplication and colliding precedence.
  - Exact arbitrary-precision `Int`, exact `Rat`, checked `i64`/`u64` (trapping overflow), `Array<T>` (including `Array<Int>`), `Struct`, and static purity enforcement (`pure fn` vs `fn`).
  - Dual execution via `math run` (`.mxb` VM) and `math build` (C11 transpiler + `mathrt.h`).
  - Canonical `MSP1` binary spec emitter, content-addressed `.mathlang/store/` with store-side transitive axiom closure, and unified `--target` / `theorem_spec_hashes` hashing.
  - Proof elaborator with `exact`, `apply ... using`, `have`, `unfold ... with`, `refl`, `symm`, `trans`, `cong`, `rw [<-]`, textbook `calc` blocks, Layer 1 **`ring` / `nat_ring` / `ac_refl` proof automation** (emitting primitive 17-opcode `.mpb` certificates), and 2-pass `STORE_EXPR`/`LOAD_EXPR` DAG subexpression sharing (up to **82.8%** byte reduction).
  - Metamath importer (`math import-mm <file.mm> --out <dir> [--limit N]`) translating standard `.mm` syntax (including compressed proofs and faithful `$d` handling) directly into canonical `MSP1`+`MPB1` bundles verified by Layer 0.
  - Presentation exporters (`--latex`, `--mathml` with strict tag/attribute sanitization, `--studio-schema`, `--mathjson`, `from-mathjson`) with `@latex`/`@mathml`/`@kbd` strictly stripped before SHA-256 hashing.
- **1,102 Dual-Verified Theorems (102 Native `std/` + 1,000 Imported `set.mm`):**
  - `std/core/`: `logic` (2 theorems + `Interval` sort), `nat` (4 theorems + `the_nat` & `rec_nat`).
  - `std/algebra/`: `structures` (Monoid + Group, 6 theorems), `equational` (Magma implication mini-grid, 5 theorems), `ring` (11 manual `calc` theorems), `identities` (54 1-line `ring;` proofs including Sophie Germain, 5th powers, `lagrange_3sq_id`, and `gauss_cubic_factor`; **−70.5%** DAG compression).
  - `std/math/`: `number_theory` (7 theorems + `isqrt`, `nt_gcd`, `is_prime`, `mod_pow`, `is_square`, `euler_totient`).
  - `std/gps/`: `chamber` (7 theorems using zero custom GPS axioms + exact chamber prime probes), `auto_identities` (6 1-line `nat_ring;` proofs; **−66.8%** DAG compression).
  - `examples/imported_mm/`: 1,000 genuine CC0/PD `set.mm` theorems (`idi` .. `pm4.44`) dual-verified `C11 == Rust` (`0` diffs, `373.9 thm/s` import) with top-20 largest verified identically on `libmathv.wasm`.
- **Adversarial QA Hardening (`tests/qa_suite/run_qa.js`, 9/9 PASS):**
  - Fixed single-line `import` pre-scan gap and added cross-file circular `def` cycle detection in `store.cpp`.
  - Upgraded `.mathlang/store/` transitive axiom closure to re-verify cached `.mspb`/`.mpb` artifacts and reject forged receipt JSON.
  - Fixed parallel temp-file collision in `store.cpp` (`maybe_cross_check_rust`) using per-PID + monotonic counter filenames with cleanup.
  - Added hex (`0x`) / binary (`0b`) parsing in `mathrt.h` (`ml_int_from_dec`), `INT64_MIN` unary folding/codegen fixes, and `std::stoll`/`std::stoull` trap wrapping in `mathvm.cpp`.
  - Added strict MathML Core tag/attribute allowlist sanitizer in `export.cpp`, HTTP `400`/`403`/`413` hardening in `studio/server.js`, and bumped the Studio WASM arena to `16 MB` so large `ring;` proofs (`lagrange_3sq_id`) verify in-browser.
- **6 Standalone Runnable Examples (`examples/`):** `hello.math`, `prime_sieve.math`, `gps_chamber_demo.math`, `pythagorean_explorer.math`, `equational_explorer.math`, and `collatz_exact.math` (all verified VM == native C11 byte-for-byte).
- **MathLang Studio (`studio/`):** Zero-dependency local bridge (`math studio`), auto-discovered module explorer sidebar (24 modules across 5 categories), dynamic `@kbd` virtual keyboard tabs, native MathML Core preview, MathLive + offline fallback formula builder, live **Verify in Browser (WASM)** button running `studio/wasm/libmathv.wasm` (16 MB arena) client-side, `VerifyReceipt` cards, VM console, `.mpb` disassembler, and LaTeX/MathML paper export.
- **Release Packaging (`scripts/package_release.ps1`):** Builds and clean-room smoke-tests `dist/mathlang-v0.1.0-windows-x64.zip`.
