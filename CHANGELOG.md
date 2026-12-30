# Changelog

All notable changes to **MathLang** are documented in this file.

## v0.3.0 - 2026-12-30

Production-grade foundational, verification, compression, and portability upgrade with **zero changes to frozen Layer 0** (`kernel/` and `studio/wasm/libmathv.wasm` SHA-256 hashes 100% unchanged).

### Added
- **Minimal Peano `std/core/nat` + `induction` Tactic:**
  - Added first-class `induction n with { base => { ... }; step k ih => { ... }; };` tactic in `compiler/src/elaborator/elaborator.cpp` compiling to the frozen 17-opcode stream via `nat_ind_eq` with fresh `OP_DECL_DUMMY` bound variables.
  - Moved `the_nat`, `rec_nat`, `exists_unique`, `rec_zero`, `rec_succ`, and `the_spec` into `std/core/ext.mspec`.
  - Removed all `9` postulated semiring laws from `std/core/nat.mspec` and proved `16` congruence/semiring theorems (`eq_cong_succ`, `eq_cong_add_l/r`, `eq_cong_add`, `zero_add`, `succ_add`, `add_assoc`, `add_comm`, `zero_mul`, `succ_mul`, `mul_comm`, `mul_add_left/right`, `mul_assoc`, `mul_one`, `one_mul`) inside `std/core/nat.math`.
  - Added `imp_trans` theorem to `std/core/logic.{mspec,math}` (0 new axioms).
- **Deep Metamath `set.mm` Import (`5,340` Base + `61` Helpers = `5,401` Closed Proofs, `0` Skipped, `0` Dangling):**
  - Upgraded `compiler/src/import_mm.cpp` with bound-first assertion/syntax permutations, `$f`-declaration-order RPN popping, `$p` syntax macro expansion (`weq`/`wel`), `OP_DECL_DUMMY` optional `$f` handling, greedy vertex-cover `$d` encoding, `thm_extra_bind` propagation across callers, and memoized recursive specialization replay (including derived zero-axiom diagonal proofs `ax-12__u_2tox` and `ax-11__u_2tox`, plus self-equivalent inlining for `axc16 -> axc16g`).
  - Expanded `examples/imported_mm/set_mm_prefix.mm` to `2.35 MB` covering propositional logic (~1,795), predicate calculus `ax-4`..`ax-13`/`19.*` (~898), and ZFC sets `ax-ext`/`df-clab`/`df-ss`/`df-un`/`df-in`/`df-op`/`df-pr`/`disjxiun` (~2,647). Added `examples/imported_mm/fetch_set_mm.ps1`.
  - `verify_imported_mm.js` and `sentinel/sentinel.js` Check 4 enforce full Proof-DAG closure (`max_dangling_thrm_imp: 0`, `cycles: 0`, `extra_axioms: 0`) plus negative drop control: `5,401/5,401 ACCEPT` (`0` diffs; C11 `415 ms`, Rust `426 ms`, top-30 WASM `30/30 EXACT` in `30 ms`, `skipped(dv=0, syn=0, other=0)`).
- **Certified Finite Countermodels (`decide_finite` + `std/algebra/countermodels`):**
  - Added `decide_finite` / `eval_table` tactic emitting explicit Cayley table lookups, congruence chains, and quantifier/refutation schemas into canonical 17-opcode `.mpb`.
  - Added `std/algebra/countermodels.{mspec,math}` certifying `5` magma non-implications (`cm_left_id_not_comm`, `cm_comm_not_assoc`, `cm_idemp_not_comm`, `cm_assoc_not_comm`, `cm_comm_not_idemp`), paired with `examples/equational_explorer.math`.
- **Standalone Bundle Verifier & CLI Polish:**
  - Added `math verify-bundle <bundle_dir> [--json]` verifying exported `.mspb`/`.mpb`/`receipt_*.json` offline against C11+Rust.
  - Added `--version` / `--help` (`MathLang v0.3.0`) and actionable hints on common compile errors.
- **Zero-Install Static WASM Site & Cross-Platform CI:**
  - Added `site/` (`0.28 MB`, zero backend, 28 preloaded bundles, drag-and-drop checker, responsive compression leaderboard, light/dark mode, CSP, strict DOM safety) and `scripts/export_site_bundles.js`.
  - Added `scripts/build.sh`, `.github/workflows/ci.yml`, `.github/workflows/pages.yml`, and `docs/AUDIT.md`.

### Changed & Improved
- **Proof Compression (`elaborator.cpp`):** Added unit-coeff (`+-1`) fast paths in `pf_term_mul` and strict net-savings heuristic for `STORE_EXPR`:
  - `lagrange_3sq_id`: `38,074 B` -> **`17,154 B`** (`-54.9%`, `-82.8%` vs raw), gas `86,270` -> **`38,164`** (`-55.8%`).
  - `identities.math` (54 theorems): `490,440 B` -> **`263,974 B`** (`-46.2%`, `-74.0%` vs raw).
- **Notebook Optimization (`notebook.cpp` + `elaborator.cpp`):** Tried single-axiom/core-theorem `rw` before falling back to `nat_ring;`, combined with unit-coeff `pf_term_mul` fast paths, cutting `gnomon_identity_nb` from `5,217 B` / `14,371` gas to **`1,897 B` / `4,157` gas** (`-63.6%` / `-71.1%`).

### Fixed
- **Proof-DAG Self-Cycle Laundering (`compiler/src/store/store.cpp`):** Added explicit `CYCLE DETECTED` rejection and immutable receipt preservation so re-proving a theorem with the same `theorem_hash` via itself can never overwrite an acyclic receipt; updated `bridges/lean_nat_bridge.math` with direct acyclic proofs.
- **Dangling `std::cout.rdbuf()` Crash (`notebook.cpp`, `mathir/emitter.cpp`):** Added RAII `CoutGuard` so exceptions thrown during captured `cmd_check_file` calls cleanly unwind without `0xC0000005`.
- **Fresh-Store Seeding (`notebook.cpp`):** Auto-seeds `std/core/logic.math` and `std/core/nat.math` into empty stores before checking Nat/GPS notebooks.
- **Dynamic `MathIR` Lifter Params (`mathir/emitter.cpp`):** Uses actual theorem parameter names for direct acyclic proofs of `Nat.zero_add`, `Nat.add_comm`, `Nat.mul_one`, and `id` (`9/9` `lift_audit.js` PASS).
- **Countermodel Hypothesis Stack Order (`elaborator.cpp`):** Fixed `neq_cast` argument order inside `prove_decide_finite`.

## v0.2.0 - 2026-12-30

**Math-First Notebook Mode** across the compiler CLI and MathLang Studio, with **zero changes to frozen Layer 0** (`mathv_abi.h`, all 17 `.mpb` opcodes, `libmathv-c`, `libmathv-rs`, and `libmathv.wasm` untouched).

### Added
- **Transparent `.mnb` Notebook Engine (`compiler/src/notebook.cpp`):**
  - Lowers `.mnb` notebooks deterministically into ordinary `.mspec` + `.math` (proofs) and `pure fn` executable `.math` (formulas/tests), enforcing explicit `use <domain>;` headers.
  - CLI commands: `math notebook emit`, `math notebook run`, `math notebook check`, and `math notebook bundle -o <dir>`.
  - **Auto-justified `prove` blocks:** closes consecutive `= ...` step transitions via bounded `unfold`, `refl`, `nat_ring`, `ring`, and optional `(hint)` `rw`, emitting canonical 17-opcode `.mpb` bytecode with DAG sharing and pinpointing exact failing step/line/LHS/RHS on invalid steps.
  - **Pure-math formulas & strict empirical wall:** `define` supports piecewise (`A if C else B`), `sum(k = lo..hi, ...)`, and `count p in (lo, hi)|[lo, hi] where ...`; `test for x in lo..hi: <cond>` runs deterministically and explicitly reports `EMPIRICAL PASS (N/N - NOT A FORMAL PROOF)` or `COUNTEREXAMPLE at x=...`.
  - **Self-contained Proof Bundles:** exports `notebook.mnb`, `generated.mspec`, `generated.math`, `generated_exec.math`, per-theorem `.mspb`/`.mpb`/`receipt_*.json`, `report.html`, `report.tex`, and `manifest.json`.
- **3 Interactive Example Notebooks (`examples/notebooks/`):**
  - `gps_oppermann_exploration.mnb`: GPS chamber formulas, `test for s in 2..200`, and zero-lemma-name proofs of `gnomon_identity_nb` and `pronic_chamber_split_nb`.
  - `algebra_identities.mnb`: Multi-step Sophie Germain & Euclid Pythagorean ring proofs plus intentional Euler `n^2 + n + 41` counterexample check (`n = 40`).
  - `divisibility_scratchpad.mnb`: Piecewise `abs_diff`, `sum_odds`, `primes_up_to`, empirical odd-sum check, and formal Nat proofs.
- **Studio Notebook Tab (`studio/public/notebook.js`, `studio/server.js`):**
  - Stacked visual cells (`Define`, `Compute`, `Test Hypothesis`, `Prove Steps`), distinct amber `EMPIRICAL CHECK` vs. green `DUAL-VERIFIED` badges, per-step pass/fail indicators, `<details>` drawer showing lowered `.mspec`/`.math`, live in-browser `libmathv.wasm` verification, and one-click Proof Bundle download.
  - Added `/api/notebooks`, `/api/notebook`, `/api/notebook/run`, `/api/notebook/check`, `/api/notebook/emit`, and `/api/notebook/bundle` with strict 400/403/413 guards.
- **Automated Exit Gate (`tests/notebook_tests/run_v02_tests.js`):** Wired directly into `math.exe test` (11th suite).
- **Textbook Preview (`docs/TEXTBOOK_PREVIEW.md`):** GitHub-rendered LaTeX equations and step-by-step `calc` proofs.

### Fixed
- Swapped ```` ```math ```` fences to ```` ```mathlang ```` in `README.md` and `docs/QUICKSTART.md` so GitHub renders code cleanly instead of invoking MathJax.
- Replaced em-dashes with ASCII hyphens across docs, compiler, `std/`, Studio, and tests.
- Fixed `docs/03_MATHLANG_SYNTAX.md` stale example snippet to use `sort Interval;`.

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
