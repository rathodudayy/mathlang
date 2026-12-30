# Contributing to MathLang

Thank you for contributing to MathLang!

## Core Rule: Frozen Layer 0

The trusted verification core is intentionally tiny and frozen:
- `kernel/include/mathv_abi.h`
- `kernel/mathv-c/` (17 opcodes `0x01`–`0x11`, zero `malloc`, zero file I/O)
- `kernel/mathv-rs/` (independent Rust `no_std` twin)

**Do not** add domain-specific shortcuts (BigInt ops, polynomial rules, matrix solvers, or tactic logic) to Layer 0. All new mathematical concepts belong in `std/` as conservative `def`s, explicit `axiom`s, and proved `.math` theorems compiled down to the 17 primitive opcodes.

## Adding a New Math Module

1. Create `std/<domain>/<name>.mspec` containing only declarations, notations, optional `@latex`/`@mathml`/`@kbd` annotations, axioms (if defining a new algebraic theory), and `theorem` statements.
2. Create `std/<domain>/<name>.math` containing `proof` blocks (using `calc`, `rw`, `apply ... using`, `unfold`, `have`, `symm`, `trans`, `cong`, `refl`) and any deterministic `pure fn` helpers.
3. Verify with both kernels:
   ```powershell
   .\compiler\build\math.exe check std/<domain>/<name>.math --spec std/<domain>/<name>.mspec
   ```
   Every theorem must report `C11: ACCEPT | Rust: ACCEPT`.
4. MathLang Studio automatically discovers your new module and generates keyboard tabs from its `@kbd` annotations.

## Running the Full Test Suite

```powershell
.\compiler\build\math.exe test
```

This runs Phase 0 legacy exploit regressions, Phase 1 Layer 0 tests, live 10,500-case C11-vs-Rust differential fuzzing (`tests/kernel_fuzz/dual_c_rs.js`), language parity tests, proof DAG/security tests, all 42 dual-verified `std/` theorems, all 6 standalone examples (VM vs. native C11), and Studio + live WASM integration tests.

## Building From Source (Windows)

- **C++20 compiler & standalone `math.exe`:**
  ```powershell
  powershell -ExecutionPolicy Bypass -File scripts/build.ps1 -Target build-math
  ```
- **Rust kernel & `libmathv.wasm`:**
  ```powershell
  cargo build --release --manifest-path kernel/mathv-rs/Cargo.toml
  cargo build --release --no-default-features --target wasm32-unknown-unknown --lib --manifest-path kernel/mathv-rs/Cargo.toml
  Copy-Item kernel/mathv-rs/target/wasm32-unknown-unknown/release/mathv_rs.wasm studio/wasm/libmathv.wasm
  ```

## Style & Hygiene

- Presentation metadata (`@latex`, `@mathml`, `@kbd`) must never affect structural SHA-256 hashes.
- Do not commit temporary test stores (`.mathlang/`), build binaries, or local absolute paths in docs.
- Confirm `cargo build --release` compiles with **0 warnings** before opening a PR touching `kernel/mathv-rs/`.
