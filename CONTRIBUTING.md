# Contributing to MathLang

Thanks for contributing to MathLang!

## Core Rule: Keep Layer 0 Tiny and Frozen

The trusted verification core is intentionally small and frozen:
- `kernel/include/mathv_abi.h`
- `kernel/mathv-c/` (17 opcodes `0x01`-`0x11`, zero `malloc`, zero file I/O)
- `kernel/mathv-rs/` (independent Rust `no_std`-core twin)

**Do not** add domain-specific shortcuts (BigInt ops, polynomial rules, matrix solvers, or tactic logic) to Layer 0. All new math belongs in `std/` as conservative `def`s, explicit `axiom`s, and proved `.math` theorems compiled down to those 17 primitive opcodes.

## Adding a New Math Module

1. Create `std/<domain>/<name>.mspec` with only declarations, notations, optional `@latex`/`@mathml`/`@kbd` annotations, explicit axioms (if defining a new algebraic theory), and `theorem` statements.
2. Create `std/<domain>/<name>.math` with `proof` blocks (`calc`, `induction`, `rw`, `ring`, `nat_ring`, `decide_finite`, `apply ... using`, `unfold`, `have`, `symm`, `trans`, `cong`, `refl`) and any deterministic `pure fn` helpers.
3. Verify with both kernels:
   ```powershell
   .\compiler\build\math.exe check std/<domain>/<name>.math --spec std/<domain>/<name>.mspec
   ```
   Every theorem must report `C11: ACCEPT | Rust: ACCEPT`.
4. MathLang Studio automatically discovers the new module and builds keyboard tabs from its `@kbd` annotations.

## Running Tests & Sentinel

```powershell
# All 12 automated suites (exploits, 10,500-case C11/Rust fuzz, VM/C11 parity,
# proof DAG, std/ 124 theorems, QA suite, set.mm 5,401 closed proofs, notebooks,
# MathIR Lean/set.mm audit, and Studio + WASM checks)
.\compiler\build\math.exe test

# Read-only policy & regression audit
node sentinel/sentinel.js --strict
```

Leave `sentinel/policy.lock.json` and `sentinel/sentinel.js` untouched in normal feature PRs. Only tighten ceilings downward in a dedicated policy commit.

## Building From Source

- **Linux / macOS:**
  ```bash
  ./scripts/build.sh
  ./compiler/build/math test
  ```
- **Windows (PowerShell):**
  ```powershell
  powershell -ExecutionPolicy Bypass -File scripts/build.ps1 -Target build-math
  cargo build --release --manifest-path kernel/mathv-rs/Cargo.toml
  ```
  *(On a clean Windows checkout, `build.ps1` automatically compiles `libmathv-c.a`, `mathv-c.exe`, and `mpb-disasm.exe` if they are missing.)*
- **Rebuilding the 52 KB zero-import WASM kernel:**
  ```bash
  cargo build --release --no-default-features --target wasm32-unknown-unknown --lib --manifest-path kernel/mathv-rs/Cargo.toml
  cp kernel/mathv-rs/target/wasm32-unknown-unknown/release/mathv_rs.wasm studio/wasm/libmathv.wasm
  cp studio/wasm/libmathv.wasm site/wasm/libmathv.wasm
  ```

## Style & Hygiene

- Presentation metadata (`@latex`, `@mathml`, `@kbd`) must never change structural SHA-256 hashes.
- `.gitattributes` pins LF line endings so Layer 0 source hashes match across Linux and Windows checkouts.
- Do not commit temporary test stores (`.mathlang/`), build binaries, `examples/imported_mm/out/`, `dist/`, or local absolute paths.
- Keep zero warnings under `-Wall -Wextra -Werror` (C/C++) and `cargo build --release` (Rust).
