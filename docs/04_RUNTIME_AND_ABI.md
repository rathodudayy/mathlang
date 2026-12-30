# 04 - Runtime, Type System, `.mxb` VM & C11 Codegen (Layer 1)

**Status:** Phase 0 Frozen Spec (v1) · **Layer:** Untrusted Execution & Witness Generation

---

## 1. Type System & Exact Arithmetic Semantics

MathLang eliminates silent truncation and precision traps by construction:

| Type | Representation | Overflow / Rounding Semantics | Allowed in `pure fn`? |
|---|---|---|---|
| `Int` | Sign + dynamic base-$2^{64}$ (native) / base-$2^{32}$ (WASM) limb array | **Exact arbitrary precision**; zero fixed-limb truncation (fails cleanly only on OOM) | Yes |
| `Rat` | Exact reduced pair `(num: Int, den: Int)` with `den > 0`, `gcd(\|num\|, den) == 1` | **Exact rational**; division by zero aborts deterministically | Yes |
| `i64` / `u64` | Signed / unsigned 64-bit integer | **Checked arithmetic** - overflow, shift `>= 64`, or `INT64_MIN / -1` traps with nonzero exit code (never wraps silently) | Yes |
| `f64` | IEEE-754 double precision | Standard hardware rounding (hardware/libm variances possible) | **No** |
| `Bool` | `0` or `1` | Logical short-circuit `and`/`or` | Yes |
| `String` | Immutable length-prefixed UTF-8 byte sequence | Safe bounds-checked indexing/slicing | Yes (no I/O) |
| `Array<T>` | Dynamic contiguous growable array | Bounds-checked on every read/write | Yes |
| `Struct` | Value-semantics named record (ordered fields) | No null pointers; explicit initialization | Yes (if all fields pure) |
| `Tuple` | Fixed-arity heterogeneous value tuple | Destructured or indexed statically | Yes (if all fields pure) |

*Division note:* On `Int` and checked `i64`/`u64`, `/` is Euclidean-or-truncated? Standardized to **truncation toward zero** (matching C11), paired with `%` such that `(a / b) * b + (a % b) == a`. `Rat` division is exact rational division.

---

## 2. Explicit Purity Boundary (`pure fn` vs. `fn`)

Enforced statically by `typecheck.cpp` **before** bytecode or C11 emission:

A function marked `pure fn`:
1. May **only** call other `pure fn` functions.
2. May **not** use `f64` literals, variables, parameters, return types, or casts.
3. May **not** perform console I/O (`print`, `println`), file I/O, networking, environment access, randomness, or wall-clock reads.
4. May **not** mutate global state (v1 has no mutable globals).
5. Produces bit-identical results on `mathvm` (`.mxb`) **and** C11 native (`math build`).

A normal `fn` has full access to `f64`, I/O, and OS utilities for everyday scripts, benchmarks, and plotting/reporting.

---

## 3. Execution Backend A: `mathvm` & `.mxb` Bytecode (`math run`)

- `mathc` compiles type-checked `.math` AST to **MathLang Executable Bytecode (`.mxb`)**:
  - Header: `magic = "MXB1"`, `abi_version = 1`, `flags = 0`, `const_pool`, `func_table` (each tagged `is_pure: u8`), `code_bytes`.
  - Register/stack VM in portable C++20 with checked arithmetic, dynamic `Int`/`Rat` handles, and optional deterministic instruction budget.
- Purpose: fast edit-run loop (`math run file.math`) with zero external C compiler invocation needed.
- **Trust boundary:** `.mxb` is **NOT** `.mpb`. `.mxb` is never passed to `libmathv`.

---

## 4. Execution Backend B: C11 Transpiler + `mathrt.h` (`math build`)

- `mathc` lowers the exact same type-checked AST to readable, warning-clean C11 source referencing a single lightweight runtime header `compiler/src/codegen_c/runtime/mathrt.h`.
- Invokes the detected host C compiler (`gcc`, `clang`, or `cl`) with `-std=c11 -O2` to emit a standalone native executable.
- `mathrt.h` provides:
  - Dynamic arbitrary-precision `ml_int` (base-$2^{32}$ limbs for portable 64-bit intermediate products without `__int128` dependency on MSVC!) with checked allocation.
  - Exact normalized `ml_rat` (`gcd` via binary Stein algorithm).
  - Checked `ml_i64_add/sub/mul/div/mod` and `ml_u64_*` helpers that trap identically to `mathvm`.
  - Bounds-checked `ml_array` and immutable UTF-8 `ml_string`.
  - Standard I/O helpers (`ml_println`, `ml_read_file`, `ml_write_file`) exposed **only** to impure `fn`.
- **Parity guarantee:** Phase 2 exit gate runs the same test suite through both `math run` and `math build` and asserts byte-for-byte identical stdout and exit codes.

---

## 5. The Witness Bridge (Fast Computation → Verified Proof)

How MathLang gets native speed *without* inflating Layer 0's trusted core:

1. An untrusted `.math` program (e.g., `std/gps` sieve or Diophantine search) runs via `math run` or native `math build` at full C speed to discover candidate witnesses (factors, quotients, proof hints, counterexamples).
2. The compiler/elaborator converts the witness into elementary Layer 0 derivation steps (`.mpb`) referencing only `std/core` / `std/math` / `std/gps` definitions and theorems.
3. The resulting `.mpb` is submitted to **both** `libmathv-c` and `libmathv-rs`.
4. **Rule:** A witness computed by `.math` has **zero** formal authority until both frozen kernels return `MATHV_VERDICT_ACCEPT` with identical `VerifyReceipt`.
