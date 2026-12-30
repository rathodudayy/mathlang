# `MathIR` v0.1 Specification (Semantic Lifting Layer)

`MathIR` lives strictly in **untrusted Layer 1** (`compiler/src/mathir/`) and sits between external proof-assistant exports (Lean 4 `lean4export` NDJSON v3.1.0, Metamath `set.mm`) and ordinary native MathLang (`.mspec` / `.math`). Frozen Layer 0 (`kernel/`) never sees Lean syntax, universe levels, typeclass dictionaries, or `MathIR` JSON.

---

## 1. Four-Stage Lifting Architecture

```mermaid
flowchart LR
    A["External Export\nLean 4 NDJSON v3.1.0\nor Metamath set.mm"] --> B["Strict Reader\n(reject BOM, empty,\nsorryAx, unsafe, val==type)"]
    B --> C["MathIR v0.1 AST\n(.mathir.json)\n+ Concept Map"]
    C --> D["Emitter & Re-Synthesizer\nlifted.mspec + lifted.math\n(no HAdd/OfNat/mdata)"]
    D --> E["Frozen Layer 0\nlibmathv-c + libmathv-rs\n+ libmathv.wasm"]
```

1. **Strict Reader (`lean_reader.cpp`, `mm_lifter.cpp`):**
   - Validates NDJSON v3.1.0 framing (`meta` header required, `format.version` `3.x.x`, zero UTF-8 BOM, zero invalid lines).
   - Guards against the upstream `lean4export` exit-0 panic bug: rejects any 0-declaration dump or missing `--targets` entry loudly.
   - Hard-rejects untrusted axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`), `isUnsafe: true`, `safety: "unsafe"|"partial"`, and mutated `thm` records where `value == type`.
2. **Minimal De-Leaned `MathIR` AST (`mathir_ast.hpp`):**
   - Node kinds: `Var`, `Sym`, `LitNat`, `App`, `Lam`, `Forall`, `Eq`, `Let`, and **`Island`**.
   - Every declaration records `source_system`, `source_name`, `source_axioms`, `kind`, `params`, `hyps`, `concl`, `lift_status` (`native` | `hybrid_island` | `unsupported`), and `islands[]`.
3. **Declarative Concept Map (`bridges/lean_to_mathlang.map.json`):**
   - Explicit `drop_args` / `drop_tail` / `arity` rules erase typeclass plumbing (`HAdd.hAdd`, `HMul.hMul`, `HPow.hPow`, `Add.add`, `Mul.mul`, `Pow.pow`, `OfNat.ofNat`, `Expr.mdata`, `ULift.up`/`down`, `id`) while mapping core symbols (`Nat`, `Prop`, `Eq`, `And`, `Or`, `Not`, `Iff`, `Nat.zero`, `Nat.succ`).
   - **Never drops unknown constants silently:** any unmapped constant becomes an explicit `Island` node, marking its declaration `hybrid_island`.
   - **Bridge Obligations (`bridges/lean_nat_bridge.mspec` + `.math`):** Machine-checked proofs confirming MathLang's native `std/core/nat` definitions satisfy the exact Lean `Nat` recursor equations (`Nat.add_zero`, `Nat.add_succ`, `Nat.mul_zero`, `Nat.mul_succ`, `Nat.zero_add`, `Nat.mul_one`).
4. **Emitter & Proof Re-Synthesizer (`emitter.cpp`):**
   - Emits readable textbook `.mspec` + `.math` free of `HAdd.hAdd`, `HMul.hMul`, `OfNat.ofNat`, `instHAdd`, `mdata`, and `ULift`.
   - Tracks `dead_lemmas_pruned` and re-synthesizes native proofs (`apply imp_self`, `symm`, `refl`, `nat_ring`) verified through frozen `libmathv-c` and `libmathv-rs` (plus `libmathv.wasm` spot checks). Never invents axioms or `sorry`.

---

## 2. Cross-Frontend Structural Convergence

Both `math lift-lean` and `math lift-mm` lower core logical statements into identical `MathIR` shapes. For example, Lean's `imp_self_demo (p : Prop) : p -> p` and Metamath's `id $p |- ( ph -> ph )` both emit `(p: Prop) |- p ==> p`, producing the exact same alpha-normalized SHA-256 `theorem_hash` inside frozen `libmathv` (matching `std/core/logic.imp_self`).

---

## 3. CLI Reference

```powershell
# Lift Lean 4 NDJSON v3.1.0 into MathIR + native MathLang + dual-verified .mpb
.\math.exe lift-lean <export.ndjson> --map bridges/lean_to_mathlang.map.json --out <dir> [--targets a,b,...] [--json]

# Lift Metamath slice into MathIR + native MathLang (convergence check)
.\math.exe lift-mm <slice.mm> --out <dir> [--targets id,idi,...] [--json]
```

Outputs inside `<dir>`:
- `lifted.mathir.json` (intermediate IR + erasure stats + island list)
- `lifted.mspec` and `lifted.math` (clean native MathLang)
- `lift_report.json` (source axioms vs native axioms, C11/Rust status, gas, bytes, `theorem_hash`)
- `bundles/*.mspb` and `bundles/*.mpb` (standalone Layer 0 verification artifacts)

---

## 4. Honest Limits

`MathIR` removes syntactic, universe, `mdata`, and typeclass bloat, **not** mathematical depth:
- Polymorphic `Sort u` declarations (such as Lean `Init`'s universe-polymorphic `Eq.symm`, `Eq.trans`, or `id`) stay honestly tagged `hybrid_island` because MathLang `v0.3.0`'s `std/core` is first-order monomorphic (`Nat`, `Prop`).
- Large Mathlib analytic proofs (e.g., complex analysis, measure theory, `Finset`) cannot be lifted natively until matching native `std/` domains (`Real`, `Complex`, `Finset`, finite sums) exist with machine-checked bridge specs.
- Even when a theorem lifts cleanly from Lean `propext` (for example via `ac_rfl`), the source axiom list is preserved in `lift_report.json`, while the native MathLang proof must independently clear frozen Layer 0 using only declared `std/core` axioms.
