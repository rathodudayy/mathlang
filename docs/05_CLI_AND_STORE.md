# 05 - Unified CLI, Content-Addressed Store & External-Adapter Boundary

**Status:** Phase 0 Frozen Spec (v1) · **Scope:** Local tooling today; zero blockchain/P2P code

---

## 1. Unified `math` CLI

| Command | Behavior | Exit Codes |
|---|---|---|
| `math run <file.math>` | Type-check, enforce `pure fn` boundary, compile to `.mxb`, run on `mathvm` | `0` ok, `1` compile/type/purity error, `2` runtime trap |
| `math build <file.math> -o <out>` | Type-check, transpile to C11 + `mathrt.h`, invoke local C compiler (`gcc`/`clang`/`cl`) | `0` ok, `1` compile error, `3` host C compiler error |
| `math export <file.mspec\|.math> --latex` | Emit publication-ready LaTeX (arXiv/Zenodo compatible) using `@latex` templates & notations | `0` ok, `1` parse/type error |
| `math export <file.mspec\|.math> --mathml` | Emit standalone HTML5 + native **MathML Core** (zero JS required to read) | `0` ok, `1` parse/type error |
| `math export <file.mspec\|.math> --studio-schema` | Emit canonical JSON schema of symbols, precedence, `@latex`, `@kbd` templates, hashes & MathJSON mapping | `0` ok, `1` parse/type error |
| `math export <file.mspec\|.math> --mathjson` | Emit structured MathJSON array for theorems/defs (round-trip bridge) | `0` ok, `1` parse/type error |
| `math from-mathjson <expr.json> --spec <file.mspec>` | Deterministically translate a structured MathJSON tree into canonical MathLang syntax (fail-closed) | `0` ok, `1` unknown/ambiguous node |
| `math check <file.math> [--spec file.mspec]` | *(Phase 3)* Elaborate proofs → canonical `.mpb`, persist in `.mathlang/store/`, dual-verify with `libmathv-c` + `libmathv-rs` | `0` dual-accept, `1` error, `4` reject, `5` divergence |
| `math verify <spec.mspb> <proof.mpb> [--json] [--limits file.json]` | Invoke frozen `libmathv-c` (& `libmathv-rs` when installed) directly with canonical `MSP1` `spec_bytes`, emit `VerifyReceipt` | `0` dual-accept, `4` reject, `5` divergence |
| `math hash <file.mspec> [--json]` | Compute and print structural SHA-256 hashes (presentation metadata `@latex`/`@mathml`/`@kbd` strictly stripped!) | `0` ok, `1` parse/type error |
| `math disasm <proof.mpb>` | Decode and display `.mpb` header, direct `dep_hashes[]`, direct `axiom_hashes[]`, opcodes, and gas | `0` valid framing, `4` malformed |
| `math test` | Run legacy exploit regression suite, dual-kernel differential fuzzing, non-malleability bit-flips, VM-vs-C11 parity, and export/round-trip tests | `0` all pass, non-zero on failure |

---

## 2. Local Content-Addressed Proof-DAG (`.mathlang/store/`)

Inspired by Unison's structural store, MathLang decouples human-friendly names from immutable content:

```text
.mathlang/
├── manifest.json          # Mutable human index: "std.gps.chamber.gnomon_diff" -> "<sha256>"
└── store/
    ├── obj/<hh>/<sha256>  # Immutable canonical serialized declarations (sorts/terms/defs/axioms/thms)
    ├── mpb/<hh>/<sha256>  # Immutable canonical .mpb proof bytes (keyed by proof_hash)
    └── rcpt/<hh>/<sha256> # Cached VerifyReceipt JSON (keyed by proof_hash + abi_version)
```
*(Sharded by first two hex chars `<hh>` for filesystem performance.)*

### Store Trust & Transitive Axiom Closure (Outside Layer 0!)
Layer 0 (`libmathv`) **never** trusts self-reported transitive axioms inside an untrusted `.mpb`. It verifies and outputs **only**:
- `axiom_hashes[]`: **direct** axioms invoked via `APPLY_AXIOM`.
- `dependency_hashes[]`: **direct** imported theorems invoked via `APPLY_THM`.

`.mathlang/store/` computes the **full transitive axiom closure** recursively when accepting a proof `P`:
1. Every `D_i` in `P.receipt.dependency_hashes[]` **must** already have an accepted `VerifyReceipt` stored in `store/rcpt/` (or be verified recursively before `P` is committed).
2. `transitive_axioms(P) = union(P.receipt.axiom_hashes, transitive_axioms(D_i) for each D_i)`.
3. Renaming a local theorem or moving a `.math` file never breaks stored hashes because `def`/`axiom`/`theorem` hashes are alpha-normalized and name-free.

---

## 3. Canonical JSON `VerifyReceipt` Schema

Emitted by `math verify --json` and `math check --json` (fixed key order, lowercase 64-char hex SHA-256, no trailing whitespace, LF newline):

```json
{
  "verdict": "ACCEPT",
  "error_code": 0,
  "error_name": "MATHV_OK",
  "error_offset": 0,
  "kernel_abi_version": 1,
  "kernels_agreed": true,
  "spec_hash": "<64-hex>",
  "theorem_hash": "<64-hex>",
  "proof_hash": "<64-hex>",
  "axiom_hashes": ["<64-hex>"],
  "dependency_hashes": ["<64-hex>"],
  "step_gas_used": 42,
  "byte_size": 196
}
```
*(Canonical comparison across `libmathv-c` and `libmathv-rs` ignores `kernel_id` and requires exact byte-for-byte equality on every other field, including `error_code`, `error_offset`, and `step_gas_used`. `axiom_hashes` and `dependency_hashes` in a Layer 0 receipt are strictly **direct**; `math check` additionally reports store-computed `transitive_axiom_hashes` separately outside Layer 0.)*

---

## 4. Thin External-Adapter Boundary (Future-Proofing Without Protocol Code)

Any external system - a CI pipeline, a university theorem archive, a bounty platform, or a future decentralized consensus/coin ledger - can snap directly around MathLang **without modifying syntax, `mathc`, `.mpb`, or Layer 0**:

```text
+-------------------------------------------------------------------+
|  External Adapter Shell (CI / Registry / Future Ledger - NOT here)|
|    - Problem Contracts: pins (expected_spec_hash, theorem_hash,   |
|      allowed_axiom_hashes[], VerifyLimits)                        |
|    - Commit-Reveal: binds SHA-256(proof_bytes || submitter_id)    |
|    - Flaw Canaries: pins FALSE theorem_hash or checks k_c != k_rs |
|    - Royalties / Citations: walks receipt.dependency_hashes[]     |
+------------------------------+------------------------------------+
                               |  calls pure function over bytes
                               v
+-------------------------------------------------------------------+
|  Frozen Layer 0 ABI (mathv_abi.h / WASM exports)                  |
|    libmathv-c (C11, zero malloc/IO)  &  libmathv-rs (Rust no_std) |
|    input : (mpb_bytes, expected_spec_hash, limits, arena)         |
|    output: deterministic VerifyReceipt                            |
+-------------------------------------------------------------------+
```

### Contract Guarantees Exported to Any Outer Shell
1. **Pure determinism:** Identical `(mpb_bytes, expected_spec_hash, strict_flags, limits)` always yields the identical `VerifyReceipt` across x86-64, ARM64, Windows, Linux, macOS, and WASM.
2. **Exact gas metering:** `step_gas_used` and `byte_size` enable deterministic fee/resource capping without wall-clock timeouts.
3. **Complete axiom visibility:** An adapter enforces "zero custom axioms" simply by checking `receipt.axiom_hashes ⊆ contract.allowed_axiom_hashes`.
4. **Native Proof-DAG links:** `receipt.dependency_hashes[]` exposes the exact canonical hashes imported by the proof for dependency graphs, concept promotion metrics, or citation tracking.
5. **Native divergence/soundness alarm:** Running `libmathv-c` and `libmathv-rs` side-by-side makes `receipt_c != receipt_rs` or `ACCEPT` on a pinned `FALSE` `theorem_hash` an instant machine-checkable flaw trigger.

---

## 5. Planned Phase 5: `studio/` - MathLang Studio (Spec Only)

Offline web/desktop textbook editor built strictly **on top** of Phases 1–4 with zero Layer 0 changes:

- **Input widget:** MIT-licensed **MathLive** (`<math-field>`) providing clickable visual math editing (powers, fractions, quantifiers, intervals).
- **Auto-generated keyboard tabs:** Loads JSON emitted by `math export <spec.mspec> --studio-schema` so every new `std/gps` symbol tagged with `@kbd(tab=..., label=..., template=...)` automatically appears as a clickable button.
- **Unambiguous bridge:** Editor serializes expressions as structured **MathJSON** (never raw LaTeX string guessing) → translated via `math from-mathjson --spec <file.mspec>` into canonical MathLang AST.
- **Live offline verification:** Compiles `.mpb` and executes `libmathv-c.wasm` / `libmathv-rs.wasm` in-browser to show instant green `VerifyReceipt` badges, direct axiom lists, and step gas counts.
- **Textbook view:** Renders verified specs/proofs via `math export --mathml` (native MathML Core) and exports papers via `math export --latex`.
