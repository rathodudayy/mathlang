# MathLang Independent Sentinel (`sentinel/`)

This directory is **Lock 2** around frozen Layer 0 (`kernel/`). While Layer 0 verifies the mathematical soundness of each `.mpb` proof, Sentinel independently audits everything *around* Layer 0 using zero external dependencies (plain Node.js).

## Golden Rule

**Feature, refactor, and AI-assisted build runs must leave `sentinel/` untouched.**

After any change, run:

```powershell
git diff sentinel/
node sentinel/sentinel.js --strict
```

When you intentionally improve a baseline (for example, reducing `std/gps` axiom counts in a future release), **tighten `policy.lock.json` downward** in its own dedicated policy commit. Never raise a ceiling or edit a negative control just to make a build turn green.

## What `sentinel/sentinel.js` Audits (6 Checks)

1. **Cryptographic Layer 0 Lock:** Verifies exact SHA-256 hash and byte size (never timestamps) of `mathv_abi.h`, `mathv_c.c`, `libmathv-c.a`, `lib.rs`, `mathv-rs.exe`, and `libmathv.wasm`.
2. **Axiom Budget & Notebook Drift Audit:** Checks every theorem across all 9 `std/` modules against its pinned `transitive_axiom_count` and exact `transitive_axiom_hashes` ceiling. Compares notebook proofs (`.mnb`) against matching `std/` `theorem_hash` entries side-by-side (`direct_ax`, `trans_ax`, `bytes`, `gas`) and flags extra axioms explicitly (`--strict` treats extra axioms as failure).
3. **Cold Uncached 3-Way Replay:** Runs in a fresh isolated temp directory (never reusing `.mathlang/store/`), asserting exact receipt parity (`verdict`, `error_code`, `error_offset`, `spec_hash`, `theorem_hash`, `proof_hash`, `axiom_hashes`, `dependency_hashes`, `step_gas_used`, `byte_size`) across `math verify` (C11), `mathv-rs.exe` (Rust), and `studio/wasm/libmathv.wasm`.
4. **`import_mm` Zero-Skip & Statement Fidelity Audit:** Re-runs `math import-mm` into a temp folder, checks `skipped_dv == 0`, `skipped_syn == 0`, `skipped_other <= 1`, and independently parses 25 seeded theorems directly from `examples/imported_mm/set_mm_prefix.mm` to assert exact token-for-token equality against the emitted binary `.mspb` `THRM` declarations.
5. **Mutation / Negative-Control Test ("Test the Tester"):** Sabotages valid inputs (1-bit flipped `.mpb`, forged `0 = 1`, single-line circular `def` cycle, corrupted cached `.mpb` in store, `@mathml` `<script>` XSS payload, and Studio `../` traversal) and fails if any check accidentally accepts them.
6. **Notebook Empirical Wall Check:** Verifies every `examples/notebooks/*.mnb` bundle places zero `.mpb` receipts on `test for` empirical cells and labels them explicitly as non-proofs (or counterexamples) in `manifest.json` and `report.html`.
