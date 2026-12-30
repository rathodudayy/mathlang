# MathLang Independent Sentinel (`sentinel/`)

This directory is **Lock 2** around frozen Layer 0 (`kernel/`). While Layer 0 verifies the mathematical soundness of each `.mpb` proof, Sentinel independently checks everything *around* Layer 0 using zero external dependencies (plain Node.js).

## Golden Rule

**Feature, refactor, and AI-assisted build runs must leave `sentinel/` untouched.**

After any change, run:

```powershell
node sentinel/sentinel.js --strict
```

When you intentionally improve a baseline (for example, shrinking an axiom set or increasing `set.mm` coverage), **tighten `policy.lock.json` downward** in its own dedicated policy commit. Never raise a ceiling or weaken a negative control just to make a build pass.

## What `sentinel/sentinel.js` Audits (6 Checks)

1. **Cryptographic Layer 0 Lock:** Verifies exact SHA-256 hash and byte size (never timestamps) of `mathv_abi.h`, `mathv_c.c`, `lib.rs`, and the 52 KB `studio/wasm/libmathv.wasm` on every platform (plus prebuilt local `libmathv-c.a` and `mathv-rs.exe` on non-CI Windows).
2. **Axiom Budget & Notebook Drift Audit:** Checks all `124` theorems across all `10` `std/` modules against their pinned `transitive_axiom_count` and exact `transitive_axiom_hashes` ceiling. Compares `.mnb` notebook proofs against their declared `use` module's matching `theorem_hash` side-by-side (`direct_ax`, `trans_ax`, `bytes`, `gas`), failing in `--strict` mode if any extra axiom appears.
3. **Cold Uncached 3-Way Replay:** Runs in a fresh isolated temp directory (never reusing `.mathlang/store/`), asserting exact receipt parity (`verdict`, `error_code`, `error_offset`, `spec_hash`, `theorem_hash`, `proof_hash`, `axiom_hashes`, `dependency_hashes`, `step_gas_used`, `byte_size`) across `math verify` (C11), `mathv-rs` (Rust), and `studio/wasm/libmathv.wasm`.
4. **`import_mm` Zero-Skip, Fidelity & DAG-Closure Audit:** Re-runs `math import-mm` into a temp folder and enforces `min_verified_count: 5340`, `skipped_dv == 0`, `skipped_syn == 0`, `skipped_other == 0`, and **`max_dangling_thrm_imp == 0`**. Verifies `25/25` seeded base theorems token-for-token against `examples/imported_mm/set_mm_prefix.mm` (inverting bound-first `MSP1` ordering), verifies all `61/61` specialized helpers (`__u_*`) 3-way across C11/Rust/WASM, confirms `cycles == 0` on the canonical first-verified-wins DAG, and runs a negative drop control confirming that removing one helper receipt fails DAG closure loudly.
5. **Mutation / Negative-Control Test ("Test the Tester"):** Intentionally sabotages valid inputs (1-bit flipped `.mpb`, forged `0 = 1`, circular cross-file `def` cycle, corrupted cached `.mpb` in store, `@mathml` `<script>` XSS payload, and Studio `../` traversal) and fails if any check accidentally accepts them.
6. **Notebook Empirical Wall Check:** Verifies every `examples/notebooks/*.mnb` bundle emits zero `.mpb` receipts for `test for` empirical cells and labels them explicitly as non-proofs (or counterexamples) in `manifest.json` and `report.html`.
