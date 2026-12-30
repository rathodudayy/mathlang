'use strict';
/**
 * Phase 3 Hard Exit Gate (tests/proof_tests/run_phase3_tests.js):
 *  1. Hash parity: `math hash` == `VerifyReceipt.spec_hash` & `theorem_hash` byte-for-byte
 *  2. 3-theorem DAG chain A -> B -> C (`unfold`, `apply`, `rw`, multi-step `calc`)
 *  3. Transitive axiom audit: C has direct_axiom_hashes=[] & direct_dependency_hashes=[hash(B)],
 *     while store-computed transitive_axiom_hashes contains hash(ax_test)!
 *  4. Negative security tests:
 *     - Bogus proof (0 = 1) fails elaboration and never writes to .mathlang/store/
 *     - 1-byte tampered .mpb fails `math verify` with exit 4 (REJECT)
 *     - Checking C in a fresh store missing B's verified receipt is rejected
 *     - Missing lemma / undeclared axiom rejected cleanly
 *  5. LaTeX def LHS fix check (`\mathrm{chamber}(s) := ...` and zero `^{{`)
 *  6. Standalone `math.exe` check (empty PATH without MSYS2 dir!)
 */
const fs = require('fs');
const path = require('path');
const { spawnSync } = require('child_process');

const ROOT = path.resolve(__dirname, '..', '..');
const EXE = process.platform === 'win32' ? '.exe' : '';
const MATH = path.join(ROOT, 'compiler', 'build', 'math' + EXE);
const TMP = path.join(__dirname, 'tmp');
const STORE = path.join(TMP, '.mathlang');
const EMPTY_STORE = path.join(TMP, '.mathlang_empty');

function run(args, opts = {}) {
  const env = opts.cleanPath
    ? (process.platform === 'win32'
        ? { SystemRoot: process.env.SystemRoot || 'C:\\Windows', PATH: 'C:\\Windows\\System32' }
        : { PATH: '/usr/bin:/bin' })
    : process.env;
  return spawnSync(MATH, args, { encoding: 'utf8', env });
}

function main() {
  fs.rmSync(TMP, { recursive: true, force: true });
  fs.mkdirSync(TMP, { recursive: true });
  let passed = 0;
  const ok = (m) => { passed++; console.log(`PASS [${passed}] ${m}`); };

  const specA = path.join(__dirname, 'thm_a.mspec'), mathA = path.join(__dirname, 'thm_a.math');
  const specB = path.join(__dirname, 'thm_b.mspec'), mathB = path.join(__dirname, 'thm_b.math');
  const specC = path.join(__dirname, 'thm_c.mspec'), mathC = path.join(__dirname, 'thm_c.math');

  // 0. Confirm standalone math.exe runs with NO MSYS2 directory in PATH
  const hAClean = run(['hash', specA, '--json'], { cleanPath: true });
  if (hAClean.status !== 0) throw new Error(`math.exe not standalone! status=${hAClean.status} err=${hAClean.stderr}`);
  ok('Standalone math.exe executes without MSYS2 on PATH');

  // 1. Check A -> B -> C DAG chain & hash parity
  const hA = JSON.parse(hAClean.stdout);
  const cA = run(['check', mathA, '--spec', specA, '--store', STORE, '--json']);
  if (cA.status !== 0) throw new Error(`check A failed: ${cA.stderr}\n${cA.stdout}`);
  const rA = JSON.parse(cA.stdout);
  const aThmHash = hA.declarations.find(d => d.name === 'sq_def').hash;
  if (rA.spec_hash !== hA.spec_hash || rA.theorem_hash !== aThmHash) throw new Error('Hash parity mismatch on A!');
  ok(`Theorem A ACCEPT & hash parity exact (spec=${rA.spec_hash.slice(0, 12)}, thm=${rA.theorem_hash.slice(0, 12)})`);

  const hB = JSON.parse(run(['hash', specB, '--json']).stdout);
  const axTestHash = hB.declarations.find(d => d.name === 'ax_test').hash;
  const cB = run(['check', mathB, '--spec', specB, '--store', STORE, '--json']);
  if (cB.status !== 0) throw new Error(`check B failed: ${cB.stderr}\n${cB.stdout}`);
  const rB = JSON.parse(cB.stdout);
  const bThmHash = hB.declarations.find(d => d.name === 'zero_sq_add').hash;
  if (rB.spec_hash !== hB.spec_hash || rB.theorem_hash !== bThmHash) throw new Error('Hash parity mismatch on B!');
  if (!rB.axiom_hashes.includes(axTestHash)) throw new Error('B direct axiom_hashes missing ax_test!');
  if (!rB.dependency_hashes.includes(aThmHash)) throw new Error('B direct dependency_hashes missing A!');
  ok(`Theorem B (calc + rw ax_test + apply A) ACCEPT & direct deps/axioms exact`);

  const hC = JSON.parse(run(['hash', specC, '--json']).stdout);
  const cC = run(['check', mathC, '--spec', specC, '--store', STORE, '--json']);
  if (cC.status !== 0) throw new Error(`check C failed: ${cC.stderr}\n${cC.stdout}`);
  const rC = JSON.parse(cC.stdout);
  const cThmHash = hC.declarations.find(d => d.name === 'wrapped_sq').hash;
  if (rC.spec_hash !== hC.spec_hash || rC.theorem_hash !== cThmHash) throw new Error('Hash parity mismatch on C!');
  if (rC.axiom_hashes.length !== 0) throw new Error(`Expected C direct axiom_hashes=[], got ${JSON.stringify(rC.axiom_hashes)}`);
  if (rC.dependency_hashes.length !== 1 || rC.dependency_hashes[0] !== bThmHash) throw new Error('C direct dependency_hashes != [hash(B)]!');
  if (!rC.transitive_axiom_hashes.includes(axTestHash)) throw new Error('Store transitive_axiom_hashes missed ax_test!');
  ok('Theorem C: direct_ax=[], direct_deps=[hash(B)], transitive_ax includes ax_test!');

  // 2. Disassemble B's .mpb and verify with math disasm
  const mpbBPath = path.join(STORE, 'store', 'mpb', rB.proof_hash.slice(0, 2), rB.proof_hash + '.mpb');
  const specBPath = path.join(STORE, 'store', 'spec', rB.spec_hash.slice(0, 2), rB.spec_hash + '.mspb');
  const disB = run(['disasm', mpbBPath, specBPath]);
  if (disB.status !== 0 || !disB.stdout.includes('APPLY_THM') || !disB.stdout.includes('APPLY_AXIOM')) {
    throw new Error(`disasm B failed: ${disB.stdout}\n${disB.stderr}`);
  }
  fs.writeFileSync(path.join(TMP, 'thm_b.disasm.txt'), disB.stdout);
  fs.writeFileSync(path.join(TMP, 'thm_c.receipt.json'), cC.stdout);
  ok('math disasm verified Theorem B .mpb (canonical MPB1 + APPLY_THM + APPLY_AXIOM)');

  // 3. Negative security tests
  // (a) Bogus 0 = 1 proof fails elaboration & does not write to store
  const bogusSpec = path.join(TMP, 'bogus.mspec');
  const bogusMath = path.join(TMP, 'bogus.math');
  fs.writeFileSync(bogusSpec, 'spec s; sort Prop : provable strict; sort Nat; term zero : Nat; term succ(n: Nat) : Nat; term eq(a: Nat, b: Nat) : Prop; infix 20 "=" => eq; axiom eq_refl(x: Nat) |- x = x; theorem zero_eq_one |- 0 = 1;\n');
  fs.writeFileSync(bogusMath, 'proof s.zero_eq_one |- 0 = 1 := by { refl; };\n');
  const rBogus = run(['check', bogusMath, '--spec', bogusSpec, '--store', EMPTY_STORE]);
  if (rBogus.status === 0 || fs.existsSync(EMPTY_STORE)) throw new Error('Bogus 0=1 proof should fail without writing to store!');
  ok('Bogus 0 = 1 proof rejected & nothing written to .mathlang/store/');

  // (b) Tampering 1 byte of stored .mpb causes math verify -> REJECT (exit 4)
  const tampered = Buffer.from(fs.readFileSync(mpbBPath));
  tampered[tampered.length - 1] ^= 0x01;
  const tampPath = path.join(TMP, 'tampered_b.mpb');
  fs.writeFileSync(tampPath, tampered);
  const rTamp = run(['verify', specBPath, tampPath]);
  if (rTamp.status !== 4 || !rTamp.stdout.includes('REJECT')) throw new Error(`Tampered .mpb not rejected! status=${rTamp.status} out=${rTamp.stdout}`);
  ok('1-byte tampered .mpb rejected by math verify (exit code 4)');

  // (c) Checking C in fresh store missing B's verified receipt fails cleanly
  const rMiss = run(['check', mathC, '--spec', specC, '--store', EMPTY_STORE]);
  if (rMiss.status === 0 || !rMiss.stderr.includes('missing verified dependency receipt')) {
    throw new Error(`Expected missing dependency receipt rejection, got status=${rMiss.status} err=${rMiss.stderr}`);
  }
  ok('Theorem C rejected when dependency B receipt is missing from store');

  // (d) Missing lemma / undeclared axiom rejected cleanly
  const missMath = path.join(TMP, 'miss.math');
  fs.writeFileSync(missMath, 'proof proof_tests.thm_c.wrapped_sq (s: Nat) |- wrap(s) = s * s := by { apply nonexistent_axiom; };\n');
  const rUnk = run(['check', missMath, '--spec', specC, '--store', EMPTY_STORE]);
  if (rUnk.status === 0) throw new Error('Missing lemma should fail!');
  ok('Missing lemma / undeclared axiom rejected cleanly');

  // 4. Verify Phase 2 LaTeX fix (`\mathrm{chamber}(s) :=` and zero `^{{`)
  const gpsSpec = path.join(ROOT, 'tests', 'lang_tests', 'gps_chamber_sample.mspec');
  const tex = run(['export', gpsSpec, '--latex']).stdout;
  if (!tex.includes('\\mathrm{chamber}(s) :=') || tex.includes('^{{')) {
    throw new Error(`LaTeX fix check failed:\n${tex}`);
  }
  ok('LaTeX def LHS renders \\mathrm{chamber}(s) := and zero redundant ^{{}} braces');

  console.log(`\nPhase 3 Exit Gate: ${passed}/${passed} checks PASSED.`);
}

main();
