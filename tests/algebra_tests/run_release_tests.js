'use strict';
/**
 * Release Test Suite (tests/algebra_tests/run_release_tests.js):
 *  - Verifies ALL new v0.1.0 std/algebra modules (`structures`, `equational`, `ring`)
 *    and expanded `std/math/number_theory` + `std/gps/chamber` via dual C11 + Rust kernels
 *  - Verifies Monoid theorem (`monoid_id_unique`) uses ZERO Group inverse axioms
 *  - Verifies Equational implication theorems (`eq_const_implies_assoc`, etc.) use ZERO law_assoc/law_comm axioms
 *  - Verifies ALL 3 new examples (`pythagorean_explorer`, `equational_explorer`, `collatz_exact`)
 *    produce byte-for-byte identical output on VM (`math run`) and native C11 (`math build`)
 */
const fs = require('fs');
const os = require('os');
const path = require('path');
const { spawnSync } = require('child_process');
const { performance } = require('perf_hooks');

const ROOT = path.resolve(__dirname, '..', '..');
const EXE = process.platform === 'win32' ? '.exe' : '';
const MATH = path.join(ROOT, 'compiler', 'build', 'math' + EXE);
const TMP = fs.mkdtempSync(path.join(os.tmpdir(), 'mathlang-rel-'));

function run(args) {
  const res = spawnSync(MATH, args, { encoding: 'utf8', cwd: ROOT });
  if (res.status !== 0) {
    throw new Error(`math ${args.join(' ')} failed (${res.status}):\nstdout: ${res.stdout}\nstderr: ${res.stderr}`);
  }
  return res;
}

function main() {
  let passed = 0;
  const ok = (m) => { passed++; console.log(`PASS [${passed}] ${m}`); };
  const store = path.join(TMP, '.mathlang');

  try {
    // 1. Dual-verify ALL 9 std/ modules in topological order
    const modules = [
      ['std/core/logic.math', 'std/core/logic.mspec', 3],
      ['std/core/nat.math', 'std/core/nat.mspec', 20],
      ['std/algebra/structures.math', 'std/algebra/structures.mspec', 6],
      ['std/algebra/equational.math', 'std/algebra/equational.mspec', 5],
      ['std/algebra/countermodels.math', 'std/algebra/countermodels.mspec', 5],
      ['std/algebra/ring.math', 'std/algebra/ring.mspec', 11],
      ['std/algebra/identities.math', 'std/algebra/identities.mspec', 54],
      ['std/math/number_theory.math', 'std/math/number_theory.mspec', 7],
      ['std/gps/chamber.math', 'std/gps/chamber.mspec', 7],
      ['std/gps/auto_identities.math', 'std/gps/auto_identities.mspec', 6],
    ];
    let totalThms = 0;
    for (const [mRel, sRel, expectedCount] of modules) {
      const out = run(['check', path.join(ROOT, mRel), '--spec', path.join(ROOT, sRel), '--store', store]).stdout;
      const lines = out.trim().split(/\r?\n/).filter(l => l.startsWith('ACCEPT '));
      if (lines.length !== expectedCount) {
        throw new Error(`${mRel}: expected ${expectedCount} ACCEPT lines, got ${lines.length}:\n${out}`);
      }
      for (const l of lines) {
        if (!l.includes('C11: ACCEPT') || !l.includes('Rust: ACCEPT')) {
          throw new Error(`Dual-kernel ACCEPT missing on line: ${l}`);
        }
      }
      totalThms += lines.length;
    }
    ok(`All ${totalThms}/124 theorems across 10 std/ modules passed C11: ACCEPT | Rust: ACCEPT`);

    // 2. Axiom isolation audit: Monoid uses 0 inverse axioms; Equational non-semigroup uses 0 law_assoc/law_comm
    const aliases = JSON.parse(fs.readFileSync(path.join(store, 'aliases.json'), 'utf8'));
    const readRcpt = (name) => {
      const h = aliases[name];
      if (!h) throw new Error(`Missing alias: ${name}`);
      return JSON.parse(fs.readFileSync(path.join(store, 'store', 'rcpt', h.slice(0, 2), h + '.json'), 'utf8'));
    };
    const hStruct = JSON.parse(run(['hash', path.join(ROOT, 'std/algebra/structures.mspec'), '--json']).stdout);
    const invMulHash = hStruct.declarations.find(d => d.name === 'inv_mul').hash;
    const mulInvHash = hStruct.declarations.find(d => d.name === 'mul_inv').hash;
    const rMonoid = readRcpt('std.algebra.structures.monoid_id_unique');
    if (rMonoid.transitive_axiom_hashes.includes(invMulHash) || rMonoid.transitive_axiom_hashes.includes(mulInvHash)) {
      throw new Error('monoid_id_unique must NOT depend on Group inverse axioms!');
    }
    const hEq = JSON.parse(run(['hash', path.join(ROOT, 'std/algebra/equational.mspec'), '--json']).stdout);
    const assocHash = hEq.declarations.find(d => d.name === 'law_assoc').hash;
    const commHash = hEq.declarations.find(d => d.name === 'law_comm').hash;
    const rEqConst = readRcpt('std.algebra.equational.eq_const_implies_assoc');
    const rEqMed = readRcpt('std.algebra.equational.eq_medial_from_comm_assoc');
    if (rEqConst.transitive_axiom_hashes.includes(assocHash) || rEqConst.transitive_axiom_hashes.includes(commHash)) {
      throw new Error('eq_const_implies_assoc must NOT depend on law_assoc or law_comm!');
    }
    if (!rEqMed.transitive_axiom_hashes.includes(assocHash) || !rEqMed.transitive_axiom_hashes.includes(commHash)) {
      throw new Error('eq_medial_from_comm_assoc MUST report law_assoc and law_comm!');
    }
    ok('Axiom isolation verified (Monoid excludes Group inverses; Equational grid isolates exact laws)');

    // 3. VM vs Native C11 parity on all 3 new standalone examples
    const examples = [
      ['pythagorean_explorer.math', 'Big triple check (m=10^12, n=10^12-1): true'],
      ['equational_explorer.math', 'Countermodels (comm+assoc => medial): 0'],
      ['collatz_exact.math', 'collatz(2^100 - 1): steps=1465 peak=1030755041464022662072922259531242545404215044000'],
    ];
    for (const [ex, sentinel] of examples) {
      const src = path.join(ROOT, 'examples', ex);
      const exe = path.join(TMP, ex.replace('.math', EXE));
      const t0 = performance.now();
      const vm = run(['run', src]).stdout.replace(/\r\n/g, '\n');
      const vmMs = performance.now() - t0;
      run(['build', src, '-o', exe]);
      const t1 = performance.now();
      const natRes = spawnSync(exe, [], { encoding: 'utf8' });
      const natMs = performance.now() - t1;
      if (natRes.status !== 0) throw new Error(`Native ${ex} failed: ${natRes.stderr}`);
      const nat = natRes.stdout.replace(/\r\n/g, '\n');
      if (vm !== nat) throw new Error(`${ex} VM != C11!\nVM:\n${vm}\nC11:\n${nat}`);
      if (!vm.includes(sentinel)) throw new Error(`${ex} missing expected output '${sentinel}'`);
      ok(`${ex} VM == native C11 identical (VM ${vmMs.toFixed(1)} ms vs native ${natMs.toFixed(1)} ms)`);
    }

    console.log(`\nRelease v0.1.0 Library & Examples Gate: ${passed}/${passed} checks PASSED.`);
  } finally {
    fs.rmSync(TMP, { recursive: true, force: true });
  }
}

main();
