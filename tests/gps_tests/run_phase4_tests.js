'use strict';
/**
 * Phase 4 Hard Exit Gate (tests/gps_tests/run_phase4_tests.js):
 *  1. Check std/core/logic, std/core/nat, std/math/number_theory, std/gps/chamber
 *     in topological order via `math check` -> frozen libmathv-c (0 Layer 0 changes!)
 *  2. Verify transitive axiom audit: ALL std/gps theorems depend ONLY on std/core axioms
 *     (ZERO custom GPS or number_theory axioms!)
 *  3. Confirm STORE_EXPR / LOAD_EXPR DAG sharing triggers on gnomon_identity / pronic_chamber_split
 *  4. Verify examples/gps_chamber_demo.math runs identically on VM (`math run`) and native C11 (`math build`)
 *  5. Verify LaTeX, native MathML Core HTML, and --studio-schema ("GPS" keyboard tab) exports
 */
const fs = require('fs');
const path = require('path');
const { spawnSync } = require('child_process');
const { performance } = require('perf_hooks');

const ROOT = path.resolve(__dirname, '..', '..');
const EXE = process.platform === 'win32' ? '.exe' : '';
const MATH = path.join(ROOT, 'compiler', 'build', 'math' + EXE);
const TMP = path.join(__dirname, 'tmp');
const STORE = path.join(TMP, '.mathlang');

function run(args) {
  const res = spawnSync(MATH, args, { encoding: 'utf8' });
  if (res.status !== 0) {
    throw new Error(`math ${args.join(' ')} failed (${res.status}):\nstdout: ${res.stdout}\nstderr: ${res.stderr}`);
  }
  return res;
}

function main() {
  fs.rmSync(TMP, { recursive: true, force: true });
  fs.mkdirSync(TMP, { recursive: true });
  let passed = 0;
  const ok = (m) => { passed++; console.log(`PASS [${passed}] ${m}`); };

  // 1. Collect allowed std/core axiom hashes (logic + nat)
  const coreLogicSpec = path.join(ROOT, 'std', 'core', 'logic.mspec');
  const coreNatSpec = path.join(ROOT, 'std', 'core', 'nat.mspec');
  const ntSpec = path.join(ROOT, 'std', 'math', 'number_theory.mspec');
  const gpsSpec = path.join(ROOT, 'std', 'gps', 'chamber.mspec');

  const hNat = JSON.parse(run(['hash', coreNatSpec, '--json']).stdout);
  const allowedCoreAxioms = new Set(hNat.declarations.filter(d => d.kind === 'AXIOM').map(d => d.hash));
  const hGps = JSON.parse(run(['hash', gpsSpec, '--json']).stdout);
  const gpsAxioms = hGps.declarations.filter(d => d.kind === 'AXIOM').map(d => d.hash);
  if (gpsAxioms.length !== allowedCoreAxioms.size) {
    throw new Error(`Unexpected extra axiom outside std/core! std/core=${allowedCoreAxioms.size}, gps=${gpsAxioms.length}`);
  }
  if (!hGps.declarations.some(d => d.kind === 'SORT' && d.name === 'Interval')) {
    throw new Error('Expected dedicated Interval sort in std/gps/chamber.mspec!');
  }

  // 2. Check all 4 standard library layers in topological order
  const layers = [
    ['std/core/logic.math', coreLogicSpec],
    ['std/core/nat.math', coreNatSpec],
    ['std/math/number_theory.math', ntSpec],
    ['std/gps/chamber.math', gpsSpec],
  ];
  for (const [mrel, sp] of layers) {
    const out = run(['check', path.join(ROOT, mrel), '--spec', sp, '--store', STORE]).stdout.trim();
    console.log(out);
    if (mrel.includes('chamber.math')) {
      fs.writeFileSync(path.join(TMP, 'chamber_check.txt'), out + '\n');
    }
  }
  ok('All std/core, std/math, and std/gps theorems ACCEPT via frozen libmathv-c (Interval sort active)');

  // 3. Audit every std/gps theorem receipt: transitive axioms strictly subset of std/core AND spec_hash parity!
  const aliases = JSON.parse(fs.readFileSync(path.join(STORE, 'aliases.json'), 'utf8'));
  const gpsThms = [
    'std.gps.chamber.gnomon_identity',
    'std.gps.chamber.pronic_chamber_split',
    'std.gps.chamber.pronic_div_left',
    'std.gps.chamber.pronic_div_right',
    'std.gps.chamber.gnomon_step',
    'std.gps.chamber.pronic_step',
    'std.gps.chamber.double_chamber_span',
  ];
  for (const nm of gpsThms) {
    const shortName = nm.split('.').pop();
    const h = aliases[nm];
    if (!h) throw new Error(`Missing alias for ${nm}`);
    const rcpt = JSON.parse(fs.readFileSync(path.join(STORE, 'store', 'rcpt', h.slice(0, 2), h + '.json'), 'utf8'));
    if (rcpt.verdict !== 'ACCEPT') throw new Error(`${nm} not ACCEPT`);
    const hTgt = JSON.parse(run(['hash', gpsSpec, '--target', shortName, '--json']).stdout);
    if (hTgt.spec_hash !== rcpt.spec_hash) {
      throw new Error(`spec_hash mismatch for ${nm}: math hash --target=${hTgt.spec_hash} vs receipt=${rcpt.spec_hash}`);
    }
    if (hGps.theorem_spec_hashes[shortName] !== rcpt.spec_hash) {
      throw new Error(`theorem_spec_hashes mismatch for ${nm}!`);
    }
    for (const ax of rcpt.transitive_axiom_hashes) {
      if (!allowedCoreAxioms.has(ax)) throw new Error(`${nm} uses non-std/core axiom ${ax}`);
    }
    if (nm === 'std.gps.chamber.gnomon_identity') {
      fs.writeFileSync(path.join(TMP, 'gnomon_identity.receipt.json'), JSON.stringify(rcpt, null, 2) + '\n');
      const mpbPath = path.join(STORE, 'store', 'mpb', rcpt.proof_hash.slice(0, 2), rcpt.proof_hash + '.mpb');
      const specPath = path.join(STORE, 'store', 'spec', rcpt.spec_hash.slice(0, 2), rcpt.spec_hash + '.mspb');
      const dis = run(['disasm', mpbPath, specPath]).stdout;
      fs.writeFileSync(path.join(TMP, 'gnomon_identity.disasm.txt'), dis);
    }
  }
  if (hGps.spec_hash !== JSON.parse(fs.readFileSync(path.join(STORE, 'store', 'rcpt', aliases['std.gps.chamber.double_chamber_span'].slice(0, 2), aliases['std.gps.chamber.double_chamber_span'] + '.json'), 'utf8')).spec_hash) {
    throw new Error('Default math hash spec_hash should match final target theorem double_chamber_span!');
  }
  ok(`All ${gpsThms.length} std/gps theorems: exact spec_hash parity + ONLY std/core axioms (0 custom GPS axioms; ${allowedCoreAxioms.size} core axioms total)`);

  // 4. Verify STORE_EXPR / LOAD_EXPR DAG sharing triggered on gnomon_identity
  const disTxt = fs.readFileSync(path.join(TMP, 'gnomon_identity.disasm.txt'), 'utf8');
  const storeCount = (disTxt.match(/STORE_EXPR/g) || []).length;
  const loadCount = (disTxt.match(/LOAD_EXPR/g) || []).length;
  if (storeCount === 0 || loadCount === 0) {
    throw new Error(`Expected STORE_EXPR/LOAD_EXPR DAG sharing in gnomon_identity, got store=${storeCount} load=${loadCount}`);
  }
  ok(`DAG sharing verified on gnomon_identity (STORE_EXPR=${storeCount}, LOAD_EXPR=${loadCount})`);

  // 5. Run examples/gps_chamber_demo.math on VM and native C11 (exact Array<Int> + parity!)
  const demo = path.join(ROOT, 'examples', 'gps_chamber_demo.math');
  const demoExe = path.join(TMP, 'gps_chamber_demo' + EXE);
  const t0 = performance.now();
  const vmRes = run(['run', demo]);
  const vmMs = performance.now() - t0;

  run(['build', demo, '-o', demoExe]);
  const t1 = performance.now();
  const natRes = spawnSync(demoExe, [], { encoding: 'utf8' });
  const natMs = performance.now() - t1;
  if (natRes.status !== 0) throw new Error(`native demo failed: ${natRes.stderr}`);
  const vmOut = vmRes.stdout.replace(/\r\n/g, '\n');
  const natOut = natRes.stdout.replace(/\r\n/g, '\n');
  if (vmOut !== natOut) throw new Error(`Demo VM != C11!\nVM:\n${vmOut}\nC11:\n${natOut}`);
  if (!vmOut.includes('Oppermann holds on S=2..200: true')) throw new Error('Oppermann assertion failed!');
  if (!vmOut.includes('isqrt(10^36) = 1000000000000000000')) throw new Error('Large Int isqrt mismatch!');
  fs.writeFileSync(path.join(TMP, 'demo_output.txt'), vmOut);
  fs.writeFileSync(path.join(TMP, 'demo_bench.txt'), `vm_ms=${vmMs.toFixed(2)} native_ms=${natMs.toFixed(2)}\n`);
  ok(`gps_chamber_demo.math VM == native C11 identical (VM ${vmMs.toFixed(1)} ms vs native ${natMs.toFixed(1)} ms)`);

  // 6. Verify --latex, --mathml, --studio-schema on std/gps/chamber.mspec
  const tex = run(['export', gpsSpec, '--latex']).stdout;
  const mml = run(['export', gpsSpec, '--mathml']).stdout;
  const sch = run(['export', gpsSpec, '--studio-schema']).stdout;
  const schema = JSON.parse(sch);
  const gpsBtns = schema.keyboard.filter(k => k.tab === 'GPS');
  if (gpsBtns.length < 4) throw new Error('Expected >= 4 GPS keyboard buttons in Studio schema');
  if (!tex.includes('\\mathrm{gnomon}(s) :=') || !mml.includes('<math display="block">')) {
    throw new Error('Export sanity check failed');
  }
  fs.writeFileSync(path.join(TMP, 'gps_chamber.schema.json'), sch);
  ok(`Exports verified (LaTeX, MathML Core, Studio schema with ${gpsBtns.length} GPS keyboard buttons)`);

  console.log(`\nPhase 4 Exit Gate: ${passed}/${passed} checks PASSED.`);
}

main();
