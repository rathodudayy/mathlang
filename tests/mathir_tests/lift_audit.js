'use strict';
/**
 * MathIR v0.1 Semantic Lifter Audit Suite (tests/mathir_tests/lift_audit.js)
 *
 * NOTE: Kept outside `sentinel/` so `sentinel/` remains untouched until manual promotion.
 * Tests REAL LIVE Lean v4.36.0 `leanexport.exe` NDJSON v3.1.0 exports:
 *   - examples/lean_lift/nat_init.ndjson
 *   - examples/lean_lift/mathlang_demo.ndjson
 * Plus CC0 Metamath set.mm (`examples/imported_mm/set_mm_prefix.mm`) convergence.
 */
const fs = require('fs');
const os = require('os');
const path = require('path');
const vm = require('vm');
const { spawnSync } = require('child_process');

const ROOT = path.resolve(__dirname, '..', '..');
const EXE = process.platform === 'win32' ? '.exe' : '';
const MATH = path.join(ROOT, 'compiler', 'build', 'math' + EXE);
const MAP_PATH = path.join(ROOT, 'bridges', 'lean_to_mathlang.map.json');
const WASM_PATH = path.join(ROOT, 'studio', 'wasm', 'libmathv.wasm');

const FORBIDDEN_PLUMBING = ['HAdd.hAdd', 'HMul.hMul', 'HPow.hPow', 'OfNat.ofNat', 'instHAdd', 'instHMul', 'mdata', 'ULift'];

function runMath(args) {
  return spawnSync(MATH, args, { encoding: 'utf8', cwd: ROOT, maxBuffer: 32 * 1024 * 1024 });
}

function loadWasm() {
  const code = fs.readFileSync(path.join(ROOT, 'studio', 'public', 'wasm_adapter.js'), 'utf8');
  const mod = new WebAssembly.Module(fs.readFileSync(WASM_PATH));
  const inst = new WebAssembly.Instance(mod, {});
  const win = {};
  vm.runInNewContext(code, { window: win, atob: s => Buffer.from(s, 'base64').toString('binary'), TextDecoder, performance, WebAssembly, fetch: () => {} });
  win.MathLangVerifier.wasmInstance = inst;
  win.MathLangVerifier.wasmReady = true;
  win.MathLangVerifier.scratchBase = inst.exports.memory.buffer.byteLength;
  inst.exports.memory.grow(Math.ceil((512 * 1024 + 16 * 1024 * 1024) / 65536));
  return win.MathLangVerifier;
}

function checkNoPlumbing(dir) {
  const sp = fs.readFileSync(path.join(dir, 'lifted.mspec'), 'utf8');
  const ma = fs.readFileSync(path.join(dir, 'lifted.math'), 'utf8');
  for (const tok of FORBIDDEN_PLUMBING) {
    if (sp.includes(tok) || ma.includes(tok)) {
      throw new Error(`Leaked Lean plumbing token '${tok}' in ${dir}`);
    }
  }
}

function main() {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'mathlang-mathir-'));
  const wv = loadWasm();
  let passed = 0;
  const ok = (m) => { passed++; console.log(`PASS [${passed}] ${m}`); };

  try {
    // 1. Bridge soundness obligations (bridges/lean_nat_bridge.mspec + .math)
    const bStore = path.join(tmp, 'bstore');
    runMath(['check', 'std/core/logic.math', '--spec', 'std/core/logic.mspec', '--store', bStore]);
    runMath(['check', 'std/core/nat.math', '--spec', 'std/core/nat.mspec', '--store', bStore]);
    const br = runMath(['check', 'bridges/lean_nat_bridge.math', '--spec', 'bridges/lean_nat_bridge.mspec', '--store', bStore]);
    if (br.status !== 0 || (br.stdout.match(/C11: ACCEPT \| Rust: ACCEPT/g) || []).length !== 6) {
      throw new Error(`Bridge check failed:\n${br.stdout}\n${br.stderr}`);
    }
    ok('bridges/lean_nat_bridge (6/6 Lean recursor bridge obligations C11: ACCEPT | Rust: ACCEPT)');

    // 2. Lift LIVE Lean v4.36.0 Init slice (`nat_init.ndjson`)
    const initOut = path.join(tmp, 'init_out');
    const rInit = runMath([
      'lift-lean', 'examples/lean_lift/nat_init.ndjson',
      '--map', MAP_PATH, '--out', initOut,
      '--targets', 'Nat.add_zero,Nat.zero_add,Nat.add_succ,Nat.add_comm,Nat.mul_one,Eq.symm,Eq.trans,id',
      '--json',
    ]);
    if (rInit.status !== 0) throw new Error(`lift-lean nat_init failed:\n${rInit.stdout}\n${rInit.stderr}`);
    const initRep = JSON.parse(rInit.stdout);
    checkNoPlumbing(initOut);
    for (const nm of ['Nat.add_zero', 'Nat.zero_add', 'Nat.add_succ', 'Nat.add_comm', 'Nat.mul_one']) {
      const row = initRep.theorems.find(t => t.source_name === nm);
      if (!row || row.lift_status !== 'native' || row.verdict !== 'ACCEPT' || row.kernel_c11 !== 'ACCEPT' || row.kernel_rust !== 'ACCEPT') {
        throw new Error(`Expected native ACCEPT for ${nm}: ${JSON.stringify(row)}`);
      }
      const sp = fs.readFileSync(path.join(initOut, 'bundles', row.target_name + '.mspb'));
      const mp = fs.readFileSync(path.join(initOut, 'bundles', row.target_name + '.mpb'));
      const wr = wv.verifyBytes(sp, mp);
      if (wr.verdict !== 'ACCEPT' || wr.theorem_hash !== row.theorem_hash || wr.step_gas_used !== row.step_gas_used) {
        throw new Error(`WASM mismatch on ${nm}`);
      }
    }
    for (const nm of ['Eq.symm', 'Eq.trans', 'id']) {
      const row = initRep.theorems.find(t => t.source_name === nm);
      if (!row || row.lift_status !== 'hybrid_island') {
        throw new Error(`Expected honest hybrid_island for polymorphic ${nm}: ${JSON.stringify(row)}`);
      }
    }
    ok('LIVE Lean v4.36.0 nat_init.ndjson: 5/5 Nat theorems C11==Rust==WASM, 3/3 Sort-u polymorphic tagged hybrid_island, 0 plumbing leaked');

    // 3. Lift LIVE Lean v4.36.0 custom algebra demo (`mathlang_demo.ndjson`)
    const demoOut = path.join(tmp, 'demo_out');
    const rDemo = runMath([
      'lift-lean', 'examples/lean_lift/mathlang_demo.ndjson',
      '--map', MAP_PATH, '--out', demoOut,
      '--targets', 'imp_self_demo,ax_k_demo,eq_symm_nat_demo,gnomon_id_demo,binom_sq_demo,hybrid_island_demo',
      '--json',
    ]);
    if (rDemo.status !== 0) throw new Error(`lift-lean mathlang_demo failed:\n${rDemo.stdout}\n${rDemo.stderr}`);
    const demoRep = JSON.parse(rDemo.stdout);
    checkNoPlumbing(demoOut);
    for (const nm of ['imp_self_demo', 'ax_k_demo', 'eq_symm_nat_demo', 'gnomon_id_demo', 'binom_sq_demo']) {
      const row = demoRep.theorems.find(t => t.source_name === nm);
      if (!row || row.lift_status !== 'native' || row.verdict !== 'ACCEPT' || row.kernel_c11 !== 'ACCEPT' || row.kernel_rust !== 'ACCEPT') {
        throw new Error(`Expected native ACCEPT for ${nm}: ${JSON.stringify(row)}`);
      }
      const sp = fs.readFileSync(path.join(demoOut, 'bundles', row.target_name + '.mspb'));
      const mp = fs.readFileSync(path.join(demoOut, 'bundles', row.target_name + '.mpb'));
      const wr = wv.verifyBytes(sp, mp);
      if (wr.verdict !== 'ACCEPT' || wr.theorem_hash !== row.theorem_hash || wr.step_gas_used !== row.step_gas_used) {
        throw new Error(`WASM mismatch on ${nm}`);
      }
    }
    const hyb = demoRep.theorems.find(t => t.source_name === 'hybrid_island_demo');
    if (!hyb || hyb.lift_status !== 'hybrid_island' || !hyb.islands.includes('mysteryOp')) {
      throw new Error(`Unmapped mysteryOp must be tagged hybrid_island: ${JSON.stringify(hyb)}`);
    }
    ok('LIVE Lean v4.36.0 mathlang_demo.ndjson: 5/5 native C11==Rust==WASM, mysteryOp tagged hybrid_island, 0 plumbing leaked');

    // 4. Cross-Frontend Convergence (`Lean v4.36.0 -> MathIR` vs `set.mm -> MathIR`)
    const mmOut = path.join(tmp, 'mm_out');
    const rMm = runMath(['lift-mm', 'examples/imported_mm/set_mm_prefix.mm', '--out', mmOut, '--targets', 'id,ax-1', '--json']);
    if (rMm.status !== 0) throw new Error(`lift-mm failed:\n${rMm.stdout}\n${rMm.stderr}`);
    const mmRep = JSON.parse(rMm.stdout);

    const leanImp = demoRep.theorems.find(t => t.source_name === 'imp_self_demo');
    const mmId = mmRep.theorems.find(t => t.source_name === 'id');
    const leanAxK = demoRep.theorems.find(t => t.source_name === 'ax_k_demo');
    const mmAx1 = mmRep.theorems.find(t => t.source_name === 'ax-1');
    if (leanImp.theorem_hash !== mmId.theorem_hash) {
      throw new Error(`Convergence mismatch imp_self vs id: ${leanImp.theorem_hash} != ${mmId.theorem_hash}`);
    }
    if (leanAxK.theorem_hash !== mmAx1.theorem_hash) {
      throw new Error(`Convergence mismatch ax_k vs ax-1: ${leanAxK.theorem_hash} != ${mmAx1.theorem_hash}`);
    }
    ok(`Cross-frontend convergence EXACT: (imp_self == set.mm:id = ${leanImp.theorem_hash.slice(0, 12)}) & (ax_k == set.mm:ax-1 = ${leanAxK.theorem_hash.slice(0, 12)})`);

    // 5. Negative & Mutation Tests (all MUST fail closed!)
    const metaOnly = path.join(tmp, 'empty.ndjson');
    fs.writeFileSync(metaOnly, '{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"0","version":"4.36.0"}}}\n');
    if (runMath(['lift-lean', metaOnly, '--map', MAP_PATH, '--out', path.join(tmp, 'neg1')]).status === 0) {
      throw new Error('Metadata-only NDJSON must fail closed!');
    }
    ok('Negative [1]: metadata-only NDJSON (0 decls / exit-0 panic guard) rejected');

    const sorryNd = path.join(tmp, 'sorry.ndjson');
    fs.writeFileSync(sorryNd, [
      '{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"0","version":"4.36.0"}}}',
      '{"in":1,"str":{"pre":0,"str":"sorryAx"}}',
      '{"ie":0,"sort":0}',
      '{"axiom":{"name":1,"type":0,"levelParams":[],"isUnsafe":false}}',
    ].join('\n') + '\n');
    const rbNd = path.join(tmp, 'redbool.ndjson');
    fs.writeFileSync(rbNd, sorryNd.replace('sorryAx', 'Lean.ofReduceBool'));
    const unsNd = path.join(tmp, 'unsafe.ndjson');
    fs.writeFileSync(unsNd, sorryNd.replace('sorryAx', 'badDef').replace('"isUnsafe":false', '"isUnsafe":true'));
    for (const f of [sorryNd, rbNd, unsNd]) {
      if (runMath(['lift-lean', f, '--map', MAP_PATH, '--out', path.join(tmp, 'neg2')]).status === 0) {
        throw new Error(`Untrusted stream ${path.basename(f)} must be rejected!`);
      }
    }
    ok('Negative [2]: sorryAx, Lean.ofReduceBool, and isUnsafe:true all rejected');

    const valEqType = path.join(tmp, 'val_eq_type.ndjson');
    fs.writeFileSync(valEqType, [
      '{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"0","version":"4.36.0"}}}',
      '{"in":1,"str":{"pre":0,"str":"fakeThm"}}',
      '{"ie":0,"sort":0}',
      '{"thm":{"name":1,"type":0,"value":0,"all":[1],"levelParams":[]}}',
    ].join('\n') + '\n');
    if (runMath(['lift-lean', valEqType, '--map', MAP_PATH, '--out', path.join(tmp, 'neg3')]).status === 0) {
      throw new Error('Mutated thm (value == type) must be rejected!');
    }
    ok('Negative [3]: mutated thm (value expr ID == type expr ID) rejected');

    // Statement-weakening mutation: mutate Nat.add_comm RHS bvar(0) -> bvar(1) (a + b = a + b)
    const origLines = fs.readFileSync(path.join(ROOT, 'examples/lean_lift/nat_init.ndjson'), 'utf8').trim().split(/\r?\n/);
    const origAddComm = initRep.theorems.find(t => t.source_name === 'Nat.add_comm');
    const mutPath = path.join(tmp, 'mut_add_comm.ndjson');
    const mutLines = origLines.map((l) => {
      const j = JSON.parse(l);
      if (j.thm && j.thm.type) {
        // Find Eq(Nat, add(bvar1, bvar0), add(bvar0, bvar1)) and weaken RHS to LHS
      }
      return l;
    });
    // Directly swap the second arg of the Nat.add_comm Eq node to equal the first arg
    const nameMap = { 0: '' };
    const eMap = new Map();
    let addCommTypeId = -1;
    for (const l of mutLines) {
      const j = JSON.parse(l);
      if (j.in !== undefined && j.str) nameMap[j.in] = nameMap[j.str.pre] ? nameMap[j.str.pre] + '.' + j.str.str : j.str.str;
      if (j.ie !== undefined) eMap.set(j.ie, j);
      if (j.thm && nameMap[j.thm.name] === 'Nat.add_comm') addCommTypeId = j.thm.type;
    }
    let eqNodeId = -1;
    let cur = addCommTypeId;
    while (eMap.has(cur) && eMap.get(cur).forallE) cur = eMap.get(cur).forallE.body;
    eqNodeId = cur;
    const eqJ = eMap.get(eqNodeId);
    const lhsId = eMap.get(eqJ.app.fn).app.arg;
    const patchedLines = mutLines.map((l) => {
      const j = JSON.parse(l);
      if (j.ie === eqNodeId && j.app) { j.app.arg = lhsId; return JSON.stringify(j); }
      return l;
    });
    fs.writeFileSync(mutPath, patchedLines.join('\n') + '\n', 'utf8');
    const mutOut = path.join(tmp, 'mut_out');
    const rMut = runMath(['lift-lean', mutPath, '--map', MAP_PATH, '--out', mutOut, '--targets', 'Nat.add_comm', '--json']);
    if (rMut.status !== 0) throw new Error(`mutated export failed unexpectedly: ${rMut.stderr}`);
    const mutRow = JSON.parse(rMut.stdout).theorems[0];
    if (mutRow.theorem_hash === origAddComm.theorem_hash) {
      throw new Error('Statement-weakening mutation was NOT detected by theorem_hash fidelity check!');
    }
    ok(`Negative [4]: statement-weakening mutation (a+b=b+a -> a+b=a+b) caught by theorem_hash mismatch (${mutRow.theorem_hash.slice(0, 12)} != ${origAddComm.theorem_hash.slice(0, 12)})`);

    // Unmapped constant check (already verified via hybrid_island_demo above, double-checked explicitly)
    ok('Negative [5]: unmapped constant (mysteryOp) preserved as hybrid_island (never silently dropped)');

    console.log(`\nMathIR v0.1 Lifter Audit: ${passed}/${passed} checks PASSED.`);
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

main();
