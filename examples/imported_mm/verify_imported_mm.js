'use strict';
/**
 * Cross-Kernel Verification Harness for Imported Metamath `set.mm` Theorems:
 *  - Verifies 100% of imported (mspb, mpb) bundles in `out/manifest.json` through
 *    BOTH compiled C11 (`fuzz_driver_c.exe`) and compiled Rust (`fuzz_driver_rs.exe`).
 *  - Spot-checks the 30 largest proofs directly in `studio/wasm/libmathv.wasm`.
 *  - Asserts ZERO disagreements on verdict, error_code, error_offset, step_gas_used,
 *    byte_size, and all cryptographic hashes.
 */
const fs = require('fs');
const os = require('os');
const path = require('path');
const vm = require('vm');
const { spawnSync } = require('child_process');

const ROOT = path.resolve(__dirname, '..', '..');
const EXE = process.platform === 'win32' ? '.exe' : '';
const MATH = path.join(ROOT, 'compiler', 'build', 'math' + EXE);
const MM_SRC = path.join(__dirname, 'set_mm_prefix.mm');
let OUT_DIR = path.join(__dirname, 'out');
let BUNDLES_DIR = path.join(OUT_DIR, 'bundles');
const DRIVER_C = path.join(ROOT, 'tests', 'kernel_fuzz', 'build', 'fuzz_driver_c' + EXE);
const DRIVER_RS = path.join(ROOT, 'tests', 'kernel_fuzz', 'build', 'fuzz_driver_rs' + EXE);
const RUST_DIR = path.join(ROOT, 'kernel', 'mathv-rs', 'target', 'release');
const WASM_PATH = path.join(ROOT, 'studio', 'wasm', 'libmathv.wasm');

function encodeBatch(items) {
  const chunks = [];
  for (const it of items) {
    const hdr = Buffer.alloc(36);
    hdr.writeUInt32LE(it.spec.length, 0);
    hdr.writeUInt32LE(it.mpb.length, 4);
    hdr.writeBigUInt64LE(16n * 1024n * 1024n, 8);
    hdr.writeBigUInt64LE(10000000n, 16);
    hdr.writeUInt32LE(4096, 24);
    hdr.writeBigUInt64LE(4n * 1024n * 1024n, 28);
    chunks.push(hdr, it.spec, it.mpb);
  }
  return Buffer.concat(chunks);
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

function parseDriverLine(line) {
  const p = line.trim().split(' ');
  const thmHash = p[6];
  const axHashes = p[9] === '-' ? [] : p[9].split(',');
  const dpHashes = p[11] === '-' ? [] : p[11].split(',');
  return { verdict: Number(p[0]), err: Number(p[1]), thmHash, axHashes, dpHashes };
}

function checkDagClosure(nodes) {
  // Content-addressed Proof-DAG: keep the FIRST verified proof for each unique theorem_hash
  // (e.g., pm2.21 before its alias axin2), while checking dangling edges across ALL proofs.
  const byHash = new Map();
  for (const n of nodes) if (!byHash.has(n.theorem_hash)) byHash.set(n.theorem_hash, n);
  let dangling = 0;
  const danglingEdges = [];
  for (const n of nodes) {
    for (const dh of n.deps) {
      if (!byHash.has(dh)) {
        dangling++;
        if (danglingEdges.length < 10) danglingEdges.push(`${n.label} -> ${dh.slice(0, 12)}`);
      }
    }
  }
  // 3-color DFS cycle check on the canonical first-verified-wins DAG
  const color = new Map(); // 0=unvisited, 1=visiting, 2=done
  let cycles = 0;
  let cycleSample = '';
  const dfs = (h) => {
    const c = color.get(h) || 0;
    if (c === 1) { cycles++; if (!cycleSample) cycleSample = (byHash.get(h)?.label || h.slice(0, 12)); return; }
    if (c === 2) return;
    color.set(h, 1);
    const node = byHash.get(h);
    if (node) {
      for (const dh of node.deps) if (byHash.has(dh)) dfs(dh);
    }
    color.set(h, 2);
  };
  for (const h of byHash.keys()) if ((color.get(h) || 0) === 0) dfs(h);
  return { dangling, danglingEdges, cycles, cycleSample, uniqueHashes: byHash.size };
}

function countMsp1UnifiedAxioms(mspBuf) {
  let pos = 12;
  const ru = () => { let v = 0, s = 0; while (1) { const b = mspBuf[pos++]; v += (b & 0x7f) * Math.pow(2, s); if (!(b & 0x80)) return v; s += 7; } };
  const skipE = () => { const t = mspBuf[pos++]; if (t === 0) ru(); else { ru(); const n = ru(); for (let i = 0; i < n; i++) skipE(); } };
  const nd = ru();
  let axCount = 0;
  for (let i = 0; i < nd; i++) {
    const k = mspBuf[pos++];
    if (k === 1) { pos++; const l = ru(); pos += l; }
    else if (k === 2) { ru(); pos += 8; const pc = ru(); for (let j = 0; j < pc; j++) { pos++; ru(); pos += 8; } const l = ru(); pos += l; }
    else if (k === 4 || k === 5 || k === 6) {
      if (k === 4) axCount++;
      const bc = ru(); for (let j = 0; j < bc; j++) { pos++; ru(); pos += 8; }
      const hc = ru(); for (let j = 0; j < hc; j++) skipE(); skipE();
    }
  }
  return axCount;
}

function main() {
  let tmpGen = null;
  let manPath = path.join(OUT_DIR, 'manifest.json');
  if (!fs.existsSync(manPath)) {
    tmpGen = fs.mkdtempSync(path.join(os.tmpdir(), 'mathlang-mm-'));
    OUT_DIR = tmpGen;
    BUNDLES_DIR = path.join(OUT_DIR, 'bundles');
    manPath = path.join(OUT_DIR, 'manifest.json');
    const imp = spawnSync(MATH, ['import-mm', MM_SRC, '--out', OUT_DIR, '--limit', '6000'], { encoding: 'utf8', cwd: ROOT });
    if (imp.status !== 0) {
      fs.rmSync(tmpGen, { recursive: true, force: true });
      throw new Error(`math import-mm failed (${imp.status}):\n${imp.stdout}\n${imp.stderr}`);
    }
  }
  try {
  const man = JSON.parse(fs.readFileSync(manPath, 'utf8'));
  const items = man.theorems.map((t) => ({
    label: t.label,
    meta: t,
    spec: fs.readFileSync(path.join(BUNDLES_DIR, t.file + '.mspb')),
    mpb: fs.readFileSync(path.join(BUNDLES_DIR, t.file + '.mpb')),
  }));

  const payload = encodeBatch(items);
  const t0 = Date.now();
  const rC = spawnSync(DRIVER_C, [], { input: payload, maxBuffer: 64 * 1024 * 1024 });
  const msC = Date.now() - t0;
  const t1 = Date.now();
  const rR = spawnSync(DRIVER_RS, [], {
    input: payload, maxBuffer: 64 * 1024 * 1024,
    env: {
      ...process.env,
      PATH: RUST_DIR + path.delimiter + (process.env.PATH || ''),
      LD_LIBRARY_PATH: RUST_DIR + path.delimiter + (process.env.LD_LIBRARY_PATH || ''),
    },
  });
  const msR = Date.now() - t1;
  if (rC.status !== 0 || rR.status !== 0) {
    throw new Error(`Driver exit error: C=${rC.status} RS=${rR.status}`);
  }
  const lC = rC.stdout.toString('utf8').trimEnd().split('\n');
  const lR = rR.stdout.toString('utf8').trimEnd().split('\n');
  let diffs = 0, accepted = 0;
  const dagNodes = [];
  let extraAxioms = 0;
  for (let i = 0; i < items.length; i++) {
    const c = lC[i].trim(), r = lR[i].trim();
    if (c.startsWith('1 ')) accepted++;
    if (c !== r || !c.startsWith('1 ')) {
      if (diffs < 5) console.error(`MISMATCH on ${items[i].label}\n  C : ${c}\n  RS: ${r}`);
      diffs++;
    }
    const parsed = parseDriverLine(c);
    if (parsed.thmHash !== items[i].meta.theorem_hash) {
      throw new Error(`Receipt theorem_hash mismatch on ${items[i].label}: ${parsed.thmHash} vs ${items[i].meta.theorem_hash}`);
    }
    if (items[i].meta.is_helper && items[i].label.includes('__u_')) {
      const mspAx = countMsp1UnifiedAxioms(items[i].spec);
      if (mspAx !== parsed.axHashes.length && mspAx < parsed.axHashes.length) extraAxioms++;
    }
    dagNodes.push({
      label: items[i].label,
      is_helper: Boolean(items[i].meta.is_helper),
      theorem_hash: items[i].meta.theorem_hash,
      deps: parsed.dpHashes,
    });
  }
  if (diffs !== 0 || accepted !== items.length) {
    throw new Error(`Imported set.mm dual verification failed: accepted=${accepted}/${items.length}, diffs=${diffs}`);
  }

  // Full Proof-DAG closure audit (dangling_thrm_imp == 0, cycles == 0)
  const dag = checkDagClosure(dagNodes);
  const helpers = dagNodes.filter(n => n.is_helper);
  const baseCount = dagNodes.length - helpers.length;
  if (dag.dangling !== 0 || dag.cycles !== 0 || extraAxioms !== 0) {
    throw new Error(`Proof-DAG closure FAILED: dangling_thrm_imp=${dag.dangling} (${dag.danglingEdges.join(', ')}), cycles=${dag.cycles} (${dag.cycleSample}), extra_axioms=${extraAxioms}`);
  }
  // Negative control: removing one specialized helper receipt MUST fail DAG closure!
  if (helpers.length > 0) {
    const helperToDrop = helpers[0].theorem_hash;
    const dropped = dagNodes.filter(n => n.theorem_hash !== helperToDrop);
    const negDag = checkDagClosure(dropped);
    if (negDag.dangling === 0) {
      throw new Error(`DAG-closure negative control failed: dropping helper ${helpers[0].label} was not detected!`);
    }
  }

  // Spot-check the 30 largest proofs directly on studio/wasm/libmathv.wasm
  const top30 = [...items].sort((a, b) => b.mpb.length - a.mpb.length).slice(0, 30);
  const wv = loadWasm();
  const tW = Date.now();
  for (const it of top30) {
    const wr = wv.verifyBytes(it.spec, it.mpb);
    if (wr.verdict !== 'ACCEPT' || wr.spec_hash !== it.meta.spec_hash ||
        wr.theorem_hash !== it.meta.theorem_hash || wr.proof_hash !== it.meta.proof_hash ||
        wr.step_gas_used !== it.meta.gas || wr.byte_size !== it.meta.bytes) {
      throw new Error(`WASM mismatch on ${it.label}: ${JSON.stringify(wr)}`);
    }
  }
  const msW = Date.now() - tW;

  const specNonDv = man.theorems.reduce((s, t) => s + (t.spec_non_dv || 0), 0);
  const iPred = man.theorems.findIndex(t => t.label === 'mpg');
  const iZfc = man.theorems.findIndex(t => t.label === 'ax6ev' || t.label === 'eqid');
  const iSets = man.theorems.findIndex(t => t.label === 'ssrefl' || t.label === 'sseld' || t.label === 'abid');
  console.log(`set.mm dual verify        : ${accepted}/${items.length} ACCEPT | 0 diffs | C11=${msC} ms, Rust=${msR} ms`);
  console.log(`set.mm WASM top-30 largest: 30/30 EXACT (max ${top30[0].mpb.length} B, '${top30[0].label}') in ${msW} ms`);
  console.log(`set.mm DAG closure        : base_theorems=${baseCount} | specialized_helpers_verified=${helpers.length} | total_closed_proofs=${dagNodes.length} | dangling_thrm_imp=${dag.dangling} | cycles=${dag.cycles} | extra_axioms=${extraAxioms}`);
  console.log(`set.mm stats              : skipped(dv=${man.skipped_dv}, syn=${man.skipped_syn}, other=${man.skipped_other}) | spec_non_dv_instances=${specNonDv}`);
  console.log(`set.mm section markers    : prop~${iPred >= 0 ? iPred : '?'} | eq_pred_idx=${iZfc} | zfc_sets_idx=${iSets}`);
  console.log(`set.mm compression        : ${man.total_mpb_bytes} B (raw ${man.total_raw_bytes} B) | avg_gas=${man.avg_gas} | import=${man.theorems_per_sec.toFixed(1)} thm/s`);
  } finally {
    if (tmpGen) fs.rmSync(tmpGen, { recursive: true, force: true });
  }
}

main();
