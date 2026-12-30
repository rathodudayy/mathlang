'use strict';
/**
 * Cross-Kernel Verification Harness for Imported Metamath `set.mm` Theorems:
 *  - Verifies 100% of imported (mspb, mpb) bundles in `out/manifest.json` through
 *    BOTH compiled C11 (`fuzz_driver_c.exe`) and compiled Rust (`fuzz_driver_rs.exe`).
 *  - Spot-checks the 20 largest proofs directly in `studio/wasm/libmathv.wasm`.
 *  - Asserts ZERO disagreements on verdict, error_code, error_offset, step_gas_used,
 *    byte_size, and all cryptographic hashes.
 */
const fs = require('fs');
const os = require('os');
const path = require('path');
const vm = require('vm');
const { spawnSync } = require('child_process');

const ROOT = path.resolve(__dirname, '..', '..');
const MATH = path.join(ROOT, 'compiler', 'build', 'math.exe');
const MM_SRC = path.join(__dirname, 'set_mm_prefix.mm');
let OUT_DIR = path.join(__dirname, 'out');
let BUNDLES_DIR = path.join(OUT_DIR, 'bundles');
const DRIVER_C = path.join(ROOT, 'tests', 'kernel_fuzz', 'build', 'fuzz_driver_c.exe');
const DRIVER_RS = path.join(ROOT, 'tests', 'kernel_fuzz', 'build', 'fuzz_driver_rs.exe');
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

function main() {
  let tmpGen = null;
  let manPath = path.join(OUT_DIR, 'manifest.json');
  if (!fs.existsSync(manPath)) {
    tmpGen = fs.mkdtempSync(path.join(os.tmpdir(), 'mathlang-mm-'));
    OUT_DIR = tmpGen;
    BUNDLES_DIR = path.join(OUT_DIR, 'bundles');
    manPath = path.join(OUT_DIR, 'manifest.json');
    const imp = spawnSync(MATH, ['import-mm', MM_SRC, '--out', OUT_DIR, '--limit', '1000'], { encoding: 'utf8', cwd: ROOT });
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
    env: { ...process.env, PATH: RUST_DIR + path.delimiter + (process.env.PATH || '') },
  });
  const msR = Date.now() - t1;
  if (rC.status !== 0 || rR.status !== 0) {
    throw new Error(`Driver exit error: C=${rC.status} RS=${rR.status}`);
  }
  const lC = rC.stdout.toString('utf8').trimEnd().split('\n');
  const lR = rR.stdout.toString('utf8').trimEnd().split('\n');
  let diffs = 0, accepted = 0;
  for (let i = 0; i < items.length; i++) {
    const c = lC[i].trim(), r = lR[i].trim();
    if (c.startsWith('1 ')) accepted++;
    if (c !== r || !c.startsWith('1 ')) {
      if (diffs < 5) console.error(`MISMATCH on ${items[i].label}\n  C : ${c}\n  RS: ${r}`);
      diffs++;
    }
  }
  if (diffs !== 0 || accepted !== items.length) {
    throw new Error(`Imported set.mm dual verification failed: accepted=${accepted}/${items.length}, diffs=${diffs}`);
  }

  // Spot-check the 20 largest proofs directly on studio/wasm/libmathv.wasm
  const top20 = [...items].sort((a, b) => b.mpb.length - a.mpb.length).slice(0, 20);
  const wv = loadWasm();
  const tW = Date.now();
  for (const it of top20) {
    const wr = wv.verifyBytes(it.spec, it.mpb);
    if (wr.verdict !== 'ACCEPT' || wr.spec_hash !== it.meta.spec_hash ||
        wr.theorem_hash !== it.meta.theorem_hash || wr.proof_hash !== it.meta.proof_hash ||
        wr.step_gas_used !== it.meta.gas || wr.byte_size !== it.meta.bytes) {
      throw new Error(`WASM mismatch on ${it.label}: ${JSON.stringify(wr)}`);
    }
  }
  const msW = Date.now() - tW;

  console.log(`set.mm dual verify        : ${accepted}/${items.length} ACCEPT | 0 diffs | C11=${msC} ms, Rust=${msR} ms`);
  console.log(`set.mm WASM top-20 largest: 20/20 EXACT (max ${top20[0].mpb.length} B, '${top20[0].label}') in ${msW} ms`);
  console.log(`set.mm compression        : ${man.total_mpb_bytes} B (raw ${man.total_raw_bytes} B) | avg_gas=${man.avg_gas} | import=${man.theorems_per_sec.toFixed(1)} thm/s`);
  } finally {
    if (tmpGen) fs.rmSync(tmpGen, { recursive: true, force: true });
  }
}

main();
