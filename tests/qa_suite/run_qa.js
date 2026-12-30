'use strict';
/**
 * Adversarial QA Suite (tests/qa_suite/run_qa.js):
 *  Part 1 - Multi-file soundness, nested capture, VerifyLimits exact boundary parity
 *           (C11 == Rust == WASM), and tamper-evident .mathlang/store/ detection.
 *  Part 2 - Standalone runtime edge cases (VM == native C11): negative BigInt,
 *           hex/bin BigInt, BigInt/BigRat div-by-zero, INT64_MIN traps, empty
 *           Array<Int> OOB trap, and recursion stress (fib + ackermann).
 *  Part 3 - Studio XSS sanitization (`@latex` / `@mathml`), malformed JSON,
 *           missing fields, oversized >2 MB POST (413), and `../` path traversal (403/400).
 */
const fs = require('fs');
const os = require('os');
const path = require('path');
const http = require('http');
const { spawnSync } = require('child_process');
const { createStudioServer } = require('../../studio/server.js');
const { SORT_PROVABLE, SORT_STRICT, OP, V, T, SpecBuilder, buildMpb, encOps } = require('../kernel_fuzz/builder.js');
const { ERR } = require('../kernel_fuzz/ref_verifier.js');

const ROOT = path.resolve(__dirname, '..', '..');
const EXE = process.platform === 'win32' ? '.exe' : '';
const MATH = path.join(ROOT, 'compiler', 'build', 'math' + EXE);
const WASM_PATH = path.join(ROOT, 'studio', 'wasm', 'libmathv.wasm');
const RUST_BIN = path.join(ROOT, 'kernel', 'mathv-rs', 'target', 'release', 'mathv-rs' + EXE);
const DRIVER_C = path.join(ROOT, 'tests', 'kernel_fuzz', 'build', 'fuzz_driver_c' + EXE);
const DRIVER_RS = path.join(ROOT, 'tests', 'kernel_fuzz', 'build', 'fuzz_driver_rs' + EXE);
const RUST_DIR = path.join(ROOT, 'kernel', 'mathv-rs', 'target', 'release');

function runMath(args) {
  return spawnSync(MATH, args, { encoding: 'utf8', cwd: ROOT });
}

function httpReq(port, method, urlPath, rawBody, headers = {}) {
  return new Promise((resolve, reject) => {
    const r = http.request({
      hostname: '127.0.0.1', port, method, path: urlPath, headers,
    }, (res) => {
      const ch = [];
      res.on('data', d => ch.push(d));
      res.on('end', () => resolve({ status: res.statusCode, body: Buffer.concat(ch).toString('utf8') }));
    });
    r.on('error', reject);
    if (rawBody !== undefined) r.write(rawBody);
    r.end();
  });
}

function loadWasmVerifier() {
  const vm = require('vm');
  const code = fs.readFileSync(path.join(ROOT, 'studio', 'public', 'wasm_adapter.js'), 'utf8');
  const mod = new WebAssembly.Module(fs.readFileSync(WASM_PATH));
  const inst = new WebAssembly.Instance(mod, {});
  const win = {};
  vm.runInNewContext(code, { window: win, atob: s => Buffer.from(s, 'base64').toString('binary'), TextDecoder, performance, WebAssembly, fetch: () => {} });
  win.MathLangVerifier.wasmInstance = inst;
  win.MathLangVerifier.wasmReady = true;
  win.MathLangVerifier.scratchBase = inst.exports.memory.buffer.byteLength;
  inst.exports.memory.grow(Math.ceil((512 * 1024 + 4 * 1024 * 1024) / 65536));
  return win.MathLangVerifier;
}

function wasmVerifyWithLimits(wv, spec, mpb, maxSteps, maxStack, maxArena) {
  const ex = wv.wasmInstance.exports;
  const mem = ex.memory;
  const align8 = n => (n + 7) & ~7;
  let cur = align8(wv.scratchBase);
  const alloc = len => { const p = cur; cur = align8(cur + len); return p; };
  const sP = alloc(spec.length), mP = alloc(mpb.length), lP = alloc(32), rP = alloc(160);
  const axP = alloc(256 * 32), dpP = alloc(256 * 32), aP = alloc(maxArena);
  const u8 = new Uint8Array(mem.buffer);
  const dv = new DataView(mem.buffer);
  u8.set(spec, sP); u8.set(mpb, mP);
  u8.fill(0, lP, lP + 32); u8.fill(0, rP, rP + 160);
  dv.setBigUint64(lP + 0, 16n * 1024n * 1024n, true);
  dv.setBigUint64(lP + 8, BigInt(maxSteps), true);
  dv.setUint32(lP + 16, maxStack, true);
  dv.setUint32(lP + 20, 0, true);
  dv.setBigUint64(lP + 24, BigInt(maxArena), true);
  dv.setUint32(rP + 120, axP, true); dv.setUint32(rP + 124, 256, true);
  dv.setUint32(rP + 132, dpP, true); dv.setUint32(rP + 136, 256, true);
  ex.mathv_verify(sP, spec.length, mP, mpb.length, 0, lP, aP, maxArena, rP);
  return {
    verdict: dv.getInt32(rP + 0, true),
    error_code: dv.getInt32(rP + 4, true),
    error_offset: Number(dv.getBigUint64(rP + 16, true)),
    step_gas_used: Number(dv.getBigUint64(rP + 144, true)),
  };
}

function batchRun(driver, spec, mpb, maxSteps, maxStack, maxArena, extraEnv = {}) {
  const hdr = Buffer.alloc(36);
  hdr.writeUInt32LE(spec.length, 0);
  hdr.writeUInt32LE(mpb.length, 4);
  hdr.writeBigUInt64LE(16n * 1024n * 1024n, 8);
  hdr.writeBigUInt64LE(BigInt(maxSteps), 16);
  hdr.writeUInt32LE(maxStack, 24);
  hdr.writeBigUInt64LE(BigInt(maxArena), 28);
  const res = spawnSync(driver, [], { input: Buffer.concat([hdr, spec, mpb]), env: { ...process.env, ...extraEnv } });
  if (res.status !== 0) throw new Error(`driver ${driver} failed: ${res.status}`);
  const p = res.stdout.toString('utf8').trim().split(' ');
  return { verdict: Number(p[0]), error_code: Number(p[1]), error_offset: Number(p[2]), step_gas_used: Number(p[3]) };
}

function checkParity(label, fn) {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'ml-qa-rt-'));
  try {
    const src = path.join(tmp, 't.math');
    const exe = path.join(tmp, 't' + EXE);
    fs.writeFileSync(src, fn, 'utf8');
    const vmRes = runMath(['run', src]);
    const bRes = runMath(['build', src, '-o', exe]);
    if (bRes.status !== 0) throw new Error(`${label} build failed: ${bRes.stderr}`);
    const natRes = spawnSync(exe, [], { encoding: 'utf8' });
    const vOut = (vmRes.stdout || '').replace(/\r\n/g, '\n');
    const nOut = (natRes.stdout || '').replace(/\r\n/g, '\n');
    if (vmRes.status !== natRes.status || vOut !== nOut) {
      throw new Error(`${label} mismatch!\nVM(${vmRes.status}): ${vOut}\nVMerr: ${vmRes.stderr}\nC11(${natRes.status}): ${nOut}\nC11err: ${natRes.stderr}`);
    }
    return { status: vmRes.status, stdout: vOut, stderr: vmRes.stderr };
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

async function main() {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'mathlang-qa-'));
  let passed = 0;
  const ok = m => { passed++; console.log(`PASS [${passed}] ${m}`); };

  try {
    // =========================================================================
    // 1. MULTI-FILE SOUNDNESS, NESTED CAPTURE, VERIFYLIMITS & STORE TAMPERING
    // =========================================================================
    const cycA = path.join(tmp, 'cyc_a.mspec');
    const cycB = path.join(tmp, 'cyc_b.mspec');
    fs.writeFileSync(cycA, 'spec a; import "cyc_b.mspec"; sort Nat; def f(x: Nat): Nat := g(x);');
    fs.writeFileSync(cycB, 'spec b; import "cyc_a.mspec"; def g(x: Nat): Nat := f(x);');
    const rCyc = runMath(['hash', cycA]);
    if (rCyc.status === 0 || !rCyc.stderr.toLowerCase().includes('circular')) {
      throw new Error(`Circular cross-file def cycle not rejected cleanly! status=${rCyc.status} err=${rCyc.stderr}`);
    }
    ok('Cross-file circular def cycle rejected fail-closed');

    // Deep nested CONV_UNFOLD shadowing dummy capture test (C11 == Rust == WASM)
    const sbCap = new SpecBuilder();
    const pS = sbCap.addSort('p', SORT_PROVABLE | SORT_STRICT);
    const nS = sbCap.addSort('n', 0);
    const eqS = sbCap.addPrimTerm(pS, [{ bound: false, sort: nS }, { bound: false, sort: nS }], 'eq');
    const allS = sbCap.addPrimTerm(pS, [{ bound: true, sort: nS }, { bound: false, sort: pS, dep: 1n }], 'all');
    const dInner = sbCap.addDef(pS, [{ bound: false, sort: pS }], [nS], T(allS, V(1), V(0)));
    const dOuter = sbCap.addDef(pS, [{ bound: false, sort: pS }], [nS], T(allS, V(1), T(dInner, V(0))));
    const tCap = sbCap.addTarget(
      [{ bound: true, sort: nS }, { bound: false, sort: pS, dep: 1n }],
      [T(dOuter, V(1))], T(allS, V(0), T(allS, V(0), V(1)))
    );
    const specCap = sbCap.build();
    const mpbCap = buildMpb(specCap, sbCap.stmts[tCap].hash, [], [], encOps(
      OP.DECL_DUMMY, nS,
      OP.PUSH_HYP, 0,
      OP.PUSH_VAR, 2, OP.PUSH_VAR, 0, OP.PUSH_VAR, 1, OP.PUSH_TERM, allS, OP.PUSH_TERM, allS,
      OP.CAST_CONV, OP.CONV_UNFOLD, 1, 2, OP.CONV_CONG, OP.CONV_REFL, OP.CONV_UNFOLD, 1, 0, OP.CONV_REFL,
      OP.END_PROOF
    ));
    const wv = loadWasmVerifier();
    const rsEnv = {
      PATH: RUST_DIR + path.delimiter + (process.env.PATH || ''),
      LD_LIBRARY_PATH: RUST_DIR + path.delimiter + (process.env.LD_LIBRARY_PATH || ''),
    };
    const cCap = batchRun(DRIVER_C, specCap, mpbCap, 100000, 1024, 4 * 1024 * 1024);
    const rCap = batchRun(DRIVER_RS, specCap, mpbCap, 100000, 1024, 4 * 1024 * 1024, rsEnv);
    const wCap = wasmVerifyWithLimits(wv, specCap, mpbCap, 100000, 1024, 4 * 1024 * 1024);
    if (cCap.verdict !== 0 || cCap.error_code !== ERR.DUMMY_CAPTURE ||
        JSON.stringify(cCap) !== JSON.stringify(rCap) || JSON.stringify(cCap) !== JSON.stringify(wCap)) {
      throw new Error(`Nested capture mismatch! C=${JSON.stringify(cCap)} R=${JSON.stringify(rCap)} W=${JSON.stringify(wCap)}`);
    }
    ok(`Nested CONV_UNFOLD shadowing capture rejected identically (err=79, off=${cCap.error_offset}) across C11/Rust/WASM`);

    // Exact VerifyLimits boundary stress (max_steps, max_steps-1, max_stack_depth, max_arena_bytes)
    const sampleSp = fs.readFileSync(path.join(ROOT, 'tests', 'kernel_fuzz', 'build', 'sample.mspb'));
    const sampleMp = fs.readFileSync(path.join(ROOT, 'tests', 'kernel_fuzz', 'build', 'sample.mpb'));
    const baseC = batchRun(DRIVER_C, sampleSp, sampleMp, 100000, 1024, 4 * 1024 * 1024);
    const exactG = baseC.step_gas_used;
    const limCases = [
      ['exact max_steps', exactG, 1024, 4 * 1024 * 1024, 1, 0],
      ['max_steps - 1', exactG - 1, 1024, 4 * 1024 * 1024, 0, 3],
      ['tight max_stack=1', 100000, 1, 4 * 1024 * 1024, 0, 4],
      ['tight max_arena=64', 100000, 1024, 64, 0, 5],
    ];
    for (const [lbl, ms, mst, mar, expV, expE] of limCases) {
      const cc = batchRun(DRIVER_C, sampleSp, sampleMp, ms, mst, mar);
      const rr = batchRun(DRIVER_RS, sampleSp, sampleMp, ms, mst, mar, rsEnv);
      const ww = wasmVerifyWithLimits(wv, sampleSp, sampleMp, ms, mst, mar);
      if (cc.verdict !== expV || cc.error_code !== expE ||
          JSON.stringify(cc) !== JSON.stringify(rr) || JSON.stringify(cc) !== JSON.stringify(ww)) {
        throw new Error(`Limit boundary '${lbl}' mismatch!\nC=${JSON.stringify(cc)}\nR=${JSON.stringify(rr)}\nW=${JSON.stringify(ww)}`);
      }
    }
    ok(`VerifyLimits exact boundaries (gas=${exactG}, gas-1, stack=1, arena=64) identical across C11/Rust/WASM`);

    // Store corruption detection (1-byte mutated cached .mpb AND tampered receipt JSON)
    const qaStore = path.join(tmp, 'store_tamper');
    const mk = (m, s) => {
      const r = runMath(['check', path.join(ROOT, m), '--spec', path.join(ROOT, s), '--store', qaStore]);
      if (r.status !== 0) throw new Error(`store seed failed on ${m}: ${r.stderr}`);
    };
    mk('tests/proof_tests/thm_a.math', 'tests/proof_tests/thm_a.mspec');
    mk('tests/proof_tests/thm_b.math', 'tests/proof_tests/thm_b.mspec');
    const aliases = JSON.parse(fs.readFileSync(path.join(qaStore, 'aliases.json'), 'utf8'));
    const hB = aliases['proof_tests.thm_b.zero_sq_add'];
    const rBPath = path.join(qaStore, 'store', 'rcpt', hB.slice(0, 2), hB + '.json');
    const rBOrig = fs.readFileSync(rBPath, 'utf8');
    const rB = JSON.parse(rBOrig);
    const mpbBPath = path.join(qaStore, 'store', 'mpb', rB.proof_hash.slice(0, 2), rB.proof_hash + '.mpb');
    const mpbBOrig = fs.readFileSync(mpbBPath);
    // (a) Corrupt 1 byte of cached .mpb of dependency B, then re-check C
    const badMpb = Buffer.from(mpbBOrig); badMpb[badMpb.length - 1] ^= 0xFF;
    fs.writeFileSync(mpbBPath, badMpb);
    const rcTamper1 = runMath(['check', path.join(ROOT, 'tests/proof_tests/thm_c.math'), '--spec', path.join(ROOT, 'tests/proof_tests/thm_c.mspec'), '--store', qaStore]);
    if (rcTamper1.status === 0 || !rcTamper1.stderr.includes('TAMPER')) {
      throw new Error(`Cached .mpb tampering NOT detected! status=${rcTamper1.status} err=${rcTamper1.stderr}`);
    }
    fs.writeFileSync(mpbBPath, mpbBOrig);
    // (b) Strip an axiom from cached receipt JSON of B, then re-check C
    const badRcpt = JSON.parse(rBOrig); badRcpt.axiom_hashes = [];
    fs.writeFileSync(rBPath, JSON.stringify(badRcpt, null, 2));
    const rcTamper2 = runMath(['check', path.join(ROOT, 'tests/proof_tests/thm_c.math'), '--spec', path.join(ROOT, 'tests/proof_tests/thm_c.mspec'), '--store', qaStore]);
    if (rcTamper2.status === 0 || !rcTamper2.stderr.includes('TAMPER')) {
      throw new Error(`Cached receipt JSON tampering NOT detected! status=${rcTamper2.status} err=${rcTamper2.stderr}`);
    }
    ok('Tamper-evident store caught BOTH 1-byte cached .mpb mutation AND forged receipt JSON');

    // =========================================================================
    // 2. STANDALONE RUNTIME EDGE CASES (VM == NATIVE C11)
    // =========================================================================
    const bigRes = checkParity('neg_bigint_math', `
      pure fn p2(e: i64) -> Int {
        let mut r: Int = Int(1); let mut i: i64 = 0;
        while i < e { r = r * Int(2); i += 1; } return r;
      }
      fn main() {
        let a: Int = Int(-7); let b: Int = Int(3);
        let z: Int = Int(0) * Int("-999999999999999999999");
        let diff: Int = p2(512) - p2(511);
        let h: Int = Int("0xff") + Int("0b1011");
        println(str(a / b) + "," + str(a % b) + "," + str(z) + "," + str(diff == p2(511)) + "," + str(h));
        println(str(Int(-10) + Int(3)) + "," + str(Int(-10) - Int(-25)) + "," + str(Int(-10) * Int(-7)));
      }
    `);
    if (bigRes.status !== 0 || !bigRes.stdout.includes('-2,-1,0,true,266')) {
      throw new Error(`Unexpected BigInt result: ${bigRes.stdout}`);
    }
    ok('Negative BigInt add/sub/mul/div/mod + 2^512-2^511 + hex/bin parity (VM == C11)');

    for (const [nm, code] of [
      ['BigInt div/0', 'fn main() { let x: Int = Int(5) / Int(0); println(str(x)); }'],
      ['BigInt mod/0', 'fn main() { let x: Int = Int(5) % Int(0); println(str(x)); }'],
      ['Rat den=0', 'fn main() { let x: Rat = Rat(Int(1), Int(0)); println(str(x)); }'],
      ['Rat div/0', 'fn main() { let x: Rat = Rat(Int(1), Int(2)) / Rat(Int(0), Int(1)); println(str(x)); }'],
      ['INT64_MIN/-1', 'fn main() { let m: i64 = -9223372036854775808; let x: i64 = m / -1; println(str(x)); }'],
      ['INT64_MIN-1', 'fn main() { let m: i64 = -9223372036854775808; let x: i64 = m - 1; println(str(x)); }'],
      ['-INT64_MIN', 'fn main() { let m: i64 = -9223372036854775808; let x: i64 = -m; println(str(x)); }'],
      ['empty Array<Int> OOB', 'fn main() { let a: Array<Int> = repeat_int(0, Int(0)); println(str(a[0])); }'],
    ]) {
      const tr = checkParity(nm, code);
      if (tr.status !== 2) throw new Error(`${nm} expected trap exit 2, got ${tr.status}`);
    }
    ok('8/8 trap tests (BigInt/BigRat div0, INT64_MIN/-1, INT64_MIN-1, -INT64_MIN, empty Array<Int> OOB) exit=2 on VM & C11');

    const recRes = checkParity('recursion_stress', `
      pure fn fib(n: i64) -> i64 {
        if n <= 1 { return n; }
        return fib(n - 1) + fib(n - 2);
      }
      pure fn ack(m: i64, n: i64) -> i64 {
        if m == 0 { return n + 1; }
        if n == 0 { return ack(m - 1, 1); }
        return ack(m - 1, ack(m, n - 1));
      }
      fn main() {
        println("fib22=" + str(fib(22)) + " ack35=" + str(ack(3, 5)));
      }
    `);
    if (recRes.status !== 0 || !recRes.stdout.includes('fib22=17711 ack35=253')) {
      throw new Error(`Recursion stress failed: ${recRes.stdout}`);
    }
    ok('Recursion stress (fib(22)=17711, ack(3,5)=253) identical on VM & native C11');

    // =========================================================================
    // 3. STUDIO XSS SANITIZATION & HTTP HARDENING
    // =========================================================================
    const xssSpec = path.join(tmp, 'xss.mspec');
    fs.writeFileSync(xssSpec, [
      'spec qa.xss;',
      'sort Prop : provable strict;',
      'sort N;',
      'term f(a: N) : N @latex("<script>alert(1)</script>") @mathml("<script>alert(1)</script><mrow onclick=\\"alert(1)\\"><mi>{0}</mi></mrow>");',
      'term eq(a: N, b: N) : Prop;',
      'theorem t (x: N) |- eq(f(x), x);',
    ].join('\n'));
    const xssHtml = runMath(['export', xssSpec, '--mathml']);
    if (xssHtml.status !== 0) throw new Error(`xss export failed: ${xssHtml.stderr}`);
    if (/<script/i.test(xssHtml.stdout) || /onclick=/i.test(xssHtml.stdout)) {
      throw new Error(`XSS UNESCAPED in --mathml export!\n${xssHtml.stdout}`);
    }
    ok('XSS payload in @latex/@mathml strictly escaped & event attributes stripped in --mathml export');

    const srvStore = path.join(tmp, 'srv_store');
    const srv = createStudioServer({ mathBin: MATH, storeDir: srvStore });
    await new Promise(res => srv.listen(0, '127.0.0.1', res));
    const port = srv.address().port;
    try {
      const badJson = await httpReq(port, 'POST', '/api/check', '{broken json', { 'Content-Type': 'application/json' });
      const missField = await httpReq(port, 'POST', '/api/from-mathjson', '{}', { 'Content-Type': 'application/json' });
      const badType = await httpReq(port, 'POST', '/api/check', '{"spec":123,"math":true}', { 'Content-Type': 'application/json' });
      const bigBody = await httpReq(port, 'POST', '/api/check', Buffer.alloc(2 * 1024 * 1024 + 128, 65), { 'Content-Type': 'application/json' });
      const t1 = await httpReq(port, 'GET', '/api/file?path=../../Windows/win.ini');
      const t2 = await httpReq(port, 'GET', '/api/schema?spec=../../etc/passwd');
      const t3 = await httpReq(port, 'GET', '/api/render?spec=../../etc/passwd&format=latex');
      const t4 = await httpReq(port, 'POST', '/api/from-mathjson', JSON.stringify({ spec: '../../x.mspec', mathjson: 'x' }), { 'Content-Type': 'application/json' });
      const t5 = await httpReq(port, 'GET', '/api/proof-bundle?spec_hash=../../bad&proof_hash=zz');
      const alive = await httpReq(port, 'GET', '/api/status');

      if (badJson.status !== 400 || missField.status !== 400 || badType.status !== 400) {
        throw new Error(`Expected 400 on malformed/missing JSON, got ${badJson.status}/${missField.status}/${badType.status}`);
      }
      if (bigBody.status !== 413) {
        throw new Error(`Expected 413 on >2 MB POST body, got ${bigBody.status}`);
      }
      if (t1.status !== 403 || t2.status !== 403 || t3.status !== 403 || t4.status !== 403 || t5.status !== 400) {
        throw new Error(`Traversal statuses unexpected: ${t1.status}/${t2.status}/${t3.status}/${t4.status}/${t5.status}`);
      }
      if (alive.status !== 200) throw new Error('Server crashed after adversarial requests!');
      ok('Studio HTTP hardening: 400 malformed/missing, 413 >2 MB POST, 403 traversal on all /api/* endpoints, server alive');
    } finally {
      await new Promise(res => srv.close(res));
    }

    console.log(`\nQA Adversarial Suite: ${passed}/${passed} checks PASSED.`);
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

main().catch(e => { console.error(e); process.exit(1); });
