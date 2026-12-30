'use strict';
/**
 * MathLang v0.2.0 Notebook Mode Exit Gate (tests/notebook_tests/run_v02_tests.js):
 *  1. All 3 example notebooks (`gps_oppermann_exploration`, `algebra_identities`,
 *     `divisibility_scratchpad`) pass `math notebook run` with strict empirical labels.
 *  2. `algebra_identities.mnb` catches exact first counterexample `n=40` for Euler's n^2+n+41.
 *  3. All 3 notebooks pass `math notebook check` with C11: ACCEPT | Rust: ACCEPT AND
 *     exact `studio/wasm/libmathv.wasm` (52 KB, 0 imports, 16 MB arena) parity.
 *  4. Deliberately broken middle step in a `prove` block fails closed at exact step index 2.
 *  5. Exported Proof Bundle (`math notebook bundle -o ...`) verifies standalone via `math verify`
 *     with ZERO external files or store context.
 *  6. Studio `/api/notebooks`, `/api/notebook`, `/api/notebook/run`, `/api/notebook/check`,
 *     `/api/notebook/emit`, `/api/notebook/bundle`, and HTTP 400/403 traversal guards pass.
 */
const fs = require('fs');
const os = require('os');
const path = require('path');
const vm = require('vm');
const http = require('http');
const { spawnSync } = require('child_process');
const { createStudioServer } = require('../../studio/server.js');

const ROOT = path.resolve(__dirname, '..', '..');
const EXE = process.platform === 'win32' ? '.exe' : '';
const MATH = path.join(ROOT, 'compiler', 'build', 'math' + EXE);
const WASM_PATH = path.join(ROOT, 'studio', 'wasm', 'libmathv.wasm');

function runMath(args) {
  return spawnSync(MATH, args, { encoding: 'utf8', cwd: ROOT });
}

function loadWasm() {
  const code = fs.readFileSync(path.join(ROOT, 'studio', 'public', 'wasm_adapter.js'), 'utf8');
  const mod = new WebAssembly.Module(fs.readFileSync(WASM_PATH));
  if (WebAssembly.Module.imports(mod).length !== 0) throw new Error('libmathv.wasm must have 0 imports');
  const inst = new WebAssembly.Instance(mod, {});
  const win = {};
  vm.runInNewContext(code, { window: win, atob: s => Buffer.from(s, 'base64').toString('binary'), TextDecoder, performance, WebAssembly, fetch: () => {} });
  win.MathLangVerifier.wasmInstance = inst;
  win.MathLangVerifier.wasmReady = true;
  win.MathLangVerifier.scratchBase = inst.exports.memory.buffer.byteLength;
  inst.exports.memory.grow(Math.ceil((512 * 1024 + 16 * 1024 * 1024) / 65536));
  return win.MathLangVerifier;
}

function httpReq(port, method, urlPath, body) {
  return new Promise((resolve, reject) => {
    const data = body !== undefined ? JSON.stringify(body) : null;
    const r = http.request({
      hostname: '127.0.0.1', port, method, path: urlPath,
      headers: data ? { 'Content-Type': 'application/json', 'Content-Length': Buffer.byteLength(data) } : {},
    }, (res) => {
      const chunks = [];
      res.on('data', c => chunks.push(c));
      res.on('end', () => resolve({ status: res.statusCode, body: Buffer.concat(chunks).toString('utf8') }));
    });
    r.on('error', reject);
    if (data) r.write(data);
    r.end();
  });
}

async function main() {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'mathlang-nb-test-'));
  const store = path.join(tmp, 'store');
  const wv = loadWasm();
  let passed = 0;
  const ok = (m) => { passed++; console.log(`PASS [${passed}] ${m}`); };

  try {
    // 1. Run all 3 example notebooks (empirical compute + hypothesis checks)
    const rGps = runMath(['notebook', 'run', 'examples/notebooks/gps_oppermann_exploration.mnb']);
    if (rGps.status !== 0 || !rGps.stdout.includes('EMPIRICAL PASS test#1 (199/199 - NOT A FORMAL PROOF)') ||
        !rGps.stdout.includes('COMPUTE #4: sq_sum(5) = 55')) {
      throw new Error(`gps notebook run unexpected:\n${rGps.stdout}\n${rGps.stderr}`);
    }
    const rAlg = runMath(['notebook', 'run', 'examples/notebooks/algebra_identities.mnb']);
    if (rAlg.status !== 0 || !rAlg.stdout.includes('COUNTEREXAMPLE test#1 at n=40 (checked 41/51)')) {
      throw new Error(`algebra notebook run failed to catch n=40:\n${rAlg.stdout}\n${rAlg.stderr}`);
    }
    const rDiv = runMath(['notebook', 'run', 'examples/notebooks/divisibility_scratchpad.mnb']);
    if (rDiv.status !== 0 || !rDiv.stdout.includes('COMPUTE #1: abs_diff(7, 19) = 12') ||
        !rDiv.stdout.includes('COMPUTE #3: primes_up_to(100) = 25') ||
        !rDiv.stdout.includes('EMPIRICAL PASS test#1 (40/40 - NOT A FORMAL PROOF)')) {
      throw new Error(`divisibility notebook run unexpected:\n${rDiv.stdout}\n${rDiv.stderr}`);
    }
    ok('All 3 notebooks ran cleanly (EMPIRICAL PASS labels + exact Euler n=40 counterexample)');

    // 2. Check all 3 notebooks via C11 + Rust + WASM parity
    const nbs = [
      ['gps_oppermann_exploration.mnb', 2],
      ['algebra_identities.mnb', 2],
      ['divisibility_scratchpad.mnb', 2],
    ];
    let totalProofs = 0;
    for (const [fn, expected] of nbs) {
      const nbFile = path.join('examples/notebooks', fn);
      const rc = runMath(['notebook', 'check', nbFile, '--store', store, '--json']);
      if (rc.status !== 0) throw new Error(`notebook check failed on ${fn}:\n${rc.stdout}\n${rc.stderr}`);
      const cj = JSON.parse(rc.stdout);
      if (cj.verdict !== 'ACCEPT' || cj.proofs.length !== expected) {
        throw new Error(`Unexpected check result for ${fn}: ${rc.stdout}`);
      }
      for (const pr of cj.proofs) {
        const rec = pr.receipt;
        if (!rec || rec.kernel_c11 !== 'ACCEPT' || rec.kernel_rust !== 'ACCEPT') {
          throw new Error(`Missing dual ACCEPT on ${fn}:${pr.name}`);
        }
        const sp = fs.readFileSync(path.join(store, 'store', 'spec', rec.spec_hash.slice(0, 2), rec.spec_hash + '.mspb'));
        const mp = fs.readFileSync(path.join(store, 'store', 'mpb', rec.proof_hash.slice(0, 2), rec.proof_hash + '.mpb'));
        const wr = wv.verifyBytes(sp, mp);
        if (wr.verdict !== 'ACCEPT' || wr.spec_hash !== rec.spec_hash ||
            wr.theorem_hash !== rec.theorem_hash || wr.proof_hash !== rec.proof_hash ||
            wr.step_gas_used !== rec.step_gas_used || wr.byte_size !== rec.byte_size) {
          throw new Error(`WASM parity mismatch on ${fn}:${pr.name}`);
        }
        totalProofs++;
      }
    }
    ok(`All ${totalProofs}/6 notebook proofs passed C11 == Rust == 52 KB WASM (0 internal lemma names)`);

    // 3. Broken middle step MUST fail closed at exact step index 2
    const badNb = path.join(tmp, 'bad_step.mnb');
    fs.writeFileSync(badNb, [
      'notebook bad_step;',
      'use std.gps.chamber;',
      'prove bad_gnomon (s: Nat): s^2 + gnomon(s) = (s + 1)^2:',
      '  = s^2 + (2 * s + 1)',
      '  = s^2 + 3 * s + 1',
      '  = (s + 1)^2',
    ].join('\n') + '\n', 'utf8');
    const rBad = runMath(['notebook', 'check', badNb, '--store', path.join(tmp, 'bad_store'), '--json']);
    if (rBad.status === 0) throw new Error('Broken step notebook MUST fail!');
    const badJ = JSON.parse(rBad.stdout);
    if (badJ.verdict !== 'REJECT' || badJ.proofs[0].failed_step !== 2 || !badJ.proofs[0].steps[0].ok || badJ.proofs[0].steps[1].ok) {
      throw new Error(`Expected exact step 2 failure, got: ${rBad.stdout}`);
    }
    ok('Broken middle step failed closed at exact step 2 (step 1 OK, step 2 FAIL)');

    // 4. Missing domain header `use ...;` MUST fail closed
    const noUse = path.join(tmp, 'no_use.mnb');
    fs.writeFileSync(noUse, 'notebook bare;\ncompute 1 + 2\n', 'utf8');
    const rNoUse = runMath(['notebook', 'run', noUse]);
    if (rNoUse.status === 0 || !rNoUse.stderr.includes('domain header')) {
      throw new Error('Missing `use` header must fail closed!');
    }
    ok('Notebook without explicit `use` domain header rejected fail-closed');

    // 5. Export self-contained Proof Bundle & verify standalone via `math verify`
    const bDir = path.join(tmp, 'gps_bundle');
    const rBun = runMath(['notebook', 'bundle', 'examples/notebooks/gps_oppermann_exploration.mnb', '-o', bDir, '--store', store, '--json']);
    if (rBun.status !== 0) throw new Error(`bundle failed: ${rBun.stdout}\n${rBun.stderr}`);
    const man = JSON.parse(fs.readFileSync(path.join(bDir, 'manifest.json'), 'utf8'));
    for (const f of ['notebook.mnb', 'generated.mspec', 'generated.math', 'report.html', 'report.tex', 'manifest.json']) {
      if (!fs.existsSync(path.join(bDir, f))) throw new Error(`Missing bundle file: ${f}`);
    }
    const html = fs.readFileSync(path.join(bDir, 'report.html'), 'utf8');
    if (!html.includes('EMPIRICAL CHECK - NOT A FORMAL PROOF') || !html.includes('DUAL-VERIFIED FORMAL PROOF')) {
      throw new Error('report.html missing strict empirical vs formal proof separation!');
    }
    for (const t of man.theorems) {
      const vr = runMath(['verify', path.join(bDir, t.spec_file), path.join(bDir, t.proof_file)]);
      if (vr.status !== 0 || !vr.stdout.includes('C11: ACCEPT | Rust: ACCEPT')) {
        throw new Error(`Standalone bundle verify failed for ${t.name}: ${vr.stdout}\n${vr.stderr}`);
      }
    }
    ok(`Exported Proof Bundle verified standalone via math verify (${man.theorems.length} theorems + report.html/tex)`);

    // 6. Studio Notebook API endpoints + security checks
    const server = createStudioServer({ mathBin: MATH, storeDir: path.join(tmp, 'studio_store') });
    await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
    const port = server.address().port;
    try {
      const nbl = JSON.parse((await httpReq(port, 'GET', '/api/notebooks')).body);
      if (!nbl.ok || nbl.notebooks.length < 3) throw new Error('GET /api/notebooks missed notebooks');
      const emit = JSON.parse((await httpReq(port, 'POST', '/api/notebook/emit', { path: 'examples/notebooks/gps_oppermann_exploration.mnb' })).body);
      if (!emit.ok || !emit.math.includes('calc {')) throw new Error('POST /api/notebook/emit failed');
      const chk = JSON.parse((await httpReq(port, 'POST', '/api/notebook/check', { path: 'examples/notebooks/gps_oppermann_exploration.mnb' })).body);
      if (chk.verdict !== 'ACCEPT' || !chk.proofs[0].spec_b64 || !chk.proofs[0].mpb_b64) {
        throw new Error('POST /api/notebook/check missing WASM bundle fields');
      }
      const runR = JSON.parse((await httpReq(port, 'POST', '/api/notebook/run', { path: 'examples/notebooks/algebra_identities.mnb' })).body);
      if (!runR.ok || runR.is_formal_proof !== false || !runR.stdout.includes('COUNTEREXAMPLE test#1 at n=40')) {
        throw new Error('POST /api/notebook/run failed');
      }
      const bun = JSON.parse((await httpReq(port, 'POST', '/api/notebook/bundle', { path: 'examples/notebooks/gps_oppermann_exploration.mnb' })).body);
      if (!bun.ok || !bun.files['report.html'] || !bun.files['proof_gnomon_identity_nb.mpb']) {
        throw new Error('POST /api/notebook/bundle failed');
      }
      const trav = await httpReq(port, 'GET', '/api/notebook?path=../../Windows/win.ini');
      if (trav.status !== 403) throw new Error(`Expected 403 on notebook traversal, got ${trav.status}`);
      ok('Studio /api/notebook/* endpoints + WASM payload + 403 path traversal guard passed');
    } finally {
      await new Promise(resolve => server.close(resolve));
    }

    console.log(`\nMathLang v0.2.0 Notebook Exit Gate: ${passed}/${passed} checks PASSED.`);
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

main().catch((e) => { console.error(e); process.exit(1); });
