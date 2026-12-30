'use strict';
/**
 * Phase 5 Hard Exit Gate (tests/studio_tests/run_phase5_tests.js):
 *  1. GET / serves Studio HTML/JS/CSS cleanly with HTTP 200
 *  2. GET /api/schema?spec=std/gps/chamber.mspec returns auto-generated "GPS" keyboard tab
 *     (W(S), C_S, W-, W+, pronic) AND unified spec_hash matching `math hash`
 *  3. GET /api/render?spec=std/gps/chamber.mspec&format=mathml|latex return valid MathML Core & LaTeX
 *  4. POST /api/from-mathjson translates s^2 + gnomon(s) = (s + 1)^2 cleanly
 *     AND rejects InvisibleOperator / unknown op fail-closed
 *  5. POST /api/check on std/gps/chamber.math returns ACCEPT, unified spec_hash, 0 custom GPS axioms;
 *     bogus 0 = 1 draft proof returns REJECT without polluting .mathlang/store/
 *  6. POST /api/run on examples/gps_chamber_demo.math returns exact Oppermann scan output
 *  7. POST /api/disasm returns canonical MPB1 disassembly containing STORE_EXPR / LOAD_EXPR
 */
const fs = require('fs');
const os = require('os');
const path = require('path');
const http = require('http');
const { spawnSync } = require('child_process');
const { createStudioServer } = require('../../studio/server.js');

const ROOT = path.resolve(__dirname, '..', '..');
const EXE = process.platform === 'win32' ? '.exe' : '';
const MATH = path.join(ROOT, 'compiler', 'build', 'math' + EXE);

function req(port, method, urlPath, body) {
  return new Promise((resolve, reject) => {
    const data = body !== undefined ? JSON.stringify(body) : null;
    const r = http.request({
      hostname: '127.0.0.1',
      port,
      method,
      path: urlPath,
      headers: data ? { 'Content-Type': 'application/json', 'Content-Length': Buffer.byteLength(data) } : {},
    }, (res) => {
      const chunks = [];
      res.on('data', c => chunks.push(c));
      res.on('end', () => resolve({ status: res.statusCode, headers: res.headers, body: Buffer.concat(chunks).toString('utf8') }));
    });
    r.on('error', reject);
    if (data) r.write(data);
    r.end();
  });
}

async function main() {
  const tmpStore = fs.mkdtempSync(path.join(os.tmpdir(), 'mathlang-p5-store-'));
  const server = createStudioServer({ mathBin: MATH, storeDir: tmpStore });
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  const port = server.address().port;

  let passed = 0;
  const ok = (m) => { passed++; console.log(`PASS [${passed}] ${m}`); };

  try {
    // 1. Static Studio assets + dynamic module discovery + live WASM availability
    const idx = await req(port, 'GET', '/');
    const js = await req(port, 'GET', '/app.js');
    const css = await req(port, 'GET', '/styles.css');
    const wasm = await req(port, 'GET', '/wasm_adapter.js');
    const stJ = JSON.parse((await req(port, 'GET', '/api/status')).body);
    if (idx.status !== 200 || !idx.body.includes('MathLang Studio') || js.status !== 200 || css.status !== 200 || wasm.status !== 200) {
      throw new Error('Static Studio asset check failed!');
    }
    if (js.body.includes('W(S)') || js.body.includes('lower_half_width') || idx.body.includes('id="kbd-gps"')) {
      throw new Error('UI code must not hardcode GPS keyboard buttons!');
    }
    for (const cat of ['Core', 'Algebra', 'Number Theory', 'GPS', 'Examples']) {
      if (!stJ.categories.includes(cat)) throw new Error(`Missing discovered category '${cat}'`);
    }
    if (!stJ.modules.some(m => m.path === 'std/algebra/ring.mspec') || !stJ.modules.some(m => m.path === 'examples/collatz_exact.math')) {
      throw new Error('Dynamic module explorer missed v0.1.0 files!');
    }
    ok(`GET / + /api/status (${stJ.modules.length} auto-discovered modules across ${stJ.categories.join(', ')}, wasm=${stJ.wasm_available})`);

    // 2. Live --studio-schema & unified spec_hash
    const schRes = await req(port, 'GET', '/api/schema?spec=std/gps/chamber.mspec');
    if (schRes.status !== 200) throw new Error(`schema failed: ${schRes.body}`);
    const schema = JSON.parse(schRes.body);
    const gpsLabels = new Set(schema.keyboard.filter(k => k.tab === 'GPS').map(k => k.label));
    for (const lbl of ['W(S)', 'C_S', 'W-', 'W+', 'pronic']) {
      if (!gpsLabels.has(lbl)) throw new Error(`Missing GPS keyboard button '${lbl}'`);
    }
    const hCli = JSON.parse(spawnSync(MATH, ['hash', path.join(ROOT, 'std/gps/chamber.mspec'), '--json'], { encoding: 'utf8' }).stdout);
    if (schema.spec_hash !== hCli.spec_hash) throw new Error('Schema spec_hash != math hash spec_hash!');
    ok(`GET /api/schema returned GPS tab (${Array.from(gpsLabels).join(', ')}) & unified spec_hash=${schema.spec_hash.slice(0, 12)}`);

    // 3. Render MathML Core & LaTeX
    const mml = await req(port, 'GET', '/api/render?spec=std/gps/chamber.mspec&format=mathml');
    const tex = await req(port, 'GET', '/api/render?spec=std/gps/chamber.mspec&format=latex');
    if (mml.status !== 200 || !mml.body.includes('<math display="block">') || !mml.body.includes('<msup>')) {
      throw new Error('MathML Core render failed');
    }
    if (tex.status !== 200 || !tex.body.includes('\\mathrm{gnomon}(s) :=') || tex.body.includes('^{{')) {
      throw new Error('LaTeX render failed');
    }
    ok('GET /api/render returned valid native MathML Core and publication LaTeX');

    // 4. POST /api/from-mathjson round-trip + fail-closed
    const mjOk = ['Equal', ['Add', ['Power', 's', 2], ['gnomon', 's']], ['Power', ['Add', 's', 1], 2]];
    const fjOk = await req(port, 'POST', '/api/from-mathjson', { spec: 'std/gps/chamber.mspec', mathjson: mjOk });
    const fjOkJ = JSON.parse(fjOk.body);
    if (fjOk.status !== 200 || !fjOkJ.ok || fjOkJ.mathlang !== 's ^ 2 + gnomon(s) = (s + 1) ^ 2') {
      throw new Error(`from-mathjson unexpected: ${fjOk.body}`);
    }
    const fjInv = await req(port, 'POST', '/api/from-mathjson', { spec: 'std/gps/chamber.mspec', mathjson: ['InvisibleOperator', 2, 'x'] });
    const fjUnk = await req(port, 'POST', '/api/from-mathjson', { spec: 'std/gps/chamber.mspec', mathjson: ['BogusOp', 1, 2] });
    if (fjInv.status !== 400 || fjUnk.status !== 400) {
      throw new Error(`Expected fail-closed 400 on ambiguous/unknown MathJSON, got ${fjInv.status}/${fjUnk.status}`);
    }
    ok(`POST /api/from-mathjson converted '${fjOkJ.mathlang}' & rejected InvisibleOperator/BogusOp (HTTP 400)`);

    // 5. POST /api/check ACCEPT (std/gps) & REJECT (bogus 0 = 1 without polluting store)
    const chk = await req(port, 'POST', '/api/check', { spec: 'std/gps/chamber.mspec', math: 'std/gps/chamber.math' });
    const chkJ = JSON.parse(chk.body);
    if (chk.status !== 200 || chkJ.verdict !== 'ACCEPT' || chkJ.custom_axiom_count !== 0 || chkJ.receipts.length !== 7) {
      throw new Error(`POST /api/check failed: ${chk.body}`);
    }
    const gn = chkJ.receipts.find(r => r.theorem_name === 'gnomon_identity');
    if (!gn || gn.spec_hash !== hCli.theorem_spec_hashes.gnomon_identity) {
      throw new Error('POST /api/check gnomon_identity spec_hash mismatch!');
    }
    const storeBefore = fs.readFileSync(path.join(tmpStore, 'aliases.json'), 'utf8');
    const bogus = await req(port, 'POST', '/api/check', {
      specSource: 'spec s; sort Prop : provable strict; sort Nat; term zero : Nat; term succ(n: Nat) : Nat; term eq(a: Nat, b: Nat) : Prop; infix 20 "=" => eq; axiom eq_refl(x: Nat) |- x = x; theorem bad |- 0 = 1;\n',
      mathSource: 'proof s.bad |- 0 = 1 := by { refl; };\n',
    });
    const bogusJ = JSON.parse(bogus.body);
    const storeAfter = fs.readFileSync(path.join(tmpStore, 'aliases.json'), 'utf8');
    if (bogusJ.verdict !== 'REJECT' || storeBefore !== storeAfter) {
      throw new Error('Bogus 0=1 proof must REJECT without mutating store!');
    }
    ok(`POST /api/check ACCEPT (7/7 GPS theorems, 0 custom axioms, unified spec_hash) & bogus 0=1 REJECT (store untouched)`);

    // 5b. Live in-browser WASM verification check (exact wasm_adapter.js ABI layout!)
    if (stJ.wasm_available) {
      const bundleRes = await req(port, 'GET', `/api/proof-bundle?spec_hash=${gn.spec_hash}&proof_hash=${gn.proof_hash}`);
      const bundle = JSON.parse(bundleRes.body);
      if (bundleRes.status !== 200 || !bundle.ok) throw new Error(`proof-bundle failed: ${bundleRes.body}`);
      const wasmBin = fs.readFileSync(path.join(ROOT, 'studio', 'wasm', 'libmathv.wasm'));
      const mod = new WebAssembly.Module(wasmBin);
      if (WebAssembly.Module.imports(mod).length !== 0) throw new Error('libmathv.wasm must have 0 imports!');
      // Execute the real studio/public/wasm_adapter.js verifyBytes() logic directly
      const vm = require('vm');
      const win = {};
      vm.runInNewContext(wasm.body, { window: win, atob: (s) => Buffer.from(s, 'base64').toString('binary'), TextDecoder, performance, WebAssembly, fetch });
      const inst = new WebAssembly.Instance(mod, {});
      win.MathLangVerifier.wasmInstance = inst;
      win.MathLangVerifier.wasmReady = true;
      const arenaReserve = 512 * 1024 + 16 * 1024 * 1024;
      win.MathLangVerifier.scratchBase = inst.exports.memory.buffer.byteLength;
      inst.exports.memory.grow(Math.ceil(arenaReserve / 65536));
      const wr = win.MathLangVerifier.verifyBytes(
        Buffer.from(bundle.spec_b64, 'base64'),
        Buffer.from(bundle.mpb_b64, 'base64')
      );
      if (wr.verdict !== 'ACCEPT' || wr.spec_hash !== gn.spec_hash || wr.theorem_hash !== gn.theorem_hash ||
          wr.proof_hash !== gn.proof_hash || wr.step_gas_used !== gn.step_gas_used || wr.byte_size !== gn.byte_size) {
        throw new Error(`WASM parity mismatch!\nWASM: ${JSON.stringify(wr)}\nNATIVE: ${JSON.stringify(gn)}`);
      }
      ok(`Live WASM verify (libmathv.wasm, ${(wasmBin.length / 1024).toFixed(1)} KB, 0 imports): C11 == Rust == WASM EXACT (gas=${wr.step_gas_used}, ${wr.byte_size} bytes, ${wr.elapsed_ms} ms)`);
    }

    // 6. POST /api/disasm on gnomon_identity
    const dis = await req(port, 'POST', '/api/disasm', { proof_hash: gn.proof_hash, spec_hash: gn.spec_hash });
    const disJ = JSON.parse(dis.body);
    if (dis.status !== 200 || !disJ.ok || disJ.store_expr_count === 0 || disJ.load_expr_count === 0) {
      throw new Error(`POST /api/disasm failed: ${dis.body}`);
    }
    ok(`POST /api/disasm verified gnomon_identity MPB1 (STORE_EXPR=${disJ.store_expr_count}, LOAD_EXPR=${disJ.load_expr_count})`);

    // 7. POST /api/run on examples/gps_chamber_demo.math
    const runRes = await req(port, 'POST', '/api/run', { path: 'examples/gps_chamber_demo.math' });
    const runJ = JSON.parse(runRes.body);
    if (runRes.status !== 200 || !runJ.ok || !runJ.stdout.includes('Oppermann holds on S=2..200: true')) {
      throw new Error(`POST /api/run failed: ${runRes.body}`);
    }
    ok(`POST /api/run executed gps_chamber_demo.math (${runJ.duration_ms} ms, Oppermann verified)`);

    // 8. Check path traversal guard
    const trav = await req(port, 'GET', '/api/file?path=../../Windows/System32/cmd.exe');
    if (trav.status === 200) throw new Error('Path traversal must be blocked!');
    ok('Path traversal rejected by Studio bridge');

    console.log(`\nPhase 5 Exit Gate: ${passed}/${passed} checks PASSED.`);
  } finally {
    await new Promise(resolve => server.close(resolve));
    fs.rmSync(tmpStore, { recursive: true, force: true });
  }
}

main().catch((e) => { console.error(e); process.exit(1); });
