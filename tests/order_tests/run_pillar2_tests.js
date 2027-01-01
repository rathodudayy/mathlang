'use strict';
/**
 * Pillar 2 Verification Suite:
 *  - std/algebra/ordered_ring.{mspec,math} (11 theorems, C11 == Rust)
 *  - std/algebra/ordered_field.{mspec,math} (10 theorems, C11 == Rust)
 *  - 3-way WASM checks on key ordered-ring, SOS, and field_simp theorems
 *  - Adversarial negative controls (must ALL fail closed: false ineq, div-by-zero,
 *    missing sign on ineq denominator, strictness leak, rational scaling without field)
 */
const assert = require('assert');
const fs = require('fs');
const os = require('os');
const path = require('path');
const { spawnSync } = require('child_process');

const ROOT = path.resolve(__dirname, '..', '..');
const MATH = path.join(ROOT, 'compiler', 'build', process.platform === 'win32' ? 'math.exe' : 'math');
const WASM_PATH = path.join(ROOT, 'studio', 'wasm', 'libmathv.wasm');

function run(args) {
  return spawnSync(MATH, args, { cwd: ROOT, encoding: 'utf8', maxBuffer: 64 * 1024 * 1024 });
}

function parseConcatJson(s) {
  const out = []; let i = 0;
  while (i < s.length) {
    while (i < s.length && /\s/.test(s[i])) i++;
    if (i >= s.length) break;
    let d = 0, j = i, q = false;
    for (; j < s.length; j++) {
      const c = s[j];
      if (q) { if (c === '\\') j++; else if (c === '"') q = false; }
      else { if (c === '"') q = true; else if (c === '{') d++; else if (c === '}') { d--; if (d === 0) { j++; break; } } }
    }
    out.push(JSON.parse(s.slice(i, j)));
    i = j;
  }
  return out;
}

function loadWasm() {
  const buf = fs.readFileSync(WASM_PATH);
  const mod = new WebAssembly.Module(buf);
  const inst = new WebAssembly.Instance(mod, {});
  const ex = inst.exports;
  const mem = ex.memory;
  const scratchBase = mem.buffer.byteLength;
  mem.grow(Math.ceil((512 * 1024 + 16 * 1024 * 1024) / 65536));
  return (specBuf, mpbBuf) => {
    const align8 = (n) => (n + 7) & ~7;
    let cur = align8(scratchBase);
    const alloc = (len) => { const p = cur; cur = align8(cur + len); return p; };
    const specPtr = alloc(specBuf.length);
    const mpbPtr = alloc(mpbBuf.length);
    const limitsPtr = alloc(32);
    const rcptPtr = alloc(160);
    const axCap = 256, dpCap = 256;
    const axPtr = alloc(axCap * 32);
    const dpPtr = alloc(dpCap * 32);
    const arenaLen = 16 * 1024 * 1024;
    const arenaPtr = alloc(arenaLen);
    const u8 = new Uint8Array(mem.buffer);
    const dv = new DataView(mem.buffer);
    u8.set(specBuf, specPtr);
    u8.set(mpbBuf, mpbPtr);
    u8.fill(0, limitsPtr, limitsPtr + 32);
    u8.fill(0, rcptPtr, rcptPtr + 160);
    dv.setBigUint64(limitsPtr + 0, 16n * 1024n * 1024n, true);
    dv.setBigUint64(limitsPtr + 8, 10000000n, true);
    dv.setUint32(limitsPtr + 16, 4096, true);
    dv.setUint32(limitsPtr + 20, 0, true);
    dv.setBigUint64(limitsPtr + 24, BigInt(arenaLen), true);
    dv.setUint32(rcptPtr + 120, axPtr, true);
    dv.setUint32(rcptPtr + 124, axCap, true);
    dv.setUint32(rcptPtr + 132, dpPtr, true);
    dv.setUint32(rcptPtr + 136, dpCap, true);
    ex.mathv_verify(specPtr, specBuf.length, mpbPtr, mpbBuf.length, 0, limitsPtr, arenaPtr, arenaLen, rcptPtr);
    return dv.getInt32(rcptPtr + 0, true) === 1 ? 0 : dv.getInt32(rcptPtr + 4, true);
  };
}

function main() {
  let passed = 0;
  const check = (name, fn) => { fn(); console.log(`  [PASS] ${name}`); passed++; };
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'ml-pillar2-'));
  const store = path.join(tmp, 'store');
  const wasmVerify = loadWasm();

  try {
    console.log('=== Pillar 2: ordered_ring, linarith, field_simp ===');

    // 1. Check std/algebra/ordered_ring.math
    let ordRcpts = [];
    check('std/algebra/ordered_ring.math (11/11 dual-verified C11 == Rust)', () => {
      const r = run(['check', 'std/algebra/ordered_ring.math', '--spec', 'std/algebra/ordered_ring.mspec', '--store', store, '--json']);
      assert.strictEqual(r.status, 0, r.stderr + '\n' + r.stdout);
      ordRcpts = parseConcatJson(r.stdout);
      assert.strictEqual(ordRcpts.length, 11, `expected 11 theorems, got ${ordRcpts.length}`);
      for (const x of ordRcpts) {
        assert.strictEqual(x.verdict, 'ACCEPT');
        assert.strictEqual(x.kernel_rust, 'ACCEPT');
      }
    });

    // 2. Check std/algebra/ordered_field.math
    let fieldRcpts = [];
    check('std/algebra/ordered_field.math (10/10 dual-verified C11 == Rust)', () => {
      const r = run(['check', 'std/algebra/ordered_field.math', '--spec', 'std/algebra/ordered_field.mspec', '--store', store, '--json']);
      assert.strictEqual(r.status, 0, r.stderr + '\n' + r.stdout);
      fieldRcpts = parseConcatJson(r.stdout);
      assert.strictEqual(fieldRcpts.length, 10, `expected 10 theorems, got ${fieldRcpts.length}`);
      for (const x of fieldRcpts) {
        assert.strictEqual(x.verdict, 'ACCEPT');
        assert.strictEqual(x.kernel_rust, 'ACCEPT');
      }
    });

    // 3. 3-way WASM verification of every theorem in ordered_ring + ordered_field
    check('3-way WASM replay on all 21 ordered_ring + ordered_field proofs', () => {
      for (const x of [...ordRcpts, ...fieldRcpts]) {
        const sp = fs.readFileSync(path.join(store, 'store', 'spec', x.spec_hash.slice(0, 2), x.spec_hash + '.mspb'));
        const mp = fs.readFileSync(path.join(store, 'store', 'mpb', x.proof_hash.slice(0, 2), x.proof_hash + '.mpb'));
        assert.strictEqual(wasmVerify(sp, mp), 0, `WASM rejected ${x.theorem_hash}`);
      }
    });

    // 4. Extra complex positive tests (equality+strict linarith, quartic SOS, shifted quadratic, fraction with pos hyp)
    check('Additional linarith, SOS, and field_simp theorems verify C11 == Rust', () => {
      const spP = path.join(tmp, 'extra.mspec');
      const mP = path.join(tmp, 'extra.math');
      fs.writeFileSync(spP, [
        'spec ord_extra;',
        'import "std/algebra/ordered_field.mspec";',
        'theorem lin_eq_strict (x: R, y: R, z: R) [h1: x = y + 2] [h2: y < z] [h3: z <= 10] |- x < 12;',
        'theorem sos_shift_pos (x: R) |- 0 < x ^ 2 + 2 * x + 5;',
        'theorem sos_quartic (a: R, b: R) |- 2 * a ^ 2 * b ^ 2 <= a ^ 4 + b ^ 4;',
        'theorem frac_ineq_pos (a: R, b: R, x: R) [hx: 0 < x] [hab: a <= b] |- a / x <= b / x;',
        'theorem frac_neg_den_eq (a: R, x: R) [hx: x < 0] |- a / x + 1 / x = (a + 1) / x;',
        'theorem frac_nested_eq (a: R, b: R) [ha: 0 < a] [hb: 0 < b] |- (a / b) / (1 / b) = a;',
        '',
      ].join('\n'));
      fs.writeFileSync(mP, [
        'proof ord_extra.lin_eq_strict (x: R, y: R, z: R) [h1: x = y + 2] [h2: y < z] [h3: z <= 10] |- x < 12 := by { linarith; };',
        'proof ord_extra.sos_shift_pos (x: R) |- 0 < x ^ 2 + 2 * x + 5 := by { ordered_ring; };',
        'proof ord_extra.sos_quartic (a: R, b: R) |- 2 * a ^ 2 * b ^ 2 <= a ^ 4 + b ^ 4 := by { ordered_ring; };',
        'proof ord_extra.frac_ineq_pos (a: R, b: R, x: R) [hx: 0 < x] [hab: a <= b] |- a / x <= b / x := by { field_simp; };',
        'proof ord_extra.frac_neg_den_eq (a: R, x: R) [hx: x < 0] |- a / x + 1 / x = (a + 1) / x := by { field_simp; };',
        'proof ord_extra.frac_nested_eq (a: R, b: R) [ha: 0 < a] [hb: 0 < b] |- (a / b) / (1 / b) = a := by { field_simp; };',
        '',
      ].join('\n'));
      const r = run(['check', mP, '--spec', spP, '--store', store, '--json']);
      assert.strictEqual(r.status, 0, r.stderr + '\n' + r.stdout);
      const rs = parseConcatJson(r.stdout);
      assert.strictEqual(rs.length, 6);
      for (const x of rs) assert.strictEqual(x.kernel_rust, 'ACCEPT');
    });

    // 5. Negative controls (every single invalid/unsound proof MUST fail closed!)
    const expectReject = (label, specBody, mathBody) => {
      check(`NEGATIVE: ${label}`, () => {
        const spP = path.join(tmp, 'neg.mspec');
        const mP = path.join(tmp, 'neg.math');
        fs.writeFileSync(spP, specBody);
        fs.writeFileSync(mP, mathBody);
        const r = run(['check', mP, '--spec', spP, '--store', path.join(tmp, 'neg_store')]);
        assert.notStrictEqual(r.status, 0, `UNSOUND! ${label} unexpectedly succeeded:\n${r.stdout}`);
      });
    };

    expectReject('linarith false inequality x <= y |- y <= x',
      'spec neg;\nimport "std/algebra/ordered_ring.mspec";\ntheorem t (x: R, y: R) [h: x <= y] |- y <= x;\n',
      'proof neg.t (x: R, y: R) [h: x <= y] |- y <= x := by { linarith; };\n');

    expectReject('linarith strict leak from non-strict hypotheses',
      'spec neg;\nimport "std/algebra/ordered_ring.mspec";\ntheorem t (x: R, y: R) [h1: x <= y] [h2: y <= x] |- x < y;\n',
      'proof neg.t (x: R, y: R) [h1: x <= y] [h2: y <= x] |- x < y := by { linarith; };\n');

    expectReject('linarith rational factor 1/2 fails closed without ordered_field',
      'spec neg;\nimport "std/algebra/ordered_ring.mspec";\ntheorem t (x: R, y: R) [h1: 2 * x <= 3] [h2: 2 * y <= 5] |- x + y <= 4;\n',
      'proof neg.t (x: R, y: R) [h1: 2 * x <= 3] [h2: 2 * y <= 5] |- x + y <= 4 := by { linarith; };\n');

    expectReject('ordered_ring false x^2 - 1 >= 0',
      'spec neg;\nimport "std/algebra/ordered_ring.mspec";\ntheorem t (x: R) |- 0 <= x ^ 2 - 1;\n',
      'proof neg.t (x: R) |- 0 <= x ^ 2 - 1 := by { ordered_ring; };\n');

    expectReject('ordered_ring false strict x^2 > 0 (fails at x=0)',
      'spec neg;\nimport "std/algebra/ordered_ring.mspec";\ntheorem t (x: R) |- 0 < x ^ 2;\n',
      'proof neg.t (x: R) |- 0 < x ^ 2 := by { ordered_ring; };\n');

    expectReject('field_simp division by zero 1 / 0 = 0',
      'spec neg;\nimport "std/algebra/ordered_field.mspec";\ntheorem t |- 1 / 0 = 0;\n',
      'proof neg.t |- 1 / 0 = 0 := by { field_simp; };\n');

    expectReject('field_simp unproven denominator x',
      'spec neg;\nimport "std/algebra/ordered_field.mspec";\ntheorem t (a: R, x: R) |- a / x = a / x;\n',
      'proof neg.t (a: R, x: R) |- a / x = a / x := by { field_simp; };\n');

    expectReject('field_simp inequality with x != 0 only (missing sign 0 < x)',
      'spec neg;\nimport "std/algebra/ordered_field.mspec";\ntheorem t (a: R, x: R) [hx: x != 0] |- a / x <= (a + 1) / x;\n',
      'proof neg.t (a: R, x: R) [hx: x != 0] |- a / x <= (a + 1) / x := by { field_simp; };\n');

    expectReject('field_simp false fraction equality 1/2 + 1/3 = 2/5',
      'spec neg;\nimport "std/algebra/ordered_field.mspec";\ntheorem t |- 1 / 2 + 1 / 3 = 2 / 5;\n',
      'proof neg.t |- 1 / 2 + 1 / 3 = 2 / 5 := by { field_simp; };\n');

    // 6. Spine readability check: ordered_ring / ordered_field proofs produce valid spines
    check('Proof Spine compiles cleanly on f_hm_le_am and ord_am_gm', () => {
      const r1 = run(['spine', 'std/algebra/ordered_ring.math', '--spec', 'std/algebra/ordered_ring.mspec', '--target', 'ord_am_gm']);
      assert.strictEqual(r1.status, 0, r1.stderr);
      const s1 = JSON.parse(r1.stdout);
      assert.strictEqual(s1.schema, 'mathlang-spine-v1');
      assert.ok(s1.idea.includes('(a - b)^2'));
      const r2 = run(['spine', 'std/algebra/ordered_field.math', '--spec', 'std/algebra/ordered_field.mspec', '--target', 'f_hm_le_am']);
      assert.strictEqual(r2.status, 0, r2.stderr);
      const s2 = JSON.parse(r2.stdout);
      assert.strictEqual(s2.schema, 'mathlang-spine-v1');
      assert.ok(s2.idea.includes('Harmonic mean'));
    });

    console.log(`=== Pillar 2 Result: ${passed}/14 checks PASSED ===`);
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

main();
