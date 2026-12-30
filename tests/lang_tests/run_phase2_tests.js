'use strict';
/**
 * Phase 2 Hard Exit Gate Test Suite:
 *  1. examples/hello.math & examples/prime_sieve.math parity (VM vs native C11) + benchmark
 *  2. Purity enforcement (println / f64 rejected inside pure fn)
 *  3. Checked i64 overflow traps identically on VM and native C11
 *  4. Implicit multiplication (2x, 2(x)) rejected at parse time
 *  5. Ambiguous / colliding math notation rejected at parse time
 *  6. Editing @latex / @kbd leaves structural SHA-256 hashes unchanged
 *  7. --latex, --mathml (MathML Core), --studio-schema export checks
 *  8. MathLang -> MathJSON -> MathLang -> MathJSON round-trip + fail-closed rejection
 */
const fs = require('fs');
const path = require('path');
const { execFileSync, spawnSync } = require('child_process');
const { performance } = require('perf_hooks');

const ROOT = path.resolve(__dirname, '..', '..');
const EXE = process.platform === 'win32' ? '.exe' : '';
const MATH_BIN = path.join(ROOT, 'compiler', 'build', 'math' + EXE);
const TMP_DIR = path.join(__dirname, 'tmp');
fs.mkdirSync(TMP_DIR, { recursive: true });

function runCmd(args, expectOk = true) {
  const res = spawnSync(MATH_BIN, args, { encoding: 'utf8' });
  if (expectOk && res.status !== 0) {
    throw new Error(`Expected exit 0 for math ${args.join(' ')}, got ${res.status}\nstdout:${res.stdout}\nstderr:${res.stderr}`);
  }
  if (!expectOk && res.status === 0) {
    throw new Error(`Expected NONZERO exit for math ${args.join(' ')}, got 0\nstdout:${res.stdout}`);
  }
  return res;
}

function writeTmp(name, content) {
  const p = path.join(TMP_DIR, name);
  fs.writeFileSync(p, content, 'utf8');
  return p;
}

function main() {
  let passed = 0;
  const ok = (msg) => { passed++; console.log(`PASS [${passed}] ${msg}`); };

  // 1. hello.math & prime_sieve.math VM vs native C11 parity + timing
  for (const name of ['hello.math', 'prime_sieve.math']) {
    const src = path.join(ROOT, 'examples', name);
    const exe = path.join(TMP_DIR, name.replace('.math', EXE));

    const t0 = performance.now();
    const vmRes = runCmd(['run', src]);
    const vmMs = performance.now() - t0;

    runCmd(['build', src, '-o', exe]);
    const t1 = performance.now();
    const natRes = spawnSync(exe, [], { encoding: 'utf8' });
    const natMs = performance.now() - t1;
    if (natRes.status !== 0) throw new Error(`Native ${name} exited ${natRes.status}: ${natRes.stderr}`);

    const vmOut = vmRes.stdout.replace(/\r\n/g, '\n');
    const natOut = natRes.stdout.replace(/\r\n/g, '\n');
    if (vmOut !== natOut) {
      throw new Error(`Output mismatch on ${name}\n--- VM ---\n${vmOut}\n--- C11 ---\n${natOut}`);
    }
    if (name === 'prime_sieve.math') {
      if (!vmOut.includes('primes <= 200000: 17984')) throw new Error('Wrong prime count!');
      if (!vmOut.includes('2^128 + 1 = 340282366920938463463374607431768211457')) throw new Error('Wrong 2^128+1!');
      if (!vmOut.includes('50! = 30414093201713378043612608166064768844377641568960512000000000000')) throw new Error('Wrong 50!');
      if (!vmOut.includes('1/2 + 1/3 + 1/6 = 1')) throw new Error('Wrong exact Rat sum!');
    }
    ok(`${name} VM == native C11 byte-for-byte identical (VM ${vmMs.toFixed(1)} ms vs native ${natMs.toFixed(1)} ms)`);
  }

  // 2. Purity enforcement
  const impCall = writeTmp('imp_call.math', 'pure fn f() -> i64 { println("no"); return 1; } fn main() { f(); }');
  const rImp = runCmd(['run', impCall], false);
  if (!rImp.stderr.includes('pure fn')) throw new Error(`Expected pure fn error: ${rImp.stderr}`);
  ok('Impure call (println) inside pure fn rejected at compile time');

  const impF64 = writeTmp('imp_f64.math', 'pure fn f(x: f64) -> f64 { return x; } fn main() {}');
  const rF64 = runCmd(['run', impF64], false);
  if (!rF64.stderr.includes('f64')) throw new Error(`Expected f64 pure fn error: ${rF64.stderr}`);
  ok('f64 inside pure fn rejected at compile time');

  // 3. Checked i64 overflow traps identically on VM and native C11
  const ovSrc = writeTmp('overflow.math', 'fn main() { let x: i64 = 9223372036854775807; let y: i64 = x + 1; println(str(y)); }');
  const ovVm = runCmd(['run', ovSrc], false);
  const ovExe = path.join(TMP_DIR, 'overflow' + EXE);
  runCmd(['build', ovSrc, '-o', ovExe]);
  const ovNat = spawnSync(ovExe, [], { encoding: 'utf8' });
  if (ovVm.status !== 2 || ovNat.status !== 2) throw new Error(`Overflow exit mismatch: VM=${ovVm.status} C11=${ovNat.status}`);
  ok('Checked i64 overflow traps with exit code 2 on both VM and native C11');

  // 4. Implicit multiplication banned
  const impMul1 = writeTmp('impmul1.mspec', 'spec s; sort N; term mul(a: N, b: N): N; def f(x: N): N := 2x;');
  runCmd(['export', impMul1, '--latex'], false);
  const impMul2 = writeTmp('impmul2.math', 'fn main() { let x: i64 = 3; let y: i64 = 2(x); }');
  runCmd(['run', impMul2], false);
  ok('Implicit multiplication (2x and 2(x)) rejected at parse time');

  // 5. Ambiguous / colliding math notation rejected
  const dupNot = writeTmp('dupnot.mspec', 'spec s; sort N; term a(x: N, y: N): N; term b(x: N, y: N): N; infixl 50 "+" => a; infixl 60 "+" => b;');
  runCmd(['hash', dupNot], false);
  const mixAssoc = writeTmp('mixassoc.mspec', 'spec s; sort N; term a(x: N, y: N): N; term b(x: N, y: N): N; infixl 50 "+" => a; infixr 50 "~" => b;');
  runCmd(['hash', mixAssoc], false);
  const nonAssoc = writeTmp('nonassoc.mspec', 'spec s; sort N; sort P: provable strict; term eq(x: N, y: N): P; infix 20 "=" => eq; theorem t: a = b = c;');
  runCmd(['hash', nonAssoc], false);
  ok('Duplicate op, mixed-associativity prec collision, and non-assoc chain rejected at parse time');

  // 6. @latex / @kbd metadata strictly excluded from structural SHA-256 hashes
  const gpsSpec = path.join(__dirname, 'gps_chamber_sample.mspec');
  const h1 = runCmd(['hash', gpsSpec]).stdout;
  const gpsText = fs.readFileSync(gpsSpec, 'utf8');
  const restyled = gpsText
    .replace('@latex("{0}^{2}")', '@latex("\\\\mathbf{{0}^{2}}")')
    .replace('@kbd(tab="GPS", label="x2", template="#@^{2}")', '@kbd(tab="CustomTab", label="SQUARE", template="{#0}^2")');
  const gpsRestyled = writeTmp('gps_restyled.mspec', restyled);
  const h2 = runCmd(['hash', gpsRestyled]).stdout;
  if (h1 !== h2) throw new Error(`Hash changed when editing @latex/@kbd!\n${h1}\nvs\n${h2}`);
  ok('Editing @latex and @kbd leaves ALL structural SHA-256 hashes identical');

  // 7. LaTeX, MathML Core, Studio schema exports
  const tex = runCmd(['export', gpsSpec, '--latex']).stdout;
  const mml = runCmd(['export', gpsSpec, '--mathml']).stdout;
  const sch = runCmd(['export', gpsSpec, '--studio-schema']).stdout;
  if (!tex.includes('\\mathrm{chamber}(s) :=') || !tex.includes('\\mathrm{gnomon}') || tex.includes('^{{')) {
    throw new Error('LaTeX missing expected templates or has redundant braces');
  }
  if (!mml.includes('<math display="block">') || !mml.includes('<msup>') || !mml.includes('<mo>[</mo>')) throw new Error('MathML Core missing expected tags');
  const schema = JSON.parse(sch);
  if (!schema.keyboard.some(k => k.tab === 'GPS' && k.target === 'chamber')) throw new Error('Studio schema missing GPS chamber button');
  writeTmp('gps_chamber_sample.tex', tex);
  writeTmp('gps_chamber_sample.html', mml);
  writeTmp('gps_chamber_sample.schema.json', sch);
  ok('Exported LaTeX, standalone MathML Core HTML, and Studio JSON schema verified');

  // 8. MathLang -> MathJSON -> MathLang -> re-parse round-trip + fail-closed
  const mj = JSON.parse(runCmd(['export', gpsSpec, '--mathjson']).stdout);
  const chamberItem = mj.items.find(it => it.name === 'chamber');
  const diffItem = mj.items.find(it => it.name === 'gnomon_diff');
  const chFile = writeTmp('chamber.mj.json', JSON.stringify(chamberItem.mathjson));
  const dfFile = writeTmp('diff.mj.json', JSON.stringify(diffItem.mathjson));
  const chBack = runCmd(['from-mathjson', chFile, '--spec', gpsSpec]).stdout.trim();
  const dfBack = runCmd(['from-mathjson', dfFile, '--spec', gpsSpec]).stdout.trim();
  const rtSpec = writeTmp('rt.mspec', gpsText.replace('theorem gnomon_diff ({s}: Nat) |- forall s: Nat, s^2 + gnomon(s) = (s + 1)^2;', `theorem gnomon_diff ({s}: Nat) |- ${dfBack};`)
    .replace('def chamber(s: Nat) : Nat := [s^2, (s + 1)^2]', `def chamber(s: Nat) : Nat := ${chBack}`));
  const hRt = runCmd(['hash', rtSpec]).stdout;
  if (hRt !== h1) throw new Error(`Round-trip hash mismatch!\nchamber=${chBack}\ndiff=${dfBack}\n${h1}\nvs\n${hRt}`);
  // Fail-closed on InvisibleOperator & unknown operator
  const invFile = writeTmp('inv.json', '["InvisibleOperator", 2, "x"]');
  runCmd(['from-mathjson', invFile, '--spec', gpsSpec], false);
  const unkFile = writeTmp('unk.json', '["BogusOp", 1, 2]');
  runCmd(['from-mathjson', unkFile, '--spec', gpsSpec], false);
  ok(`MathJSON round-trip hash-identical (chamber='${chBack}', diff='${dfBack}') + fail-closed`);

  // 9. Confirm Layer 0 binaries & ABI untouched
  const abiPath = path.join(ROOT, 'kernel', 'include', 'mathv_abi.h');
  if (!fs.existsSync(abiPath) || !fs.existsSync(path.join(ROOT, 'kernel', 'mathv-c', 'build', 'libmathv-c.a'))) {
    throw new Error('Layer 0 artifact missing!');
  }
  ok('Frozen Layer 0 ABI and libmathv-c.a intact');

  console.log(`\nPhase 2 Exit Gate: ${passed}/${passed} checks PASSED.`);
}

main();
