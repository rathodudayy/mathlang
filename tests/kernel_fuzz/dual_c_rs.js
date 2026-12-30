'use strict';
/**
 * Live Dual-Kernel Differential Fuzz Harness: Compiled C11 (libmathv-c) vs Compiled Rust (libmathv-rs)
 *
 * Re-uses the canonical fixtures, 1-bit malleability sweep, and seeded mutation generator
 * from `run_phase1_tests.js` and asserts ZERO disagreements across ALL 10,500 cases on:
 *   verdict, error_code, error_offset, step_gas_used, byte_size,
 *   spec_hash, theorem_hash, proof_hash, axiom_hashes[], dependency_hashes[].
 * (Only `kernel_id` - 1 for C11, 2 for Rust - is excluded per mathv_abi.h.)
 */
const fs = require('fs');
const path = require('path');
const { execFileSync, spawnSync } = require('child_process');

const KF_DIR = __dirname;
const ROOT = path.resolve(KF_DIR, '..', '..');
const BUILD_DIR = path.join(KF_DIR, 'build');
const EXE = process.platform === 'win32' ? '.exe' : '';
const DRIVER_C = path.join(BUILD_DIR, 'fuzz_driver_c' + EXE);
const DRIVER_RS = path.join(BUILD_DIR, 'fuzz_driver_rs' + EXE);
const RUST_RELEASE_DIR = path.join(ROOT, 'kernel', 'mathv-rs', 'target', 'release');
const RUST_LIB = process.platform === 'win32'
  ? path.join(RUST_RELEASE_DIR, 'libmathv_rs.dll.a')
  : (process.platform === 'darwin'
      ? path.join(RUST_RELEASE_DIR, 'libmathv_rs.dylib')
      : path.join(RUST_RELEASE_DIR, 'libmathv_rs.so'));
const RUST_BIN = path.join(RUST_RELEASE_DIR, 'mathv-rs' + EXE);

function findGcc() {
  for (const c of ['gcc', 'C:\\msys64\\mingw64\\bin\\gcc.exe', 'C:\\msys64\\ucrt64\\bin\\gcc.exe']) {
    try {
      const env = Object.assign({}, process.env);
      if (path.isAbsolute(c)) env.PATH = path.dirname(c) + path.delimiter + (env.PATH || '');
      execFileSync(c, ['--version'], { stdio: 'pipe', env });
      return { bin: c, env };
    } catch (_) {}
  }
  return null;
}

function loadPhase1Helpers() {
  const fzSrc = fs.readFileSync(path.join(KF_DIR, 'run_phase1_tests.js'), 'utf8');
  const normDir = KF_DIR.replace(/\\/g, '/');
  const modSrc = fzSrc
    .replace('main();', 'module.exports = { buildFixtures, encodeBatch, makeRng };')
    .replace(/require\('\.\//g, `require('${normDir}/`);
  const tmpFile = path.join(BUILD_DIR, '_dual_helpers_tmp.js');
  fs.mkdirSync(BUILD_DIR, { recursive: true });
  fs.writeFileSync(tmpFile, modSrc, 'utf8');
  try {
    return require(tmpFile);
  } finally {
    fs.rmSync(tmpFile, { force: true });
  }
}

function ensureDrivers() {
  if (!fs.existsSync(DRIVER_C)) {
    throw new Error(`Missing C11 fuzz driver at ${DRIVER_C} (run run_phase1_tests.js first).`);
  }
  if (!fs.existsSync(DRIVER_RS)) {
    if (!fs.existsSync(RUST_LIB)) {
      return false;
    }
    const gcc = findGcc();
    if (!gcc) return false;
    const args = [
      '-std=c11', '-O2', '-Wall', '-Wextra', '-Wpedantic', '-Werror',
      path.join(KF_DIR, 'fuzz_driver_c.c'),
      RUST_LIB,
      ...(process.platform === 'win32' ? [] : ['-Wl,-rpath,' + RUST_RELEASE_DIR]),
      '-o', DRIVER_RS,
    ];
    execFileSync(gcc.bin, args, { stdio: 'pipe', env: gcc.env });
  }
  return true;
}

function main() {
  if (!fs.existsSync(RUST_BIN) || !ensureDrivers()) {
    console.log('SKIP dual_c_rs: Rust kernel (libmathv-rs) not built yet on this machine.');
    process.exit(0);
  }

  const builder = require(path.join(KF_DIR, 'builder.js'));
  const { buildFixtures, encodeBatch, makeRng } = loadPhase1Helpers();
  const fx = buildFixtures();
  const cases = [];

  for (const v of fx.valid) cases.push({ label: 'VALID:' + v.name, spec: v.spec, mpb: v.mpb });
  for (const [n, s, m, l] of fx.neg) cases.push({ label: 'NEG:' + n, spec: s, mpb: m, ...l });
  for (const v of fx.valid.slice(0, 3)) {
    for (let bi = 0; bi < v.mpb.length; bi++) {
      for (let bit = 0; bit < 8; bit++) {
        const mut = Buffer.from(v.mpb);
        mut[bi] ^= (1 << bit);
        cases.push({ label: `FLIP:${v.name}@${bi}.${bit}`, spec: v.spec, mpb: mut });
      }
    }
  }
  const rng = makeRng(0xC0DEC0DE);
  while (cases.length < 10500) {
    const base = fx.valid[Math.floor(rng() * fx.valid.length)];
    const mode = Math.floor(rng() * 5);
    let sp = Buffer.from(base.spec), mp = Buffer.from(base.mpb);
    if (mode === 0) {
      const k = 1 + Math.floor(rng() * 4);
      for (let j = 0; j < k; j++) mp[Math.floor(rng() * mp.length)] ^= (1 + Math.floor(rng() * 255));
    } else if (mode === 1) {
      if (rng() < 0.5 && mp.length > 1) mp = mp.subarray(0, Math.floor(rng() * mp.length));
      else if (sp.length > 1) sp = sp.subarray(0, Math.floor(rng() * sp.length));
    } else if (mode === 2) {
      const pos = Math.floor(rng() * sp.length);
      sp[pos] ^= (1 + Math.floor(rng() * 255));
      builder.sha256(Buffer.concat([Buffer.from('MATHLANG'), Buffer.from([1]), Buffer.from('SPEC'), sp])).copy(mp, 8);
    } else if (mode === 3) {
      const ex = Buffer.from([Math.floor(rng() * 256), Math.floor(rng() * 256)]);
      mp = Buffer.concat([mp, ex]);
      if (rng() < 0.5) mp.writeUInt32LE(mp.length, 72);
    } else {
      mp[76 + Math.floor(rng() * Math.max(1, mp.length - 76))] = Math.floor(rng() * 256);
    }
    cases.push({ label: 'FUZZ:' + cases.length, spec: sp, mpb: mp });
  }

  const payload = encodeBatch(cases);
  const rsEnv = Object.assign({}, process.env, {
    PATH: RUST_RELEASE_DIR + path.delimiter + (process.env.PATH || ''),
    LD_LIBRARY_PATH: RUST_RELEASE_DIR + path.delimiter + (process.env.LD_LIBRARY_PATH || ''),
  });

  const t0 = Date.now();
  const rC = spawnSync(DRIVER_C, [], { input: payload, maxBuffer: 128 * 1024 * 1024 });
  const msC = Date.now() - t0;
  const t1 = Date.now();
  const rR = spawnSync(DRIVER_RS, [], { input: payload, maxBuffer: 128 * 1024 * 1024, env: rsEnv });
  const msR = Date.now() - t1;

  if (rC.status !== 0 || rR.status !== 0) {
    throw new Error(`Dual fuzz driver exited abnormally: C=${rC.status} RS=${rR.status}`);
  }

  const lC = rC.stdout.toString('utf8').trimEnd().split('\n');
  const lR = rR.stdout.toString('utf8').trimEnd().split('\n');
  let diff = 0, gasOnly = 0, nonGas = 0, acc = 0;
  for (let i = 0; i < cases.length; i++) {
    const c = lC[i].trim(), r = lR[i].trim();
    if (c.startsWith('1 ')) acc++;
    if (c !== r) {
      diff++;
      const cp = c.split(' '), rp = r.split(' ');
      const cNoGas = [...cp]; cNoGas[3] = 'X';
      const rNoGas = [...rp]; rNoGas[3] = 'X';
      if (cNoGas.join(' ') === rNoGas.join(' ')) gasOnly++;
      else {
        nonGas++;
        if (nonGas <= 10) console.error(`NON_GAS_DIFF ${cases[i].label}\n  C : ${c}\n  RS: ${r}`);
      }
    }
  }
  console.log(`Dual C11 vs Rust fuzz     : ${cases.length} cases (${acc} ACCEPT, ${cases.length - acc} REJECT) | ${diff} diffs (gasOnly=${gasOnly}, nonGas=${nonGas}) | C11=${msC} ms, Rust=${msR} ms`);
  if (diff !== 0) process.exit(1);
}

main();
