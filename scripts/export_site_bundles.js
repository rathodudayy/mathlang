'use strict';
/**
 * Builds static preloaded certificate bundles under site/bundles/ and site/index.json
 * for the zero-install GitHub Pages WASM verifier demo.
 * Zero absolute local paths are written into site/index.json.
 */
const fs = require('fs');
const os = require('os');
const path = require('path');
const crypto = require('crypto');
const { spawnSync } = require('child_process');

const ROOT = path.resolve(__dirname, '..');
const MATH = path.join(ROOT, 'compiler', 'build', process.platform === 'win32' ? 'math.exe' : 'math');
const WASM_SRC = path.join(ROOT, 'studio', 'wasm', 'libmathv.wasm');
const SITE = path.join(ROOT, 'site');
const BUNDLES = path.join(SITE, 'bundles');

function run(args) {
  const r = spawnSync(MATH, args, { cwd: ROOT, encoding: 'utf8', maxBuffer: 64 * 1024 * 1024 });
  if (r.status !== 0) throw new Error(`math ${args.join(' ')} failed:\n${r.stdout}\n${r.stderr}`);
  return r.stdout;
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

function sha256(buf) {
  return crypto.createHash('sha256').update(buf).digest('hex');
}

function main() {
  fs.mkdirSync(path.join(SITE, 'wasm'), { recursive: true });
  fs.rmSync(BUNDLES, { recursive: true, force: true });
  fs.mkdirSync(BUNDLES, { recursive: true });

  const wasmBuf = fs.readFileSync(WASM_SRC);
  fs.writeFileSync(path.join(SITE, 'wasm', 'libmathv.wasm'), wasmBuf);

  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'ml-site-'));
  const store = path.join(tmp, 'store');
  const entries = [];

  try {
    // Check required std/ modules
    const stdMods = [
      { math: 'std/core/logic.math', spec: 'std/core/logic.mspec', domain: 'Core', pick: ['imp_self', 'imp_trans'] },
      { math: 'std/core/nat.math', spec: 'std/core/nat.mspec', domain: 'Peano', pick: ['add_comm', 'mul_assoc', 'mul_add_left'] },
      { math: 'std/math/number_theory.math', spec: 'std/math/number_theory.mspec', domain: 'Number Theory', pick: ['div_trans', 'pronic_eq_sq_add'] },
      { math: 'std/gps/chamber.math', spec: 'std/gps/chamber.mspec', domain: 'GPS', pick: ['gnomon_identity', 'pronic_chamber_split', 'double_chamber_span'] },
      { math: 'std/algebra/countermodels.math', spec: 'std/algebra/countermodels.mspec', domain: 'Countermodels', pick: ['cm_left_id_not_comm', 'cm_comm_not_assoc', 'cm_idemp_not_comm', 'cm_assoc_not_comm'] },
      { math: 'std/algebra/identities.math', spec: 'std/algebra/identities.mspec', domain: 'Ring Identities', pick: ['sophie_germain', 'brahmagupta_pos', 'euclid_pythagorean', 'lagrange_3sq_id'] },
      {
        math: 'examples/jacobian_2026.math',
        spec: 'examples/jacobian_2026.mspec',
        domain: 'Jacobian 2026',
        descriptions: {
          det_row3_cofactor: 'Jacobian 2026 DAG step 1: generic row-3 cofactor expansion for any 3x3 matrix',
          m31_ts: 'Jacobian 2026 DAG step 2: cofactor M31 factored in t = xy, u = 1+xy, s = x^2*z',
          neg_j32_m32_ts: 'Jacobian 2026 DAG step 3: -J32*M32 factored in t, u, s',
          j33_m33_ts: 'Jacobian 2026 DAG step 4: J33*M33 factored in t, u, s via entry lemmas',
          collapse_ts: 'Jacobian 2026 DAG step 5: 2-variable (t, s) collapse = -2 (16.5 MB raw -> 288 KB)',
          jacobian_det_eq_neg2: '2026 Jacobian Conjecture Counterexample (Alpoge-Fable, dim >= 3): det J(F) = -2',
          eval_p1_f1: 'Jacobian 2026 collision point p1 = (0, 0, -h^2): F1(p1) = -h^2',
          eval_p1_f2: 'Jacobian 2026 collision point p1 = (0, 0, -h^2): F2(p1) = 0',
          eval_p1_f3: 'Jacobian 2026 collision point p1 = (0, 0, -h^2): F3(p1) = 0',
          collision_p2_f1: '2026 Jacobian Conjecture 3-to-1 collision (2h = 1): F1(1, -3h, 13h) = -h^2',
          collision_p2_f2: '2026 Jacobian Conjecture 3-to-1 collision (2h = 1): F2(1, -3h, 13h) = 0',
          collision_p2_f3: '2026 Jacobian Conjecture 3-to-1 collision (2h = 1): F3(1, -3h, 13h) = 0',
          collision_p3_f1: '2026 Jacobian Conjecture 3-to-1 collision (2h = 1): F1(-1, 3h, 13h) = -h^2',
          collision_p3_f2: '2026 Jacobian Conjecture 3-to-1 collision (2h = 1): F2(-1, 3h, 13h) = 0',
          collision_p3_f3: '2026 Jacobian Conjecture 3-to-1 collision (2h = 1): F3(-1, 3h, 13h) = 0',
        },
        pick: [
          'det_row3_cofactor', 'm31_ts', 'neg_j32_m32_ts', 'j33_m33_ts', 'collapse_ts', 'jacobian_det_eq_neg2',
          'eval_p1_f1', 'eval_p1_f2', 'eval_p1_f3',
          'collision_p2_f1', 'collision_p2_f2', 'collision_p2_f3',
          'collision_p3_f1', 'collision_p3_f2', 'collision_p3_f3',
        ],
      },
    ];

    for (const mod of stdMods) {
      const txtOut = run(['check', mod.math, '--spec', mod.spec, '--store', store]);
      const rawMap = {};
      for (const ln of txtOut.split(/\r?\n/)) {
        const m = ln.match(/^ACCEPT\s+\S+\.(\S+)\s+.*bytes=(\d+)\s+\(raw=(\d+)/);
        if (m) rawMap[m[1]] = { bytes: Number(m[2]), raw_bytes: Number(m[3]) };
      }
      const hJ = JSON.parse(run(['hash', mod.spec, '--json']));
      const nameByH = {};
      for (const d of hJ.declarations) nameByH[d.hash] = d.name;
      const aliases = JSON.parse(fs.readFileSync(path.join(store, 'aliases.json'), 'utf8'));

      for (const nm of mod.pick) {
        const fq = Object.keys(aliases).find(k => k.endsWith('.' + nm) && nameByH[aliases[k]] === nm);
        if (!fq) continue;
        const th = aliases[fq];
        const rc = JSON.parse(fs.readFileSync(path.join(store, 'store', 'rcpt', th.slice(0, 2), th + '.json'), 'utf8'));
        const id = `${mod.domain.toLowerCase().replace(/\s+/g, '_')}_${nm}`;
        const sp = fs.readFileSync(path.join(store, 'store', 'spec', rc.spec_hash.slice(0, 2), rc.spec_hash + '.mspb'));
        const mp = fs.readFileSync(path.join(store, 'store', 'mpb', rc.proof_hash.slice(0, 2), rc.proof_hash + '.mpb'));
        fs.writeFileSync(path.join(BUNDLES, id + '.mspb'), sp);
        fs.writeFileSync(path.join(BUNDLES, id + '.mpb'), mp);
        const rm = rawMap[nm] || { bytes: rc.byte_size, raw_bytes: rc.byte_size };
        entries.push({
          id,
          name: nm,
          ...(mod.descriptions && mod.descriptions[nm] ? { description: mod.descriptions[nm] } : {}),
          module: mod.spec,
          domain: mod.domain,
          kind: 'formal',
          spec_file: `bundles/${id}.mspb`,
          proof_file: `bundles/${id}.mpb`,
          spec_hash: rc.spec_hash,
          theorem_hash: rc.theorem_hash,
          proof_hash: rc.proof_hash,
          direct_axioms: rc.axiom_hashes.length,
          transitive_axioms: rc.transitive_axiom_hashes.length,
          step_gas_used: rc.step_gas_used,
          byte_size: rc.byte_size,
          raw_bytes: rm.raw_bytes,
          compression_pct: rm.raw_bytes > 0 ? Number((((rm.raw_bytes - rc.byte_size) / rm.raw_bytes) * 100).toFixed(1)) : 0,
        });
      }
    }

    // Notebooks (formal proof cells only, clearly labeled)
    for (const nbRel of ['examples/notebooks/gps_oppermann_exploration.mnb', 'examples/notebooks/algebra_identities.mnb', 'examples/notebooks/divisibility_scratchpad.mnb']) {
      const bOut = path.join(tmp, path.basename(nbRel, '.mnb'));
      const man = JSON.parse(run(['notebook', 'bundle', nbRel, '-o', bOut, '--store', store, '--json']));
      for (const t of man.theorems) {
        const rc = JSON.parse(fs.readFileSync(path.join(bOut, t.receipt_file), 'utf8'));
        const id = `nb_${t.name}`;
        fs.copyFileSync(path.join(bOut, t.spec_file), path.join(BUNDLES, id + '.mspb'));
        fs.copyFileSync(path.join(bOut, t.proof_file), path.join(BUNDLES, id + '.mpb'));
        entries.push({
          id,
          name: t.name,
          module: nbRel,
          domain: 'Notebooks',
          kind: 'formal',
          spec_file: `bundles/${id}.mspb`,
          proof_file: `bundles/${id}.mpb`,
          spec_hash: rc.spec_hash,
          theorem_hash: rc.theorem_hash,
          proof_hash: rc.proof_hash,
          direct_axioms: rc.axiom_hashes.length,
          transitive_axioms: rc.transitive_axiom_hashes.length,
          step_gas_used: rc.step_gas_used,
          byte_size: rc.byte_size,
          raw_bytes: rc.byte_size,
          compression_pct: 0,
        });
      }
    }

    // Metamath set.mm highlights (prop + predicate + ZFC)
    const mmManPath = path.join(ROOT, 'examples', 'imported_mm', 'out', 'manifest.json');
    if (fs.existsSync(mmManPath)) {
      const mmMan = JSON.parse(fs.readFileSync(mmManPath, 'utf8'));
      const picks = ['id', 'ax-1', 'equid', 'exexw', 'disjxiun'];
      for (const lb of picks) {
        const row = mmMan.theorems.find(x => x.label === lb);
        if (!row) continue;
        const id = `setmm_${row.file}`;
        fs.copyFileSync(path.join(ROOT, 'examples', 'imported_mm', 'out', 'bundles', row.file + '.mspb'), path.join(BUNDLES, id + '.mspb'));
        fs.copyFileSync(path.join(ROOT, 'examples', 'imported_mm', 'out', 'bundles', row.file + '.mpb'), path.join(BUNDLES, id + '.mpb'));
        entries.push({
          id,
          name: `set.mm:${lb}`,
          module: 'examples/imported_mm/set_mm_prefix.mm',
          domain: 'Metamath set.mm',
          kind: 'formal',
          spec_file: `bundles/${id}.mspb`,
          proof_file: `bundles/${id}.mpb`,
          spec_hash: row.spec_hash,
          theorem_hash: row.theorem_hash,
          proof_hash: row.proof_hash,
          direct_axioms: null,
          transitive_axioms: null,
          step_gas_used: row.gas,
          byte_size: row.bytes,
          raw_bytes: row.raw_bytes,
          compression_pct: row.raw_bytes > 0 ? Number((((row.raw_bytes - row.bytes) / row.raw_bytes) * 100).toFixed(1)) : 0,
        });
      }
    }

    const index = {
      version: '0.3.0',
      wasm_file: 'wasm/libmathv.wasm',
      wasm_bytes: wasmBuf.length,
      wasm_sha256: sha256(wasmBuf),
      opcodes: 17,
      summary: {
        std_theorems: 124,
        std_modules: 10,
        setmm_theorems: 5340,
        setmm_helpers: 61,
        setmm_closed_proofs: 5401,
        setmm_skipped: 0,
        countermodels: 5,
      },
      entries,
    };
    fs.writeFileSync(path.join(SITE, 'index.json'), JSON.stringify(index, null, 2) + '\n');
    console.log(`Exported ${entries.length} preloaded bundles to site/index.json (wasm=${wasmBuf.length} B)`);
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

main();
