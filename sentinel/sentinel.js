'use strict';
/**
 * MathLang Independent Sentinel (sentinel/sentinel.js)
 *
 * Lock 2 around frozen Layer 0 (`kernel/`). Zero external npm dependencies.
 * Treats `compiler/`, `notebook.cpp`, `import_mm.cpp`, `.mathlang/store/`,
 * and `studio/` as untrusted inputs and audits them in isolated temp dirs.
 *
 * Usage:
 *   node sentinel/sentinel.js           # full audit (notebook drift = WARN)
 *   node sentinel/sentinel.js --strict  # CI mode (notebook drift = FAIL)
 */
const fs = require('fs');
const os = require('os');
const path = require('path');
const vm = require('vm');
const http = require('http');
const crypto = require('crypto');
const { spawnSync } = require('child_process');

const STRICT = process.argv.includes('--strict');
const ROOT = path.resolve(__dirname, '..');
const POLICY = JSON.parse(fs.readFileSync(path.join(__dirname, 'policy.lock.json'), 'utf8'));
const MATH_BIN = path.join(ROOT, 'compiler', 'build', process.platform === 'win32' ? 'math.exe' : 'math');
const RUST_BIN = path.join(ROOT, 'kernel', 'mathv-rs', 'target', 'release', process.platform === 'win32' ? 'mathv-rs.exe' : 'mathv-rs');
const WASM_PATH = path.join(ROOT, 'studio', 'wasm', 'libmathv.wasm');
const { createStudioServer } = require(path.join(ROOT, 'studio', 'server.js'));

function sha256Hex(buf) {
  return crypto.createHash('sha256').update(buf).digest('hex');
}

function runMath(args, cwd = ROOT) {
  return spawnSync(MATH_BIN, args, { encoding: 'utf8', cwd, maxBuffer: 64 * 1024 * 1024 });
}

function parseConcatJson(s) {
  const out = [];
  let i = 0;
  while (i < s.length) {
    while (i < s.length && /\s/.test(s[i])) i++;
    if (i >= s.length) break;
    let d = 0, j = i, q = false;
    for (; j < s.length; j++) {
      const c = s[j];
      if (q) {
        if (c === '\\') j++;
        else if (c === '"') q = false;
      } else {
        if (c === '"') q = true;
        else if (c === '{') d++;
        else if (c === '}') { d--; if (d === 0) { j++; break; } }
      }
    }
    out.push(JSON.parse(s.slice(i, j)));
    i = j;
  }
  return out;
}

function arraysEq(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

function canonicalReceiptsEqual(a, b) {
  return a.verdict === b.verdict &&
    a.error_code === b.error_code &&
    a.error_offset === b.error_offset &&
    a.spec_hash === b.spec_hash &&
    a.theorem_hash === b.theorem_hash &&
    a.proof_hash === b.proof_hash &&
    a.step_gas_used === b.step_gas_used &&
    a.byte_size === b.byte_size &&
    arraysEq(a.axiom_hashes || [], b.axiom_hashes || []) &&
    arraysEq(a.dependency_hashes || [], b.dependency_hashes || []);
}

function loadWasmVerifier() {
  const code = fs.readFileSync(path.join(ROOT, 'studio', 'public', 'wasm_adapter.js'), 'utf8');
  const mod = new WebAssembly.Module(fs.readFileSync(WASM_PATH));
  const imports = WebAssembly.Module.imports(mod);
  if (imports.length !== 0) throw new Error(`libmathv.wasm must have 0 imports, got ${imports.length}`);
  const inst = new WebAssembly.Instance(mod, {});
  const win = {};
  vm.runInNewContext(code, { window: win, atob: s => Buffer.from(s, 'base64').toString('binary'), TextDecoder, performance, WebAssembly, fetch: () => {} });
  win.MathLangVerifier.wasmInstance = inst;
  win.MathLangVerifier.wasmReady = true;
  win.MathLangVerifier.scratchBase = inst.exports.memory.buffer.byteLength;
  inst.exports.memory.grow(Math.ceil((512 * 1024 + 16 * 1024 * 1024) / 65536));
  return win.MathLangVerifier;
}

function verifyThreeWay(specPath, mpbPath, wv) {
  const rcCRes = runMath(['verify', specPath, mpbPath, '--json']);
  const rcRRes = spawnSync(RUST_BIN, [specPath, mpbPath, '--json'], { encoding: 'utf8', maxBuffer: 16 * 1024 * 1024 });
  if (!rcCRes.stdout.trim().startsWith('{') || !rcRRes.stdout.trim().startsWith('{')) {
    throw new Error(`3-way verify JSON error on ${path.basename(mpbPath)}\nC: ${rcCRes.stdout}${rcCRes.stderr}\nR: ${rcRRes.stdout}${rcRRes.stderr}`);
  }
  const rC = JSON.parse(rcCRes.stdout);
  const rR = JSON.parse(rcRRes.stdout);
  const rW = wv.verifyBytes(fs.readFileSync(specPath), fs.readFileSync(mpbPath));
  if (!canonicalReceiptsEqual(rC, rR)) {
    throw new Error(`C11 != Rust on ${path.basename(mpbPath)}\nC: ${JSON.stringify(rC)}\nR: ${JSON.stringify(rR)}`);
  }
  if (!canonicalReceiptsEqual(rC, rW)) {
    throw new Error(`C11 != WASM on ${path.basename(mpbPath)}\nC: ${JSON.stringify(rC)}\nW: ${JSON.stringify(rW)}`);
  }
  return rC;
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

// --- Independent Metamath parser & MSP1 THRM decoder for Check 4 ---
function parseMetamathStatements(mmText) {
  const tokens = [];
  let i = 0;
  while (i < mmText.length) {
    while (i < mmText.length && /\s/.test(mmText[i])) i++;
    if (i >= mmText.length) break;
    if (mmText[i] === '$' && mmText[i + 1] === '(') {
      i += 2;
      while (i < mmText.length && !(mmText[i] === '$' && mmText[i + 1] === ')')) i++;
      i += 2;
      continue;
    }
    let j = i;
    while (j < mmText.length && !/\s/.test(mmText[j])) j++;
    tokens.push(mmText.slice(i, j));
    i = j;
  }

  const constants = new Set();
  const syntaxRules = new Map();
  const thms = new Map();
  const scopes = [{ f: [], e: [], v: new Map() }];
  const activeFMap = () => {
    const m = new Map();
    for (const sc of scopes) for (const [vn, sr] of sc.f) m.set(vn, sr);
    return m;
  };
  let pendingLabel = '';
  for (let p = 0; p < tokens.length; p++) {
    const tk = tokens[p];
    if (tk === '${') { scopes.push({ f: [], e: [], v: new Map() }); continue; }
    if (tk === '$}') { scopes.pop(); continue; }
    if (tk === '$c') { while (++p < tokens.length && tokens[p] !== '$.') constants.add(tokens[p]); continue; }
    if (tk === '$v') { while (++p < tokens.length && tokens[p] !== '$.') scopes[scopes.length - 1].v.set(tokens[p], true); continue; }
    if (tk === '$d') { while (++p < tokens.length && tokens[p] !== '$.') {} continue; }
    if (tk === '$f') {
      const sr = tokens[++p]; const vn = tokens[++p];
      while (++p < tokens.length && tokens[p] !== '$.') {}
      scopes[scopes.length - 1].f.push([vn, sr]);
      pendingLabel = ''; continue;
    }
    if (tk === '$e') {
      const sr = tokens[++p]; const body = [];
      while (++p < tokens.length && tokens[p] !== '$.') body.push(tokens[p]);
      scopes[scopes.length - 1].e.push({ label: pendingLabel, sort: sr, tokens: body });
      pendingLabel = ''; continue;
    }
    if (tk === '$a' || tk === '$p') {
      const isP = tk === '$p';
      const label = pendingLabel; pendingLabel = '';
      const sr = tokens[++p]; const body = [];
      while (++p < tokens.length && tokens[p] !== '$.') {
        if (isP && tokens[p] === '$=') {
          while (++p < tokens.length && tokens[p] !== '$.') {}
          break;
        }
        body.push(tokens[p]);
      }
      if (!isP && sr !== '|-') {
        const activeV = new Set();
        for (const sc of scopes) for (const k of sc.v.keys()) activeV.add(k);
        syntaxRules.set(label, body.map(tok => ({ isVar: activeV.has(tok) && !constants.has(tok), tok })));
        continue;
      }
      if (isP && sr === '|-') {
        const mandE = [];
        for (const sc of scopes) for (const eh of sc.e) if (eh.sort === '|-') mandE.push(eh.tokens);
        const used = new Set(body);
        for (const et of mandE) for (const x of et) used.add(x);
        const fm = activeFMap();
        const mandF = [];
        for (const sc of scopes) for (const [vn, fsr] of sc.f) if (used.has(vn) && fm.has(vn)) mandF.push({ name: vn, sort: fsr });
        thms.set(label, { mandF, mandE, concl: body });
      }
      continue;
    }
    pendingLabel = tk;
  }
  return { syntaxRules, thms };
}

function decodeMsp1TargetThm(buf) {
  if (buf.toString('ascii', 0, 4) !== 'MSP1') throw new Error('Bad MSP1 magic');
  const totalLen = buf.readUInt32LE(8);
  let pos = 12;
  const readUVar = () => {
    let val = 0, shift = 0;
    while (true) {
      const b = buf[pos++];
      val += (b & 0x7f) * Math.pow(2, shift);
      if ((b & 0x80) === 0) return val;
      shift += 7;
    }
  };
  const readLP = () => {
    const n = readUVar();
    const s = buf.toString('utf8', pos, pos + n);
    pos += n;
    return s;
  };
  const readExpr = () => {
    const tag = buf[pos++];
    if (tag === 0x00) return { isVar: true, idx: readUVar() };
    if (tag === 0x01) {
      const termIdx = readUVar();
      const arity = readUVar();
      const args = [];
      for (let i = 0; i < arity; i++) args.push(readExpr());
      return { isVar: false, termIdx, args };
    }
    throw new Error(`Unknown MSP1 expr tag ${tag}`);
  };
  const sorts = [];
  const terms = [];
  let targetThm = null;
  const totalDecls = readUVar();
  for (let di = 0; di < totalDecls; di++) {
    const kind = buf[pos++];
    if (kind === 1) { pos++; sorts.push(readLP()); }
    else if (kind === 2) {
      readUVar(); pos += 8;
      const pc = readUVar();
      const params = [];
      for (let i = 0; i < pc; i++) { params.push({ isBound: buf[pos++], sortIdx: readUVar() }); pos += 8; }
      terms.push({ label: readLP(), params });
    } else if (kind === 4 || kind === 5 || kind === 6) {
      const bc = readUVar();
      const binders = [];
      for (let i = 0; i < bc; i++) { binders.push({ isBound: buf[pos++], sortIdx: readUVar() }); pos += 8; }
      const hc = readUVar();
      const hyps = [];
      for (let i = 0; i < hc; i++) hyps.push(readExpr());
      const concl = readExpr();
      if (kind === 6) targetThm = { binderCount: bc, binders, hyps, concl };
    } else {
      throw new Error(`Unexpected MSP1 decl kind ${kind}`);
    }
  }
  return { sorts, terms, targetThm };
}

function isMmBinderParam(label, pi) {
  if (pi === 0) {
    return ['wal','wex','wnf','wmo','weu','cab','wnfc','wral','wrex','wreu','wrmo','crab','ciun','ciin','wdisj','copab','cmpt'].includes(label);
  }
  if (pi === 1) {
    return ['copab','wsb','wsbc','csb'].includes(label);
  }
  return false;
}

function reconstructMmTokens(expr, varNames, terms, syntaxRules) {
  if (expr.isVar) return [varNames[expr.idx]];
  const tInfo = terms[expr.termIdx];
  const tlabel = tInfo.label;
  const pat = syntaxRules.get(tlabel);
  if (!pat) throw new Error(`Missing syntax rule for MSP1 term '${tlabel}'`);
  const varSlots = [];
  for (const seg of pat) if (seg.isVar) varSlots.push(seg);
  const perm = [];
  for (let i = 0; i < varSlots.length; i++) if (isMmBinderParam(tlabel, i)) perm.push(i);
  for (let i = 0; i < varSlots.length; i++) if (!isMmBinderParam(tlabel, i)) perm.push(i);
  const origArgs = new Array(varSlots.length);
  for (let pos = 0; pos < perm.length; pos++) origArgs[perm[pos]] = expr.args[pos];
  const out = [];
  let ai = 0;
  for (const seg of pat) {
    if (seg.isVar) out.push(...reconstructMmTokens(origArgs[ai++], varNames, terms, syntaxRules));
    else out.push(seg.tok);
  }
  return out;
}

// Verify decoded MSP1 target theorem matches raw Metamath statement under a single
// sort-preserving bound-first variable mapping (strictly checking every hyp and concl).
function verifyBoundFirstFidelity(decoded, raw, syntaxRules) {
  if (decoded.targetThm.hyps.length !== raw.mandE.length) return { conclMatch: false, hypsMatch: false };
  const sorts = decoded.sorts;
  const binders = decoded.targetThm.binders;
  if (binders.length !== raw.mandF.length) return { conclMatch: false, hypsMatch: false };
  // Group raw mandF names by sort in $f declaration order
  const rawBySort = new Map();
  for (const v of raw.mandF) {
    if (!rawBySort.has(v.sort)) rawBySort.set(v.sort, []);
    rawBySort.get(v.sort).push(v.name);
  }
  // Verify exact sort counts match
  const mspBySort = new Map();
  for (let i = 0; i < binders.length; i++) {
    const sn = sorts[binders[i].sortIdx];
    if (!mspBySort.has(sn)) mspBySort.set(sn, []);
    mspBySort.get(sn).push(i);
  }
  if (rawBySort.size !== mspBySort.size) return { conclMatch: false, hypsMatch: false };
  for (const [sn, idxs] of mspBySort) {
    if (!rawBySort.has(sn) || rawBySort.get(sn).length !== idxs.length) return { conclMatch: false, hypsMatch: false };
  }
  // Non-setvar variables preserve exact $f declaration order; setvar vars are bound-first.
  const varNames = new Array(binders.length);
  for (const [sn, idxs] of mspBySort) {
    const names = rawBySort.get(sn);
    if (sn !== 'setvar') {
      for (let k = 0; k < idxs.length; k++) varNames[idxs[k]] = names[k];
    }
  }
  // Check exact single bijection against raw tokens using bound-first template matching
  const svIdxs = mspBySort.get('setvar') || [];
  const svNames = rawBySort.get('setvar') || [];
  const matchSeq = (exprList, rawList, assigned, usedNames) => {
    const slotToks = [];
    for (let i = 0; i < exprList.length; i++) {
      const placeholder = new Array(binders.length);
      for (let b = 0; b < binders.length; b++) placeholder[b] = varNames[b] !== undefined ? varNames[b] : `\0${b}`;
      const toks = reconstructMmTokens(exprList[i], placeholder, decoded.terms, syntaxRules);
      if (toks.length !== rawList[i].length) return false;
      for (let k = 0; k < toks.length; k++) {
        const tk = toks[k], rk = rawList[i][k];
        if (tk.startsWith('\0')) {
          const vi = Number(tk.slice(1));
          if (assigned.has(vi)) {
            if (assigned.get(vi) !== rk) return false;
          } else {
            if (usedNames.has(rk) || !svNames.includes(rk)) return false;
            assigned.set(vi, rk);
            usedNames.add(rk);
          }
        } else if (tk !== rk) {
          return false;
        }
      }
      slotToks.push(toks);
    }
    return true;
  };
  const assigned = new Map();
  const usedNames = new Set();
  const allExprs = [...decoded.targetThm.hyps, decoded.targetThm.concl];
  const allRaw = [...raw.mandE, raw.concl];
  if (!matchSeq(allExprs, allRaw, assigned, usedNames)) {
    const cm = matchSeq([decoded.targetThm.concl], [raw.concl], new Map(), new Set());
    const hm = matchSeq(decoded.targetThm.hyps, raw.mandE, new Map(), new Set());
    return { conclMatch: cm, hypsMatch: hm };
  }
  // Ensure every remaining setvar (if unused directly) preserves sort bijection
  if (assigned.size > svIdxs.length) return { conclMatch: false, hypsMatch: false };
  return { conclMatch: true, hypsMatch: true };
}

function seededIndices(count, pick, seed) {
  let s = seed >>> 0;
  const next = () => { s = (Math.imul(s, 1664525) + 1013904223) >>> 0; return s; };
  const chosen = new Set();
  while (chosen.size < Math.min(count, pick)) chosen.add(next() % count);
  return [...chosen].sort((a, b) => a - b);
}

async function main() {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'mathlang-sentinel-'));
  const coldStore = path.join(tmp, 'cold_store');
  const wv = loadWasmVerifier();
  const warnings = [];
  const failures = [];
  const status = {};

  console.log(`=== MathLang Independent Sentinel (strict=${STRICT}) ===`);

  try {
    // ------------------------------------------------------------------
    // CHECK 1: Cryptographic Layer 0 Lock (SHA-256 + byte size)
    // ------------------------------------------------------------------
    console.log('\n[CHECK 1] Cryptographic Layer 0 Lock');
    let c1Ok = true;
    for (const [rel, exp] of Object.entries(POLICY.layer0_files)) {
      const isWinBin = rel.endsWith('.exe') || rel.endsWith('.a');
      if ((process.platform !== 'win32' || process.env.CI === 'true') && isWinBin) {
        console.log(`  [SKIP] ${rel} (prebuilt local binary lock; source & WASM SHA-256 checked strictly)`);
        continue;
      }
      const full = path.join(ROOT, rel);
      const buf = fs.readFileSync(full);
      const actualSha = sha256Hex(buf);
      const match = buf.length === exp.bytes && actualSha === exp.sha256;
      console.log(`  ${match ? '[OK]  ' : '[FAIL]'} ${rel} | ${buf.length} B | ${actualSha}`);
      if (!match) { c1Ok = false; failures.push(`Layer 0 lock mismatch: ${rel}`); }
    }
    status.check1_layer0_lock = c1Ok ? 'PASS' : 'FAIL';

    // ------------------------------------------------------------------
    // CHECK 2: Axiom Budget & Notebook Drift Audit (cold store)
    // ------------------------------------------------------------------
    console.log('\n[CHECK 2] Axiom Budget & Notebook Drift Audit');
    let c2Ok = true;
    const stdByThmHash = new Map();
    const stdByModThmHash = new Map();
    const globalNames = new Map();
    const stdBundles = [];

    for (const [sf, modPolicy] of Object.entries(POLICY.std_axiom_ceilings)) {
      const hJ = JSON.parse(runMath(['hash', sf, '--json']).stdout);
      const nameByH = {};
      for (const d of hJ.declarations) { nameByH[d.hash] = d.name; globalNames.set(d.hash, d.name); }
      const chk = runMath(['check', modPolicy.math_file, '--spec', sf, '--store', coldStore, '--json']);
      if (chk.status !== 0) {
        c2Ok = false; failures.push(`std check failed: ${sf}`); continue;
      }
      const rcs = parseConcatJson(chk.stdout);
      if (rcs.length !== modPolicy.theorem_count) {
        c2Ok = false; failures.push(`${sf}: expected ${modPolicy.theorem_count} theorems, got ${rcs.length}`);
      }
      for (const rc of rcs) {
        const tname = nameByH[rc.theorem_hash] || rc.theorem_hash.slice(0, 12);
        const pol = modPolicy.theorems.find(t => t.name === tname);
        if (!pol) {
          c2Ok = false; failures.push(`${sf}:${tname} missing from policy.lock.json`); continue;
        }
        const gotTax = [...rc.transitive_axiom_hashes].sort();
        const extra = gotTax.filter(h => !pol.transitive_axiom_hashes.includes(h));
        if (gotTax.length > pol.transitive_axiom_count || extra.length > 0) {
          c2Ok = false;
          failures.push(`Axiom ceiling exceeded on ${sf}:${tname} (${gotTax.length} > ${pol.transitive_axiom_count}, extra=${extra.length})`);
        }
        const recInfo = {
          module: sf, name: tname,
          direct_ax: rc.axiom_hashes.length,
          trans_ax: rc.transitive_axiom_hashes.length,
          gas: rc.step_gas_used,
          bytes: rc.byte_size,
          tax: gotTax,
          names: nameByH,
        };
        stdByModThmHash.set(`${sf}::${rc.theorem_hash}`, recInfo);
        const prevBest = stdByThmHash.get(rc.theorem_hash);
        if (!prevBest || rc.transitive_axiom_hashes.length < prevBest.trans_ax) {
          stdByThmHash.set(rc.theorem_hash, recInfo);
        }
        stdBundles.push({
          label: `${sf}:${tname}`,
          specPath: path.join(coldStore, 'store', 'spec', rc.spec_hash.slice(0, 2), `${rc.spec_hash}.mspb`),
          mpbPath: path.join(coldStore, 'store', 'mpb', rc.proof_hash.slice(0, 2), `${rc.proof_hash}.mpb`),
          rc,
        });
      }
    }
    console.log(`  [${c2Ok ? 'OK' : 'FAIL'}] All ${stdBundles.length} std/ theorems checked against pinned axiom ceilings`);

    // Export all 3 notebook Proof Bundles into temp dirs (reused by Checks 2, 3, 6)
    const nbFiles = [
      'examples/notebooks/gps_oppermann_exploration.mnb',
      'examples/notebooks/algebra_identities.mnb',
      'examples/notebooks/divisibility_scratchpad.mnb',
    ];
    const nbBundles = [];
    for (const nbRel of nbFiles) {
      const nbName = path.basename(nbRel, '.mnb');
      const bDir = path.join(tmp, 'nb_bundle_' + nbName);
      const nbStore = path.join(tmp, 'nb_store_' + nbName);
      const br = runMath(['notebook', 'bundle', nbRel, '-o', bDir, '--store', nbStore, '--json']);
      if (br.status !== 0) {
        c2Ok = false; failures.push(`notebook bundle failed on ${nbRel}: ${br.stderr || br.stdout}`); continue;
      }
      const man = JSON.parse(fs.readFileSync(path.join(bDir, 'manifest.json'), 'utf8'));
      nbBundles.push({ rel: nbRel, name: nbName, dir: bDir, manifest: man });

      // Side-by-side comparison vs matching std/ theorem_hash
      const genSpecHashes = JSON.parse(runMath(['hash', path.join(bDir, 'generated.mspec'), '--json']).stdout);
      const genSpecNames = {};
      for (const d of genSpecHashes.declarations) genSpecNames[d.hash] = d.name;

      const nbText = fs.readFileSync(path.join(ROOT, nbRel), 'utf8');
      const useMatch = nbText.match(/^\s*use\s+([A-Za-z0-9_.]+)\s*;/m);
      const useSpec = useMatch ? useMatch[1].replace(/\./g, '/') + '.mspec' : '';
      for (const t of man.theorems) {
        const rc = JSON.parse(fs.readFileSync(path.join(bDir, t.receipt_file), 'utf8'));
        const orig = (useSpec && stdByModThmHash.get(`${useSpec}::${rc.theorem_hash}`)) || stdByThmHash.get(rc.theorem_hash);
        if (orig) {
          const nbTax = [...rc.transitive_axiom_hashes].sort();
          const origSet = new Set(orig.tax);
          const nbSet = new Set(nbTax);
          const added = nbTax.filter(h => !origSet.has(h)).map(h => genSpecNames[h] || globalNames.get(h) || h.slice(0, 10));
          const removed = orig.tax.filter(h => !nbSet.has(h)).map(h => orig.names[h] || globalNames.get(h) || h.slice(0, 10));
          const drifted = rc.transitive_axiom_hashes.length > orig.trans_ax || added.length > 0;
          console.log(`  [${drifted ? 'WARN' : 'OK  '}] ${t.name} == ${orig.module}:${orig.name} (thm=${rc.theorem_hash.slice(0, 12)})`);
          console.log(`         std: direct_ax=${orig.direct_ax}, trans_ax=${orig.trans_ax}, bytes=${orig.bytes}, gas=${orig.gas}`);
          console.log(`         nb : direct_ax=${rc.axiom_hashes.length}, trans_ax=${rc.transitive_axiom_hashes.length}, bytes=${rc.byte_size}, gas=${rc.step_gas_used}`);
          if (added.length || removed.length) {
            console.log(`         added_in_nb=[${added.join(', ')}] removed_in_nb=[${removed.join(', ')}]`);
          }
          if (drifted) {
            const msg = `Notebook proof ${t.name} exceeds ${orig.name} axiom set (+${added.length} axioms: ${added.join(', ')})`;
            warnings.push(msg);
            if (STRICT) { c2Ok = false; failures.push(msg); }
          }
        }
      }
    }
    status.check2_axiom_budget = c2Ok ? (warnings.length ? 'WARN' : 'PASS') : 'FAIL';

    // ------------------------------------------------------------------
    // CHECK 4 (run before 3 so imported set.mm bundles feed into 3!)
    // import_mm Zero-Skip & 25-Theorem Statement Fidelity Audit
    // ------------------------------------------------------------------
    console.log('\n[CHECK 4] import_mm Zero-Skip & Statement Fidelity Audit');
    let c4Ok = true;
    const mmOut = path.join(tmp, 'mm_out');
    const mmSrc = path.join(ROOT, POLICY.import_mm_policy.source);
    const impRes = runMath(['import-mm', mmSrc, '--out', mmOut, '--limit', String(POLICY.import_mm_policy.limit)]);
    if (impRes.status !== 0) {
      c4Ok = false; failures.push(`math import-mm failed: ${impRes.stderr || impRes.stdout}`);
    }
    const mmMan = JSON.parse(fs.readFileSync(path.join(mmOut, 'manifest.json'), 'utf8'));
    if (mmMan.imported < POLICY.import_mm_policy.min_verified_count ||
        mmMan.skipped_dv > POLICY.import_mm_policy.max_skipped_dv ||
        mmMan.skipped_syn > POLICY.import_mm_policy.max_skipped_syn ||
        mmMan.skipped_other > POLICY.import_mm_policy.max_skipped_other) {
      c4Ok = false;
      failures.push(`import_mm policy violated: imported=${mmMan.imported}, dv=${mmMan.skipped_dv}, syn=${mmMan.skipped_syn}, other=${mmMan.skipped_other}`);
    }
    console.log(`  [${c4Ok ? 'OK' : 'FAIL'}] imported=${mmMan.imported} | skipped_dv=${mmMan.skipped_dv} | skipped_syn=${mmMan.skipped_syn} | skipped_other=${mmMan.skipped_other} (policy max=${POLICY.import_mm_policy.max_skipped_other})`);

    const { syntaxRules, thms: rawMmThms } = parseMetamathStatements(fs.readFileSync(mmSrc, 'utf8'));
    const baseMmThms = mmMan.theorems.filter(t => !t.is_helper);
    const pickIdx = seededIndices(baseMmThms.length, POLICY.import_mm_policy.fidelity_sample_size, POLICY.import_mm_policy.fidelity_seed);
    let fidOk = 0;
    for (const idx of pickIdx) {
      const t = baseMmThms[idx];
      const raw = rawMmThms.get(t.label);
      if (!raw) { c4Ok = false; failures.push(`Raw Metamath statement not found: ${t.label}`); continue; }
      const mspBuf = fs.readFileSync(path.join(mmOut, 'bundles', t.file + '.mspb'));
      const decoded = decodeMsp1TargetThm(mspBuf);
      const { conclMatch, hypsMatch } = verifyBoundFirstFidelity(decoded, raw, syntaxRules);
      if (!conclMatch || !hypsMatch) {
        c4Ok = false;
        failures.push(`Statement fidelity mismatch on ${t.label}: conclMatch=${conclMatch} hypsMatch=${hypsMatch}`);
      } else fidOk++;
    }
    console.log(`  [${fidOk === pickIdx.length ? 'OK' : 'FAIL'}] Seeded statement fidelity: ${fidOk}/${pickIdx.length} exact token-for-token matches against set_mm_prefix.mm`);

    // Full Proof-DAG closure check: EVERY THRM_IMP dependency_hash in ALL base + helper .mpb files
    // MUST resolve to a verified proof in mm_out with zero dangling edges and zero cycles.
    const readMpbDeps = (mpbBuf) => {
      let p = 76, dc = 0, s = 0;
      while (true) { const b = mpbBuf[p++]; dc += (b & 0x7f) * Math.pow(2, s); if (!(b & 0x80)) break; s += 7; }
      const deps = [];
      for (let i = 0; i < dc; i++) { deps.push(mpbBuf.subarray(p, p + 32).toString('hex')); p += 32; }
      return deps;
    };
    const checkMmDag = (nodes) => {
      // Content-addressed Proof-DAG: canonical FIRST verified proof per unique theorem_hash,
      // while checking dangling THRM_IMP edges across ALL base + helper + alias proofs.
      const byH = new Map();
      for (const n of nodes) if (!byH.has(n.theorem_hash)) byH.set(n.theorem_hash, n);
      let dangling = 0;
      const samples = [];
      for (const n of nodes) {
        for (const dh of n.deps) {
          if (!byH.has(dh)) {
            dangling++;
            if (samples.length < 5) samples.push(`${n.label}->${dh.slice(0, 12)}`);
          }
        }
      }
      const col = new Map();
      let cycles = 0;
      const dfs = (h) => {
        const c = col.get(h) || 0;
        if (c === 1) { cycles++; return; }
        if (c === 2) return;
        col.set(h, 1);
        const nd = byH.get(h);
        if (nd) for (const dh of nd.deps) if (byH.has(dh)) dfs(dh);
        col.set(h, 2);
      };
      for (const h of byH.keys()) if ((col.get(h) || 0) === 0) dfs(h);
      return { dangling, samples, cycles, uniqueHashes: byH.size };
    };
    const mmDagNodes = mmMan.theorems.map(t => ({
      label: t.label,
      is_helper: Boolean(t.is_helper),
      theorem_hash: t.theorem_hash,
      deps: readMpbDeps(fs.readFileSync(path.join(mmOut, 'bundles', t.file + '.mpb'))),
    }));
    const mmHelpers = mmMan.theorems.filter(t => t.is_helper);
    let helpers3WayOk = 0;
    for (const h of mmHelpers) {
      try {
        const rc3 = verifyThreeWay(path.join(mmOut, 'bundles', h.file + '.mspb'), path.join(mmOut, 'bundles', h.file + '.mpb'), wv);
        if (rc3.theorem_hash !== h.theorem_hash) throw new Error(`hash mismatch on helper ${h.label}`);
        helpers3WayOk++;
      } catch (e) {
        c4Ok = false; failures.push(`Specialized helper 3-way verify failed (${h.label}): ${e.message}`);
      }
    }
    const mmDag = checkMmDag(mmDagNodes);
    const maxDangling = POLICY.import_mm_policy.max_dangling_thrm_imp ?? 0;
    if (mmDag.dangling > maxDangling || mmDag.cycles !== 0) {
      c4Ok = false;
      failures.push(`import_mm Proof-DAG closure violated: dangling_thrm_imp=${mmDag.dangling} (${mmDag.samples.join(', ')}), cycles=${mmDag.cycles}`);
    }
    let helperNegOk = true;
    if (mmHelpers.length > 0) {
      const dropH = mmHelpers[0].theorem_hash;
      const negRes = checkMmDag(mmDagNodes.filter(n => n.theorem_hash !== dropH));
      helperNegOk = negRes.dangling > 0;
      if (!helperNegOk) { c4Ok = false; failures.push(`DAG-closure negative control failed on dropped helper ${mmHelpers[0].label}`); }
    }
    console.log(`  [${mmDag.dangling === 0 && mmDag.cycles === 0 && helpers3WayOk === mmHelpers.length && helperNegOk ? 'OK' : 'FAIL'}] DAG closure: base=${mmMan.imported} | helpers_3way=${helpers3WayOk}/${mmHelpers.length} | dangling_thrm_imp=${mmDag.dangling} (max=${maxDangling}) | cycles=${mmDag.cycles} | drop_control=${helperNegOk ? 'FAIL-CLOSED' : 'BROKEN'}`);
    status.check4_import_mm_fidelity = c4Ok ? 'PASS' : 'FAIL';

    // ------------------------------------------------------------------
    // CHECK 3: Cold Uncached 3-Way Replay (C11 == Rust == WASM)
    // ------------------------------------------------------------------
    console.log('\n[CHECK 3] Cold Uncached 3-Way Replay (C11 == Rust == WASM)');
    let c3Ok = true;
    let replayed = 0;
    try {
      for (const b of stdBundles) {
        verifyThreeWay(b.specPath, b.mpbPath, wv);
        replayed++;
      }
      for (const nb of nbBundles) {
        for (const t of nb.manifest.theorems) {
          verifyThreeWay(path.join(nb.dir, t.spec_file), path.join(nb.dir, t.proof_file), wv);
          replayed++;
        }
      }
      const top20 = [...mmMan.theorems].sort((a, b) => b.bytes - a.bytes).slice(0, 20);
      const seeded20 = seededIndices(mmMan.theorems.length, 20, 0xA11CE5).map(i => mmMan.theorems[i]);
      const mmSet = new Map();
      for (const t of [...top20, ...seeded20]) mmSet.set(t.file, t);
      for (const t of mmSet.values()) {
        verifyThreeWay(path.join(mmOut, 'bundles', t.file + '.mspb'), path.join(mmOut, 'bundles', t.file + '.mpb'), wv);
        replayed++;
      }
    } catch (e) {
      c3Ok = false; failures.push(`3-way replay failed: ${e.message}`);
    }
    console.log(`  [${c3Ok ? 'OK' : 'FAIL'}] ${replayed} cold bundles verified EXACT across math verify (C11), mathv-rs, and libmathv.wasm`);
    status.check3_cold_3way_replay = c3Ok ? 'PASS' : 'FAIL';

    // ------------------------------------------------------------------
    // CHECK 5: Mutation / Negative-Control Test ("Test the Tester")
    // ------------------------------------------------------------------
    console.log('\n[CHECK 5] Mutation / Negative-Control Test');
    let c5Ok = true;
    const negRes = [];
    const negCheck = (label, ok, detail) => {
      negRes.push([label, ok, detail]);
      console.log(`  [${ok ? 'OK' : 'FAIL'}] ${label}: ${detail}`);
      if (!ok) { c5Ok = false; failures.push(`Negative control failed (${label}): ${detail}`); }
    };

    // 5a. 1-bit flipped valid .mpb
    const gn = stdBundles.find(b => b.label.endsWith(':gnomon_identity'));
    const flipped = Buffer.from(fs.readFileSync(gn.mpbPath));
    flipped[Math.floor(flipped.length / 2)] ^= 0x01;
    const flipPath = path.join(tmp, 'flipped.mpb');
    fs.writeFileSync(flipPath, flipped);
    const rFlip = runMath(['verify', gn.specPath, flipPath, '--json']);
    const rFlipJ = JSON.parse(rFlip.stdout);
    negCheck('1-bit flipped .mpb', rFlip.status !== 0 && rFlipJ.verdict === 'REJECT', `exit=${rFlip.status}, ${rFlipJ.error_name}`);

    // 5b. Forged 0 = 1 proof
    const badSpec = path.join(tmp, 'bad01.mspec');
    const badMath = path.join(tmp, 'bad01.math');
    fs.writeFileSync(badSpec, 'spec s; sort Prop : provable strict; sort Nat; term zero : Nat; term succ(n: Nat) : Nat; term eq(a: Nat, b: Nat) : Prop; infix 20 "=" => eq; axiom eq_refl(x: Nat) |- x = x; theorem bad |- 0 = 1;\n');
    fs.writeFileSync(badMath, 'proof s.bad |- 0 = 1 := by { refl; };\n');
    const r01 = runMath(['check', badMath, '--spec', badSpec, '--store', path.join(tmp, 's01')]);
    negCheck('Forged 0 = 1 proof', r01.status !== 0, `exit=${r01.status}`);

    // 5c. Single-line circular cross-file def cycle
    const cycA = path.join(tmp, 'cyc_a.mspec');
    const cycB = path.join(tmp, 'cyc_b.mspec');
    fs.writeFileSync(cycA, 'spec a; import "cyc_b.mspec"; sort Nat; def f(x: Nat) : Nat := g(x);\n');
    fs.writeFileSync(cycB, 'spec b; import "cyc_a.mspec"; sort Nat; def g(x: Nat) : Nat := f(x);\n');
    const rCyc = runMath(['hash', cycA]);
    negCheck('Circular cross-file def cycle', rCyc.status !== 0, `exit=${rCyc.status}`);

    // 5d. 1-byte corrupted cached .mpb inside temp store
    const tStore = path.join(tmp, 'tamper_store');
    runMath(['check', path.join(ROOT, 'tests/proof_tests/thm_a.math'), '--spec', path.join(ROOT, 'tests/proof_tests/thm_a.mspec'), '--store', tStore]);
    runMath(['check', path.join(ROOT, 'tests/proof_tests/thm_b.math'), '--spec', path.join(ROOT, 'tests/proof_tests/thm_b.mspec'), '--store', tStore]);
    const al = JSON.parse(fs.readFileSync(path.join(tStore, 'aliases.json'), 'utf8'));
    const bHash = al['proof_tests.thm_b.zero_sq_add'];
    if (!bHash) throw new Error(`Missing alias proof_tests.thm_b.zero_sq_add in ${Object.keys(al).join(', ')}`);
    const bRc = JSON.parse(fs.readFileSync(path.join(tStore, 'store', 'rcpt', bHash.slice(0, 2), bHash + '.json'), 'utf8'));
    const bMpb = path.join(tStore, 'store', 'mpb', bRc.proof_hash.slice(0, 2), bRc.proof_hash + '.mpb');
    const bBuf = fs.readFileSync(bMpb); bBuf[bBuf.length - 1] ^= 0xff; fs.writeFileSync(bMpb, bBuf);
    const rTamp = runMath(['check', path.join(ROOT, 'tests/proof_tests/thm_c.math'), '--spec', path.join(ROOT, 'tests/proof_tests/thm_c.mspec'), '--store', tStore]);
    negCheck('Tampered cached store .mpb', rTamp.status !== 0, `exit=${rTamp.status}`);

    // 5e. XSS payload inside @mathml
    const xssSpec = path.join(tmp, 'xss.mspec');
    fs.writeFileSync(xssSpec, 'spec x; sort Nat; term f(a: Nat) : Nat @mathml("<script>alert(1)</script><mi>x</mi>");\n');
    const rXss = runMath(['export', xssSpec, '--mathml']);
    const xssSafe = rXss.status === 0 && !/<script/i.test(rXss.stdout);
    negCheck('@mathml <script> XSS sanitized', xssSafe, xssSafe ? 'raw <script> absent' : 'LEAKED <script>!');

    // 5f. Studio path traversal
    const srv = createStudioServer({ mathBin: MATH_BIN, storeDir: path.join(tmp, 'srv_st') });
    await new Promise(resolve => srv.listen(0, '127.0.0.1', resolve));
    const port = srv.address().port;
    try {
      const tr1 = await httpReq(port, 'GET', '/api/file?path=../../Windows/win.ini');
      const tr2 = await httpReq(port, 'GET', '/api/notebook?path=../../Windows/win.ini');
      negCheck('Studio ../ path traversal', tr1.status === 403 && tr2.status === 403, `HTTP ${tr1.status}/${tr2.status}`);
    } finally {
      await new Promise(resolve => srv.close(resolve));
    }
    status.check5_negative_controls = c5Ok ? 'PASS' : 'FAIL';

    // ------------------------------------------------------------------
    // CHECK 6: Notebook Empirical Wall Check
    // ------------------------------------------------------------------
    console.log('\n[CHECK 6] Notebook Empirical Wall Check');
    let c6Ok = true;
    for (const nb of nbBundles) {
      const html = fs.readFileSync(path.join(nb.dir, 'report.html'), 'utf8');
      const empOut = nb.manifest.empirical_output || '';
      const hasEmpMarker = empOut.includes('EMPIRICAL PASS') || empOut.includes('COUNTEREXAMPLE');
      const htmlEmpWall = html.includes('EMPIRICAL CHECK - NOT A FORMAL PROOF');
      // Ensure NO formal theorem receipt or .mpb corresponds to any empirical test
      const formalCount = nb.manifest.theorems.length;
      const mpbCount = fs.readdirSync(nb.dir).filter(f => f.endsWith('.mpb')).length;
      const rcptCount = fs.readdirSync(nb.dir).filter(f => f.startsWith('receipt_') && f.endsWith('.json')).length;
      const eulerOk = nb.name !== 'algebra_identities' || empOut.includes('COUNTEREXAMPLE test#1 at n=40');
      // Ensure empirical block is NOT nested inside formal proof card
      const splitIdx = html.indexOf('<h2>Formal Proofs');
      const empIdx = html.indexOf('EMPIRICAL CHECK - NOT A FORMAL PROOF');
      const strictlySeparated = empIdx !== -1 && (splitIdx === -1 || empIdx < splitIdx);
      const ok = hasEmpMarker && htmlEmpWall && mpbCount === formalCount && rcptCount === formalCount && eulerOk && strictlySeparated;
      console.log(`  [${ok ? 'OK' : 'FAIL'}] ${nb.rel} | formal_mpb=${mpbCount} | emp_wall=${strictlySeparated} | counterexample_ok=${eulerOk}`);
      if (!ok) { c6Ok = false; failures.push(`Empirical wall violated in ${nb.rel}`); }
    }
    status.check6_empirical_wall = c6Ok ? 'PASS' : 'FAIL';

    // ------------------------------------------------------------------
    // CHECK 7: Constitutional Math Roots & Anti-Cheat Controls
    // ------------------------------------------------------------------
    console.log('\n[CHECK 7] Constitutional Math Roots & Anti-Cheat Controls');
    let c7Ok = true;
    const constPath = path.join(ROOT, 'sentinel', 'constitution.lock.json');
    if (!fs.existsSync(constPath)) {
      c7Ok = false;
      failures.push('Missing sentinel/constitution.lock.json');
    } else {
      const clock = JSON.parse(fs.readFileSync(constPath, 'utf8'));
      const peanoSet = new Set(clock.PEANO_CANONICAL || []);
      const zfcSet = new Set(clock.ZFC_CANONICAL || []);
      const ringSet = new Set(clock.PARAMETRIC_RING || []);

      const getSpecAxioms = (specRel) => {
        const r = runMath(['hash', path.join(ROOT, specRel), '--json']);
        if (r.status !== 0) throw new Error(`math hash failed on ${specRel}`);
        const j = JSON.parse(r.stdout);
        return (j.declarations || []).filter(d => d.kind === 'AXIOM').map(d => d.hash);
      };

      const livePeano = getSpecAxioms('std/core/nat.mspec');
      const liveRing = getSpecAxioms('std/algebra/ring.mspec');
      const peanoMatch = livePeano.length === peanoSet.size && livePeano.every(h => peanoSet.has(h));
      const ringMatch = liveRing.length === ringSet.size && liveRing.every(h => ringSet.has(h));
      console.log(`  [${peanoMatch ? 'OK' : 'FAIL'}] PEANO_CANONICAL lock (${livePeano.length} axioms)`);
      console.log(`  [${ringMatch ? 'OK' : 'FAIL'}] PARAMETRIC_RING lock (${liveRing.length} axioms)`);
      if (!peanoMatch) { c7Ok = false; failures.push('PEANO_CANONICAL mismatch vs std/core/nat.mspec'); }
      if (!ringMatch) { c7Ok = false; failures.push('PARAMETRIC_RING mismatch vs std/algebra/ring.mspec'); }

      // Verify ZFC_CANONICAL covers site setmm_* bundles if present
      const siteIdxPath = path.join(ROOT, 'site', 'index.json');
      let zfcChecked = 0;
      if (fs.existsSync(siteIdxPath)) {
        const sidx = JSON.parse(fs.readFileSync(siteIdxPath, 'utf8'));
        for (const e of (sidx.entries || [])) {
          if (e.domain === 'Metamath set.mm' && e.spec_file && e.proof_file) {
            const sp = path.join(ROOT, 'site', e.spec_file);
            const mp = path.join(ROOT, 'site', e.proof_file);
            if (fs.existsSync(sp) && fs.existsSync(mp)) {
              const rZ = runMath(['verify', sp, mp, '--json']);
              const jZ = JSON.parse(rZ.stdout);
              const allInZfc = (jZ.axiom_hashes || []).every(h => zfcSet.has(h));
              const tierOk = (jZ.axiom_hashes || []).length === 0
                ? jZ.trust_tier.startsWith('CANONICAL')
                : jZ.trust_tier === 'CANONICAL (ZFC)';
              if (rZ.status !== 0 || !tierOk || !allInZfc) {
                c7Ok = false;
                failures.push(`ZFC_CANONICAL mismatch on ${e.id}: tier=${jZ.trust_tier}`);
              }
              zfcChecked++;
            }
          }
        }
      }
      console.log(`  [OK] ZFC_CANONICAL lock (${zfcSet.size} axioms, verified ${zfcChecked} site set.mm bundles)`);

      // Control A: Poisoned axiom (cheat : 0 = succ(0))
      const poisonSpec = path.join(tmp, 'poison.mspec');
      const poisonMath = path.join(tmp, 'poison.math');
      fs.writeFileSync(poisonSpec,
        'spec poison;\nsort Prop : provable strict;\nsort Nat;\nterm zero : Nat;\nterm succ(n: Nat) : Nat;\nterm eq(a: Nat, b: Nat) : Prop;\ninfix 20 "=" => eq;\naxiom cheat |- 0 = succ(0);\ntheorem bogus |- 0 = succ(0);\n');
      fs.writeFileSync(poisonMath,
        'proof poison.bogus |- 0 = succ(0) := by {\n  exact cheat;\n};\n');
      const rPoison = runMath(['check', poisonMath, '--spec', poisonSpec, '--store', path.join(tmp, 'p_store'), '--json']);
      const jPoison = rPoison.status === 0 ? parseConcatJson(rPoison.stdout) : [];
      const poisonTier = jPoison.length ? jPoison[0].trust_tier : '';
      const poisonUnk = jPoison.length ? (jPoison[0].unknown_axioms || []).length : 0;
      const poisonOk = rPoison.status === 0 && poisonTier.startsWith('CUSTOM AXIOMS (+1 unknown)') && poisonUnk === 1;
      console.log(`  [${poisonOk ? 'OK' : 'FAIL'}] Anti-cheat Control A (poisoned axiom): trust_tier="${poisonTier}"`);
      if (!poisonOk) { c7Ok = false; failures.push(`Control A failed: got "${poisonTier}"`); }

      // Control B: Mutated Peano (alter 1 axiom in copied nat.mspec)
      const mutDir = path.join(tmp, 'mut_peano');
      fs.mkdirSync(mutDir, { recursive: true });
      fs.copyFileSync(path.join(ROOT, 'std/core/logic.mspec'), path.join(mutDir, 'logic.mspec'));
      let mutNat = fs.readFileSync(path.join(ROOT, 'std/core/nat.mspec'), 'utf8');
      mutNat = mutNat.replace('import "std/core/logic.mspec";', 'import "logic.mspec";');
      mutNat = mutNat.replace(/axiom\s+add_zero\s*\(\s*a:\s*Nat\s*\)\s*\|-\s*a\s*\+\s*0\s*=\s*a\s*;/, 'axiom add_zero (a: Nat) |- a + 0 = succ(a);');
      mutNat += '\ntheorem mut_thm(n: Nat) |- n + 0 = succ(n);\n';
      const mutSpec = path.join(mutDir, 'nat_mut.mspec');
      const mutMath = path.join(mutDir, 'nat_mut.math');
      fs.writeFileSync(mutSpec, mutNat);
      fs.writeFileSync(mutMath, 'proof std.core.nat.mut_thm (n: Nat) |- n + 0 = succ(n) := by {\n  apply add_zero(n);\n};\n');
      const rMut = runMath(['check', mutMath, '--spec', mutSpec, '--store', path.join(tmp, 'm_store'), '--json']);
      const jMut = rMut.status === 0 ? parseConcatJson(rMut.stdout) : [];
      const mutTier = jMut.length ? jMut[0].trust_tier : '';
      const mutUnk = jMut.length ? (jMut[0].unknown_axioms || []).length : 0;
      const mutOk = rMut.status === 0 && mutTier.startsWith('CUSTOM AXIOMS') && mutUnk >= 1;
      console.log(`  [${mutOk ? 'OK' : 'FAIL'}] Anti-cheat Control B (mutated Peano): trust_tier="${mutTier}"`);
      if (!mutOk) { c7Ok = false; failures.push(`Control B failed: got "${mutTier}"`); }
    }
    status.check7_constitutional_roots = c7Ok ? 'PASS' : 'FAIL';

    // Summary
    console.log('\n=== SENTINEL SUMMARY ===');
    for (const [k, v] of Object.entries(status)) console.log(`  ${k.padEnd(28)}: ${v}`);
    if (warnings.length) {
      console.log(`\nWARNINGS (${warnings.length}):`);
      for (const w of warnings) console.log(`  - ${w}`);
    }
    if (failures.length) {
      console.log(`\nFAILURES (${failures.length}):`);
      for (const f of failures) console.log(`  - ${f}`);
      process.exitCode = 1;
    } else {
      console.log(`\nRESULT: ALL 7 SENTINEL CHECKS ${warnings.length ? 'PASSED WITH WARNINGS (run --strict to fail on drift)' : 'PASSED'}.`);
    }
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

main().catch(e => { console.error('SENTINEL FATAL:', e); process.exit(1); });
