'use strict';
/**
 * MathLang Studio - Zero-Dependency Local Bridge Server (v0.1.0)
 *
 * - Auto-discovers every module in `std/` and `examples/` grouped by category
 *   (Core, Algebra, Number Theory, GPS, Examples) - zero hardcoded file lists.
 * - Serves `studio/wasm/libmathv.wasm` (53 KB zero-import Rust no_std kernel)
 *   and raw `.mspb`/`.mpb` proof bundles for live client-side WASM verification.
 * - Wraps standalone `math.exe` cleanly over 127.0.0.1 with strict path guards.
 */
const http = require('http');
const fs = require('fs');
const os = require('os');
const path = require('path');
const { spawnSync } = require('child_process');
const { performance } = require('perf_hooks');

const ROOT = path.resolve(__dirname, '..');
const PUBLIC_DIR = path.join(__dirname, 'public');
const WASM_PATH = path.join(__dirname, 'wasm', 'libmathv.wasm');

const DEFAULT_PORT = 8765;
const MAX_BODY_BYTES = 2 * 1024 * 1024;
const STD_PRELOAD_LAYERS = [
  ['std/core/logic.math', 'std/core/logic.mspec'],
  ['std/core/nat.math', 'std/core/nat.mspec'],
  ['std/math/number_theory.math', 'std/math/number_theory.mspec'],
];

function parseArgs(argv) {
  let port = DEFAULT_PORT;
  let mathBin = path.join(ROOT, 'compiler', 'build', process.platform === 'win32' ? 'math.exe' : 'math');
  let storeDir = path.join(ROOT, '.mathlang', 'studio_store');
  for (let i = 2; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--port' && i + 1 < argv.length) port = Number(argv[++i]);
    else if (a.startsWith('--port=')) port = Number(a.slice(7));
    else if (a === '--math' && i + 1 < argv.length) mathBin = path.resolve(argv[++i]);
    else if (a === '--store' && i + 1 < argv.length) storeDir = path.resolve(argv[++i]);
  }
  if (!Number.isInteger(port) || port < 1 || port > 65535) {
    throw new Error(`Invalid port: ${port}`);
  }
  return { port, mathBin, storeDir };
}

class HttpError extends Error {
  constructor(status, message) {
    super(message);
    this.status = status;
  }
}

function safeResolve(relPath) {
  if (typeof relPath !== 'string' || !relPath || relPath.includes('\0')) {
    throw new HttpError(400, 'Invalid file path');
  }
  const abs = path.resolve(ROOT, relPath.replace(/\\/g, '/'));
  const rel = path.relative(ROOT, abs);
  if (!rel || rel.startsWith('..') || path.isAbsolute(rel)) {
    throw new HttpError(403, `Path escapes workspace: ${relPath}`);
  }
  return abs;
}

function categoryFor(relPath) {
  const norm = relPath.replace(/\\/g, '/');
  if (norm.startsWith('std/core/')) return 'Core';
  if (norm.startsWith('std/algebra/')) return 'Algebra';
  if (norm.startsWith('std/math/')) return 'Number Theory';
  if (norm.startsWith('std/gps/')) return 'GPS';
  if (norm.startsWith('examples/notebooks/')) return 'Notebooks';
  if (norm.startsWith('examples/')) return 'Examples';
  return 'Other';
}

function walkSources(dirAbs, out) {
  if (!fs.existsSync(dirAbs)) return;
  for (const ent of fs.readdirSync(dirAbs, { withFileTypes: true })) {
    const full = path.join(dirAbs, ent.name);
    if (ent.isDirectory()) {
      if (ent.name === 'out' && path.basename(dirAbs) === 'imported_mm') continue;
      walkSources(full, out);
    } else if (ent.isFile() && (ent.name.endsWith('.mspec') || ent.name.endsWith('.math') || ent.name.endsWith('.mnb'))) {
      const rel = path.relative(ROOT, full).replace(/\\/g, '/');
      out.push({
        path: rel,
        name: ent.name,
        category: categoryFor(rel),
        kind: ent.name.endsWith('.mspec') ? 'spec' : (ent.name.endsWith('.mnb') ? 'notebook' : 'math'),
      });
    }
  }
}

function discoverModules() {
  const items = [];
  walkSources(path.join(ROOT, 'std'), items);
  walkSources(path.join(ROOT, 'examples'), items);
  const catOrder = { Core: 0, Algebra: 1, 'Number Theory': 2, GPS: 3, Notebooks: 4, Examples: 5, Other: 6 };
  items.sort((a, b) => {
    const dc = (catOrder[a.category] ?? 9) - (catOrder[b.category] ?? 9);
    if (dc !== 0) return dc;
    if (a.kind !== b.kind) return a.kind === 'spec' ? -1 : 1;
    return a.path.localeCompare(b.path);
  });
  return items;
}

function runMath(mathBin, args, timeoutMs = 45000) {
  const t0 = performance.now();
  const res = spawnSync(mathBin, args, {
    cwd: ROOT,
    encoding: 'utf8',
    timeout: timeoutMs,
    maxBuffer: 8 * 1024 * 1024,
  });
  return {
    status: res.status ?? 1,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    duration_ms: Number((performance.now() - t0).toFixed(2)),
    error: res.error ? res.error.message : null,
  };
}

function parseConcatJson(text) {
  const items = [];
  let i = 0;
  while (i < text.length) {
    while (i < text.length && /\s/.test(text[i])) i++;
    if (i >= text.length) break;
    if (text[i] !== '{') {
      const nl = text.indexOf('\n', i);
      i = nl === -1 ? text.length : nl + 1;
      continue;
    }
    let depth = 0, inStr = false, esc = false, start = i;
    for (; i < text.length; i++) {
      const c = text[i];
      if (inStr) {
        if (esc) esc = false;
        else if (c === '\\') esc = true;
        else if (c === '"') inStr = false;
      } else {
        if (c === '"') inStr = true;
        else if (c === '{') depth++;
        else if (c === '}') {
          depth--;
          if (depth === 0) {
            items.push(JSON.parse(text.slice(start, i + 1)));
            i++;
            break;
          }
        }
      }
    }
    if (depth !== 0) break;
  }
  return items;
}

function readJsonBody(req) {
  return new Promise((resolve, reject) => {
    let size = 0;
    let done = false;
    const chunks = [];
    req.on('data', (chunk) => {
      if (done) return;
      size += chunk.length;
      if (size > MAX_BODY_BYTES) {
        done = true;
        reject(new HttpError(413, 'Request body too large (max 2 MB)'));
        return;
      }
      chunks.push(chunk);
    });
    req.on('end', () => {
      if (done) return;
      try {
        const raw = Buffer.concat(chunks).toString('utf8');
        const parsed = raw ? JSON.parse(raw) : {};
        if (!parsed || typeof parsed !== 'object' || Array.isArray(parsed)) {
          reject(new HttpError(400, 'JSON body must be an object'));
          return;
        }
        resolve(parsed);
      } catch (e) {
        reject(new HttpError(400, 'Invalid JSON body: ' + e.message));
      }
    });
    req.on('error', (e) => { if (!done) reject(e); });
  });
}

function sendJson(res, status, obj) {
  res.writeHead(status, {
    'Content-Type': 'application/json; charset=utf-8',
    'Cache-Control': 'no-store',
    'X-Content-Type-Options': 'nosniff',
  });
  res.end(JSON.stringify(obj, null, 2));
}

function sendText(res, status, text, contentType) {
  res.writeHead(status, {
    'Content-Type': contentType,
    'Cache-Control': 'no-store',
    'X-Content-Type-Options': 'nosniff',
  });
  res.end(text);
}

function isHex64(s) {
  return typeof s === 'string' && /^[0-9a-f]{64}$/i.test(s);
}

function mimeFor(filePath) {
  const ext = path.extname(filePath).toLowerCase();
  if (ext === '.html') return 'text/html; charset=utf-8';
  if (ext === '.js') return 'application/javascript; charset=utf-8';
  if (ext === '.css') return 'text/css; charset=utf-8';
  if (ext === '.json') return 'application/json; charset=utf-8';
  if (ext === '.wasm') return 'application/wasm';
  if (ext === '.svg') return 'image/svg+xml';
  return 'application/octet-stream';
}

function ensureStdDeps(mathBin, storeDir) {
  const sentinel = path.join(storeDir, 'aliases.json');
  if (fs.existsSync(sentinel)) {
    const txt = fs.readFileSync(sentinel, 'utf8');
    if (txt.includes('std.math.number_theory.tri_step') && txt.includes('std.core.nat.two_mul')) {
      return;
    }
  }
  for (const [mRel, sRel] of STD_PRELOAD_LAYERS) {
    const mp = path.join(ROOT, mRel);
    const sp = path.join(ROOT, sRel);
    if (fs.existsSync(mp) && fs.existsSync(sp)) {
      const r = runMath(mathBin, ['check', mp, '--spec', sp, '--store', storeDir]);
      if (r.status !== 0) {
        throw new Error(`Failed priming ${mRel}: ${r.stderr || r.stdout}`);
      }
    }
  }
}

function getCoreAxiomMap(mathBin) {
  const natSpec = path.join(ROOT, 'std', 'core', 'nat.mspec');
  const map = new Map();
  if (!fs.existsSync(natSpec)) return map;
  const r = runMath(mathBin, ['hash', natSpec, '--json']);
  if (r.status !== 0) return map;
  try {
    const j = JSON.parse(r.stdout);
    for (const d of j.declarations || []) {
      if (d.kind === 'AXIOM') map.set(d.hash, d.name);
    }
  } catch {}
  return map;
}

function makeTempDir() {
  return fs.mkdtempSync(path.join(os.tmpdir(), 'mathlang-studio-'));
}

function createStudioServer(opts) {
  const { mathBin, storeDir } = opts;
  const rustBin = path.join(ROOT, 'kernel', 'mathv-rs', 'target', 'release', process.platform === 'win32' ? 'mathv-rs.exe' : 'mathv-rs');
  let coreAxiomsCache = null;

  const getCoreAxioms = () => {
    if (!coreAxiomsCache) coreAxiomsCache = getCoreAxiomMap(mathBin);
    return coreAxiomsCache;
  };

  const server = http.createServer(async (req, res) => {
    try {
      const url = new URL(req.url || '/', 'http://127.0.0.1');
      const p = url.pathname;

      if (req.method === 'GET' && p === '/api/status') {
        const modules = discoverModules();
        const categories = [];
        for (const m of modules) {
          if (!categories.includes(m.category)) categories.push(m.category);
        }
        return sendJson(res, 200, {
          ok: true,
          version: '0.2.0',
          math_bin: path.basename(mathBin),
          wasm_available: fs.existsSync(WASM_PATH),
          wasm_bytes: fs.existsSync(WASM_PATH) ? fs.statSync(WASM_PATH).size : 0,
          rust_available: fs.existsSync(rustBin),
          store_dir: path.relative(ROOT, storeDir).replace(/\\/g, '/'),
          categories,
          modules,
          notebooks: modules.filter(m => m.kind === 'notebook'),
          files: modules.map(m => m.path),
        });
      }

      if (req.method === 'GET' && p === '/api/file') {
        const rel = url.searchParams.get('path') || '';
        const abs = safeResolve(rel);
        if (!abs.endsWith('.mspec') && !abs.endsWith('.math')) {
          return sendJson(res, 400, { ok: false, error: 'Only .mspec and .math files can be opened.' });
        }
        if (!fs.existsSync(abs)) return sendJson(res, 404, { ok: false, error: 'File not found.' });
        return sendJson(res, 200, {
          ok: true,
          path: path.relative(ROOT, abs).replace(/\\/g, '/'),
          content: fs.readFileSync(abs, 'utf8'),
        });
      }

      if (req.method === 'GET' && p === '/api/schema') {
        const rel = url.searchParams.get('spec') || 'std/gps/chamber.mspec';
        const target = url.searchParams.get('target') || '';
        const abs = safeResolve(rel);
        if (!abs.endsWith('.mspec') || !fs.existsSync(abs)) {
          return sendJson(res, 404, { ok: false, error: `Spec not found: ${rel}` });
        }
        const args = ['export', abs, '--studio-schema'];
        if (target) {
          if (!/^[A-Za-z0-9_.]+$/.test(target)) return sendJson(res, 400, { ok: false, error: 'Invalid target name' });
          args.push('--target', target);
        }
        const r = runMath(mathBin, args);
        if (r.status !== 0) return sendJson(res, 400, { ok: false, error: r.stderr.trim() || r.stdout.trim() });
        return sendText(res, 200, r.stdout, 'application/json; charset=utf-8');
      }

      if (req.method === 'GET' && p === '/api/render') {
        const rel = url.searchParams.get('spec') || 'std/gps/chamber.mspec';
        const format = url.searchParams.get('format') || 'mathml';
        const abs = safeResolve(rel);
        if ((!abs.endsWith('.mspec') && !abs.endsWith('.math')) || !fs.existsSync(abs)) {
          return sendJson(res, 404, { ok: false, error: `File not found: ${rel}` });
        }
        if (format !== 'mathml' && format !== 'latex' && format !== 'mathjson') {
          return sendJson(res, 400, { ok: false, error: `Unsupported format: ${format}` });
        }
        const r = runMath(mathBin, ['export', abs, `--${format}`]);
        if (r.status !== 0) return sendJson(res, 400, { ok: false, error: r.stderr.trim() || r.stdout.trim() });
        const ct = format === 'mathml'
          ? 'text/html; charset=utf-8'
          : (format === 'mathjson' ? 'application/json; charset=utf-8' : 'text/plain; charset=utf-8');
        return sendText(res, 200, r.stdout, ct);
      }

      if (req.method === 'GET' && p === '/api/proof-bundle') {
        const sh = (url.searchParams.get('spec_hash') || '').toLowerCase();
        const ph = (url.searchParams.get('proof_hash') || '').toLowerCase();
        if (!isHex64(sh) || !isHex64(ph)) {
          return sendJson(res, 400, { ok: false, error: 'spec_hash and proof_hash must be 64-char hex strings.' });
        }
        const specPath = path.join(storeDir, 'store', 'spec', sh.slice(0, 2), `${sh}.mspb`);
        const mpbPath = path.join(storeDir, 'store', 'mpb', ph.slice(0, 2), `${ph}.mpb`);
        if (!fs.existsSync(specPath) || !fs.existsSync(mpbPath)) {
          return sendJson(res, 404, { ok: false, error: 'Stored .mspb/.mpb not found. Verify the proof first.' });
        }
        const specBuf = fs.readFileSync(specPath);
        const mpbBuf = fs.readFileSync(mpbPath);
        return sendJson(res, 200, {
          ok: true,
          spec_hash: sh,
          proof_hash: ph,
          spec_len: specBuf.length,
          mpb_len: mpbBuf.length,
          spec_b64: specBuf.toString('base64'),
          mpb_b64: mpbBuf.toString('base64'),
        });
      }

      if (req.method === 'POST' && p === '/api/from-mathjson') {
        const body = await readJsonBody(req);
        const rel = body.spec || 'std/gps/chamber.mspec';
        const abs = safeResolve(rel);
        if (!abs.endsWith('.mspec') || !fs.existsSync(abs)) {
          return sendJson(res, 404, { ok: false, error: `Spec not found: ${rel}` });
        }
        if (body.mathjson === undefined) {
          return sendJson(res, 400, { ok: false, error: 'Missing mathjson field' });
        }
        const mjText = typeof body.mathjson === 'string' ? body.mathjson : JSON.stringify(body.mathjson);
        const tmp = makeTempDir();
        try {
          const jf = path.join(tmp, 'expr.json');
          fs.writeFileSync(jf, mjText, 'utf8');
          const r = runMath(mathBin, ['from-mathjson', jf, '--spec', abs]);
          if (r.status !== 0) {
            return sendJson(res, 400, { ok: false, error: (r.stderr || r.stdout).trim() });
          }
          return sendJson(res, 200, { ok: true, mathlang: r.stdout.trim(), duration_ms: r.duration_ms });
        } finally {
          fs.rmSync(tmp, { recursive: true, force: true });
        }
      }

      if (req.method === 'POST' && p === '/api/check') {
        const body = await readJsonBody(req);
        const specRel = (body.spec === undefined ? 'std/gps/chamber.mspec' : body.spec);
        const mathRel = (body.math === undefined ? 'std/gps/chamber.math' : body.math);
        if (typeof specRel !== 'string' || typeof mathRel !== 'string') {
          throw new HttpError(400, 'spec and math fields must be strings');
        }
        const hasCustomSpec = typeof body.specSource === 'string';
        const hasCustomMath = typeof body.mathSource === 'string';

        const tmp = makeTempDir();
        try {
          let specAbs = '', mathAbs = '', targetStore = storeDir;
          if (!hasCustomSpec && !hasCustomMath) {
            specAbs = safeResolve(specRel);
            mathAbs = safeResolve(mathRel);
            if (!fs.existsSync(specAbs) || !fs.existsSync(mathAbs)) {
              return sendJson(res, 404, { ok: false, error: 'Spec or proof file not found.' });
            }
            if (mathRel.includes('std/gps/') || mathRel.includes('std/math/') || mathRel === 'std/core/nat.math') {
              ensureStdDeps(mathBin, storeDir);
            }
          } else {
            targetStore = path.join(tmp, 'store');
            if (hasCustomSpec) {
              specAbs = path.join(tmp, 'draft.mspec');
              fs.writeFileSync(specAbs, body.specSource, 'utf8');
            } else {
              specAbs = safeResolve(specRel);
              if (!fs.existsSync(specAbs)) return sendJson(res, 404, { ok: false, error: 'Spec not found.' });
              if (specRel.includes('std/gps/') || specRel.includes('std/math/')) {
                ensureStdDeps(mathBin, storeDir);
                fs.cpSync(storeDir, targetStore, { recursive: true });
              }
            }
            if (hasCustomMath) {
              mathAbs = path.join(tmp, 'draft.math');
              fs.writeFileSync(mathAbs, body.mathSource, 'utf8');
            } else {
              mathAbs = safeResolve(mathRel);
              if (!fs.existsSync(mathAbs)) return sendJson(res, 404, { ok: false, error: 'Proof file not found.' });
            }
          }

          const nameByHash = {};
          const hRes = runMath(mathBin, ['hash', specAbs, '--json']);
          let specMeta = null;
          if (hRes.status === 0) {
            try {
              specMeta = JSON.parse(hRes.stdout);
              for (const d of specMeta.declarations || []) nameByHash[d.hash] = d.name;
            } catch {}
          }

          const rJson = runMath(mathBin, ['check', mathAbs, '--spec', specAbs, '--store', targetStore, '--json']);
          if (rJson.status !== 0) {
            return sendJson(res, 200, {
              ok: false,
              verdict: 'REJECT',
              exit_code: rJson.status,
              error: (rJson.stderr || rJson.stdout).trim(),
              duration_ms: rJson.duration_ms,
            });
          }

          const receipts = parseConcatJson(rJson.stdout);
          const isStdCoreDerived = specRel.startsWith('std/gps/') || specRel.startsWith('std/math/') || specRel.startsWith('std/core/');
          const coreAxioms = isStdCoreDerived ? getCoreAxioms() : new Map();

          const enriched = receipts.map((rc) => {
            const directAxNames = (rc.axiom_hashes || []).map(h => nameByHash[h] || h.slice(0, 12));
            const directDepNames = (rc.dependency_hashes || []).map(h => nameByHash[h] || h.slice(0, 12));
            const transAxNames = (rc.transitive_axiom_hashes || []).map(h => nameByHash[h] || coreAxioms.get(h) || h.slice(0, 12));
            const customAxioms = isStdCoreDerived
              ? (rc.transitive_axiom_hashes || []).filter(h => coreAxioms.size > 0 && !coreAxioms.has(h))
              : [];
            const thmName = nameByHash[rc.theorem_hash] || rc.theorem_hash.slice(0, 12);
            return {
              ...rc,
              theorem_name: thmName,
              direct_axiom_names: directAxNames,
              direct_dependency_names: directDepNames,
              transitive_axiom_names: transAxNames,
              custom_axiom_count: customAxioms.length,
              core_axiom_count: isStdCoreDerived ? ((rc.transitive_axiom_hashes || []).length - customAxioms.length) : 0,
              axiom_scope: isStdCoreDerived ? 'std/core' : 'module-axioms',
            };
          });

          const primary = enriched[0] || null;
          return sendJson(res, 200, {
            ok: true,
            verdict: primary && primary.verdict === 'ACCEPT' ? 'ACCEPT' : 'REJECT',
            receipt: primary,
            receipts: enriched,
            spec_hash: primary ? primary.spec_hash : (specMeta ? specMeta.spec_hash : ''),
            default_spec_hash: specMeta ? specMeta.spec_hash : '',
            theorem_spec_hashes: specMeta ? specMeta.theorem_spec_hashes : {},
            custom_axiom_count: enriched.reduce((a, r) => a + r.custom_axiom_count, 0),
            disasm_available: !hasCustomSpec && !hasCustomMath,
            duration_ms: rJson.duration_ms,
          });
        } finally {
          fs.rmSync(tmp, { recursive: true, force: true });
        }
      }

      if (req.method === 'POST' && p === '/api/run') {
        const body = await readJsonBody(req);
        const tmp = makeTempDir();
        try {
          let mathAbs = '';
          if (typeof body.source === 'string') {
            mathAbs = path.join(tmp, 'run_draft.math');
            fs.writeFileSync(mathAbs, body.source, 'utf8');
          } else {
            mathAbs = safeResolve(body.path || 'examples/gps_chamber_demo.math');
            if (!mathAbs.endsWith('.math') || !fs.existsSync(mathAbs)) {
              return sendJson(res, 404, { ok: false, error: 'Executable .math file not found.' });
            }
          }
          const r = runMath(mathBin, ['run', mathAbs, '--bench'], 60000);
          return sendJson(res, 200, {
            ok: r.status === 0,
            exit_code: r.status,
            stdout: r.stdout,
            stderr: r.stderr,
            duration_ms: r.duration_ms,
          });
        } finally {
          fs.rmSync(tmp, { recursive: true, force: true });
        }
      }

      if (req.method === 'GET' && p === '/api/notebooks') {
        const notebooks = discoverModules().filter(m => m.kind === 'notebook');
        return sendJson(res, 200, { ok: true, notebooks });
      }

      if (req.method === 'GET' && p === '/api/notebook') {
        const rel = url.searchParams.get('path') || '';
        const abs = safeResolve(rel);
        if (!abs.endsWith('.mnb')) throw new HttpError(400, 'Only .mnb notebook files are allowed.');
        if (!fs.existsSync(abs)) return sendJson(res, 404, { ok: false, error: 'Notebook not found.' });
        return sendJson(res, 200, {
          ok: true,
          path: path.relative(ROOT, abs).replace(/\\/g, '/'),
          content: fs.readFileSync(abs, 'utf8'),
        });
      }

      if (req.method === 'POST' && p.startsWith('/api/notebook/')) {
        const sub = p.slice('/api/notebook/'.length);
        if (sub !== 'run' && sub !== 'check' && sub !== 'emit' && sub !== 'bundle') {
          return sendJson(res, 404, { ok: false, error: 'Unknown notebook endpoint.' });
        }
        const body = await readJsonBody(req);
        const tmp = makeTempDir();
        try {
          let nbAbs = '';
          if (typeof body.source === 'string') {
            nbAbs = path.join(tmp, 'draft.mnb');
            fs.writeFileSync(nbAbs, body.source, 'utf8');
          } else if (typeof body.path === 'string') {
            nbAbs = safeResolve(body.path);
            if (!nbAbs.endsWith('.mnb') || !fs.existsSync(nbAbs)) {
              return sendJson(res, 404, { ok: false, error: 'Notebook file not found.' });
            }
          } else {
            throw new HttpError(400, 'Provide source or path string');
          }
          const nbStore = path.join(tmp, 'store');
          if (sub === 'run') {
            const r = runMath(mathBin, ['notebook', 'run', nbAbs, '--json'], 60000);
            if (r.status !== 0 && !r.stdout.trim().startsWith('{')) {
              return sendJson(res, 400, { ok: false, error: (r.stderr || r.stdout).trim(), duration_ms: r.duration_ms });
            }
            const parsed = JSON.parse(r.stdout);
            return sendJson(res, 200, { ...parsed, duration_ms: r.duration_ms });
          }
          if (sub === 'emit') {
            const r = runMath(mathBin, ['notebook', 'emit', nbAbs, '--json']);
            if (!r.stdout.trim().startsWith('{')) {
              return sendJson(res, 400, { ok: false, error: (r.stderr || r.stdout).trim(), duration_ms: r.duration_ms });
            }
            const parsed = JSON.parse(r.stdout);
            return sendJson(res, 200, { ...parsed, duration_ms: r.duration_ms });
          }
          if (sub === 'check') {
            const r = runMath(mathBin, ['notebook', 'check', nbAbs, '--store', nbStore, '--json'], 60000);
            if (!r.stdout.trim().startsWith('{')) {
              return sendJson(res, 400, { ok: false, verdict: 'REJECT', error: (r.stderr || r.stdout).trim(), duration_ms: r.duration_ms });
            }
            const parsed = JSON.parse(r.stdout);
            // Attach base64 .mspb/.mpb bundles so client-side WASM verifies directly!
            for (const pr of parsed.proofs || []) {
              if (pr.receipt && isHex64(pr.receipt.spec_hash) && isHex64(pr.receipt.proof_hash)) {
                const sh = pr.receipt.spec_hash.toLowerCase();
                const ph = pr.receipt.proof_hash.toLowerCase();
                const sp = path.join(nbStore, 'store', 'spec', sh.slice(0, 2), `${sh}.mspb`);
                const mp = path.join(nbStore, 'store', 'mpb', ph.slice(0, 2), `${ph}.mpb`);
                if (fs.existsSync(sp) && fs.existsSync(mp)) {
                  pr.spec_b64 = fs.readFileSync(sp).toString('base64');
                  pr.mpb_b64 = fs.readFileSync(mp).toString('base64');
                }
              }
            }
            return sendJson(res, 200, { ...parsed, duration_ms: r.duration_ms });
          }
          // sub === 'bundle'
          const bOut = path.join(tmp, 'bundle');
          const r = runMath(mathBin, ['notebook', 'bundle', nbAbs, '-o', bOut, '--store', nbStore, '--json'], 60000);
          if (r.status !== 0 || !fs.existsSync(path.join(bOut, 'manifest.json'))) {
            return sendJson(res, 400, { ok: false, error: (r.stderr || r.stdout).trim() });
          }
          const manifest = JSON.parse(fs.readFileSync(path.join(bOut, 'manifest.json'), 'utf8'));
          const files = {};
          for (const fname of fs.readdirSync(bOut)) {
            const fp = path.join(bOut, fname);
            if (!fs.statSync(fp).isFile()) continue;
            if (fname.endsWith('.mspb') || fname.endsWith('.mpb')) {
              files[fname] = { encoding: 'base64', content: fs.readFileSync(fp).toString('base64') };
            } else {
              files[fname] = { encoding: 'utf8', content: fs.readFileSync(fp, 'utf8') };
            }
          }
          return sendJson(res, 200, { ok: true, manifest, files, duration_ms: r.duration_ms });
        } finally {
          fs.rmSync(tmp, { recursive: true, force: true });
        }
      }

      if (req.method === 'POST' && p === '/api/disasm') {
        const body = await readJsonBody(req);
        if (!isHex64(body.proof_hash) || !isHex64(body.spec_hash)) {
          return sendJson(res, 400, { ok: false, error: 'proof_hash and spec_hash must be 64-char hex strings.' });
        }
        const ph = body.proof_hash.toLowerCase();
        const sh = body.spec_hash.toLowerCase();
        const mpbPath = path.join(storeDir, 'store', 'mpb', ph.slice(0, 2), `${ph}.mpb`);
        const specPath = path.join(storeDir, 'store', 'spec', sh.slice(0, 2), `${sh}.mspb`);
        if (!fs.existsSync(mpbPath) || !fs.existsSync(specPath)) {
          return sendJson(res, 404, { ok: false, error: 'Stored .mpb/.mspb not found. Verify the proof first.' });
        }
        const r = runMath(mathBin, ['disasm', mpbPath, specPath]);
        if (r.status !== 0) return sendJson(res, 400, { ok: false, error: (r.stderr || r.stdout).trim() });
        return sendJson(res, 200, {
          ok: true,
          disasm: r.stdout,
          store_expr_count: (r.stdout.match(/STORE_EXPR/g) || []).length,
          load_expr_count: (r.stdout.match(/LOAD_EXPR/g) || []).length,
        });
      }

      if (req.method === 'GET' && p === '/wasm/libmathv.wasm') {
        if (!fs.existsSync(WASM_PATH)) {
          return sendJson(res, 404, { ok: false, error: 'libmathv.wasm not built yet' });
        }
        res.writeHead(200, { 'Content-Type': 'application/wasm', 'Cache-Control': 'no-cache' });
        return res.end(fs.readFileSync(WASM_PATH));
      }

      if (req.method === 'GET') {
        const clean = p === '/' ? 'index.html' : p.replace(/^\/+/, '');
        const abs = path.resolve(PUBLIC_DIR, clean);
        const rel = path.relative(PUBLIC_DIR, abs);
        if (rel.startsWith('..') || path.isAbsolute(rel) || !fs.existsSync(abs) || fs.statSync(abs).isDirectory()) {
          return sendText(res, 404, 'Not found', 'text/plain; charset=utf-8');
        }
        res.writeHead(200, {
          'Content-Type': mimeFor(abs),
          'Cache-Control': 'no-cache',
          'X-Content-Type-Options': 'nosniff',
        });
        return res.end(fs.readFileSync(abs));
      }

      sendText(res, 405, 'Method not allowed', 'text/plain; charset=utf-8');
    } catch (err) {
      const code = (err && Number.isInteger(err.status)) ? err.status : 400;
      sendJson(res, code, { ok: false, error: err && err.message ? err.message : String(err) });
    }
  });

  return server;
}

if (require.main === module) {
  const opts = parseArgs(process.argv);
  const server = createStudioServer(opts);
  server.listen(opts.port, '127.0.0.1', () => {
    console.log(`MathLang Studio running at http://127.0.0.1:${opts.port}`);
  });
}

module.exports = { createStudioServer, parseArgs, discoverModules };
