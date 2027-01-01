'use strict';
/**
 * Static concept, import-DAG, and soundness-keyword auditor for grh-lean-main.
 * Does NOT require Lean to be installed. Strictly read-only on grh-lean-study/.
 * Outputs summary JSON (no absolute local paths) to docs/GRH_2026_CONCEPT_AUDIT.json.
 */
const fs = require('fs');
const path = require('path');

const REPO_ROOT = path.resolve(__dirname, '..');
const GRH_ROOT = path.resolve(REPO_ROOT, '..', 'grh-lean-study', 'grh-lean-main');

function walkLean(dir, out) {
  for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
    const p = path.join(dir, ent.name);
    if (ent.isDirectory()) walkLean(p, out);
    else if (ent.isFile() && ent.name.endsWith('.lean')) out.push(p);
  }
}

function stripCommentsAndStrings(src) {
  // Strips Lean line comments (-- ...), nested block comments (/- ... -/), and string literals
  let out = '';
  let i = 0, block = 0, inStr = false;
  while (i < src.length) {
    const c = src[i], n = src[i + 1];
    if (inStr) {
      if (c === '\\') { i += 2; continue; }
      if (c === '"') inStr = false;
      if (c === '\n') out += '\n';
      i++; continue;
    }
    if (block > 0) {
      if (c === '/' && n === '-') { block++; i += 2; continue; }
      if (c === '-' && n === '/') { block--; i += 2; continue; }
      if (c === '\n') out += '\n';
      i++; continue;
    }
    if (c === '/' && n === '-') { block = 1; i += 2; continue; }
    if (c === '-' && n === '-') {
      while (i < src.length && src[i] !== '\n') i++;
      continue;
    }
    if (c === '"') { inStr = true; out += '""'; i++; continue; }
    out += c;
    i++;
  }
  return out;
}

function classifyFolder(relPosix) {
  if (relPosix === 'Statements.lean' || relPosix === 'Main.lean') return 'TOP_THEOREM_STATEMENTS';
  if (relPosix.startsWith('New/Reduction/Data/Sizes')) return 'NATIVE_PROVED_SUBSET';
  if (relPosix.startsWith('New/Reduction/Data/')) return 'PARTIAL_NATIVE_AND_EMPIRICAL';
  if (relPosix.startsWith('New/Reduction/MainInequality') || relPosix.startsWith('New/Reduction/OneSidedBound')) return 'CONDITIONAL_SKELETON_PROVED';
  if (relPosix.startsWith('New/Reduction/Lattices/')) return 'TOY_MODEL_AND_REAL_ISLAND';
  if (relPosix.startsWith('New/Reduction/Zeros/')) return 'ISLAND_COMPLEX_ANALYSIS';
  if (relPosix.startsWith('New/Reduction/')) return 'PARTIAL_NATIVE_AND_ISLAND';
  if (relPosix.startsWith('New/Derivatives/')) return 'ISLAND_THETA_AND_FORMAL_GROUPS';
  if (relPosix.startsWith('New/UpperBound/')) return 'ISLAND_AUTOMORPHIC_SEESAW';
  if (relPosix.startsWith('New/Spanning/')) return 'ISLAND_BESSEL_AND_SECOND_MOMENT';
  if (relPosix.startsWith('New/Determinant/')) return 'ISLAND_SIEGEL_WEIL_EXCHANGE';
  if (relPosix.startsWith('New/OneLift/')) return 'ISLAND_HECKE_LVALUES';
  if (relPosix.startsWith('New/Congruences/')) return 'ISLAND_GALOIS_SELMER_KISIN';
  if (relPosix.startsWith('New/Appendix/')) return 'ISLAND_DISCRETE_SERIES';
  if (relPosix.startsWith('Lib/')) return 'ISLAND_MATHLIB_BACKGROUND';
  return 'OTHER';
}

function auditEdition(editionName) {
  const srcRoot = path.join(GRH_ROOT, editionName, 'src');
  if (!fs.existsSync(srcRoot)) return null;
  const files = [];
  walkLean(srcRoot, files);
  files.sort();

  const modToRel = new Map();
  const nodes = new Map();
  let totalLines = 0, codeLines = 0, declCount = 0;
  const hazardHits = {
    sorry: [],
    admit: [],
    axiom: [],
    unsafe: [],
    native_decide: [],
    implemented_by: [],
    extern: [],
    partial_def: [],
  };
  const folderStats = {};

  for (const full of files) {
    const rel = path.relative(srcRoot, full).split(path.sep).join('/');
    const mod = rel.replace(/\.lean$/, '').replace(/\//g, '.');
    modToRel.set(mod, rel);
  }

  const mathlibImports = new Set();

  for (const full of files) {
    const rel = path.relative(srcRoot, full).split(path.sep).join('/');
    const mod = rel.replace(/\.lean$/, '').replace(/\//g, '.');
    const raw = fs.readFileSync(full, 'utf8');
    const lines = raw.split(/\r?\n/);
    totalLines += lines.length;
    const clean = stripCommentsAndStrings(raw);
    const nonBlankClean = clean.split(/\r?\n/).filter(l => l.trim().length > 0).length;
    codeLines += nonBlankClean;

    const imports = [];
    for (const m of clean.matchAll(/^\s*import\s+([A-Za-z0-9_.]+)/gm)) {
      const imp = m[1];
      if (modToRel.has(imp)) imports.push(imp);
      else mathlibImports.add(imp);
    }

    const decls = (clean.match(/^\s*(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|abbrev|structure|class|inductive|instance)\b/gm) || []).length;
    declCount += decls;

    // Careful token scans on comment-stripped & string-stripped code
    const checks = [
      ['sorry', /\bsorry\b/],
      ['admit', /\badmit\b/],
      ['axiom', /^\s*(?:private\s+|protected\s+)?axiom\s+/m],
      ['unsafe', /^\s*(?:private\s+|protected\s+)?unsafe\s+/m],
      ['native_decide', /\bnative_decide\b/],
      ['implemented_by', /@\[[^\]]*\bimplemented_by\b/],
      ['extern', /@\[[^\]]*\bextern\b/],
      ['partial_def', /^\s*(?:private\s+|protected\s+)?partial\s+def\s+/m],
    ];
    for (const [k, re] of checks) {
      if (re.test(clean)) hazardHits[k].push(rel);
    }

    const parts = rel.split('/');
    const group = parts.length >= 2 ? (parts[0] === 'New' && parts.length >= 3 ? `New/${parts[1]}` : `${parts[0]}/${parts[1]}`) : parts[0];
    if (!folderStats[group]) folderStats[group] = { files: 0, lines: 0, code_lines: 0, decls: 0, status: classifyFolder(rel) };
    folderStats[group].files++;
    folderStats[group].lines += lines.length;
    folderStats[group].code_lines += nonBlankClean;
    folderStats[group].decls += decls;

    nodes.set(mod, { rel, lines: lines.length, code_lines: nonBlankClean, decls, imports });
  }

  // Compute reachability from Main
  const reachable = new Set();
  function dfs(m) {
    if (reachable.has(m) || !nodes.has(m)) return;
    reachable.add(m);
    for (const imp of nodes.get(m).imports) dfs(imp);
  }
  if (nodes.has('Main')) dfs('Main');

  // Compute in-degrees (fan-in)
  const fanIn = new Map();
  for (const [m, info] of nodes) {
    for (const imp of info.imports) fanIn.set(imp, (fanIn.get(imp) || 0) + 1);
  }
  const topBottlenecks = [...fanIn.entries()]
    .sort((a, b) => b[1] - a[1])
    .slice(0, 15)
    .map(([m, deg]) => ({ module: m, fan_in: deg, lines: nodes.get(m).lines }));

  // Longest dependency depth & cycle check (DAG)
  const memo = new Map();
  const visiting = new Set();
  let cycles = 0;
  function depth(m) {
    if (memo.has(m)) return memo.get(m);
    if (visiting.has(m)) { cycles++; return 0; }
    visiting.add(m);
    let best = 1;
    const info = nodes.get(m);
    if (info) {
      for (const imp of info.imports) best = Math.max(best, 1 + depth(imp));
    }
    visiting.delete(m);
    memo.set(m, best);
    return best;
  }
  let maxDepth = 0;
  for (const m of nodes.keys()) maxDepth = Math.max(maxDepth, depth(m));

  const unreachable = [...nodes.keys()].filter(m => !reachable.has(m)).map(m => nodes.get(m).rel);

  return {
    edition: editionName,
    files: files.length,
    total_lines: totalLines,
    code_lines: codeLines,
    declarations_approx: declCount,
    external_imports_count: mathlibImports.size,
    reachable_from_Main: reachable.size,
    unreachable_from_Main_count: unreachable.length,
    unreachable_sample: unreachable.slice(0, 15),
    import_dag_cycles: cycles,
    max_import_depth: maxDepth,
    top_fan_in_bottlenecks: topBottlenecks,
    hazard_hits: Object.fromEntries(Object.entries(hazardHits).map(([k, v]) => [k, { count: v.length, sample: v.slice(0, 10) }])),
    folder_stats: folderStats,
  };
}

function main() {
  const report = {
    generated_from: 'grh-lean-study/grh-lean-main (static scan, no Lean execution)',
    editions: {},
  };
  for (const ed of ['grh', 'grh-compact']) {
    const r = auditEdition(ed);
    if (r) report.editions[ed] = r;
  }
  const outPath = path.join(REPO_ROOT, 'docs', 'GRH_2026_CONCEPT_AUDIT.json');
  fs.writeFileSync(outPath, JSON.stringify(report, null, 2) + '\n', 'utf8');
  for (const [ed, r] of Object.entries(report.editions)) {
    console.log(`=== ${ed} ===`);
    console.log(`files=${r.files} total_lines=${r.total_lines} code_lines=${r.code_lines} decls~=${r.declarations_approx} reachable=${r.reachable_from_Main}/${r.files} cycles=${r.import_dag_cycles} max_depth=${r.max_import_depth} ext_imports=${r.external_imports_count}`);
    console.log('hazards:', Object.entries(r.hazard_hits).map(([k, v]) => `${k}=${v.count}`).join(' '));
  }
  console.log('Wrote docs/GRH_2026_CONCEPT_AUDIT.json');
}

main();
