#!/usr/bin/env node
'use strict';
/**
 * Hash-pinned human review sign-off helper for reviews.lock.json.
 * Usage:
 *   node scripts/review_signoff.js --verify [--lock reviews.lock.json] [--site site]
 *   node scripts/review_signoff.js --status [--lock reviews.lock.json] [--site site]
 *   node scripts/review_signoff.js --sign <bundleId> --reviewer <name> --note "..." [--self-audit]
 */
const fs = require('fs');
const path = require('path');
const { decodeBundle } = require('../site/mpb_decoder');
const { computeSpineHash, evaluateReadability, classifyAuditGrade } = require('../sentinel/readability_gate');

const ROOT = path.resolve(__dirname, '..');

function parseArgs(argv) {
  const out = { lock: path.join(ROOT, 'reviews.lock.json'), site: path.join(ROOT, 'site'), mode: '', bundleId: '', reviewer: '', note: '', selfAudit: false, json: false };
  for (let i = 2; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--verify') out.mode = 'verify';
    else if (a === '--status') out.mode = 'status';
    else if (a === '--sign') { out.mode = 'sign'; out.bundleId = argv[++i] || ''; }
    else if (a === '--lock') out.lock = path.resolve(argv[++i] || out.lock);
    else if (a === '--site') out.site = path.resolve(argv[++i] || out.site);
    else if (a === '--reviewer') out.reviewer = argv[++i] || '';
    else if (a === '--note') out.note = argv[++i] || '';
    else if (a === '--self-audit') out.selfAudit = true;
    else if (a === '--json') out.json = true;
    else throw new Error('Unknown argument: ' + a);
  }
  if (!out.mode) out.mode = 'verify';
  return out;
}

function loadLock(lockPath) {
  if (!fs.existsSync(lockPath)) return { schema_version: 1, entries: {} };
  const obj = JSON.parse(fs.readFileSync(lockPath, 'utf8'));
  return { schema_version: 1, entries: (obj && typeof obj.entries === 'object' && obj.entries) ? obj.entries : {} };
}

function computeLiveForEntry(siteDir, entry) {
  const spBytes = fs.readFileSync(path.join(siteDir, entry.spec_file));
  const mpBytes = fs.readFileSync(path.join(siteDir, entry.proof_file));
  const dec = decodeBundle(spBytes, mpBytes);
  if (!dec.spec_hash_match || !dec.theorem_hash_match) {
    throw new Error(`Binary hash mismatch inside ${entry.id}`);
  }
  let spine = null;
  let spineHash = '';
  let readEval = null;
  if (entry.spine_file) {
    const spPath = path.join(siteDir, entry.spine_file);
    if (fs.existsSync(spPath)) {
      spine = JSON.parse(fs.readFileSync(spPath, 'utf8'));
      spineHash = computeSpineHash(spine);
      readEval = evaluateReadability(spine);
    }
  }
  return {
    bundle_id: entry.id,
    theorem_name: entry.name,
    spec_hash: dec.spec_hash,
    theorem_hash: dec.theorem_hash,
    proof_hash: dec.proof_hash,
    spine_hash: spineHash,
    readability: readEval,
    spine,
  };
}

function verifyAll(args) {
  const idx = JSON.parse(fs.readFileSync(path.join(args.site, 'index.json'), 'utf8'));
  const byThm = new Map();
  const byId = new Map();
  for (const e of idx.entries) {
    byThm.set(e.theorem_hash, e);
    byId.set(e.id, e);
  }
  const lock = loadLock(args.lock);
  const rows = [];
  let staleCount = 0;

  for (const [key, le] of Object.entries(lock.entries)) {
    const entry = (le.bundle_id && byId.get(le.bundle_id)) || byThm.get(key) || byThm.get(le.theorem_hash);
    if (!entry) {
      staleCount++;
      rows.push({ key, bundle_id: le.bundle_id || '', theorem_name: le.theorem_name || '', status: 'STALE', grade: 'MACHINE-PROVED (UNREAD)', mismatch_fields: ['missing_bundle'] });
      continue;
    }
    let live;
    try {
      live = computeLiveForEntry(args.site, entry);
    } catch (err) {
      staleCount++;
      rows.push({
        key,
        bundle_id: entry.id,
        theorem_name: entry.name,
        reviewer: le.reviewer || '',
        self_audit: Boolean(le.self_audit),
        reviewed_at: le.reviewed_at || '',
        status: 'STALE (HASH MISMATCH -> REVERTED TO UNREAD)',
        grade: 'MACHINE-PROVED (UNREAD)',
        mismatch_fields: ['proof_bytes'],
        error: err && err.message ? err.message : String(err),
      });
      continue;
    }
    const mm = [];
    if (le.spec_hash !== live.spec_hash) mm.push('spec_hash');
    if (le.theorem_hash !== live.theorem_hash) mm.push('theorem_hash');
    if (le.proof_hash !== live.proof_hash) mm.push('proof_hash');
    if (le.spine_hash && le.spine_hash !== live.spine_hash) mm.push('spine_hash');
    const grade = classifyAuditGrade({
      isEmpirical: false,
      wasmAccepted: true,
      readabilityPass: live.readability ? live.readability.gate_pass : false,
      lockEntry: le,
      liveHashes: live,
    });
    const valid = mm.length === 0 && grade.grade === 'HUMAN-REVIEWED';
    if (!valid) staleCount++;
    rows.push({
      key,
      bundle_id: entry.id,
      theorem_name: entry.name,
      reviewer: le.reviewer || '',
      self_audit: Boolean(le.self_audit),
      reviewed_at: le.reviewed_at || '',
      status: valid ? 'VALID' : 'STALE (HASH MISMATCH -> REVERTED TO UNREAD)',
      grade: grade.grade,
      mismatch_fields: mm,
    });
  }

  if (args.json) {
    console.log(JSON.stringify({ lock_count: rows.length, stale_count: staleCount, entries: rows }, null, 2));
  } else {
    console.log(`=== Review Sign-Off Verification (${rows.length} entries, stale=${staleCount}) ===`);
    for (const r of rows) {
      const mmTxt = r.mismatch_fields.length ? ` [mismatch: ${r.mismatch_fields.join(', ')}]` : '';
      console.log(`  [${r.status === 'VALID' ? 'VALID' : 'STALE'}] ${r.bundle_id || r.theorem_name} | ${r.grade} | reviewer=${r.reviewer}${r.self_audit ? ' (self-audit)' : ''}${mmTxt}`);
    }
  }
  if (staleCount > 0) process.exitCode = 1;
}

function showStatus(args) {
  const idx = JSON.parse(fs.readFileSync(path.join(args.site, 'index.json'), 'utf8'));
  const lock = loadLock(args.lock);
  const counts = { 'HUMAN-REVIEWED': 0, 'MACHINE-PROVED (UNREAD)': 0, 'MACHINE-PROVED (OPAQUE)': 0, EMPIRICAL: 0 };
  const details = [];
  for (const e of idx.entries) {
    const live = computeLiveForEntry(args.site, e);
    const le = lock.entries[live.theorem_hash] || null;
    const g = classifyAuditGrade({
      isEmpirical: e.kind === 'empirical',
      wasmAccepted: true,
      readabilityPass: live.readability ? live.readability.gate_pass : false,
      lockEntry: le,
      liveHashes: live,
    });
    counts[g.grade] = (counts[g.grade] || 0) + 1;
    if (le || e.domain === 'Readable Spines') {
      details.push({ id: e.id, grade: g.grade, spine_hash: live.spine_hash.slice(0, 12), review_cone_reduction_pct: live.readability ? live.readability.review_cone_reduction_pct : 0 });
    }
  }
  if (args.json) console.log(JSON.stringify({ total: idx.entries.length, counts, highlights: details }, null, 2));
  else {
    console.log(`=== Review Status (${idx.entries.length} site bundles) ===`);
    for (const [k, v] of Object.entries(counts)) console.log(`  ${k}: ${v}`);
    for (const d of details) console.log(`  - ${d.id}: ${d.grade} (spine=${d.spine_hash}, cone_reduction=${d.review_cone_reduction_pct}%)`);
  }
}

function signBundle(args) {
  if (!args.bundleId || !args.reviewer || !args.note) {
    throw new Error('--sign requires --reviewer <name> and --note "..."');
  }
  const idx = JSON.parse(fs.readFileSync(path.join(args.site, 'index.json'), 'utf8'));
  const entry = idx.entries.find(e => e.id === args.bundleId || e.name === args.bundleId);
  if (!entry) throw new Error('Bundle not found in site/index.json: ' + args.bundleId);
  const live = computeLiveForEntry(args.site, entry);
  if (!live.readability || !live.readability.gate_pass) {
    throw new Error(`Refusing to sign ${entry.id}: failed anti-slop readability gate (${live.readability ? live.readability.reasons.join('; ') : 'no spine'})`);
  }
  const lock = loadLock(args.lock);
  lock.entries[live.theorem_hash] = {
    state: 'HUMAN_REVIEWED',
    bundle_id: entry.id,
    theorem_name: entry.name,
    spec_hash: live.spec_hash,
    theorem_hash: live.theorem_hash,
    proof_hash: live.proof_hash,
    spine_hash: live.spine_hash,
    reviewer: args.reviewer,
    self_audit: Boolean(args.selfAudit),
    reviewed_at: new Date().toISOString().slice(0, 10),
    note: args.note,
    scope_note: args.note,
  };
  fs.writeFileSync(args.lock, JSON.stringify(lock, null, 2) + '\n');
  console.log(`Signed ${entry.id} (${live.theorem_hash.slice(0, 12)}) as HUMAN_REVIEWED (spine=${live.spine_hash.slice(0, 12)})`);
}

function main() {
  const args = parseArgs(process.argv);
  if (args.mode === 'verify') verifyAll(args);
  else if (args.mode === 'status') showStatus(args);
  else if (args.mode === 'sign') signBundle(args);
}

main();
