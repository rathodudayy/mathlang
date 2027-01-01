'use strict';
/**
 * Anti-Slop Readability Gate & Proof Spine Enrichment (Layer 1 Audit Policy).
 * Zero external deps, zero Layer 0 modifications.
 */
const crypto = require('crypto');

const DEFAULT_LIMITS = {
  max_chunk_bytes: 2048,
  max_chunk_steps: 1200,
  max_dep_fanout: 24,
  require_top_idea: true,
  require_chunk_idea: true,
};

const ATOMIC_DECISION_TACTICS = new Set(['ring', 'nat_bin', 'nat_ring', 'ordered_ring', 'field_simp', 'linarith']);

function sha256Hex(str) {
  return crypto.createHash('sha256').update(str, 'utf8').digest('hex');
}

function isAtomicTactic(tacticStr) {
  const clean = String(tacticStr || '').trim().replace(/;$/, '').toLowerCase();
  return ATOMIC_DECISION_TACTICS.has(clean);
}

function extractSpineChunks(milestones, theoremHash, out, parentId) {
  if (!Array.isArray(milestones)) return;
  for (let i = 0; i < milestones.length; i++) {
    const m = milestones[i];
    const kind = m.kind || 'step';
    const isMilestone = kind === 'step' || kind === 'have' || kind === 'calc_step';
    const isNamedTop = isMilestone || (kind === 'tactic' && (!parentId) && (m.byte_size || 0) > 0);
    if (isNamedTop) {
      const id = (parentId ? parentId + '.' : '') + (m.name || ('chunk_' + (out.length + 1)));
      const chunkHash = sha256Hex(JSON.stringify({
        parent: theoremHash || '',
        id,
        kind,
        name: m.name || '',
        statement: m.statement || '',
        tactic: m.tactic || '',
        byte_size: m.byte_size || 0,
        op_count: m.op_count || 0,
      }));
      out.push({
        id,
        kind,
        name: m.name || m.tactic || id,
        idea: String(m.idea || '').trim(),
        statement: String(m.statement || ''),
        tactic: String(m.tactic || ''),
        line: m.line || 0,
        byte_size: m.byte_size || 0,
        raw_bytes: m.raw_bytes || 0,
        kernel_step_count: m.op_count || 0,
        chunk_theorem_hash: chunkHash,
      });
    }
    if (Array.isArray(m.children) && m.children.length > 0 && kind === 'calc') {
      extractSpineChunks(m.children, theoremHash, out, parentId ? parentId + '.calc' : 'calc');
    }
  }
}

function computeSpineHash(spine) {
  const canonical = {
    schema: spine.schema || 'mathlang-spine-v1',
    theorem_name: spine.theorem_name || '',
    spec_hash: spine.spec_hash || '',
    theorem_hash: spine.theorem_hash || '',
    proof_hash: spine.proof_hash || '',
    idea: String(spine.idea || '').trim(),
    statement: String(spine.statement || ''),
    definitions: (spine.definitions || []).map(d => ({ name: d.name || '', idea: String(d.idea || '').trim() })),
    direct_axioms: (spine.direct_axioms || []).map(a => ({ name: a.name || '', hash: a.hash || '' })),
    spine_chunks: (spine.spine_chunks || []).map(c => ({
      id: c.id,
      name: c.name,
      idea: c.idea,
      statement: c.statement,
      chunk_theorem_hash: c.chunk_theorem_hash,
      kernel_step_count: c.kernel_step_count,
    })),
  };
  return sha256Hex(JSON.stringify(canonical));
}

function evaluateReadability(spineObj, opts) {
  const limits = Object.assign({}, DEFAULT_LIMITS, opts || {});
  const chunks = [];
  extractSpineChunks(spineObj.milestones || [], spineObj.theorem_hash || '', chunks, '');
  const namedChunks = chunks.filter(c => c.kind === 'step' || c.kind === 'have');
  const effectiveChunks = namedChunks.length > 0 ? namedChunks : chunks;

  const topIdea = String(spineObj.idea || '').trim();
  let missingIdeaCount = (limits.require_top_idea && !topIdea) ? 1 : 0;
  for (const c of namedChunks) {
    if (limits.require_chunk_idea && !String(c.idea || '').trim()) missingIdeaCount++;
  }

  let maxChunkSteps = 0;
  let maxChunkBytes = 0;
  const reasons = [];
  const rawById = new Map();
  const walkRaw = (arr) => {
    if (!Array.isArray(arr)) return;
    for (const m of arr) {
      if (m.name && !rawById.has(m.name)) rawById.set(m.name, m);
      if (Array.isArray(m.children)) walkRaw(m.children);
    }
  };
  walkRaw(spineObj.milestones || []);

  for (const c of effectiveChunks) {
    const rawM = rawById.get(c.name);
    const calcChild = rawM && Array.isArray(rawM.children) && rawM.children.length === 1 && rawM.children[0].kind === 'calc'
      ? rawM.children[0]
      : null;
    if (calcChild && Array.isArray(calcChild.children) && calcChild.children.length >= 2) {
      for (const cs of calcChild.children) {
        const ops = cs.op_count || 0;
        const bsz = cs.byte_size || 0;
        if (ops > maxChunkSteps) maxChunkSteps = ops;
        if (bsz > maxChunkBytes) maxChunkBytes = bsz;
        if (ops > limits.max_chunk_steps) {
          reasons.push(`calc sub-step '${c.name}.${cs.name || 'step'}' uses ${ops} kernel steps (limit ${limits.max_chunk_steps})`);
        }
        if (bsz > limits.max_chunk_bytes) {
          reasons.push(`calc sub-step '${c.name}.${cs.name || 'step'}' emits ${bsz} B (limit ${limits.max_chunk_bytes} B)`);
        }
      }
      continue;
    }
    if (c.kernel_step_count > maxChunkSteps) maxChunkSteps = c.kernel_step_count;
    if (c.byte_size > maxChunkBytes) maxChunkBytes = c.byte_size;
    const atomicOk = isAtomicTactic(c.tactic) && String(c.idea || '').trim().length > 0;
    if (c.kernel_step_count > limits.max_chunk_steps && !atomicOk) {
      reasons.push(`chunk '${c.name}' uses ${c.kernel_step_count} kernel steps (limit ${limits.max_chunk_steps})`);
    }
    if (c.byte_size > limits.max_chunk_bytes && !atomicOk) {
      reasons.push(`chunk '${c.name}' emits ${c.byte_size} B (limit ${limits.max_chunk_bytes} B)`);
    }
  }

  const m = spineObj.metrics || {};
  if ((m.max_unmilestoned_bytes || 0) > limits.max_chunk_bytes) {
    const atomicTop = topIdea.length > 0 && effectiveChunks.length === 1 && isAtomicTactic(effectiveChunks[0].tactic);
    if (!atomicTop) {
      reasons.push(`max un-milestoned segment is ${m.max_unmilestoned_bytes} B (limit ${limits.max_chunk_bytes} B)`);
    }
  }
  if (m.readability_status === 'OPAQUE') {
    for (const r of (m.readability_reasons || [])) {
      if (!reasons.includes(r)) reasons.push(r);
    }
  }
  if (limits.require_top_idea && !topIdea) {
    reasons.push('missing top-level @idea explanation');
  }
  if (limits.require_chunk_idea && namedChunks.some(c => !String(c.idea || '').trim())) {
    reasons.push('one or more named step milestones lack an @idea explanation');
  }

  const directAxioms = Array.isArray(spineObj.direct_axioms) ? spineObj.direct_axioms : [];
  const directDeps = Array.isArray(spineObj.direct_deps) ? spineObj.direct_deps : [];
  const defs = Array.isArray(spineObj.definitions) ? spineObj.definitions : [];
  const depFanout = directAxioms.length + directDeps.length;
  if (depFanout > limits.max_dep_fanout) {
    reasons.push(`dependency fanout is ${depFanout} (limit ${limits.max_dep_fanout})`);
  }

  const surfaceItems = directAxioms.length + defs.length + 1;
  const totalInternals = Math.max(
    Number(spineObj.step_gas_used || 0),
    effectiveChunks.reduce((acc, c) => acc + c.kernel_step_count, 0),
    surfaceItems
  );
  const reductionPct = Number((((totalInternals - surfaceItems) / totalInternals) * 100).toFixed(1));

  const gatePass = reasons.length === 0;
  return {
    gate_pass: gatePass,
    status: gatePass ? 'PASS' : 'OPAQUE',
    max_chunk_steps: maxChunkSteps,
    max_chunk_bytes: maxChunkBytes,
    missing_idea_count: missingIdeaCount,
    chunk_count: namedChunks.length || effectiveChunks.length,
    max_dep_fanout: depFanout,
    semantic_surface_count: surfaceItems,
    internal_steps_collapsed: Math.max(0, totalInternals - surfaceItems),
    review_cone_reduction_pct: reductionPct,
    reasons,
    chunks: effectiveChunks,
  };
}

function classifyAuditGrade(opts) {
  const { isEmpirical, wasmAccepted, readabilityPass, lockEntry, liveHashes } = opts;
  if (isEmpirical || !wasmAccepted) return { grade: 'EMPIRICAL', cls: 'badge-warn', reason: isEmpirical ? 'empirical test (no formal receipt)' : 'no valid WASM ACCEPT receipt' };
  if (!readabilityPass) return { grade: 'MACHINE-PROVED (OPAQUE)', cls: 'badge-warn', reason: 'passes WASM Layer 0 but fails anti-slop readability gate' };
  if (lockEntry && lockEntry.state === 'HUMAN_REVIEWED') {
    const mm = [];
    if (lockEntry.spec_hash !== liveHashes.spec_hash) mm.push('spec_hash');
    if (lockEntry.theorem_hash !== liveHashes.theorem_hash) mm.push('theorem_hash');
    if (lockEntry.proof_hash !== liveHashes.proof_hash) mm.push('proof_hash');
    if (lockEntry.spine_hash && lockEntry.spine_hash !== liveHashes.spine_hash) mm.push('spine_hash');
    if (mm.length === 0) {
      return { grade: 'HUMAN-REVIEWED', cls: 'badge-accept', reason: 'verified WASM receipt, passes readability gate, and matches hash-pinned sign-off' };
    }
    return {
      grade: 'MACHINE-PROVED (UNREAD)',
      cls: 'badge-warn',
      demoted_from: 'HUMAN-REVIEWED',
      mismatch_fields: mm,
      reason: 'stale sign-off revoked due to mismatch in ' + mm.join(', '),
    };
  }
  return { grade: 'MACHINE-PROVED (UNREAD)', cls: 'badge-neutral', reason: 'passes WASM and readability gate; awaiting human sign-off' };
}

function enrichSpine(spineObj, sourceFile, lockEntry) {
  const evalRes = evaluateReadability(spineObj);
  const enriched = Object.assign({}, spineObj, {
    source_file: sourceFile || spineObj.source_file || '',
    semantic_surface: {
      target_statement: spineObj.statement || '',
      trust_tier: spineObj.trust_tier || '',
      axioms: (spineObj.direct_axioms || []).map(a => ({ name: a.name || '', hash: a.hash || '' })),
      definitions: (spineObj.definitions || []).map(d => ({ name: d.name || '', idea: String(d.idea || '').trim() })),
      statement_dependencies: (spineObj.direct_deps || []).map(d => ({ name: d.name || '', hash: d.hash || '' })),
    },
    proof_internals_summary: {
      total_kernel_steps: spineObj.step_gas_used || 0,
      mpb_bytes: spineObj.byte_size || 0,
      raw_bytes: spineObj.raw_bytes || spineObj.byte_size || 0,
      compression_pct: spineObj.compression_pct || 0,
      hidden_internal_deps: (spineObj.direct_deps || []).map(d => d.name || d.hash.slice(0, 12)),
      internal_steps_collapsed: evalRes.internal_steps_collapsed,
      review_cone_reduction_pct: evalRes.review_cone_reduction_pct,
    },
    spine_chunks: evalRes.chunks,
    readability: {
      gate_pass: evalRes.gate_pass,
      status: evalRes.status,
      max_chunk_steps: evalRes.max_chunk_steps,
      max_chunk_bytes: evalRes.max_chunk_bytes,
      missing_idea_count: evalRes.missing_idea_count,
      chunk_count: evalRes.chunk_count,
      max_dep_fanout: evalRes.max_dep_fanout,
      review_cone_reduction_pct: evalRes.review_cone_reduction_pct,
      reasons: evalRes.reasons,
    },
  });
  const spineHash = computeSpineHash(enriched);
  enriched.spine_hash = spineHash;
  const grade = classifyAuditGrade({
    isEmpirical: false,
    wasmAccepted: true,
    readabilityPass: evalRes.gate_pass,
    lockEntry: lockEntry || null,
    liveHashes: {
      spec_hash: enriched.spec_hash,
      theorem_hash: enriched.theorem_hash,
      proof_hash: enriched.proof_hash,
      spine_hash: spineHash,
    },
  });
  enriched.audit_grade = grade.grade;
  enriched.review_state = grade.grade === 'HUMAN-REVIEWED' ? 'HUMAN_REVIEWED' : 'MACHINE_PROVED_UNREAD';
  if (grade.demoted_from) {
    enriched.demoted_from = grade.demoted_from;
    enriched.mismatch_fields = grade.mismatch_fields || [];
  }
  return enriched;
}

module.exports = {
  DEFAULT_LIMITS,
  evaluateReadability,
  computeSpineHash,
  classifyAuditGrade,
  enrichSpine,
};
