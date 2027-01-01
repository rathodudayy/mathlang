/* Review Cone, Proof Spine & Mechanical MPB Decoder Viewer (vanilla JS, zero innerHTML) */
(function () {
  'use strict';

  const QUICK_IDS = [
    { id: 'readable_spines_gnomon_identity_spine', label: 'Gnomon Spine' },
    { id: 'readable_spines_det2_shear_spine', label: 'Det2 Shear' },
    { id: 'readable_spines_brahmagupta_spine', label: 'Brahmagupta' },
    { id: 'readable_spines_sophie_germain_spine', label: 'Sophie Germain' },
    { id: 'anti-slop_fixture_opaque_lagrange_3sq', label: 'Opaque Lagrange (Anti-Slop)' },
  ];

  function mk(tag, cls, text) {
    const el = document.createElement(tag);
    if (cls) el.className = cls;
    if (text !== undefined) el.textContent = String(text);
    return el;
  }

  function sha256Str(str) {
    const bytes = new TextEncoder().encode(str);
    return window.MathLangDecoder.hexOf(window.MathLangDecoder.sha256Bytes([bytes]));
  }

  function computeSpineHashBrowser(spine) {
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
    return sha256Str(JSON.stringify(canonical));
  }

  function evaluateGradeLive(wasmRes, spine, lockEntry, tampered, liveSpineHash) {
    if (tampered || wasmRes.verdict !== 'ACCEPT') {
      return {
        grade: 'TAMPER DETECTED',
        cls: 'badge-reject',
        reason: 'WASM Layer 0 rejected the certificate (' + wasmRes.error_name + ' at offset ' + wasmRes.error_offset + ').',
        mismatch: ['proof_bytes'],
      };
    }
    if (!spine) {
      return {
        grade: 'MACHINE-PROVED (UNREAD)',
        cls: 'badge-neutral',
        reason: 'Verified by WASM Layer 0; no compiled .spine.json attached for readability auditing.',
        mismatch: [],
      };
    }
    const readPass = spine.readability ? Boolean(spine.readability.gate_pass)
      : (spine.metrics ? spine.metrics.readability_status !== 'OPAQUE' : false);
    if (!readPass) {
      return {
        grade: 'MACHINE-PROVED (OPAQUE)',
        cls: 'badge-warn',
        reason: (spine.readability && spine.readability.reasons && spine.readability.reasons.length)
          ? spine.readability.reasons.join('; ')
          : 'Passes WASM Layer 0 but fails the anti-slop readability gate.',
        mismatch: [],
      };
    }
    if (lockEntry && lockEntry.state === 'HUMAN_REVIEWED') {
      const mm = [];
      if (lockEntry.spec_hash !== wasmRes.spec_hash) mm.push('spec_hash');
      if (lockEntry.theorem_hash !== wasmRes.theorem_hash) mm.push('theorem_hash');
      if (lockEntry.proof_hash !== wasmRes.proof_hash) mm.push('proof_hash');
      if (lockEntry.spine_hash && lockEntry.spine_hash !== liveSpineHash) mm.push('spine_hash');
      if (mm.length === 0) {
        return {
          grade: 'HUMAN-REVIEWED',
          cls: 'badge-accept',
          reason: 'Verified WASM ACCEPT, passes readability gate, and matches hash-pinned sign-off.',
          mismatch: [],
        };
      }
      return {
        grade: 'STALE -> MACHINE-PROVED (UNREAD)',
        cls: 'badge-warn',
        reason: 'Human sign-off revoked because ' + mm.join(', ') + ' changed relative to reviews.lock.json.',
        mismatch: mm,
      };
    }
    return {
      grade: 'MACHINE-PROVED (UNREAD)',
      cls: 'badge-neutral',
      reason: 'Passes WASM Layer 0 and anti-slop readability gate; awaiting human sign-off.',
      mismatch: [],
    };
  }

  let state = {
    indexData: null,
    lockData: { schema_version: 1, entries: {} },
    selectedId: '',
    tampered: false,
    drifted: false,
    goalMode: 'infix',
    viewMode: 'surface',
    cache: new Map(),
  };

  async function loadBundleRaw(entry) {
    if (state.cache.has(entry.id)) return state.cache.get(entry.id);
    const reqs = [fetch('./' + entry.spec_file), fetch('./' + entry.proof_file)];
    if (entry.spine_file) reqs.push(fetch('./' + entry.spine_file));
    const res = await Promise.all(reqs);
    if (!res[0].ok || !res[1].ok) throw new Error('HTTP error fetching bundle ' + entry.id);
    const specBytes = new Uint8Array(await res[0].arrayBuffer());
    const mpbBytes = new Uint8Array(await res[1].arrayBuffer());
    let spine = null;
    if (res[2] && res[2].ok) {
      try { spine = await res[2].json(); } catch {}
    }
    const bundle = { specBytes, mpbBytes, spine };
    state.cache.set(entry.id, bundle);
    return bundle;
  }

  function renderQuickBar(bar) {
    bar.textContent = '';
    for (const q of QUICK_IDS) {
      const exists = (state.indexData.entries || []).some(e => e.id === q.id);
      if (!exists) continue;
      const b = mk('button', 'btn btn-sm' + (state.selectedId === q.id ? ' btn-active' : ''), q.label);
      b.type = 'button';
      b.addEventListener('click', () => selectBundle(q.id));
      bar.appendChild(b);
    }
  }

  function syncConeTabs(surfaceTab, deepTab, surfacePanel, deepPanel) {
    const isSurface = state.viewMode === 'surface';
    surfaceTab.setAttribute('aria-selected', isSurface ? 'true' : 'false');
    deepTab.setAttribute('aria-selected', !isSurface ? 'true' : 'false');
    surfacePanel.hidden = isSurface ? false : 'until-found';
    deepPanel.hidden = !isSurface ? false : 'until-found';
    if (isSurface) {
      surfacePanel.setAttribute('tabindex', '0');
      deepPanel.removeAttribute('tabindex');
    } else {
      deepPanel.setAttribute('tabindex', '0');
      surfacePanel.removeAttribute('tabindex');
    }
  }

  function buildChunkCard(ch, wasmOk) {
    const card = mk('article', 'audit-chunk-card');
    const head = mk('div', 'audit-chunk-head');
    head.appendChild(mk('span', 'spine-node-kind', ch.kind || 'step'));
    head.appendChild(mk('strong', 'audit-chunk-name', ch.name || ch.id));
    if (ch.tactic && ch.tactic !== ch.name) head.appendChild(mk('span', 'muted small mono', '[' + ch.tactic + ']'));
    const statusCls = wasmOk ? 'badge-accept' : 'badge-reject';
    head.appendChild(mk('span', 'badge ' + statusCls + ' audit-chunk-status', wasmOk ? 'WASM LOCKED' : 'REJECTED'));
    card.appendChild(head);
    if (ch.idea) {
      card.appendChild(mk('div', 'audit-chunk-idea', ch.idea));
    } else {
      card.appendChild(mk('div', 'audit-chunk-idea audit-chunk-missing', 'No @idea explanation provided for this chunk.'));
    }
    if (ch.statement) card.appendChild(mk('div', 'spine-stmt-box', ch.statement));
    const foot = mk('div', 'audit-chunk-foot mono muted small');
    foot.textContent =
      'chunk_hash=' + String(ch.chunk_theorem_hash || '').slice(0, 12) +
      ' | steps=' + (ch.kernel_step_count || 0).toLocaleString() +
      ' | bytes=' + (ch.byte_size || 0).toLocaleString() + ' B' +
      (ch.line > 0 ? ' | line ' + ch.line : '');
    card.appendChild(foot);
    return card;
  }

  async function renderSelected() {
    const mount = document.getElementById('audit-stage');
    const statusEl = document.getElementById('audit-live-status');
    const btnTamper = document.getElementById('audit-btn-tamper');
    const btnDrift = document.getElementById('audit-btn-drift');
    const btnRestore = document.getElementById('audit-btn-restore');
    if (!mount || !state.indexData) return;

    const entry = (state.indexData.entries || []).find(e => e.id === state.selectedId) || state.indexData.entries[0];
    if (!entry) return;
    state.selectedId = entry.id;

    const quickBar = document.getElementById('audit-quick-picks');
    if (quickBar) renderQuickBar(quickBar);
    const sel = document.getElementById('audit-bundle-select');
    if (sel) sel.value = entry.id;
    if (btnRestore) btnRestore.disabled = !(state.tampered || state.drifted);
    if (btnTamper) btnTamper.disabled = state.tampered;
    if (btnDrift) btnDrift.disabled = state.drifted;

    try {
      const raw = await loadBundleRaw(entry);
      const specBytes = new Uint8Array(raw.specBytes);
      const mpbBytes = new Uint8Array(raw.mpbBytes);
      if (state.tampered && mpbBytes.length > 80) {
        const flipAt = Math.min(mpbBytes.length - 2, Math.max(78, Math.floor(mpbBytes.length / 2)));
        mpbBytes[flipAt] ^= 0x01;
      }

      const wasmRes = window.MathLangWasm.verifyBytes(specBytes, mpbBytes);
      let decoded = null;
      let decodeErr = '';
      try {
        decoded = window.MathLangDecoder.decodeBundle(specBytes, mpbBytes);
      } catch (err) {
        decodeErr = err && err.message ? err.message : String(err);
      }

      let liveSpine = raw.spine ? JSON.parse(JSON.stringify(raw.spine)) : null;
      if (liveSpine && state.drifted) {
        liveSpine.idea = (liveSpine.idea ? liveSpine.idea : '') + ' [1-char drift]';
      }
      const liveSpineHash = liveSpine ? computeSpineHashBrowser(liveSpine) : '';
      const lockEntry = (state.lockData && state.lockData.entries) ? state.lockData.entries[entry.theorem_hash] : null;
      const trust = window.MathLangTrust
        ? window.MathLangTrust.classify(wasmRes.axiom_hashes, entry)
        : { label: 'VERIFIED', cls: 'badge-neutral', unknown: [] };
      const grade = evaluateGradeLive(wasmRes, liveSpine, lockEntry, state.tampered, liveSpineHash);

      if (statusEl) {
        statusEl.textContent = entry.name + ': ' + grade.grade + ' | WASM ' + wasmRes.verdict + ' (' + wasmRes.elapsed_ms + ' ms)';
      }

      mount.textContent = '';

      // Banner header
      const topCard = mk('section', 'panel audit-top-card' + (grade.cls === 'badge-reject' ? ' audit-card-reject' : (grade.cls === 'badge-accept' ? ' audit-card-accept' : ' audit-card-warn')));
      const titleRow = mk('div', 'audit-title-row');
      titleRow.appendChild(mk('h2', 'audit-thm-title', entry.title || entry.name));
      const badgeRow = mk('div', 'spine-meta-row');
      badgeRow.appendChild(mk('span', 'badge ' + grade.cls, grade.grade));
      badgeRow.appendChild(mk('span', 'badge ' + trust.cls, trust.label));
      badgeRow.appendChild(mk('span', 'badge ' + (wasmRes.verdict === 'ACCEPT' ? 'badge-accept' : 'badge-reject'),
        'WASM ' + wasmRes.verdict + (wasmRes.verdict === 'ACCEPT' ? ' (' + wasmRes.elapsed_ms + ' ms)' : ': ' + wasmRes.error_name)));
      titleRow.appendChild(badgeRow);
      topCard.appendChild(titleRow);

      topCard.appendChild(mk('p', 'muted small audit-reason', grade.reason));

      if (grade.mismatch.length > 0 && lockEntry) {
        const diffBox = mk('div', 'spine-alert');
        const lines = ['Revocation diff:'];
        if (grade.mismatch.includes('proof_bytes')) {
          lines.push('  proof_bytes : tampered 1 bit in .mpb -> WASM rejected with ' + wasmRes.error_name + ' at offset ' + wasmRes.error_offset);
        }
        if (grade.mismatch.includes('spine_hash')) {
          lines.push('  lock spine_hash : ' + lockEntry.spine_hash);
          lines.push('  live spine_hash : ' + liveSpineHash);
        }
        if (grade.mismatch.includes('spec_hash')) {
          lines.push('  lock spec_hash  : ' + lockEntry.spec_hash);
          lines.push('  live spec_hash  : ' + wasmRes.spec_hash);
        }
        diffBox.appendChild(mk('pre', 'receipt-mono', lines.join('\n')));
        topCard.appendChild(diffBox);
      } else if (grade.grade === 'HUMAN-REVIEWED' && lockEntry) {
        topCard.appendChild(mk('p', 'audit-signoff-note small',
          'Signed by ' + lockEntry.reviewer + (lockEntry.reviewed_at ? ' on ' + lockEntry.reviewed_at : '') +
          (lockEntry.self_audit ? ' [prototype self-audit]' : '') +
          (lockEntry.scope_note ? ': ' + lockEntry.scope_note : '')));
      }
      mount.appendChild(topCard);

      // Two-Layer Review Cone Tablist
      const tabBar = mk('div', 'audit-cone-tabs');
      tabBar.setAttribute('role', 'tablist');
      tabBar.setAttribute('aria-label', 'Review cone depth');
      const surfaceTab = mk('button', 'inspector-tab', 'Surface View (Reviewer Default)');
      surfaceTab.type = 'button';
      surfaceTab.id = 'audit-tab-surface';
      surfaceTab.setAttribute('role', 'tab');
      const deepTab = mk('button', 'inspector-tab', 'Deep View (Collapsed Internals)');
      deepTab.type = 'button';
      deepTab.id = 'audit-tab-deep';
      deepTab.setAttribute('role', 'tab');
      tabBar.appendChild(surfaceTab);
      tabBar.appendChild(deepTab);
      mount.appendChild(tabBar);

      // Surface Panel (no border/padding/bg on [hidden="until-found"] itself)
      const surfacePanel = mk('div', '');
      surfacePanel.setAttribute('role', 'tabpanel');
      surfacePanel.setAttribute('aria-labelledby', 'audit-tab-surface');
      const surfaceInner = mk('div', 'audit-panel-inner');

      // 1. Mechanically Decoded Goal Panel
      const goalCard = mk('section', 'panel');
      const goalHead = mk('div', 'panel-head');
      goalHead.appendChild(mk('h3', '', 'Decoded Directly From Verified .mpb / .mspb Bytes'));
      const fmtTabs = mk('div', 'mini-tabs');
      const btnInfix = mk('button', 'mini-tab', 'Infix Math');
      btnInfix.type = 'button';
      btnInfix.setAttribute('aria-selected', state.goalMode === 'infix' ? 'true' : 'false');
      const btnRaw = mk('button', 'mini-tab', 'Raw Canonical AST');
      btnRaw.type = 'button';
      btnRaw.setAttribute('aria-selected', state.goalMode === 'raw' ? 'true' : 'false');
      fmtTabs.appendChild(btnInfix);
      fmtTabs.appendChild(btnRaw);
      goalHead.appendChild(fmtTabs);
      goalCard.appendChild(goalHead);

      if (decoded) {
        const goalBox = mk('div', 'audit-goal-box mono', state.goalMode === 'raw' ? decoded.goal_prefix : decoded.goal_infix);
        goalCard.appendChild(goalBox);
        btnInfix.addEventListener('click', () => {
          state.goalMode = 'infix';
          btnInfix.setAttribute('aria-selected', 'true');
          btnRaw.setAttribute('aria-selected', 'false');
          goalBox.textContent = decoded.goal_infix;
        });
        btnRaw.addEventListener('click', () => {
          state.goalMode = 'raw';
          btnRaw.setAttribute('aria-selected', 'true');
          btnInfix.setAttribute('aria-selected', 'false');
          goalBox.textContent = decoded.goal_prefix;
        });

        const crossMatch = wasmRes.verdict === 'ACCEPT' &&
          decoded.theorem_hash === wasmRes.theorem_hash &&
          decoded.theorem_hash === entry.theorem_hash;
        goalCard.appendChild(mk('div', 'audit-hash-bar small mono',
          (crossMatch ? 'MATCH ' : 'MISMATCH ') +
          '| WASM thm=' + wasmRes.theorem_hash.slice(0, 12) +
          ' | Decoded thm=' + decoded.theorem_hash.slice(0, 12) +
          ' | Expected=' + entry.theorem_hash.slice(0, 12)));
      } else {
        goalCard.appendChild(mk('div', 'spine-alert', 'Binary decode error: ' + decodeErr));
      }
      surfaceInner.appendChild(goalCard);

      // 2. Review Cone Summary
      const coneCard = mk('section', 'panel');
      const rInfo = (liveSpine && liveSpine.readability) ? liveSpine.readability : null;
      const pInt = (liveSpine && liveSpine.proof_internals_summary) ? liveSpine.proof_internals_summary : null;
      const axCount = decoded ? decoded.direct_axioms_used.length : wasmRes.axiom_hashes.length;
      const defCount = decoded ? decoded.definitions.length : 0;
      const surfaceCount = axCount + defCount + 1;
      const collapsedSteps = pInt ? pInt.internal_steps_collapsed : Math.max(0, wasmRes.step_gas_used - surfaceCount);
      const redPct = rInfo ? rInfo.review_cone_reduction_pct
        : Number((((Math.max(wasmRes.step_gas_used, surfaceCount) - surfaceCount) / Math.max(wasmRes.step_gas_used, surfaceCount)) * 100).toFixed(1));

      coneCard.appendChild(mk('h3', '', 'Two-Layer Review Cone Summary'));
      const pillRow = mk('div', 'audit-cone-pills');
      pillRow.appendChild(mk('span', 'badge badge-accept', 'Semantic Surface: ' + surfaceCount + ' items'));
      pillRow.appendChild(mk('span', 'badge badge-neutral', 'Certified Internals Collapsed: ' + collapsedSteps.toLocaleString() + ' steps'));
      pillRow.appendChild(mk('span', 'badge badge-trust-zfc', 'Review Cone Reduction: ' + redPct + '%'));
      coneCard.appendChild(pillRow);

      const surfGrid = mk('div', 'spine-surface spacer-top');
      const axBox = mk('div', 'spine-surface-box');
      axBox.appendChild(mk('div', 'spine-surface-title', 'Direct Axioms Used (' + axCount + ')'));
      const axChips = mk('div', 'spine-chip-list');
      if (liveSpine && Array.isArray(liveSpine.direct_axioms) && liveSpine.direct_axioms.length > 0) {
        for (const a of liveSpine.direct_axioms) axChips.appendChild(mk('span', 'badge badge-neutral mono', a.name || a.hash.slice(0, 10)));
      } else if (decoded && decoded.direct_axioms_used.length > 0) {
        for (const a of decoded.direct_axioms_used) axChips.appendChild(mk('span', 'badge badge-neutral mono', a.hash.slice(0, 10)));
      } else {
        axChips.appendChild(mk('span', 'muted small', 'Zero direct APPLY_AXIOM calls (derived via THRM_IMP).'));
      }
      axBox.appendChild(axChips);
      surfGrid.appendChild(axBox);

      const defBox = mk('div', 'spine-surface-box');
      defBox.appendChild(mk('div', 'spine-surface-title', 'Definitions in Spec (' + defCount + ')'));
      if (decoded && decoded.definitions.length > 0) {
        const dList = mk('div', 'spine-chip-list');
        for (const d of decoded.definitions) {
          const nm = (liveSpine && liveSpine.definitions && liveSpine.definitions[0] && d.idx === 0)
            ? d.name + ' (' + liveSpine.definitions[0].name + ')'
            : d.name;
          const chip = mk('span', 'badge badge-neutral mono', nm);
          chip.title = d.body_infix;
          dList.appendChild(chip);
        }
        defBox.appendChild(dList);
      } else {
        defBox.appendChild(mk('span', 'muted small', 'Primitive constructors only (no defs in MSP1).'));
      }
      surfGrid.appendChild(defBox);
      coneCard.appendChild(surfGrid);
      surfaceInner.appendChild(coneCard);

      // 3. Compiled Textbook Spine
      const spineCard = mk('section', 'panel');
      spineCard.appendChild(mk('h3', '', 'Compiled Textbook Spine'));
      if (liveSpine) {
        if (liveSpine.idea) spineCard.appendChild(mk('div', 'spine-idea-card', liveSpine.idea));
        const chunks = Array.isArray(liveSpine.spine_chunks) && liveSpine.spine_chunks.length > 0
          ? liveSpine.spine_chunks
          : (Array.isArray(liveSpine.milestones) ? liveSpine.milestones.map((m, i) => ({
              id: m.name || ('chunk_' + (i + 1)),
              kind: m.kind,
              name: m.name || m.tactic,
              idea: m.idea,
              statement: m.statement,
              tactic: m.tactic,
              line: m.line,
              byte_size: m.byte_size,
              kernel_step_count: m.op_count,
              chunk_theorem_hash: '',
            })) : []);
        const chunkStack = mk('div', 'audit-chunk-stack spacer-top');
        for (const ch of chunks) chunkStack.appendChild(buildChunkCard(ch, wasmRes.verdict === 'ACCEPT'));
        spineCard.appendChild(chunkStack);
      } else {
        spineCard.appendChild(mk('p', 'muted small', 'No compiled .spine.json attached to this bundle.'));
      }
      surfaceInner.appendChild(spineCard);
      surfacePanel.appendChild(surfaceInner);

      // Deep Panel (internals expanded)
      const deepPanel = mk('div', '');
      deepPanel.setAttribute('role', 'tabpanel');
      deepPanel.setAttribute('aria-labelledby', 'audit-tab-deep');
      deepPanel.hidden = 'until-found';
      const deepInner = mk('div', 'audit-panel-inner');

      const intCard = mk('section', 'panel');
      intCard.appendChild(mk('h3', '', 'WASM-Locked Proof Internals & Byte Stats'));
      const statsLines = [
        'verdict           : ' + wasmRes.verdict + ' (code=' + wasmRes.error_code + ', offset=' + wasmRes.error_offset + ')',
        'spec_hash         : ' + wasmRes.spec_hash,
        'theorem_hash      : ' + wasmRes.theorem_hash,
        'proof_hash        : ' + wasmRes.proof_hash,
        'spine_hash        : ' + (liveSpineHash || '(none)'),
        'mpb_bytes         : ' + wasmRes.byte_size.toLocaleString() + ' B (raw ' + (entry.raw_bytes || wasmRes.byte_size).toLocaleString() + ' B, -' + (entry.compression_pct || 0) + '%)',
        'mspb_bytes        : ' + specBytes.length.toLocaleString() + ' B',
        'step_gas_used     : ' + wasmRes.step_gas_used.toLocaleString(),
      ];
      if (decoded) {
        statsLines.push('opcode_steps      : ' + decoded.proof_stats.opcode_steps.toLocaleString());
        statsLines.push('dag_expr_sharing  : STORE_EXPR=' + decoded.proof_stats.dag_store_expr + ', LOAD_EXPR=' + decoded.proof_stats.dag_load_expr);
        statsLines.push('dag_proof_sharing : STORE_PROOF=' + decoded.proof_stats.dag_store_proof + ', LOAD_PROOF=' + decoded.proof_stats.dag_load_proof);
        statsLines.push('rule_calls        : APPLY_AXIOM=' + decoded.proof_stats.apply_axiom_count + ', APPLY_THM=' + decoded.proof_stats.apply_thm_count + ', CONV=' + decoded.proof_stats.conv_op_count);
      }
      intCard.appendChild(mk('pre', 'receipt-mono', statsLines.join('\n')));

      if (liveSpine && liveSpine.readability) {
        const rd = liveSpine.readability;
        const lintDet = mk('details', 'readable-details');
        lintDet.open = true;
        lintDet.appendChild(mk('summary', 'readable-summary', 'Anti-Slop Readability Gate Breakdown (' + rd.status + ')'));
        const lintBody = mk('div', 'readable-body');
        lintBody.appendChild(mk('pre', 'receipt-mono', [
          'gate_pass                 : ' + rd.gate_pass,
          'chunk_count               : ' + rd.chunk_count,
          'max_chunk_steps           : ' + rd.max_chunk_steps,
          'max_chunk_bytes           : ' + rd.max_chunk_bytes + ' B',
          'missing_idea_count        : ' + rd.missing_idea_count,
          'max_dep_fanout            : ' + rd.max_dep_fanout,
          'review_cone_reduction_pct : ' + rd.review_cone_reduction_pct + '%',
          'reasons                   : ' + (rd.reasons.length ? rd.reasons.join('; ') : 'none'),
        ].join('\n')));
        lintDet.appendChild(lintBody);
        intCard.appendChild(lintDet);
      }

      if (decoded && decoded.axioms_in_spec.length > 0) {
        const axDet = mk('details', 'readable-details');
        axDet.appendChild(mk('summary', 'readable-summary', 'Decoded Spec Axioms (' + decoded.axioms_in_spec.length + ' total in MSP1)'));
        const axBody = mk('div', 'readable-body');
        const axLines = decoded.axioms_in_spec.map(a =>
          (a.used_directly ? '[USED] ' : '[    ] ') + a.hash.slice(0, 12) + '  ' + a.statement_infix
        );
        axBody.appendChild(mk('pre', 'receipt-mono', axLines.join('\n')));
        axDet.appendChild(axBody);
        intCard.appendChild(axDet);
      }
      deepInner.appendChild(intCard);
      deepPanel.appendChild(deepInner);

      const switchCone = (mode) => {
        state.viewMode = mode;
        syncConeTabs(surfaceTab, deepTab, surfacePanel, deepPanel);
      };
      surfaceTab.addEventListener('click', () => switchCone('surface'));
      deepTab.addEventListener('click', () => switchCone('deep'));
      surfacePanel.addEventListener('beforematch', () => switchCone('surface'));
      deepPanel.addEventListener('beforematch', () => switchCone('deep'));
      syncConeTabs(surfaceTab, deepTab, surfacePanel, deepPanel);

      mount.appendChild(surfacePanel);
      mount.appendChild(deepPanel);
    } catch (err) {
      mount.textContent = '';
      mount.appendChild(mk('div', 'spine-alert', 'Audit load error: ' + (err && err.message ? err.message : String(err))));
    }
  }

  function selectBundle(id) {
    state.selectedId = id;
    state.tampered = false;
    state.drifted = false;
    renderSelected();
  }

  async function init(indexData) {
    state.indexData = indexData;
    try {
      const r = await fetch('./reviews.lock.json', { cache: 'no-cache' });
      if (r.ok) state.lockData = await r.json();
    } catch {}

    const sel = document.getElementById('audit-bundle-select');
    if (sel) {
      sel.textContent = '';
      for (const e of (indexData.entries || [])) {
        const opt = document.createElement('option');
        opt.value = e.id;
        const tag = e.audit_grade ? ' [' + e.audit_grade + ']' : '';
        opt.textContent = e.domain + ' / ' + e.name + tag;
        sel.appendChild(opt);
      }
      sel.addEventListener('change', () => selectBundle(sel.value));
    }

    const btnTamper = document.getElementById('audit-btn-tamper');
    const btnDrift = document.getElementById('audit-btn-drift');
    const btnRestore = document.getElementById('audit-btn-restore');
    if (btnTamper) btnTamper.addEventListener('click', () => { state.tampered = true; renderSelected(); });
    if (btnDrift) btnDrift.addEventListener('click', () => { state.drifted = true; renderSelected(); });
    if (btnRestore) btnRestore.addEventListener('click', () => { state.tampered = false; state.drifted = false; renderSelected(); });

    const preferred = (indexData.entries || []).find(e => e.id === 'readable_spines_gnomon_identity_spine')
      || (indexData.entries || []).find(e => e.spine_file)
      || (indexData.entries || [])[0];
    if (preferred) {
      state.selectedId = preferred.id;
      await renderSelected();
    }
  }

  window.MathLangAudit = { init, selectBundle };
})();
