'use strict';
/**
 * MathLang Studio - Math-First Notebook Mode (v0.2.0)
 * - Stacked visual cells (Header, Define, Compute, Test Hypothesis, Prove Steps)
 * - Strict visual wall between EMPIRICAL CHECK (amber, NOT a formal proof)
 *   and DUAL-VERIFIED FORMAL PROOF (green, backed by VerifyReceipt + WASM)
 * - "View Generated .mspec / .math" drawer + one-click Export Proof Bundle
 */
(function (global) {
  const $ = (id) => document.getElementById(id);

  const nbState = {
    path: 'examples/notebooks/gps_oppermann_exploration.mnb',
    cells: [],
    lastCheck: null,
    lastRun: null,
  };

  function splitIntoCells(src) {
    const lines = src.replace(/\r\n/g, '\n').split('\n');
    const cells = [];
    let i = 0;
    while (i < lines.length) {
      const t = lines[i].trim();
      if (!t || t.startsWith('//')) { i++; continue; }
      if (t.startsWith('notebook ') || t.startsWith('use ')) {
        const hdr = [];
        while (i < lines.length && (lines[i].trim().startsWith('notebook ') || lines[i].trim().startsWith('use ') || !lines[i].trim())) {
          if (lines[i].trim()) hdr.push(lines[i]);
          i++;
        }
        cells.push({ kind: 'header', text: hdr.join('\n') });
        continue;
      }
      if (t.startsWith('prove ')) {
        const blk = [lines[i++]];
        while (i < lines.length && lines[i].trim().startsWith('=')) blk.push(lines[i++]);
        cells.push({ kind: 'prove', text: blk.join('\n') });
        continue;
      }
      if (t.startsWith('test ')) {
        cells.push({ kind: 'test', text: lines[i++] });
        continue;
      }
      if (t.startsWith('compute ')) {
        cells.push({ kind: 'compute', text: lines[i++] });
        continue;
      }
      cells.push({ kind: 'define', text: lines[i++] });
    }
    return cells;
  }

  function joinCells() {
    return nbState.cells.map(c => c.text.trim()).filter(Boolean).join('\n\n') + '\n';
  }

  function renderCells() {
    const host = $('nb-cells');
    host.innerHTML = '';
    nbState.cells.forEach((cell, idx) => {
      const wrap = document.createElement('div');
      wrap.className = 'nb-cell';
      const head = document.createElement('div');
      head.className = 'nb-cell-head';
      const badge = document.createElement('span');
      badge.className = 'nb-kind-badge' +
        (cell.kind === 'test' ? ' nb-kind-test' : '') +
        (cell.kind === 'prove' ? ' nb-kind-prove' : '');
      badge.textContent = cell.kind === 'test' ? 'Empirical Test (Not a Proof)'
        : (cell.kind === 'prove' ? 'Formal Proof Steps' : cell.kind);
      head.appendChild(badge);
      if (cell.kind !== 'header') {
        const rm = document.createElement('button');
        rm.type = 'button';
        rm.className = 'btn btn-ghost btn-sm';
        rm.textContent = 'Remove';
        rm.addEventListener('click', () => {
          nbState.cells.splice(idx, 1);
          renderCells();
        });
        head.appendChild(rm);
      }
      const ta = document.createElement('textarea');
      ta.className = 'nb-cell-input';
      ta.spellcheck = false;
      ta.rows = Math.max(2, cell.text.split('\n').length);
      ta.value = cell.text;
      ta.addEventListener('input', () => {
        nbState.cells[idx].text = ta.value;
      });
      wrap.append(head, ta);
      host.appendChild(wrap);
    });
  }

  function renderEmpiricalResults(runData) {
    const host = $('nb-emp-results');
    host.innerHTML = '';
    if (!runData) { host.hidden = true; return; }
    host.hidden = false;
    const card = document.createElement('div');
    const hasCounter = (runData.stdout || '').includes('COUNTEREXAMPLE');
    card.className = 'nb-card ' + (hasCounter ? 'nb-card-err' : 'nb-card-emp');
    const row = document.createElement('div');
    row.className = 'nb-badge-row';
    const tag = document.createElement('span');
    tag.textContent = hasCounter
      ? 'COUNTEREXAMPLE FOUND (EMPIRICAL CHECK)'
      : 'EMPIRICAL CHECK - NOT A FORMAL PROOF';
    const ms = document.createElement('span');
    ms.textContent = `${runData.duration_ms ?? 0} ms`;
    row.append(tag, ms);
    const pre = document.createElement('pre');
    pre.className = 'output-pre';
    pre.textContent = runData.stdout || runData.error || '(no output)';
    card.append(row, pre);
    host.appendChild(card);
  }

  function renderProofResults(chkData) {
    const host = $('nb-proof-results');
    host.innerHTML = '';
    if (!chkData) { host.hidden = true; return; }
    host.hidden = false;
    for (const pr of chkData.proofs || []) {
      const card = document.createElement('div');
      card.className = 'nb-card ' + (pr.ok ? 'nb-card-ok' : 'nb-card-err');
      const row = document.createElement('div');
      row.className = 'nb-badge-row';
      const tag = document.createElement('span');
      const rc = pr.receipt;
      tag.textContent = pr.ok && rc
        ? `DUAL-VERIFIED (C11: ${rc.kernel_c11} | Rust: ${rc.kernel_rust}) - ${pr.name}`
        : `REJECTED - ${pr.name}`;
      const stats = document.createElement('span');
      stats.textContent = rc ? `gas=${rc.step_gas_used} | ${rc.byte_size} B` : `step ${pr.failed_step} failed`;
      row.append(tag, stats);
      card.appendChild(row);

      const ol = document.createElement('ol');
      ol.className = 'nb-step-list';
      for (const st of pr.steps || []) {
        const li = document.createElement('li');
        li.className = st.ok ? 'nb-step-ok' : 'nb-step-fail';
        li.textContent = `${st.ok ? '[PASS]' : '[FAIL]'} ${st.from} = ${st.to}` +
          (st.ok ? `  (${st.tactic})` : `  - ${st.error}`);
        ol.appendChild(li);
      }
      card.appendChild(ol);
      if (pr.wasm_status) {
        const wm = document.createElement('div');
        wm.style.cssText = 'margin-top:0.35rem;font-size:11px;font-weight:700';
        wm.textContent = pr.wasm_status;
        card.appendChild(wm);
      }
      host.appendChild(card);
    }
    if (chkData.generated_mspec || chkData.generated_math) {
      $('nb-emit-out').textContent =
        `=== generated.mspec ===\n${chkData.generated_mspec || ''}\n=== generated.math ===\n${chkData.generated_math || ''}`;
    }
  }

  async function loadNotebook(relPath) {
    nbState.path = relPath;
    const r = await fetch(`/api/notebook?path=${encodeURIComponent(relPath)}`);
    const data = await r.json();
    if (!data.ok) { $('nb-status').textContent = 'Load failed: ' + data.error; return; }
    nbState.cells = splitIntoCells(data.content);
    renderCells();
    nbState.lastCheck = null;
    nbState.lastRun = null;
    renderEmpiricalResults(null);
    renderProofResults(null);
    $('nb-status').textContent = `Loaded ${relPath}`;
  }

  async function runNotebookTests() {
    $('nb-status').textContent = 'Running empirical formulas & hypothesis tests...';
    const r = await fetch('/api/notebook/run', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({ source: joinCells() }),
    });
    const data = await r.json();
    nbState.lastRun = data;
    renderEmpiricalResults(data);
    $('nb-status').textContent = data.ok ? `Empirical tests finished (${data.duration_ms} ms)` : `Error: ${data.error}`;
  }

  async function checkNotebookProofs() {
    $('nb-status').textContent = 'Auto-justifying proof steps & verifying via C11 + Rust...';
    const r = await fetch('/api/notebook/check', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({ source: joinCells() }),
    });
    const data = await r.json();
    nbState.lastCheck = data;
    renderProofResults(data);
    $('nb-status').textContent = data.verdict === 'ACCEPT'
      ? `Formal proofs DUAL-VERIFIED (${data.duration_ms} ms)`
      : `Proof check REJECTED (${data.duration_ms} ms)`;
  }

  async function verifyNotebookWasm() {
    if (!global.MathLangVerifier || !global.MathLangVerifier.wasmReady) {
      $('nb-status').textContent = 'libmathv.wasm is not loaded.';
      return;
    }
    if (!nbState.lastCheck || nbState.lastCheck.verdict !== 'ACCEPT') {
      await checkNotebookProofs();
      if (!nbState.lastCheck || nbState.lastCheck.verdict !== 'ACCEPT') return;
    }
    const b64ToU8 = (b) => Uint8Array.from(atob(b), c => c.charCodeAt(0));
    let exact = 0, total = 0;
    for (const pr of nbState.lastCheck.proofs || []) {
      if (!pr.spec_b64 || !pr.mpb_b64 || !pr.receipt) continue;
      total++;
      const wr = global.MathLangVerifier.verifyBytes(b64ToU8(pr.spec_b64), b64ToU8(pr.mpb_b64));
      const match = wr.verdict === 'ACCEPT' && wr.spec_hash === pr.receipt.spec_hash &&
        wr.theorem_hash === pr.receipt.theorem_hash && wr.proof_hash === pr.receipt.proof_hash &&
        wr.step_gas_used === pr.receipt.step_gas_used;
      if (match) exact++;
      pr.wasm_status = `WASM (Rust no_std, 52 KB): ${wr.verdict} | gas=${wr.step_gas_used} | ${wr.elapsed_ms} ms | C11/Rust/WASM parity=${match ? 'EXACT' : 'MISMATCH'}`;
    }
    renderProofResults(nbState.lastCheck);
    $('nb-status').textContent = `WASM verified ${exact}/${total} notebook proof(s) EXACT`;
  }

  async function exportBundle() {
    $('nb-status').textContent = 'Building self-contained Proof Bundle...';
    const r = await fetch('/api/notebook/bundle', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({ source: joinCells() }),
    });
    const data = await r.json();
    if (!data.ok) { $('nb-status').textContent = 'Bundle failed: ' + data.error; return; }
    const blob = new Blob([JSON.stringify(data, null, 2)], { type: 'application/json;charset=utf-8' });
    const a = document.createElement('a');
    a.href = URL.createObjectURL(blob);
    a.download = ((data.manifest && data.manifest.notebook) || 'notebook') + '_proof_bundle.json';
    a.click();
    setTimeout(() => URL.revokeObjectURL(a.href), 1000);
    $('nb-status').textContent = `Exported Proof Bundle (${Object.keys(data.files || {}).length} files)`;
  }

  async function init(notebooks) {
    const sel = $('nb-select');
    if (!sel) return;
    sel.innerHTML = '';
    for (const nb of notebooks || []) {
      const opt = document.createElement('option');
      opt.value = nb.path;
      opt.textContent = nb.name;
      sel.appendChild(opt);
    }
    sel.addEventListener('change', () => loadNotebook(sel.value));
    $('nb-btn-run').addEventListener('click', runNotebookTests);
    $('nb-btn-check').addEventListener('click', checkNotebookProofs);
    $('nb-btn-wasm').addEventListener('click', verifyNotebookWasm);
    $('nb-btn-bundle').addEventListener('click', exportBundle);
    $('nb-add-define').addEventListener('click', () => { nbState.cells.push({ kind: 'define', text: 'define f(x) = x^2 + 1' }); renderCells(); });
    $('nb-add-compute').addEventListener('click', () => { nbState.cells.push({ kind: 'compute', text: 'compute 2^10 + 1' }); renderCells(); });
    $('nb-add-test').addEventListener('click', () => { nbState.cells.push({ kind: 'test', text: 'test for n in 1..20: n^2 + n >= 2' }); renderCells(); });
    $('nb-add-prove').addEventListener('click', () => { nbState.cells.push({ kind: 'prove', text: 'prove my_check (s: Nat): s^2 + gnomon(s) = (s + 1)^2:\n  = s^2 + (2 * s + 1)\n  = (s + 1)^2' }); renderCells(); });
    $('nb-emit-drawer').addEventListener('toggle', async (e) => {
      if (e.currentTarget.open && !nbState.lastCheck) {
        const r = await fetch('/api/notebook/emit', {
          method: 'POST', headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify({ source: joinCells() }),
        });
        const d = await r.json();
        if (d.ok || d.math) {
          $('nb-emit-out').textContent = `=== generated.mspec ===\n${d.mspec || ''}\n=== generated.math ===\n${d.math || ''}\n=== generated_exec.math ===\n${d.exec_math || ''}`;
        }
      }
    });
    if (notebooks && notebooks.length) {
      await loadNotebook(notebooks[0].path);
    }
  }

  global.MathLangNotebook = { init, loadNotebook };
})(window);
