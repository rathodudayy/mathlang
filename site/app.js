(function () {
  'use strict';

  const statusBadge = document.getElementById('wasm-status');
  const btnVerifyAll = document.getElementById('btn-verify-all');
  const batchSummary = document.getElementById('batch-summary');
  const filterWrap = document.getElementById('domain-filters');
  const galleryGrid = document.getElementById('gallery-grid');
  const activeReceipt = document.getElementById('active-receipt');
  const lbBody = document.getElementById('leaderboard-body');
  const dropzone = document.getElementById('dropzone');
  const fileInput = document.getElementById('file-input');
  const dropLabel = document.getElementById('drop-label');
  const dropResult = document.getElementById('drop-result');

  let indexData = null;
  let activeDomain = 'All';
  const verifiedState = new Map();

  function mk(tag, cls, text) {
    const el = document.createElement(tag);
    if (cls) el.className = cls;
    if (text !== undefined) el.textContent = String(text);
    return el;
  }

  function showReceipt(container, title, r) {
    container.hidden = false;
    container.textContent = '';
    const hdr = mk('div', '', '');
    const badge = mk('span', 'badge ' + (r.verdict === 'ACCEPT' ? 'badge-accept' : 'badge-reject'),
      r.verdict === 'ACCEPT' ? 'WASM VERIFIED: ACCEPT' : 'WASM REJECT: ' + r.error_name);
    hdr.appendChild(badge);
    hdr.appendChild(mk('strong', '', '  ' + title));
    container.appendChild(hdr);
    const lines = [
      'verdict      : ' + r.verdict + ' (error_code=' + r.error_code + ', error_offset=' + r.error_offset + ')',
      'spec_hash    : ' + r.spec_hash,
      'theorem_hash : ' + r.theorem_hash,
      'proof_hash   : ' + r.proof_hash,
      'direct_axioms: ' + r.axiom_hashes.length + ' | direct_deps: ' + r.dependency_hashes.length,
      'step_gas_used: ' + r.step_gas_used.toLocaleString() + ' | byte_size: ' + r.byte_size.toLocaleString() + ' B | elapsed: ' + r.elapsed_ms + ' ms',
    ];
    container.appendChild(mk('div', '', '\n' + lines.join('\n')));
  }

  async function verifyEntry(entry) {
    const [spRes, mpRes] = await Promise.all([fetch('./' + entry.spec_file), fetch('./' + entry.proof_file)]);
    if (!spRes.ok || !mpRes.ok) throw new Error('Failed to load bundle for ' + entry.name);
    const [spBuf, mpBuf] = await Promise.all([spRes.arrayBuffer(), mpRes.arrayBuffer()]);
    const r = window.MathLangWasm.verifyBytes(new Uint8Array(spBuf), new Uint8Array(mpBuf));
    const ok = r.verdict === 'ACCEPT' && r.theorem_hash === entry.theorem_hash && r.proof_hash === entry.proof_hash;
    verifiedState.set(entry.id, { ok, receipt: r });
    renderGallery();
    renderLeaderboard();
    return { ok, receipt: r };
  }

  function renderFilters() {
    filterWrap.textContent = '';
    const domains = ['All', ...new Set(indexData.entries.map(e => e.domain))];
    for (const d of domains) {
      const b = mk('button', 'btn btn-sm' + (d === activeDomain ? ' btn-active' : ''), d);
      b.type = 'button';
      b.addEventListener('click', () => { activeDomain = d; renderFilters(); renderGallery(); });
      filterWrap.appendChild(b);
    }
  }

  function renderGallery() {
    galleryGrid.textContent = '';
    const rows = activeDomain === 'All' ? indexData.entries : indexData.entries.filter(e => e.domain === activeDomain);
    for (const e of rows) {
      const card = mk('article', 'card');
      card.appendChild(mk('div', 'card-title', e.name));
      card.appendChild(mk('div', 'card-meta', e.domain + ' | ' + e.module));
      card.appendChild(mk('div', 'card-meta mono', e.byte_size.toLocaleString() + ' B | gas ' + e.step_gas_used.toLocaleString() + (e.compression_pct > 0 ? ' | -' + e.compression_pct + '%' : '')));
      const foot = mk('div', 'card-foot');
      const st = verifiedState.get(e.id);
      if (st) {
        foot.appendChild(mk('span', 'badge ' + (st.ok ? 'badge-accept' : 'badge-reject'),
          st.ok ? 'WASM ACCEPT (' + st.receipt.elapsed_ms + ' ms)' : 'REJECT'));
      } else {
        foot.appendChild(mk('span', 'badge badge-neutral', 'Not yet checked'));
      }
      const btn = mk('button', 'btn btn-sm', 'Verify');
      btn.type = 'button';
      btn.disabled = !window.MathLangWasm.wasmReady;
      btn.addEventListener('click', async () => {
        btn.disabled = true;
        try {
          const out = await verifyEntry(e);
          showReceipt(activeReceipt, e.name, out.receipt);
        } catch (err) {
          activeReceipt.hidden = false;
          activeReceipt.textContent = 'Error: ' + (err && err.message ? err.message : String(err));
        } finally {
          btn.disabled = false;
        }
      });
      foot.appendChild(btn);
      card.appendChild(foot);
      galleryGrid.appendChild(card);
    }
  }

  function renderLeaderboard() {
    lbBody.textContent = '';
    const sorted = [...indexData.entries].sort((a, b) => b.compression_pct - a.compression_pct || b.raw_bytes - a.raw_bytes);
    for (const e of sorted) {
      const tr = mk('tr');
      tr.appendChild(mk('th', '', e.name));
      tr.appendChild(mk('td', '', e.domain));
      tr.appendChild(mk('td', 'mono', e.byte_size.toLocaleString() + ' B'));
      tr.appendChild(mk('td', 'mono', e.raw_bytes.toLocaleString() + ' B'));
      tr.appendChild(mk('td', 'mono', e.compression_pct > 0 ? '-' + e.compression_pct + '%' : '0%'));
      tr.appendChild(mk('td', 'mono', e.step_gas_used.toLocaleString()));
      const st = verifiedState.get(e.id);
      const td = mk('td');
      td.appendChild(mk('span', 'badge ' + (st ? (st.ok ? 'badge-accept' : 'badge-reject') : 'badge-neutral'),
        st ? (st.ok ? 'ACCEPT' : 'REJECT') : 'Pending'));
      tr.appendChild(td);
      lbBody.appendChild(tr);
    }
  }

  async function handleFiles(fileList) {
    const files = Array.from(fileList || []);
    const specF = files.find(f => f.name.endsWith('.mspb'));
    const mpbF = files.find(f => f.name.endsWith('.mpb'));
    if (!specF || !mpbF) {
      dropResult.hidden = false;
      dropResult.textContent = 'Please provide both a .mspb spec file and a .mpb proof file.';
      return;
    }
    dropLabel.textContent = 'Selected: ' + specF.name + ' + ' + mpbF.name;
    try {
      const [sb, mb] = await Promise.all([specF.arrayBuffer(), mpbF.arrayBuffer()]);
      const r = window.MathLangWasm.verifyBytes(new Uint8Array(sb), new Uint8Array(mb));
      showReceipt(dropResult, mpbF.name, r);
    } catch (err) {
      dropResult.hidden = false;
      dropResult.textContent = 'Verification error: ' + (err && err.message ? err.message : String(err));
    }
  }

  dropzone.addEventListener('click', () => fileInput.click());
  dropzone.addEventListener('keydown', (e) => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); fileInput.click(); } });
  fileInput.addEventListener('change', () => handleFiles(fileInput.files));
  dropzone.addEventListener('dragover', (e) => { e.preventDefault(); dropzone.classList.add('drag'); });
  dropzone.addEventListener('dragleave', () => dropzone.classList.remove('drag'));
  dropzone.addEventListener('drop', (e) => { e.preventDefault(); dropzone.classList.remove('drag'); handleFiles(e.dataTransfer.files); });

  btnVerifyAll.addEventListener('click', async () => {
    btnVerifyAll.disabled = true;
    const t0 = performance.now();
    let ok = 0;
    for (const e of indexData.entries) {
      try { const res = await verifyEntry(e); if (res.ok) ok++; } catch { /* shown as REJECT */ }
    }
    const ms = (performance.now() - t0).toFixed(1);
    batchSummary.textContent = ok + '/' + indexData.entries.length + ' WASM ACCEPT in ' + ms + ' ms';
    btnVerifyAll.disabled = false;
  });

  async function boot() {
    try {
      const [idxRes] = await Promise.all([fetch('./index.json'), window.MathLangWasm.init('./wasm/libmathv.wasm')]);
      if (!idxRes.ok) throw new Error('Could not load index.json');
      indexData = await idxRes.json();
      statusBadge.className = 'badge badge-accept';
      statusBadge.textContent = 'libmathv.wasm ready (' + Math.round(window.MathLangWasm.wasmBytesLen / 1024) + ' KB, 0 imports)';
      if (indexData.summary) {
        document.getElementById('stat-std').textContent = String(indexData.summary.std_theorems);
        document.getElementById('stat-mm').textContent = Number(indexData.summary.setmm_theorems).toLocaleString();
        document.getElementById('stat-cm').textContent = String(indexData.summary.countermodels);
        document.getElementById('stat-wasm').textContent = Math.round(indexData.wasm_bytes / 1024) + ' KB';
      }
      renderFilters();
      renderGallery();
      renderLeaderboard();
      btnVerifyAll.disabled = false;
    } catch (err) {
      statusBadge.className = 'badge badge-reject';
      statusBadge.textContent = 'WASM load failed: ' + (err && err.message ? err.message : String(err));
    }
  }

  boot();
})();
