(function () {
  'use strict';

  const header = document.getElementById('site-header');
  const headerInner = header.querySelector('.header-inner');
  const siteMenu = document.getElementById('site-menu');
  const statusBadge = document.getElementById('wasm-status');
  const themeToggle = document.getElementById('theme-toggle');
  const colorMeta = document.querySelector('meta[name="color-scheme"]');

  const views = {
    verifier: { el: document.getElementById('view-verifier'), h1: document.getElementById('verifier-h1'), title: 'MathLang | Browser WASM Verifier & Playground' },
    playground: { el: document.getElementById('view-playground'), h1: document.getElementById('playground-h1'), title: 'Playground | MathLang' },
    guide: { el: document.getElementById('view-guide'), h1: document.getElementById('guide-h1'), title: 'Guide | MathLang' },
  };

  /* ==================== RESPONSIVE NAVBAR ==================== */
  let lastWideWidth = 0;
  function syncNavLayout() {
    const curW = header.clientWidth;
    const isWide = header.classList.contains('is-wide');
    if (!isWide && curW <= lastWideWidth && lastWideWidth > 0) return;

    const wasOpen = !isWide && siteMenu.matches(':popover-open');
    header.classList.add('is-measuring');
    header.classList.add('is-wide');
    siteMenu.removeAttribute('popover');
    const fits = headerInner.scrollWidth <= headerInner.clientWidth + 1;
    if (fits) {
      lastWideWidth = 0;
    } else {
      header.classList.remove('is-wide');
      siteMenu.setAttribute('popover', 'auto');
      lastWideWidth = curW;
      if (wasOpen && typeof siteMenu.showPopover === 'function') {
        try { siteMenu.showPopover(); } catch {}
      }
    }
    requestAnimationFrame(() => header.classList.remove('is-measuring'));
  }
  const ro = new ResizeObserver(() => syncNavLayout());
  ro.observe(header);
  ro.observe(siteMenu);
  syncNavLayout();

  /* ==================== DARK MODE TOGGLE (SYSTEM-AWARE 2-STATE) ==================== */
  function systemIsDark() {
    return window.matchMedia && window.matchMedia('(prefers-color-scheme: dark)').matches;
  }
  function currentRenderedScheme() {
    const c = colorMeta.content;
    if (c === 'light' || c === 'dark') return c;
    return systemIsDark() ? 'dark' : 'light';
  }
  themeToggle.addEventListener('click', () => {
    const target = currentRenderedScheme() === 'dark' ? 'light' : 'dark';
    const sys = systemIsDark() ? 'dark' : 'light';
    try {
      if (target === sys) {
        localStorage.removeItem('color-scheme');
        colorMeta.content = 'light dark';
      } else {
        localStorage.setItem('color-scheme', target);
        colorMeta.content = target;
      }
    } catch {
      colorMeta.content = target === sys ? 'light dark' : target;
    }
  });
  window.addEventListener('storage', (e) => {
    if (e.key === 'color-scheme') {
      colorMeta.content = (e.newValue === 'light' || e.newValue === 'dark') ? e.newValue : 'light dark';
    }
  });

  /* ==================== HASH VIEW ROUTER ==================== */
  function showView(name, moveFocus) {
    const key = Object.prototype.hasOwnProperty.call(views, name) ? name : 'verifier';
    for (const [k, v] of Object.entries(views)) v.el.hidden = (k !== key);
    document.title = views[key].title;
    document.querySelectorAll('.site-menu a[data-nav]').forEach((a) => {
      if (a.getAttribute('data-nav') === key) a.setAttribute('aria-current', 'page');
      else a.removeAttribute('aria-current');
    });
    if (siteMenu.matches(':popover-open') && typeof siteMenu.hidePopover === 'function') {
      try { siteMenu.hidePopover(); } catch {}
    }
    if (moveFocus) {
      window.scrollTo({ top: 0, behavior: 'auto' });
      views[key].h1.focus();
    }
  }
  document.querySelectorAll('a[data-nav]').forEach((a) => {
    a.addEventListener('click', (e) => {
      const target = a.getAttribute('data-nav');
      if (!target) return;
      e.preventDefault();
      if (location.hash !== '#' + target) location.hash = '#' + target;
      showView(target, true);
    });
  });
  window.addEventListener('hashchange', () => {
    const h = (location.hash || '#verifier').slice(1);
    showView(h, false);
  });

  /* ==================== VERIFIER UI ==================== */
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

  const certTabs = [
    { tab: document.getElementById('cert-tab-file'), panel: document.getElementById('cert-panel-file') },
    { tab: document.getElementById('cert-tab-paste'), panel: document.getElementById('cert-panel-paste') },
  ];
  const pasteMspb = document.getElementById('paste-mspb');
  const pasteMpb = document.getElementById('paste-mpb');
  const btnVerifyPaste = document.getElementById('btn-verify-paste');
  const btnLoadSamplePaste = document.getElementById('btn-load-sample-paste');
  const btnClearPaste = document.getElementById('btn-clear-paste');

  function selectCertTab(idx) {
    certTabs.forEach((p, i) => {
      p.tab.setAttribute('aria-selected', i === idx ? 'true' : 'false');
      p.panel.hidden = i !== idx;
    });
  }
  certTabs.forEach((p, i) => {
    p.tab.addEventListener('click', () => selectCertTab(i));
    p.tab.addEventListener('keydown', (e) => {
      if (e.key === 'ArrowRight' || e.key === 'ArrowLeft') {
        const n = (i + 1) % certTabs.length;
        selectCertTab(n);
        certTabs[n].tab.focus();
      }
    });
  });

  let indexData = null;
  let activeDomain = 'All';
  const verifiedState = new Map();

  function mk(tag, cls, text) {
    const el = document.createElement(tag);
    if (cls) el.className = cls;
    if (text !== undefined) el.textContent = String(text);
    return el;
  }

  function decodeBytes(raw) {
    const s = String(raw || '').trim().replace(/\s+/g, '');
    if (!s) throw new Error('Input is empty');
    if (/^[0-9a-fA-F]+$/.test(s) && s.length % 2 === 0) {
      const out = new Uint8Array(s.length / 2);
      for (let i = 0; i < out.length; i++) out[i] = parseInt(s.slice(i * 2, i * 2 + 2), 16);
      return out;
    }
    const bin = atob(s);
    const out = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
    return out;
  }

  function bytesToBase64(u8) {
    let s = '';
    for (let i = 0; i < u8.length; i++) s += String.fromCharCode(u8[i]);
    return btoa(s);
  }

  function showReceipt(container, title, r, entry) {
    container.hidden = false;
    container.textContent = '';
    const hdr = mk('div', 'receipt-head', '');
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
    container.appendChild(mk('pre', 'receipt-mono', lines.join('\n')));

    if (entry && entry.readable) {
      const rd = entry.readable;
      const det = document.createElement('details');
      det.className = 'readable-details';
      det.open = true;
      const sum = mk('summary', 'readable-summary', 'Human-Readable Proof Walkthrough');
      det.appendChild(sum);
      const body = mk('div', 'readable-body', '');
      body.appendChild(mk('div', 'readable-stmt', rd.statement));
      if (rd.summary) body.appendChild(mk('p', 'readable-desc', rd.summary));
      if (Array.isArray(rd.steps) && rd.steps.length > 0) {
        const list = mk('ol', 'readable-steps', '');
        for (let i = 0; i < rd.steps.length; i++) {
          const st = rd.steps[i];
          const li = mk('li', 'readable-step', '');
          li.appendChild(mk('span', 'readable-idx', (i + 1) + '.'));
          li.appendChild(mk('span', 'readable-expr', st.expr));
          if (st.note) li.appendChild(mk('span', 'readable-note', st.note));
          list.appendChild(li);
        }
        body.appendChild(list);
      }
      body.appendChild(mk('p', 'projection-note', 'Projection note: This readable walkthrough is a presentation view alongside the binary certificate. Frozen libmathv.wasm checks only the canonical MSP1 + MPB1 bytes above.'));
      det.appendChild(body);
      container.appendChild(det);
    }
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
      if (e.readable && e.readable.statement) card.appendChild(mk('div', 'card-stmt', e.readable.statement));
      if (e.description) card.appendChild(mk('div', 'card-meta', e.description));
      card.appendChild(mk('div', 'card-meta', e.domain + ' | ' + e.module));
      card.appendChild(mk('div', 'card-meta mono', e.byte_size.toLocaleString() + ' B | gas ' + e.step_gas_used.toLocaleString() + (e.compression_pct > 0 ? ' | -' + e.compression_pct + '%' : '')));
      const foot = mk('div', 'card-foot');
      const st = verifiedState.get(e.id);
      if (st) {
        foot.appendChild(mk('span', 'badge ' + (st.ok ? 'badge-accept' : 'badge-reject'),
          st.ok ? 'ACCEPT (' + st.receipt.elapsed_ms + ' ms)' : 'REJECT'));
      } else {
        foot.appendChild(mk('span', 'badge badge-neutral', 'Ready'));
      }
      const btn = mk('button', 'btn btn-sm', e.readable ? 'Read & Verify' : 'Verify WASM');
      btn.type = 'button';
      btn.disabled = !window.MathLangWasm.wasmReady;
      btn.addEventListener('click', async () => {
        btn.disabled = true;
        try {
          const out = await verifyEntry(e);
          showReceipt(activeReceipt, e.name, out.receipt, e);
          activeReceipt.scrollIntoView({ behavior: 'smooth', block: 'nearest' });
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

  btnVerifyPaste.addEventListener('click', () => {
    try {
      const sb = decodeBytes(pasteMspb.value);
      const mb = decodeBytes(pasteMpb.value);
      const r = window.MathLangWasm.verifyBytes(sb, mb);
      showReceipt(dropResult, 'pasted certificate', r);
    } catch (err) {
      dropResult.hidden = false;
      dropResult.textContent = 'Decode/verify error: ' + (err && err.message ? err.message : String(err));
    }
  });
  btnLoadSamplePaste.addEventListener('click', async () => {
    if (!indexData) return;
    const gn = indexData.entries.find(e => e.name === 'gnomon_identity') || indexData.entries[0];
    if (!gn) return;
    const [spRes, mpRes] = await Promise.all([fetch('./' + gn.spec_file), fetch('./' + gn.proof_file)]);
    const [sb, mb] = await Promise.all([spRes.arrayBuffer(), mpRes.arrayBuffer()]);
    pasteMspb.value = bytesToBase64(new Uint8Array(sb));
    pasteMpb.value = bytesToBase64(new Uint8Array(mb));
    dropResult.hidden = true;
  });
  btnClearPaste.addEventListener('click', () => {
    pasteMspb.value = '';
    pasteMpb.value = '';
    dropResult.hidden = true;
  });

  btnVerifyAll.addEventListener('click', async () => {
    btnVerifyAll.disabled = true;
    const t0 = performance.now();
    let ok = 0;
    for (const e of indexData.entries) {
      try { const res = await verifyEntry(e); if (res.ok) ok++; } catch {}
    }
    const ms = (performance.now() - t0).toFixed(1);
    batchSummary.textContent = ok + '/' + indexData.entries.length + ' WASM ACCEPT in ' + ms + ' ms';
    btnVerifyAll.disabled = false;
  });

  async function boot() {
    window.MathLangPlayground.init();
    const initialHash = (location.hash || '#verifier').slice(1);
    showView(initialHash, false);
    try {
      const [idxRes] = await Promise.all([fetch('./index.json'), window.MathLangWasm.init('./wasm/libmathv.wasm')]);
      if (!idxRes.ok) throw new Error('Could not load index.json');
      indexData = await idxRes.json();
      statusBadge.className = 'badge badge-accept';
      statusBadge.textContent = Math.round(window.MathLangWasm.wasmBytesLen / 1024) + ' KB WASM Ready';
      if (indexData.summary) {
        document.getElementById('stat-std').textContent = String(indexData.summary.std_theorems);
        const closed = indexData.summary.setmm_closed_proofs || indexData.summary.setmm_theorems;
        document.getElementById('stat-mm').textContent = Number(closed).toLocaleString();
        document.getElementById('stat-cm').textContent = String(indexData.summary.countermodels);
        document.getElementById('stat-wasm').textContent = Math.round(indexData.wasm_bytes / 1024) + ' KB';
      }
      renderFilters();
      renderGallery();
      renderLeaderboard();
      btnVerifyAll.disabled = false;
      btnVerifyPaste.disabled = false;
      btnVerifyAll.textContent = 'Verify All ' + indexData.entries.length + ' Preloaded Proofs';
    } catch (err) {
      statusBadge.className = 'badge badge-reject';
      statusBadge.textContent = 'WASM load failed';
      activeReceipt.hidden = false;
      activeReceipt.textContent = 'WASM load failed: ' + (err && err.message ? err.message : String(err));
    }
  }

  boot();
})();
