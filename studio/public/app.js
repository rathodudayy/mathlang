'use strict';
/**
 * MathLang Studio Client (Phase 5)
 * - Auto-loads virtual keyboard tabs from `math export --studio-schema` (ZERO hardcoded GPS buttons)
 * - Integrates MathLive `<math-field>` when available, with full offline fallback
 * - Deterministic MathJSON -> `/api/from-mathjson` fail-closed bridge
 * - Native MathML Core textbook preview, live VerifyReceipt audit, VM execution, Disasm & Paper Export
 */
(function () {
  const $ = (id) => document.getElementById(id);

  const state = {
    activeSpec: 'std/gps/chamber.mspec',
    activeProof: 'std/gps/chamber.math',
    activeDemo: 'examples/gps_chamber_demo.math',
    activeSlot: 'proof',
    saved: { spec: '', proof: '', demo: '' },
    dirty: { spec: false, proof: false, demo: false },
    schema: null,
    receipts: [],
    selectedReceiptIdx: 0,
    lastExportText: '',
    lastExportExt: 'tex',
    mathField: null,
    usingMathLive: false,
    lastCopyMsg: '',
  };

  // --- Accessible tabs helper (works natively with focusgroup + keyboard fallback) ---
  function wireTablist(tablistEl, panelEls, onSelect) {
    const getTabs = () => Array.from(tablistEl.querySelectorAll('button'));
    const select = (btn, shouldFocus = false) => {
      const tabs = getTabs();
      const idx = tabs.indexOf(btn);
      if (idx < 0) return;
      tabs.forEach((t, i) => {
        const active = i === idx;
        t.setAttribute('aria-selected', String(active));
        t.toggleAttribute('focusgroupstart', active);
        if (panelEls[i]) {
          if (active) panelEls[i].removeAttribute('hidden');
          else panelEls[i].setAttribute('hidden', 'until-found');
        }
      });
      btn.scrollIntoView({ block: 'nearest', inline: 'nearest' });
      if (shouldFocus) btn.focus();
      if (onSelect) onSelect(btn, idx);
    };

    tablistEl.addEventListener('click', (e) => {
      const btn = e.target.closest('button');
      if (btn && tablistEl.contains(btn)) select(btn, false);
    });
    tablistEl.addEventListener('keydown', (e) => {
      if (!['ArrowLeft', 'ArrowRight', 'Home', 'End'].includes(e.key)) return;
      const tabs = getTabs();
      const cur = tabs.indexOf(document.activeElement);
      if (cur < 0) return;
      e.preventDefault();
      let next = cur;
      if (e.key === 'ArrowRight') next = (cur + 1) % tabs.length;
      if (e.key === 'ArrowLeft') next = (cur - 1 + tabs.length) % tabs.length;
      if (e.key === 'Home') next = 0;
      if (e.key === 'End') next = tabs.length - 1;
      select(tabs[next], true);
    });
    panelEls.forEach((panel, i) => {
      panel.addEventListener('beforematch', () => {
        const t = getTabs()[i];
        if (t) select(t, false);
      });
    });
    return { select };
  }

  // --- Copy button handler (CommandEvent + click fallback + VoiceOver dedup) ---
  const copyTimers = new WeakMap();
  function reportCopy(button, ok) {
    const tip = button.nextElementSibling;
    clearTimeout(copyTimers.get(button));
    button.removeAttribute('data-copied');
    button.removeAttribute('data-failed');
    let msg = ok ? 'Copied' : 'Copy failed';
    if (msg === state.lastCopyMsg) msg += '\u00A0';
    state.lastCopyMsg = msg;
    if (tip) tip.textContent = '';
    void button.offsetWidth;
    button.setAttribute(ok ? 'data-copied' : 'data-failed', '');
    if (tip) requestAnimationFrame(() => { tip.textContent = msg; });
    copyTimers.set(button, setTimeout(() => {
      button.removeAttribute('data-copied');
      button.removeAttribute('data-failed');
      if (tip) tip.textContent = '';
    }, 1800));
  }

  function legacyCopy(text) {
    const prev = document.activeElement;
    const ta = Object.assign(document.createElement('textarea'), { value: text });
    ta.setAttribute('readonly', '');
    ta.style.cssText = 'position:fixed;inset-block-start:0;opacity:0';
    document.body.append(ta);
    ta.select();
    try { return document.execCommand('copy'); }
    finally { ta.remove(); prev?.focus({ preventScroll: true }); }
  }

  async function doCopy(button, target) {
    const text = target.matches('input, textarea') ? target.value : (target.dataset.fullHash || target.innerText).trim();
    if (!text) return;
    try {
      await navigator.clipboard.writeText(text);
      reportCopy(button, true);
    } catch {
      reportCopy(button, legacyCopy(text));
    }
  }

  if ('CommandEvent' in window) {
    document.addEventListener('command', (ev) => {
      if (ev.command && ev.command.startsWith('--copy')) doCopy(ev.source, ev.target);
    }, true);
  } else {
    document.addEventListener('click', (ev) => {
      if (ev.defaultPrevented) return;
      const btn = ev.target.closest('button[command^="--copy"]');
      if (!btn) return;
      const tgt = document.getElementById(btn.getAttribute('commandfor'));
      if (tgt) doCopy(btn, tgt);
    });
  }

  // --- Theme toggle (3-state data model, 2-state persistent UI per spec) ---
  function initThemeToggle() {
    const meta = document.querySelector('meta[name="color-scheme"]');
    const mq = window.matchMedia('(prefers-color-scheme: dark)');
    const currentRendered = () => {
      const c = meta.content;
      if (c === 'dark' || c === 'light') return c;
      return mq.matches ? 'dark' : 'light';
    };
    $('theme-toggle').addEventListener('click', () => {
      const sys = mq.matches ? 'dark' : 'light';
      const target = currentRendered() === 'dark' ? 'light' : 'dark';
      try {
        if (target === sys) {
          localStorage.removeItem('color-scheme');
          meta.content = 'light dark';
        } else {
          localStorage.setItem('color-scheme', target);
          meta.content = target;
        }
      } catch {
        meta.content = target === sys ? 'light dark' : target;
      }
    });
    window.addEventListener('storage', (e) => {
      if (e.key === 'color-scheme') {
        meta.content = (e.newValue === 'light' || e.newValue === 'dark') ? e.newValue : 'light dark';
      }
    });
  }

  // --- Lightweight expression -> MathJSON parser (for offline fallback & LaTeX templates) ---
  function latexTemplateToSnippet(tmpl) {
    return tmpl
      .replace(/\\left\[/g, '[').replace(/\\right\]/g, ']')
      .replace(/\\,/g, ' ').replace(/\\;/g, ' ')
      .replace(/\\mathrm\{([^}]+)\}/g, '$1')
      .replace(/\\cdot/g, ' * ')
      .replace(/\\mid/g, ' | ')
      .replace(/\\land/g, ' /\\ ')
      .replace(/\\lor/g, ' \\/ ')
      .replace(/\\leftrightarrow/g, ' <=> ')
      .replace(/\\to/g, ' ==> ')
      .replace(/\\neg/g, '~')
      .replace(/\\forall/g, 'forall')
      .replace(/\\exists/g, 'exists')
      .replace(/\\iota/g, 'the_nat')
      .replace(/\\le/g, '<=')
      .replace(/\\ge/g, '>=')
      .replace(/#@\^\{#\?\}/g, '^')
      .replace(/#@\^\{2\}/g, '^2')
      .replace(/\{#\d+\}/g, 's')
      .replace(/\{([^{}]+)\}/g, '$1')
      .replace(/\s+/g, ' ')
      .trim();
  }

  function parseFormulaToMathJSON(input) {
    const s = input.trim();
    if (!s) return null;
    // Normalize common LaTeX commands emitted by MathLive into plain tokens
    const norm = s
      .replace(/\\left/g, '').replace(/\\right/g, '')
      .replace(/\\mathrm\{([^}]+)\}/g, '$1')
      .replace(/\\cdot/g, '*').replace(/\\times/g, '*')
      .replace(/\\,/g, ' ').replace(/\\;/g, ' ')
      .replace(/\^\{([^}]+)\}/g, '^($1)')
      .replace(/\s+/g, ' ');

    const toks = [];
    let i = 0;
    while (i < norm.length) {
      if (norm[i] === ' ') { i++; continue; }
      const rest = norm.slice(i);
      const two = rest.slice(0, 3);
      if (two === '==>' || two === '<=>') { toks.push({ t: 'op', v: two }); i += 3; continue; }
      const p2 = rest.slice(0, 2);
      if (['/\\', '\\/', '<=', '>='].includes(p2)) { toks.push({ t: 'op', v: p2 }); i += 2; continue; }
      if ('+-*^=(),[]|'.includes(norm[i])) { toks.push({ t: norm[i], v: norm[i] }); i++; continue; }
      const numM = rest.match(/^\d+/);
      if (numM) {
        toks.push({ t: 'num', v: Number(numM[0]) });
        i += numM[0].length;
        // Detect implicit multiplication like `2x` or `2(x)` -> emit InvisibleOperator (fail-closed!)
        if (i < norm.length && (/[A-Za-z_(]/.test(norm[i]))) {
          toks.push({ t: 'inv', v: 'InvisibleOperator' });
        }
        continue;
      }
      const idM = rest.match(/^[A-Za-z_][A-Za-z0-9_]*/);
      if (idM) { toks.push({ t: 'id', v: idM[0] }); i += idM[0].length; continue; }
      toks.push({ t: 'unk', v: norm[i] }); i++;
    }
    let pos = 0;
    const peek = () => toks[pos];
    const eat = () => toks[pos++];

    function parsePrimary() {
      const tk = peek();
      if (!tk) return null;
      if (tk.t === 'num') {
        eat();
        if (peek() && peek().t === 'inv') {
          eat();
          return ['InvisibleOperator', tk.v, parsePrimary()];
        }
        return tk.v;
      }
      if (tk.t === '(') {
        eat();
        const e = parseEq();
        if (peek() && peek().t === ')') eat();
        return e;
      }
      if (tk.t === '[') {
        eat();
        const a = parseEq();
        if (peek() && peek().t === ',') {
          eat();
          const b = parseEq();
          if (peek() && peek().t === ']') eat();
          return ['Interval', a, b];
        }
        if (peek() && peek().t === ']') eat();
        return a;
      }
      if (tk.t === 'id') {
        eat();
        if (peek() && peek().t === '(') {
          eat();
          const args = [];
          if (peek() && peek().t !== ')') {
            for (;;) {
              args.push(parseEq());
              if (peek() && peek().t === ',') { eat(); continue; }
              break;
            }
          }
          if (peek() && peek().t === ')') eat();
          return [tk.v, ...args];
        }
        return tk.v;
      }
      eat();
      return ['UnknownToken', tk.v];
    }
    function parsePow() {
      let l = parsePrimary();
      if (peek() && peek().t === '^') { eat(); return ['Power', l, parsePow()]; }
      return l;
    }
    function parseMul() {
      let l = parsePow();
      while (peek() && peek().t === '*') { eat(); l = ['Multiply', l, parsePow()]; }
      return l;
    }
    function parseAdd() {
      let l = parseMul();
      while (peek() && (peek().t === '+' || peek().t === '-')) {
        const op = eat().t;
        l = [op === '+' ? 'Add' : 'Subtract', l, parseMul()];
      }
      return l;
    }
    function parseEq() {
      let l = parseAdd();
      while (peek() && peek().t === '=') { eat(); l = ['Equal', l, parseAdd()]; }
      return l;
    }
    return parseEq();
  }

  let bridgeTimer = null;
  function getFormulaText() {
    if (state.usingMathLive && state.mathField && typeof state.mathField.getValue === 'function') {
      return state.mathField.getValue('latex');
    }
    return $('formula-fallback').value;
  }

  function insertIntoFormula(kbdItem) {
    if (state.usingMathLive && state.mathField && typeof state.mathField.executeCommand === 'function') {
      state.mathField.executeCommand(['insert', kbdItem.template]);
      state.mathField.focus();
      scheduleBridgeUpdate();
    } else {
      const ta = $('formula-fallback');
      const snippet = latexTemplateToSnippet(kbdItem.template);
      const start = ta.selectionStart ?? ta.value.length;
      const end = ta.selectionEnd ?? ta.value.length;
      ta.value = ta.value.slice(0, start) + snippet + ta.value.slice(end);
      ta.focus();
      scheduleBridgeUpdate();
    }
  }

  function scheduleBridgeUpdate() {
    clearTimeout(bridgeTimer);
    bridgeTimer = setTimeout(updateFormulaBridge, 140);
  }

  async function updateFormulaBridge() {
    const raw = getFormulaText();
    const outEl = $('mathlang-output');
    const mjEl = $('mathjson-preview');
    const mj = parseFormulaToMathJSON(raw);
    if (!mj) {
      mjEl.textContent = 'null';
      outEl.textContent = '-';
      outEl.className = 'bridge-output';
      return;
    }
    mjEl.textContent = JSON.stringify(mj);
    try {
      const res = await fetch('/api/from-mathjson', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ spec: state.activeSpec, mathjson: mj }),
      });
      const data = await res.json();
      if (data.ok) {
        outEl.textContent = data.mathlang;
        outEl.className = 'bridge-output bridge-ok';
      } else {
        outEl.textContent = 'REJECT: ' + (data.error || 'Ambiguous expression');
        outEl.className = 'bridge-output bridge-err';
      }
    } catch (e) {
      outEl.textContent = 'Bridge error: ' + e.message;
      outEl.className = 'bridge-output bridge-err';
    }
  }

  function initMathLiveOrFallback() {
    const badge = $('mathlive-mode');
    if (window.customElements && window.customElements.get('math-field')) {
      const host = $('formula-input-host');
      const mf = document.createElement('math-field');
      mf.value = $('formula-fallback').value;
      mf.setAttribute('aria-label', 'MathLive textbook formula editor');
      mf.addEventListener('input', scheduleBridgeUpdate);
      host.innerHTML = '';
      host.appendChild(mf);
      state.mathField = mf;
      state.usingMathLive = true;
      badge.textContent = 'MathLive active';
    } else {
      badge.textContent = 'Offline formula mode';
    }
    $('formula-fallback').addEventListener('input', scheduleBridgeUpdate);
  }

  // --- Auto-generated keyboard tabs directly from `schema.keyboard` ---
  function renderDynamicKeyboard(schema) {
    const tablist = $('kbd-tabs');
    const panelsHost = $('kbd-panels');
    tablist.innerHTML = '';
    panelsHost.innerHTML = '';

    const groups = new Map();
    for (const item of schema.keyboard || []) {
      const t = item.tab || 'General';
      if (!groups.has(t)) groups.set(t, []);
      groups.get(t).push(item);
    }
    if (groups.size === 0) {
      panelsHost.innerHTML = '<p class="muted">No @kbd metadata in this spec.</p>';
      return;
    }

    const panelEls = [];
    let first = true;
    const entries = Array.from(groups.entries());
    // Prefer showing the domain tab (e.g. GPS) first if present? Keep schema order, click tabs freely.
    entries.forEach(([tabName, items], idx) => {
      const tabBtn = document.createElement('button');
      tabBtn.type = 'button';
      tabBtn.id = `kbd-tab-${idx}`;
      tabBtn.textContent = tabName;
      tabBtn.setAttribute('aria-selected', String(first));
      if (first) tabBtn.setAttribute('focusgroupstart', '');
      tablist.appendChild(tabBtn);

      const panel = document.createElement('div');
      panel.setAttribute('role', 'tabpanel');
      panel.setAttribute('aria-labelledby', tabBtn.id);
      if (!first) panel.setAttribute('hidden', 'until-found');

      const grid = document.createElement('div');
      grid.className = 'kbd-grid-wrap';
      for (const it of items) {
        const keyBtn = document.createElement('button');
        keyBtn.type = 'button';
        keyBtn.className = 'kbd-key';
        keyBtn.textContent = it.label;
        keyBtn.title = `${it.target}: ${it.template}`;
        keyBtn.addEventListener('click', () => insertIntoFormula(it));
        grid.appendChild(keyBtn);
      }
      panel.appendChild(grid);
      panelsHost.appendChild(panel);
      panelEls.push(panel);
      first = false;
    });

    wireTablist(tablist, panelEls);
  }

  // --- Safe Native MathML Core textbook preview ---
  async function loadTextbookPreview(specPath) {
    const host = $('mathml-preview');
    try {
      const r = await fetch(`/api/render?spec=${encodeURIComponent(specPath)}&format=mathml`);
      if (!r.ok) {
        host.textContent = 'Failed to render MathML Core preview.';
        return;
      }
      const html = await r.text();
      const doc = new DOMParser().parseFromString(html, 'text/html');
      const sections = doc.querySelectorAll('section');
      host.innerHTML = '';
      if (sections.length === 0) {
        host.innerHTML = '<p class="muted">No definitions or theorems in this specification.</p>';
        return;
      }
      const ALLOWED = new Set(['STRONG', 'MATH', 'MROW', 'MI', 'MN', 'MO', 'MSUP', 'MSUB', 'MFRAC', 'MSQRT', 'MTABLE', 'MTR', 'MTD', 'MSUBSUP']);
      const cloneSafe = (node) => {
        if (node.nodeType === Node.TEXT_NODE) return document.createTextNode(node.textContent);
        if (node.nodeType !== Node.ELEMENT_NODE) return null;
        const tag = node.tagName.toUpperCase();
        if (!ALLOWED.has(tag)) return null;
        const isMath = tag !== 'STRONG';
        const el = isMath
          ? document.createElementNS('http://www.w3.org/1998/Math/MathML', node.localName)
          : document.createElement(node.localName);
        for (const attr of ['display', 'mathvariant']) {
          if (node.hasAttribute(attr)) el.setAttribute(attr, node.getAttribute(attr));
        }
        for (const ch of node.childNodes) {
          const c = cloneSafe(ch);
          if (c) el.appendChild(c);
        }
        return el;
      };
      for (const sec of sections) {
        const card = document.createElement('div');
        card.className = 'tb-card';
        for (const ch of sec.childNodes) {
          const c = cloneSafe(ch);
          if (c) card.appendChild(c);
        }
        host.appendChild(card);
      }
      if (state.schema) $('mathml-module-label').textContent = state.schema.module;
    } catch (e) {
      host.textContent = 'Preview error: ' + e.message;
    }
  }

  async function loadSchema(specPath) {
    const r = await fetch(`/api/schema?spec=${encodeURIComponent(specPath)}`);
    if (!r.ok) return;
    state.schema = await r.json();
    const hEl = $('top-spec-hash');
    hEl.textContent = state.schema.spec_hash.slice(0, 12) + '…';
    hEl.dataset.fullHash = state.schema.spec_hash;
    renderDynamicKeyboard(state.schema);
    updateFormulaBridge();
  }

  async function loadSlotFile(slot, relPath) {
    const r = await fetch(`/api/file?path=${encodeURIComponent(relPath)}`);
    if (!r.ok) return;
    const data = await r.json();
    const ed = $(`editor-${slot}`);
    ed.value = data.content;
    state.saved[slot] = data.content;
    state.dirty[slot] = false;
    if (slot === 'spec') { state.activeSpec = data.path; $('ed-tab-spec').textContent = data.path.split('/').pop(); }
    if (slot === 'proof') { state.activeProof = data.path; $('ed-tab-proof').textContent = data.path.split('/').pop(); }
    if (slot === 'demo') { state.activeDemo = data.path; $('ed-tab-demo').textContent = data.path.split('/').pop(); }
    syncFooter();
  }

  function syncFooter() {
    const map = { spec: state.activeSpec, proof: state.activeProof, demo: state.activeDemo };
    $('editor-path-label').textContent = map[state.activeSlot] || '-';
    $('dirty-indicator').hidden = !state.dirty[state.activeSlot];
  }

  // --- VerifyReceipt renderer ---
  function makeHashRow(label, fullHex, idPrefix) {
    const dt = document.createElement('dt');
    dt.textContent = label;
    const dd = document.createElement('dd');
    const code = document.createElement('code');
    code.id = idPrefix;
    code.className = 'receipt-hash-val';
    code.textContent = fullHex ? `${fullHex.slice(0, 16)}…${fullHex.slice(-8)}` : '-';
    code.dataset.fullHash = fullHex || '';
    dd.appendChild(code);
    if (fullHex) {
      const wrap = document.createElement('span');
      wrap.className = 'copy';
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'copy-button';
      btn.setAttribute('command', '--copy');
      btn.setAttribute('commandfor', idPrefix);
      btn.setAttribute('aria-label', `Copy ${label}`);
      btn.innerHTML = '<span aria-hidden="true">&#x2398;</span>';
      const tip = document.createElement('span');
      tip.className = 'tip';
      tip.setAttribute('role', 'status');
      wrap.append(btn, tip);
      dd.appendChild(wrap);
    }
    return [dt, dd];
  }

  function renderReceiptAt(idx) {
    const host = $('receipt-container');
    const pillsHost = $('theorem-pills');
    pillsHost.innerHTML = '';
    if (!state.receipts.length) return;
    state.selectedReceiptIdx = Math.max(0, Math.min(idx, state.receipts.length - 1));
    state.receipts.forEach((rc, i) => {
      const p = document.createElement('button');
      p.type = 'button';
      p.className = 'thm-pill';
      p.textContent = rc.theorem_name || `thm_${i}`;
      p.setAttribute('aria-pressed', String(i === state.selectedReceiptIdx));
      p.addEventListener('click', () => renderReceiptAt(i));
      pillsHost.appendChild(p);
    });

    const rc = state.receipts[state.selectedReceiptIdx];
    if (rc.spec_hash) {
      const topH = $('top-spec-hash');
      topH.textContent = rc.spec_hash.slice(0, 12) + '…';
      topH.dataset.fullHash = rc.spec_hash;
    }

    const card = document.createElement('div');
    card.className = 'receipt-card' + (rc.verdict === 'ACCEPT' ? '' : ' reject');

    const banner = document.createElement('div');
    banner.className = 'receipt-banner';
    const vTag = document.createElement('span');
    vTag.className = 'verdict-tag';
    vTag.textContent = `${rc.verdict} · ${rc.theorem_name || ''}`;
    const axBadge = document.createElement('span');
    axBadge.className = 'axiom-badge' + (rc.custom_axiom_count > 0 ? ' warn' : '');
    axBadge.textContent = `${rc.custom_axiom_count ?? 0} custom axioms`;
    banner.append(vTag, axBadge);
    card.appendChild(banner);

    const dl = document.createElement('dl');
    dl.className = 'receipt-grid';
    dl.append(...makeHashRow('spec_hash', rc.spec_hash, 'rc-spec-hash'));
    dl.append(...makeHashRow('theorem_hash', rc.theorem_hash, 'rc-thm-hash'));
    dl.append(...makeHashRow('proof_hash', rc.proof_hash, 'rc-prf-hash'));

    const addScalar = (k, v) => {
      const dt = document.createElement('dt'); dt.textContent = k;
      const dd = document.createElement('dd'); dd.textContent = v;
      dl.append(dt, dd);
    };
    addScalar('kernels', `C11: ${rc.kernel_c11} · Rust: ${rc.kernel_rust}`);
    addScalar('step_gas', String(rc.step_gas_used ?? 0));
    addScalar('byte_size', `${rc.byte_size ?? 0} bytes`);
    addScalar('error', `${rc.error_name || 'MATHV_OK'} (offset ${rc.error_offset ?? 0})`);
    card.appendChild(dl);

    const details = document.createElement('details');
    details.className = 'receipt-audit';
    const sum = document.createElement('summary');
    sum.textContent = `Axiom Audit: ${(rc.direct_axiom_names || []).length} direct · ${(rc.transitive_axiom_names || []).length} transitive (${rc.core_axiom_count ?? 0} std/core)`;
    details.appendChild(sum);
    const addList = (title, items) => {
      const h = document.createElement('div');
      h.style.cssText = 'margin-top:0.4rem;font-size:11px;font-weight:700';
      h.textContent = `${title} (${items.length})`;
      const ul = document.createElement('ul');
      ul.className = 'audit-list';
      if (!items.length) {
        const li = document.createElement('li'); li.textContent = '(none)'; ul.appendChild(li);
      } else {
        for (const it of items) { const li = document.createElement('li'); li.textContent = it; ul.appendChild(li); }
      }
      details.append(h, ul);
    };
    addList('Direct axioms (Layer 0)', rc.direct_axiom_names || []);
    addList('Direct dependencies', rc.direct_dependency_names || []);
    addList('Transitive axioms (Store DAG)', rc.transitive_axiom_names || []);
    card.appendChild(details);

    host.innerHTML = '';
    host.appendChild(card);
  }

  let rightTabsCtrl = null;
  let editorTabsCtrl = null;

  async function runVerify() {
    rightTabsCtrl.select($('rt-tab-receipt'));
    $('receipt-container').innerHTML = '<p class="muted">Verifying via frozen Layer 0 kernel…</p>';
    $('theorem-pills').innerHTML = '';
    const payload = { spec: state.activeSpec, math: state.activeProof };
    if (state.dirty.spec) payload.specSource = $('editor-spec').value;
    if (state.dirty.proof) payload.mathSource = $('editor-proof').value;

    const data = await window.MathLangVerifier.checkProof(payload);
    if (data.verdict === 'ACCEPT' && Array.isArray(data.receipts) && data.receipts.length) {
      state.receipts = data.receipts;
      renderReceiptAt(0);
    } else {
      state.receipts = [];
      const card = document.createElement('div');
      card.className = 'receipt-card reject';
      const banner = document.createElement('div');
      banner.className = 'receipt-banner';
      banner.innerHTML = '<span class="verdict-tag">REJECT</span>';
      const pre = document.createElement('pre');
      pre.className = 'output-pre';
      pre.textContent = data.error || 'Verification failed.';
      card.append(banner, pre);
      $('receipt-container').innerHTML = '';
      $('receipt-container').appendChild(card);
    }
  }

  async function runProgram() {
    rightTabsCtrl.select($('rt-tab-console'));
    $('run-meta').textContent = 'Running on mathvm…';
    $('console-output').textContent = 'Executing…';
    const slot = state.activeSlot === 'proof' && !$('editor-proof').value.includes('fn main') ? 'demo' : state.activeSlot;
    const isDirty = slot === 'demo' ? state.dirty.demo : state.dirty[slot];
    const body = isDirty
      ? { source: $(`editor-${slot}`).value }
      : { path: slot === 'demo' ? state.activeDemo : state.activeProof };

    const r = await fetch('/api/run', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify(body),
    });
    const data = await r.json();
    $('run-meta').textContent = `${data.ok ? 'EXIT 0' : 'EXIT ' + data.exit_code} · ${data.duration_ms} ms`;
    $('console-output').textContent = (data.stdout || '') + (data.stderr ? '\n[stderr]\n' + data.stderr : '');
  }

  async function runDisasm() {
    rightTabsCtrl.select($('rt-tab-disasm'));
    const rc = state.receipts[state.selectedReceiptIdx];
    if (!rc || !rc.proof_hash || !rc.spec_hash) {
      $('disasm-output').textContent = 'Verify a saved proof first so a canonical .mpb exists in the store.';
      return;
    }
    const r = await fetch('/api/disasm', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({ proof_hash: rc.proof_hash, spec_hash: rc.spec_hash }),
    });
    const data = await r.json();
    if (!data.ok) {
      $('disasm-output').textContent = 'Disasm unavailable: ' + (data.error || 'unknown error');
      return;
    }
    $('disasm-meta').textContent = `${rc.theorem_name} · STORE_EXPR=${data.store_expr_count} · LOAD_EXPR=${data.load_expr_count}`;
    $('disasm-output').textContent = data.disasm;
  }

  async function runExport(fmt) {
    rightTabsCtrl.select($('rt-tab-export'));
    const r = await fetch(`/api/render?spec=${encodeURIComponent(state.activeSpec)}&format=${fmt}`);
    const txt = await r.text();
    state.lastExportText = txt;
    state.lastExportExt = fmt === 'latex' ? 'tex' : 'html';
    $('export-output').textContent = txt;
  }

  function downloadExport() {
    if (!state.lastExportText) return;
    const blob = new Blob([state.lastExportText], { type: 'text/plain;charset=utf-8' });
    const a = document.createElement('a');
    a.href = URL.createObjectURL(blob);
    a.download = (state.activeSpec.split('/').pop().replace('.mspec', '') || 'mathlang') + '.' + state.lastExportExt;
    a.click();
    setTimeout(() => URL.revokeObjectURL(a.href), 1000);
  }

  async function boot() {
    initThemeToggle();
    editorTabsCtrl = wireTablist(
      $('editor-tabs'),
      Array.from(document.querySelectorAll('.editor-tabpanel')),
      (btn) => { state.activeSlot = btn.dataset.slot; syncFooter(); }
    );
    rightTabsCtrl = wireTablist(
      $('right-tabs'),
      Array.from(document.querySelectorAll('.right-tabpanel'))
    );

    ['spec', 'proof', 'demo'].forEach((slot) => {
      const ed = $(`editor-${slot}`);
      ed.addEventListener('input', () => {
        state.dirty[slot] = ed.value !== state.saved[slot];
        syncFooter();
      });
      ed.addEventListener('keydown', (e) => {
        if ((e.ctrlKey || e.metaKey) && e.key === 'Enter') { e.preventDefault(); runVerify(); }
      });
    });

    $('btn-verify').addEventListener('click', runVerify);
    $('btn-run').addEventListener('click', runProgram);
    $('btn-disasm').addEventListener('click', runDisasm);
    $('btn-export-paper').addEventListener('click', () => runExport('latex'));
    $('btn-exp-latex').addEventListener('click', () => runExport('latex'));
    $('btn-exp-mathml').addEventListener('click', () => runExport('mathml'));
    $('btn-exp-download').addEventListener('click', downloadExport);
    $('btn-toggle-kbd').addEventListener('click', (e) => {
      const k = $('dynamic-kbd');
      const show = k.hasAttribute('hidden');
      k.toggleAttribute('hidden', !show);
      e.currentTarget.setAttribute('aria-expanded', String(show));
    });
    $('btn-insert-formula').addEventListener('click', () => {
      const expr = $('mathlang-output').textContent.trim();
      if (!expr || expr.startsWith('REJECT:') || expr === '-') return;
      const ed = $(`editor-${state.activeSlot}`);
      const s = ed.selectionStart ?? ed.value.length;
      const e = ed.selectionEnd ?? ed.value.length;
      ed.value = ed.value.slice(0, s) + expr + ed.value.slice(e);
      state.dirty[state.activeSlot] = ed.value !== state.saved[state.activeSlot];
      syncFooter();
      ed.focus();
    });
    $('btn-reset-file').addEventListener('click', async () => {
      const map = { spec: state.activeSpec, proof: state.activeProof, demo: state.activeDemo };
      await loadSlotFile(state.activeSlot, map[state.activeSlot]);
    });

    const stRes = await fetch('/api/status');
    const status = await stRes.json();
    await window.MathLangVerifier.init(status);
    const ab = $('adapter-badge');
    ab.textContent = window.MathLangVerifier.statusLabel;
    if (window.MathLangVerifier.wasmReady) ab.classList.add('pill-wasm');

    // Populate dynamic sidebar module explorer (zero hardcoded file list)
    const tree = $('module-tree');
    tree.innerHTML = '';
    const groups = new Map();
    for (const m of status.modules || []) {
      if (!groups.has(m.category)) groups.set(m.category, []);
      groups.get(m.category).push(m);
    }
    $('module-count').textContent = `${(status.modules || []).length} files`;

    const setActiveNav = (relPath) => {
      tree.querySelectorAll('.nav-item').forEach((b) => {
        b.setAttribute('aria-current', String(b.dataset.path === relPath));
      });
    };

    const openWorkspaceItem = async (m) => {
      if (m.kind === 'spec') {
        await loadSlotFile('spec', m.path);
        const siblingMath = m.path.replace(/\.mspec$/, '.math');
        if ((status.modules || []).some(x => x.path === siblingMath)) {
          await loadSlotFile('proof', siblingMath);
        }
        await loadSchema(m.path);
        await loadTextbookPreview(m.path);
        editorTabsCtrl.select($('ed-tab-spec'));
      } else if (m.kind === 'notebook') {
        if (window.MathLangNotebook) await window.MathLangNotebook.loadNotebook(m.path);
        editorTabsCtrl.select($('ed-tab-notebook'));
      } else if (m.category === 'Examples') {
        await loadSlotFile('demo', m.path);
        editorTabsCtrl.select($('ed-tab-demo'));
      } else {
        await loadSlotFile('proof', m.path);
        const siblingSpec = m.path.replace(/\.math$/, '.mspec');
        if ((status.modules || []).some(x => x.path === siblingSpec)) {
          await loadSlotFile('spec', siblingSpec);
          await loadSchema(siblingSpec);
          await loadTextbookPreview(siblingSpec);
        }
        editorTabsCtrl.select($('ed-tab-proof'));
      }
      setActiveNav(m.path);
    };

    for (const [cat, items] of groups.entries()) {
      const sec = document.createElement('div');
      sec.className = 'nav-group';
      const title = document.createElement('div');
      title.className = 'nav-group-title';
      title.textContent = cat;
      sec.appendChild(title);
      for (const m of items) {
        const btn = document.createElement('button');
        btn.type = 'button';
        btn.className = 'nav-item';
        btn.dataset.path = m.path;
        const nameSpan = document.createElement('span');
        nameSpan.textContent = m.name.replace(/\.(mspec|math|mnb)$/, '');
        const kindSpan = document.createElement('span');
        kindSpan.className = 'nav-kind';
        kindSpan.textContent = m.kind;
        btn.append(nameSpan, kindSpan);
        btn.addEventListener('click', () => openWorkspaceItem(m));
        sec.appendChild(btn);
      }
      tree.appendChild(sec);
    }

    const wasmBtn = $('btn-verify-wasm');
    if (window.MathLangVerifier.wasmReady) {
      wasmBtn.disabled = false;
      wasmBtn.addEventListener('click', async () => {
        rightTabsCtrl.select($('rt-tab-receipt'));
        const banner = $('wasm-result');
        const rc = state.receipts[state.selectedReceiptIdx];
        if (!rc || !rc.spec_hash || !rc.proof_hash) {
          banner.hidden = false;
          banner.className = 'wasm-banner err';
          banner.textContent = 'Verify a saved proof first so its .mspb/.mpb bundle is in the store.';
          return;
        }
        try {
          const wr = await window.MathLangVerifier.verifyInBrowser(rc.spec_hash, rc.proof_hash);
          const parity = wr.verdict === rc.verdict && wr.spec_hash === rc.spec_hash &&
            wr.theorem_hash === rc.theorem_hash && wr.proof_hash === rc.proof_hash &&
            wr.step_gas_used === rc.step_gas_used && wr.byte_size === rc.byte_size;
          banner.hidden = false;
          banner.className = 'wasm-banner' + (wr.verdict === 'ACCEPT' && parity ? '' : ' err');
          banner.textContent = `WASM (Rust no_std): ${wr.verdict} · gas=${wr.step_gas_used} · ${wr.byte_size} bytes · ${wr.elapsed_ms} ms · C11/Rust/WASM parity=${parity ? 'EXACT' : 'MISMATCH'}`;
        } catch (e) {
          banner.hidden = false;
          banner.className = 'wasm-banner err';
          banner.textContent = 'WASM verify error: ' + e.message;
        }
      });
    }

    if (window.MathLangNotebook) {
      await window.MathLangNotebook.init(status.notebooks || []);
    }
    setActiveNav(state.activeSpec);

    await Promise.all([
      loadSlotFile('spec', state.activeSpec),
      loadSlotFile('proof', state.activeProof),
      loadSlotFile('demo', state.activeDemo),
    ]);
    await loadSchema(state.activeSpec);
    await loadTextbookPreview(state.activeSpec);
    initMathLiveOrFallback();
    await runVerify();
  }

  document.addEventListener('DOMContentLoaded', boot);
})();
