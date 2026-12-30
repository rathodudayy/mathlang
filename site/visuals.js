/* Receipt-Backed Interactive SVG Visual Proofs (Vanilla SVG + JS + libmathv.wasm) */
(function () {
  'use strict';

  const SVG_NS = 'http://www.w3.org/2000/svg';

  function el(tag, attrs, text) {
    const n = document.createElement(tag);
    if (attrs) {
      for (const [k, v] of Object.entries(attrs)) {
        if (k === 'className') n.className = v;
        else n.setAttribute(k, String(v));
      }
    }
    if (text !== undefined) n.textContent = text;
    return n;
  }

  function svgEl(tag, attrs, text) {
    const n = document.createElementNS(SVG_NS, tag);
    if (attrs) {
      for (const [k, v] of Object.entries(attrs)) n.setAttribute(k, String(v));
    }
    if (text !== undefined) n.textContent = text;
    return n;
  }

  function findEntry(indexData, id) {
    return (indexData.entries || []).find(e => e.id === id) || null;
  }

  async function verifyFrame(indexData, frame, tamperMode) {
    const entry = findEntry(indexData, frame.bundleId);
    if (!entry) throw new Error('Bundle not found in index.json: ' + frame.bundleId);
    const [spRes, mpRes] = await Promise.all([
      fetch('./' + entry.spec_file),
      fetch('./' + entry.proof_file),
    ]);
    if (!spRes.ok || !mpRes.ok) throw new Error('HTTP error loading ' + frame.bundleId);
    const spBytes = new Uint8Array(await spRes.arrayBuffer());
    const mpBytes = new Uint8Array(await mpRes.arrayBuffer());
    if (tamperMode && mpBytes.length > 80) {
      const idx = Math.floor(mpBytes.length / 2);
      mpBytes[idx] ^= 0x01;
    }
    const r = window.MathLangWasm.verifyBytes(spBytes, mpBytes);
    const trust = window.MathLangTrust
      ? window.MathLangTrust.classify(r.axiom_hashes, entry)
      : { label: 'VERIFIED', cls: 'badge-neutral' };
    const hashMatch = r.theorem_hash === entry.theorem_hash;
    const ok = r.verdict === 'ACCEPT' && hashMatch;
    return {
      ok,
      tampered: !!tamperMode,
      entry,
      receipt: r,
      trust,
      hashMatch,
    };
  }

  function renderReceiptBar(box, card, frame, res) {
    box.textContent = '';
    card.classList.remove('vis-verified', 'vis-tampered');

    const top = el('div', { className: 'vis-receipt-top' });
    if (!res) {
      top.appendChild(el('span', { className: 'badge badge-neutral' }, 'UNVERIFIED (click Verify)'));
      box.appendChild(top);
      return;
    }

    if (res.ok) {
      card.classList.add('vis-verified');
      top.appendChild(el('span', { className: 'badge badge-accept' }, 'VERIFIED'));
    } else {
      card.classList.add('vis-tampered');
      top.appendChild(el('span', { className: 'badge badge-reject' },
        res.tampered ? 'TAMPER DETECTED (' + res.receipt.error_name + ')' : 'REJECT (' + res.receipt.error_name + ')'));
    }
    top.appendChild(el('span', { className: 'badge ' + res.trust.cls }, res.trust.label));
    top.appendChild(el('span', { className: 'vis-receipt-meta' },
      'thm=' + res.receipt.theorem_hash.slice(0, 12) + ' | ' +
      res.receipt.byte_size.toLocaleString() + ' B | ' +
      res.receipt.elapsed_ms + ' ms'));
    box.appendChild(top);

    const lines = el('div', { className: 'vis-receipt-lines' });
    lines.appendChild(el('div', null, 'Proved by WASM: ' + frame.provedStatement));
    lines.appendChild(el('div', { className: 'muted' }, 'Rendered by JS: ' + frame.drawnNote));
    if (frame.scopeNote) {
      lines.appendChild(el('div', { className: 'muted' }, 'Scope: ' + frame.scopeNote));
    }
    box.appendChild(lines);
  }

  function attachFrameControls(card, indexData, frame, receiptBox, stateObj) {
    const head = el('div', { className: 'vis-head' });
    head.appendChild(el('h2', null, frame.title));

    const btns = el('div', { className: 'actions' });
    const verifyBtn = el('button', { type: 'button', className: 'btn btn-primary btn-sm' }, 'Verify WASM');
    const tamperBtn = el('button', { type: 'button', className: 'btn btn-sm' }, 'Tamper 1 byte');
    const restoreBtn = el('button', { type: 'button', className: 'btn btn-sm', hidden: 'true' }, 'Restore');

    async function run(tamper) {
      verifyBtn.disabled = true;
      tamperBtn.disabled = true;
      try {
        const res = await verifyFrame(indexData, frame, tamper);
        stateObj.lastReceipt = res;
        renderReceiptBar(receiptBox, card, frame, res);
        tamperBtn.hidden = !!tamper;
        restoreBtn.hidden = !tamper;
        return res;
      } catch (err) {
        receiptBox.textContent = 'Error: ' + (err && err.message ? err.message : String(err));
        return null;
      } finally {
        verifyBtn.disabled = false;
        tamperBtn.disabled = false;
      }
    }

    verifyBtn.addEventListener('click', () => run(false));
    tamperBtn.addEventListener('click', () => run(true));
    restoreBtn.addEventListener('click', () => run(false));

    btns.appendChild(verifyBtn);
    btns.appendChild(tamperBtn);
    btns.appendChild(restoreBtn);
    head.appendChild(btns);
    return { head, run };
  }

  // ==================== 1. GNOMON SQUARE ====================
  function buildGnomonFrame(indexData) {
    const frame = {
      frameId: 'gnomon_square',
      title: '1. Gnomon Square: s^2 + (2s + 1) = (s + 1)^2',
      bundleId: 'gps_gnomon_identity',
      provedStatement: 'forall s: Nat, s^2 + gnomon(s) = (s + 1)^2 (Universal Peano identity)',
      drawnNote: 'Interactive (s+1) x (s+1) SVG grid for s in 1..8',
      scopeNote: '',
    };

    const card = el('article', { className: 'vis-card', id: 'vis-gnomon' });
    const receiptBox = el('div', { className: 'vis-receipt' });
    const state = { s: 4, step: 3 };
    const { head, run } = attachFrameControls(card, indexData, frame, receiptBox, state);
    card.appendChild(head);

    const controls = el('div', { className: 'vis-controls' });
    const sLabel = el('label', { className: 'field-label-inline', for: 'vis-gnomon-s' }, 's = 4');
    const slider = el('input', { id: 'vis-gnomon-s', type: 'range', min: '1', max: '8', value: '4' });
    controls.appendChild(sLabel);
    controls.appendChild(slider);

    const stepLabels = ['Base s^2', 'Add 2s', 'Add 1 corner', 'Snap to (s+1)^2'];
    const stepBtns = stepLabels.map((lbl, idx) => {
      const b = el('button', { type: 'button', className: 'btn btn-sm' + (idx === 3 ? ' btn-active' : '') }, lbl);
      b.addEventListener('click', () => {
        state.step = idx;
        stepBtns.forEach((x, j) => x.classList.toggle('btn-active', j === idx));
        draw();
      });
      controls.appendChild(b);
      return b;
    });
    card.appendChild(controls);

    const stage = el('div', { className: 'vis-stage' });
    const svgWrap = el('div', { className: 'vis-svg-wrap' });
    const svg = svgEl('svg', { viewBox: '0 0 280 280', width: '280', height: '280', role: 'img', 'aria-label': 'Gnomon square decomposition grid' });
    svgWrap.appendChild(svg);

    const info = el('div', { className: 'vis-info' });
    const eqBox = el('div', { className: 'vis-eq-box' });
    const desc = el('p', { className: 'muted small' });
    info.appendChild(eqBox);
    info.appendChild(desc);

    stage.appendChild(svgWrap);
    stage.appendChild(info);
    card.appendChild(stage);
    card.appendChild(receiptBox);
    renderReceiptBar(receiptBox, card, frame, null);

    function draw() {
      const s = state.s;
      const n = s + 1;
      sLabel.textContent = 's = ' + s;
      svg.textContent = '';
      const pad = 16;
      const cell = Math.floor((280 - 2 * pad) / n);
      for (let r = 0; r < n; r++) {
        for (let c = 0; c < n; c++) {
          const inBase = r < s && c < s;
          const isCorner = r === s && c === s;
          const isBar = !inBase && !isCorner;
          let fill = 'transparent';
          let stroke = 'var(--border)';
          let opacity = '0.25';
          if (inBase) {
            fill = '#4f46e5'; opacity = '0.78';
          } else if (isBar && state.step >= 1) {
            fill = state.step === 3 ? '#4f46e5' : '#059669';
            opacity = state.step === 3 ? '0.82' : '0.78';
          } else if (isCorner && state.step >= 2) {
            fill = state.step === 3 ? '#4f46e5' : '#d97706';
            opacity = state.step === 3 ? '0.85' : '0.9';
          }
          svg.appendChild(svgEl('rect', {
            x: pad + c * cell,
            y: pad + r * cell,
            width: cell - 2,
            height: cell - 2,
            rx: 4,
            fill,
            'fill-opacity': opacity,
            stroke,
            'stroke-width': 1,
          }));
        }
      }
      const s2 = s * s;
      const n2 = n * n;
      if (state.step === 0) {
        eqBox.textContent = s + '^2 = ' + s2 + ' cells';
        desc.textContent = 'Step 1: Start with the s x s base square (' + s2 + ' cells).';
      } else if (state.step === 1) {
        eqBox.textContent = s + '^2 + 2*' + s + ' = ' + s2 + ' + ' + (2 * s) + ' = ' + (s2 + 2 * s);
        desc.textContent = 'Step 2: Attach the right bar (s = ' + s + ') and bottom bar (s = ' + s + '), adding 2s = ' + (2 * s) + ' cells.';
      } else if (state.step === 2) {
        eqBox.textContent = s + '^2 + (2*' + s + ' + 1) = ' + s2 + ' + ' + (2 * s + 1) + ' = ' + n2;
        desc.textContent = 'Step 3: Fill the single corner cell (+1) to complete the L-shaped gnomon (2s + 1 = ' + (2 * s + 1) + ').';
      } else {
        eqBox.textContent = s + '^2 + (2*' + s + ' + 1) = (' + s + ' + 1)^2 = ' + n2;
        desc.textContent = 'Step 4: The combined region snaps into the exact (' + s + ' + 1) x (' + s + ' + 1) square (' + n2 + ' cells).';
      }
    }

    slider.addEventListener('input', () => { state.s = Number(slider.value); draw(); });
    draw();
    return { card, frame, run };
  }

  // ==================== 2. BINARY CARRY-TREE ====================
  function buildBinaryTreeFrame(indexData) {
    const frame = {
      frameId: 'binary_carry_tree',
      title: '2. Binary Carry-Tree: 12,345 * 67,890 = 838,102,050',
      bundleId: 'canonical_binary_peano_bin_big_mul',
      provedStatement: '12345 * 67890 = 838102050 (Canonical Peano binary arithmetic, 0 new axioms)',
      drawnNote: 'JS-stepped reduction trace using WASM-verified std/core/nat_bin rewrite lemmas + WASM-verified final product',
      scopeNote: 'Each rule chip live-verifies its own canonical .mpb lemma in libmathv.wasm.',
    };

    const card = el('article', { className: 'vis-card', id: 'vis-binary' });
    const receiptBox = el('div', { className: 'vis-receipt' });
    const state = { activeRule: 'canonical_binary_peano_mul_bit0_r' };
    const { head, run } = attachFrameControls(card, indexData, frame, receiptBox, state);
    card.appendChild(head);

    const stage = el('div', { className: 'vis-stage' });
    const treeWrap = el('div', { className: 'vis-tree' });
    const traceSteps = [
      { label: '12345_2 = 11000000111001, 67890_2 = 10000100100110010', rule: 'canonical_binary_peano_bin_big_mul', note: 'Binary encoding (bit0/bit1)' },
      { label: 'a * bit0(b) -> bit0(a * b)   [67890 is even]', rule: 'canonical_binary_peano_mul_bit0_r', note: 'Shift right factor by 1 bit' },
      { label: 'bit1(x) * b -> b + bit0(x * b)', rule: 'canonical_binary_peano_mul_bit1_l', note: 'Odd-left shift-and-add' },
      { label: 'bit1(x) * bit1(y) -> bit1((x + y) + bit0(x * y))', rule: 'canonical_binary_peano_mul_bit1_bit1', note: 'Double-odd recursive step' },
      { label: 'bit0(x) + bit1(y) -> bit1(x + y)', rule: 'canonical_binary_peano_add_bit0_bit1', note: 'Carry-free bit addition' },
      { label: 'bit1(x) + bit1(y) -> bit0(succ(x + y))', rule: 'canonical_binary_peano_add_bit1_bit1', note: 'Carry generation' },
      { label: 'succ(bit1(x) + bit1(y)) -> bit1(succ(x + y))', rule: 'canonical_binary_peano_succ_add_bit1_bit1', note: 'Carry propagation' },
    ];

    const ruleStatus = el('div', { className: 'vis-eq-box' }, 'Click any reduction step or rule chip to verify that exact rewrite lemma in WASM.');

    const rowEls = traceSteps.map((st, idx) => {
      const rEl = el('div', { className: 'vis-tree-row' + (idx === 0 ? ' active' : '') });
      rEl.appendChild(el('div', null, st.label));
      rEl.appendChild(el('div', { className: 'muted' }, st.note));
      rEl.addEventListener('click', async () => {
        rowEls.forEach(x => x.classList.remove('active'));
        rEl.classList.add('active');
        const subFrame = {
          frameId: 'rule_' + st.rule,
          title: st.note,
          bundleId: st.rule,
          provedStatement: st.label,
          drawnNote: 'Trace step highlighted by JS; lemma verified by WASM',
          scopeNote: frame.scopeNote,
        };
        const res = await verifyFrame(indexData, subFrame, false);
        ruleStatus.textContent = (res.ok ? 'WASM ACCEPT: ' : 'REJECT: ') + st.label +
          ' | thm=' + res.receipt.theorem_hash.slice(0, 12) + ' | ' + res.receipt.byte_size + ' B | ' + res.receipt.elapsed_ms + ' ms';
      });
      treeWrap.appendChild(rEl);
      return rEl;
    });

    const info = el('div', { className: 'vis-info' });
    const svgWrap = el('div', { className: 'vis-svg-wrap' });
    const svg = svgEl('svg', { viewBox: '0 0 320 150', width: '320', height: '150', role: 'img', 'aria-label': 'Binary multiplication carry tree diagram' });
    const nodes = [
      { x: 160, y: 24, w: 184, t: '12345 * 67890 (O((log N)^2))' },
      { x: 85, y: 74, w: 130, t: 'bit0(x * y)' },
      { x: 235, y: 74, w: 130, t: 'x + y (carry)' },
      { x: 160, y: 124, w: 164, t: '= 838102050 (29-bit)' },
    ];
    [[0, 1], [0, 2], [1, 3], [2, 3]].forEach(([a, b]) => {
      svg.appendChild(svgEl('line', { x1: nodes[a].x, y1: nodes[a].y + 12, x2: nodes[b].x, y2: nodes[b].y - 12, stroke: 'var(--border)', 'stroke-width': 2 }));
    });
    nodes.forEach((nd) => {
      svg.appendChild(svgEl('rect', { x: nd.x - nd.w / 2, y: nd.y - 14, width: nd.w, height: 28, rx: 7, fill: 'var(--surface)', stroke: 'var(--brand)', 'stroke-width': 1.4 }));
      svg.appendChild(svgEl('text', { x: nd.x, y: nd.y + 4, 'text-anchor': 'middle', fill: 'var(--text)', 'font-size': 10, 'font-family': 'monospace' }, nd.t));
    });
    svgWrap.appendChild(svg);

    const finalBtn = el('button', { type: 'button', className: 'btn btn-primary btn-sm' }, 'Verify Final Product (12345 * 67890)');
    finalBtn.addEventListener('click', () => run(false));

    info.appendChild(svgWrap);
    info.appendChild(ruleStatus);
    info.appendChild(finalBtn);

    stage.appendChild(treeWrap);
    stage.appendChild(info);
    card.appendChild(stage);
    card.appendChild(receiptBox);
    renderReceiptBar(receiptBox, card, frame, null);
    return { card, frame, run };
  }

  // ==================== 3. BROCARD-RAMANUJAN MOD-11 WHEEL ====================
  function buildResidueWheelFrame(indexData) {
    const frame = {
      frameId: 'brocard_mod11_wheel',
      title: '3. Brocard-Ramanujan Mod-11 Residue Wheel: (11k + r)^2 + 1',
      bundleId: 'brocard-ramanujan_2026_z11_neg1_nsq_4',
      provedStatement: '(11k + r)^2 + 1 = 11Q + rem across all residues r = 0..10 (hit set {1, 2, 4, 5, 6, 10}, 0 never hit)',
      drawnNote: 'Circular mod-11 clock SVG showing r -> (r^2 + 1) mod 11',
      scopeNote: 'The finite Z-arithmetic bridge (Euclidean division and 0 < rem < 11 => 11 does not divide rem) sits outside the ring spec.',
    };

    const card = el('article', { className: 'vis-card', id: 'vis-wheel' });
    const receiptBox = el('div', { className: 'vis-receipt' });
    const state = { selectedR: 4, showN8: false };
    const { head, run } = attachFrameControls(card, indexData, frame, receiptBox, state);
    card.appendChild(head);

    const controls = el('div', { className: 'vis-controls' });
    const n8Btn = el('button', { type: 'button', className: 'btn btn-sm' }, 'Highlight 8! + 1 + 4^2 = 11 * 3667');
    controls.appendChild(n8Btn);
    card.appendChild(controls);

    const stage = el('div', { className: 'vis-stage' });
    const svgWrap = el('div', { className: 'vis-svg-wrap' });
    const svg = svgEl('svg', { viewBox: '0 0 300 300', width: '300', height: '300', role: 'img', 'aria-label': 'Mod 11 quadratic residue wheel' });
    svgWrap.appendChild(svg);

    const info = el('div', { className: 'vis-info' });
    const eqBox = el('div', { className: 'vis-eq-box' });
    const chips = el('div', { className: 'vis-chip-row' });
    info.appendChild(eqBox);
    info.appendChild(chips);

    const P = 11;
    const hitSet = new Set([1, 2, 4, 5, 6, 10]);

    function bundleForR(r) {
      return r <= 5 ? 'brocard-ramanujan_2026_z11_neg1_nsq_' + r : 'visual_proofs_z11_neg1_nsq_' + r;
    }

    async function selectSpoke(r) {
      state.selectedR = r;
      state.showN8 = false;
      frame.bundleId = bundleForR(r);
      const rem = (r * r + 1) % P;
      eqBox.textContent = 'r = ' + r + ': (11k + ' + r + ')^2 + 1 = 11*Q + ' + rem + '  (rem = ' + rem + ' != 0)';
      drawWheel();
      await run(false);
    }

    n8Btn.addEventListener('click', async () => {
      state.showN8 = true;
      frame.bundleId = 'brocard-ramanujan_2026_brocard_mod_n8_p11';
      eqBox.textContent = '8! + 1 + 4^2 = 11 * 3667  (since 8! + 1 = -4^2 mod 11, 8! + 1 cannot be a square)';
      drawWheel();
      await run(false);
    });

    for (let r = 0; r < P; r++) {
      const b = el('button', { type: 'button', className: 'btn btn-sm' }, 'r=' + r);
      b.addEventListener('click', () => selectSpoke(r));
      chips.appendChild(b);
    }

    function drawWheel() {
      svg.textContent = '';
      const cx = 150, cy = 150, rad = 112;
      const pts = [];
      for (let i = 0; i < P; i++) {
        const ang = (-Math.PI / 2) + (2 * Math.PI * i) / P;
        pts.push({ x: cx + rad * Math.cos(ang), y: cy + rad * Math.sin(ang) });
      }
      // Draw arcs r -> (r^2 + 1) mod 11
      for (let r = 0; r < P; r++) {
        const rem = (r * r + 1) % P;
        const active = r === state.selectedR;
        svg.appendChild(svgEl('line', {
          x1: pts[r].x, y1: pts[r].y, x2: pts[rem].x, y2: pts[rem].y,
          stroke: active ? '#059669' : 'var(--border)',
          'stroke-width': active ? 2.8 : 1.2,
          'stroke-opacity': active ? 1 : 0.45,
        }));
      }
      // Draw nodes 0..10
      for (let i = 0; i < P; i++) {
        const isZero = i === 0;
        const isHit = hitSet.has(i);
        const isSel = i === state.selectedR;
        svg.appendChild(svgEl('circle', {
          cx: pts[i].x, cy: pts[i].y, r: isSel ? 17 : 14,
          fill: isZero ? 'var(--reject-bg)' : (isHit ? 'var(--accept-bg)' : 'var(--surface-2)'),
          stroke: isZero ? 'var(--reject-fg)' : (isSel ? 'var(--brand)' : (isHit ? 'var(--accept-fg)' : 'var(--border)')),
          'stroke-width': isSel ? 2.5 : 1.5,
          'stroke-dasharray': isZero ? '3 2' : 'none',
        }));
        svg.appendChild(svgEl('text', {
          x: pts[i].x, y: pts[i].y + 4,
          'text-anchor': 'middle',
          fill: isZero ? 'var(--reject-fg)' : 'var(--text)',
          'font-size': 11,
          'font-weight': 700,
          'font-family': 'monospace',
        }, String(i)));
      }
      svg.appendChild(svgEl('text', { x: cx, y: cy - 4, 'text-anchor': 'middle', fill: 'var(--muted)', 'font-size': 10 }, '0 = no hit'));
      svg.appendChild(svgEl('text', { x: cx, y: cy + 10, 'text-anchor': 'middle', fill: 'var(--text)', 'font-size': 10, 'font-family': 'monospace' }, 'hits: {1,2,4,5,6,10}'));
    }

    eqBox.textContent = 'r = 4: (11k + 4)^2 + 1 = 11*(11k^2 + 8k + 1) + 6  (rem = 6 != 0)';
    drawWheel();
    stage.appendChild(svgWrap);
    stage.appendChild(info);
    card.appendChild(stage);
    card.appendChild(receiptBox);
    renderReceiptBar(receiptBox, card, frame, null);
    return { card, frame, run };
  }

  // ==================== 4. 2x2 DETERMINANT SHEAR ====================
  function buildDetShearFrame(indexData) {
    const frame = {
      frameId: 'det2_shear',
      title: '4. 2x2 Determinant Shear Invariance',
      bundleId: 'visual_proofs_det2_shear',
      provedStatement: 'forall a, b, c, d, k in R: a*(d + k*b) - b*(c + k*a) = a*d - b*c',
      drawnNote: 'Coordinate grid SVG comparing original parallelogram (v1, v2) and sheared (v1, v2 + k*v1)',
      scopeNote: 'Coordinates are rendered in JS for concrete presets; universal area invariance holds over any commutative ring R.',
    };

    const card = el('article', { className: 'vis-card', id: 'vis-shear' });
    const receiptBox = el('div', { className: 'vis-receipt' });
    const state = { a: 3, b: 1, c: 1, d: 2, k: 1.0 };
    const { head, run } = attachFrameControls(card, indexData, frame, receiptBox, state);
    card.appendChild(head);

    const controls = el('div', { className: 'vis-controls' });
    const kLabel = el('label', { className: 'field-label-inline', for: 'vis-shear-k' }, 'k = 1.0');
    const slider = el('input', { id: 'vis-shear-k', type: 'range', min: '-2', max: '2', step: '0.1', value: '1.0' });
    controls.appendChild(kLabel);
    controls.appendChild(slider);

    const presets = [
      { label: '(3,1), (1,2)', a: 3, b: 1, c: 1, d: 2 },
      { label: '(2,0), (1,3)', a: 2, b: 0, c: 1, d: 3 },
      { label: '(2,1), (-1,2)', a: 2, b: 1, c: -1, d: 2 },
    ];
    presets.forEach((p) => {
      const b = el('button', { type: 'button', className: 'btn btn-sm' }, p.label);
      b.addEventListener('click', () => {
        state.a = p.a; state.b = p.b; state.c = p.c; state.d = p.d;
        drawShear();
      });
      controls.appendChild(b);
    });
    card.appendChild(controls);

    const stage = el('div', { className: 'vis-stage' });
    const svgWrap = el('div', { className: 'vis-svg-wrap' });
    const svg = svgEl('svg', { viewBox: '0 0 300 260', width: '300', height: '260', role: 'img', 'aria-label': '2x2 determinant shear parallelogram' });
    svgWrap.appendChild(svg);

    const info = el('div', { className: 'vis-info' });
    const eqBox = el('div', { className: 'vis-eq-box' });
    const desc = el('p', { className: 'muted small' },
      'Shearing v2 -> v2 + k*v1 slides the top edge parallel to v1. The swept triangle equals the lost triangle, keeping signed area ad - bc invariant.');
    info.appendChild(eqBox);
    info.appendChild(desc);

    function drawShear() {
      const { a, b, c, d, k } = state;
      kLabel.textContent = 'k = ' + k.toFixed(1);
      svg.textContent = '';

      const ox = 110, oy = 175, scale = 24;
      const pt = (x, y) => [ox + x * scale, oy - y * scale];

      // Axes
      svg.appendChild(svgEl('line', { x1: 10, y1: oy, x2: 290, y2: oy, stroke: 'var(--border)', 'stroke-width': 1 }));
      svg.appendChild(svgEl('line', { x1: ox, y1: 10, x2: ox, y2: 250, stroke: 'var(--border)', 'stroke-width': 1 }));

      const [v1x, v1y] = pt(a, b);
      const [v2x, v2y] = pt(c, d);
      const [v12x, v12y] = pt(a + c, b + d);

      const c2 = c + k * a, d2 = d + k * b;
      const [sv2x, sv2y] = pt(c2, d2);
      const [sv12x, sv12y] = pt(a + c2, b + d2);

      // Original parallelogram
      svg.appendChild(svgEl('polygon', {
        points: `${ox},${oy} ${v1x},${v1y} ${v12x},${v12y} ${v2x},${v2y}`,
        fill: '#4f46e5', 'fill-opacity': '0.26', stroke: '#4f46e5', 'stroke-width': 1.8,
      }));
      // Sheared parallelogram
      svg.appendChild(svgEl('polygon', {
        points: `${ox},${oy} ${v1x},${v1y} ${sv12x},${sv12y} ${sv2x},${sv2y}`,
        fill: '#059669', 'fill-opacity': '0.26', stroke: '#059669', 'stroke-width': 1.8, 'stroke-dasharray': '4 3',
      }));
      // Basis vectors
      svg.appendChild(svgEl('line', { x1: ox, y1: oy, x2: v1x, y2: v1y, stroke: '#4f46e5', 'stroke-width': 2.5 }));
      svg.appendChild(svgEl('line', { x1: ox, y1: oy, x2: sv2x, y2: sv2y, stroke: '#059669', 'stroke-width': 2.5 }));

      const origArea = a * d - b * c;
      const shearArea = a * d2 - b * c2;
      eqBox.textContent = 'ad - bc = ' + origArea.toFixed(2) + '  |  a(d+kb) - b(c+ka) = ' + shearArea.toFixed(2);
    }

    slider.addEventListener('input', () => { state.k = Number(slider.value); drawShear(); });
    drawShear();
    stage.appendChild(svgWrap);
    stage.appendChild(info);
    card.appendChild(stage);
    card.appendChild(receiptBox);
    renderReceiptBar(receiptBox, card, frame, null);
    return { card, frame, run };
  }

  function initVisuals(indexData) {
    const grid = document.getElementById('visuals-grid');
    const btnAll = document.getElementById('btn-verify-all-visuals');
    if (!grid || !indexData) return;
    grid.textContent = '';

    const controllers = [
      buildGnomonFrame(indexData),
      buildBinaryTreeFrame(indexData),
      buildResidueWheelFrame(indexData),
      buildDetShearFrame(indexData),
    ];
    for (const c of controllers) grid.appendChild(c.card);

    if (btnAll) {
      btnAll.disabled = false;
      btnAll.addEventListener('click', async () => {
        btnAll.disabled = true;
        for (const c of controllers) await c.run(false);
        btnAll.disabled = false;
      });
    }
  }

  window.MathLangVisuals = { init: initVisuals };
})();
