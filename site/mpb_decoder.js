/*
 * Zero-dependency mechanical MSP1 (.mspb) + MPB1 (.mpb) binary decoder.
 * Matches kernel/include/mathv_abi.h and kernel/mathv-c/mathv_c.c byte-for-byte.
 * Runs identically in browser (window.MathLangDecoder) and Node (module.exports).
 */
(function (root) {
  'use strict';

  /* ==================== Minimal Synchronous SHA-256 ==================== */
  const K = new Uint32Array([
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
  ]);
  const rotr = (x, n) => (x >>> n) | (x << (32 - n));

  function sha256Bytes(parts) {
    let total = 0;
    for (const p of parts) total += p.length;
    const padLen = ((total + 9 + 63) & ~63);
    const buf = new Uint8Array(padLen);
    let off = 0;
    for (const p of parts) { buf.set(p, off); off += p.length; }
    buf[off] = 0x80;
    const bitLenHi = Math.floor(total / 0x20000000);
    const bitLenLo = (total * 8) >>> 0;
    const dv = new DataView(buf.buffer);
    dv.setUint32(padLen - 8, bitLenHi, false);
    dv.setUint32(padLen - 4, bitLenLo, false);

    let h0 = 0x6a09e667, h1 = 0xbb67ae85, h2 = 0x3c6ef372, h3 = 0xa54ff53a;
    let h4 = 0x510e527f, h5 = 0x9b05688c, h6 = 0x1f83d9ab, h7 = 0x5be0cd19;
    const w = new Uint32Array(64);

    for (let i = 0; i < padLen; i += 64) {
      for (let t = 0; t < 16; t++) w[t] = dv.getUint32(i + t * 4, false);
      for (let t = 16; t < 64; t++) {
        const s0 = rotr(w[t - 15], 7) ^ rotr(w[t - 15], 18) ^ (w[t - 15] >>> 3);
        const s1 = rotr(w[t - 2], 17) ^ rotr(w[t - 2], 19) ^ (w[t - 2] >>> 10);
        w[t] = (w[t - 16] + s0 + w[t - 7] + s1) >>> 0;
      }
      let a = h0, b = h1, c = h2, d = h3, e = h4, f = h5, g = h6, h = h7;
      for (let t = 0; t < 64; t++) {
        const S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
        const ch = (e & f) ^ ((~e) & g);
        const t1 = (h + S1 + ch + K[t] + w[t]) >>> 0;
        const S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
        const maj = (a & b) ^ (a & c) ^ (b & c);
        const t2 = (S0 + maj) >>> 0;
        h = g; g = f; f = e; e = (d + t1) >>> 0;
        d = c; c = b; b = a; a = (t1 + t2) >>> 0;
      }
      h0 = (h0 + a) >>> 0; h1 = (h1 + b) >>> 0; h2 = (h2 + c) >>> 0; h3 = (h3 + d) >>> 0;
      h4 = (h4 + e) >>> 0; h5 = (h5 + f) >>> 0; h6 = (h6 + g) >>> 0; h7 = (h7 + h) >>> 0;
    }
    const out = new Uint8Array(32);
    const odv = new DataView(out.buffer);
    odv.setUint32(0, h0, false); odv.setUint32(4, h1, false);
    odv.setUint32(8, h2, false); odv.setUint32(12, h3, false);
    odv.setUint32(16, h4, false); odv.setUint32(20, h5, false);
    odv.setUint32(24, h6, false); odv.setUint32(28, h7, false);
    return out;
  }

  function hexOf(u8) {
    let s = '';
    for (let i = 0; i < u8.length; i++) s += u8[i].toString(16).padStart(2, '0');
    return s;
  }
  function u32leBytes(v) {
    return new Uint8Array([v & 0xff, (v >>> 8) & 0xff, (v >>> 16) & 0xff, (v >>> 24) & 0xff]);
  }
  function domainTag(tag4) {
    return new Uint8Array([
      0x4d, 0x41, 0x54, 0x48, 0x4c, 0x41, 0x4e, 0x47, 0x01,
      tag4.charCodeAt(0), tag4.charCodeAt(1), tag4.charCodeAt(2), tag4.charCodeAt(3),
    ]);
  }
  function rdU16LE(b, p) { return b[p] | (b[p + 1] << 8); }
  function rdU32LE(b, p) { return (b[p] | (b[p + 1] << 8) | (b[p + 2] << 16) | (b[p + 3] << 24)) >>> 0; }
  function rdUvar(b, st) {
    let val = 0, shift = 0;
    for (let i = 0; i < 10; i++) {
      if (st.pos >= b.length) throw new Error('Truncated varint at offset ' + st.pos);
      const byte = b[st.pos++];
      if (i === 9 && byte > 1) throw new Error('Non-canonical varint at offset ' + (st.pos - 1));
      val += (byte & 0x7f) * Math.pow(2, shift);
      if ((byte & 0x80) === 0) return val;
      shift += 7;
    }
    throw new Error('Overlong varint at offset ' + st.pos);
  }
  function asciiEq(b, off, str) {
    for (let i = 0; i < str.length; i++) if (b[off + i] !== str.charCodeAt(i)) return false;
    return true;
  }

  const UTF8_DEC = new TextDecoder('utf-8', { fatal: true });
  const OPCODE_NAMES = {
    0x01: 'DECL_DUMMY',
    0x02: 'PUSH_VAR',
    0x03: 'PUSH_TERM',
    0x04: 'STORE_EXPR',
    0x05: 'LOAD_EXPR',
    0x06: 'PUSH_HYP',
    0x07: 'STORE_PROOF',
    0x08: 'LOAD_PROOF',
    0x09: 'APPLY_AXIOM',
    0x0a: 'APPLY_THM',
    0x0b: 'CAST_CONV',
    0x0c: 'CONV_REFL',
    0x0d: 'CONV_SYM',
    0x0e: 'CONV_TRANS',
    0x0f: 'CONV_CONG',
    0x10: 'CONV_UNFOLD',
    0x11: 'END_PROOF',
  };

  function shaBinders(parts, sorts, binders) {
    parts.push(u32leBytes(binders.length));
    for (const bd of binders) {
      parts.push(new Uint8Array([bd.is_bound ? 1 : 0]));
      parts.push(sorts[bd.sort_idx].hashBytes);
      parts.push(bd.dep_mask_bytes);
    }
  }
  function shaExpr(parts, terms, node) {
    if (node.kind === 'var') {
      parts.push(new Uint8Array([0]));
      parts.push(u32leBytes(node.idx));
    } else {
      parts.push(new Uint8Array([1]));
      parts.push(terms[node.term_idx].hashBytes);
      parts.push(u32leBytes(node.args.length));
      for (const ch of node.args) shaExpr(parts, terms, ch);
    }
  }

  function decodeMsp1(input) {
    const b = input instanceof Uint8Array ? input : new Uint8Array(input);
    if (b.length < 12) throw new Error('MSP1 truncated header');
    if (!asciiEq(b, 0, 'MSP1')) throw new Error('Bad MSP1 magic');
    const abiVersion = rdU16LE(b, 4);
    if (abiVersion !== 1) throw new Error('Unsupported MSP1 ABI version ' + abiVersion);
    const flags = rdU16LE(b, 6);
    if (flags !== 0) throw new Error('Non-zero MSP1 flags ' + flags);
    const totalLen = rdU32LE(b, 8);
    if (totalLen !== b.length) throw new Error('MSP1 total_len mismatch: header=' + totalLen + ' actual=' + b.length);

    const specHashBytes = sha256Bytes([domainTag('SPEC'), b]);
    const st = { pos: 12 };
    const declCount = rdUvar(b, st);
    const sorts = [];
    const terms = [];
    const axioms = [];
    const importedThms = [];
    let targetThm = null;
    let defCounter = 0;

    const readBinders = () => {
      const cnt = rdUvar(b, st);
      const out = [];
      for (let i = 0; i < cnt; i++) {
        if (st.pos >= b.length) throw new Error('Truncated binder');
        const isBound = b[st.pos++];
        const sortIdx = rdUvar(b, st);
        if (st.pos + 8 > b.length) throw new Error('Truncated binder dep_mask');
        const depBytes = b.slice(st.pos, st.pos + 8);
        st.pos += 8;
        out.push({ is_bound: isBound === 1, sort_idx: sortIdx, dep_mask_bytes: depBytes });
      }
      return out;
    };

    const readExpr = () => {
      // Iterative parser to avoid JS call-stack overflow on deep DAG/trees
      const frames = [];
      let done = null;
      while (true) {
        if (done !== null) {
          if (frames.length === 0) return done;
          const top = frames[frames.length - 1];
          top.args.push(done);
          done = null;
          if (top.args.length === top.argc) {
            frames.pop();
            done = { kind: 'app', term_idx: top.term_idx, args: top.args };
          }
          continue;
        }
        if (st.pos >= b.length) throw new Error('Truncated expression at offset ' + st.pos);
        const tag = b[st.pos++];
        if (tag === 0x00) {
          done = { kind: 'var', idx: rdUvar(b, st) };
        } else if (tag === 0x01) {
          const termIdx = rdUvar(b, st);
          const argc = rdUvar(b, st);
          if (argc === 0) done = { kind: 'app', term_idx: termIdx, args: [] };
          else frames.push({ term_idx: termIdx, argc, args: [] });
        } else {
          throw new Error('Bad expression tag ' + tag + ' at offset ' + (st.pos - 1));
        }
      }
    };

    for (let di = 0; di < declCount; di++) {
      if (st.pos >= b.length) throw new Error('Truncated declaration kind');
      const kind = b[st.pos++];
      if (kind === 1) {
        const sflags = b[st.pos++];
        const idLen = rdUvar(b, st);
        const raw = b.subarray(st.pos, st.pos + idLen);
        st.pos += idLen;
        const name = UTF8_DEC.decode(raw);
        const hb = sha256Bytes([domainTag('SORT'), new Uint8Array([sflags]), u32leBytes(idLen), raw]);
        sorts.push({ idx: sorts.length, name, flags: sflags, hashBytes: hb, hash: hexOf(hb) });
      } else if (kind === 2) {
        const retSort = rdUvar(b, st);
        const retDepBytes = b.slice(st.pos, st.pos + 8);
        st.pos += 8;
        const binders = readBinders();
        const tLen = rdUvar(b, st);
        const raw = b.subarray(st.pos, st.pos + tLen);
        st.pos += tLen;
        const name = UTF8_DEC.decode(raw);
        const parts = [domainTag('TERM'), sorts[retSort].hashBytes, retDepBytes];
        shaBinders(parts, sorts, binders);
        parts.push(u32leBytes(tLen), raw);
        const hb = sha256Bytes(parts);
        terms.push({
          idx: terms.length,
          kind: 'prim',
          name,
          ret_sort: retSort,
          ret_sort_name: sorts[retSort] ? sorts[retSort].name : 'sort_' + retSort,
          binders,
          arity: binders.length,
          dummies: [],
          body: null,
          hashBytes: hb,
          hash: hexOf(hb),
        });
      } else if (kind === 3) {
        const retSort = rdUvar(b, st);
        const retDepBytes = b.slice(st.pos, st.pos + 8);
        st.pos += 8;
        const binders = readBinders();
        const dcnt = rdUvar(b, st);
        const dummies = [];
        for (let j = 0; j < dcnt; j++) dummies.push(rdUvar(b, st));
        const body = readExpr();
        const parts = [domainTag('DEFF'), sorts[retSort].hashBytes, retDepBytes];
        shaBinders(parts, sorts, binders);
        parts.push(u32leBytes(dcnt));
        for (const ds of dummies) parts.push(sorts[ds].hashBytes);
        shaExpr(parts, terms, body);
        const hb = sha256Bytes(parts);
        terms.push({
          idx: terms.length,
          kind: 'def',
          name: 'def_' + (defCounter++),
          ret_sort: retSort,
          ret_sort_name: sorts[retSort] ? sorts[retSort].name : 'sort_' + retSort,
          binders,
          arity: binders.length,
          dummies,
          body,
          hashBytes: hb,
          hash: hexOf(hb),
        });
      } else if (kind === 4 || kind === 5 || kind === 6) {
        const binders = readBinders();
        const hcnt = rdUvar(b, st);
        const hyps = [];
        for (let j = 0; j < hcnt; j++) hyps.push(readExpr());
        const concl = readExpr();
        const parts = [domainTag(kind === 4 ? 'AXIO' : 'THRM')];
        shaBinders(parts, sorts, binders);
        parts.push(u32leBytes(hcnt));
        for (const hn of hyps) shaExpr(parts, terms, hn);
        shaExpr(parts, terms, concl);
        const hb = sha256Bytes(parts);
        const rec = { kind, binders, hyps, concl, hashBytes: hb, hash: hexOf(hb) };
        if (kind === 4) axioms.push(rec);
        else if (kind === 5) importedThms.push(rec);
        else targetThm = rec;
      } else {
        throw new Error('Bad MSP1 decl kind ' + kind + ' at offset ' + (st.pos - 1));
      }
    }
    if (st.pos !== b.length) throw new Error('Trailing bytes in MSP1 at offset ' + st.pos);
    if (!targetThm) throw new Error('No DECL_TARGET_THM in MSP1');

    return {
      abi_version: abiVersion,
      total_len: totalLen,
      spec_hash: hexOf(specHashBytes),
      decl_count: declCount,
      sorts,
      terms,
      axioms,
      imported_thms: importedThms,
      target_thm: targetThm,
    };
  }

  function decodeMpb1(input) {
    const b = input instanceof Uint8Array ? input : new Uint8Array(input);
    if (b.length < 76) throw new Error('MPB1 truncated header');
    if (!asciiEq(b, 0, 'MPB1')) throw new Error('Bad MPB1 magic');
    const abiVersion = rdU16LE(b, 4);
    if (abiVersion !== 1) throw new Error('Unsupported MPB1 ABI version ' + abiVersion);
    const flags = rdU16LE(b, 6);
    if (flags !== 0) throw new Error('Non-zero MPB1 flags ' + flags);
    const specHash = hexOf(b.subarray(8, 40));
    const theoremHash = hexOf(b.subarray(40, 72));
    const totalLen = rdU32LE(b, 72);
    if (totalLen !== b.length) throw new Error('MPB1 total_len mismatch: header=' + totalLen + ' actual=' + b.length);

    const proofHash = hexOf(sha256Bytes([domainTag('PROF'), b]));
    const st = { pos: 76 };
    const depCount = rdUvar(b, st);
    const depHashes = [];
    for (let i = 0; i < depCount; i++) {
      if (st.pos + 32 > b.length) throw new Error('Truncated dep_hash');
      depHashes.push(hexOf(b.subarray(st.pos, st.pos + 32)));
      st.pos += 32;
    }
    const axCount = rdUvar(b, st);
    const axHashes = [];
    for (let i = 0; i < axCount; i++) {
      if (st.pos + 32 > b.length) throw new Error('Truncated axiom_hash');
      axHashes.push(hexOf(b.subarray(st.pos, st.pos + 32)));
      st.pos += 32;
    }
    const proofLen = rdUvar(b, st);
    const proofStart = st.pos;
    const proofEnd = proofStart + proofLen;
    if (proofEnd !== b.length) throw new Error('MPB1 proof length mismatch');

    const counts = {};
    let opcodeSteps = 0;
    let storeExpr = 0, loadExpr = 0, storeProof = 0, loadProof = 0;
    let applyAxiom = 0, applyThm = 0, convOps = 0;
    let sawEnd = false;

    while (st.pos < proofEnd) {
      const op = b[st.pos++];
      const nm = OPCODE_NAMES[op];
      if (!nm) throw new Error('Unknown MPB1 opcode 0x' + op.toString(16) + ' at offset ' + (st.pos - 1));
      counts[nm] = (counts[nm] || 0) + 1;
      opcodeSteps++;
      if (op === 0x01 || op === 0x02 || op === 0x03 || op === 0x05 || op === 0x06 || op === 0x08 || op === 0x09 || op === 0x0a) {
        rdUvar(b, st);
        if (op === 0x05) loadExpr++;
        else if (op === 0x08) loadProof++;
        else if (op === 0x09) applyAxiom++;
        else if (op === 0x0a) applyThm++;
      } else if (op === 0x04) storeExpr++;
      else if (op === 0x07) storeProof++;
      else if (op >= 0x0b && op <= 0x0f) convOps++;
      else if (op === 0x10) {
        const dc = rdUvar(b, st);
        for (let j = 0; j < dc; j++) rdUvar(b, st);
        convOps++;
      } else if (op === 0x11) {
        sawEnd = true;
        break;
      }
    }
    if (!sawEnd || st.pos !== proofEnd) throw new Error('Missing END_PROOF or trailing bytes in MPB1');

    return {
      abi_version: abiVersion,
      total_len: totalLen,
      spec_hash: specHash,
      theorem_hash: theoremHash,
      proof_hash: proofHash,
      dependency_hashes: depHashes,
      axiom_hashes: axHashes,
      proof_bytes: proofLen,
      opcode_steps: opcodeSteps,
      dag_store_expr: storeExpr,
      dag_load_expr: loadExpr,
      dag_store_proof: storeProof,
      dag_load_proof: loadProof,
      apply_axiom_count: applyAxiom,
      apply_thm_count: applyThm,
      conv_op_count: convOps,
      opcode_histogram: counts,
    };
  }

  /* ==================== Mechanical AST Pretty-Printers ==================== */
  function varNameFor(idx, binder) {
    if (idx < 26) return (binder && binder.is_bound ? 'b' : 'v') + idx;
    return 'v' + idx;
  }

  function buildVarNames(binders) {
    // Stable canonical alpha-independent names: x0, x1, ...
    return binders.map((_, i) => 'x' + i);
  }

  function tryDecodePeanoNum(terms, node) {
    let n = 0;
    let cur = node;
    while (cur && cur.kind === 'app') {
      const tm = terms[cur.term_idx];
      if (!tm) return null;
      if (tm.name === 'zero' && cur.args.length === 0) return String(n);
      if (tm.name === 'succ' && cur.args.length === 1) { n++; cur = cur.args[0]; if (n > 100000) return null; continue; }
      return null;
    }
    return null;
  }

  function formatPrefix(terms, node, vnames) {
    if (node.kind === 'var') return vnames[node.idx] || ('v' + node.idx);
    const tm = terms[node.term_idx];
    const nm = tm ? tm.name : ('t' + node.term_idx);
    if (node.args.length === 0) return nm;
    return nm + '(' + node.args.map(a => formatPrefix(terms, a, vnames)).join(', ') + ')';
  }

  const INFIX_PREC = {
    iff: [10, '<->', 'none'],
    imp: [15, '->', 'right'],
    or: [20, '\\/', 'left'],
    and: [25, '/\\', 'left'],
    eq: [30, '=', 'none'],
    le: [30, '<=', 'none'],
    lt: [30, '<', 'none'],
    add: [50, '+', 'left'],
    sub: [50, '-', 'left'],
    mul: [60, '*', 'left'],
    div: [60, '/', 'left'],
    pow: [70, '^', 'right'],
  };

  function formatInfix(terms, node, vnames, parentPrec, isRight) {
    if (node.kind === 'var') return vnames[node.idx] || ('v' + node.idx);
    const num = tryDecodePeanoNum(terms, node);
    if (num !== null) return num;
    const tm = terms[node.term_idx];
    const nm = tm ? tm.name : ('t' + node.term_idx);
    if (node.args.length === 0) return nm;
    if (nm === 'neg' && node.args.length === 1) {
      const inner = formatInfix(terms, node.args[0], vnames, 75, false);
      const s = '-' + inner;
      return parentPrec > 75 ? '(' + s + ')' : s;
    }
    if (nm === 'not' && node.args.length === 1) {
      return '!' + formatInfix(terms, node.args[0], vnames, 75, false);
    }
    const spec = INFIX_PREC[nm];
    if (spec && node.args.length === 2) {
      const [prec, op, assoc] = spec;
      const lp = assoc === 'left' ? prec : prec + 1;
      const rp = assoc === 'right' ? prec : prec + 1;
      const ls = formatInfix(terms, node.args[0], vnames, lp, false);
      const rs = formatInfix(terms, node.args[1], vnames, rp, true);
      const s = ls + ' ' + op + ' ' + rs;
      const needParens = prec < parentPrec || (prec === parentPrec && isRight && assoc === 'left');
      return needParens ? '(' + s + ')' : s;
    }
    return nm + '(' + node.args.map(a => formatInfix(terms, a, vnames, 0, false)).join(', ') + ')';
  }

  function formatStmt(msp, stmt, mode) {
    const vnames = buildVarNames(stmt.binders);
    const fmt = (n) => (mode === 'raw' ? formatPrefix(msp.terms, n, vnames) : formatInfix(msp.terms, n, vnames, 0, false));
    const bList = stmt.binders.map((bd, i) => {
      const sn = msp.sorts[bd.sort_idx] ? msp.sorts[bd.sort_idx].name : ('s' + bd.sort_idx);
      return vnames[i] + ': ' + sn;
    });
    const hyps = stmt.hyps.map(fmt);
    const concl = fmt(stmt.concl);
    const prefix = bList.length ? ('(' + bList.join(', ') + ') ') : '';
    const hypPart = hyps.length ? ('[' + hyps.join('; ') + '] ') : '';
    return prefix + hypPart + '|- ' + concl;
  }

  function decodeBundle(specInput, mpbInput) {
    const msp = decodeMsp1(specInput);
    const mpb = decodeMpb1(mpbInput);
    const specHashMatch = msp.spec_hash === mpb.spec_hash;
    const thmHashMatch = msp.target_thm.hash === mpb.theorem_hash;
    const defs = msp.terms.filter(t => t.kind === 'def').map(t => {
      const vnames = buildVarNames(t.binders.concat(t.dummies.map(() => ({}))));
      return {
        idx: t.idx,
        name: t.name,
        sort: t.ret_sort_name,
        arity: t.arity,
        hash: t.hash,
        body_prefix: formatPrefix(msp.terms, t.body, vnames),
        body_infix: formatInfix(msp.terms, t.body, vnames, 0, false),
      };
    });
    const axioms = msp.axioms.map((ax, i) => ({
      idx: i,
      hash: ax.hash,
      used_directly: mpb.axiom_hashes.includes(ax.hash),
      statement_prefix: formatStmt(msp, ax, 'raw'),
      statement_infix: formatStmt(msp, ax, 'infix'),
    }));
    const goalPrefix = formatStmt(msp, msp.target_thm, 'raw');
    const goalInfix = formatStmt(msp, msp.target_thm, 'infix');
    const varsMeta = msp.target_thm.binders.map((bd, i) => ({
      name: 'x' + i,
      sort: msp.sorts[bd.sort_idx] ? msp.sorts[bd.sort_idx].name : ('s' + bd.sort_idx),
      is_bound: bd.is_bound,
    }));
    // Ignore unused helper warning
    void varNameFor;
    return {
      spec_hash: msp.spec_hash,
      theorem_hash: msp.target_thm.hash,
      proof_hash: mpb.proof_hash,
      spec_hash_match: specHashMatch,
      theorem_hash_match: thmHashMatch,
      sorts: msp.sorts.map(s => ({ name: s.name, flags: s.flags, hash: s.hash })),
      prim_terms: msp.terms.filter(t => t.kind === 'prim').map(t => ({
        name: t.name,
        sort: t.ret_sort_name,
        arity: t.arity,
        hash: t.hash,
      })),
      definitions: defs,
      axioms_in_spec: axioms,
      direct_axioms_used: axioms.filter(a => a.used_directly),
      target_vars: varsMeta,
      goal_prefix: goalPrefix,
      goal_infix: goalInfix,
      proof_stats: {
        mpb_bytes: mpb.total_len,
        mspb_bytes: msp.total_len,
        opcode_steps: mpb.opcode_steps,
        dag_store_expr: mpb.dag_store_expr,
        dag_load_expr: mpb.dag_load_expr,
        dag_store_proof: mpb.dag_store_proof,
        dag_load_proof: mpb.dag_load_proof,
        apply_axiom_count: mpb.apply_axiom_count,
        apply_thm_count: mpb.apply_thm_count,
        conv_op_count: mpb.conv_op_count,
        direct_axiom_count: mpb.axiom_hashes.length,
        direct_dep_count: mpb.dependency_hashes.length,
        opcode_histogram: mpb.opcode_histogram,
      },
      raw_msp: msp,
      raw_mpb: mpb,
    };
  }

  const api = { decodeMsp1, decodeMpb1, decodeBundle, sha256Bytes, hexOf, domainTag, OPCODE_NAMES };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  if (root) root.MathLangDecoder = api;
})(typeof window !== 'undefined' ? window : globalThis);
