/* In-Browser Formal Peano Proof Compiler (MSP1 + MPB1 DAG -> libmathv.wasm) */
(function () {
  'use strict';

  const DOMAIN_PFX = new Uint8Array([77, 65, 84, 72, 76, 65, 78, 71, 1]); // "MATHLANG\x01"

  function hexToBytes(hex) {
    const out = new Uint8Array(hex.length / 2);
    for (let i = 0; i < out.length; i++) out[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
    return out;
  }

  function bytesToHex(u8) {
    let s = '';
    for (let i = 0; i < u8.length; i++) s += u8[i].toString(16).padStart(2, '0');
    return s;
  }

  function b64ToBytes(b64) {
    const bin = atob(b64);
    const out = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
    return out;
  }

  class BinWriter {
    constructor() { this.b = []; }
    u8(v) { this.b.push(v & 0xff); }
    u16le(v) { this.b.push(v & 0xff, (v >> 8) & 0xff); }
    u32le(v) { this.b.push(v & 0xff, (v >> 8) & 0xff, (v >> 16) & 0xff, (v >> 24) & 0xff); }
    uvar(v) {
      let n = BigInt(v);
      do {
        let byte = Number(n & 0x7fn);
        n >>= 7n;
        if (n > 0n) byte |= 0x80;
        this.b.push(byte);
      } while (n > 0n);
    }
    bytes(arr) { for (let i = 0; i < arr.length; i++) this.b.push(arr[i]); }
    toUint8Array() { return new Uint8Array(this.b); }
  }

  async function shaTagged(tagStr, chunks) {
    const tag = new TextEncoder().encode(tagStr);
    let total = DOMAIN_PFX.length + tag.length;
    for (const c of chunks) total += c.length;
    const buf = new Uint8Array(total);
    let off = 0;
    buf.set(DOMAIN_PFX, off); off += DOMAIN_PFX.length;
    buf.set(tag, off); off += tag.length;
    for (const c of chunks) { buf.set(c, off); off += c.length; }
    const dig = await crypto.subtle.digest('SHA-256', buf);
    return new Uint8Array(dig);
  }

  function u32leBytes(v) {
    return new Uint8Array([v & 0xff, (v >> 8) & 0xff, (v >> 16) & 0xff, (v >> 24) & 0xff]);
  }

  // Recursive-descent arithmetic parser for ground Peano equations: LHS = RHS
  function tokenizeArith(src) {
    const toks = [];
    let i = 0;
    while (i < src.length) {
      const c = src[i];
      if (/\s/.test(c)) { i++; continue; }
      if (/[0-9]/.test(c)) {
        let j = i;
        while (j < src.length && /[0-9_]/.test(src[j])) j++;
        toks.push({ k: 'num', v: src.slice(i, j).replace(/_/g, '') });
        i = j; continue;
      }
      if (/[A-Za-z_]/.test(c)) {
        let j = i;
        while (j < src.length && /[A-Za-z0-9_]/.test(src[j])) j++;
        toks.push({ k: 'id', v: src.slice(i, j) });
        i = j; continue;
      }
      if ('+*^()=,'.includes(c)) { toks.push({ k: c, v: c }); i++; continue; }
      throw new Error('Unsupported symbol in formal Peano equation: "' + c + '"');
    }
    return toks;
  }

  function parseEquation(src) {
    const toks = tokenizeArith(src);
    let pos = 0;
    const peek = () => toks[pos] || null;
    const take = () => toks[pos++] || null;
    const expect = (k) => {
      const t = take();
      if (!t || t.k !== k) throw new Error('Expected "' + k + '"');
      return t;
    };

    function parseExpr() {
      let left = parseTerm();
      while (peek() && peek().k === '+') {
        take();
        left = { op: '+', a: left, b: parseTerm() };
      }
      return left;
    }
    function parseTerm() {
      let left = parsePow();
      while (peek() && peek().k === '*') {
        take();
        left = { op: '*', a: left, b: parsePow() };
      }
      return left;
    }
    function parsePow() {
      const base = parseAtom();
      if (peek() && peek().k === '^') {
        take();
        const expNode = parseAtom();
        if (expNode.op !== 'num') throw new Error('Exponent must be an integer constant');
        const e = Number(expNode.v);
        if (!Number.isInteger(e) || e < 0 || e > 32) throw new Error('Exponent must be in 0..32');
        if (e === 0) return { op: 'num', v: 1n };
        let cur = base;
        for (let i = 1; i < e; i++) cur = { op: '*', a: cur, b: base };
        return cur;
      }
      return base;
    }
    function parseAtom() {
      const t = peek();
      if (!t) throw new Error('Unexpected end of formula');
      if (t.k === 'num') { take(); return { op: 'num', v: BigInt(t.v) }; }
      if (t.k === '(') { take(); const e = parseExpr(); expect(')'); return e; }
      if (t.k === 'id') {
        take();
        if (peek() && peek().k === '(') {
          take();
          const arg = parseExpr();
          expect(')');
          if (t.v === 'succ' || t.v === 'bit0' || t.v === 'bit1') return { op: t.v, a: arg };
          throw new Error('Unknown function "' + t.v + '" in formal Peano equation');
        }
        throw new Error('Free variable "' + t.v + '" not allowed in ground binary Peano prover');
      }
      throw new Error('Unexpected token "' + t.v + '"');
    }

    const lhs = parseExpr();
    expect('=');
    const rhs = parseExpr();
    if (pos !== toks.length) throw new Error('Unexpected trailing token "' + toks[pos].v + '"');
    return { lhs, rhs };
  }

  function app(id, args) { return { isVar: false, id, args: args || [], key: id + '(' + (args || []).map(a => a.key).join(',') + ')' }; }

  function lowerAst(node, tid) {
    if (node.op === 'num') {
      const v = node.v;
      if (v <= 10n) {
        let cur = app(tid.zero, []);
        for (let k = 0n; k < v; k++) cur = app(tid.succ, [cur]);
        return cur;
      }
      const mkBin = (n) => {
        if (n === 0n) return app(tid.zero, []);
        if (n === 1n) return app(tid.succ, [app(tid.zero, [])]);
        return app((n & 1n) ? tid.bit1 : tid.bit0, [mkBin(n >> 1n)]);
      };
      return mkBin(v);
    }
    if (node.op === 'succ') return app(tid.succ, [lowerAst(node.a, tid)]);
    if (node.op === 'bit0') return app(tid.bit0, [lowerAst(node.a, tid)]);
    if (node.op === 'bit1') return app(tid.bit1, [lowerAst(node.a, tid)]);
    if (node.op === '+') return app(tid.add, [lowerAst(node.a, tid), lowerAst(node.b, tid)]);
    if (node.op === '*') return app(tid.mul, [lowerAst(node.a, tid), lowerAst(node.b, tid)]);
    throw new Error('Unknown AST node');
  }

  function emitExprBinAndSha(e, tid, thBytes, bin, shaChunks) {
    bin.u8(0x01); bin.uvar(e.id); bin.uvar(e.args.length);
    shaChunks.push(new Uint8Array([0x01]), thBytes[e.id], u32leBytes(e.args.length));
    for (const a of e.args) emitExprBinAndSha(a, tid, thBytes, bin, shaChunks);
  }

  async function compileNatBinProof(eqText, core) {
    const { lhs, rhs } = parseEquation(eqText);
    const tid = core.term_idx;
    const thBytes = {};
    for (const [nm, idx] of Object.entries(tid)) thBytes[idx] = hexToBytes(core.term_hashes[nm]);
    const stmtBytes = {};
    for (const [nm, h] of Object.entries(core.stmt_hashes)) stmtBytes[nm] = hexToBytes(h);

    const L = lowerAst(lhs, tid);
    const R = lowerAst(rhs, tid);
    const goal = app(tid.eq, [L, R]);

    // Build MSP1 spec = header + prefix_body + kind=6 stmt
    const stmtW = new BinWriter();
    stmtW.u8(6);
    stmtW.uvar(0); // 0 binders
    stmtW.uvar(0); // 0 hyps
    const thmShaChunks = [u32leBytes(0), u32leBytes(0)];
    emitExprBinAndSha(goal, tid, thBytes, stmtW, thmShaChunks);
    const thmHash = await shaTagged('THRM', thmShaChunks);

    const pfx = b64ToBytes(core.prefix_body_b64);
    const stmtArr = stmtW.toUint8Array();
    const specW = new BinWriter();
    specW.bytes([77, 83, 80, 49]); // "MSP1"
    specW.u16le(1); specW.u16le(0);
    specW.u32le(12 + pfx.length + stmtArr.length);
    specW.bytes(pfx);
    specW.bytes(stmtArr);
    const mspBytes = specW.toUint8Array();
    const specHash = await shaTagged('SPEC', [mspBytes]);

    // Emit ProofIR via BinProver
    const ir = [];
    const usedDeps = new Set();
    const usedAxioms = new Set();
    const stmtIdx = core.stmt_idx;
    const AXIOMS = new Set(core.axiom_names || ['eq_refl', 'eq_symm', 'eq_trans', 'add_zero', 'mul_zero']);

    const emitApply = (nm, args) => {
      for (const a of args) ir.push({ isExpr: true, expr: a });
      const op = AXIOMS.has(nm) ? 0x09 : 0x0a;
      if (op === 0x09) usedAxioms.add(core.stmt_hashes[nm]);
      else usedDeps.add(core.stmt_hashes[nm]);
      const w = new BinWriter();
      w.u8(op);
      w.uvar(stmtIdx[nm]);
      ir.push({ isExpr: false, raw: w.toUint8Array() });
    };

    const z = app(tid.zero, []);
    const one = app(tid.succ, [z]);
    const isZero = (e) => e.id === tid.zero && e.args.length === 0;
    const isOne = (e) => e.id === tid.succ && e.args.length === 1 && isZero(e.args[0]);
    const isB0 = (e) => e.id === tid.bit0 && e.args.length === 1;
    const isB1 = (e) => e.id === tid.bit1 && e.args.length === 1;

    const pfRefl = (a) => emitApply('eq_refl', [a]);
    const pfSymm = (a, b) => emitApply('eq_symm', [a, b]);
    const pfTrans = (a, b, d) => emitApply('eq_trans', [a, b, d]);
    const pfCgSucc = (a, b) => emitApply('eq_cong_succ', [a, b]);
    const pfCgB0 = (a, b) => emitApply('eq_cong_bit0', [a, b]);
    const pfCgB1 = (a, b) => emitApply('eq_cong_bit1', [a, b]);
    const pfCgAdd = (a, b, d, f) => emitApply('eq_cong_add', [a, b, d, f]);
    const pfCgMul = (a, b, d, f) => emitApply('eq_cong_mul', [a, b, d, f]);

    function pfBinSucc(a) {
      if (isZero(a)) { pfRefl(one); return one; }
      if (isOne(a)) { emitApply('dec_2_bin', []); return app(tid.bit0, [one]); }
      if (isB0(a)) { emitApply('succ_bit0', [a.args[0]]); return app(tid.bit1, [a.args[0]]); }
      const x = a.args[0];
      emitApply('succ_bit1', [x]);
      const sx = app(tid.succ, [x]);
      const rx = pfBinSucc(x);
      pfCgB0(sx, rx);
      const res = app(tid.bit0, [rx]);
      pfTrans(app(tid.succ, [a]), app(tid.bit0, [sx]), res);
      return res;
    }

    function pfBinSuccAdd(a, b) {
      if (isZero(a)) {
        emitApply('succ_add_zero_l', [b]);
        const sb = pfBinSucc(b);
        pfTrans(app(tid.succ, [app(tid.add, [a, b])]), app(tid.succ, [b]), sb);
        return sb;
      }
      if (isZero(b)) {
        emitApply('succ_add_zero_r', [a]);
        const sa = pfBinSucc(a);
        pfTrans(app(tid.succ, [app(tid.add, [a, b])]), app(tid.succ, [a]), sa);
        return sa;
      }
      if (isOne(a) || isOne(b)) {
        const s = pfBinAdd(a, b);
        pfCgSucc(app(tid.add, [a, b]), s);
        const r = pfBinSucc(s);
        pfTrans(app(tid.succ, [app(tid.add, [a, b])]), app(tid.succ, [s]), r);
        return r;
      }
      const x = a.args[0], y = b.args[0];
      const a1 = isB1(a), b1 = isB1(b);
      if (!a1 && !b1) {
        emitApply('succ_add_bit0_bit0', [x, y]);
        const s = pfBinAdd(x, y);
        pfCgB1(app(tid.add, [x, y]), s);
        const res = app(tid.bit1, [s]);
        pfTrans(app(tid.succ, [app(tid.add, [a, b])]), app(tid.bit1, [app(tid.add, [x, y])]), res);
        return res;
      }
      if (!a1 && b1) emitApply('succ_add_bit0_bit1', [x, y]);
      else if (a1 && !b1) emitApply('succ_add_bit1_bit0', [x, y]);
      else emitApply('succ_add_bit1_bit1', [x, y]);
      const s = pfBinSuccAdd(x, y);
      if (a1 && b1) {
        pfCgB1(app(tid.succ, [app(tid.add, [x, y])]), s);
        const res = app(tid.bit1, [s]);
        pfTrans(app(tid.succ, [app(tid.add, [a, b])]), app(tid.bit1, [app(tid.succ, [app(tid.add, [x, y])])]), res);
        return res;
      }
      pfCgB0(app(tid.succ, [app(tid.add, [x, y])]), s);
      const res = app(tid.bit0, [s]);
      pfTrans(app(tid.succ, [app(tid.add, [a, b])]), app(tid.bit0, [app(tid.succ, [app(tid.add, [x, y])])]), res);
      return res;
    }

    function pfBinAdd(a, b) {
      if (isZero(a)) { emitApply('zero_add', [b]); return b; }
      if (isZero(b)) { emitApply('add_zero', [a]); return a; }
      if (isOne(a)) {
        emitApply('succ_add', [z, b]);
        emitApply('succ_add_zero_l', [b]);
        pfTrans(app(tid.add, [a, b]), app(tid.succ, [app(tid.add, [z, b])]), app(tid.succ, [b]));
        const sb = pfBinSucc(b);
        pfTrans(app(tid.add, [a, b]), app(tid.succ, [b]), sb);
        return sb;
      }
      if (isOne(b)) {
        emitApply('add_one_eq_succ', [a]);
        const sa = pfBinSucc(a);
        pfTrans(app(tid.add, [a, b]), app(tid.succ, [a]), sa);
        return sa;
      }
      const x = a.args[0], y = b.args[0];
      const a1 = isB1(a), b1 = isB1(b);
      if (a1 && b1) {
        emitApply('add_bit1_bit1', [x, y]);
        const s = pfBinSuccAdd(x, y);
        pfCgB0(app(tid.succ, [app(tid.add, [x, y])]), s);
        const res = app(tid.bit0, [s]);
        pfTrans(app(tid.add, [a, b]), app(tid.bit0, [app(tid.succ, [app(tid.add, [x, y])])]), res);
        return res;
      }
      if (!a1 && !b1) emitApply('add_bit0_bit0', [x, y]);
      else if (!a1 && b1) emitApply('add_bit0_bit1', [x, y]);
      else emitApply('add_bit1_bit0', [x, y]);
      const s = pfBinAdd(x, y);
      if (!a1 && !b1) {
        pfCgB0(app(tid.add, [x, y]), s);
        const res = app(tid.bit0, [s]);
        pfTrans(app(tid.add, [a, b]), app(tid.bit0, [app(tid.add, [x, y])]), res);
        return res;
      }
      pfCgB1(app(tid.add, [x, y]), s);
      const res = app(tid.bit1, [s]);
      pfTrans(app(tid.add, [a, b]), app(tid.bit1, [app(tid.add, [x, y])]), res);
      return res;
    }

    function pfBinMul(a, b) {
      if (isZero(a)) { emitApply('zero_mul', [b]); return z; }
      if (isZero(b)) { emitApply('mul_zero', [a]); return z; }
      if (isOne(a)) { emitApply('one_mul', [b]); return b; }
      if (isOne(b)) { emitApply('mul_one', [a]); return a; }
      if (isB0(a)) {
        const x = a.args[0];
        emitApply('mul_bit0_l', [x, b]);
        const p = pfBinMul(x, b);
        pfCgB0(app(tid.mul, [x, b]), p);
        const res = app(tid.bit0, [p]);
        pfTrans(app(tid.mul, [a, b]), app(tid.bit0, [app(tid.mul, [x, b])]), res);
        return res;
      }
      if (isB0(b)) {
        const y = b.args[0];
        emitApply('mul_bit0_r', [a, y]);
        const p = pfBinMul(a, y);
        pfCgB0(app(tid.mul, [a, y]), p);
        const res = app(tid.bit0, [p]);
        pfTrans(app(tid.mul, [a, b]), app(tid.bit0, [app(tid.mul, [a, y])]), res);
        return res;
      }
      const x = a.args[0], y = b.args[0];
      emitApply('mul_bit1_bit1', [x, y]);
      const sxy = pfBinAdd(x, y);
      const pxy = pfBinMul(x, y);
      const bp = app(tid.bit0, [pxy]);
      pfCgB0(app(tid.mul, [x, y]), pxy);
      const rawInner = app(tid.add, [app(tid.add, [x, y]), app(tid.bit0, [app(tid.mul, [x, y])])]);
      pfCgAdd(app(tid.add, [x, y]), sxy, app(tid.bit0, [app(tid.mul, [x, y])]), bp);
      const inner = pfBinAdd(sxy, bp);
      pfTrans(rawInner, app(tid.add, [sxy, bp]), inner);
      pfCgB1(rawInner, inner);
      const res = app(tid.bit1, [inner]);
      pfTrans(app(tid.mul, [a, b]), app(tid.bit1, [rawInner]), res);
      return res;
    }

    function pfBinEval(e) {
      if (isZero(e)) { pfRefl(e); return z; }
      if (e.id === tid.succ && e.args.length === 1) {
        const cx = pfBinEval(e.args[0]);
        pfCgSucc(e.args[0], cx);
        const r = pfBinSucc(cx);
        pfTrans(e, app(tid.succ, [cx]), r);
        return r;
      }
      if (isB0(e)) {
        const cx = pfBinEval(e.args[0]);
        pfCgB0(e.args[0], cx);
        if (isZero(cx)) {
          emitApply('bit0_zero', []);
          pfTrans(e, app(tid.bit0, [z]), z);
          return z;
        }
        return app(tid.bit0, [cx]);
      }
      if (isB1(e)) {
        const cx = pfBinEval(e.args[0]);
        pfCgB1(e.args[0], cx);
        if (isZero(cx)) {
          emitApply('bit1_zero', []);
          pfTrans(e, app(tid.bit1, [z]), one);
          return one;
        }
        return app(tid.bit1, [cx]);
      }
      if (e.id === tid.add && e.args.length === 2) {
        const cx = pfBinEval(e.args[0]);
        const cy = pfBinEval(e.args[1]);
        pfCgAdd(e.args[0], cx, e.args[1], cy);
        const r = pfBinAdd(cx, cy);
        pfTrans(e, app(tid.add, [cx, cy]), r);
        return r;
      }
      if (e.id === tid.mul && e.args.length === 2) {
        const cx = pfBinEval(e.args[0]);
        const cy = pfBinEval(e.args[1]);
        pfCgMul(e.args[0], cx, e.args[1], cy);
        const r = pfBinMul(cx, cy);
        pfTrans(e, app(tid.mul, [cx, cy]), r);
        return r;
      }
      throw new Error('Unsupported expression in formal binary Peano prover');
    }

    const cl = pfBinEval(L);
    const cr = pfBinEval(R);
    if (cl.key !== cr.key) {
      throw new Error('Sides are not equal in Peano arithmetic (LHS != RHS)');
    }
    pfSymm(R, cr);
    pfTrans(L, cl, R);
    ir.push({ isExpr: false, raw: new Uint8Array([0x11]) }); // OP_END_PROOF

    // 2-pass hash-consed DAG sharing
    const nodes = [];
    const nodeMap = new Map();
    function intern(e) {
      const k = e.key;
      if (nodeMap.has(k)) return nodeMap.get(k);
      const childIds = e.args.map(intern);
      let cost = 2;
      for (const cid of childIds) cost += nodes[cid].cost;
      const nid = nodes.length;
      nodes.push({ id: e.id, args: childIds, cost });
      nodeMap.set(k, nid);
      return nid;
    }
    const irRoots = ir.map(it => (it.isExpr ? intern(it.expr) : -1));
    const occ = new Array(nodes.length).fill(0);
    for (const rid of irRoots) if (rid !== -1) occ[rid]++;
    for (let i = nodes.length - 1; i >= 0; i--) {
      if (occ[i] === 0) continue;
      for (const ch of nodes[i].args) occ[ch] += occ[i];
    }
    const shouldCache = nodes.map((n, i) => n.args.length > 0 && occ[i] >= 2 && n.cost >= 4 && (occ[i] - 1) * n.cost > 2 * occ[i] + 1);
    const slotOf = new Array(nodes.length).fill(-1);
    let nextSlot = 0;
    const opsW = new BinWriter();
    function emitDag(nid) {
      if (slotOf[nid] !== -1) { opsW.u8(0x05); opsW.uvar(slotOf[nid]); return; }
      const n = nodes[nid];
      for (const a of n.args) emitDag(a);
      opsW.u8(0x03); opsW.uvar(n.id);
      if (shouldCache[nid]) {
        const sl = nextSlot++;
        slotOf[nid] = sl;
        opsW.u8(0x04);
        opsW.u8(0x05); opsW.uvar(sl);
      }
    }
    for (let i = 0; i < ir.length; i++) {
      if (ir[i].isExpr) emitDag(irRoots[i]);
      else opsW.bytes(ir[i].raw);
    }
    const ops = opsW.toUint8Array();

    const depList = Array.from(usedDeps).sort();
    const axList = Array.from(usedAxioms).sort();
    const bodyW = new BinWriter();
    bodyW.uvar(depList.length);
    for (const h of depList) bodyW.bytes(hexToBytes(h));
    bodyW.uvar(axList.length);
    for (const h of axList) bodyW.bytes(hexToBytes(h));
    bodyW.uvar(ops.length);
    bodyW.bytes(ops);
    const bodyArr = bodyW.toUint8Array();

    const mpbW = new BinWriter();
    mpbW.bytes([77, 80, 66, 49]); // "MPB1"
    mpbW.u16le(1); mpbW.u16le(0);
    mpbW.bytes(specHash);
    mpbW.bytes(thmHash);
    mpbW.u32le(76 + bodyArr.length);
    mpbW.bytes(bodyArr);
    const mpbBytes = mpbW.toUint8Array();
    const proofHash = await shaTagged('PROF', [mpbBytes]);

    return {
      specBytes: mspBytes,
      mpbBytes,
      specHashHex: bytesToHex(specHash),
      thmHashHex: bytesToHex(thmHash),
      proofHashHex: bytesToHex(proofHash),
    };
  }

  window.MathLangProver = { compileNatBinProof };
})();
