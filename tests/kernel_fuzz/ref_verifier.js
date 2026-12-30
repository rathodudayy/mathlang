'use strict';
/**
 * Independent pure-JS reference Layer 0 verifier for differential fuzzing
 * against libmathv-c (and libmathv-rs once Rust toolchain is installed).
 * Uses Node crypto.createHash('sha256') — separate codebase from mathv_c.c.
 */
const crypto = require('crypto');

const PREFIX = Buffer.concat([Buffer.from('MATHLANG'), Buffer.from([1])]);
const SORT_PROVABLE = 1, SORT_STRICT = 2, SORT_FREE = 4, SORT_PURE = 8;

const ERR = {
  OK: 0, NULL_ARG: 1, LIMIT_BYTES: 2, LIMIT_STEPS: 3, LIMIT_STACK: 4, LIMIT_ARENA: 5,
  OUTPUT_CAP: 6, SPEC_REQUIRED: 7, TRUNCATED: 20, BAD_MAGIC: 21, BAD_ABI_VERSION: 22,
  NONZERO_FLAGS: 23, BAD_TOTAL_LEN: 24, TRAILING_BYTES: 25, NON_CANONICAL_VARINT: 26,
  BAD_UTF8: 27, UNSORTED_TABLE: 28, DUPLICATE_HASH: 29, RESERVED_BITS: 30,
  UNKNOWN_OPCODE: 31, SPEC_HASH_MISMATCH: 40, THM_HASH_MISMATCH: 41,
  TOO_MANY_SORTS: 42, BAD_SORT_FLAGS: 43, BAD_SORT_REF: 44, BAD_TERM_KIND: 45,
  BAD_TERM_REF: 46, TOO_MANY_BOUND_VARS: 47, BAD_DEP_MASK: 48, UNDECLARED_AXIOM: 49,
  UNDECLARED_DEP: 50, UNUSED_AXIOM: 51, UNUSED_DEP: 52, BAD_DECL_ORDER: 53,
  DEF_BAD_DUMMY: 55, BAD_DECL_KIND: 56, STACK_UNDERFLOW: 60, STACK_RESIDUAL: 61,
  BAD_VAR_REF: 62, BAD_HYP_REF: 63, BAD_HEAP_REF: 64, UNUSED_HEAP_SLOT: 65,
  SORT_MISMATCH: 66, STRICT_SORT_BOUND: 67, BOUND_ARG_NOT_VAR: 68,
  BOUND_VAR_COLLISION: 69, DEP_DISJOINT_FAIL: 70, HYP_MISMATCH: 71,
  NOT_PROVABLE_SORT: 72, CONV_MISMATCH: 73, CONV_NOT_DEF: 74, CONV_OPEN: 76,
  CONCL_MISMATCH: 77, BAD_DUMMY_COUNT: 78, DUMMY_CAPTURE: 79, TARGET_NOT_FOUND: 81,
  NON_CANONICAL_BOOL: 82, PURE_SORT_BINDER: 83,
};

function sha256(...parts) {
  const h = crypto.createHash('sha256');
  for (const p of parts) h.update(p);
  return h.digest();
}
function u32le(v) { const b = Buffer.alloc(4); b.writeUInt32LE(v >>> 0, 0); return b; }
function u64le(v) { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(v), 0); return b; }
function validUtf8NoNul(buf) {
  for (let i = 0; i < buf.length; ) {
    const b0 = buf[i];
    if (b0 === 0) return false;
    if (b0 < 0x80) { i++; continue; }
    if (b0 >= 0xC2 && b0 <= 0xDF) {
      if (i + 1 >= buf.length || (buf[i+1] & 0xC0) !== 0x80) return false;
      i += 2;
    } else if (b0 >= 0xE0 && b0 <= 0xEF) {
      if (i + 2 >= buf.length) return false;
      const b1 = buf[i+1], b2 = buf[i+2];
      if ((b1 & 0xC0) !== 0x80 || (b2 & 0xC0) !== 0x80) return false;
      if (b0 === 0xE0 && b1 < 0xA0) return false;
      if (b0 === 0xED && b1 >= 0xA0) return false;
      i += 3;
    } else if (b0 >= 0xF0 && b0 <= 0xF4) {
      if (i + 3 >= buf.length) return false;
      const b1 = buf[i+1], b2 = buf[i+2], b3 = buf[i+3];
      if ((b1 & 0xC0) !== 0x80 || (b2 & 0xC0) !== 0x80 || (b3 & 0xC0) !== 0x80) return false;
      if (b0 === 0xF0 && b1 < 0x90) return false;
      if (b0 === 0xF4 && b1 >= 0x90) return false;
      i += 4;
    } else return false;
  }
  return true;
}

class KErr extends Error { constructor(code, offset) { super(); this.code = code; this.offset = offset; } }

function expandMask(mask, slotMap) {
  let out = 0n;
  for (let s = 0; s < 64; s++) if ((mask >> BigInt(s)) & 1n) out |= 1n << BigInt(slotMap[s]);
  return out;
}

function refVerify(spec, mpb, lim) {
  let gas = 0n;
  const maxSteps = BigInt(lim.maxSteps);
  const maxStack = lim.maxStack;
  const rc = {
    verdict: 0, error_code: 0, error_offset: 0, kernel_abi_version: 1,
    spec_hash: Buffer.alloc(32), theorem_hash: Buffer.alloc(32), proof_hash: Buffer.alloc(32),
    axiom_hashes: [], dependency_hashes: [], step_gas_used: 0, byte_size: mpb.length,
  };
  const fail = (code, off) => { throw new KErr(code, off); };
  const charge = (n, off) => {
    const bn = BigInt(n);
    if (bn > maxSteps - gas) fail(ERR.LIMIT_STEPS, off);
    gas += bn;
  };
  const rdUvar = (buf, st, limit = buf.length) => {
    let val = 0n, sh = 0n; const start = st.pos;
    for (let i = 0; i < 10; i++) {
      if (st.pos >= limit) fail(ERR.TRUNCATED, st.pos);
      const byte = buf[st.pos++];
      if (i === 9 && byte > 1) fail(ERR.NON_CANONICAL_VARINT, start);
      if (i > 0 && byte === 0) fail(ERR.NON_CANONICAL_VARINT, start);
      val |= BigInt(byte & 0x7F) << sh;
      if ((byte & 0x80) === 0) return val;
      sh += 7n;
    }
    fail(ERR.NON_CANONICAL_VARINT, start);
  };
  const checkSorted = (buf, st) => {
    const cntOff = st.pos;
    const cnt = rdUvar(buf, st);
    if (cnt > BigInt(Math.floor((buf.length - st.pos) / 32))) fail(ERR.TRUNCATED, cntOff);
    const n = Number(cnt); const arr = [];
    for (let i = 0; i < n; i++) {
      const off = st.pos + i * 32;
      charge(1, off);
      const h = buf.subarray(off, off + 32);
      if (i > 0) {
        const cmp = Buffer.compare(arr[i - 1], h);
        if (cmp === 0) fail(ERR.DUPLICATE_HASH, off);
        if (cmp > 0) fail(ERR.UNSORTED_TABLE, off);
      }
      arr.push(Buffer.from(h));
    }
    st.pos += n * 32;
    return arr;
  };

  try {
    if (spec.length === 0) fail(ERR.SPEC_REQUIRED, 0);
    if (mpb.length > lim.maxBytes || spec.length > lim.maxBytes) fail(ERR.LIMIT_BYTES, 0);
    rc.proof_hash = sha256(PREFIX, Buffer.from('PROF'), mpb);
    rc.spec_hash = sha256(PREFIX, Buffer.from('SPEC'), spec);

    if (mpb.length < 76) fail(ERR.TRUNCATED, mpb.length);
    if (!mpb.subarray(0, 4).equals(Buffer.from('MPB1'))) fail(ERR.BAD_MAGIC, 0);
    if (mpb.readUInt16LE(4) !== 1) fail(ERR.BAD_ABI_VERSION, 4);
    if (mpb.readUInt16LE(6) !== 0) fail(ERR.NONZERO_FLAGS, 6);
    rc.theorem_hash = Buffer.from(mpb.subarray(40, 72));
    if (!mpb.subarray(8, 40).equals(rc.spec_hash)) fail(ERR.SPEC_HASH_MISMATCH, 8);
    const mlen = mpb.readUInt32LE(72);
    if (mlen < 76 || mlen > mpb.length) fail(ERR.BAD_TOTAL_LEN, 72);
    if (mlen < mpb.length) fail(ERR.TRAILING_BYTES, mlen);

    const ms = { pos: 76 };
    const depHashes = checkSorted(mpb, ms);
    const axiomHashes = checkSorted(mpb, ms);
    const plen = rdUvar(mpb, ms);
    if (plen > BigInt(mpb.length - ms.pos)) fail(ERR.TRUNCATED, mpb.length);
    const proofStart = ms.pos, proofEnd = ms.pos + Number(plen);
    if (proofEnd < mpb.length) fail(ERR.TRAILING_BYTES, proofEnd);

    // Parse MSP1
    if (spec.length < 12) fail(ERR.TRUNCATED, spec.length);
    if (!spec.subarray(0, 4).equals(Buffer.from('MSP1'))) fail(ERR.BAD_MAGIC, 0);
    if (spec.readUInt16LE(4) !== 1) fail(ERR.BAD_ABI_VERSION, 4);
    if (spec.readUInt16LE(6) !== 0) fail(ERR.NONZERO_FLAGS, 6);
    const slen = spec.readUInt32LE(8);
    if (slen < 12 || slen > spec.length) fail(ERR.BAD_TOTAL_LEN, 8);
    if (slen < spec.length) fail(ERR.TRAILING_BYTES, slen);

    const ss = { pos: 12 };
    const dcntOff = ss.pos;
    const dcnt = rdUvar(spec, ss);
    if (dcnt === 0n) fail(ERR.TARGET_NOT_FOUND, dcntOff);
    const sorts = [], terms = [], stmts = [];
    let hasTarget = false, targetIdx = -1;

    const checkApp = (t, args, nodes, locals, off) => {
      if (args.length !== t.binders.length) fail(ERR.BAD_TERM_REF, off);
      const slotMap = new Array(64).fill(0); let usedBound = 0n;
      for (let i = 0; i < args.length; i++) {
        const p = t.binders[i], a = nodes[args[i]];
        if (a.sort !== p.sort) fail(ERR.SORT_MISMATCH, off);
        if (p.bound) {
          if (!a.isVar || a.id >= locals.length || !locals[a.id].bound) fail(ERR.BOUND_ARG_NOT_VAR, off);
          const ls = locals[a.id].slot;
          if ((usedBound >> BigInt(ls)) & 1n) fail(ERR.BOUND_VAR_COLLISION, off);
          usedBound |= 1n << BigInt(ls); slotMap[p.slot] = ls;
        }
      }
      let res = expandMask(t.retDeps, slotMap);
      for (let i = 0; i < args.length; i++) {
        const p = t.binders[i];
        if (!p.bound) {
          const allowed = expandMask(p.dep, slotMap);
          const forbidden = usedBound & ~allowed;
          const ad = nodes[args[i]].deps;
          if ((ad & forbidden) !== 0n) fail(ERR.DEP_DISJOINT_FAIL, off);
          res |= ad & ~allowed;
        }
      }
      return res;
    };

    const parseBinders = () => {
      const cntOff = ss.pos;
      const cntVal = rdUvar(spec, ss);
      if (cntVal > BigInt(Math.floor((spec.length - ss.pos) / 10))) fail(ERR.TRUNCATED, cntOff);
      const cnt = Number(cntVal);
      const out = []; let bcnt = 0, bmask = 0n;
      for (let i = 0; i < cnt; i++) {
        const boff = ss.pos;
        if (ss.pos >= spec.length) fail(ERR.TRUNCATED, boff);
        const isB = spec[ss.pos++]; if (isB > 1) fail(ERR.NON_CANONICAL_BOOL, boff);
        const soff = ss.pos; const sidx = Number(rdUvar(spec, ss));
        if (sidx >= sorts.length) fail(ERR.BAD_SORT_REF, soff);
        if (spec.length - ss.pos < 8) fail(ERR.TRUNCATED, ss.pos);
        const dmask = spec.readBigUInt64LE(ss.pos); ss.pos += 8;
        let slot = -1;
        if (isB) {
          if (sorts[sidx].flags & SORT_STRICT) fail(ERR.STRICT_SORT_BOUND, soff);
          if (dmask !== 0n) fail(ERR.BAD_DEP_MASK, ss.pos - 8);
          if (bcnt >= 64) fail(ERR.TOO_MANY_BOUND_VARS, boff);
          slot = bcnt; bmask |= 1n << BigInt(bcnt); bcnt++;
        } else if ((dmask & ~bmask) !== 0n) fail(ERR.BAD_DEP_MASK, ss.pos - 8);
        out.push({ bound: isB === 1, sort: sidx, slot, dep: dmask });
      }
      return { binders: out, bvars: bcnt, bmask };
    };

    const snodes = [];
    const parseExpr = (bnds) => {
      const ws = [];
      let root = -1;
      for (;;) {
        if (ws.length > 0 && ws[ws.length - 1].args.length === ws[ws.length - 1].argc) {
          const f = ws.pop();
          const t = terms[f.tidx];
          const deps = checkApp(t, f.args, snodes, bnds, ss.pos);
          const id = snodes.length;
          snodes.push({ sort: t.retSort, isVar: false, id: f.tidx, deps, args: f.args });
          if (ws.length === 0) { root = id; break; }
          ws[ws.length - 1].args.push(id); continue;
        }
        const eoff = ss.pos;
        if (ss.pos >= spec.length) fail(ERR.TRUNCATED, eoff);
        const tag = spec[ss.pos++]; charge(1, eoff);
        if (tag === 0) {
          const voff = ss.pos; const vidx = Number(rdUvar(spec, ss));
          if (vidx >= bnds.length) fail(ERR.BAD_VAR_REF, voff);
          const b = bnds[vidx]; const deps = b.bound ? (1n << BigInt(b.slot)) : b.dep;
          const id = snodes.length;
          snodes.push({ sort: b.sort, isVar: true, id: vidx, deps, args: [] });
          if (ws.length === 0) { root = id; break; }
          ws[ws.length - 1].args.push(id);
        } else if (tag === 1) {
          const toff = ss.pos; const tidx = Number(rdUvar(spec, ss));
          if (tidx >= terms.length) fail(ERR.BAD_TERM_REF, toff);
          const aoff = ss.pos; const argc = Number(rdUvar(spec, ss));
          if (argc !== terms[tidx].binders.length) fail(ERR.BAD_TERM_REF, aoff);
          if (BigInt(argc) > BigInt(Math.floor((spec.length - ss.pos) / 2))) fail(ERR.TRUNCATED, aoff);
          if (ws.length >= maxStack) fail(ERR.LIMIT_STACK, eoff);
          ws.push({ tidx, argc, args: [] });
        } else fail(ERR.BAD_TERM_KIND, eoff);
      }
      return root;
    };

    const shaBinders = (binders) => Buffer.concat([
      u32le(binders.length),
      ...binders.map(b => Buffer.concat([Buffer.from([b.bound ? 1 : 0]), sorts[b.sort].hash, u64le(b.dep)]))
    ]);
    const shaExpr = (root) => {
      const parts = []; const ws = [root];
      while (ws.length > 0) {
        const nd = snodes[ws.pop()];
        if (nd.isVar) parts.push(Buffer.from([0]), u32le(nd.id));
        else {
          parts.push(Buffer.from([1]), terms[nd.id].hash, u32le(nd.args.length));
          for (let i = nd.args.length - 1; i >= 0; i--) ws.push(nd.args[i]);
        }
      }
      return Buffer.concat(parts);
    };

    for (let di = 0n; di < dcnt; di++) {
      if (hasTarget) fail(ERR.BAD_DECL_ORDER, ss.pos);
      const doff = ss.pos;
      if (ss.pos >= spec.length) fail(ERR.TRUNCATED, doff);
      const kind = spec[ss.pos++]; charge(1, doff);
      if (kind === 1) {
        if (sorts.length >= 128) fail(ERR.TOO_MANY_SORTS, doff);
        if (ss.pos >= spec.length) fail(ERR.TRUNCATED, ss.pos);
        const fl = spec[ss.pos++]; if (fl & ~0x0F) fail(ERR.BAD_SORT_FLAGS, ss.pos - 1);
        const loff = ss.pos; const idlen = rdUvar(spec, ss);
        if (idlen > BigInt(spec.length - ss.pos)) fail(ERR.TRUNCATED, loff);
        const sid = spec.subarray(ss.pos, ss.pos + Number(idlen));
        if (!validUtf8NoNul(sid)) fail(ERR.BAD_UTF8, ss.pos);
        sorts.push({ flags: fl, hash: sha256(PREFIX, Buffer.from('SORT'), Buffer.from([fl]), u32le(sid.length), sid) });
        ss.pos += Number(idlen);
      } else if (kind === 2 || kind === 3) {
        const rsoff = ss.pos; const rsort = Number(rdUvar(spec, ss));
        if (rsort >= sorts.length) fail(ERR.BAD_SORT_REF, rsoff);
        if (spec.length - ss.pos < 8) fail(ERR.TRUNCATED, ss.pos);
        const rdoff = ss.pos; const rdeps = spec.readBigUInt64LE(ss.pos); ss.pos += 8;
        const { binders, bvars, bmask } = parseBinders();
        if ((rdeps & ~bmask) !== 0n) fail(ERR.BAD_DEP_MASK, rdoff);
        if (sorts[rsort].flags & SORT_PURE) {
          if (bvars !== 0 || binders.some(b => b.dep !== 0n)) fail(ERR.PURE_SORT_BINDER, doff);
        }
        if (kind === 2) {
          const loff = ss.pos; const tl = rdUvar(spec, ss);
          if (tl > BigInt(spec.length - ss.pos)) fail(ERR.TRUNCATED, loff);
          const tag = spec.subarray(ss.pos, ss.pos + Number(tl));
          if (!validUtf8NoNul(tag)) fail(ERR.BAD_UTF8, ss.pos);
          const hash = sha256(PREFIX, Buffer.from('TERM'), sorts[rsort].hash, u64le(rdeps), shaBinders(binders), u32le(tag.length), tag);
          terms.push({ kind: 0, retSort: rsort, retDeps: rdeps, binders, dummies: [], body: -1, hash });
          ss.pos += Number(tl);
        } else {
          const dcoff = ss.pos; const dval = rdUvar(spec, ss);
          if (dval > BigInt(spec.length - ss.pos)) fail(ERR.TRUNCATED, dcoff);
          const dnum = Number(dval);
          if (bvars + dnum > 64) fail(ERR.TOO_MANY_BOUND_VARS, dcoff);
          const dummies = []; const ext = binders.slice(); let dmask = 0n;
          for (let j = 0; j < dnum; j++) {
            const dsoff = ss.pos; const ds = Number(rdUvar(spec, ss));
            if (ds >= sorts.length) fail(ERR.BAD_SORT_REF, dsoff);
            if (sorts[ds].flags & (SORT_STRICT | SORT_FREE)) fail(ERR.DEF_BAD_DUMMY, dsoff);
            dummies.push(ds);
            ext.push({ bound: true, sort: ds, slot: bvars + j, dep: 0n });
            dmask |= 1n << BigInt(bvars + j);
          }
          const bodyOff = ss.pos; const body = parseExpr(ext);
          if (snodes[body].sort !== rsort) fail(ERR.SORT_MISMATCH, bodyOff);
          if ((snodes[body].deps & dmask) !== 0n) fail(ERR.DEF_BAD_DUMMY, bodyOff);
          if ((snodes[body].deps & ~rdeps) !== 0n) fail(ERR.BAD_DEP_MASK, bodyOff);
          const hash = sha256(PREFIX, Buffer.from('DEFF'), sorts[rsort].hash, u64le(rdeps), shaBinders(binders), u32le(dummies.length), ...dummies.map(s => sorts[s].hash), shaExpr(body));
          terms.push({ kind: 1, retSort: rsort, retDeps: rdeps, binders, dummies, body, hash });
        }
      } else if (kind === 4 || kind === 5 || kind === 6) {
        const { binders, bvars } = parseBinders();
        const hcoff = ss.pos; const hval = rdUvar(spec, ss);
        if (hval > BigInt(Math.floor((spec.length - ss.pos) / 2))) fail(ERR.TRUNCATED, hcoff);
        const hc = Number(hval);
        const hyps = [];
        for (let j = 0; j < hc; j++) {
          const hp = ss.pos; const hn = parseExpr(binders);
          if (!(sorts[snodes[hn].sort].flags & SORT_PROVABLE)) fail(ERR.NOT_PROVABLE_SORT, hp);
          hyps.push(hn);
        }
        const cp = ss.pos; const cn = parseExpr(binders);
        if (!(sorts[snodes[cn].sort].flags & SORT_PROVABLE)) fail(ERR.NOT_PROVABLE_SORT, cp);
        const hash = sha256(PREFIX, Buffer.from(kind === 4 ? 'AXIO' : 'THRM'), shaBinders(binders), u32le(hc), ...hyps.map(shaExpr), shaExpr(cn));
        if (kind === 6) { targetIdx = stmts.length; hasTarget = true; }
        stmts.push({ kind, binders, bvars, hyps, concl: cn, hash });
      } else fail(ERR.BAD_DECL_KIND, doff);
    }
    if (ss.pos !== spec.length) fail(ERR.TRAILING_BYTES, ss.pos);
    if (!hasTarget) fail(ERR.TARGET_NOT_FOUND, ss.pos);
    if (!stmts[targetIdx].hash.equals(mpb.subarray(40, 72))) fail(ERR.THM_HASH_MISMATCH, 40);

    // Proof execution with hash-consing
    const pnodes = []; const pmap = new Map();
    const tgt = stmts[targetIdx];
    const locals = tgt.binders.map(b => ({ ...b }));
    let localBound = tgt.bvars;

    const internVar = (vi, off) => {
      if (vi >= locals.length) fail(ERR.BAD_VAR_REF, off);
      const lv = locals[vi]; const deps = lv.bound ? (1n << BigInt(lv.slot)) : lv.dep;
      const key = `V:${lv.sort}:${vi}:${deps}`;
      if (pmap.has(key)) return pmap.get(key);
      const id = pnodes.length;
      pnodes.push({ sort: lv.sort, isVar: true, id: vi, deps, args: [] });
      pmap.set(key, id); return id;
    };
    const internApp = (tidx, args, off) => {
      if (tidx >= terms.length) fail(ERR.BAD_TERM_REF, off);
      const t = terms[tidx];
      const deps = checkApp(t, args, pnodes, locals, off);
      const key = `A:${t.retSort}:${tidx}:${deps}:${args.join(',')}`;
      if (pmap.has(key)) return pmap.get(key);
      const id = pnodes.length;
      pnodes.push({ sort: t.retSort, isVar: false, id: tidx, deps, args: args.slice() });
      pmap.set(key, id); return id;
    };
    const substSpec = (root, sub, memo, off) => {
      if (memo.has(root)) { charge(1, off); return memo.get(root); }
      const ws = [{ node: root, stage: 0 }];
      while (ws.length > 0) {
        const f = ws.pop(); const nd = snodes[f.node];
        if (f.stage === 0) {
          if (memo.has(f.node)) { charge(1, off); continue; }
          if (nd.isVar) { charge(1, off); memo.set(f.node, sub[nd.id]); }
          else {
            if (ws.length >= maxStack) fail(ERR.LIMIT_STACK, off);
            ws.push({ node: f.node, stage: 1 });
            for (let i = nd.args.length - 1; i >= 0; i--) {
              const ch = nd.args[i];
              if (memo.has(ch)) charge(1, off);
              else {
                if (ws.length >= maxStack) fail(ERR.LIMIT_STACK, off);
                ws.push({ node: ch, stage: 0 });
              }
            }
          }
        } else {
          charge(1 + nd.args.length, off);
          if (nd.args.length > maxStack) fail(ERR.LIMIT_STACK, off);
          const a = nd.args.map(ch => memo.get(ch));
          memo.set(f.node, internApp(nd.id, a, off));
        }
      }
      return memo.get(root);
    };

    const tgtSub = tgt.binders.map((_, i) => internVar(i, proofStart));
    const targetHyps = tgt.hyps.map(h => substSpec(h, tgtSub, new Map(), proofStart));
    const targetConcl = substSpec(tgt.concl, tgtSub, new Map(), proofStart);

    const depUsed = new Array(depHashes.length).fill(false);
    const axUsed = new Array(axiomHashes.length).fill(false);
    const findH = (arr, h) => arr.findIndex(x => x.equals(h));
    const exprStk = [], proofStk = [], convStk = [], exprHeap = [], proofHeap = [];
    const ps = { pos: proofStart };
    let sawEnd = false;

    while (ps.pos < proofEnd) {
      const opOff = ps.pos; const op = mpb[ps.pos++];
      if (op === 0x01) {
        charge(1, opOff); const soff = ps.pos; const si = Number(rdUvar(mpb, ps, proofEnd));
        if (si >= sorts.length) fail(ERR.BAD_SORT_REF, soff);
        if (sorts[si].flags & SORT_STRICT) fail(ERR.STRICT_SORT_BOUND, soff);
        if (sorts[si].flags & SORT_FREE) fail(ERR.DEF_BAD_DUMMY, soff);
        if (localBound >= 64) fail(ERR.TOO_MANY_BOUND_VARS, opOff);
        locals.push({ bound: true, sort: si, slot: localBound++, dep: 0n });
      } else if (op === 0x02) {
        charge(1, opOff); const voff = ps.pos; const vi = Number(rdUvar(mpb, ps, proofEnd));
        if (vi >= locals.length) fail(ERR.BAD_VAR_REF, voff);
        if (exprStk.length >= maxStack) fail(ERR.LIMIT_STACK, opOff);
        exprStk.push(internVar(vi, opOff));
      } else if (op === 0x03) {
        const toff = ps.pos; const ti = Number(rdUvar(mpb, ps, proofEnd));
        if (ti >= terms.length) fail(ERR.BAD_TERM_REF, toff);
        const ar = terms[ti].binders.length; charge(1 + ar, opOff);
        if (exprStk.length < ar) fail(ERR.STACK_UNDERFLOW, opOff);
        const args = exprStk.splice(exprStk.length - ar, ar);
        if (exprStk.length >= maxStack) fail(ERR.LIMIT_STACK, opOff);
        exprStk.push(internApp(ti, args, opOff));
      } else if (op === 0x04) {
        charge(1, opOff); if (exprStk.length === 0) fail(ERR.STACK_UNDERFLOW, opOff);
        exprHeap.push({ id: exprStk.pop(), used: false });
      } else if (op === 0x05) {
        charge(1, opOff); const loff = ps.pos; const sl = Number(rdUvar(mpb, ps, proofEnd));
        if (sl >= exprHeap.length) fail(ERR.BAD_HEAP_REF, loff);
        if (exprStk.length >= maxStack) fail(ERR.LIMIT_STACK, opOff);
        exprHeap[sl].used = true; exprStk.push(exprHeap[sl].id);
      } else if (op === 0x06) {
        charge(1, opOff); const hoff = ps.pos; const hi = Number(rdUvar(mpb, ps, proofEnd));
        if (hi >= targetHyps.length) fail(ERR.BAD_HYP_REF, hoff);
        if (proofStk.length >= maxStack) fail(ERR.LIMIT_STACK, opOff);
        proofStk.push(targetHyps[hi]);
      } else if (op === 0x07) {
        charge(1, opOff); if (proofStk.length === 0) fail(ERR.STACK_UNDERFLOW, opOff);
        proofHeap.push({ id: proofStk.pop(), used: false });
      } else if (op === 0x08) {
        charge(1, opOff); const loff = ps.pos; const sl = Number(rdUvar(mpb, ps, proofEnd));
        if (sl >= proofHeap.length) fail(ERR.BAD_HEAP_REF, loff);
        if (proofStk.length >= maxStack) fail(ERR.LIMIT_STACK, opOff);
        proofHeap[sl].used = true; proofStk.push(proofHeap[sl].id);
      } else if (op === 0x09 || op === 0x0A) {
        const isAx = op === 0x09; const want = isAx ? 4 : 5;
        const errU = isAx ? ERR.UNDECLARED_AXIOM : ERR.UNDECLARED_DEP;
        const soff = ps.pos; const si = Number(rdUvar(mpb, ps, proofEnd));
        if (si >= stmts.length || stmts[si].kind !== want) fail(errU, soff);
        const st = stmts[si];
        const hidx = findH(isAx ? axiomHashes : depHashes, st.hash);
        if (hidx < 0) fail(errU, soff);
        if (isAx) axUsed[hidx] = true; else depUsed[hidx] = true;
        charge(2 + st.binders.length + st.hyps.length, opOff);
        if (exprStk.length < st.binders.length || proofStk.length < st.hyps.length) fail(ERR.STACK_UNDERFLOW, opOff);
        const sub = exprStk.slice(exprStk.length - st.binders.length);
        const slotMap = new Array(64).fill(0); let usedBound = 0n;
        for (let i = 0; i < st.binders.length; i++) {
          const p = st.binders[i], a = pnodes[sub[i]];
          if (a.sort !== p.sort) fail(ERR.SORT_MISMATCH, opOff);
          if (p.bound) {
            if (!a.isVar || a.id >= locals.length || !locals[a.id].bound) fail(ERR.BOUND_ARG_NOT_VAR, opOff);
            const ls = locals[a.id].slot;
            if ((usedBound >> BigInt(ls)) & 1n) fail(ERR.BOUND_VAR_COLLISION, opOff);
            usedBound |= 1n << BigInt(ls); slotMap[p.slot] = ls;
          }
        }
        for (let i = 0; i < st.binders.length; i++) {
          const p = st.binders[i];
          if (!p.bound) {
            const forbidden = usedBound & ~expandMask(p.dep, slotMap);
            if ((pnodes[sub[i]].deps & forbidden) !== 0n) fail(ERR.DEP_DISJOINT_FAIL, opOff);
          }
        }
        const pbase = proofStk.length - st.hyps.length;
        const memo = new Map();
        for (let j = 0; j < st.hyps.length; j++) {
          if (proofStk[pbase + j] !== substSpec(st.hyps[j], sub, memo, opOff)) fail(ERR.HYP_MISMATCH, opOff);
        }
        const conclId = substSpec(st.concl, sub, memo, opOff);
        exprStk.length -= st.binders.length; proofStk.length = pbase;
        if (proofStk.length >= maxStack) fail(ERR.LIMIT_STACK, opOff);
        proofStk.push(conclId);
      } else if (op === 0x0B) {
        charge(2, opOff); if (exprStk.length === 0 || proofStk.length === 0) fail(ERR.STACK_UNDERFLOW, opOff);
        const te = exprStk.pop(), pp = proofStk.pop();
        if (!(sorts[pnodes[te].sort].flags & SORT_PROVABLE)) fail(ERR.NOT_PROVABLE_SORT, opOff);
        if (pnodes[te].sort !== pnodes[pp].sort) fail(ERR.SORT_MISMATCH, opOff);
        if (convStk.length >= maxStack) fail(ERR.LIMIT_STACK, opOff);
        proofStk.push(te); convStk.push({ lhs: pp, rhs: te });
      } else if (op === 0x0C) {
        charge(1, opOff); if (convStk.length === 0) fail(ERR.STACK_UNDERFLOW, opOff);
        const cv = convStk.pop(); if (cv.lhs !== cv.rhs) fail(ERR.CONV_MISMATCH, opOff);
      } else if (op === 0x0D) {
        charge(1, opOff); if (convStk.length === 0) fail(ERR.STACK_UNDERFLOW, opOff);
        const cv = convStk[convStk.length - 1]; [cv.lhs, cv.rhs] = [cv.rhs, cv.lhs];
      } else if (op === 0x0E) {
        charge(2, opOff); if (exprStk.length === 0 || convStk.length === 0) fail(ERR.STACK_UNDERFLOW, opOff);
        const mid = exprStk.pop(), cv = convStk.pop();
        if (pnodes[mid].sort !== pnodes[cv.lhs].sort) fail(ERR.SORT_MISMATCH, opOff);
        if (convStk.length + 2 > maxStack) fail(ERR.LIMIT_STACK, opOff);
        convStk.push({ lhs: mid, rhs: cv.rhs }, { lhs: cv.lhs, rhs: mid });
      } else if (op === 0x0F) {
        if (convStk.length === 0) fail(ERR.STACK_UNDERFLOW, opOff);
        const cv = convStk.pop(); const l = pnodes[cv.lhs], r = pnodes[cv.rhs];
        if (l.isVar || r.isVar || l.id !== r.id) fail(ERR.CONV_MISMATCH, opOff);
        charge(1 + l.args.length, opOff);
        if (convStk.length + l.args.length > maxStack) fail(ERR.LIMIT_STACK, opOff);
        for (let i = l.args.length - 1; i >= 0; i--) convStk.push({ lhs: l.args[i], rhs: r.args[i] });
      } else if (op === 0x10) {
        const dcoff = ps.pos; const dc = Number(rdUvar(mpb, ps, proofEnd));
        charge(2 + dc, opOff); if (convStk.length === 0) fail(ERR.STACK_UNDERFLOW, opOff);
        const cv = convStk.pop(); const l = pnodes[cv.lhs];
        if (l.isVar || terms[l.id].kind !== 1) fail(ERR.CONV_NOT_DEF, opOff);
        const d = terms[l.id]; if (dc !== d.dummies.length) fail(ERR.BAD_DUMMY_COUNT, dcoff);
        if (exprStk.length + d.binders.length + dc > maxStack) fail(ERR.LIMIT_STACK, opOff);
        let argBound = 0n, argFree = 0n; const sub = [];
        for (let i = 0; i < d.binders.length; i++) {
          const aid = l.args[i]; const an = pnodes[aid];
          if (d.binders[i].bound) argBound |= 1n << BigInt(locals[an.id].slot);
          argFree |= an.deps; sub.push(aid);
        }
        let seen = 0n;
        for (let j = 0; j < dc; j++) {
          const dvoff = ps.pos; const dv = Number(rdUvar(mpb, ps, proofEnd));
          if (dv >= locals.length) fail(ERR.BAD_VAR_REF, dvoff);
          const lv = locals[dv];
          if (!lv.bound) fail(ERR.BOUND_ARG_NOT_VAR, dvoff);
          if (lv.sort !== d.dummies[j]) fail(ERR.SORT_MISMATCH, dvoff);
          const dbit = 1n << BigInt(lv.slot);
          if (seen & dbit) fail(ERR.BOUND_VAR_COLLISION, dvoff);
          if ((argBound & dbit) || (argFree & dbit)) fail(ERR.DUMMY_CAPTURE, dvoff);
          seen |= dbit; sub.push(internVar(dv, dvoff));
        }
        const unfolded = substSpec(d.body, sub, new Map(), opOff);
        convStk.push({ lhs: unfolded, rhs: cv.rhs });
      } else if (op === 0x11) {
        charge(1, opOff);
        if (ps.pos !== proofEnd) fail(ERR.TRAILING_BYTES, ps.pos);
        if (exprStk.length !== 0) fail(ERR.STACK_RESIDUAL, opOff);
        if (convStk.length !== 0) fail(ERR.CONV_OPEN, opOff);
        if (proofStk.length !== 1) fail(ERR.STACK_RESIDUAL, opOff);
        if (proofStk[0] !== targetConcl) fail(ERR.CONCL_MISMATCH, opOff);
        if (depUsed.some(u => !u)) fail(ERR.UNUSED_DEP, opOff);
        if (axUsed.some(u => !u)) fail(ERR.UNUSED_AXIOM, opOff);
        if (exprHeap.some(h => !h.used) || proofHeap.some(h => !h.used)) fail(ERR.UNUSED_HEAP_SLOT, opOff);
        sawEnd = true; break;
      } else fail(ERR.UNKNOWN_OPCODE, opOff);
    }
    if (!sawEnd) fail(ERR.TRUNCATED, proofEnd);

    rc.verdict = 1; rc.error_code = 0; rc.error_offset = 0;
    rc.axiom_hashes = axiomHashes; rc.dependency_hashes = depHashes;
    rc.step_gas_used = Number(gas);
  } catch (e) {
    if (!(e instanceof KErr)) throw e;
    rc.verdict = 0; rc.error_code = e.code; rc.error_offset = e.offset; rc.step_gas_used = Number(gas);
  }
  return rc;
}

module.exports = { ERR, refVerify };
