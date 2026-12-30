'use strict';
const crypto = require('crypto');

const PREFIX = Buffer.concat([Buffer.from('MATHLANG', 'ascii'), Buffer.from([1])]);
const SORT_PROVABLE = 1, SORT_STRICT = 2, SORT_FREE = 4, SORT_PURE = 8;

const OP = {
  DECL_DUMMY: 0x01, PUSH_VAR: 0x02, PUSH_TERM: 0x03, STORE_EXPR: 0x04,
  LOAD_EXPR: 0x05, PUSH_HYP: 0x06, STORE_PROOF: 0x07, LOAD_PROOF: 0x08,
  APPLY_AXIOM: 0x09, APPLY_THM: 0x0A, CAST_CONV: 0x0B, CONV_REFL: 0x0C,
  CONV_SYM: 0x0D, CONV_TRANS: 0x0E, CONV_CONG: 0x0F, CONV_UNFOLD: 0x10,
  END_PROOF: 0x11,
};

function u16le(v) { const b = Buffer.alloc(2); b.writeUInt16LE(v, 0); return b; }
function u32le(v) { const b = Buffer.alloc(4); b.writeUInt32LE(v >>> 0, 0); return b; }
function u64le(v) { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(v), 0); return b; }
function uvar(v) {
  let x = BigInt(v); const out = [];
  do { let byte = Number(x & 0x7Fn); x >>= 7n; if (x > 0n) byte |= 0x80; out.push(byte); } while (x > 0n);
  return Buffer.from(out);
}
function lp(str) {
  const s = Buffer.isBuffer(str) ? str : Buffer.from(str, 'utf8');
  return Buffer.concat([uvar(s.length), s]);
}
function shaLp(buf) {
  return Buffer.concat([u32le(buf.length), buf]);
}
function sha256(...parts) {
  const h = crypto.createHash('sha256');
  for (const p of parts) h.update(p);
  return h.digest();
}

function encBinderBin(b) {
  return Buffer.concat([Buffer.from([b.bound ? 1 : 0]), uvar(b.sort), u64le(b.dep || 0n)]);
}
function encExprBin(e) {
  if (e.v !== undefined) return Buffer.concat([Buffer.from([0]), uvar(e.v)]);
  const parts = [Buffer.from([1]), uvar(e.t), uvar(e.a.length)];
  for (const ch of e.a) parts.push(encExprBin(ch));
  return Buffer.concat(parts);
}
function V(i) { return { v: i }; }
function T(idx, ...args) { return { t: idx, a: args }; }

class SpecBuilder {
  constructor() {
    this.decls = [];
    this.sorts = [];
    this.terms = [];
    this.stmts = [];
  }
  addSort(id, flags = 0) {
    const idx = this.sorts.length;
    const hash = sha256(PREFIX, Buffer.from('SORT'), Buffer.from([flags]), shaLp(Buffer.from(id, 'utf8')));
    this.sorts.push({ flags, id, hash });
    this.decls.push(Buffer.concat([Buffer.from([1, flags]), lp(id)]));
    return idx;
  }
  _shaBinders(binders) {
    const parts = [u32le(binders.length)];
    for (const b of binders) {
      parts.push(Buffer.from([b.bound ? 1 : 0]), this.sorts[b.sort].hash, u64le(b.dep || 0n));
    }
    return Buffer.concat(parts);
  }
  _shaExpr(e) {
    if (e.v !== undefined) return Buffer.concat([Buffer.from([0]), u32le(e.v)]);
    const parts = [Buffer.from([1]), this.terms[e.t].hash, u32le(e.a.length)];
    for (const ch of e.a) parts.push(this._shaExpr(ch));
    return Buffer.concat(parts);
  }
  addPrimTerm(retSort, binders, tag, retDeps = 0n) {
    const idx = this.terms.length;
    const hash = sha256(
      PREFIX, Buffer.from('TERM'), this.sorts[retSort].hash, u64le(retDeps),
      this._shaBinders(binders), shaLp(Buffer.from(tag, 'utf8'))
    );
    this.terms.push({ kind: 0, retSort, retDeps, binders, hash });
    this.decls.push(Buffer.concat([
      Buffer.from([2]), uvar(retSort), u64le(retDeps), uvar(binders.length),
      ...binders.map(encBinderBin), lp(tag)
    ]));
    return idx;
  }
  addDef(retSort, binders, dummies, body, retDeps = 0n) {
    const idx = this.terms.length;
    const hash = sha256(
      PREFIX, Buffer.from('DEFF'), this.sorts[retSort].hash, u64le(retDeps),
      this._shaBinders(binders), u32le(dummies.length),
      ...dummies.map(ds => this.sorts[ds].hash), this._shaExpr(body)
    );
    this.terms.push({ kind: 1, retSort, retDeps, binders, dummies, body, hash });
    this.decls.push(Buffer.concat([
      Buffer.from([3]), uvar(retSort), u64le(retDeps), uvar(binders.length),
      ...binders.map(encBinderBin), uvar(dummies.length), ...dummies.map(uvar), encExprBin(body)
    ]));
    return idx;
  }
  _addStmt(kind, binders, hyps, concl) {
    const idx = this.stmts.length;
    const tag = kind === 4 ? 'AXIO' : 'THRM';
    const hash = sha256(
      PREFIX, Buffer.from(tag), this._shaBinders(binders), u32le(hyps.length),
      ...hyps.map(h => this._shaExpr(h)), this._shaExpr(concl)
    );
    this.stmts.push({ kind, binders, hyps, concl, hash });
    this.decls.push(Buffer.concat([
      Buffer.from([kind]), uvar(binders.length), ...binders.map(encBinderBin),
      uvar(hyps.length), ...hyps.map(encExprBin), encExprBin(concl)
    ]));
    return idx;
  }
  addAxiom(binders, hyps, concl) { return this._addStmt(4, binders, hyps, concl); }
  addImport(binders, hyps, concl) { return this._addStmt(5, binders, hyps, concl); }
  addTarget(binders, hyps, concl) { return this._addStmt(6, binders, hyps, concl); }
  build() {
    const body = Buffer.concat([uvar(this.decls.length), ...this.decls]);
    const total = 12 + body.length;
    return Buffer.concat([Buffer.from('MSP1'), u16le(1), u16le(0), u32le(total), body]);
  }
}

function sortUniqueHashes(hashes) {
  const uniq = [];
  const sorted = hashes.slice().sort(Buffer.compare);
  for (const h of sorted) {
    if (uniq.length === 0 || Buffer.compare(uniq[uniq.length - 1], h) !== 0) uniq.push(h);
  }
  return uniq;
}

function buildMpb(specBytes, theoremHash, depHashes, axiomHashes, proofBytes, opts = {}) {
  const specHash = opts.specHash || sha256(PREFIX, Buffer.from('SPEC'), specBytes);
  const thmHash = opts.theoremHash || theoremHash;
  const deps = opts.rawDeps ? depHashes : sortUniqueHashes(depHashes);
  const axs = opts.rawAxioms ? axiomHashes : sortUniqueHashes(axiomHashes);
  const body = Buffer.concat([
    uvar(deps.length), ...deps,
    uvar(axs.length), ...axs,
    uvar(proofBytes.length), proofBytes
  ]);
  const total = opts.totalLen !== undefined ? opts.totalLen : (76 + body.length);
  const hdr = Buffer.concat([
    Buffer.from(opts.magic || 'MPB1'),
    u16le(opts.abiVersion !== undefined ? opts.abiVersion : 1),
    u16le(opts.flags || 0),
    specHash, thmHash, u32le(total)
  ]);
  return opts.trailing ? Buffer.concat([hdr, body, opts.trailing]) : Buffer.concat([hdr, body]);
}

function encOps(...items) {
  const out = [];
  for (const it of items) {
    if (Buffer.isBuffer(it)) out.push(it);
    else if (typeof it === 'number') out.push(Buffer.from([it]));
    else out.push(uvar(it));
  }
  return Buffer.concat(out);
}

module.exports = {
  PREFIX, SORT_PROVABLE, SORT_STRICT, SORT_FREE, SORT_PURE, OP,
  u16le, u32le, u64le, uvar, lp, sha256, V, T, SpecBuilder, buildMpb, encOps,
};
