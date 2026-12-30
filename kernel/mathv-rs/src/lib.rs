//! libmathv-rs — Independent MathLang Layer 0 Frozen Kernel (no_std compatible).
//! Zero heap allocation, zero file I/O, zero recursion, arena hash-consing,
//! direct-only axiom/dependency receipts matching `kernel/include/mathv_abi.h`.
#![cfg_attr(not(feature = "std"), no_std)]

mod sha256;

use core::ffi::c_char;
use core::mem::size_of;
use sha256::Sha256;

pub const MATHV_ABI_VERSION: u32 = 1;
pub const MATHV_HASH_LEN: usize = 32;
pub const MATHV_MPB_HEADER_LEN: usize = 76;
pub const MATHV_MSP_HEADER_LEN: usize = 12;
pub const MATHV_MAX_SORTS: usize = 128;
pub const MATHV_MAX_BOUND_VARS: usize = 64;
pub const MATHV_KERNEL_RUST: u32 = 2;

pub const MATHV_VERDICT_REJECT: i32 = 0;
pub const MATHV_VERDICT_ACCEPT: i32 = 1;

pub const MATHV_SORT_PROVABLE: u8 = 1 << 0;
pub const MATHV_SORT_STRICT: u8 = 1 << 1;
pub const MATHV_SORT_FREE: u8 = 1 << 2;
pub const MATHV_SORT_PURE: u8 = 1 << 3;
pub const MATHV_SORT_VALID_MASK: u8 = 0x0F;

pub const MATHV_OK: i32 = 0;
pub const MATHV_ERR_NULL_ARG: i32 = 1;
pub const MATHV_ERR_LIMIT_BYTES: i32 = 2;
pub const MATHV_ERR_LIMIT_STEPS: i32 = 3;
pub const MATHV_ERR_LIMIT_STACK: i32 = 4;
pub const MATHV_ERR_LIMIT_ARENA: i32 = 5;
pub const MATHV_ERR_OUTPUT_CAP: i32 = 6;
pub const MATHV_ERR_SPEC_REQUIRED: i32 = 7;
pub const MATHV_ERR_TRUNCATED: i32 = 20;
pub const MATHV_ERR_BAD_MAGIC: i32 = 21;
pub const MATHV_ERR_BAD_ABI_VERSION: i32 = 22;
pub const MATHV_ERR_NONZERO_FLAGS: i32 = 23;
pub const MATHV_ERR_BAD_TOTAL_LEN: i32 = 24;
pub const MATHV_ERR_TRAILING_BYTES: i32 = 25;
pub const MATHV_ERR_NON_CANONICAL_VARINT: i32 = 26;
pub const MATHV_ERR_BAD_UTF8: i32 = 27;
pub const MATHV_ERR_UNSORTED_TABLE: i32 = 28;
pub const MATHV_ERR_DUPLICATE_HASH: i32 = 29;
pub const MATHV_ERR_RESERVED_BITS: i32 = 30;
pub const MATHV_ERR_UNKNOWN_OPCODE: i32 = 31;
pub const MATHV_ERR_SPEC_HASH_MISMATCH: i32 = 40;
pub const MATHV_ERR_THM_HASH_MISMATCH: i32 = 41;
pub const MATHV_ERR_TOO_MANY_SORTS: i32 = 42;
pub const MATHV_ERR_BAD_SORT_FLAGS: i32 = 43;
pub const MATHV_ERR_BAD_SORT_REF: i32 = 44;
pub const MATHV_ERR_BAD_TERM_KIND: i32 = 45;
pub const MATHV_ERR_BAD_TERM_REF: i32 = 46;
pub const MATHV_ERR_TOO_MANY_BOUND_VARS: i32 = 47;
pub const MATHV_ERR_BAD_DEP_MASK: i32 = 48;
pub const MATHV_ERR_UNDECLARED_AXIOM: i32 = 49;
pub const MATHV_ERR_UNDECLARED_DEP: i32 = 50;
pub const MATHV_ERR_UNUSED_AXIOM: i32 = 51;
pub const MATHV_ERR_UNUSED_DEP: i32 = 52;
pub const MATHV_ERR_BAD_DECL_ORDER: i32 = 53;
pub const MATHV_ERR_DEF_BAD_DUMMY: i32 = 55;
pub const MATHV_ERR_BAD_DECL_KIND: i32 = 56;
pub const MATHV_ERR_STACK_UNDERFLOW: i32 = 60;
pub const MATHV_ERR_STACK_RESIDUAL: i32 = 61;
pub const MATHV_ERR_BAD_VAR_REF: i32 = 62;
pub const MATHV_ERR_BAD_HYP_REF: i32 = 63;
pub const MATHV_ERR_BAD_HEAP_REF: i32 = 64;
pub const MATHV_ERR_UNUSED_HEAP_SLOT: i32 = 65;
pub const MATHV_ERR_SORT_MISMATCH: i32 = 66;
pub const MATHV_ERR_STRICT_SORT_BOUND: i32 = 67;
pub const MATHV_ERR_BOUND_ARG_NOT_VAR: i32 = 68;
pub const MATHV_ERR_BOUND_VAR_COLLISION: i32 = 69;
pub const MATHV_ERR_DEP_DISJOINT_FAIL: i32 = 70;
pub const MATHV_ERR_HYP_MISMATCH: i32 = 71;
pub const MATHV_ERR_NOT_PROVABLE_SORT: i32 = 72;
pub const MATHV_ERR_CONV_MISMATCH: i32 = 73;
pub const MATHV_ERR_CONV_NOT_DEF: i32 = 74;
pub const MATHV_ERR_CONV_OPEN: i32 = 76;
pub const MATHV_ERR_CONCL_MISMATCH: i32 = 77;
pub const MATHV_ERR_BAD_DUMMY_COUNT: i32 = 78;
pub const MATHV_ERR_DUMMY_CAPTURE: i32 = 79;
pub const MATHV_ERR_TARGET_NOT_FOUND: i32 = 81;
pub const MATHV_ERR_NON_CANONICAL_BOOL: i32 = 82;
pub const MATHV_ERR_PURE_SORT_BINDER: i32 = 83;

const ID_NONE: u32 = u32::MAX;
const DECL_SORT: u8 = 1;
const DECL_PRIM_TERM: u8 = 2;
const DECL_DEF: u8 = 3;
const DECL_AXIOM: u8 = 4;
const DECL_IMPORT_THM: u8 = 5;
const DECL_TARGET_THM: u8 = 6;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct VerifyLimits {
    pub max_bytes: u64,
    pub max_steps: u64,
    pub max_stack_depth: u32,
    pub _reserved: u32,
    pub max_arena_bytes: u64,
}

#[repr(C)]
pub struct VerifyReceipt {
    pub verdict: i32,
    pub error_code: i32,
    pub kernel_abi_version: u32,
    pub kernel_id: u32,
    pub error_offset: u64,
    pub spec_hash: [u8; 32],
    pub theorem_hash: [u8; 32],
    pub proof_hash: [u8; 32],
    pub axiom_hashes: *mut [u8; 32],
    pub axiom_hashes_cap: u32,
    pub axiom_hashes_len: u32,
    pub dependency_hashes: *mut [u8; 32],
    pub dependency_hashes_cap: u32,
    pub dependency_hashes_len: u32,
    pub step_gas_used: u64,
    pub byte_size: u64,
}

#[derive(Clone, Copy)]
struct SortRec { flags: u8, hash: [u8; 32] }
#[derive(Clone, Copy)]
struct BinderRec { is_bound: u8, sort_idx: u16, slot: i8, dep_mask: u64 }
#[derive(Clone, Copy)]
struct TermRec {
    kind: u8, hash: [u8; 32], ret_sort: u16, ret_deps: u64,
    binder_off: u32, binder_count: u32, dummy_off: u32, dummy_count: u32, body_node: u32,
}
#[derive(Clone, Copy)]
struct StmtRec {
    kind: u8, hash: [u8; 32],
    binder_off: u32, binder_count: u32, hyp_off: u32, hyp_count: u32, concl_node: u32,
    bound_count: u32,
}
#[derive(Clone, Copy)]
struct NodeRec {
    sort_idx: u16, is_var: u8, id: u32, deps: u64, arg_off: u32, arg_count: u32,
}
#[derive(Clone, Copy)]
struct ConvItem { lhs: u32, rhs: u32 }
#[derive(Clone, Copy)]
struct HeapSlot { id: u32, used: u8 }
#[derive(Clone, Copy)]
struct ParseFrame { term_idx: u32, arg_count: u32, filled: u32, args_off: u32 }
#[derive(Clone, Copy)]
struct SubFrame { node: u32, stage: u8 }

struct Arena<'a> {
    buf: &'a mut [u8],
    pos: usize,
}

impl<'a> Arena<'a> {
    fn alloc_slice<T: Copy + Default>(&mut self, count: usize, off: u64) -> Result<&'a mut [T], (i32, u64)> {
        let align = core::mem::align_of::<T>().max(8);
        let base_addr = self.buf.as_ptr() as usize;
        let cur = base_addr.checked_add(self.pos).ok_or((MATHV_ERR_LIMIT_ARENA, off))?;
        let aligned = (cur.checked_add(align - 1).ok_or((MATHV_ERR_LIMIT_ARENA, off))?) & !(align - 1);
        let delta = aligned - base_addr;
        let bytes = count.checked_mul(size_of::<T>()).ok_or((MATHV_ERR_LIMIT_ARENA, off))?;
        let end = delta.checked_add(bytes).ok_or((MATHV_ERR_LIMIT_ARENA, off))?;
        if end > self.buf.len() { return Err((MATHV_ERR_LIMIT_ARENA, off)); }
        self.pos = end;
        let ptr = unsafe { self.buf.as_mut_ptr().add(delta) as *mut T };
        let slice = unsafe { core::slice::from_raw_parts_mut(ptr, count) };
        for slot in slice.iter_mut() { *slot = T::default(); }
        Ok(slice)
    }
}

impl Default for SortRec { fn default() -> Self { Self { flags: 0, hash: [0; 32] } } }
impl Default for BinderRec { fn default() -> Self { Self { is_bound: 0, sort_idx: 0, slot: -1, dep_mask: 0 } } }
impl Default for TermRec { fn default() -> Self { Self { kind: 0, hash: [0; 32], ret_sort: 0, ret_deps: 0, binder_off: 0, binder_count: 0, dummy_off: 0, dummy_count: 0, body_node: 0 } } }
impl Default for StmtRec { fn default() -> Self { Self { kind: 0, hash: [0; 32], binder_off: 0, binder_count: 0, hyp_off: 0, hyp_count: 0, concl_node: 0, bound_count: 0 } } }
impl Default for NodeRec { fn default() -> Self { Self { sort_idx: 0, is_var: 0, id: 0, deps: 0, arg_off: 0, arg_count: 0 } } }
impl Default for ConvItem { fn default() -> Self { Self { lhs: 0, rhs: 0 } } }
impl Default for HeapSlot { fn default() -> Self { Self { id: 0, used: 0 } } }
impl Default for ParseFrame { fn default() -> Self { Self { term_idx: 0, arg_count: 0, filled: 0, args_off: 0 } } }
impl Default for SubFrame { fn default() -> Self { Self { node: 0, stage: 0 } } }

type KResult<T> = Result<T, (i32, u64)>;

#[inline]
fn charge(gas: &mut u64, max_steps: u64, amt: u64, off: u64) -> KResult<()> {
    if amt > max_steps.saturating_sub(*gas) { return Err((MATHV_ERR_LIMIT_STEPS, off)); }
    *gas += amt;
    Ok(())
}

fn rd_u16le(b: &[u8], pos: usize) -> u16 { u16::from_le_bytes([b[pos], b[pos + 1]]) }
fn rd_u32le(b: &[u8], pos: usize) -> u32 { u32::from_le_bytes([b[pos], b[pos + 1], b[pos + 2], b[pos + 3]]) }
fn rd_u64le(b: &[u8], pos: usize) -> u64 {
    let mut a = [0u8; 8]; a.copy_from_slice(&b[pos..pos + 8]); u64::from_le_bytes(a)
}

fn rd_uvar(buf: &[u8], pos: &mut usize) -> KResult<u64> {
    let start = *pos;
    let mut val = 0u64;
    let mut shift = 0u32;
    for i in 0..10usize {
        if *pos >= buf.len() { return Err((MATHV_ERR_TRUNCATED, *pos as u64)); }
        let byte = buf[*pos]; *pos += 1;
        if i == 9 && byte > 0x01 { return Err((MATHV_ERR_NON_CANONICAL_VARINT, start as u64)); }
        if i > 0 && byte == 0x00 { return Err((MATHV_ERR_NON_CANONICAL_VARINT, start as u64)); }
        val |= ((byte & 0x7F) as u64) << shift;
        if (byte & 0x80) == 0 { return Ok(val); }
        shift += 7;
    }
    Err((MATHV_ERR_NON_CANONICAL_VARINT, start as u64))
}

fn valid_utf8_nonul(s: &[u8]) -> bool {
    if s.iter().any(|&b| b == 0) { return false; }
    core::str::from_utf8(s).is_ok()
}

fn check_sorted_hashes<'a>(buf: &'a [u8], pos: &mut usize, gas: &mut u64, max_steps: u64) -> KResult<&'a [u8]> {
    let cnt_off = *pos;
    let cnt = rd_uvar(buf, pos)?;
    if cnt > ((buf.len() - *pos) / 32) as u64 { return Err((MATHV_ERR_TRUNCATED, cnt_off as u64)); }
    if cnt > u32::MAX as u64 { return Err((MATHV_ERR_LIMIT_ARENA, cnt_off as u64)); }
    let base = *pos;
    let n = cnt as usize;
    for i in 0..n {
        let cur_off = base + i * 32;
        charge(gas, max_steps, 1, cur_off as u64)?;
        if i > 0 {
            let prev = &buf[base + (i - 1) * 32..cur_off];
            let curr = &buf[cur_off..cur_off + 32];
            if prev == curr { return Err((MATHV_ERR_DUPLICATE_HASH, cur_off as u64)); }
            if prev > curr { return Err((MATHV_ERR_UNSORTED_TABLE, cur_off as u64)); }
        }
    }
    *pos += n * 32;
    Ok(&buf[base..*pos])
}

fn find_sorted_hash(table: &[u8], target: &[u8; 32]) -> Option<usize> {
    let mut lo = 0usize;
    let mut hi = table.len() / 32;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let entry = &table[mid * 32..mid * 32 + 32];
        if entry == target { return Some(mid); }
        if entry < target.as_slice() { lo = mid + 1; } else { hi = mid; }
    }
    None
}

fn expand_dep_mask(mask: u64, slot_map: &[u8; 64]) -> u64 {
    let mut out = 0u64;
    for s in 0..64u32 {
        if ((mask >> s) & 1) != 0 { out |= 1u64 << slot_map[s as usize]; }
    }
    out
}

fn check_app_sig(
    t: &TermRec, binders: &[BinderRec], nodes: &[NodeRec],
    args: &[u32], locals: &[BinderRec], off: u64,
) -> KResult<u64> {
    if args.len() != t.binder_count as usize { return Err((MATHV_ERR_BAD_TERM_REF, off)); }
    let mut slot_map = [0u8; 64];
    let mut used_bound = 0u64;
    let bslice = &binders[t.binder_off as usize..(t.binder_off + t.binder_count) as usize];
    for (i, p) in bslice.iter().enumerate() {
        let a = &nodes[args[i] as usize];
        if a.sort_idx != p.sort_idx { return Err((MATHV_ERR_SORT_MISMATCH, off)); }
        if p.is_bound != 0 {
            if a.is_var == 0 || a.id as usize >= locals.len() || locals[a.id as usize].is_bound == 0 {
                return Err((MATHV_ERR_BOUND_ARG_NOT_VAR, off));
            }
            let ls = locals[a.id as usize].slot as u8;
            if ((used_bound >> ls) & 1) != 0 { return Err((MATHV_ERR_BOUND_VAR_COLLISION, off)); }
            used_bound |= 1u64 << ls;
            slot_map[p.slot as usize] = ls;
        }
    }
    let mut res = expand_dep_mask(t.ret_deps, &slot_map);
    for (i, p) in bslice.iter().enumerate() {
        if p.is_bound == 0 {
            let allowed = expand_dep_mask(p.dep_mask, &slot_map);
            let forbidden = used_bound & !allowed;
            let ad = nodes[args[i] as usize].deps;
            if (ad & forbidden) != 0 { return Err((MATHV_ERR_DEP_DISJOINT_FAIL, off)); }
            res |= ad & !allowed;
        }
    }
    Ok(res)
}

fn fnv_mix(h: u64, v: u64) -> u64 { (h ^ v).wrapping_mul(1099511628211u64) }

struct ProofPool<'a> {
    nodes: &'a mut [NodeRec], nlen: usize,
    args: &'a mut [u32], alen: usize,
    buckets: &'a mut [u32], bmask: usize,
}

impl<'a> ProofPool<'a> {
    fn intern_var(&mut self, locals: &[BinderRec], var_idx: usize, off: u64) -> KResult<u32> {
        if var_idx >= locals.len() { return Err((MATHV_ERR_BAD_VAR_REF, off)); }
        let lv = &locals[var_idx];
        let deps = if lv.is_bound != 0 { 1u64 << (lv.slot as u8) } else { lv.dep_mask };
        let mut h = 14695981039346656037u64;
        h = fnv_mix(h, 1); h = fnv_mix(h, lv.sort_idx as u64);
        h = fnv_mix(h, var_idx as u64); h = fnv_mix(h, deps);
        let mut idx = (h as usize) & self.bmask;
        while self.buckets[idx] != ID_NONE {
            let id = self.buckets[idx];
            let nd = &self.nodes[id as usize];
            if nd.is_var != 0 && nd.id == var_idx as u32 && nd.sort_idx == lv.sort_idx && nd.deps == deps {
                return Ok(id);
            }
            idx = (idx + 1) & self.bmask;
        }
        if self.nlen >= self.nodes.len() { return Err((MATHV_ERR_LIMIT_ARENA, off)); }
        let id = self.nlen as u32;
        self.nodes[self.nlen] = NodeRec { sort_idx: lv.sort_idx, is_var: 1, id: var_idx as u32, deps, arg_off: 0, arg_count: 0 };
        self.nlen += 1;
        self.buckets[idx] = id;
        Ok(id)
    }

    fn intern_app(
        &mut self, terms: &[TermRec], binders: &[BinderRec], locals: &[BinderRec],
        term_idx: usize, args: &[u32], off: u64,
    ) -> KResult<u32> {
        if term_idx >= terms.len() { return Err((MATHV_ERR_BAD_TERM_REF, off)); }
        let t = &terms[term_idx];
        let deps = check_app_sig(t, binders, &self.nodes[..self.nlen], args, locals, off)?;
        let mut h = 14695981039346656037u64;
        h = fnv_mix(h, 2); h = fnv_mix(h, t.ret_sort as u64); h = fnv_mix(h, term_idx as u64);
        h = fnv_mix(h, deps); h = fnv_mix(h, args.len() as u64);
        for &a in args { h = fnv_mix(h, a as u64); }
        let mut idx = (h as usize) & self.bmask;
        while self.buckets[idx] != ID_NONE {
            let id = self.buckets[idx];
            let nd = &self.nodes[id as usize];
            if nd.is_var == 0 && nd.id == term_idx as u32 && nd.sort_idx == t.ret_sort
                && nd.deps == deps && nd.arg_count == args.len() as u32
            {
                let sl = &self.args[nd.arg_off as usize..(nd.arg_off + nd.arg_count) as usize];
                if sl == args { return Ok(id); }
            }
            idx = (idx + 1) & self.bmask;
        }
        if self.nlen >= self.nodes.len() || args.len() > self.args.len() - self.alen {
            return Err((MATHV_ERR_LIMIT_ARENA, off));
        }
        let aoff = self.alen as u32;
        self.args[self.alen..self.alen + args.len()].copy_from_slice(args);
        self.alen += args.len();
        let id = self.nlen as u32;
        self.nodes[self.nlen] = NodeRec { sort_idx: t.ret_sort, is_var: 0, id: term_idx as u32, deps, arg_off: aoff, arg_count: args.len() as u32 };
        self.nlen += 1;
        self.buckets[idx] = id;
        Ok(id)
    }
}

fn sha_binders(sh: &mut Sha256, sorts: &[SortRec], binders: &[BinderRec]) {
    sh.update_u32le(binders.len() as u32);
    for b in binders {
        sh.update(&[b.is_bound]);
        sh.update(&sorts[b.sort_idx as usize].hash);
        sh.update_u64le(b.dep_mask);
    }
}

fn sha_spec_expr(sh: &mut Sha256, snodes: &[NodeRec], sargs: &[u32], terms: &[TermRec],
                 root: u32, ws: &mut [u32], max_stack: usize, off: u64) -> KResult<()> {
    if max_stack == 0 { return Err((MATHV_ERR_LIMIT_STACK, off)); }
    let mut sp = 0usize;
    ws[sp] = root; sp += 1;
    while sp > 0 {
        sp -= 1;
        let nd = &snodes[ws[sp] as usize];
        if nd.is_var != 0 {
            sh.update(&[0]);
            sh.update_u32le(nd.id);
        } else {
            sh.update(&[1]);
            sh.update(&terms[nd.id as usize].hash);
            sh.update_u32le(nd.arg_count);
            for i in (0..nd.arg_count as usize).rev() {
                if sp >= max_stack { return Err((MATHV_ERR_LIMIT_STACK, off)); }
                ws[sp] = sargs[nd.arg_off as usize + i];
                sp += 1;
            }
        }
    }
    Ok(())
}

fn next_pow2(x: usize) -> usize {
    let mut p = 16usize;
    while p < x && p < (1usize << 30) { p <<= 1; }
    p
}

pub fn verify_inner(
    spec_bytes: &[u8], mpb_bytes: &[u8], strict_flags: u32,
    limits: &VerifyLimits, arena_bytes: &mut [u8], rc: &mut VerifyReceipt,
) -> i32 {
    let mut gas = 0u64;
    let mut run = || -> KResult<()> {
        if limits._reserved != 0 || strict_flags != 0 { return Err((MATHV_ERR_RESERVED_BITS, 0)); }
        if spec_bytes.is_empty() { return Err((MATHV_ERR_SPEC_REQUIRED, 0)); }
        if mpb_bytes.len() as u64 > limits.max_bytes || spec_bytes.len() as u64 > limits.max_bytes {
            return Err((MATHV_ERR_LIMIT_BYTES, 0));
        }

        let mut ph = Sha256::new(); ph.update_tag(b"PROF"); ph.update(mpb_bytes); rc.proof_hash = ph.finalize();
        let mut sh = Sha256::new(); sh.update_tag(b"SPEC"); sh.update(spec_bytes); rc.spec_hash = sh.finalize();

        if mpb_bytes.len() < MATHV_MPB_HEADER_LEN { return Err((MATHV_ERR_TRUNCATED, mpb_bytes.len() as u64)); }
        if &mpb_bytes[0..4] != b"MPB1" { return Err((MATHV_ERR_BAD_MAGIC, 0)); }
        if rd_u16le(mpb_bytes, 4) != MATHV_ABI_VERSION as u16 { return Err((MATHV_ERR_BAD_ABI_VERSION, 4)); }
        if rd_u16le(mpb_bytes, 6) != 0 { return Err((MATHV_ERR_NONZERO_FLAGS, 6)); }
        rc.theorem_hash.copy_from_slice(&mpb_bytes[40..72]);
        if &mpb_bytes[8..40] != &rc.spec_hash { return Err((MATHV_ERR_SPEC_HASH_MISMATCH, 8)); }
        let mlen = rd_u32le(mpb_bytes, 72) as usize;
        if mlen < MATHV_MPB_HEADER_LEN || mlen > mpb_bytes.len() { return Err((MATHV_ERR_BAD_TOTAL_LEN, 72)); }
        if mlen < mpb_bytes.len() { return Err((MATHV_ERR_TRAILING_BYTES, mlen as u64)); }

        let max_steps = limits.max_steps;
        let max_stack = limits.max_stack_depth as usize;
        if limits.max_stack_depth > u32::MAX - 128 { return Err((MATHV_ERR_LIMIT_STACK, 0)); }

        let mut pos = MATHV_MPB_HEADER_LEN;
        let dep_hashes = check_sorted_hashes(mpb_bytes, &mut pos, &mut gas, max_steps)?;
        let dep_count = dep_hashes.len() / 32;
        let axiom_hashes = check_sorted_hashes(mpb_bytes, &mut pos, &mut gas, max_steps)?;
        let axiom_count = axiom_hashes.len() / 32;
        let plen = rd_uvar(mpb_bytes, &mut pos)?;
        if plen > (mpb_bytes.len() - pos) as u64 { return Err((MATHV_ERR_TRUNCATED, mpb_bytes.len() as u64)); }
        let proof_start = pos;
        let proof_end = pos + plen as usize;
        if proof_end < mpb_bytes.len() { return Err((MATHV_ERR_TRAILING_BYTES, proof_end as u64)); }

        let cap_bytes = arena_bytes.len().min(limits.max_arena_bytes as usize);
        let mut ar = Arena { buf: &mut arena_bytes[..cap_bytes], pos: 0 };

        let s_est = spec_bytes.len() + 16;
        let p_est = mpb_bytes.len() + 16;
        let pnode_cap = (p_est * 4 + s_est).min(65536);
        let bcnt = next_pow2(pnode_cap * 2);
        let stcap = max_stack + 128;

        let dep_used: &mut [u8] = ar.alloc_slice(dep_count, 0)?;
        let axiom_used: &mut [u8] = ar.alloc_slice(axiom_count, 0)?;
        let sorts: &mut [SortRec] = ar.alloc_slice(MATHV_MAX_SORTS, 0)?;
        let binders: &mut [BinderRec] = ar.alloc_slice(s_est + 64, 0)?;
        let dummies: &mut [u16] = ar.alloc_slice(s_est + 64, 0)?;
        let terms: &mut [TermRec] = ar.alloc_slice(s_est, 0)?;
        let stmts: &mut [StmtRec] = ar.alloc_slice(s_est, 0)?;
        let stmt_hyps: &mut [u32] = ar.alloc_slice(s_est, 0)?;
        let snodes: &mut [NodeRec] = ar.alloc_slice(s_est * 2, 0)?;
        let sargs: &mut [u32] = ar.alloc_slice(s_est * 2, 0)?;
        let pnodes: &mut [NodeRec] = ar.alloc_slice(pnode_cap, 0)?;
        let pargs: &mut [u32] = ar.alloc_slice(pnode_cap * 2, 0)?;
        let buckets: &mut [u32] = ar.alloc_slice(bcnt, 0)?;
        for b in buckets.iter_mut() { *b = ID_NONE; }
        let locals: &mut [BinderRec] = ar.alloc_slice(s_est + 128, 0)?;
        let target_hyps: &mut [u32] = ar.alloc_slice(s_est, 0)?;
        let expr_stk: &mut [u32] = ar.alloc_slice(stcap, 0)?;
        let proof_stk: &mut [u32] = ar.alloc_slice(stcap, 0)?;
        let conv_stk: &mut [ConvItem] = ar.alloc_slice(stcap, 0)?;
        let expr_heap: &mut [HeapSlot] = ar.alloc_slice(p_est, 0)?;
        let proof_heap: &mut [HeapSlot] = ar.alloc_slice(p_est, 0)?;
        let memo: &mut [u32] = ar.alloc_slice(s_est * 2, 0)?;
        for m in memo.iter_mut() { *m = ID_NONE; }
        let memo_touched: &mut [u32] = ar.alloc_slice(s_est * 2, 0)?;
        let sub_ws: &mut [SubFrame] = ar.alloc_slice(stcap, 0)?;
        let tmp_args: &mut [u32] = ar.alloc_slice(stcap, 0)?;
        let pws: &mut [ParseFrame] = ar.alloc_slice(stcap, 0)?;
        let hws: &mut [u32] = ar.alloc_slice(stcap, 0)?;

        // Parse & validate MSP1 spec_bytes
        if spec_bytes.len() < MATHV_MSP_HEADER_LEN { return Err((MATHV_ERR_TRUNCATED, spec_bytes.len() as u64)); }
        if &spec_bytes[0..4] != b"MSP1" { return Err((MATHV_ERR_BAD_MAGIC, 0)); }
        if rd_u16le(spec_bytes, 4) != MATHV_ABI_VERSION as u16 { return Err((MATHV_ERR_BAD_ABI_VERSION, 4)); }
        if rd_u16le(spec_bytes, 6) != 0 { return Err((MATHV_ERR_NONZERO_FLAGS, 6)); }
        let stlen = rd_u32le(spec_bytes, 8) as usize;
        if stlen < MATHV_MSP_HEADER_LEN || stlen > spec_bytes.len() { return Err((MATHV_ERR_BAD_TOTAL_LEN, 8)); }
        if stlen < spec_bytes.len() { return Err((MATHV_ERR_TRAILING_BYTES, stlen as u64)); }

        let mut spos = MATHV_MSP_HEADER_LEN;
        let dcnt_off = spos;
        let decl_cnt = rd_uvar(spec_bytes, &mut spos)?;
        if decl_cnt == 0 { return Err((MATHV_ERR_TARGET_NOT_FOUND, dcnt_off as u64)); }

        let (mut sort_len, mut blen, mut dlen, mut tlen, mut stmt_len, mut shyp_len, mut snode_len, mut sarg_len) =
            (0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
        let mut has_target = false;
        let mut target_idx = 0usize;

        let parse_binders = |sp: &mut usize, blen: &mut usize, binders: &mut [BinderRec], sorts: &[SortRec], sort_len: usize| -> KResult<(usize, usize, u32, u64)> {
            let cnt_off = *sp;
            let cnt = rd_uvar(spec_bytes, sp)? as usize;
            if cnt > (spec_bytes.len() - *sp) / 10 { return Err((MATHV_ERR_TRUNCATED, cnt_off as u64)); }
            if cnt > binders.len() - *blen { return Err((MATHV_ERR_LIMIT_ARENA, cnt_off as u64)); }
            let off = *blen;
            let mut bcnt = 0u32;
            let mut bmask = 0u64;
            for _ in 0..cnt {
                let boff = *sp;
                if *sp >= spec_bytes.len() { return Err((MATHV_ERR_TRUNCATED, boff as u64)); }
                let is_b = spec_bytes[*sp]; *sp += 1;
                if is_b > 1 { return Err((MATHV_ERR_NON_CANONICAL_BOOL, boff as u64)); }
                let soff = *sp;
                let sidx = rd_uvar(spec_bytes, sp)?;
                if sidx >= sort_len as u64 { return Err((MATHV_ERR_BAD_SORT_REF, soff as u64)); }
                if spec_bytes.len() - *sp < 8 { return Err((MATHV_ERR_TRUNCATED, *sp as u64)); }
                let dmask = rd_u64le(spec_bytes, *sp); *sp += 8;
                let mut slot = -1i8;
                if is_b != 0 {
                    if (sorts[sidx as usize].flags & MATHV_SORT_STRICT) != 0 { return Err((MATHV_ERR_STRICT_SORT_BOUND, soff as u64)); }
                    if dmask != 0 { return Err((MATHV_ERR_BAD_DEP_MASK, (*sp - 8) as u64)); }
                    if bcnt >= MATHV_MAX_BOUND_VARS as u32 { return Err((MATHV_ERR_TOO_MANY_BOUND_VARS, boff as u64)); }
                    slot = bcnt as i8; bmask |= 1u64 << bcnt; bcnt += 1;
                } else if (dmask & !bmask) != 0 {
                    return Err((MATHV_ERR_BAD_DEP_MASK, (*sp - 8) as u64));
                }
                binders[*blen] = BinderRec { is_bound: is_b, sort_idx: sidx as u16, slot, dep_mask: dmask };
                *blen += 1;
            }
            Ok((off, cnt, bcnt, bmask))
        };

        let parse_expr = |sp: &mut usize, gas: &mut u64, bnds: &[BinderRec],
                          terms: &[TermRec], tlen: usize, binders: &[BinderRec],
                          snodes: &mut [NodeRec], snode_len: &mut usize,
                          sargs: &mut [u32], sarg_len: &mut usize,
                          pws: &mut [ParseFrame]| -> KResult<u32> {
            let mut fsp = 0usize;
            let root;
            loop {
                if fsp > 0 && pws[fsp - 1].filled == pws[fsp - 1].arg_count {
                    fsp -= 1;
                    let f = pws[fsp];
                    let t = &terms[f.term_idx as usize];
                    let aoff = f.args_off as usize;
                    let ac = f.arg_count as usize;
                    let deps = check_app_sig(t, binders, &snodes[..*snode_len], &sargs[aoff..aoff + ac], bnds, *sp as u64)?;
                    if *snode_len >= snodes.len() { return Err((MATHV_ERR_LIMIT_ARENA, *sp as u64)); }
                    let id = *snode_len as u32;
                    snodes[*snode_len] = NodeRec { sort_idx: t.ret_sort, is_var: 0, id: f.term_idx, deps, arg_off: f.args_off, arg_count: f.arg_count };
                    *snode_len += 1;
                    if fsp == 0 { root = id; break; }
                    let pf = &mut pws[fsp - 1];
                    sargs[(pf.args_off + pf.filled) as usize] = id;
                    pf.filled += 1;
                    continue;
                }
                let eoff = *sp;
                if *sp >= spec_bytes.len() { return Err((MATHV_ERR_TRUNCATED, eoff as u64)); }
                let tag = spec_bytes[*sp]; *sp += 1;
                charge(gas, max_steps, 1, eoff as u64)?;
                if tag == 0x00 {
                    let voff = *sp;
                    let vidx = rd_uvar(spec_bytes, sp)?;
                    if vidx >= bnds.len() as u64 { return Err((MATHV_ERR_BAD_VAR_REF, voff as u64)); }
                    let bv = &bnds[vidx as usize];
                    let deps = if bv.is_bound != 0 { 1u64 << (bv.slot as u8) } else { bv.dep_mask };
                    if *snode_len >= snodes.len() { return Err((MATHV_ERR_LIMIT_ARENA, voff as u64)); }
                    let id = *snode_len as u32;
                    snodes[*snode_len] = NodeRec { sort_idx: bv.sort_idx, is_var: 1, id: vidx as u32, deps, arg_off: 0, arg_count: 0 };
                    *snode_len += 1;
                    if fsp == 0 { root = id; break; }
                    let pf = &mut pws[fsp - 1];
                    sargs[(pf.args_off + pf.filled) as usize] = id;
                    pf.filled += 1;
                } else if tag == 0x01 {
                    let toff = *sp;
                    let tidx = rd_uvar(spec_bytes, sp)?;
                    if tidx >= tlen as u64 { return Err((MATHV_ERR_BAD_TERM_REF, toff as u64)); }
                    let aoff_p = *sp;
                    let argc = rd_uvar(spec_bytes, sp)?;
                    if argc != terms[tidx as usize].binder_count as u64 { return Err((MATHV_ERR_BAD_TERM_REF, aoff_p as u64)); }
                    if argc > ((spec_bytes.len() - *sp) / 2) as u64 { return Err((MATHV_ERR_TRUNCATED, aoff_p as u64)); }
                    if argc > (sargs.len() - *sarg_len) as u64 { return Err((MATHV_ERR_LIMIT_ARENA, aoff_p as u64)); }
                    if fsp >= max_stack { return Err((MATHV_ERR_LIMIT_STACK, eoff as u64)); }
                    let aoff = *sarg_len as u32;
                    *sarg_len += argc as usize;
                    pws[fsp] = ParseFrame { term_idx: tidx as u32, arg_count: argc as u32, filled: 0, args_off: aoff };
                    fsp += 1;
                } else {
                    return Err((MATHV_ERR_BAD_TERM_KIND, eoff as u64));
                }
            }
            Ok(root)
        };

        for _ in 0..decl_cnt {
            if has_target { return Err((MATHV_ERR_BAD_DECL_ORDER, spos as u64)); }
            let doff = spos;
            if spos >= spec_bytes.len() { return Err((MATHV_ERR_TRUNCATED, doff as u64)); }
            let kind = spec_bytes[spos]; spos += 1;
            charge(&mut gas, max_steps, 1, doff as u64)?;
            match kind {
                DECL_SORT => {
                    if sort_len >= MATHV_MAX_SORTS { return Err((MATHV_ERR_TOO_MANY_SORTS, doff as u64)); }
                    if spos >= spec_bytes.len() { return Err((MATHV_ERR_TRUNCATED, spos as u64)); }
                    let fl = spec_bytes[spos]; spos += 1;
                    if (fl & !MATHV_SORT_VALID_MASK) != 0 { return Err((MATHV_ERR_BAD_SORT_FLAGS, (spos - 1) as u64)); }
                    let loff = spos;
                    let idlen = rd_uvar(spec_bytes, &mut spos)?;
                    if idlen > (spec_bytes.len() - spos) as u64 { return Err((MATHV_ERR_TRUNCATED, loff as u64)); }
                    let sid = &spec_bytes[spos..spos + idlen as usize];
                    if !valid_utf8_nonul(sid) { return Err((MATHV_ERR_BAD_UTF8, spos as u64)); }
                    let mut h = Sha256::new(); h.update_tag(b"SORT"); h.update(&[fl]); h.update_lp(sid);
                    sorts[sort_len] = SortRec { flags: fl, hash: h.finalize() };
                    sort_len += 1; spos += idlen as usize;
                }
                DECL_PRIM_TERM | DECL_DEF => {
                    if tlen >= terms.len() { return Err((MATHV_ERR_LIMIT_ARENA, doff as u64)); }
                    let rsoff = spos;
                    let rsort = rd_uvar(spec_bytes, &mut spos)?;
                    if rsort >= sort_len as u64 { return Err((MATHV_ERR_BAD_SORT_REF, rsoff as u64)); }
                    if spec_bytes.len() - spos < 8 { return Err((MATHV_ERR_TRUNCATED, spos as u64)); }
                    let rdoff = spos;
                    let rdeps = rd_u64le(spec_bytes, spos); spos += 8;
                    let (boff, bcnt, bvars, bmask) = parse_binders(&mut spos, &mut blen, binders, &sorts[..sort_len], sort_len)?;
                    if (rdeps & !bmask) != 0 { return Err((MATHV_ERR_BAD_DEP_MASK, rdoff as u64)); }
                    if (sorts[rsort as usize].flags & MATHV_SORT_PURE) != 0 {
                        if bvars != 0 { return Err((MATHV_ERR_PURE_SORT_BINDER, doff as u64)); }
                        if binders[boff..boff + bcnt].iter().any(|b| b.dep_mask != 0) {
                            return Err((MATHV_ERR_PURE_SORT_BINDER, doff as u64));
                        }
                    }
                    let mut tr = TermRec {
                        kind: if kind == DECL_DEF { 1 } else { 0 }, hash: [0; 32],
                        ret_sort: rsort as u16, ret_deps: rdeps,
                        binder_off: boff as u32, binder_count: bcnt as u32,
                        dummy_off: 0, dummy_count: 0, body_node: 0,
                    };
                    if kind == DECL_PRIM_TERM {
                        let loff = spos;
                        let tl = rd_uvar(spec_bytes, &mut spos)?;
                        if tl > (spec_bytes.len() - spos) as u64 { return Err((MATHV_ERR_TRUNCATED, loff as u64)); }
                        let tag = &spec_bytes[spos..spos + tl as usize];
                        if !valid_utf8_nonul(tag) { return Err((MATHV_ERR_BAD_UTF8, spos as u64)); }
                        let mut h = Sha256::new(); h.update_tag(b"TERM");
                        h.update(&sorts[rsort as usize].hash); h.update_u64le(rdeps);
                        sha_binders(&mut h, &sorts[..sort_len], &binders[boff..boff + bcnt]);
                        h.update_lp(tag);
                        tr.hash = h.finalize(); spos += tl as usize;
                    } else {
                        let dcoff = spos;
                        let dc = rd_uvar(spec_bytes, &mut spos)?;
                        if dc > (spec_bytes.len() - spos) as u64 { return Err((MATHV_ERR_TRUNCATED, dcoff as u64)); }
                        let dc = dc as usize;
                        if dc > dummies.len() - dlen || dc > binders.len() - blen { return Err((MATHV_ERR_LIMIT_ARENA, dcoff as u64)); }
                        if bvars as usize + dc > MATHV_MAX_BOUND_VARS { return Err((MATHV_ERR_TOO_MANY_BOUND_VARS, dcoff as u64)); }
                        tr.dummy_off = dlen as u32; tr.dummy_count = dc as u32;
                        let saved_blen = blen;
                        let mut dmask = 0u64;
                        let mut cur_slot = bvars;
                        for _ in 0..dc {
                            let dsoff = spos;
                            let ds = rd_uvar(spec_bytes, &mut spos)?;
                            if ds >= sort_len as u64 { return Err((MATHV_ERR_BAD_SORT_REF, dsoff as u64)); }
                            if (sorts[ds as usize].flags & (MATHV_SORT_STRICT | MATHV_SORT_FREE)) != 0 {
                                return Err((MATHV_ERR_DEF_BAD_DUMMY, dsoff as u64));
                            }
                            dummies[dlen] = ds as u16; dlen += 1;
                            binders[blen] = BinderRec { is_bound: 1, sort_idx: ds as u16, slot: cur_slot as i8, dep_mask: 0 };
                            blen += 1; dmask |= 1u64 << cur_slot; cur_slot += 1;
                        }
                        let body_off = spos;
                        let body = parse_expr(&mut spos, &mut gas, &binders[boff..boff + bcnt + dc], &terms[..tlen], tlen, binders, snodes, &mut snode_len, sargs, &mut sarg_len, pws)?;
                        blen = saved_blen;
                        if snodes[body as usize].sort_idx != rsort as u16 { return Err((MATHV_ERR_SORT_MISMATCH, body_off as u64)); }
                        if (snodes[body as usize].deps & dmask) != 0 { return Err((MATHV_ERR_DEF_BAD_DUMMY, body_off as u64)); }
                        if (snodes[body as usize].deps & !rdeps) != 0 { return Err((MATHV_ERR_BAD_DEP_MASK, body_off as u64)); }
                        tr.body_node = body;
                        let mut h = Sha256::new(); h.update_tag(b"DEFF");
                        h.update(&sorts[rsort as usize].hash); h.update_u64le(rdeps);
                        sha_binders(&mut h, &sorts[..sort_len], &binders[boff..boff + bcnt]);
                        h.update_u32le(dc as u32);
                        for j in 0..dc { h.update(&sorts[dummies[tr.dummy_off as usize + j] as usize].hash); }
                        sha_spec_expr(&mut h, &snodes[..snode_len], &sargs[..sarg_len], &terms[..tlen], body, hws, max_stack, body_off as u64)?;
                        tr.hash = h.finalize();
                    }
                    terms[tlen] = tr; tlen += 1;
                }
                DECL_AXIOM | DECL_IMPORT_THM | DECL_TARGET_THM => {
                    if stmt_len >= stmts.len() { return Err((MATHV_ERR_LIMIT_ARENA, doff as u64)); }
                    let (boff, bcnt, bvars, _) = parse_binders(&mut spos, &mut blen, binders, &sorts[..sort_len], sort_len)?;
                    let hcoff = spos;
                    let hc = rd_uvar(spec_bytes, &mut spos)?;
                    if hc > ((spec_bytes.len() - spos) / 2) as u64 { return Err((MATHV_ERR_TRUNCATED, hcoff as u64)); }
                    let hc = hc as usize;
                    if hc > stmt_hyps.len() - shyp_len { return Err((MATHV_ERR_LIMIT_ARENA, hcoff as u64)); }
                    let hoff = shyp_len;
                    for _ in 0..hc {
                        let hp = spos;
                        let hn = parse_expr(&mut spos, &mut gas, &binders[boff..boff + bcnt], &terms[..tlen], tlen, binders, snodes, &mut snode_len, sargs, &mut sarg_len, pws)?;
                        if (sorts[snodes[hn as usize].sort_idx as usize].flags & MATHV_SORT_PROVABLE) == 0 {
                            return Err((MATHV_ERR_NOT_PROVABLE_SORT, hp as u64));
                        }
                        stmt_hyps[shyp_len] = hn; shyp_len += 1;
                    }
                    let cp = spos;
                    let cn = parse_expr(&mut spos, &mut gas, &binders[boff..boff + bcnt], &terms[..tlen], tlen, binders, snodes, &mut snode_len, sargs, &mut sarg_len, pws)?;
                    if (sorts[snodes[cn as usize].sort_idx as usize].flags & MATHV_SORT_PROVABLE) == 0 {
                        return Err((MATHV_ERR_NOT_PROVABLE_SORT, cp as u64));
                    }
                    let mut h = Sha256::new();
                    h.update_tag(if kind == DECL_AXIOM { b"AXIO" } else { b"THRM" });
                    sha_binders(&mut h, &sorts[..sort_len], &binders[boff..boff + bcnt]);
                    h.update_u32le(hc as u32);
                    for j in 0..hc {
                        sha_spec_expr(&mut h, &snodes[..snode_len], &sargs[..sarg_len], &terms[..tlen], stmt_hyps[hoff + j], hws, max_stack, hcoff as u64)?;
                    }
                    sha_spec_expr(&mut h, &snodes[..snode_len], &sargs[..sarg_len], &terms[..tlen], cn, hws, max_stack, cp as u64)?;
                    stmts[stmt_len] = StmtRec {
                        kind, hash: h.finalize(), binder_off: boff as u32, binder_count: bcnt as u32,
                        hyp_off: hoff as u32, hyp_count: hc as u32, concl_node: cn, bound_count: bvars,
                    };
                    if kind == DECL_TARGET_THM { target_idx = stmt_len; has_target = true; }
                    stmt_len += 1;
                }
                _ => return Err((MATHV_ERR_BAD_DECL_KIND, doff as u64)),
            }
        }
        if spos != spec_bytes.len() { return Err((MATHV_ERR_TRAILING_BYTES, spos as u64)); }
        if !has_target { return Err((MATHV_ERR_TARGET_NOT_FOUND, spos as u64)); }
        if &stmts[target_idx].hash != &mpb_bytes[40..72] { return Err((MATHV_ERR_THM_HASH_MISMATCH, 40)); }

        // Proof execution with arena hash-consing & iterative memoized substitution
        let mut pool = ProofPool { nodes: pnodes, nlen: 0, args: pargs, alen: 0, buckets, bmask: bcnt - 1 };
        let tgt = stmts[target_idx];
        if tgt.binder_count as usize > locals.len() { return Err((MATHV_ERR_LIMIT_ARENA, proof_start as u64)); }
        let mut local_len = tgt.binder_count as usize;
        let mut local_bound = tgt.bound_count;
        locals[..local_len].copy_from_slice(&binders[tgt.binder_off as usize..tgt.binder_off as usize + local_len]);

        let subst_spec = |pool: &mut ProofPool, gas: &mut u64, root: u32, sub: &[u32],
                          memo: &mut [u32], touched: &mut [u32], tcnt: &mut usize,
                          sub_ws: &mut [SubFrame], tmp_args: &mut [u32], locals: &[BinderRec], off: u64| -> KResult<u32> {
            if memo[root as usize] != ID_NONE { charge(gas, max_steps, 1, off)?; return Ok(memo[root as usize]); }
            if max_stack == 0 { return Err((MATHV_ERR_LIMIT_STACK, off)); }
            let mut sp = 0usize;
            sub_ws[sp] = SubFrame { node: root, stage: 0 }; sp += 1;
            while sp > 0 {
                sp -= 1;
                let f = sub_ws[sp];
                let nd = &snodes[f.node as usize];
                if f.stage == 0 {
                    if memo[f.node as usize] != ID_NONE { charge(gas, max_steps, 1, off)?; continue; }
                    if nd.is_var != 0 {
                        charge(gas, max_steps, 1, off)?;
                        if nd.id as usize >= sub.len() { return Err((MATHV_ERR_BAD_VAR_REF, off)); }
                        memo[f.node as usize] = sub[nd.id as usize];
                        touched[*tcnt] = f.node; *tcnt += 1;
                    } else {
                        if sp >= max_stack { return Err((MATHV_ERR_LIMIT_STACK, off)); }
                        sub_ws[sp] = SubFrame { node: f.node, stage: 1 }; sp += 1;
                        for i in (0..nd.arg_count as usize).rev() {
                            let ch = sargs[nd.arg_off as usize + i];
                            if memo[ch as usize] != ID_NONE { charge(gas, max_steps, 1, off)?; }
                            else {
                                if sp >= max_stack { return Err((MATHV_ERR_LIMIT_STACK, off)); }
                                sub_ws[sp] = SubFrame { node: ch, stage: 0 }; sp += 1;
                            }
                        }
                    }
                } else {
                    charge(gas, max_steps, 1 + nd.arg_count as u64, off)?;
                    if nd.arg_count as usize > max_stack { return Err((MATHV_ERR_LIMIT_STACK, off)); }
                    for i in 0..nd.arg_count as usize {
                        tmp_args[i] = memo[sargs[nd.arg_off as usize + i] as usize];
                    }
                    let res = pool.intern_app(&terms[..tlen], binders, locals, nd.id as usize, &tmp_args[..nd.arg_count as usize], off)?;
                    memo[f.node as usize] = res;
                    touched[*tcnt] = f.node; *tcnt += 1;
                }
            }
            Ok(memo[root as usize])
        };

        if tgt.binder_count as usize > max_stack { return Err((MATHV_ERR_LIMIT_STACK, proof_start as u64)); }
        for i in 0..tgt.binder_count as usize {
            expr_stk[i] = pool.intern_var(&locals[..local_len], i, proof_start as u64)?;
        }
        for j in 0..tgt.hyp_count as usize {
            let mut tc = 0usize;
            let r = subst_spec(&mut pool, &mut gas, stmt_hyps[tgt.hyp_off as usize + j], &expr_stk[..local_len], memo, memo_touched, &mut tc, sub_ws, tmp_args, &locals[..local_len], proof_start as u64);
            for k in 0..tc { memo[memo_touched[k] as usize] = ID_NONE; }
            target_hyps[j] = r?;
        }
        let target_concl = {
            let mut tc = 0usize;
            let r = subst_spec(&mut pool, &mut gas, tgt.concl_node, &expr_stk[..local_len], memo, memo_touched, &mut tc, sub_ws, tmp_args, &locals[..local_len], proof_start as u64);
            for k in 0..tc { memo[memo_touched[k] as usize] = ID_NONE; }
            r?
        };

        let (mut expr_sp, mut proof_sp, mut conv_sp, mut eheap_len, mut pheap_len) = (0usize, 0usize, 0usize, 0usize, 0usize);
        let mut cur = proof_start;
        let mut saw_end = false;
        while cur < proof_end {
            let op_off = cur;
            let op = mpb_bytes[cur]; cur += 1;
            match op {
                0x01 => { // DECL_DUMMY
                    charge(&mut gas, max_steps, 1, op_off as u64)?;
                    let soff = cur; let sidx = rd_uvar(&mpb_bytes[..proof_end], &mut cur)?;
                    if sidx >= sort_len as u64 { return Err((MATHV_ERR_BAD_SORT_REF, soff as u64)); }
                    if (sorts[sidx as usize].flags & MATHV_SORT_STRICT) != 0 { return Err((MATHV_ERR_STRICT_SORT_BOUND, soff as u64)); }
                    if (sorts[sidx as usize].flags & MATHV_SORT_FREE) != 0 { return Err((MATHV_ERR_DEF_BAD_DUMMY, soff as u64)); }
                    if local_bound >= MATHV_MAX_BOUND_VARS as u32 { return Err((MATHV_ERR_TOO_MANY_BOUND_VARS, op_off as u64)); }
                    if local_len >= locals.len() { return Err((MATHV_ERR_LIMIT_ARENA, op_off as u64)); }
                    locals[local_len] = BinderRec { is_bound: 1, sort_idx: sidx as u16, slot: local_bound as i8, dep_mask: 0 };
                    local_len += 1; local_bound += 1;
                }
                0x02 => { // PUSH_VAR
                    charge(&mut gas, max_steps, 1, op_off as u64)?;
                    let voff = cur; let vidx = rd_uvar(&mpb_bytes[..proof_end], &mut cur)?;
                    if vidx >= local_len as u64 { return Err((MATHV_ERR_BAD_VAR_REF, voff as u64)); }
                    if expr_sp >= max_stack { return Err((MATHV_ERR_LIMIT_STACK, op_off as u64)); }
                    expr_stk[expr_sp] = pool.intern_var(&locals[..local_len], vidx as usize, op_off as u64)?;
                    expr_sp += 1;
                }
                0x03 => { // PUSH_TERM
                    let toff = cur; let tidx = rd_uvar(&mpb_bytes[..proof_end], &mut cur)?;
                    if tidx >= tlen as u64 { return Err((MATHV_ERR_BAD_TERM_REF, toff as u64)); }
                    let ar = terms[tidx as usize].binder_count as usize;
                    charge(&mut gas, max_steps, 1 + ar as u64, op_off as u64)?;
                    if expr_sp < ar { return Err((MATHV_ERR_STACK_UNDERFLOW, op_off as u64)); }
                    expr_sp -= ar;
                    let id = pool.intern_app(&terms[..tlen], binders, &locals[..local_len], tidx as usize, &expr_stk[expr_sp..expr_sp + ar], op_off as u64)?;
                    if expr_sp >= max_stack { return Err((MATHV_ERR_LIMIT_STACK, op_off as u64)); }
                    expr_stk[expr_sp] = id; expr_sp += 1;
                }
                0x04 => { // STORE_EXPR
                    charge(&mut gas, max_steps, 1, op_off as u64)?;
                    if expr_sp == 0 { return Err((MATHV_ERR_STACK_UNDERFLOW, op_off as u64)); }
                    if eheap_len >= expr_heap.len() { return Err((MATHV_ERR_LIMIT_ARENA, op_off as u64)); }
                    expr_sp -= 1; expr_heap[eheap_len] = HeapSlot { id: expr_stk[expr_sp], used: 0 }; eheap_len += 1;
                }
                0x05 => { // LOAD_EXPR
                    charge(&mut gas, max_steps, 1, op_off as u64)?;
                    let loff = cur; let sl = rd_uvar(&mpb_bytes[..proof_end], &mut cur)?;
                    if sl >= eheap_len as u64 { return Err((MATHV_ERR_BAD_HEAP_REF, loff as u64)); }
                    if expr_sp >= max_stack { return Err((MATHV_ERR_LIMIT_STACK, op_off as u64)); }
                    expr_heap[sl as usize].used = 1; expr_stk[expr_sp] = expr_heap[sl as usize].id; expr_sp += 1;
                }
                0x06 => { // PUSH_HYP
                    charge(&mut gas, max_steps, 1, op_off as u64)?;
                    let hoff = cur; let hi = rd_uvar(&mpb_bytes[..proof_end], &mut cur)?;
                    if hi >= tgt.hyp_count as u64 { return Err((MATHV_ERR_BAD_HYP_REF, hoff as u64)); }
                    if proof_sp >= max_stack { return Err((MATHV_ERR_LIMIT_STACK, op_off as u64)); }
                    proof_stk[proof_sp] = target_hyps[hi as usize]; proof_sp += 1;
                }
                0x07 => { // STORE_PROOF
                    charge(&mut gas, max_steps, 1, op_off as u64)?;
                    if proof_sp == 0 { return Err((MATHV_ERR_STACK_UNDERFLOW, op_off as u64)); }
                    if pheap_len >= proof_heap.len() { return Err((MATHV_ERR_LIMIT_ARENA, op_off as u64)); }
                    proof_sp -= 1; proof_heap[pheap_len] = HeapSlot { id: proof_stk[proof_sp], used: 0 }; pheap_len += 1;
                }
                0x08 => { // LOAD_PROOF
                    charge(&mut gas, max_steps, 1, op_off as u64)?;
                    let loff = cur; let sl = rd_uvar(&mpb_bytes[..proof_end], &mut cur)?;
                    if sl >= pheap_len as u64 { return Err((MATHV_ERR_BAD_HEAP_REF, loff as u64)); }
                    if proof_sp >= max_stack { return Err((MATHV_ERR_LIMIT_STACK, op_off as u64)); }
                    proof_heap[sl as usize].used = 1; proof_stk[proof_sp] = proof_heap[sl as usize].id; proof_sp += 1;
                }
                0x09 | 0x0A => { // APPLY_AXIOM / APPLY_THM
                    let is_ax = op == 0x09;
                    let want = if is_ax { DECL_AXIOM } else { DECL_IMPORT_THM };
                    let err_u = if is_ax { MATHV_ERR_UNDECLARED_AXIOM } else { MATHV_ERR_UNDECLARED_DEP };
                    let soff = cur; let si = rd_uvar(&mpb_bytes[..proof_end], &mut cur)?;
                    if si >= stmt_len as u64 || stmts[si as usize].kind != want { return Err((err_u, soff as u64)); }
                    let st = stmts[si as usize];
                    let hidx = find_sorted_hash(if is_ax { axiom_hashes } else { dep_hashes }, &st.hash).ok_or((err_u, soff as u64))?;
                    if is_ax { axiom_used[hidx] = 1; } else { dep_used[hidx] = 1; }
                    charge(&mut gas, max_steps, 2 + st.binder_count as u64 + st.hyp_count as u64, op_off as u64)?;
                    if expr_sp < st.binder_count as usize || proof_sp < st.hyp_count as usize {
                        return Err((MATHV_ERR_STACK_UNDERFLOW, op_off as u64));
                    }
                    let sub_start = expr_sp - st.binder_count as usize;
                    let sub = &expr_stk[sub_start..expr_sp];
                    let mut slot_map = [0u8; 64];
                    let mut used_bound = 0u64;
                    let bslice = &binders[st.binder_off as usize..(st.binder_off + st.binder_count) as usize];
                    for (i, p) in bslice.iter().enumerate() {
                        let a = &pool.nodes[sub[i] as usize];
                        if a.sort_idx != p.sort_idx { return Err((MATHV_ERR_SORT_MISMATCH, op_off as u64)); }
                        if p.is_bound != 0 {
                            if a.is_var == 0 || a.id as usize >= local_len || locals[a.id as usize].is_bound == 0 {
                                return Err((MATHV_ERR_BOUND_ARG_NOT_VAR, op_off as u64));
                            }
                            let ls = locals[a.id as usize].slot as u8;
                            if ((used_bound >> ls) & 1) != 0 { return Err((MATHV_ERR_BOUND_VAR_COLLISION, op_off as u64)); }
                            used_bound |= 1u64 << ls; slot_map[p.slot as usize] = ls;
                        }
                    }
                    for (i, p) in bslice.iter().enumerate() {
                        if p.is_bound == 0 {
                            let forbidden = used_bound & !expand_dep_mask(p.dep_mask, &slot_map);
                            if (pool.nodes[sub[i] as usize].deps & forbidden) != 0 {
                                return Err((MATHV_ERR_DEP_DISJOINT_FAIL, op_off as u64));
                            }
                        }
                    }
                    let pbase = proof_sp - st.hyp_count as usize;
                    let mut tc = 0usize;
                    let mut sub_res: KResult<u32> = Ok(0);
                    for j in 0..st.hyp_count as usize {
                        match subst_spec(&mut pool, &mut gas, stmt_hyps[st.hyp_off as usize + j], sub, memo, memo_touched, &mut tc, sub_ws, tmp_args, &locals[..local_len], op_off as u64) {
                            Ok(exp_id) => {
                                if proof_stk[pbase + j] != exp_id { sub_res = Err((MATHV_ERR_HYP_MISMATCH, op_off as u64)); break; }
                            }
                            Err(e) => { sub_res = Err(e); break; }
                        }
                    }
                    if sub_res.is_ok() {
                        sub_res = subst_spec(&mut pool, &mut gas, st.concl_node, sub, memo, memo_touched, &mut tc, sub_ws, tmp_args, &locals[..local_len], op_off as u64);
                    }
                    for k in 0..tc { memo[memo_touched[k] as usize] = ID_NONE; }
                    let concl_id = sub_res?;
                    expr_sp = sub_start; proof_sp = pbase;
                    if proof_sp >= max_stack { return Err((MATHV_ERR_LIMIT_STACK, op_off as u64)); }
                    proof_stk[proof_sp] = concl_id; proof_sp += 1;
                }
                0x0B => { // CAST_CONV
                    charge(&mut gas, max_steps, 2, op_off as u64)?;
                    if expr_sp == 0 || proof_sp == 0 { return Err((MATHV_ERR_STACK_UNDERFLOW, op_off as u64)); }
                    expr_sp -= 1; let te = expr_stk[expr_sp];
                    proof_sp -= 1; let pp = proof_stk[proof_sp];
                    let ts = pool.nodes[te as usize].sort_idx;
                    if (sorts[ts as usize].flags & MATHV_SORT_PROVABLE) == 0 { return Err((MATHV_ERR_NOT_PROVABLE_SORT, op_off as u64)); }
                    if ts != pool.nodes[pp as usize].sort_idx { return Err((MATHV_ERR_SORT_MISMATCH, op_off as u64)); }
                    if conv_sp >= max_stack { return Err((MATHV_ERR_LIMIT_STACK, op_off as u64)); }
                    proof_stk[proof_sp] = te; proof_sp += 1;
                    conv_stk[conv_sp] = ConvItem { lhs: pp, rhs: te }; conv_sp += 1;
                }
                0x0C => { // CONV_REFL
                    charge(&mut gas, max_steps, 1, op_off as u64)?;
                    if conv_sp == 0 { return Err((MATHV_ERR_STACK_UNDERFLOW, op_off as u64)); }
                    conv_sp -= 1; let cv = conv_stk[conv_sp];
                    if cv.lhs != cv.rhs { return Err((MATHV_ERR_CONV_MISMATCH, op_off as u64)); }
                }
                0x0D => { // CONV_SYM
                    charge(&mut gas, max_steps, 1, op_off as u64)?;
                    if conv_sp == 0 { return Err((MATHV_ERR_STACK_UNDERFLOW, op_off as u64)); }
                    let cv = &mut conv_stk[conv_sp - 1]; core::mem::swap(&mut cv.lhs, &mut cv.rhs);
                }
                0x0E => { // CONV_TRANS
                    charge(&mut gas, max_steps, 2, op_off as u64)?;
                    if expr_sp == 0 || conv_sp == 0 { return Err((MATHV_ERR_STACK_UNDERFLOW, op_off as u64)); }
                    expr_sp -= 1; let mid = expr_stk[expr_sp];
                    conv_sp -= 1; let cv = conv_stk[conv_sp];
                    if pool.nodes[mid as usize].sort_idx != pool.nodes[cv.lhs as usize].sort_idx { return Err((MATHV_ERR_SORT_MISMATCH, op_off as u64)); }
                    if conv_sp + 2 > max_stack { return Err((MATHV_ERR_LIMIT_STACK, op_off as u64)); }
                    conv_stk[conv_sp] = ConvItem { lhs: mid, rhs: cv.rhs }; conv_sp += 1;
                    conv_stk[conv_sp] = ConvItem { lhs: cv.lhs, rhs: mid }; conv_sp += 1;
                }
                0x0F => { // CONV_CONG
                    if conv_sp == 0 { return Err((MATHV_ERR_STACK_UNDERFLOW, op_off as u64)); }
                    conv_sp -= 1; let cv = conv_stk[conv_sp];
                    let l = pool.nodes[cv.lhs as usize];
                    let r = pool.nodes[cv.rhs as usize];
                    if l.is_var != 0 || r.is_var != 0 || l.id != r.id { return Err((MATHV_ERR_CONV_MISMATCH, op_off as u64)); }
                    charge(&mut gas, max_steps, 1 + l.arg_count as u64, op_off as u64)?;
                    if conv_sp + l.arg_count as usize > max_stack { return Err((MATHV_ERR_LIMIT_STACK, op_off as u64)); }
                    for i in (0..l.arg_count as usize).rev() {
                        conv_stk[conv_sp] = ConvItem { lhs: pool.args[l.arg_off as usize + i], rhs: pool.args[r.arg_off as usize + i] };
                        conv_sp += 1;
                    }
                }
                0x10 => { // CONV_UNFOLD
                    let dcoff = cur; let dc = rd_uvar(&mpb_bytes[..proof_end], &mut cur)?;
                    charge(&mut gas, max_steps, 2 + dc, op_off as u64)?;
                    if conv_sp == 0 { return Err((MATHV_ERR_STACK_UNDERFLOW, op_off as u64)); }
                    conv_sp -= 1; let cv = conv_stk[conv_sp];
                    let l = pool.nodes[cv.lhs as usize];
                    if l.is_var != 0 || terms[l.id as usize].kind != 1 { return Err((MATHV_ERR_CONV_NOT_DEF, op_off as u64)); }
                    let d = terms[l.id as usize];
                    if dc != d.dummy_count as u64 { return Err((MATHV_ERR_BAD_DUMMY_COUNT, dcoff as u64)); }
                    let sub_tot = d.binder_count as usize + dc as usize;
                    if expr_sp + sub_tot > max_stack { return Err((MATHV_ERR_LIMIT_STACK, op_off as u64)); }
                    let mut arg_bound_mask = 0u64;
                    let mut arg_free_deps = 0u64;
                    for i in 0..d.binder_count as usize {
                        let aid = pool.args[l.arg_off as usize + i];
                        let an = pool.nodes[aid as usize];
                        if binders[d.binder_off as usize + i].is_bound != 0 {
                            arg_bound_mask |= 1u64 << (locals[an.id as usize].slot as u8);
                        }
                        arg_free_deps |= an.deps;
                        expr_stk[expr_sp + i] = aid;
                    }
                    let mut seen_dummy = 0u64;
                    for j in 0..dc as usize {
                        let dvoff = cur; let dv = rd_uvar(&mpb_bytes[..proof_end], &mut cur)?;
                        if dv >= local_len as u64 { return Err((MATHV_ERR_BAD_VAR_REF, dvoff as u64)); }
                        let lv = locals[dv as usize];
                        if lv.is_bound == 0 { return Err((MATHV_ERR_BOUND_ARG_NOT_VAR, dvoff as u64)); }
                        if lv.sort_idx != dummies[d.dummy_off as usize + j] { return Err((MATHV_ERR_SORT_MISMATCH, dvoff as u64)); }
                        let dbit = 1u64 << (lv.slot as u8);
                        if (seen_dummy & dbit) != 0 { return Err((MATHV_ERR_BOUND_VAR_COLLISION, dvoff as u64)); }
                        if ((arg_bound_mask & dbit) != 0) || ((arg_free_deps & dbit) != 0) {
                            return Err((MATHV_ERR_DUMMY_CAPTURE, dvoff as u64));
                        }
                        seen_dummy |= dbit;
                        expr_stk[expr_sp + d.binder_count as usize + j] = pool.intern_var(&locals[..local_len], dv as usize, dvoff as u64)?;
                    }
                    let mut tc = 0usize;
                    let r = subst_spec(&mut pool, &mut gas, d.body_node, &expr_stk[expr_sp..expr_sp + sub_tot], memo, memo_touched, &mut tc, sub_ws, tmp_args, &locals[..local_len], op_off as u64);
                    for k in 0..tc { memo[memo_touched[k] as usize] = ID_NONE; }
                    let unfolded = r?;
                    conv_stk[conv_sp] = ConvItem { lhs: unfolded, rhs: cv.rhs }; conv_sp += 1;
                }
                0x11 => { // END_PROOF
                    charge(&mut gas, max_steps, 1, op_off as u64)?;
                    if cur != proof_end { return Err((MATHV_ERR_TRAILING_BYTES, cur as u64)); }
                    if expr_sp != 0 { return Err((MATHV_ERR_STACK_RESIDUAL, op_off as u64)); }
                    if conv_sp != 0 { return Err((MATHV_ERR_CONV_OPEN, op_off as u64)); }
                    if proof_sp != 1 { return Err((MATHV_ERR_STACK_RESIDUAL, op_off as u64)); }
                    if proof_stk[0] != target_concl { return Err((MATHV_ERR_CONCL_MISMATCH, op_off as u64)); }
                    if dep_used.iter().any(|&u| u == 0) { return Err((MATHV_ERR_UNUSED_DEP, op_off as u64)); }
                    if axiom_used.iter().any(|&u| u == 0) { return Err((MATHV_ERR_UNUSED_AXIOM, op_off as u64)); }
                    if expr_heap[..eheap_len].iter().any(|h| h.used == 0) { return Err((MATHV_ERR_UNUSED_HEAP_SLOT, op_off as u64)); }
                    if proof_heap[..pheap_len].iter().any(|h| h.used == 0) { return Err((MATHV_ERR_UNUSED_HEAP_SLOT, op_off as u64)); }
                    saw_end = true;
                    break;
                }
                _ => return Err((MATHV_ERR_UNKNOWN_OPCODE, op_off as u64)),
            }
        }
        if !saw_end { return Err((MATHV_ERR_TRUNCATED, proof_end as u64)); }

        rc.axiom_hashes_len = axiom_count as u32;
        rc.dependency_hashes_len = dep_count as u32;
        if (axiom_count > 0 && !rc.axiom_hashes.is_null() && (rc.axiom_hashes_cap as usize) < axiom_count)
            || (rc.axiom_hashes.is_null() && rc.axiom_hashes_cap > 0)
        {
            return Err((MATHV_ERR_OUTPUT_CAP, 0));
        }
        if (dep_count > 0 && !rc.dependency_hashes.is_null() && (rc.dependency_hashes_cap as usize) < dep_count)
            || (rc.dependency_hashes.is_null() && rc.dependency_hashes_cap > 0)
        {
            return Err((MATHV_ERR_OUTPUT_CAP, 0));
        }
        if !rc.axiom_hashes.is_null() && axiom_count > 0 {
            let dst = unsafe { core::slice::from_raw_parts_mut(rc.axiom_hashes as *mut u8, axiom_count * 32) };
            dst.copy_from_slice(axiom_hashes);
        }
        if !rc.dependency_hashes.is_null() && dep_count > 0 {
            let dst = unsafe { core::slice::from_raw_parts_mut(rc.dependency_hashes as *mut u8, dep_count * 32) };
            dst.copy_from_slice(dep_hashes);
        }
        Ok(())
    };

    let res = run();
    rc.step_gas_used = gas;
    match res {
        Ok(()) => { rc.verdict = MATHV_VERDICT_ACCEPT; rc.error_code = MATHV_OK; rc.error_offset = 0; MATHV_VERDICT_ACCEPT }
        Err((code, off)) => { rc.verdict = MATHV_VERDICT_REJECT; rc.error_code = code; rc.error_offset = off; MATHV_VERDICT_REJECT }
    }
}

#[no_mangle]
pub extern "C" fn mathv_abi_version() -> u32 { MATHV_ABI_VERSION }

#[no_mangle]
pub extern "C" fn mathv_kernel_id() -> u32 { MATHV_KERNEL_RUST }

#[no_mangle]
pub extern "C" fn mathv_error_name(e: i32) -> *const c_char {
    let s: &'static [u8] = match e {
        MATHV_OK => b"MATHV_OK\0",
        MATHV_ERR_NULL_ARG => b"MATHV_ERR_NULL_ARG\0",
        MATHV_ERR_LIMIT_BYTES => b"MATHV_ERR_LIMIT_BYTES\0",
        MATHV_ERR_LIMIT_STEPS => b"MATHV_ERR_LIMIT_STEPS\0",
        MATHV_ERR_LIMIT_STACK => b"MATHV_ERR_LIMIT_STACK\0",
        MATHV_ERR_LIMIT_ARENA => b"MATHV_ERR_LIMIT_ARENA\0",
        MATHV_ERR_OUTPUT_CAP => b"MATHV_ERR_OUTPUT_CAP\0",
        MATHV_ERR_SPEC_REQUIRED => b"MATHV_ERR_SPEC_REQUIRED\0",
        MATHV_ERR_TRUNCATED => b"MATHV_ERR_TRUNCATED\0",
        MATHV_ERR_BAD_MAGIC => b"MATHV_ERR_BAD_MAGIC\0",
        MATHV_ERR_BAD_ABI_VERSION => b"MATHV_ERR_BAD_ABI_VERSION\0",
        MATHV_ERR_NONZERO_FLAGS => b"MATHV_ERR_NONZERO_FLAGS\0",
        MATHV_ERR_BAD_TOTAL_LEN => b"MATHV_ERR_BAD_TOTAL_LEN\0",
        MATHV_ERR_TRAILING_BYTES => b"MATHV_ERR_TRAILING_BYTES\0",
        MATHV_ERR_NON_CANONICAL_VARINT => b"MATHV_ERR_NON_CANONICAL_VARINT\0",
        MATHV_ERR_BAD_UTF8 => b"MATHV_ERR_BAD_UTF8\0",
        MATHV_ERR_UNSORTED_TABLE => b"MATHV_ERR_UNSORTED_TABLE\0",
        MATHV_ERR_DUPLICATE_HASH => b"MATHV_ERR_DUPLICATE_HASH\0",
        MATHV_ERR_RESERVED_BITS => b"MATHV_ERR_RESERVED_BITS\0",
        MATHV_ERR_UNKNOWN_OPCODE => b"MATHV_ERR_UNKNOWN_OPCODE\0",
        MATHV_ERR_SPEC_HASH_MISMATCH => b"MATHV_ERR_SPEC_HASH_MISMATCH\0",
        MATHV_ERR_THM_HASH_MISMATCH => b"MATHV_ERR_THM_HASH_MISMATCH\0",
        MATHV_ERR_TOO_MANY_SORTS => b"MATHV_ERR_TOO_MANY_SORTS\0",
        MATHV_ERR_BAD_SORT_FLAGS => b"MATHV_ERR_BAD_SORT_FLAGS\0",
        MATHV_ERR_BAD_SORT_REF => b"MATHV_ERR_BAD_SORT_REF\0",
        MATHV_ERR_BAD_TERM_KIND => b"MATHV_ERR_BAD_TERM_KIND\0",
        MATHV_ERR_BAD_TERM_REF => b"MATHV_ERR_BAD_TERM_REF\0",
        MATHV_ERR_TOO_MANY_BOUND_VARS => b"MATHV_ERR_TOO_MANY_BOUND_VARS\0",
        MATHV_ERR_BAD_DEP_MASK => b"MATHV_ERR_BAD_DEP_MASK\0",
        MATHV_ERR_UNDECLARED_AXIOM => b"MATHV_ERR_UNDECLARED_AXIOM\0",
        MATHV_ERR_UNDECLARED_DEP => b"MATHV_ERR_UNDECLARED_DEP\0",
        MATHV_ERR_UNUSED_AXIOM => b"MATHV_ERR_UNUSED_AXIOM\0",
        MATHV_ERR_UNUSED_DEP => b"MATHV_ERR_UNUSED_DEP\0",
        MATHV_ERR_BAD_DECL_ORDER => b"MATHV_ERR_BAD_DECL_ORDER\0",
        MATHV_ERR_DEF_BAD_DUMMY => b"MATHV_ERR_DEF_BAD_DUMMY\0",
        MATHV_ERR_BAD_DECL_KIND => b"MATHV_ERR_BAD_DECL_KIND\0",
        MATHV_ERR_STACK_UNDERFLOW => b"MATHV_ERR_STACK_UNDERFLOW\0",
        MATHV_ERR_STACK_RESIDUAL => b"MATHV_ERR_STACK_RESIDUAL\0",
        MATHV_ERR_BAD_VAR_REF => b"MATHV_ERR_BAD_VAR_REF\0",
        MATHV_ERR_BAD_HYP_REF => b"MATHV_ERR_BAD_HYP_REF\0",
        MATHV_ERR_BAD_HEAP_REF => b"MATHV_ERR_BAD_HEAP_REF\0",
        MATHV_ERR_UNUSED_HEAP_SLOT => b"MATHV_ERR_UNUSED_HEAP_SLOT\0",
        MATHV_ERR_SORT_MISMATCH => b"MATHV_ERR_SORT_MISMATCH\0",
        MATHV_ERR_STRICT_SORT_BOUND => b"MATHV_ERR_STRICT_SORT_BOUND\0",
        MATHV_ERR_BOUND_ARG_NOT_VAR => b"MATHV_ERR_BOUND_ARG_NOT_VAR\0",
        MATHV_ERR_BOUND_VAR_COLLISION => b"MATHV_ERR_BOUND_VAR_COLLISION\0",
        MATHV_ERR_DEP_DISJOINT_FAIL => b"MATHV_ERR_DEP_DISJOINT_FAIL\0",
        MATHV_ERR_HYP_MISMATCH => b"MATHV_ERR_HYP_MISMATCH\0",
        MATHV_ERR_NOT_PROVABLE_SORT => b"MATHV_ERR_NOT_PROVABLE_SORT\0",
        MATHV_ERR_CONV_MISMATCH => b"MATHV_ERR_CONV_MISMATCH\0",
        MATHV_ERR_CONV_NOT_DEF => b"MATHV_ERR_CONV_NOT_DEF\0",
        MATHV_ERR_CONV_OPEN => b"MATHV_ERR_CONV_OPEN\0",
        MATHV_ERR_CONCL_MISMATCH => b"MATHV_ERR_CONCL_MISMATCH\0",
        MATHV_ERR_BAD_DUMMY_COUNT => b"MATHV_ERR_BAD_DUMMY_COUNT\0",
        MATHV_ERR_DUMMY_CAPTURE => b"MATHV_ERR_DUMMY_CAPTURE\0",
        MATHV_ERR_TARGET_NOT_FOUND => b"MATHV_ERR_TARGET_NOT_FOUND\0",
        MATHV_ERR_NON_CANONICAL_BOOL => b"MATHV_ERR_NON_CANONICAL_BOOL\0",
        MATHV_ERR_PURE_SORT_BINDER => b"MATHV_ERR_PURE_SORT_BINDER\0",
        _ => b"MATHV_ERR_UNKNOWN\0",
    };
    s.as_ptr() as *const c_char
}

#[no_mangle]
pub unsafe extern "C" fn mathv_verify(
    spec_bytes: *const u8, spec_len: usize,
    mpb_bytes: *const u8, mpb_len: usize,
    strict_flags: u32, limits: *const VerifyLimits,
    arena: *mut u8, arena_len: usize,
    out_receipt: *mut VerifyReceipt,
) -> i32 {
    if out_receipt.is_null() { return MATHV_VERDICT_REJECT; }
    let rc = &mut *out_receipt;
    let ax_ptr = rc.axiom_hashes; let ax_cap = rc.axiom_hashes_cap;
    let dp_ptr = rc.dependency_hashes; let dp_cap = rc.dependency_hashes_cap;
    *rc = VerifyReceipt {
        verdict: MATHV_VERDICT_REJECT, error_code: MATHV_OK,
        kernel_abi_version: MATHV_ABI_VERSION, kernel_id: MATHV_KERNEL_RUST,
        error_offset: 0, spec_hash: [0; 32], theorem_hash: [0; 32], proof_hash: [0; 32],
        axiom_hashes: ax_ptr, axiom_hashes_cap: ax_cap, axiom_hashes_len: 0,
        dependency_hashes: dp_ptr, dependency_hashes_cap: dp_cap, dependency_hashes_len: 0,
        step_gas_used: 0, byte_size: mpb_len as u64,
    };
    if limits.is_null() { rc.error_code = MATHV_ERR_NULL_ARG; return MATHV_VERDICT_REJECT; }
    if spec_bytes.is_null() || spec_len == 0 { rc.error_code = MATHV_ERR_SPEC_REQUIRED; return MATHV_VERDICT_REJECT; }
    if mpb_bytes.is_null() { rc.error_code = MATHV_ERR_NULL_ARG; return MATHV_VERDICT_REJECT; }
    if arena.is_null() && arena_len > 0 { rc.error_code = MATHV_ERR_NULL_ARG; return MATHV_VERDICT_REJECT; }
    let s = core::slice::from_raw_parts(spec_bytes, spec_len);
    let m = core::slice::from_raw_parts(mpb_bytes, mpb_len);
    let a = if arena_len == 0 { &mut [] } else { core::slice::from_raw_parts_mut(arena, arena_len) };
    verify_inner(s, m, strict_flags, &*limits, a, rc)
}

#[cfg(not(feature = "std"))]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { loop {} }
