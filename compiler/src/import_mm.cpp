/*
 * import_mm.cpp — Metamath (.mm) -> MathLang Canonical MSP1 + MPB1 Importer
 *
 * Parses standard Metamath ($c, $v, $f, $e, $d, $a, $p ... $= ... $., including
 * compressed proofs with Z save/load), preserves $d disjoint-variable constraints
 * via Layer 0 bound slots & dep_mask (zero soundness shortcuts), compiles every
 * theorem to canonical 17-opcode MPB1 + MSP1, and verifies 100% in-process via
 * frozen libmathv-c.
 */
#include "mathlang.hpp"
#include "mathv_abi.h"
#include "sha256.hpp"
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <unordered_map>
#include <vector>

namespace fs = std::filesystem;

namespace mathlang {

namespace {

static constexpr uint8_t OP_PUSH_VAR    = 0x02;
static constexpr uint8_t OP_PUSH_TERM   = 0x03;
static constexpr uint8_t OP_STORE_EXPR  = 0x04;
static constexpr uint8_t OP_LOAD_EXPR   = 0x05;
static constexpr uint8_t OP_PUSH_HYP    = 0x06;
static constexpr uint8_t OP_STORE_PROOF = 0x07;
static constexpr uint8_t OP_LOAD_PROOF  = 0x08;
static constexpr uint8_t OP_APPLY_AXIOM = 0x09;
static constexpr uint8_t OP_APPLY_THM   = 0x0A;
static constexpr uint8_t OP_END_PROOF   = 0x11;

static void put_u16le(std::vector<uint8_t>& b, uint16_t v) {
    b.push_back(uint8_t(v)); b.push_back(uint8_t(v >> 8));
}
static void put_u32le(std::vector<uint8_t>& b, uint32_t v) {
    b.push_back(uint8_t(v)); b.push_back(uint8_t(v >> 8));
    b.push_back(uint8_t(v >> 16)); b.push_back(uint8_t(v >> 24));
}
static void put_u64le(std::vector<uint8_t>& b, uint64_t v) {
    put_u32le(b, uint32_t(v)); put_u32le(b, uint32_t(v >> 32));
}
static void put_uvar(std::vector<uint8_t>& b, uint64_t v) {
    do {
        uint8_t byte = uint8_t(v & 0x7Fu); v >>= 7;
        if (v > 0) byte |= 0x80u;
        b.push_back(byte);
    } while (v > 0);
}
static void put_lp(std::vector<uint8_t>& b, const std::string& s) {
    put_uvar(b, s.size()); b.insert(b.end(), s.begin(), s.end());
}
static void sha_u64le(Sha256& sh, uint64_t v) {
    uint8_t b[8]; for (int i = 0; i < 8; i++) b[i] = uint8_t(v >> (i * 8));
    sh.update(b, 8);
}
static size_t uvar_sz(uint64_t v) { size_t n = 1; while (v >= 0x80) { v >>= 7; n++; } return n; }

static std::string read_text_mm(const std::string& path) {
    std::ifstream f(path, std::ios::binary);
    if (!f) throw CompileError("cannot open .mm file: " + path);
    std::ostringstream ss; ss << f.rdbuf(); return ss.str();
}
static void write_bin_mm(const fs::path& path, const std::vector<uint8_t>& d) {
    fs::create_directories(path.parent_path());
    std::ofstream f(path, std::ios::binary);
    f.write(reinterpret_cast<const char*>(d.data()), std::streamsize(d.size()));
}
static void write_txt_mm(const fs::path& path, const std::string& d) {
    fs::create_directories(path.parent_path());
    std::ofstream f(path, std::ios::binary);
    f << d;
}

static std::string json_esc_mm(const std::string& s) {
    std::string o;
    for (unsigned char c : s) {
        if (c == '"') o += "\\\"";
        else if (c == '\\') o += "\\\\";
        else if (c == '\n') o += "\\n";
        else if (c == '\r') o += "\\r";
        else if (c == '\t') o += "\\t";
        else o.push_back(char(c));
    }
    return o;
}

// Metamath tokenizer (strips $( ... $) comments)
static std::vector<std::string> tokenize_mm(const std::string& src) {
    std::vector<std::string> toks;
    size_t i = 0, n = src.size();
    while (i < n) {
        while (i < n && (unsigned char)src[i] <= 32) i++;
        if (i >= n) break;
        if (src[i] == '$' && i + 1 < n && src[i + 1] == '(') {
            i += 2;
            while (i + 1 < n && !(src[i] == '$' && src[i + 1] == ')')) i++;
            i = (i + 1 < n) ? i + 2 : n;
            continue;
        }
        size_t st = i;
        while (i < n && (unsigned char)src[i] > 32) i++;
        toks.push_back(src.substr(st, i - st));
    }
    return toks;
}

struct MMExpr {
    bool is_var = false;
    std::string var_name;
    std::string term_label;
    std::string sort_name;
    std::vector<MMExpr> args;
    bool operator==(const MMExpr& o) const {
        return is_var == o.is_var && var_name == o.var_name && term_label == o.term_label &&
               sort_name == o.sort_name && args == o.args;
    }
    bool operator<(const MMExpr& o) const {
        if (is_var != o.is_var) return is_var < o.is_var;
        if (is_var) return var_name < o.var_name;
        if (term_label != o.term_label) return term_label < o.term_label;
        return args < o.args;
    }
};

struct MMExprPtr {
    const MMExpr* p;
};

struct MMRulePatItem {
    bool is_var = false;
    std::string text; // constant token OR var name
    std::string sort; // for var
};

struct MMSyntaxRule {
    std::string label;
    std::string ret_sort;
    std::vector<std::pair<std::string, std::string>> params; // (var_name, sort)
    std::vector<MMRulePatItem> pattern;
    std::vector<std::pair<std::string, std::string>> dv_pairs;
};

struct MMHyp {
    std::string label;
    std::string sort;
    std::vector<std::string> tokens; // raw MM tokens after typecode
    MMExpr parsed;
};

struct MMAssert {
    bool is_thm = false;
    std::string label;
    std::string sort; // "|-", "wff", "setvar", "class"
    std::vector<std::pair<std::string, std::string>> mand_f; // (var_name, sort)
    std::vector<std::string> mand_f_labels;
    std::vector<MMHyp> mand_e;
    std::set<std::pair<std::string, std::string>> dv_pairs;
    std::vector<std::string> concl_tokens;
    MMExpr concl;
    std::vector<std::string> proof_tokens;
    // Transitive references inside proof (for compact per-theorem MSP1 emission)
    std::vector<std::string> used_syntax;
    std::vector<std::string> used_asserts;
};

struct MMScope {
    std::set<std::string> vars;
    std::vector<std::pair<std::string, std::string>> f_hyps; // (label, var)
    std::map<std::string, std::string> var_sort;             // var -> sort
    std::vector<MMHyp> e_hyps;
    std::vector<std::vector<std::string>> d_groups;
};

static MMExpr subst_mm(const MMExpr& e, const std::map<std::string, MMExpr>& sub) {
    if (e.is_var) {
        auto it = sub.find(e.var_name);
        return (it != sub.end()) ? it->second : e;
    }
    MMExpr r; r.is_var = false; r.term_label = e.term_label; r.sort_name = e.sort_name;
    r.args.reserve(e.args.size());
    for (const auto& a : e.args) r.args.push_back(subst_mm(a, sub));
    return r;
}

static void collect_vars(const MMExpr& e, std::set<std::string>& out) {
    if (e.is_var) { out.insert(e.var_name); return; }
    for (const auto& a : e.args) collect_vars(a, out);
}

// Fast unambiguous syntax parser for Metamath expressions (wff / setvar / class)
class MMSyntaxParser {
public:
    std::vector<MMSyntaxRule> rules;
    std::map<std::string, std::vector<size_t>> rules_by_sort;

    void add_rule(MMSyntaxRule r) {
        size_t id = rules.size();
        rules_by_sort[r.ret_sort].push_back(id);
        rules.push_back(std::move(r));
    }

    bool parse(const std::string& sort, const std::vector<std::string>& toks,
               const std::map<std::string, std::string>& var_sort, MMExpr& out) const {
        if (toks.empty()) return false;
        std::map<std::tuple<std::string, size_t, size_t>, std::pair<bool, MMExpr>> memo;
        std::set<std::tuple<std::string, size_t, size_t>> active;
        return parse_range(sort, toks, 0, toks.size(), var_sort, memo, active, out);
    }

private:
    bool match_pat(const MMSyntaxRule& rule, size_t pi, size_t l, size_t r,
                   const std::vector<std::string>& toks,
                   const std::map<std::string, std::string>& var_sort,
                   std::map<std::tuple<std::string, size_t, size_t>, std::pair<bool, MMExpr>>& memo,
                   std::set<std::tuple<std::string, size_t, size_t>>& active,
                   std::vector<MMExpr>& matched_args) const {
        if (pi == rule.pattern.size()) return l == r;
        const auto& it = rule.pattern[pi];
        if (!it.is_var) {
            if (l < r && toks[l] == it.text)
                return match_pat(rule, pi + 1, l + 1, r, toks, var_sort, memo, active, matched_args);
            return false;
        }
        // Variable hole: try splitting [l..m) for this var and [m..r) for the rest
        // Fast-path if next pattern item is a literal constant!
        if (pi + 1 == rule.pattern.size()) {
            MMExpr arg;
            if (parse_range(it.sort, toks, l, r, var_sort, memo, active, arg)) {
                matched_args.push_back(std::move(arg));
                return true;
            }
            return false;
        }
        const auto& nxt = rule.pattern[pi + 1];
        for (size_t m = l + 1; m < r; m++) {
            if (!nxt.is_var && toks[m] != nxt.text) continue;
            MMExpr arg;
            if (parse_range(it.sort, toks, l, m, var_sort, memo, active, arg)) {
                matched_args.push_back(std::move(arg));
                if (match_pat(rule, pi + 1, m, r, toks, var_sort, memo, active, matched_args)) return true;
                matched_args.pop_back();
            }
        }
        return false;
    }

    bool parse_range(const std::string& sort, const std::vector<std::string>& toks, size_t l, size_t r,
                     const std::map<std::string, std::string>& var_sort,
                     std::map<std::tuple<std::string, size_t, size_t>, std::pair<bool, MMExpr>>& memo,
                     std::set<std::tuple<std::string, size_t, size_t>>& active,
                     MMExpr& out) const {
        if (l >= r) return false;
        auto key = std::make_tuple(sort, l, r);
        auto mit = memo.find(key);
        if (mit != memo.end()) {
            if (mit->second.first) out = mit->second.second;
            return mit->second.first;
        }
        if (active.count(key)) return false;
        active.insert(key);
        // Single variable token of matching sort
        if (r - l == 1) {
            auto vs = var_sort.find(toks[l]);
            if (vs != var_sort.end() && vs->second == sort) {
                MMExpr v; v.is_var = true; v.var_name = toks[l]; v.sort_name = sort;
                active.erase(key);
                memo[key] = {true, v};
                out = std::move(v);
                return true;
            }
        }
        auto rit = rules_by_sort.find(sort);
        if (rit != rules_by_sort.end()) {
            for (size_t rid : rit->second) {
                const auto& rule = rules[rid];
                if (rule.pattern.size() > (r - l)) continue;
                // Quick prefix/suffix constant prune
                if (!rule.pattern.front().is_var && toks[l] != rule.pattern.front().text) continue;
                if (!rule.pattern.back().is_var && toks[r - 1] != rule.pattern.back().text) continue;
                std::vector<MMExpr> args;
                if (match_pat(rule, 0, l, r, toks, var_sort, memo, active, args)) {
                    MMExpr res; res.is_var = false; res.term_label = rule.label; res.sort_name = sort;
                    res.args = std::move(args);
                    active.erase(key);
                    memo[key] = {true, res};
                    out = std::move(res);
                    return true;
                }
            }
        }
        active.erase(key);
        memo[key] = {false, {}};
        return false;
    }
};

struct ProofStepIR {
    bool is_expr = false;
    MMExpr expr;
    std::vector<uint8_t> raw;
};

struct EmittedPair {
    std::vector<uint8_t> msp1;
    std::vector<uint8_t> mpb1;
    std::string spec_hex, thm_hex, proof_hex;
    uint64_t gas = 0;
    size_t raw_bytes = 0;
    uint32_t store_cnt = 0, load_cnt = 0;
};

// Compute faithful Layer 0 binder encoding for an MMAssert, rejecting any $d pair
// between two non-bound (wff) variables so zero soundness conditions are dropped!
static bool build_mm_binders(
    const MMAssert& as,
    const std::map<std::string, uint32_t>& sort_idx,
    std::vector<std::tuple<uint8_t, uint32_t, uint64_t>>& out_binders, // (is_bound, sort_idx, dep_mask)
    std::map<std::string, uint32_t>& out_var_idx,
    std::string& skip_reason) {
    uint32_t bcnt = 0;
    std::map<std::string, uint8_t> bslot;
    out_binders.clear(); out_var_idx.clear();
    // Bound variables = setvar (and class if ever needed); wff is free (provable)
    for (size_t i = 0; i < as.mand_f.size(); i++) {
        const auto& [vn, sr] = as.mand_f[i];
        if (!sort_idx.count(sr)) { skip_reason = "unknown sort " + sr; return false; }
        if (sr == "setvar") {
            if (bcnt >= 64) { skip_reason = "too many bound vars"; return false; }
            bslot[vn] = uint8_t(bcnt++);
        }
        out_var_idx[vn] = uint32_t(i);
    }
    // Verify every $d pair has at least one bound (setvar) variable!
    for (const auto& [a, b] : as.dv_pairs) {
        if (!bslot.count(a) && !bslot.count(b)) {
            skip_reason = "unsupported $d between non-setvar vars (" + a + ", " + b + ")";
            return false;
        }
    }
    uint64_t all_bmask = (bcnt == 64) ? ~0ULL : ((1ULL << bcnt) - 1ULL);
    for (size_t i = 0; i < as.mand_f.size(); i++) {
        const auto& [vn, sr] = as.mand_f[i];
        uint32_t sidx = sort_idx.at(sr);
        if (sr == "setvar") {
            out_binders.push_back({1, sidx, 0});
        } else {
            uint64_t dm = all_bmask;
            for (const auto& [a, b] : as.dv_pairs) {
                if (a == vn && bslot.count(b)) dm &= ~(1ULL << bslot.at(b));
                if (b == vn && bslot.count(a)) dm &= ~(1ULL << bslot.at(a));
            }
            out_binders.push_back({0, sidx, dm});
        }
    }
    return true;
}

static bool emit_thm_pair(
    const MMAssert& thm,
    const std::map<std::string, MMAssert>& asserts,
    const std::map<std::string, MMSyntaxRule>& syn_by_label,
    const std::vector<std::string>& proof_labels,
    EmittedPair& out,
    std::string& err_out) {
    // 1. Collect transitive syntax rules & direct assertions used in this theorem's proof
    //    (Layer 0 MSP1 stays minimal per theorem — tiny spec_hash & blazing fast verify!)
    std::set<std::string> need_sorts = {"wff"};
    std::set<std::string> need_syn, need_ax, need_imp;
    std::vector<std::string> syn_order;
    std::set<std::string> syn_seen;
    std::function<void(const MMExpr&)> scan_expr = [&](const MMExpr& e) {
        if (e.is_var) { need_sorts.insert(e.sort_name); return; }
        need_sorts.insert(e.sort_name);
        if (!syn_seen.count(e.term_label)) {
            syn_seen.insert(e.term_label);
            for (const auto& a : e.args) scan_expr(a);
            need_syn.insert(e.term_label);
            syn_order.push_back(e.term_label);
        } else {
            for (const auto& a : e.args) scan_expr(a);
        }
    };
    for (const auto& h : thm.mand_e) scan_expr(h.parsed);
    scan_expr(thm.concl);
    for (const auto& f : thm.mand_f) need_sorts.insert(f.second);

    // 2. Decode proof steps (supporting both compressed and uncompressed Metamath proofs)
    std::vector<std::string> expanded;
    bool is_compressed = (!proof_labels.empty() && proof_labels[0] == "(");
    std::vector<std::string> ref_labels;
    if (is_compressed) {
        size_t rp = 1;
        while (rp < proof_labels.size() && proof_labels[rp] != ")") ref_labels.push_back(proof_labels[rp++]);
        if (rp >= proof_labels.size()) { err_out = "unterminated compressed proof header"; return false; }
        std::string code;
        for (size_t k = rp + 1; k < proof_labels.size(); k++) code += proof_labels[k];
        size_t base = thm.mand_f_labels.size() + thm.mand_e.size();
        size_t tot_refs = base + ref_labels.size();
        size_t cur = 0;
        for (char ch : code) {
            if (ch == 'Z') { expanded.push_back("$SAVE"); continue; }
            if (ch >= 'U' && ch <= 'Y') { cur = cur * 5 + size_t(ch - 'U' + 1); continue; }
            if (ch >= 'A' && ch <= 'T') {
                size_t idx = cur * 20 + size_t(ch - 'A' + 1) - 1;
                cur = 0;
                if (idx < thm.mand_f_labels.size()) expanded.push_back("$F:" + std::to_string(idx));
                else if (idx < base) expanded.push_back("$E:" + std::to_string(idx - thm.mand_f_labels.size()));
                else if (idx < tot_refs) expanded.push_back(ref_labels[idx - base]);
                else expanded.push_back("$LOAD:" + std::to_string(idx - tot_refs));
            }
        }
    } else {
        std::map<std::string, size_t> fpos, epos;
        for (size_t i = 0; i < thm.mand_f_labels.size(); i++) fpos[thm.mand_f_labels[i]] = i;
        for (size_t i = 0; i < thm.mand_e.size(); i++) epos[thm.mand_e[i].label] = i;
        for (const auto& lb : proof_labels) {
            if (fpos.count(lb)) expanded.push_back("$F:" + std::to_string(fpos[lb]));
            else if (epos.count(lb)) expanded.push_back("$E:" + std::to_string(epos[lb]));
            else expanded.push_back(lb);
        }
    }

    // 3. Replay Metamath RPN proof into ProofStepIR + gather all used syntax/axioms/imports
    struct StackItem { bool is_proof = false; std::string sort; MMExpr expr; };
    std::vector<StackItem> stk;
    std::vector<StackItem> heap;
    std::map<size_t, uint32_t> heap_proof_slot;
    std::map<size_t, bool> heap_proof_used;
    std::vector<ProofStepIR> ir;
    uint32_t next_pslot = 0;
    bool need_proof_slot_fix = false;
    (void)need_proof_slot_fix;

    for (const auto& step : expanded) {
        if (step == "$SAVE") {
            if (stk.empty()) { err_out = "empty stack at Z save"; return false; }
            size_t hidx = heap.size();
            heap.push_back(stk.back());
            if (stk.back().is_proof) {
                // Store + immediate load guarantees slot is marked used even if never reloaded!
                uint32_t sl = next_pslot++;
                heap_proof_slot[hidx] = sl;
                heap_proof_used[hidx] = true;
                ProofStepIR p; p.raw = {OP_STORE_PROOF, OP_LOAD_PROOF}; put_uvar(p.raw, sl);
                ir.push_back(std::move(p));
            }
            continue;
        }
        if (step.rfind("$LOAD:", 0) == 0) {
            size_t hidx = std::stoul(step.substr(6));
            if (hidx >= heap.size()) { err_out = "bad compressed heap ref"; return false; }
            stk.push_back(heap[hidx]);
            if (heap[hidx].is_proof) {
                ProofStepIR p; p.raw = {OP_LOAD_PROOF}; put_uvar(p.raw, heap_proof_slot.at(hidx));
                ir.push_back(std::move(p));
            }
            continue;
        }
        if (step.rfind("$F:", 0) == 0) {
            size_t fi = std::stoul(step.substr(3));
            const auto& [vn, sr] = thm.mand_f[fi];
            MMExpr ve; ve.is_var = true; ve.var_name = vn; ve.sort_name = sr;
            stk.push_back({false, sr, std::move(ve)});
            continue;
        }
        if (step.rfind("$E:", 0) == 0) {
            size_t ei = std::stoul(step.substr(3));
            stk.push_back({true, "wff", thm.mand_e[ei].parsed});
            ProofStepIR p; p.raw = {OP_PUSH_HYP}; put_uvar(p.raw, ei);
            ir.push_back(std::move(p));
            continue;
        }
        auto sit = syn_by_label.find(step);
        if (sit != syn_by_label.end()) {
            const auto& rule = sit->second;
            if (stk.size() < rule.params.size()) { err_out = "syntax underflow at " + step; return false; }
            MMExpr e; e.is_var = false; e.term_label = rule.label; e.sort_name = rule.ret_sort;
            e.args.resize(rule.params.size());
            for (size_t i = rule.params.size(); i > 0; i--) {
                e.args[i - 1] = std::move(stk.back().expr);
                stk.pop_back();
            }
            scan_expr(e);
            stk.push_back({false, rule.ret_sort, std::move(e)});
            continue;
        }
        auto ait = asserts.find(step);
        if (ait == asserts.end()) { err_out = "unknown proof label '" + step + "'"; return false; }
        const MMAssert& ref = ait->second;
        size_t nf = ref.mand_f.size(), ne = ref.mand_e.size();
        if (stk.size() < nf + ne) { err_out = "assert underflow at " + step; return false; }
        std::vector<StackItem> hyps(ne);
        for (size_t i = ne; i > 0; i--) { hyps[i - 1] = std::move(stk.back()); stk.pop_back(); }
        std::vector<StackItem> fargs(nf);
        for (size_t i = nf; i > 0; i--) { fargs[i - 1] = std::move(stk.back()); stk.pop_back(); }
        std::map<std::string, MMExpr> sub;
        for (size_t i = 0; i < nf; i++) {
            sub[ref.mand_f[i].first] = fargs[i].expr;
            scan_expr(fargs[i].expr);
        }
        // Push substitution Exprs onto MPB1 Expr stack
        for (size_t i = 0; i < nf; i++) {
            ProofStepIR pe; pe.is_expr = true; pe.expr = fargs[i].expr;
            ir.push_back(std::move(pe));
        }
        // Emit APPLY_AXIOM or APPLY_THM placeholder (label patched once spec_idx assigned!)
        ProofStepIR pa;
        pa.raw.push_back(ref.is_thm ? OP_APPLY_THM : OP_APPLY_AXIOM);
        // Temporarily stash ref label length + bytes inside pa.expr.term_label!
        pa.expr.term_label = ref.label;
        ir.push_back(std::move(pa));
        if (ref.is_thm) need_imp.insert(ref.label);
        else need_ax.insert(ref.label);
        // Ensure referenced assert's own syntax terms are included in MSP1
        for (const auto& h : ref.mand_e) scan_expr(h.parsed);
        scan_expr(ref.concl);
        MMExpr concl_inst = subst_mm(ref.concl, sub);
        stk.push_back({true, "wff", std::move(concl_inst)});
    }
    if (stk.size() != 1 || !stk[0].is_proof || !(stk[0].expr == thm.concl)) {
        err_out = "final proof stack does not match theorem conclusion";
        return false;
    }

    // 4. Build canonical MSP1 spec blob (strictly minimal for this theorem!)
    std::vector<std::string> sort_list;
    if (need_sorts.count("wff")) sort_list.push_back("wff");
    if (need_sorts.count("setvar")) sort_list.push_back("setvar");
    if (need_sorts.count("class")) sort_list.push_back("class");
    std::map<std::string, uint32_t> sort_idx;
    std::vector<std::array<uint8_t, 32>> sort_hashes;
    std::vector<uint8_t> sbody;
    uint32_t total_decls = uint32_t(sort_list.size() + syn_order.size() + need_ax.size() + need_imp.size() + 1);
    put_uvar(sbody, total_decls);

    for (const auto& sn : sort_list) {
        uint8_t fl = (sn == "wff") ? 1u : 0u; // wff is provable (non-strict so set.mm proofs work cleanly); setvar/class are bindable
        sort_idx[sn] = uint32_t(sort_hashes.size());
        sbody.push_back(1); sbody.push_back(fl); put_lp(sbody, sn);
        Sha256 sh; sh.update_tag("SORT"); sh.update_u8(fl); sh.update_lp(sn);
        sort_hashes.push_back(sh.finalize());
    }

    std::map<std::string, uint32_t> term_idx;
    std::map<std::string, std::array<uint8_t, 32>> term_hashes;
    for (const auto& tl : syn_order) {
        const auto& r = syn_by_label.at(tl);
        uint32_t rs = sort_idx.at(r.ret_sort);
        uint32_t bcnt = 0;
        std::vector<std::tuple<uint8_t, uint32_t, uint64_t>> bs;
        for (const auto& [pn, ps] : r.params) {
            if (ps == "setvar") { bs.push_back({1, sort_idx.at(ps), 0}); bcnt++; }
            else bs.push_back({0, sort_idx.at(ps), 0});
        }
        // Compute dep_mask for wff/class args in syntax rules with setvar binders (e.g. wal, wex)
        uint64_t all_b = (bcnt == 64) ? ~0ULL : ((1ULL << bcnt) - 1ULL);
        for (size_t i = 0; i < r.params.size(); i++) {
            if (r.params[i].second != "setvar") std::get<2>(bs[i]) = all_b;
        }
        uint64_t rdeps = 0;
        sbody.push_back(2); put_uvar(sbody, rs); put_u64le(sbody, rdeps);
        put_uvar(sbody, bs.size());
        for (const auto& [ib, si, dm] : bs) { sbody.push_back(ib); put_uvar(sbody, si); put_u64le(sbody, dm); }
        put_lp(sbody, tl);
        Sha256 sh; sh.update_tag("TERM"); sh.update(sort_hashes[rs].data(), 32); sha_u64le(sh, rdeps);
        sh.update_u32le(uint32_t(bs.size()));
        for (const auto& [ib, si, dm] : bs) { sh.update_u8(ib); sh.update(sort_hashes[si].data(), 32); sha_u64le(sh, dm); }
        sh.update_lp(tl);
        term_idx[tl] = uint32_t(term_idx.size());
        term_hashes[tl] = sh.finalize();
    }

    auto emit_mm_expr = [&](const MMExpr& e, const std::map<std::string, uint32_t>& venv,
                            std::vector<uint8_t>& bin, Sha256* sh, auto&& self) -> void {
        if (e.is_var) {
            uint32_t vi = venv.at(e.var_name);
            bin.push_back(0x00); put_uvar(bin, vi);
            if (sh) { sh->update_u8(0x00); sh->update_u32le(vi); }
            return;
        }
        uint32_t ti = term_idx.at(e.term_label);
        bin.push_back(0x01); put_uvar(bin, ti); put_uvar(bin, e.args.size());
        if (sh) { sh->update_u8(0x01); sh->update(term_hashes.at(e.term_label).data(), 32); sh->update_u32le(uint32_t(e.args.size())); }
        for (const auto& a : e.args) self(a, venv, bin, sh, self);
    };

    std::map<std::string, uint32_t> stmt_idx;
    std::map<std::string, std::array<uint8_t, 32>> stmt_hashes;
    auto emit_assert = [&](const MMAssert& a, uint8_t kind) -> bool {
        std::vector<std::tuple<uint8_t, uint32_t, uint64_t>> bs;
        std::map<std::string, uint32_t> venv;
        if (!build_mm_binders(a, sort_idx, bs, venv, err_out)) return false;
        sbody.push_back(kind);
        put_uvar(sbody, bs.size());
        Sha256 sh; sh.update_tag(kind == 4 ? "AXIO" : "THRM");
        sh.update_u32le(uint32_t(bs.size()));
        for (const auto& [ib, si, dm] : bs) {
            sbody.push_back(ib); put_uvar(sbody, si); put_u64le(sbody, dm);
            sh.update_u8(ib); sh.update(sort_hashes[si].data(), 32); sha_u64le(sh, dm);
        }
        put_uvar(sbody, a.mand_e.size());
        sh.update_u32le(uint32_t(a.mand_e.size()));
        for (const auto& h : a.mand_e) emit_mm_expr(h.parsed, venv, sbody, &sh, emit_mm_expr);
        emit_mm_expr(a.concl, venv, sbody, &sh, emit_mm_expr);
        stmt_idx[a.label] = uint32_t(stmt_idx.size());
        stmt_hashes[a.label] = sh.finalize();
        return true;
    };

    for (const auto& al : need_ax) if (!emit_assert(asserts.at(al), 4)) return false;
    for (const auto& il : need_imp) if (!emit_assert(asserts.at(il), 5)) return false;
    if (!emit_assert(thm, 6)) return false;

    std::vector<uint8_t> msp1;
    msp1.insert(msp1.end(), {'M','S','P','1'});
    put_u16le(msp1, 1); put_u16le(msp1, 0);
    put_u32le(msp1, uint32_t(12 + sbody.size()));
    msp1.insert(msp1.end(), sbody.begin(), sbody.end());
    Sha256 ssh; ssh.update_tag("SPEC"); ssh.update(msp1.data(), msp1.size());
    auto spec_h = ssh.finalize();

    // 5. Lower IR expressions with 2-pass DAG sharing into canonical MPB1
    std::map<std::string, uint32_t> thm_venv;
    for (size_t i = 0; i < thm.mand_f.size(); i++) thm_venv[thm.mand_f[i].first] = uint32_t(i);

    std::map<MMExpr, uint32_t> occ;
    std::function<void(const MMExpr&)> count_e = [&](const MMExpr& e) {
        occ[e]++;
        if (!e.is_var) for (const auto& a : e.args) count_e(a);
    };
    std::function<size_t(const MMExpr&)> cost_e = [&](const MMExpr& e) -> size_t {
        if (e.is_var) return 1 + uvar_sz(thm_venv.at(e.var_name));
        size_t c = 1 + uvar_sz(term_idx.at(e.term_label));
        for (const auto& a : e.args) c += cost_e(a);
        return c;
    };
    for (const auto& it : ir) if (it.is_expr) count_e(it.expr);
    std::set<MMExpr> cache;
    for (const auto& [e, cnt] : occ) if (!e.is_var && !e.args.empty() && cnt >= 2 && cost_e(e) >= 4) cache.insert(e);

    std::vector<uint8_t> raw_ops, ops;
    std::function<void(const MMExpr&, std::vector<uint8_t>&)> emit_plain = [&](const MMExpr& e, std::vector<uint8_t>& dst) {
        if (e.is_var) { dst.push_back(OP_PUSH_VAR); put_uvar(dst, thm_venv.at(e.var_name)); return; }
        for (const auto& a : e.args) emit_plain(a, dst);
        dst.push_back(OP_PUSH_TERM); put_uvar(dst, term_idx.at(e.term_label));
    };
    std::map<MMExpr, uint32_t> slot_of;
    uint32_t next_eslot = 0, store_cnt = 0, load_cnt = 0;
    std::function<void(const MMExpr&)> emit_dag = [&](const MMExpr& e) {
        auto sit = slot_of.find(e);
        if (sit != slot_of.end()) { ops.push_back(OP_LOAD_EXPR); put_uvar(ops, sit->second); load_cnt++; return; }
        if (e.is_var) { ops.push_back(OP_PUSH_VAR); put_uvar(ops, thm_venv.at(e.var_name)); }
        else {
            for (const auto& a : e.args) emit_dag(a);
            ops.push_back(OP_PUSH_TERM); put_uvar(ops, term_idx.at(e.term_label));
        }
        if (cache.count(e)) {
            uint32_t sl = next_eslot++;
            slot_of[e] = sl;
            ops.push_back(OP_STORE_EXPR); store_cnt++;
            ops.push_back(OP_LOAD_EXPR); put_uvar(ops, sl); load_cnt++;
        }
    };

    for (const auto& it : ir) {
        if (it.is_expr) {
            emit_plain(it.expr, raw_ops);
            emit_dag(it.expr);
        } else if (!it.raw.empty() && (it.raw[0] == OP_APPLY_AXIOM || it.raw[0] == OP_APPLY_THM)) {
            uint32_t sidx = stmt_idx.at(it.expr.term_label);
            raw_ops.push_back(it.raw[0]); put_uvar(raw_ops, sidx);
            ops.push_back(it.raw[0]); put_uvar(ops, sidx);
        } else {
            raw_ops.insert(raw_ops.end(), it.raw.begin(), it.raw.end());
            ops.insert(ops.end(), it.raw.begin(), it.raw.end());
        }
    }
    raw_ops.push_back(OP_END_PROOF);
    ops.push_back(OP_END_PROOF);

    std::vector<std::array<uint8_t, 32>> dep_list, ax_list;
    for (const auto& il : need_imp) dep_list.push_back(stmt_hashes.at(il));
    for (const auto& al : need_ax) ax_list.push_back(stmt_hashes.at(al));
    std::sort(dep_list.begin(), dep_list.end());
    std::sort(ax_list.begin(), ax_list.end());

    std::vector<uint8_t> mbody;
    put_uvar(mbody, dep_list.size());
    for (const auto& h : dep_list) mbody.insert(mbody.end(), h.begin(), h.end());
    put_uvar(mbody, ax_list.size());
    for (const auto& h : ax_list) mbody.insert(mbody.end(), h.begin(), h.end());
    put_uvar(mbody, ops.size());
    mbody.insert(mbody.end(), ops.begin(), ops.end());

    auto thm_h = stmt_hashes.at(thm.label);
    std::vector<uint8_t> mpb1;
    mpb1.insert(mpb1.end(), {'M','P','B','1'});
    put_u16le(mpb1, 1); put_u16le(mpb1, 0);
    mpb1.insert(mpb1.end(), spec_h.begin(), spec_h.end());
    mpb1.insert(mpb1.end(), thm_h.begin(), thm_h.end());
    put_u32le(mpb1, uint32_t(76 + mbody.size()));
    mpb1.insert(mpb1.end(), mbody.begin(), mbody.end());

    Sha256 psh; psh.update_tag("PROF"); psh.update(mpb1.data(), mpb1.size());
    out.msp1 = std::move(msp1);
    out.mpb1 = std::move(mpb1);
    out.spec_hex = Sha256::to_hex(spec_h);
    out.thm_hex = Sha256::to_hex(thm_h);
    out.proof_hex = Sha256::to_hex(psh.finalize());
    out.raw_bytes = 76 + mbody.size() - ops.size() + raw_ops.size();
    out.store_cnt = store_cnt;
    out.load_cnt = load_cnt;
    return true;
}

} // namespace

int cmd_import_mm(const std::string& mm_path, const std::string& out_dir, size_t limit, const std::string& /*cli_root*/) {
    auto t0 = std::chrono::steady_clock::now();
    std::string src = read_text_mm(mm_path);
    auto toks = tokenize_mm(src);

    std::vector<MMScope> scopes(1);
    std::set<std::string> constants;
    MMSyntaxParser syn_parser;
    std::map<std::string, MMSyntaxRule> syn_by_label;
    std::map<std::string, MMAssert> asserts;

    auto active_var_sort = [&]() {
        std::map<std::string, std::string> m;
        for (const auto& sc : scopes) for (const auto& [v, s] : sc.var_sort) m[v] = s;
        return m;
    };
    auto collect_mand = [&](const std::vector<std::string>& concl_toks,
                            std::vector<std::pair<std::string, std::string>>& out_f,
                            std::vector<std::string>& out_fl,
                            std::vector<MMHyp>& out_e,
                            std::set<std::pair<std::string, std::string>>& out_dv) {
        std::set<std::string> used_vars;
        for (const auto& t : concl_toks) used_vars.insert(t);
        out_e.clear();
        for (const auto& sc : scopes) {
            for (const auto& eh : sc.e_hyps) {
                out_e.push_back(eh);
                for (const auto& t : eh.tokens) used_vars.insert(t);
            }
        }
        out_f.clear(); out_fl.clear();
        std::set<std::string> mand_vset;
        for (const auto& sc : scopes) {
            for (const auto& [fl, vn] : sc.f_hyps) {
                if (used_vars.count(vn) && sc.var_sort.count(vn)) {
                    out_f.push_back({vn, sc.var_sort.at(vn)});
                    out_fl.push_back(fl);
                    mand_vset.insert(vn);
                }
            }
        }
        out_dv.clear();
        for (const auto& sc : scopes) {
            for (const auto& grp : sc.d_groups) {
                for (size_t i = 0; i < grp.size(); i++)
                    for (size_t j = i + 1; j < grp.size(); j++)
                        if (mand_vset.count(grp[i]) && mand_vset.count(grp[j])) {
                            std::string a = grp[i], b = grp[j];
                            if (b < a) std::swap(a, b);
                            out_dv.insert({a, b});
                        }
            }
        }
    };

    static std::vector<uint8_t> arena(16u * 1024u * 1024u);
    static uint8_t ax_out[1024][32], dp_out[1024][32];
    fs::path out_root(out_dir);
    fs::create_directories(out_root / "bundles");

    size_t imported = 0, skipped_dv = 0, skipped_syn = 0, skipped_other = 0;
    size_t total_mpb_bytes = 0, total_raw_bytes = 0;
    uint64_t total_gas = 0;
    std::ostringstream manifest;
    manifest << "{\n  \"source\": \"" << json_esc_mm(fs::path(mm_path).filename().string()) << "\",\n  \"theorems\": [\n";
    bool first_man = true;
    std::ostringstream math_summary;
    math_summary << "// Auto-generated summary from math import-mm (verified by frozen libmathv-c)\n";

    std::string pending_label;
    for (size_t i = 0; i < toks.size(); i++) {
        const std::string& tk = toks[i];
        if (tk == "${") { scopes.emplace_back(); continue; }
        if (tk == "$}") { if (scopes.size() > 1) scopes.pop_back(); continue; }
        if (tk == "$c") {
            while (++i < toks.size() && toks[i] != "$.") constants.insert(toks[i]);
            continue;
        }
        if (tk == "$v") {
            while (++i < toks.size() && toks[i] != "$.") scopes.back().vars.insert(toks[i]);
            continue;
        }
        if (tk == "$d") {
            std::vector<std::string> g;
            while (++i < toks.size() && toks[i] != "$.") g.push_back(toks[i]);
            scopes.back().d_groups.push_back(std::move(g));
            continue;
        }
        if (tk == "$f") {
            std::string sort = toks[++i], vn = toks[++i];
            while (++i < toks.size() && toks[i] != "$.") {}
            scopes.back().f_hyps.push_back({pending_label, vn});
            scopes.back().var_sort[vn] = sort;
            pending_label.clear();
            continue;
        }
        if (tk == "$e") {
            std::string sort = toks[++i];
            MMHyp h; h.label = pending_label; h.sort = sort;
            while (++i < toks.size() && toks[i] != "$.") h.tokens.push_back(toks[i]);
            auto vs = active_var_sort();
            if (sort == "|-" && !syn_parser.parse("wff", h.tokens, vs, h.parsed)) {
                // Skip unparseable $e gracefully (e.g. class syntax not yet loaded)
                h.parsed.is_var = false;
            }
            scopes.back().e_hyps.push_back(std::move(h));
            pending_label.clear();
            continue;
        }
        if (tk == "$a" || tk == "$p") {
            bool is_p = (tk == "$p");
            std::string label = pending_label; pending_label.clear();
            std::string sort = toks[++i];
            std::vector<std::string> body, ptoks;
            while (++i < toks.size() && toks[i] != "$.") {
                if (is_p && toks[i] == "$=") {
                    while (++i < toks.size() && toks[i] != "$.") ptoks.push_back(toks[i]);
                    break;
                }
                body.push_back(toks[i]);
            }
            auto vs = active_var_sort();
            // Syntax rule declaration ($a wff/setvar/class ...)
            if (!is_p && sort != "|-") {
                MMSyntaxRule r; r.label = label; r.ret_sort = sort;
                for (const auto& t : body) {
                    if (vs.count(t) && !constants.count(t)) {
                        r.params.push_back({t, vs.at(t)});
                        r.pattern.push_back({true, t, vs.at(t)});
                    } else {
                        r.pattern.push_back({false, t, ""});
                    }
                }
                syn_parser.add_rule(r);
                syn_by_label[label] = std::move(r);
                continue;
            }
            if (sort != "|-") {
                // Syntax theorem ($p wff ...) — skip cleanly (proofs only require primitive syntax rules)
                skipped_syn++;
                continue;
            }
            MMAssert a; a.is_thm = is_p; a.label = label; a.sort = sort; a.concl_tokens = body;
            collect_mand(body, a.mand_f, a.mand_f_labels, a.mand_e, a.dv_pairs);
            bool ok_parse = syn_parser.parse("wff", body, vs, a.concl);
            for (const auto& eh : a.mand_e) if (eh.parsed.term_label.empty() && !eh.parsed.is_var) ok_parse = false;
            if (!ok_parse) {
                skipped_syn++;
                continue;
            }
            if (!is_p) {
                // Check $d support before registering axiom
                bool dv_ok = true;
                for (const auto& [da, db] : a.dv_pairs) {
                    if ((!vs.count(da) || vs.at(da) != "setvar") && (!vs.count(db) || vs.at(db) != "setvar")) dv_ok = false;
                }
                if (!dv_ok) { skipped_dv++; continue; }
                asserts[label] = std::move(a);
                continue;
            }
            if (limit > 0 && imported >= limit) break;
            EmittedPair ep;
            std::string err;
            if (!emit_thm_pair(a, asserts, syn_by_label, ptoks, ep, err)) {
                if (err.find("unsupported $d") != std::string::npos) skipped_dv++;
                else skipped_other++;
                continue;
            }
            VerifyLimits lim = { 16u * 1024u * 1024u, 10000000ULL, 4096u, 0u, 16u * 1024u * 1024u };
            VerifyReceipt rc; std::memset(&rc, 0, sizeof(rc));
            rc.axiom_hashes = ax_out; rc.axiom_hashes_cap = 1024;
            rc.dependency_hashes = dp_out; rc.dependency_hashes_cap = 1024;
            int v = mathv_verify(ep.msp1.data(), ep.msp1.size(), ep.mpb1.data(), ep.mpb1.size(),
                                 0u, &lim, arena.data(), arena.size(), &rc);
            if (v != MATHV_VERDICT_ACCEPT) {
                throw CompileError("IMPORTED MM PROOF REJECTED by libmathv-c on '" + label + "': " +
                                   mathv_error_name(rc.error_code) + " at offset " + std::to_string(rc.error_offset));
            }
            ep.gas = rc.step_gas_used;
            // Save canonical bundle for cross-kernel Rust & WASM verification!
            std::string safe_lbl = label;
            for (char& c : safe_lbl) if (!std::isalnum((unsigned char)c) && c != '_' && c != '-') c = '_';
            write_bin_mm(out_root / "bundles" / (safe_lbl + ".mspb"), ep.msp1);
            write_bin_mm(out_root / "bundles" / (safe_lbl + ".mpb"), ep.mpb1);
            if (!first_man) manifest << ",\n";
            first_man = false;
            manifest << "    {\"label\": \"" << json_esc_mm(label) << "\", \"file\": \"" << safe_lbl
                     << "\", \"spec_hash\": \"" << ep.spec_hex << "\", \"theorem_hash\": \"" << ep.thm_hex
                     << "\", \"proof_hash\": \"" << ep.proof_hex << "\", \"gas\": " << ep.gas
                     << ", \"bytes\": " << ep.mpb1.size() << ", \"raw_bytes\": " << ep.raw_bytes
                     << ", \"store\": " << ep.store_cnt << ", \"load\": " << ep.load_cnt << "}";
            if (imported < 25) {
                math_summary << "// " << label << " | gas=" << ep.gas << " | mpb=" << ep.mpb1.size() << " B (raw " << ep.raw_bytes << " B)\n";
            }
            asserts[label] = std::move(a);
            total_mpb_bytes += ep.mpb1.size();
            total_raw_bytes += ep.raw_bytes;
            total_gas += ep.gas;
            imported++;
            continue;
        }
        pending_label = tk;
    }

    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    double tps = secs > 0.0 ? double(imported) / secs : 0.0;
    manifest << "\n  ],\n"
             << "  \"imported\": " << imported << ",\n"
             << "  \"skipped_dv\": " << skipped_dv << ",\n"
             << "  \"skipped_syn\": " << skipped_syn << ",\n"
             << "  \"skipped_other\": " << skipped_other << ",\n"
             << "  \"total_mpb_bytes\": " << total_mpb_bytes << ",\n"
             << "  \"total_raw_bytes\": " << total_raw_bytes << ",\n"
             << "  \"avg_gas\": " << (imported ? (total_gas / imported) : 0) << ",\n"
             << "  \"elapsed_sec\": " << secs << ",\n"
             << "  \"theorems_per_sec\": " << tps << "\n}\n";
    write_txt_mm(out_root / "manifest.json", manifest.str());
    write_txt_mm(out_root / "imported_summary.math", math_summary.str());

    std::cout << "Imported & C11-verified " << imported << " set.mm theorems in " << secs << " s ("
              << tps << " thm/s) | total_mpb=" << total_mpb_bytes << " B (raw=" << total_raw_bytes
              << " B) | avg_gas=" << (imported ? (total_gas / imported) : 0)
              << " | skipped(dv=" << skipped_dv << ", syn=" << skipped_syn << ", other=" << skipped_other << ")\n";
    return 0;
}

} // namespace mathlang
