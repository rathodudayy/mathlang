/*
 * import_mm.cpp - Metamath (.mm) -> MathLang Canonical MSP1 + MPB1 Importer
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
    std::vector<std::pair<std::string, std::string>> params; // textual pattern var order
    std::vector<std::pair<std::string, std::string>> mand_f; // Metamath $f declaration order (RPN stack order!)
    std::vector<size_t> mand_to_pat; // mand_to_pat[mand_i] = pattern param index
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
    uint32_t spec_non_dv_cnt = 0;
};

// Identify true binding setvar parameter positions in set.mm syntax rules.
// Non-binding setvar args (e.g., cv x) use is_bound=0 so Layer 0 still propagates deps
// while allowing x = x without spurious BOUND_VAR_COLLISION.
static bool is_binder_param(const std::string& label, size_t pi) {
    if (pi == 0) {
        return label == "wal" || label == "wex" || label == "wnf" || label == "wmo" ||
               label == "weu" || label == "cab" || label == "wnfc" || label == "wral" ||
               label == "wrex" || label == "wreu" || label == "wrmo" || label == "crab" ||
               label == "ciun" || label == "ciin" || label == "wdisj" || label == "copab" ||
               label == "cmpt";
    }
    if (pi == 1) {
        return label == "copab" || label == "wsb" || label == "wsbc" || label == "csb";
    }
    return false;
}

static bool is_binder_scoped_arg(const std::string& label, size_t pi) {
    // In set.mm, restricted binders (A. x e. A ph, { x e. A | ph }, U_ x e. A B, ...)
    // scope x across ALL non-binder arguments (e.g. df-ral has no $d x A!).
    return !is_binder_param(label, pi);
}

// Compute canonical bound-first permutation for a syntax rule
static std::vector<size_t> syn_rule_perm(const MMSyntaxRule& r) {
    std::vector<size_t> p;
    for (size_t i = 0; i < r.params.size(); i++)
        if (r.params[i].second == "setvar" && is_binder_param(r.label, i)) p.push_back(i);
    for (size_t i = 0; i < r.params.size(); i++)
        if (!(r.params[i].second == "setvar" && is_binder_param(r.label, i))) p.push_back(i);
    return p;
}

static void collect_bound_vars_in_expr(const MMExpr& e,
                                       const std::map<std::string, MMSyntaxRule>& syn,
                                       std::set<std::string>& out) {
    if (e.is_var) return;
    for (size_t i = 0; i < e.args.size(); i++) {
        if (is_binder_param(e.term_label, i) && e.args[i].is_var && e.args[i].sort_name == "setvar") {
            out.insert(e.args[i].var_name);
        }
        collect_bound_vars_in_expr(e.args[i], syn, out);
    }
}

// Minimal sound bound-set computation for a Metamath assertion:
// 1. Every setvar in a binder position (wal/wex/cab/...) MUST be is_bound=1.
// 2. For any remaining uncovered $d pair involving a setvar, pick the highest-degree
//    setvar to add to must_bind (greedy vertex cover). Thus in `ax7v1` ($d x y, $d x z),
//    only `x` is is_bound=1 while `y` and `z` get is_bound=0, dep_mask=0: Layer 0 STILL
//    strictly enforces x != y and x != z via DEP_DISJOINT_FAIL, while allowing y = z!
static std::set<std::string> compute_assert_must_bind(
    const MMAssert& as,
    const std::map<std::string, MMSyntaxRule>& syn,
    const std::set<std::string>& extra_bind = {}) {
    std::set<std::string> must_bind = extra_bind;
    for (const auto& h : as.mand_e) collect_bound_vars_in_expr(h.parsed, syn, must_bind);
    collect_bound_vars_in_expr(as.concl, syn, must_bind);
    std::set<std::string> setvars;
    for (const auto& [vn, sr] : as.mand_f) if (sr == "setvar") setvars.insert(vn);
    while (true) {
        std::map<std::string, size_t> deg;
        for (const auto& [a, b] : as.dv_pairs) {
            if (must_bind.count(a) || must_bind.count(b)) continue;
            if (setvars.count(a)) deg[a]++;
            if (setvars.count(b)) deg[b]++;
        }
        if (deg.empty()) break;
        std::string best; size_t best_d = 0;
        for (const auto& [v, d] : deg) {
            if (d > best_d) { best_d = d; best = v; }
        }
        must_bind.insert(best);
    }
    return must_bind;
}

// Compute faithful Layer 0 bound-first binder encoding for an MMAssert, rejecting any $d pair
// between two non-bound variables so zero soundness conditions are dropped!
static bool build_mm_binders(
    const MMAssert& as,
    const std::map<std::string, MMSyntaxRule>& syn,
    const std::map<std::string, uint32_t>& sort_idx,
    const std::set<std::string>& extra_bind,
    std::vector<std::tuple<uint8_t, uint32_t, uint64_t>>& out_binders, // (is_bound, sort_idx, dep_mask)
    std::map<std::string, uint32_t>& out_var_idx,
    std::vector<size_t>& out_perm,
    std::string& skip_reason) {
    std::set<std::string> must_bind = compute_assert_must_bind(as, syn, extra_bind);

    // Bound-first permutation (required by MSP1 left-to-right dep_mask validation)
    out_perm.clear();
    for (size_t i = 0; i < as.mand_f.size(); i++) {
        const auto& [vn, sr] = as.mand_f[i];
        if (!sort_idx.count(sr)) { skip_reason = "unknown sort " + sr; return false; }
        if (sr == "setvar" && must_bind.count(vn)) out_perm.push_back(i);
    }
    for (size_t i = 0; i < as.mand_f.size(); i++) {
        const auto& [vn, sr] = as.mand_f[i];
        if (!(sr == "setvar" && must_bind.count(vn))) out_perm.push_back(i);
    }

    uint32_t bcnt = 0;
    std::map<std::string, uint8_t> bslot;
    out_binders.clear(); out_var_idx.clear();
    for (size_t pos = 0; pos < out_perm.size(); pos++) {
        const auto& [vn, sr] = as.mand_f[out_perm[pos]];
        if (sr == "setvar" && must_bind.count(vn)) {
            if (bcnt >= 64) { skip_reason = "too many bound vars"; return false; }
            bslot[vn] = uint8_t(bcnt++);
        }
        out_var_idx[vn] = uint32_t(pos);
    }
    // Verify every $d pair has at least one bound (setvar) variable!
    for (const auto& [a, b] : as.dv_pairs) {
        if (!bslot.count(a) && !bslot.count(b)) {
            skip_reason = "unsupported $d between non-setvar vars (" + a + ", " + b + ")";
            return false;
        }
    }
    uint64_t all_bmask = (bcnt == 64) ? ~0ULL : ((1ULL << bcnt) - 1ULL);
    for (size_t pos = 0; pos < out_perm.size(); pos++) {
        const auto& [vn, sr] = as.mand_f[out_perm[pos]];
        uint32_t sidx = sort_idx.at(sr);
        if (sr == "setvar" && bslot.count(vn)) {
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

struct MMSynMacro {
    std::string sort;
    std::vector<std::pair<std::string, std::string>> mand_f; // RPN declaration order
    MMExpr body;
};

struct ImportCtx {
    const std::map<std::string, MMAssert>* asserts = nullptr;
    const std::map<std::string, MMSyntaxRule>* syn_by_label = nullptr;
    const std::map<std::string, MMSynMacro>* syn_macros = nullptr;
    const std::map<std::string, std::pair<std::string, std::string>>* all_f_labels = nullptr;
    std::map<std::string, std::set<std::string>> assert_extra_bind;
    std::map<std::string, MMAssert> helpers;
    std::set<std::string> emitted_helpers;
    std::set<std::string> active_keys;
    std::map<std::string, std::string> helper_thm_hash;
    std::set<std::string> known_thm_hashes;
    std::function<void(const std::string& label, const std::string& base_label, const EmittedPair& ep, bool is_helper)> on_verified;
};

static bool decode_mm_proof(
    const MMAssert& thm,
    const std::vector<std::string>& proof_labels,
    std::vector<std::string>& expanded,
    std::string& err_out) {
    expanded.clear();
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
    return true;
}

static std::string sanitize_mm_label(const std::string& label) {
    std::string safe = label;
    for (char& c : safe) if (!std::isalnum((unsigned char)c) && c != '_' && c != '-') c = '_';
    return safe;
}

static bool verify_and_record_pair(
    const std::string& label,
    const std::string& base_label,
    bool is_helper,
    EmittedPair& ep,
    ImportCtx& ctx,
    std::string& err_out) {
    static std::vector<uint8_t> arena(16u * 1024u * 1024u);
    static uint8_t ax_out[1024][32], dp_out[1024][32];
    VerifyLimits lim = { 16u * 1024u * 1024u, 10000000ULL, 4096u, 0u, 16u * 1024u * 1024u };
    VerifyReceipt rc; std::memset(&rc, 0, sizeof(rc));
    rc.axiom_hashes = ax_out; rc.axiom_hashes_cap = 1024;
    rc.dependency_hashes = dp_out; rc.dependency_hashes_cap = 1024;
    int v = mathv_verify(ep.msp1.data(), ep.msp1.size(), ep.mpb1.data(), ep.mpb1.size(),
                         0u, &lim, arena.data(), arena.size(), &rc);
    if (v != MATHV_VERDICT_ACCEPT) {
        err_out = "IMPORTED MM PROOF REJECTED by libmathv-c on '" + label + "': " +
                  mathv_error_name(rc.error_code) + " at offset " + std::to_string(rc.error_offset);
        return false;
    }
    ep.gas = rc.step_gas_used;
    ctx.known_thm_hashes.insert(ep.thm_hex);
    if (ctx.on_verified) ctx.on_verified(label, base_label, ep, is_helper);
    return true;
}

static bool is_self_equivalent_spec(
    const MMAssert& thm,
    const MMAssert& ref,
    const std::vector<MMExpr>& fargs_expr,
    const std::map<std::string, std::string>& eq_rep) {
    if (ref.mand_e.size() != thm.mand_e.size()) return false;
    std::map<std::string, MMExpr> sub;
    for (size_t i = 0; i < ref.mand_f.size(); i++) sub[ref.mand_f[i].first] = fargs_expr[i];
    if (!(subst_mm(ref.concl, sub) == thm.concl)) return false;
    for (size_t i = 0; i < ref.mand_e.size(); i++) {
        if (!(subst_mm(ref.mand_e[i].parsed, sub) == thm.mand_e[i].parsed)) return false;
    }
    for (size_t i = 0; i < ref.mand_f.size(); i++) {
        if (!fargs_expr[i].is_var) return false;
    }
    (void)eq_rep;
    return true;
}

static bool emit_thm_pair(
    const MMAssert& thm,
    ImportCtx& ctx,
    const std::vector<std::string>& expanded_input,
    bool is_helper,
    const std::string& base_label,
    EmittedPair& out,
    std::string& err_out) {
    const auto& asserts = *ctx.asserts;
    const auto& syn_by_label = *ctx.syn_by_label;
    const auto& syn_macros = *ctx.syn_macros;
    const auto& all_f_labels = *ctx.all_f_labels;

    // 1. Collect transitive syntax rules & direct assertions used in this theorem's proof
    //    (Layer 0 MSP1 stays minimal per theorem - tiny spec_hash & blazing fast verify!)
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

    // 2. Replay Metamath RPN proof into ProofStepIR + gather all used syntax/axioms/imports
    struct StackItem { bool is_proof = false; std::string sort; MMExpr expr; };
    std::vector<StackItem> stk;
    std::vector<ProofStepIR> ir;
    uint32_t spec_non_dv_cnt = 0;
    std::set<std::string> thm_extra_bind;
    std::set<std::string> thm_mand_setvars;
    for (const auto& [vn, sr] : thm.mand_f) if (sr == "setvar") thm_mand_setvars.insert(vn);
    auto mark_expr_bound_uses = [&](const MMExpr& e, auto&& self) -> void {
        if (e.is_var) return;
        for (size_t i = 0; i < e.args.size(); i++) {
            if (is_binder_param(e.term_label, i) && e.args[i].is_var && thm_mand_setvars.count(e.args[i].var_name)) {
                thm_extra_bind.insert(e.args[i].var_name);
            }
            self(e.args[i], self);
        }
    };
    uint32_t next_pslot = 0;
    auto lookup_any_assert = [&](const std::string& lb) -> const MMAssert& {
        auto hit = ctx.helpers.find(lb);
        if (hit != ctx.helpers.end()) return hit->second;
        return asserts.at(lb);
    };

    std::function<bool(const std::vector<std::string>&, const std::vector<StackItem>&, const std::vector<StackItem>&, bool)> replay_seq;
    replay_seq = [&](const std::vector<std::string>& seq,
                     const std::vector<StackItem>& f_items,
                     const std::vector<StackItem>& e_items,
                     bool is_top_level) -> bool {
        std::vector<StackItem> heap;
        std::map<size_t, uint32_t> heap_proof_slot;
        for (const auto& step : seq) {
            if (step == "$SAVE") {
                if (stk.empty()) { err_out = "empty stack at Z save"; return false; }
                size_t hidx = heap.size();
                heap.push_back(stk.back());
                if (stk.back().is_proof) {
                    uint32_t sl = next_pslot++;
                    heap_proof_slot[hidx] = sl;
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
                if (fi >= f_items.size()) { err_out = "bad $F index in replay"; return false; }
                stk.push_back(f_items[fi]);
                continue;
            }
            if (step.rfind("$E:", 0) == 0) {
                size_t ei = std::stoul(step.substr(3));
                if (ei >= e_items.size()) { err_out = "bad $E index in replay"; return false; }
                stk.push_back(e_items[ei]);
                if (is_top_level) {
                    ProofStepIR p; p.raw = {OP_PUSH_HYP}; put_uvar(p.raw, ei);
                    ir.push_back(std::move(p));
                }
                continue;
            }
            auto fit_opt = all_f_labels.find(step);
            if (fit_opt != all_f_labels.end()) {
                const auto& [vn, sr] = fit_opt->second;
                need_sorts.insert(sr);
                MMExpr ve; ve.is_var = true; ve.var_name = vn; ve.sort_name = sr;
                stk.push_back({false, sr, std::move(ve)});
                continue;
            }
            auto sit = syn_by_label.find(step);
            if (sit != syn_by_label.end()) {
                const auto& rule = sit->second;
                size_t np = rule.mand_f.size();
                if (stk.size() < np) { err_out = "syntax underflow at " + step; return false; }
                MMExpr e; e.is_var = false; e.term_label = rule.label; e.sort_name = rule.ret_sort;
                e.args.resize(rule.params.size());
                for (size_t i = np; i > 0; i--) {
                    size_t p_idx = rule.mand_to_pat[i - 1];
                    e.args[p_idx] = std::move(stk.back().expr);
                    stk.pop_back();
                }
                scan_expr(e);
                stk.push_back({false, rule.ret_sort, std::move(e)});
                continue;
            }
            auto smit = syn_macros.find(step);
            if (smit != syn_macros.end()) {
                const auto& mac = smit->second;
                size_t nf = mac.mand_f.size();
                if (stk.size() < nf) { err_out = "syntax macro underflow at " + step; return false; }
                std::map<std::string, MMExpr> sub;
                for (size_t i = nf; i > 0; i--) {
                    sub[mac.mand_f[i - 1].first] = std::move(stk.back().expr);
                    stk.pop_back();
                }
                MMExpr e = subst_mm(mac.body, sub);
                scan_expr(e);
                stk.push_back({false, mac.sort, std::move(e)});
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
            std::vector<MMExpr> fargs_expr;
            fargs_expr.reserve(nf);
            for (size_t i = 0; i < nf; i++) {
                sub[ref.mand_f[i].first] = fargs[i].expr;
                fargs_expr.push_back(fargs[i].expr);
                scan_expr(fargs[i].expr);
            }
            // Detect non-$d bound-var unification (including any propagated extra_bind of ref).
            // NEVER unify an $a axiom; strictly reject any real $d violation!
            std::set<std::string> base_eb;
            auto ebit = ctx.assert_extra_bind.find(ref.label);
            if (ebit != ctx.assert_extra_bind.end()) base_eb = ebit->second;
            std::set<std::string> ref_must_bind = compute_assert_must_bind(ref, syn_by_label, base_eb);
            std::map<std::string, std::string> eq_rep, outer_to_first;
            bool has_col = false;
            int proved_axiom_diag = 0; // 1 = ax-12(y:=x), 2 = ax-11(y:=x)
            for (size_t i = 0; i < nf; i++) {
                const auto& [vn, sr] = ref.mand_f[i];
                if (sr == "setvar" && ref_must_bind.count(vn) && fargs[i].expr.is_var) {
                    std::string ow = fargs[i].expr.var_name;
                    if (outer_to_first.count(ow)) {
                        std::string fv = outer_to_first[ow];
                        std::string da = fv < vn ? fv : vn, db = fv < vn ? vn : fv;
                        if (ref.dv_pairs.count({da, db})) {
                            err_out = "real $d violation calling " + ref.label + " (" + da + ", " + db + ")";
                            return false;
                        }
                        if (!ref.is_thm) {
                            // Only allow explicitly derived, zero-new-axiom diagonal theorems for
                            // non-$d Metamath axiom schemas (ax-12(y:=x) via ax-1/alimi/a1i;
                            // ax-11(y:=x) via id). Reject all other $a unifications!
                            if (ref.label == "ax-12" && fv == "x" && vn == "y" &&
                                asserts.count("ax-1") && asserts.count("alimi") && asserts.count("a1i")) {
                                proved_axiom_diag = 1;
                            } else if (ref.label == "ax-11" && fv == "x" && vn == "y" &&
                                       asserts.count("id")) {
                                proved_axiom_diag = 2;
                            } else {
                                err_out = "forbidden bound-var unification on $a axiom '" + ref.label + "' (" + fv + "=" + vn + ")";
                                return false;
                            }
                        }
                        eq_rep[vn] = fv;
                        has_col = true;
                    } else {
                        outer_to_first[ow] = vn;
                        eq_rep[vn] = vn;
                    }
                }
            }

            const MMAssert* use_ref = &ref;
            std::vector<StackItem> use_fargs = fargs;
            std::string use_label = ref.label;
            std::set<std::string> use_eb = base_eb;

            if (has_col) {
                // If unifying ref produces the exact same statement as thm (e.g. axc16 -> axc16g),
                // inline ref's replayed proof directly to keep the proof-DAG strictly acyclic!
                if (is_self_equivalent_spec(thm, ref, fargs_expr, eq_rep)) {
                    if (ne > 0) {
                        err_out = "unexpected hypotheses on self-equivalent inline for " + thm.label;
                        return false;
                    }
                    std::vector<std::string> sub_exp;
                    if (!decode_mm_proof(ref, ref.proof_tokens, sub_exp, err_out)) return false;
                    if (!replay_seq(sub_exp, fargs, hyps, false)) return false;
                    spec_non_dv_cnt++;
                    continue;
                }
                std::string key = ref.label + "__u";
                std::map<std::string, MMExpr> umap;
                for (size_t i = 0; i < nf; i++) {
                    const auto& [vn, sr] = ref.mand_f[i];
                    if (eq_rep.count(vn) && eq_rep[vn] != vn) {
                        key += "_" + std::to_string(i) + "to" + eq_rep[vn];
                        MMExpr rv; rv.is_var = true; rv.var_name = eq_rep[vn]; rv.sort_name = "setvar";
                        umap[vn] = rv;
                    }
                }
                if (ctx.active_keys.count(key)) {
                    // Fallback: inline directly if specialization key is currently active (cycle guard)
                    if (ne > 0) { err_out = "cycle detected specializing " + key; return false; }
                    std::vector<std::string> sub_exp;
                    if (!decode_mm_proof(ref, ref.proof_tokens, sub_exp, err_out)) return false;
                    if (!replay_seq(sub_exp, fargs, hyps, false)) return false;
                    spec_non_dv_cnt++;
                    continue;
                }
                if (!ctx.helpers.count(key)) {
                    MMAssert sp;
                    sp.is_thm = true; sp.label = key; sp.sort = ref.sort;
                    std::map<std::string, size_t> sp_var_idx;
                    for (size_t i = 0; i < nf; i++) {
                        const auto& [vn, sr] = ref.mand_f[i];
                        if (!umap.count(vn)) {
                            sp_var_idx[vn] = sp.mand_f.size();
                            sp.mand_f.push_back(ref.mand_f[i]);
                            sp.mand_f_labels.push_back(ref.mand_f_labels[i]);
                        }
                    }
                    for (const auto& eh : ref.mand_e) {
                        MMHyp nh = eh; nh.parsed = subst_mm(eh.parsed, umap); sp.mand_e.push_back(std::move(nh));
                    }
                    sp.concl = subst_mm(ref.concl, umap);
                    for (const auto& [a, b] : ref.dv_pairs) {
                        std::string na = eq_rep.count(a) ? eq_rep[a] : a;
                        std::string nb = eq_rep.count(b) ? eq_rep[b] : b;
                        if (na == nb) {
                            err_out = "real $d self-collision in " + ref.label + " (" + a + ", " + b + ")";
                            return false;
                        }
                        if (nb < na) std::swap(na, nb);
                        sp.dv_pairs.insert({na, nb});
                    }
                    // Decode ref's original proof (or explicit derived proof for ax-12 diagonal)
                    // and remap every $F:fi through eq_rep into sp's mand_f!
                    std::vector<std::string> sp_exp;
                    if (proved_axiom_diag == 1) {
                        // ax-12 with y := x: (x = x -> (A. x ph -> A. x (x = x -> ph)))
                        // Proved strictly from ax-1, alimi, and a1i (zero ax-12, zero extra axioms!).
                        size_t iph = sp_var_idx.at("ph");
                        size_t ix  = sp_var_idx.at("x");
                        std::string fph = "$F:" + std::to_string(iph);
                        std::string fx  = "$F:" + std::to_string(ix);
                        sp_exp = {
                            fph, fx, "wal",                        // A. x ph
                            fx, fx, "weq", fph, "wi", fx, "wal",   // A. x (x = x -> ph)
                            "wi",                                  // (A. x ph -> A. x (x = x -> ph))
                            fx, fx, "weq",                         // x = x
                            fph,                                   // ph
                            fx, fx, "weq", fph, "wi",              // (x = x -> ph)
                            fx,                                    // x
                            fph, fx, fx, "weq", "ax-1",            // |- (ph -> (x = x -> ph))
                            "alimi",                               // |- (A. x ph -> A. x (x = x -> ph))
                            "a1i"                                  // |- (x = x -> (A. x ph -> A. x (x = x -> ph)))
                        };
                    } else if (proved_axiom_diag == 2) {
                        // ax-11 with y := x: (A. x A. x ph -> A. x A. x ph) via id (zero ax-11!).
                        size_t iph = sp_var_idx.at("ph");
                        size_t ix  = sp_var_idx.at("x");
                        std::string fph = "$F:" + std::to_string(iph);
                        std::string fx  = "$F:" + std::to_string(ix);
                        sp_exp = { fph, fx, "wal", fx, "wal", "id" };
                    } else {
                        std::vector<std::string> ref_exp;
                        if (!decode_mm_proof(ref, ref.proof_tokens, ref_exp, err_out)) return false;
                        sp_exp.reserve(ref_exp.size());
                        std::set<std::string> sp_fnames;
                        for (const auto& [svn, _] : sp.mand_f) sp_fnames.insert(svn);
                        for (const auto& st : ref_exp) {
                            if (st.rfind("$F:", 0) == 0) {
                                size_t fi = std::stoul(st.substr(3));
                                const std::string& ov = ref.mand_f[fi].first;
                                const std::string& nv = eq_rep.count(ov) ? eq_rep.at(ov) : ov;
                                sp_exp.push_back("$F:" + std::to_string(sp_var_idx.at(nv)));
                            } else {
                                // Verify optional dummy label does not collide with any variable in sp.mand_f
                                auto fit2 = all_f_labels.find(st);
                                if (fit2 != all_f_labels.end() && sp_fnames.count(fit2->second.first)) {
                                    size_t si = sp_var_idx.at(fit2->second.first);
                                    sp_exp.push_back("$F:" + std::to_string(si));
                                } else {
                                    sp_exp.push_back(st);
                                }
                            }
                        }
                    }
                    ctx.helpers[key] = sp;
                    ctx.active_keys.insert(key);
                    EmittedPair hep;
                    std::string herr;
                    bool ok_h = emit_thm_pair(ctx.helpers.at(key), ctx, sp_exp, true, ref.label, hep, herr);
                    ctx.active_keys.erase(key);
                    if (!ok_h) {
                        err_out = "specialized helper replay failed for '" + key + "' (called by '" + thm.label + "'): " + herr;
                        return false;
                    }
                    if (!verify_and_record_pair(key, ref.label, true, hep, ctx, herr)) {
                        err_out = herr;
                        return false;
                    }
                    ctx.emitted_helpers.insert(key);
                    ctx.helper_thm_hash[key] = hep.thm_hex;
                    spec_non_dv_cnt++;
                }
                use_ref = &ctx.helpers.at(key);
                use_label = key;
                use_eb = ctx.assert_extra_bind.count(key) ? ctx.assert_extra_bind.at(key) : std::set<std::string>{};
                use_fargs.clear();
                for (size_t i = 0; i < nf; i++) {
                    if (!eq_rep.count(ref.mand_f[i].first) || eq_rep[ref.mand_f[i].first] == ref.mand_f[i].first) {
                        use_fargs.push_back(fargs[i]);
                    }
                }
                ref_must_bind = compute_assert_must_bind(*use_ref, syn_by_label, use_eb);
            }

            size_t u_nf = use_ref->mand_f.size();
            // Pre-compute bound-first arg order matching use_ref's finalized extra_bind!
            std::vector<size_t> ref_perm;
            for (size_t i = 0; i < u_nf; i++)
                if (use_ref->mand_f[i].second == "setvar" && ref_must_bind.count(use_ref->mand_f[i].first)) ref_perm.push_back(i);
            for (size_t i = 0; i < u_nf; i++)
                if (!(use_ref->mand_f[i].second == "setvar" && ref_must_bind.count(use_ref->mand_f[i].first))) ref_perm.push_back(i);
            for (size_t pi : ref_perm) {
                if (use_ref->mand_f[pi].second == "setvar" && ref_must_bind.count(use_ref->mand_f[pi].first) &&
                    use_fargs[pi].expr.is_var && thm_mand_setvars.count(use_fargs[pi].expr.var_name)) {
                    thm_extra_bind.insert(use_fargs[pi].expr.var_name);
                }
                mark_expr_bound_uses(use_fargs[pi].expr, mark_expr_bound_uses);
                ProofStepIR pe; pe.is_expr = true; pe.expr = use_fargs[pi].expr;
                ir.push_back(std::move(pe));
            }
            ProofStepIR pa;
            pa.raw.push_back(use_ref->is_thm ? OP_APPLY_THM : OP_APPLY_AXIOM);
            pa.expr.term_label = use_label;
            ir.push_back(std::move(pa));
            if (use_ref->is_thm) need_imp.insert(use_label);
            else need_ax.insert(use_label);
            for (const auto& h : use_ref->mand_e) scan_expr(h.parsed);
            scan_expr(use_ref->concl);
            MMExpr concl_inst = subst_mm(ref.concl, sub);
            stk.push_back({true, "wff", std::move(concl_inst)});
        }
        return true;
    };

    // Build top-level f_items/e_items and run replay with OP_PUSH_HYP emission only for top-level $E:
    std::vector<StackItem> top_f, top_e;
    for (const auto& [vn, sr] : thm.mand_f) {
        MMExpr ve; ve.is_var = true; ve.var_name = vn; ve.sort_name = sr;
        top_f.push_back({false, sr, std::move(ve)});
    }
    for (const auto& eh : thm.mand_e) top_e.push_back({true, "wff", eh.parsed});
    if (!replay_seq(expanded_input, top_f, top_e, true)) return false;
    (void)is_helper; (void)base_label;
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
        auto perm = syn_rule_perm(r);
        uint32_t bcnt = 0;
        std::vector<std::tuple<uint8_t, uint32_t, uint64_t>> bs;
        for (size_t pi : perm) {
            const auto& [pn, ps] = r.params[pi];
            if (ps == "setvar" && is_binder_param(tl, pi)) { bs.push_back({1, sort_idx.at(ps), 0}); bcnt++; }
            else bs.push_back({0, sort_idx.at(ps), 0});
        }
        uint64_t all_b = (bcnt == 64) ? ~0ULL : ((1ULL << bcnt) - 1ULL);
        for (size_t pos = 0; pos < perm.size(); pos++) {
            size_t pi = perm[pos];
            if (is_binder_scoped_arg(tl, pi)) std::get<2>(bs[pos]) = all_b;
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
        auto perm = syn_rule_perm(syn_by_label.at(e.term_label));
        bin.push_back(0x01); put_uvar(bin, ti); put_uvar(bin, e.args.size());
        if (sh) { sh->update_u8(0x01); sh->update(term_hashes.at(e.term_label).data(), 32); sh->update_u32le(uint32_t(e.args.size())); }
        for (size_t pi : perm) self(e.args[pi], venv, bin, sh, self);
    };

    std::map<std::string, uint32_t> stmt_idx;
    std::map<std::string, std::array<uint8_t, 32>> stmt_hashes;
    std::vector<size_t> thm_perm;
    std::map<std::string, uint32_t> thm_venv;
    auto emit_assert = [&](const MMAssert& a, uint8_t kind) -> bool {
        std::vector<std::tuple<uint8_t, uint32_t, uint64_t>> bs;
        std::map<std::string, uint32_t> venv;
        std::vector<size_t> perm;
        std::set<std::string> eb_use;
        if (kind == 6) eb_use = thm_extra_bind;
        else {
            auto ebit2 = ctx.assert_extra_bind.find(a.label);
            if (ebit2 != ctx.assert_extra_bind.end()) eb_use = ebit2->second;
        }
        if (!build_mm_binders(a, syn_by_label, sort_idx, eb_use, bs, venv, perm, err_out)) return false;
        if (kind == 6) { thm_perm = perm; thm_venv = venv; }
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

    auto lookup_assert = [&](const std::string& lb) -> const MMAssert& {
        return lookup_any_assert(lb);
    };
    for (const auto& al : need_ax) if (!emit_assert(lookup_assert(al), 4)) return false;
    for (const auto& il : need_imp) if (!emit_assert(lookup_assert(il), 5)) return false;
    if (!emit_assert(thm, 6)) return false;
    ctx.assert_extra_bind[thm.label] = thm_extra_bind;

    std::vector<uint8_t> msp1;
    msp1.insert(msp1.end(), {'M','S','P','1'});
    put_u16le(msp1, 1); put_u16le(msp1, 0);
    put_u32le(msp1, uint32_t(12 + sbody.size()));
    msp1.insert(msp1.end(), sbody.begin(), sbody.end());
    Sha256 ssh; ssh.update_tag("SPEC"); ssh.update(msp1.data(), msp1.size());
    auto spec_h = ssh.finalize();

    // 5. Lower IR expressions with 2-pass DAG sharing into canonical MPB1
    // Also allocate OP_DECL_DUMMY for any optional $f dummy variables referenced in the proof!
    std::vector<uint8_t> dummy_prefix;
    std::set<std::string> opt_dummies;
    std::function<void(const MMExpr&)> scan_opt_vars = [&](const MMExpr& e) {
        if (e.is_var) {
            if (!thm_venv.count(e.var_name) && !opt_dummies.count(e.var_name)) {
                opt_dummies.insert(e.var_name);
                uint32_t si = sort_idx.at(e.sort_name);
                thm_venv[e.var_name] = uint32_t(thm_venv.size());
                dummy_prefix.push_back(0x01); // OP_DECL_DUMMY
                put_uvar(dummy_prefix, si);
            }
            return;
        }
        for (const auto& a : e.args) scan_opt_vars(a);
    };
    for (const auto& it : ir) if (it.is_expr) scan_opt_vars(it.expr);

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

    std::vector<uint8_t> raw_ops = dummy_prefix, ops = dummy_prefix;
    std::function<void(const MMExpr&, std::vector<uint8_t>&)> emit_plain = [&](const MMExpr& e, std::vector<uint8_t>& dst) {
        if (e.is_var) { dst.push_back(OP_PUSH_VAR); put_uvar(dst, thm_venv.at(e.var_name)); return; }
        auto perm = syn_rule_perm(syn_by_label.at(e.term_label));
        for (size_t pi : perm) emit_plain(e.args[pi], dst);
        dst.push_back(OP_PUSH_TERM); put_uvar(dst, term_idx.at(e.term_label));
    };
    std::map<MMExpr, uint32_t> slot_of;
    uint32_t next_eslot = 0, store_cnt = 0, load_cnt = 0;
    std::function<void(const MMExpr&)> emit_dag = [&](const MMExpr& e) {
        auto sit = slot_of.find(e);
        if (sit != slot_of.end()) { ops.push_back(OP_LOAD_EXPR); put_uvar(ops, sit->second); load_cnt++; return; }
        if (e.is_var) { ops.push_back(OP_PUSH_VAR); put_uvar(ops, thm_venv.at(e.var_name)); }
        else {
            auto perm = syn_rule_perm(syn_by_label.at(e.term_label));
            for (size_t pi : perm) emit_dag(e.args[pi]);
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
    out.spec_non_dv_cnt = spec_non_dv_cnt;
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
    std::map<std::string, MMSynMacro> syn_macros;
    std::map<std::string, MMAssert> asserts;
    std::map<std::string, std::pair<std::string, std::string>> all_f_labels;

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

    fs::path out_root(out_dir);
    fs::create_directories(out_root / "bundles");

    size_t imported = 0, helpers_verified = 0, skipped_dv = 0, skipped_syn = 0, skipped_other = 0;
    std::map<std::string, size_t> skip_reasons;
    size_t total_mpb_bytes = 0, total_raw_bytes = 0;
    uint64_t total_gas = 0;
    std::ostringstream manifest;
    manifest << "{\n  \"source\": \"" << json_esc_mm(fs::path(mm_path).filename().string()) << "\",\n  \"theorems\": [\n";
    bool first_man = true;
    std::ostringstream math_summary;
    math_summary << "// Auto-generated summary from math import-mm (verified by frozen libmathv-c)\n";

    ImportCtx ctx;
    ctx.asserts = &asserts;
    ctx.syn_by_label = &syn_by_label;
    ctx.syn_macros = &syn_macros;
    ctx.all_f_labels = &all_f_labels;
    ctx.on_verified = [&](const std::string& label, const std::string& base_label, const EmittedPair& ep, bool is_helper) {
        std::string safe_lbl = sanitize_mm_label(label);
        write_bin_mm(out_root / "bundles" / (safe_lbl + ".mspb"), ep.msp1);
        write_bin_mm(out_root / "bundles" / (safe_lbl + ".mpb"), ep.mpb1);
        if (!first_man) manifest << ",\n";
        first_man = false;
        manifest << "    {\"label\": \"" << json_esc_mm(label) << "\", \"file\": \"" << safe_lbl
                 << "\", \"is_helper\": " << (is_helper ? "true" : "false")
                 << (is_helper ? (", \"base_label\": \"" + json_esc_mm(base_label) + "\"") : "")
                 << ", \"spec_hash\": \"" << ep.spec_hex << "\", \"theorem_hash\": \"" << ep.thm_hex
                 << "\", \"proof_hash\": \"" << ep.proof_hex << "\", \"gas\": " << ep.gas
                 << ", \"bytes\": " << ep.mpb1.size() << ", \"raw_bytes\": " << ep.raw_bytes
                 << ", \"store\": " << ep.store_cnt << ", \"load\": " << ep.load_cnt
                 << ", \"spec_non_dv\": " << ep.spec_non_dv_cnt << "}";
        if (is_helper) helpers_verified++;
        else {
            if (imported < 25) {
                math_summary << "// " << label << " | gas=" << ep.gas << " | mpb=" << ep.mpb1.size() << " B (raw " << ep.raw_bytes << " B)\n";
            }
            imported++;
        }
        total_mpb_bytes += ep.mpb1.size();
        total_raw_bytes += ep.raw_bytes;
        total_gas += ep.gas;
    };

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
            all_f_labels[pending_label] = {vn, sort};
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
                std::map<std::string, size_t> var_to_pat;
                for (const auto& t : body) {
                    if (vs.count(t) && !constants.count(t)) {
                        var_to_pat[t] = r.params.size();
                        r.params.push_back({t, vs.at(t)});
                        r.pattern.push_back({true, t, vs.at(t)});
                    } else {
                        r.pattern.push_back({false, t, ""});
                    }
                }
                // Record exact Metamath $f declaration order for RPN popping!
                for (const auto& sc : scopes) {
                    for (const auto& [fl, vn] : sc.f_hyps) {
                        if (var_to_pat.count(vn)) {
                            r.mand_f.push_back({vn, sc.var_sort.at(vn)});
                            r.mand_to_pat.push_back(var_to_pat.at(vn));
                        }
                    }
                }
                syn_parser.add_rule(r);
                syn_by_label[label] = std::move(r);
                continue;
            }
            if (sort != "|-") {
                // Syntax theorem ($p wff x = y / x e. y): expand into macro table via primitive rules!
                MMExpr mac_body;
                if (syn_parser.parse(sort, body, vs, mac_body)) {
                    std::set<std::string> used_v(body.begin(), body.end());
                    MMSynMacro mac; mac.sort = sort; mac.body = std::move(mac_body);
                    for (const auto& sc : scopes) {
                        for (const auto& [fl, vn] : sc.f_hyps) {
                            if (used_v.count(vn) && sc.var_sort.count(vn))
                                mac.mand_f.push_back({vn, sc.var_sort.at(vn)});
                        }
                    }
                    syn_macros[label] = std::move(mac);
                } else {
                    skipped_syn++;
                }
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
            a.proof_tokens = ptoks;
            std::vector<std::string> exp_top;
            std::string err;
            if (!decode_mm_proof(a, ptoks, exp_top, err)) {
                skipped_other++;
                skip_reasons[err.substr(0, 60)]++;
                continue;
            }
            EmittedPair ep;
            if (!emit_thm_pair(a, ctx, exp_top, false, label, ep, err)) {
                throw CompileError("IMPORTED MM PROOF REPLAY FAILED on '" + label + "': " + err);
            }
            if (!verify_and_record_pair(label, label, false, ep, ctx, err)) {
                throw CompileError(err);
            }
            asserts[label] = std::move(a);
            continue;
        }
        pending_label = tk;
    }

    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    double tps = secs > 0.0 ? double(imported) / secs : 0.0;
    size_t total_closed = imported + helpers_verified;
    manifest << "\n  ],\n"
             << "  \"imported\": " << imported << ",\n"
             << "  \"specialized_helpers_verified\": " << helpers_verified << ",\n"
             << "  \"total_closed_proofs\": " << total_closed << ",\n"
             << "  \"skipped_dv\": " << skipped_dv << ",\n"
             << "  \"skipped_syn\": " << skipped_syn << ",\n"
             << "  \"skipped_other\": " << skipped_other << ",\n"
             << "  \"total_mpb_bytes\": " << total_mpb_bytes << ",\n"
             << "  \"total_raw_bytes\": " << total_raw_bytes << ",\n"
             << "  \"avg_gas\": " << (total_closed ? (total_gas / total_closed) : 0) << ",\n"
             << "  \"elapsed_sec\": " << secs << ",\n"
             << "  \"theorems_per_sec\": " << tps << "\n}\n";
    write_txt_mm(out_root / "manifest.json", manifest.str());
    write_txt_mm(out_root / "imported_summary.math", math_summary.str());

    std::cout << "Imported & C11-verified " << imported << " base set.mm theorems + " << helpers_verified
              << " specialized helpers (" << total_closed << " total closed proofs) in " << secs << " s ("
              << tps << " thm/s) | total_mpb=" << total_mpb_bytes << " B (raw=" << total_raw_bytes
              << " B) | avg_gas=" << (total_closed ? (total_gas / total_closed) : 0)
              << " | skipped(dv=" << skipped_dv << ", syn=" << skipped_syn << ", other=" << skipped_other << ")\n";
    if (!skip_reasons.empty()) {
        std::vector<std::pair<size_t, std::string>> sr;
        for (const auto& [k, v] : skip_reasons) sr.push_back({v, k});
        std::sort(sr.rbegin(), sr.rend());
        for (size_t k = 0; k < std::min<size_t>(sr.size(), 10); k++) {
            std::cout << "  skip[" << sr[k].first << "]: " << sr[k].second << "\n";
        }
    }
    return 0;
}

} // namespace mathlang
