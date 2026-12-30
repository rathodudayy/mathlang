#include "mathir_ast.hpp"
#include "mathlang.hpp"
#include <algorithm>
#include <fstream>
#include <map>
#include <set>
#include <sstream>
#include <vector>

namespace mathlang::mathir {

namespace {

struct MMTokStmt {
    std::string kind; // "a" | "p"
    std::string label;
    std::string sort;
    std::vector<std::pair<std::string, std::string>> mand_f; // (var, sort)
    std::vector<std::pair<std::string, std::vector<std::string>>> mand_e; // (label, tokens)
    std::vector<std::string> body;
};

static std::vector<std::string> tokenize_mm_min(const std::string& src) {
    std::vector<std::string> out;
    size_t i = 0, n = src.size();
    while (i < n) {
        while (i < n && std::isspace(static_cast<unsigned char>(src[i]))) i++;
        if (i >= n) break;
        if (src[i] == '$' && i + 1 < n && src[i + 1] == '(') {
            i += 2;
            while (i + 1 < n && !(src[i] == '$' && src[i + 1] == ')')) i++;
            i += 2;
            continue;
        }
        size_t j = i;
        while (j < n && !std::isspace(static_cast<unsigned char>(src[j]))) j++;
        out.push_back(src.substr(i, j - i));
        i = j;
    }
    return out;
}

// Parse Metamath propositional formulas (wff): ph, ( ph -> ps ), ( ph <-> ps ), ( ph /\ ps ), ( ph \/ ps ), -. ph
static IRNodePtr parse_mm_wff(const std::vector<std::string>& toks, size_t& pos,
                              const std::set<std::string>& wff_vars, IRDecl& decl, LiftStats& stats) {
    if (pos >= toks.size()) throw CompileError("unexpected end of Metamath wff");
    const std::string& tk = toks[pos];
    if (tk == "-.") {
        pos++;
        auto sub = parse_mm_wff(toks, pos, wff_vars, decl, stats);
        return mk_app("~", {sub});
    }
    if (tk == "(") {
        pos++;
        auto l = parse_mm_wff(toks, pos, wff_vars, decl, stats);
        if (pos >= toks.size()) throw CompileError("unterminated Metamath '('");
        std::string op = toks[pos++];
        auto r = parse_mm_wff(toks, pos, wff_vars, decl, stats);
        if (pos >= toks.size() || toks[pos] != ")") throw CompileError("expected ')' in Metamath wff");
        pos++;
        if (op == "->") return mk_forall("_", l, r);
        if (op == "<->") return mk_app("<=>", {l, r});
        if (op == "/\\") return mk_app("/\\", {l, r});
        if (op == "\\/") return mk_app("\\/", {l, r});
        decl.islands.insert("mm_op:" + op);
        stats.island_nodes++;
        return mk_island("mm_op:" + op, "", {l, r});
    }
    pos++;
    if (wff_vars.count(tk)) return mk_var(tk);
    decl.islands.insert("mm_tok:" + tk);
    stats.island_nodes++;
    return mk_island("mm_tok:" + tk);
}

static std::string sanitize_mm_lbl(const std::string& s) {
    std::string o;
    for (unsigned char c : s) {
        if (std::isalnum(c) || c == '_') o.push_back(static_cast<char>(c));
        else o.push_back('_');
    }
    return o.empty() ? "mm_thm" : o;
}

} // namespace

LiftBundle lift_mm_to_mathir(const std::string& mm_path,
                             const std::vector<std::string>& targets) {
    std::ifstream f(mm_path, std::ios::binary);
    if (!f) throw CompileError("cannot open Metamath file: " + mm_path);
    std::ostringstream ss; ss << f.rdbuf();
    auto toks = tokenize_mm_min(ss.str());

    struct Scope {
        std::vector<std::pair<std::string, std::string>> f;
        std::vector<std::pair<std::string, std::vector<std::string>>> e;
    };
    std::vector<Scope> scopes(1);
    std::map<std::string, MMTokStmt> stmts;
    std::string pending;

    for (size_t i = 0; i < toks.size(); i++) {
        const std::string& tk = toks[i];
        if (tk == "${") { scopes.emplace_back(); continue; }
        if (tk == "$}") { if (scopes.size() > 1) scopes.pop_back(); continue; }
        if (tk == "$c" || tk == "$v" || tk == "$d") {
            while (++i < toks.size() && toks[i] != "$.") {}
            continue;
        }
        if (tk == "$f") {
            std::string sr = toks[++i], vn = toks[++i];
            while (++i < toks.size() && toks[i] != "$.") {}
            scopes.back().f.push_back({vn, sr});
            pending.clear();
            continue;
        }
        if (tk == "$e") {
            std::string sr = toks[++i];
            std::vector<std::string> body;
            while (++i < toks.size() && toks[i] != "$.") body.push_back(toks[i]);
            if (sr == "|-") scopes.back().e.push_back({pending, std::move(body)});
            pending.clear();
            continue;
        }
        if (tk == "$a" || tk == "$p") {
            MMTokStmt st;
            st.kind = (tk == "$p") ? "p" : "a";
            st.label = pending; pending.clear();
            st.sort = toks[++i];
            while (++i < toks.size() && toks[i] != "$.") {
                if (st.kind == "p" && toks[i] == "$=") {
                    while (++i < toks.size() && toks[i] != "$.") {}
                    break;
                }
                st.body.push_back(toks[i]);
            }
            if (st.sort == "|-") {
                std::set<std::string> used(st.body.begin(), st.body.end());
                for (const auto& sc : scopes) {
                    for (const auto& eh : sc.e) {
                        st.mand_e.push_back(eh);
                        used.insert(eh.second.begin(), eh.second.end());
                    }
                }
                for (const auto& sc : scopes) {
                    for (const auto& [vn, sr] : sc.f) {
                        if (used.count(vn)) st.mand_f.push_back({vn, sr});
                    }
                }
                stmts[st.label] = std::move(st);
            }
            continue;
        }
        pending = tk;
    }

    LiftBundle bundle;
    bundle.source_system = "metamath";
    bundle.source_meta = "set.mm -> MathIR v0.1";

    std::vector<std::string> pick = targets.empty() ? std::vector<std::string>{"id", "idi"} : targets;
    for (const auto& lbl : pick) {
        auto it = stmts.find(lbl);
        if (it == stmts.end()) throw CompileError("target theorem '" + lbl + "' not found in " + mm_path);
        const auto& st = it->second;
        IRDecl d;
        d.source_system = "metamath";
        d.source_name = lbl;
        d.target_name = "mm_" + sanitize_mm_lbl(lbl);
        d.kind = (st.kind == "a") ? "axiom" : "thm";
        std::set<std::string> wff_vars;
        for (const auto& [vn, sr] : st.mand_f) {
            if (sr == "wff") { d.params.push_back({vn, "Prop"}); wff_vars.insert(vn); }
            else { d.islands.insert("mm_sort:" + sr); bundle.stats.island_nodes++; }
        }
        for (size_t hi = 0; hi < st.mand_e.size(); hi++) {
            size_t p = 0;
            auto hnode = parse_mm_wff(st.mand_e[hi].second, p, wff_vars, d, bundle.stats);
            d.hyps.push_back({"h" + std::to_string(hi), hnode});
        }
        size_t cp = 0;
        d.concl = parse_mm_wff(st.body, cp, wff_vars, d, bundle.stats);
        d.lift_status = d.islands.empty() ? "native" : "hybrid_island";
        bundle.decls.push_back(std::move(d));
    }
    return bundle;
}

} // namespace mathlang::mathir
