#include "mathir_ast.hpp"
#include "mathlang.hpp"
#include <algorithm>
#include <cctype>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <unordered_map>
#include <vector>

namespace mathlang::mathir {

namespace {

static std::string sanitize_ident(const std::string& raw, const std::string& fallback = "x") {
    std::string o;
    for (unsigned char c : raw) {
        if (std::isalnum(c) || c == '_') o.push_back(static_cast<char>(c));
        else if (c == '.' || c == '-' || c == '\'') o.push_back('_');
    }
    if (o.empty()) return fallback;
    if (std::isdigit(static_cast<unsigned char>(o[0]))) o = "v_" + o;
    // Avoid colliding with MathLang keywords
    if (o == "let" || o == "fn" || o == "in" || o == "if" || o == "else" ||
        o == "def" || o == "spec" || o == "axiom" || o == "theorem" || o == "proof" ||
        o == "sort" || o == "term" || o == "by" || o == "true" || o == "false") {
        o += "_v";
    }
    return o;
}

struct LeanExpr {
    enum Kind { BVar, Sort, Const, App, Lam, ForallE, LetE, Proj, NatVal, StrVal, MData } kind = BVar;
    int64_t bvar = 0;
    int64_t sort_lvl = 0;
    int64_t const_name = 0;
    int64_t fn = 0, arg = 0;
    int64_t binder_name = 0, binder_type = 0, body = 0, let_val = 0;
    std::string binder_info;
    std::string lit_str;
    int64_t mdata_expr = 0;
    int64_t proj_struct = 0, proj_idx = 0, proj_type = 0;
};

struct LeanDecl {
    std::string kind; // "axiom" | "def" | "thm" | "quot" | "inductive"
    int64_t name_id = 0;
    std::string name;
    int64_t type_id = -1;
    int64_t value_id = -1;
    bool is_unsafe = false;
    std::string safety;
};

static bool is_prop_sort_lvl(int64_t lvl, const std::map<int64_t, JsonVal>& lvls) {
    if (lvl == 0) return true;
    auto it = lvls.find(lvl);
    if (it == lvls.end()) return false;
    (void)it;
    return false;
}

static void collect_consts(int64_t eid, const std::unordered_map<int64_t, LeanExpr>& exprs,
                           std::set<int64_t>& visited, std::set<int64_t>& out_consts) {
    std::vector<int64_t> stk = {eid};
    while (!stk.empty()) {
        int64_t cur = stk.back(); stk.pop_back();
        if (cur < 0 || !visited.insert(cur).second) continue;
        auto it = exprs.find(cur);
        if (it == exprs.end()) continue;
        const auto& e = it->second;
        switch (e.kind) {
            case LeanExpr::Const: out_consts.insert(e.const_name); break;
            case LeanExpr::App: stk.push_back(e.fn); stk.push_back(e.arg); break;
            case LeanExpr::Lam:
            case LeanExpr::ForallE: stk.push_back(e.binder_type); stk.push_back(e.body); break;
            case LeanExpr::LetE: stk.push_back(e.binder_type); stk.push_back(e.let_val); stk.push_back(e.body); break;
            case LeanExpr::Proj: stk.push_back(e.proj_struct); break;
            case LeanExpr::MData: stk.push_back(e.mdata_expr); break;
            default: break;
        }
    }
}

} // namespace

LiftBundle lift_lean_ndjson(const std::string& ndjson_path,
                            const ConceptMap& cmap,
                            const std::vector<std::string>& targets) {
    std::ifstream f(ndjson_path, std::ios::binary);
    if (!f) throw CompileError("cannot open Lean NDJSON export: " + ndjson_path);
    std::ostringstream ss; ss << f.rdbuf();
    std::string raw = ss.str();

    // Strict UTF-8 BOM rejection
    if (raw.size() >= 3 && static_cast<unsigned char>(raw[0]) == 0xEF &&
        static_cast<unsigned char>(raw[1]) == 0xBB && static_cast<unsigned char>(raw[2]) == 0xBF) {
        throw CompileError("Lean NDJSON contains forbidden UTF-8 BOM");
    }

    std::unordered_map<int64_t, std::string> names;
    names[0] = "";
    std::map<int64_t, JsonVal> lvls;
    std::unordered_map<int64_t, LeanExpr> exprs;
    std::vector<LeanDecl> decls;
    std::unordered_map<std::string, size_t> decl_by_name;
    bool saw_meta = false;
    std::string meta_summary;

    std::istringstream iss(raw);
    std::string line;
    int lno = 0;
    while (std::getline(iss, line)) {
        lno++;
        if (!line.empty() && line.back() == '\r') line.pop_back();
        if (line.empty()) continue;
        JsonVal j = parse_json_strict(line, lno);
        if (j.kind != JsonVal::Obj) throw CompileError("NDJSON line " + std::to_string(lno) + " must be a JSON object");

        if (j.has("meta")) {
            saw_meta = true;
            const auto& m = j.at("meta");
            if (!m.has("format") || !m.at("format").has("version")) {
                throw CompileError("NDJSON meta object missing format.version");
            }
            std::string fver = m.at("format").at("version").s;
            if (fver.rfind("3.", 0) != 0) {
                throw CompileError("unsupported lean4export format version '" + fver + "' (expected 3.x.x)");
            }
            std::string lver = (m.has("lean") && m.at("lean").has("version")) ? m.at("lean").at("version").s : "unknown";
            meta_summary = "lean4export " + fver + " (Lean " + lver + ")";
            continue;
        }
        if (!saw_meta) throw CompileError("NDJSON missing initial 'meta' header line");

        if (j.has("in")) {
            int64_t id = j.at("in").i;
            if (j.has("str")) {
                int64_t pre = j.at("str").at("pre").i;
                std::string s = j.at("str").at("str").s;
                std::string base = names.count(pre) ? names[pre] : "";
                names[id] = base.empty() ? s : (base + "." + s);
            } else if (j.has("num")) {
                int64_t pre = j.at("num").at("pre").i;
                std::string base = names.count(pre) ? names[pre] : "";
                std::string ns = std::to_string(j.at("num").at("i").i);
                names[id] = base.empty() ? ns : (base + "." + ns);
            }
            continue;
        }
        if (j.has("il")) {
            lvls[j.at("il").i] = j;
            continue;
        }
        if (j.has("ie")) {
            int64_t id = j.at("ie").i;
            LeanExpr e;
            if (j.has("sort")) { e.kind = LeanExpr::Sort; e.sort_lvl = j.at("sort").i; }
            else if (j.has("bvar")) { e.kind = LeanExpr::BVar; e.bvar = j.at("bvar").i; }
            else if (j.has("const")) { e.kind = LeanExpr::Const; e.const_name = j.at("const").at("name").i; }
            else if (j.has("app")) { e.kind = LeanExpr::App; e.fn = j.at("app").at("fn").i; e.arg = j.at("app").at("arg").i; }
            else if (j.has("lam")) {
                const auto& o = j.at("lam");
                e.kind = LeanExpr::Lam; e.binder_name = o.at("name").i;
                e.binder_type = o.at("type").i; e.body = o.at("body").i;
                if (o.has("binderInfo")) e.binder_info = o.at("binderInfo").s;
            } else if (j.has("forallE")) {
                const auto& o = j.at("forallE");
                e.kind = LeanExpr::ForallE; e.binder_name = o.at("name").i;
                e.binder_type = o.at("type").i; e.body = o.at("body").i;
                if (o.has("binderInfo")) e.binder_info = o.at("binderInfo").s;
            } else if (j.has("letE")) {
                const auto& o = j.at("letE");
                e.kind = LeanExpr::LetE; e.binder_name = o.at("name").i;
                e.binder_type = o.at("type").i; e.let_val = o.at("value").i; e.body = o.at("body").i;
            } else if (j.has("proj")) {
                const auto& o = j.at("proj");
                e.kind = LeanExpr::Proj; e.proj_type = o.at("typeName").i;
                e.proj_idx = o.at("idx").i; e.proj_struct = o.at("struct").i;
            } else if (j.has("natVal")) { e.kind = LeanExpr::NatVal; e.lit_str = j.at("natVal").s; }
            else if (j.has("strVal")) { e.kind = LeanExpr::StrVal; e.lit_str = j.at("strVal").s; }
            else if (j.has("mdata")) { e.kind = LeanExpr::MData; e.mdata_expr = j.at("mdata").at("expr").i; }
            else { continue; }
            exprs[id] = std::move(e);
            continue;
        }
        auto reg_decl = [&](const std::string& kind, const JsonVal& o) {
            LeanDecl d; d.kind = kind;
            if (o.has("name")) d.name_id = o.at("name").i;
            d.name = names.count(d.name_id) ? names[d.name_id] : ("anon_" + std::to_string(d.name_id));
            if (o.has("type")) d.type_id = o.at("type").i;
            if (o.has("value")) d.value_id = o.at("value").i;
            if (o.has("isUnsafe") && o.at("isUnsafe").kind == JsonVal::Bool) d.is_unsafe = o.at("isUnsafe").b;
            if (o.has("safety") && o.at("safety").kind == JsonVal::Str) d.safety = o.at("safety").s;
            if (d.is_unsafe || d.safety == "unsafe" || d.safety == "partial") {
                throw CompileError("rejected unsafe/partial Lean declaration '" + d.name + "'");
            }
            if (kind == "axiom" && cmap.forbidden_axioms.count(d.name)) {
                throw CompileError("rejected forbidden untrusted Lean axiom '" + d.name + "'");
            }
            if (kind == "thm" && d.type_id >= 0 && d.value_id == d.type_id) {
                throw CompileError("rejected mutated Lean theorem '" + d.name + "': value expression ID equals type expression ID");
            }
            decl_by_name[d.name] = decls.size();
            decls.push_back(std::move(d));
        };
        if (j.has("axiom")) reg_decl("axiom", j.at("axiom"));
        else if (j.has("def")) reg_decl("def", j.at("def"));
        else if (j.has("thm")) reg_decl("thm", j.at("thm"));
        else if (j.has("quot")) continue;
        else if (j.has("inductive")) continue;
    }

    if (!saw_meta) throw CompileError("empty Lean NDJSON stream (missing 'meta' line)");
    if (decls.empty()) {
        throw CompileError("empty Lean NDJSON export (0 declarations parsed - guards against lean4export exit-0 panic bug)");
    }

    // Build selected target list
    std::vector<size_t> selected;
    if (!targets.empty()) {
        for (const auto& t : targets) {
            auto it = decl_by_name.find(t);
            if (it == decl_by_name.end()) {
                throw CompileError("requested target declaration '" + t + "' missing from Lean NDJSON export");
            }
            selected.push_back(it->second);
        }
    } else {
        for (size_t i = 0; i < decls.size(); i++) {
            if (decls[i].kind == "thm") selected.push_back(i);
        }
        if (selected.empty()) throw CompileError("no theorem declarations found in Lean NDJSON export");
    }

    // Compute transitive source axioms per declaration (detecting sorryAx / trustCompiler!)
    std::map<std::string, std::set<std::string>> ax_cache;
    std::function<std::set<std::string>(size_t, std::set<size_t>&)> get_axioms =
        [&](size_t di, std::set<size_t>& active) -> std::set<std::string> {
        const auto& d = decls[di];
        if (ax_cache.count(d.name)) return ax_cache[d.name];
        if (!active.insert(di).second) return {};
        std::set<std::string> out;
        if (d.kind == "axiom") {
            if (cmap.forbidden_axioms.count(d.name)) {
                throw CompileError("theorem depends on forbidden Lean axiom '" + d.name + "'");
            }
            out.insert(d.name);
        } else {
            std::set<int64_t> vis, cs;
            if (d.value_id >= 0) collect_consts(d.value_id, exprs, vis, cs);
            for (int64_t nid : cs) {
                if (!names.count(nid)) continue;
                const std::string& nm = names[nid];
                if (cmap.forbidden_axioms.count(nm)) {
                    throw CompileError("declaration '" + d.name + "' depends on forbidden Lean axiom '" + nm + "'");
                }
                auto dit = decl_by_name.find(nm);
                if (dit != decl_by_name.end()) {
                    auto sub = get_axioms(dit->second, active);
                    out.insert(sub.begin(), sub.end());
                }
            }
        }
        active.erase(di);
        ax_cache[d.name] = out;
        return out;
    };

    LiftBundle bundle;
    bundle.source_system = "lean4";
    bundle.source_meta = meta_summary;

    // Expression lifter (Lean Expr ID -> MathIR IRNodePtr)
    auto unwrap_app = [&](int64_t eid, int64_t& head_id, std::vector<int64_t>& args_out) {
        args_out.clear();
        int64_t cur = eid;
        while (exprs.count(cur)) {
            const auto& e = exprs.at(cur);
            if (e.kind == LeanExpr::MData) { bundle.stats.erased_mdata++; cur = e.mdata_expr; continue; }
            if (e.kind == LeanExpr::App) { args_out.push_back(e.arg); cur = e.fn; continue; }
            break;
        }
        std::reverse(args_out.begin(), args_out.end());
        head_id = cur;
    };

    std::function<IRNodePtr(int64_t, const std::vector<std::string>&, IRDecl&)> lift_expr =
        [&](int64_t eid, const std::vector<std::string>& bvars, IRDecl& cur_decl) -> IRNodePtr {
        if (!exprs.count(eid)) return mk_island("missing_expr", std::to_string(eid));
        const auto& e = exprs.at(eid);
        if (e.kind == LeanExpr::MData) {
            bundle.stats.erased_mdata++;
            return lift_expr(e.mdata_expr, bvars, cur_decl);
        }
        if (e.kind == LeanExpr::BVar) {
            if (e.bvar >= 0 && static_cast<size_t>(e.bvar) < bvars.size()) {
                return mk_var(bvars[bvars.size() - 1 - static_cast<size_t>(e.bvar)]);
            }
            return mk_island("dangling_bvar", std::to_string(e.bvar));
        }
        if (e.kind == LeanExpr::NatVal) return mk_lit(e.lit_str);
        if (e.kind == LeanExpr::StrVal) return mk_island("StrVal", e.lit_str);
        if (e.kind == LeanExpr::Sort) {
            if (is_prop_sort_lvl(e.sort_lvl, lvls)) return mk_sym("Prop");
            cur_decl.islands.insert("Sort_" + std::to_string(e.sort_lvl));
            bundle.stats.island_nodes++;
            return mk_island("Sort", std::to_string(e.sort_lvl));
        }
        if (e.kind == LeanExpr::Const) {
            std::string nm = names.count(e.const_name) ? names[e.const_name] : ("c_" + std::to_string(e.const_name));
            if (cmap.types.count(nm)) return mk_sym(cmap.types.at(nm));
            auto rit = cmap.rules.find(nm);
            if (rit != cmap.rules.end() && rit->second.arity == 0 && rit->second.drop_args == 0) {
                if (rit->second.target == "0") return mk_lit("0");
                return mk_sym(rit->second.target);
            }
            cur_decl.islands.insert(nm);
            bundle.stats.island_nodes++;
            return mk_island(nm, "unmapped_const");
        }
        if (e.kind == LeanExpr::App) {
            int64_t hid = -1;
            std::vector<int64_t> araw;
            unwrap_app(eid, hid, araw);
            if (exprs.count(hid) && exprs.at(hid).kind == LeanExpr::Const) {
                std::string nm = names.count(exprs.at(hid).const_name) ? names[exprs.at(hid).const_name] : "";
                // Transparent unwraps (ULift.up / ULift.down / id)
                if (cmap.transparent_unwraps.count(nm) && !araw.empty()) {
                    bundle.stats.unwrapped_transparent++;
                    return lift_expr(araw.back(), bvars, cur_decl);
                }
                auto rit = cmap.rules.find(nm);
                if (rit != cmap.rules.end()) {
                    const auto& rule = rit->second;
                    int needed = rule.drop_args + rule.arity + rule.drop_tail;
                    if (static_cast<int>(araw.size()) >= needed) {
                        bundle.stats.erased_typeclass_args += static_cast<uint64_t>(rule.drop_args + rule.drop_tail);
                        if (rule.target == "$LIT") {
                            bundle.stats.erased_ofnat++;
                            auto lit = lift_expr(araw[rule.drop_args], bvars, cur_decl);
                            return lit;
                        }
                        if (rule.target == "=") {
                            auto lhs = lift_expr(araw[rule.drop_args], bvars, cur_decl);
                            auto rhs = lift_expr(araw[rule.drop_args + 1], bvars, cur_decl);
                            return mk_eq(mk_sym("Nat"), lhs, rhs);
                        }
                        std::vector<IRNodePtr> lifted_args;
                        for (int k = 0; k < rule.arity; k++) {
                            lifted_args.push_back(lift_expr(araw[rule.drop_args + k], bvars, cur_decl));
                        }
                        return mk_app(rule.target, std::move(lifted_args));
                    }
                }
                // Unmapped application head: keep as explicit Island (never drop!)
                std::vector<IRNodePtr> kids;
                for (int64_t aid : araw) kids.push_back(lift_expr(aid, bvars, cur_decl));
                cur_decl.islands.insert(nm);
                bundle.stats.island_nodes++;
                return mk_island(nm, "unmapped_app", std::move(kids));
            }
            cur_decl.islands.insert("higher_order_app");
            bundle.stats.island_nodes++;
            return mk_island("higher_order_app", std::to_string(eid));
        }
        if (e.kind == LeanExpr::ForallE) {
            std::string vn = sanitize_ident(names.count(e.binder_name) ? names[e.binder_name] : "x", "x");
            auto ty = lift_expr(e.binder_type, bvars, cur_decl);
            auto b2 = bvars; b2.push_back(vn);
            auto bd = lift_expr(e.body, b2, cur_decl);
            return mk_forall(vn, ty, bd);
        }
        if (e.kind == LeanExpr::Lam) {
            std::string vn = sanitize_ident(names.count(e.binder_name) ? names[e.binder_name] : "x", "x");
            auto ty = lift_expr(e.binder_type, bvars, cur_decl);
            auto b2 = bvars; b2.push_back(vn);
            auto bd = lift_expr(e.body, b2, cur_decl);
            return mk_lam(vn, ty, bd);
        }
        if (e.kind == LeanExpr::LetE) {
            std::string vn = sanitize_ident(names.count(e.binder_name) ? names[e.binder_name] : "t", "t");
            auto bd = lift_expr(e.body, bvars, cur_decl);
            (void)vn;
            return bd;
        }
        cur_decl.islands.insert("expr_kind");
        bundle.stats.island_nodes++;
        return mk_island("expr_kind", std::to_string(static_cast<int>(e.kind)));
    };

    auto bvar_used_in = [&](int64_t eid, int64_t target_idx) {
        std::function<bool(int64_t, int64_t)> go = [&](int64_t cur, int64_t depth) -> bool {
            if (!exprs.count(cur)) return false;
            const auto& ex = exprs.at(cur);
            if (ex.kind == LeanExpr::BVar) return ex.bvar == depth;
            if (ex.kind == LeanExpr::MData) return go(ex.mdata_expr, depth);
            if (ex.kind == LeanExpr::App) return go(ex.fn, depth) || go(ex.arg, depth);
            if (ex.kind == LeanExpr::Lam || ex.kind == LeanExpr::ForallE) return go(ex.binder_type, depth) || go(ex.body, depth + 1);
            if (ex.kind == LeanExpr::LetE) return go(ex.binder_type, depth) || go(ex.let_val, depth) || go(ex.body, depth + 1);
            return false;
        };
        return go(eid, target_idx);
    };

    for (size_t di : selected) {
        const auto& ld = decls[di];
        IRDecl d;
        d.source_system = "lean4";
        d.source_name = ld.name;
        d.target_name = sanitize_ident(ld.name, "thm");
        d.kind = ld.kind;
        std::set<size_t> active;
        auto axs = get_axioms(di, active);
        d.source_axioms.assign(axs.begin(), axs.end());

        // Peel leading forallE binders cleanly into params (Nat/Prop) and hyps (proof binders)
        int64_t cur = ld.type_id;
        std::vector<std::string> bvars;
        std::set<std::string> used_names;
        while (exprs.count(cur)) {
            const auto& ex = exprs.at(cur);
            if (ex.kind == LeanExpr::MData) { bundle.stats.erased_mdata++; cur = ex.mdata_expr; continue; }
            if (ex.kind != LeanExpr::ForallE) break;

            // If binder var is unused AND domain is a Prop/Eq expression, keep `p ==> q` when no params precede
            // Wait: peel all Prop-valued hypotheses into `hyps`, except when it is the final `p -> p` implication!
            bool used = bvar_used_in(ex.body, 0);
            auto ty_node = lift_expr(ex.binder_type, bvars, d);
            bool is_sort_type = (ty_node->kind == IRKind::Sym && (ty_node->text == "Nat" || ty_node->text == "Prop"));
            bool is_prop_hyp = (ty_node->kind == IRKind::Eq || ty_node->kind == IRKind::App ||
                                (ty_node->kind == IRKind::Var));

            if (!used && is_prop_hyp && exprs.count(ex.body)) {
                // Keep pure propositional arrows `p -> p` and `p -> q -> p` as `==>` instead of peeling into hyps
                const auto& b_ex = exprs.at(ex.body);
                if (ty_node->kind == IRKind::Var && (b_ex.kind == LeanExpr::BVar || b_ex.kind == LeanExpr::ForallE)) {
                    break;
                }
            }

            std::string raw_bn = names.count(ex.binder_name) ? names[ex.binder_name] : "x";
            std::string bn = sanitize_ident(raw_bn, "x");
            while (used_names.count(bn)) bn += "_1";
            used_names.insert(bn);

            if (is_sort_type) {
                d.params.push_back(IRParam{bn, ty_node->text});
                bvars.push_back(bn);
                cur = ex.body;
            } else if (is_prop_hyp) {
                d.hyps.push_back(IRHyp{bn, ty_node});
                bvars.push_back(bn);
                cur = ex.body;
            } else {
                // Polymorphic Sort / unmapped type binder -> keep Island and stop peeling
                break;
            }
        }
        d.concl = lift_expr(cur, bvars, d);
        d.lift_status = d.islands.empty() ? "native" : "hybrid_island";
        bundle.decls.push_back(std::move(d));
    }

    // Track dead declarations skipped from full Lean export
    if (decls.size() > bundle.decls.size()) {
        bundle.stats.dead_lemmas_pruned = static_cast<uint64_t>(decls.size() - bundle.decls.size());
    }
    return bundle;
}

} // namespace mathlang::mathir
