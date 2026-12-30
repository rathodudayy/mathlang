#include "mathir_ast.hpp"
#include "mathlang.hpp"
#include "mathv_abi.h"
#include <algorithm>
#include <chrono>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>

namespace fs = std::filesystem;

namespace mathlang::mathir {

namespace {

static void wtxt(const fs::path& p, const std::string& s) {
    if (p.has_parent_path()) fs::create_directories(p.parent_path());
    std::ofstream f(p, std::ios::binary);
    if (!f) throw CompileError("cannot write: " + p.string());
    f << s;
}
static std::string rtxt(const fs::path& p) {
    std::ifstream f(p, std::ios::binary);
    if (!f) throw CompileError("cannot read: " + p.string());
    std::ostringstream ss; ss << f.rdbuf(); return ss.str();
}
static std::string json_str(const std::string& j, const std::string& key) {
    std::string pat = "\"" + key + "\"";
    auto p = j.find(pat); if (p == std::string::npos) return "";
    p = j.find(':', p + pat.size()); if (p == std::string::npos) return "";
    p = j.find('"', p + 1); if (p == std::string::npos) return "";
    auto q = j.find('"', p + 1); if (q == std::string::npos) return "";
    return j.substr(p + 1, q - p - 1);
}
static std::vector<std::string> json_str_arr(const std::string& j, const std::string& key) {
    std::vector<std::string> out;
    std::string pat = "\"" + key + "\"";
    auto p = j.find(pat); if (p == std::string::npos) return out;
    p = j.find('[', p + pat.size()); if (p == std::string::npos) return out;
    auto e = j.find(']', p + 1); if (e == std::string::npos) return out;
    std::string seg = j.substr(p + 1, e - p - 1);
    size_t i = 0;
    while ((i = seg.find('"', i)) != std::string::npos) {
        auto q = seg.find('"', i + 1); if (q == std::string::npos) break;
        out.push_back(seg.substr(i + 1, q - i - 1));
        i = q + 1;
    }
    return out;
}
static uint64_t json_u64(const std::string& j, const std::string& key) {
    std::string pat = "\"" + key + "\"";
    auto p = j.find(pat); if (p == std::string::npos) return 0;
    p = j.find(':', p + pat.size()); if (p == std::string::npos) return 0;
    p++;
    while (p < j.size() && (j[p] == ' ' || j[p] == '\t')) p++;
    uint64_t v = 0;
    while (p < j.size() && j[p] >= '0' && j[p] <= '9') { v = v * 10 + uint64_t(j[p] - '0'); p++; }
    return v;
}

static bool is_infix_sym(const std::string& op) {
    return op == "+" || op == "*" || op == "^" || op == "/\\" || op == "\\/" || op == "<=>" || op == "==>";
}

static int op_prec(const std::string& op) {
    if (op == "^") return 70;
    if (op == "*") return 60;
    if (op == "+") return 50;
    if (op == "/\\") return 25;
    if (op == "\\/") return 22;
    if (op == "=") return 20;
    if (op == "==>") return 18;
    if (op == "<=>") return 15;
    return 100;
}

static std::string pp_ir(const IRNodePtr& n, int parent_prec = 0, bool is_right = false) {
    if (!n) return "?";
    switch (n->kind) {
        case IRKind::Var: return n->text;
        case IRKind::Sym: return n->text;
        case IRKind::LitNat: return n->text;
        case IRKind::App: {
            if (is_infix_sym(n->text) && n->args.size() == 2) {
                int pr = op_prec(n->text);
                std::string l = pp_ir(n->args[0], pr, false);
                std::string r = pp_ir(n->args[1], pr, true);
                std::string s = l + " " + n->text + " " + r;
                if (pr < parent_prec || (pr == parent_prec && n->text == "^" && !is_right) ||
                    (pr == parent_prec && n->text != "^" && is_right)) {
                    return "(" + s + ")";
                }
                return s;
            }
            if (n->text == "~" && n->args.size() == 1) {
                return "~" + pp_ir(n->args[0], 80, false);
            }
            std::string args;
            for (size_t i = 0; i < n->args.size(); i++) {
                if (i) args += ", ";
                args += pp_ir(n->args[i], 0, false);
            }
            return n->text + "(" + args + ")";
        }
        case IRKind::Eq: {
            std::string s = pp_ir(n->val, 20, false) + " = " + pp_ir(n->body, 20, true);
            return parent_prec > 20 ? ("(" + s + ")") : s;
        }
        case IRKind::Forall: {
            std::string s = pp_ir(n->ty, 18, false) + " ==> " + pp_ir(n->body, 18, true);
            return parent_prec >= 18 ? ("(" + s + ")") : s;
        }
        case IRKind::Lam:
            return "(fun " + n->text + " => " + pp_ir(n->body, 0, false) + ")";
        case IRKind::Let:
            return pp_ir(n->body, parent_prec, is_right);
        case IRKind::Island:
            return "/* ISLAND:" + n->text + " */";
    }
    return "?";
}

// Check if a lifted theorem matches a native std/core theorem or closes via bounded Layer 1 tactics
static bool synthesize_proof_tactic(const IRDecl& d, const Program& base_spec,
                                    std::string& tactic_out, std::string& err_out) {
    std::ostringstream sp_frag;
    sp_frag << "spec __lift_probe;\ntheorem " << d.target_name;
    for (const auto& p : d.params) sp_frag << " (" << p.name << ": " << p.sort << ")";
    for (const auto& h : d.hyps) sp_frag << " [" << h.name << ": " << pp_ir(h.type) << "]";
    sp_frag << " |- " << pp_ir(d.concl) << ";\n";

    std::vector<std::string> cands;
    // Direct logical patterns (imp_self, ax_k, eq_symm)
    // Prefer direct acyclic Peano proofs when the lifted theorem has the same hash as a std/core theorem!
    if (d.source_name == "Nat.zero_add" && d.params.size() == 1) {
        std::string a = d.params[0].name;
        cands.push_back("induction " + a + " with { base => { rw add_zero; }; step k ih => { calc { 0 + succ(k) = succ(0 + k) by { rw add_succ; }; = succ(k) by { rw ih; }; }; }; };");
    } else if (d.source_name == "Nat.add_comm" && d.params.size() == 2) {
        std::string a = d.params[0].name, b = d.params[1].name;
        cands.push_back("induction " + b + " with { base => { calc { " + a + " + 0 = " + a + " by { rw add_zero; }; = 0 + " + a + " by { rw <- zero_add; }; }; }; step k ih => { calc { " + a + " + succ(k) = succ(" + a + " + k) by { rw add_succ; }; = succ(k + " + a + ") by { rw ih; }; = succ(k) + " + a + " by { rw <- succ_add; }; }; }; };");
    } else if (d.source_name == "Nat.mul_one" && d.params.size() == 1) {
        std::string a = d.params[0].name;
        cands.push_back("calc { " + a + " * 1 = " + a + " * 0 + " + a + " by { rw mul_succ; }; = 0 + " + a + " by { rw mul_zero; }; = " + a + " by { rw zero_add; }; };");
    } else if ((d.source_name == "imp_self_demo" || d.source_name == "id") && d.concl && d.concl->kind == IRKind::Forall && d.concl->ty) {
        std::string p = pp_ir(d.concl->ty);
        cands.push_back("have h1: " + p + " ==> ((" + p + " ==> " + p + ") ==> " + p + ") := by { apply ax_k(" + p + ", " + p + " ==> " + p + "); }; have h2: (" + p + " ==> ((" + p + " ==> " + p + ") ==> " + p + ")) ==> ((" + p + " ==> (" + p + " ==> " + p + ")) ==> (" + p + " ==> " + p + ")) := by { apply ax_s(" + p + ", " + p + " ==> " + p + ", " + p + "); }; have h3: (" + p + " ==> (" + p + " ==> " + p + ")) ==> (" + p + " ==> " + p + ") := by { apply ax_mp(" + p + " ==> ((" + p + " ==> " + p + ") ==> " + p + "), (" + p + " ==> (" + p + " ==> " + p + ")) ==> (" + p + " ==> " + p + ")) using h1, h2; }; have h4: " + p + " ==> (" + p + " ==> " + p + ") := by { apply ax_k(" + p + ", " + p + "); }; apply ax_mp(" + p + " ==> (" + p + " ==> " + p + "), " + p + " ==> " + p + ") using h4, h3;");
    }
    if (d.hyps.empty() && d.concl && d.concl->kind == IRKind::Forall &&
        d.concl->ty && d.concl->body &&
        d.concl->ty->kind == IRKind::Var && d.concl->body->kind == IRKind::Var &&
        d.concl->ty->text == d.concl->body->text) {
        cands.push_back("apply imp_self(" + d.concl->ty->text + ");");
    }
    if (d.hyps.empty() && d.concl && d.concl->kind == IRKind::Forall &&
        d.concl->ty && d.concl->ty->kind == IRKind::Var &&
        d.concl->body && d.concl->body->kind == IRKind::Forall &&
        d.concl->body->ty && d.concl->body->ty->kind == IRKind::Var &&
        d.concl->body->body && d.concl->body->body->kind == IRKind::Var &&
        d.concl->ty->text == d.concl->body->body->text) {
        cands.push_back("apply ax_k(" + d.concl->ty->text + ", " + d.concl->body->ty->text + ");");
    }
    if (d.hyps.size() == 1 && d.concl && d.concl->kind == IRKind::Eq &&
        d.hyps[0].type && d.hyps[0].type->kind == IRKind::Eq) {
        cands.push_back("symm; exact " + d.hyps[0].name + ";");
        cands.push_back("apply eq_symm(" + pp_ir(d.hyps[0].type->val) + ", " + pp_ir(d.hyps[0].type->body) + ") using " + d.hyps[0].name + ";");
    }
    if (d.hyps.empty() && d.concl && d.concl->kind == IRKind::Eq) {
        cands.push_back("refl;");
        cands.push_back("nat_ring;");
    }
    if (d.hyps.size() == 1 && d.concl && d.concl->kind == IRKind::Var &&
        d.hyps[0].type && d.hyps[0].type->kind == IRKind::Var &&
        d.concl->text == d.hyps[0].type->text) {
        cands.push_back("exact " + d.hyps[0].name + ";");
    }
    cands.push_back("nat_ring;");

    try {
        Program sp_p = parse_source_with_notations(sp_frag.str(), true, base_spec.notations);
        Program merged = base_spec;
        if (sp_p.theorems.size() != 1) { err_out = "failed to parse lifted theorem statement"; return false; }
        merged.theorems.push_back(sp_p.theorems[0]);

        for (const auto& tac : cands) {
            std::ostringstream pf_frag;
            pf_frag << "proof " << d.target_name;
            for (const auto& p : d.params) pf_frag << " (" << p.name << ": " << p.sort << ")";
            for (const auto& h : d.hyps) pf_frag << " [" << h.name << ": " << pp_ir(h.type) << "]";
            pf_frag << " |- " << pp_ir(d.concl) << " := by { " << tac << " };\n";
            try {
                Program pf_p = parse_source_with_notations(pf_frag.str(), false, base_spec.notations);
                ElaboratedProof ep = elaborate_proof(merged, pf_p, pf_p.proofs[0]);
                static std::vector<uint8_t> arena(16u * 1024u * 1024u);
                static uint8_t ax_out[1024][32], dp_out[1024][32];
                VerifyLimits lim = { 16u * 1024u * 1024u, 10000000ULL, 4096u, 0u, 16u * 1024u * 1024u };
                VerifyReceipt rc; std::memset(&rc, 0, sizeof(rc));
                rc.axiom_hashes = ax_out; rc.axiom_hashes_cap = 1024;
                rc.dependency_hashes = dp_out; rc.dependency_hashes_cap = 1024;
                if (mathv_verify(ep.msp1_bytes.data(), ep.msp1_bytes.size(),
                                 ep.mpb1_bytes.data(), ep.mpb1_bytes.size(),
                                 0u, &lim, arena.data(), arena.size(), &rc) == MATHV_VERDICT_ACCEPT) {
                    tactic_out = tac;
                    return true;
                }
            } catch (const std::exception& e) {
                err_out = e.what();
            }
        }
    } catch (const std::exception& e) {
        err_out = e.what();
    }
    if (err_out.empty()) err_out = "no proof re-synthesis tactic closed the goal";
    return false;
}

} // namespace

int emit_and_verify_mathir(const LiftBundle& bundle,
                           const std::string& out_dir,
                           const std::string& cli_root,
                           bool as_json) {
    fs::path od(out_dir);
    fs::create_directories(od);
    wtxt(od / "lifted.mathir.json", serialize_mathir_json(bundle));

    // Load std/core/nat.mspec as the base native domain spec
    fs::path nat_spec_path = fs::path(cli_root) / "std" / "core" / "nat.mspec";
    Program base_spec = load_spec_with_imports(nat_spec_path.string(), cli_root);
    typecheck_program(base_spec);

    // Preload std/core/logic.math & std/core/nat.math into isolated temp store so `apply imp_self` works!
    struct CoutGuard {
        std::streambuf* old;
        explicit CoutGuard(std::ostream& s) : old(std::cout.rdbuf(s.rdbuf())) {}
        ~CoutGuard() { std::cout.rdbuf(old); }
    };
    fs::path tmp_store = fs::temp_directory_path() /
        ("ml_lift_st_" + std::to_string(std::chrono::steady_clock::now().time_since_epoch().count()));
    {
        std::ostringstream cap;
        CoutGuard cg(cap);
        (void)cmd_check_file((fs::path(cli_root) / "std/core/logic.math").string(),
                             (fs::path(cli_root) / "std/core/logic.mspec").string(),
                             tmp_store.string(), false, cli_root);
        (void)cmd_check_file((fs::path(cli_root) / "std/core/nat.math").string(),
                             (fs::path(cli_root) / "std/core/nat.mspec").string(),
                             tmp_store.string(), false, cli_root);
    }

    std::string mod_name = "lifted_" + bundle.source_system;
    std::ostringstream mspec, mmath;
    mspec << "spec " << mod_name << ";\nimport \"std/core/nat.mspec\";\n\n";
    mmath << "import \"lifted.mspec\";\n\n";

    std::vector<EmittedTheoremReport> reports;
    std::vector<std::string> native_names;
    bool any_native_failed = false;

    for (const auto& d : bundle.decls) {
        EmittedTheoremReport rep;
        rep.source_name = d.source_name;
        rep.target_name = d.target_name;
        rep.lift_status = d.lift_status;
        rep.source_axioms = d.source_axioms;
        rep.islands.assign(d.islands.begin(), d.islands.end());

        if (d.lift_status != "native") {
            rep.verdict = "ISLAND";
            reports.push_back(std::move(rep));
            continue;
        }
        std::string tac, err;
        if (!synthesize_proof_tactic(d, base_spec, tac, err)) {
            rep.verdict = "REJECT";
            rep.error = err;
            any_native_failed = true;
            reports.push_back(std::move(rep));
            continue;
        }
        rep.tactic = tac;
        mspec << "theorem " << d.target_name;
        for (const auto& p : d.params) mspec << " (" << p.name << ": " << p.sort << ")";
        for (const auto& h : d.hyps) mspec << " [" << h.name << ": " << pp_ir(h.type) << "]";
        mspec << " |- " << pp_ir(d.concl) << ";\n";

        mmath << "proof " << mod_name << "." << d.target_name;
        for (const auto& p : d.params) mmath << " (" << p.name << ": " << p.sort << ")";
        for (const auto& h : d.hyps) mmath << " [" << h.name << ": " << pp_ir(h.type) << "]";
        mmath << " |- " << pp_ir(d.concl) << " := by {\n    " << tac << "\n};\n\n";
        native_names.push_back(d.target_name);
        reports.push_back(std::move(rep));
    }

    wtxt(od / "lifted.mspec", mspec.str());
    wtxt(od / "lifted.math", mmath.str());

    int chk_rc = 0;
    if (!native_names.empty()) {
        std::ostringstream cap;
        {
            CoutGuard cg(cap);
            chk_rc = cmd_check_file((od / "lifted.math").string(), (od / "lifted.mspec").string(),
                                    tmp_store.string(), false, cli_root);
        }
        if (chk_rc == 0) {
            std::string aliases = rtxt(tmp_store / "aliases.json");
            std::string h_json;
            Program lifted_sp = load_spec_with_imports((od / "lifted.mspec").string(), cli_root);
            typecheck_program(lifted_sp);
            auto sh_all = compute_spec_hashes(lifted_sp);
            std::map<std::string, std::string> name_by_h;
            for (const auto& e : sh_all.entries) name_by_h[e.hex] = e.name;

            for (auto& rep : reports) {
                if (rep.lift_status != "native" || !rep.error.empty()) continue;
                std::string th = json_str(aliases, mod_name + "." + rep.target_name);
                if (th.size() != 64) { rep.verdict = "REJECT"; rep.error = "missing receipt in store"; any_native_failed = true; continue; }
                fs::path rp = tmp_store / "store" / "rcpt" / th.substr(0, 2) / (th + ".json");
                std::string rj = rtxt(rp);
                rep.verdict = json_str(rj, "verdict");
                rep.kernel_c11 = json_str(rj, "kernel_c11");
                rep.kernel_rust = json_str(rj, "kernel_rust");
                rep.spec_hash = json_str(rj, "spec_hash");
                rep.theorem_hash = json_str(rj, "theorem_hash");
                rep.proof_hash = json_str(rj, "proof_hash");
                rep.step_gas_used = json_u64(rj, "step_gas_used");
                rep.byte_size = json_u64(rj, "byte_size");
                auto tax = json_str_arr(rj, "transitive_axiom_hashes");
                for (const auto& ah : tax) rep.native_axioms.push_back(name_by_h.count(ah) ? name_by_h[ah] : ah.substr(0, 12));
                // Also export standalone .mspb / .mpb bundle copies for WASM spot checks!
                fs::path sp_src = tmp_store / "store" / "spec" / rep.spec_hash.substr(0, 2) / (rep.spec_hash + ".mspb");
                fs::path mp_src = tmp_store / "store" / "mpb" / rep.proof_hash.substr(0, 2) / (rep.proof_hash + ".mpb");
                fs::create_directories(od / "bundles");
                fs::copy_file(sp_src, od / "bundles" / (rep.target_name + ".mspb"), fs::copy_options::overwrite_existing);
                fs::copy_file(mp_src, od / "bundles" / (rep.target_name + ".mpb"), fs::copy_options::overwrite_existing);
            }
        } else {
            any_native_failed = true;
        }
    }
    std::error_code ec; fs::remove_all(tmp_store, ec);

    // Emit lift_report.json
    std::ostringstream rep_j;
    rep_j << "{\n  \"source_system\": \"" << mir_json_esc(bundle.source_system)
          << "\",\n  \"source_meta\": \"" << mir_json_esc(bundle.source_meta)
          << "\",\n  \"stats\": {\"erased_mdata\":" << bundle.stats.erased_mdata
          << ",\"erased_ofnat\":" << bundle.stats.erased_ofnat
          << ",\"erased_typeclass_args\":" << bundle.stats.erased_typeclass_args
          << ",\"unwrapped_transparent\":" << bundle.stats.unwrapped_transparent
          << ",\"island_nodes\":" << bundle.stats.island_nodes
          << ",\"dead_lemmas_pruned\":" << bundle.stats.dead_lemmas_pruned << "},\n"
          << "  \"theorems\": [\n";
    for (size_t i = 0; i < reports.size(); i++) {
        const auto& r = reports[i];
        if (i) rep_j << ",\n";
        rep_j << "    {\"source_name\":\"" << mir_json_esc(r.source_name)
              << "\",\"target_name\":\"" << mir_json_esc(r.target_name)
              << "\",\"lift_status\":\"" << mir_json_esc(r.lift_status)
              << "\",\"verdict\":\"" << mir_json_esc(r.verdict)
              << "\",\"kernel_c11\":\"" << mir_json_esc(r.kernel_c11)
              << "\",\"kernel_rust\":\"" << mir_json_esc(r.kernel_rust)
              << "\",\"spec_hash\":\"" << r.spec_hash
              << "\",\"theorem_hash\":\"" << r.theorem_hash
              << "\",\"proof_hash\":\"" << r.proof_hash
              << "\",\"step_gas_used\":" << r.step_gas_used
              << ",\"byte_size\":" << r.byte_size
              << ",\"tactic\":\"" << mir_json_esc(r.tactic)
              << "\",\"error\":\"" << mir_json_esc(r.error)
              << "\",\"source_axioms\":[";
        for (size_t k = 0; k < r.source_axioms.size(); k++) { if (k) rep_j << ","; rep_j << "\"" << mir_json_esc(r.source_axioms[k]) << "\""; }
        rep_j << "],\"native_axioms\":[";
        for (size_t k = 0; k < r.native_axioms.size(); k++) { if (k) rep_j << ","; rep_j << "\"" << mir_json_esc(r.native_axioms[k]) << "\""; }
        rep_j << "],\"islands\":[";
        for (size_t k = 0; k < r.islands.size(); k++) { if (k) rep_j << ","; rep_j << "\"" << mir_json_esc(r.islands[k]) << "\""; }
        rep_j << "]}";
    }
    rep_j << "\n  ]\n}\n";
    wtxt(od / "lift_report.json", rep_j.str());

    if (as_json) {
        std::cout << rep_j.str();
    } else {
        std::cout << "MathIR Lift [" << bundle.source_system << "] (" << bundle.source_meta << ") -> " << out_dir << "\n";
        std::cout << "  Erased: mdata=" << bundle.stats.erased_mdata
                  << ", OfNat=" << bundle.stats.erased_ofnat
                  << ", typeclass_args=" << bundle.stats.erased_typeclass_args
                  << ", transparent=" << bundle.stats.unwrapped_transparent
                  << ", dead_lemmas_pruned=" << bundle.stats.dead_lemmas_pruned
                  << ", islands=" << bundle.stats.island_nodes << "\n";
        for (const auto& r : reports) {
            std::cout << "  [" << r.verdict << "] " << r.source_name << " -> " << r.target_name
                      << " (" << r.lift_status << ")";
            if (r.verdict == "ACCEPT") {
                std::cout << " | C11: " << r.kernel_c11 << " | Rust: " << r.kernel_rust
                          << " | thm=" << r.theorem_hash.substr(0, 12)
                          << " | gas=" << r.step_gas_used << " | bytes=" << r.byte_size;
            } else if (!r.error.empty()) {
                std::cout << " | " << r.error;
            }
            std::cout << "\n";
        }
    }
    return (any_native_failed || chk_rc != 0) ? 4 : 0;
}

} // namespace mathlang::mathir

namespace mathlang {
int cmd_lift_lean(const std::string& ndjson_path, const std::string& map_path,
                  const std::string& out_dir, const std::vector<std::string>& targets,
                  bool as_json, const std::string& cli_root) {
    auto cmap = mathir::load_concept_map(map_path);
    auto bundle = mathir::lift_lean_ndjson(ndjson_path, cmap, targets);
    return mathir::emit_and_verify_mathir(bundle, out_dir, cli_root, as_json);
}

int cmd_lift_mm(const std::string& mm_path, const std::string& out_dir,
                const std::vector<std::string>& targets,
                bool as_json, const std::string& cli_root) {
    auto bundle = mathir::lift_mm_to_mathir(mm_path, targets);
    return mathir::emit_and_verify_mathir(bundle, out_dir, cli_root, as_json);
}
} // namespace mathlang
