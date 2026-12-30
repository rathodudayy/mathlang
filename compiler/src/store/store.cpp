#include "mathlang.hpp"
#include "mathv_abi.h"
#include "sha256.hpp"
#include <algorithm>
#include <atomic>
#include <cctype>
#include <cstdlib>
#ifdef _WIN32
#include <process.h>
#else
#include <unistd.h>
#endif
#include <filesystem>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>

namespace fs = std::filesystem;

namespace mathlang {

static std::string read_text(const std::string& path) {
    std::ifstream f(path, std::ios::binary);
    if (!f) throw CompileError("cannot open file: " + path);
    std::ostringstream ss; ss << f.rdbuf(); return ss.str();
}
static std::vector<uint8_t> read_bytes(const std::string& path) {
    std::ifstream f(path, std::ios::binary);
    if (!f) throw CompileError("cannot open binary file: " + path);
    return std::vector<uint8_t>((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
}
static void write_bytes(const fs::path& path, const std::vector<uint8_t>& data) {
    fs::create_directories(path.parent_path());
    std::ofstream f(path, std::ios::binary);
    if (!f) throw CompileError("cannot write: " + path.string());
    f.write(reinterpret_cast<const char*>(data.data()), std::streamsize(data.size()));
}
static void write_text(const fs::path& path, const std::string& data) {
    fs::create_directories(path.parent_path());
    std::ofstream f(path, std::ios::binary);
    if (!f) throw CompileError("cannot write: " + path.string());
    f << data;
}
static std::string hex32(const uint8_t h[32]) {
    std::array<uint8_t, 32> a{}; std::memcpy(a.data(), h, 32); return Sha256::to_hex(a);
}

static std::string extract_json_string(const std::string& json, const std::string& key) {
    std::string pat = "\"" + key + "\": \"";
    auto p = json.find(pat);
    if (p == std::string::npos) return "";
    p += pat.size();
    auto e = json.find('"', p);
    return (e == std::string::npos) ? "" : json.substr(p, e - p);
}

static std::vector<std::string> extract_json_hex_array(const std::string& json, const std::string& key) {
    std::vector<std::string> out;
    std::string pat = "\"" + key + "\": [";
    auto p = json.find(pat);
    if (p == std::string::npos) return out;
    p += pat.size();
    auto e = json.find(']', p);
    if (e == std::string::npos) return out;
    std::string sub = json.substr(p, e - p);
    size_t i = 0;
    while ((i = sub.find('"', i)) != std::string::npos) {
        auto j = sub.find('"', i + 1);
        if (j == std::string::npos) break;
        out.push_back(sub.substr(i + 1, j - i - 1));
        i = j + 1;
    }
    return out;
}

static fs::path rcpt_path(const fs::path& store_root, const std::string& thm_hex) {
    return store_root / "rcpt" / thm_hex.substr(0, 2) / (thm_hex + ".json");
}

static int run_c11_inproc(
    const std::vector<uint8_t>& spec_b, const std::vector<uint8_t>& mpb_b,
    VerifyReceipt& r, uint8_t ax_out[1024][32], uint8_t dp_out[1024][32]);

static std::vector<std::string> compute_transitive_axioms(
    const fs::path& store_root,
    const std::string& self_thm_hex,
    const std::vector<std::string>& direct_axioms,
    const std::vector<std::string>& direct_deps) {
    std::set<std::string> ax_set(direct_axioms.begin(), direct_axioms.end());
    std::set<std::string> visited;
    std::vector<std::string> queue = direct_deps;
    while (!queue.empty()) {
        std::string dh = queue.back(); queue.pop_back();
        if (dh == self_thm_hex) {
            throw CompileError("CYCLE DETECTED: self-referential proof dependency in store for theorem hash " + self_thm_hex);
        }
        if (visited.count(dh)) continue;
        visited.insert(dh);
        fs::path rp = rcpt_path(store_root, dh);
        if (!fs::exists(rp)) {
            throw CompileError("missing verified dependency receipt in store for theorem hash " + dh);
        }
        std::string rjson = read_text(rp.string());
        if (extract_json_string(rjson, "verdict") != "ACCEPT") {
            throw CompileError("dependency theorem receipt is not ACCEPT: " + dh);
        }
        // Tamper-evident store check: re-hash AND re-verify the cached dependency .mspb/.mpb via libmathv-c!
        std::string d_spec_h = extract_json_string(rjson, "spec_hash");
        std::string d_thm_h  = extract_json_string(rjson, "theorem_hash");
        std::string d_prf_h  = extract_json_string(rjson, "proof_hash");
        if (d_thm_h != dh || d_spec_h.size() != 64 || d_prf_h.size() != 64) {
            throw CompileError("corrupted dependency receipt metadata in store for theorem hash " + dh);
        }
        fs::path d_spec_p = store_root / "spec" / d_spec_h.substr(0, 2) / (d_spec_h + ".mspb");
        fs::path d_mpb_p  = store_root / "mpb" / d_prf_h.substr(0, 2) / (d_prf_h + ".mpb");
        if (!fs::exists(d_spec_p) || !fs::exists(d_mpb_p)) {
            throw CompileError("missing cached .mspb/.mpb artifact in store for dependency " + dh);
        }
        std::vector<uint8_t> d_spec_b = read_bytes(d_spec_p.string());
        std::vector<uint8_t> d_mpb_b  = read_bytes(d_mpb_p.string());
        static uint8_t d_ax[1024][32], d_dp[1024][32];
        VerifyReceipt d_rc;
        if (run_c11_inproc(d_spec_b, d_mpb_b, d_rc, d_ax, d_dp) != MATHV_VERDICT_ACCEPT) {
            throw CompileError("TAMPER DETECTED: cached dependency proof failed libmathv-c re-verification: " + dh);
        }
        if (hex32(d_rc.spec_hash) != d_spec_h || hex32(d_rc.theorem_hash) != d_thm_h || hex32(d_rc.proof_hash) != d_prf_h) {
            throw CompileError("TAMPER DETECTED: cached dependency hash mismatch in store: " + dh);
        }
        std::vector<std::string> live_ax, live_dp;
        for (uint32_t i = 0; i < d_rc.axiom_hashes_len; i++) live_ax.push_back(hex32(d_rc.axiom_hashes[i]));
        for (uint32_t i = 0; i < d_rc.dependency_hashes_len; i++) live_dp.push_back(hex32(d_rc.dependency_hashes[i]));
        if (live_ax != extract_json_hex_array(rjson, "axiom_hashes") ||
            live_dp != extract_json_hex_array(rjson, "dependency_hashes")) {
            throw CompileError("TAMPER DETECTED: cached receipt axiom/dependency list disagrees with verified .mpb: " + dh);
        }
        for (const auto& a : live_ax) ax_set.insert(a);
        for (const auto& nd : live_dp) {
            if (!visited.count(nd)) queue.push_back(nd);
        }
    }
    return std::vector<std::string>(ax_set.begin(), ax_set.end());
}

static std::string receipt_to_json(
    const VerifyReceipt& r,
    const std::vector<std::string>& direct_ax,
    const std::vector<std::string>& direct_dp,
    const std::vector<std::string>& trans_ax,
    const std::string& rust_status) {
    std::ostringstream o;
    o << "{\n";
    o << "  \"verdict\": \"" << (r.verdict == MATHV_VERDICT_ACCEPT ? "ACCEPT" : "REJECT") << "\",\n";
    o << "  \"error_code\": " << r.error_code << ",\n";
    o << "  \"error_name\": \"" << mathv_error_name(r.error_code) << "\",\n";
    o << "  \"error_offset\": " << r.error_offset << ",\n";
    o << "  \"kernel_abi_version\": " << r.kernel_abi_version << ",\n";
    o << "  \"kernel_c11\": \"" << (r.verdict == MATHV_VERDICT_ACCEPT ? "ACCEPT" : "REJECT") << "\",\n";
    o << "  \"kernel_rust\": \"" << rust_status << "\",\n";
    o << "  \"spec_hash\": \"" << hex32(r.spec_hash) << "\",\n";
    o << "  \"theorem_hash\": \"" << hex32(r.theorem_hash) << "\",\n";
    o << "  \"proof_hash\": \"" << hex32(r.proof_hash) << "\",\n";
    auto dump_arr = [&](const char* k, const std::vector<std::string>& v) {
        o << "  \"" << k << "\": [";
        for (size_t i = 0; i < v.size(); i++) { if (i) o << ", "; o << "\"" << v[i] << "\""; }
        o << "]";
    };
    dump_arr("axiom_hashes", direct_ax); o << ",\n";
    dump_arr("dependency_hashes", direct_dp); o << ",\n";
    dump_arr("transitive_axiom_hashes", trans_ax); o << ",\n";
    o << "  \"step_gas_used\": " << r.step_gas_used << ",\n";
    o << "  \"byte_size\": " << r.byte_size << "\n";
    o << "}\n";
    return o.str();
}

static std::string maybe_cross_check_rust(
    const fs::path& cli_root, const std::vector<uint8_t>& spec_b, const std::vector<uint8_t>& mpb_b,
    const VerifyReceipt& rc_c, bool& out_diverged) {
    out_diverged = false;
#ifdef _WIN32
    fs::path rs_bin = cli_root / "kernel" / "mathv-rs" / "target" / "release" / "mathv-rs.exe";
    if (!fs::exists(rs_bin)) rs_bin = cli_root / "mathv-rs.exe";
#else
    fs::path rs_bin = cli_root / "kernel" / "mathv-rs" / "target" / "release" / "mathv-rs";
    if (!fs::exists(rs_bin)) rs_bin = cli_root / "mathv-rs";
#endif
    if (!fs::exists(rs_bin)) return "PENDING_INSTALL";
    static std::atomic<uint64_t> xc_seq{0};
#ifdef _WIN32
    uint64_t pid = static_cast<uint64_t>(_getpid());
#else
    uint64_t pid = static_cast<uint64_t>(getpid());
#endif
    std::string stem = "mathlang_xc_" + std::to_string(pid) + "_" + std::to_string(++xc_seq);
    fs::path ts = fs::temp_directory_path() / (stem + ".mspb");
    fs::path tm = fs::temp_directory_path() / (stem + ".mpb");
    write_bytes(ts, spec_b); write_bytes(tm, mpb_b);
    fs::path to = fs::temp_directory_path() / (stem + ".json");
    std::string cmd = "\"" + rs_bin.string() + "\" \"" + ts.string() + "\" \"" + tm.string() + "\" --json > \"" + to.string() + "\"";
#ifdef _WIN32
    cmd = "\"" + cmd + "\"";
#endif
    int rc_xc = std::system(cmd.c_str());
    if (rc_xc != 0 && !fs::exists(to)) { out_diverged = true; return "DIVERGED"; }
    std::string rj;
    if (fs::exists(to)) rj = read_text(to.string());
    std::error_code ec;
    fs::remove(ts, ec); fs::remove(tm, ec); fs::remove(to, ec);
    std::string rv = extract_json_string(rj, "verdict");
    if (rv != (rc_c.verdict == MATHV_VERDICT_ACCEPT ? "ACCEPT" : "REJECT")) { out_diverged = true; return "DIVERGED"; }
    if (extract_json_string(rj, "spec_hash") != hex32(rc_c.spec_hash) ||
        extract_json_string(rj, "theorem_hash") != hex32(rc_c.theorem_hash) ||
        extract_json_string(rj, "proof_hash") != hex32(rc_c.proof_hash)) {
        out_diverged = true; return "DIVERGED";
    }
    return rv;
}

static int run_c11_inproc(
    const std::vector<uint8_t>& spec_b, const std::vector<uint8_t>& mpb_b,
    VerifyReceipt& r, uint8_t ax_out[1024][32], uint8_t dp_out[1024][32]) {
    static std::vector<uint8_t> arena(16u * 1024u * 1024u);
    VerifyLimits lim = { 16u * 1024u * 1024u, 10000000ULL, 4096u, 0u, 16u * 1024u * 1024u };
    std::memset(&r, 0, sizeof(r));
    r.axiom_hashes = ax_out; r.axiom_hashes_cap = 1024;
    r.dependency_hashes = dp_out; r.dependency_hashes_cap = 1024;
    return mathv_verify(spec_b.data(), spec_b.size(), mpb_b.data(), mpb_b.size(),
                        0u, &lim, arena.data(), arena.size(), &r);
}

static void update_alias(const fs::path& ml_root, const std::string& name, const std::string& thm_hex) {
    fs::path ap = ml_root / "aliases.json";
    std::map<std::string, std::string> m;
    if (fs::exists(ap)) {
        std::string txt = read_text(ap.string());
        size_t i = 0;
        while ((i = txt.find('"', i)) != std::string::npos) {
            auto j = txt.find('"', i + 1); if (j == std::string::npos) break;
            std::string k = txt.substr(i + 1, j - i - 1);
            auto c = txt.find(':', j + 1); if (c == std::string::npos) break;
            auto q1 = txt.find('"', c + 1); if (q1 == std::string::npos) break;
            auto q2 = txt.find('"', q1 + 1); if (q2 == std::string::npos) break;
            m[k] = txt.substr(q1 + 1, q2 - q1 - 1);
            i = q2 + 1;
        }
    }
    m[name] = thm_hex;
    std::ostringstream o; o << "{\n";
    bool first = true;
    for (const auto& [k, v] : m) {
        if (!first) o << ",\n";
        first = false;
        o << "  \"" << k << "\": \"" << v << "\"";
    }
    o << "\n}\n";
    write_text(ap, o.str());
}

static fs::path resolve_import_path(const std::string& imp, const fs::path& cur_dir, const std::string& cli_root, const char* ext) {
    // Direct string path (e.g. "std/core/logic.mspec")
    std::vector<fs::path> cands;
    if (imp.find('/') != std::string::npos || imp.find('\\') != std::string::npos ||
        (imp.size() >= 5 && imp.find('.') != std::string::npos && (imp.ends_with(".mspec") || imp.ends_with(".math")))) {
        cands.push_back(cur_dir / imp);
        cands.push_back(fs::path(cli_root) / imp);
    } else {
        std::string rel = imp;
        std::replace(rel.begin(), rel.end(), '.', '/');
        rel += ext;
        cands.push_back(cur_dir / rel);
        cands.push_back(fs::path(cli_root) / rel);
    }
    for (const auto& c : cands) {
        if (fs::exists(c)) return fs::canonical(c);
    }
    throw CompileError("cannot resolve import '" + imp + "'");
}

static void load_spec_rec(const fs::path& path, const std::string& cli_root,
                          std::set<std::string>& visited, std::set<std::string>& in_stack, Program& merged) {
    std::string key = fs::canonical(path).string();
    if (in_stack.count(key)) {
        throw CompileError("circular spec import cycle detected involving '" + path.filename().string() + "'");
    }
    if (visited.count(key)) return;
    in_stack.insert(key);
    std::string txt = read_text(key);
    fs::path dir = fs::path(key).parent_path();
    // Pre-scan import directives anywhere in the spec (including single-line specs!)
    // so circular import cycles and inherited notations are caught BEFORE parsing this body.
    {
        size_t pos = 0;
        while (pos < txt.size()) {
            if (txt[pos] == '/' && pos + 1 < txt.size() && txt[pos + 1] == '/') {
                while (pos < txt.size() && txt[pos] != '\n') pos++;
                continue;
            }
            auto p = txt.find("import", pos);
            if (p == std::string::npos) break;
            bool wb_l = (p == 0 || (!std::isalnum((unsigned char)txt[p - 1]) && txt[p - 1] != '_'));
            size_t after = p + 6;
            bool wb_r = (after < txt.size() && std::isspace((unsigned char)txt[after]));
            if (!wb_l || !wb_r) { pos = p + 1; continue; }
            while (after < txt.size() && std::isspace((unsigned char)txt[after])) after++;
            if (after < txt.size() && txt[after] == '"') {
                size_t q2 = txt.find('"', after + 1);
                if (q2 != std::string::npos) {
                    std::string imp = txt.substr(after + 1, q2 - (after + 1));
                    load_spec_rec(resolve_import_path(imp, dir, cli_root, ".mspec"), cli_root, visited, in_stack, merged);
                    pos = q2 + 1;
                    continue;
                }
            }
            pos = p + 6;
        }
    }
    in_stack.erase(key);
    visited.insert(key);
    Program cur = parse_source_with_notations(txt, true, merged.notations);
    merged.module_name = cur.module_name;
    for (const auto& x : cur.sorts) merged.sorts.push_back(x);
    for (const auto& x : cur.notations) merged.notations.push_back(x);
    for (const auto& x : cur.terms) merged.terms.push_back(x);
    for (const auto& x : cur.defs) merged.defs.push_back(x);
    for (const auto& x : cur.axioms) merged.axioms.push_back(x);
    for (const auto& x : cur.theorems) merged.theorems.push_back(x);
}

Program load_spec_with_imports(const std::string& path, const std::string& cli_root) {
    Program merged; merged.is_spec = true;
    std::set<std::string> visited, in_stack;
    load_spec_rec(fs::path(path), cli_root, visited, in_stack, merged);
    return merged;
}

static void load_math_rec(const fs::path& path, const std::string& cli_root,
                          std::vector<NotationDecl> inherited,
                          std::set<std::string>& visited, Program& merged) {
    std::string key = fs::canonical(path).string();
    if (visited.count(key)) return;
    visited.insert(key);
    std::string txt = read_text(key);
    // Pre-scan any `.mspec` import lines to inherit math notations before parsing proof blocks!
    fs::path dir = fs::path(key).parent_path();
    std::istringstream iss(txt);
    std::string line;
    std::vector<std::string> math_imps;
    while (std::getline(iss, line)) {
        size_t s = line.find_first_not_of(" \t");
        if (s == std::string::npos) continue;
        if (line.compare(s, 7, "import ") == 0) {
            size_t q1 = line.find('"', s + 7);
            if (q1 != std::string::npos) {
                size_t q2 = line.find('"', q1 + 1);
                if (q2 != std::string::npos) {
                    std::string target = line.substr(q1 + 1, q2 - q1 - 1);
                    if (target.ends_with(".mspec")) {
                        Program sp = load_spec_with_imports(resolve_import_path(target, dir, cli_root, ".mspec").string(), cli_root);
                        for (const auto& nd : sp.notations) {
                            bool dup = false;
                            for (const auto& ex : inherited) if (ex.fixity == nd.fixity && ex.symbol == nd.symbol && ex.close_symbol == nd.close_symbol) { dup = true; break; }
                            if (!dup) inherited.push_back(nd);
                        }
                    } else if (target.ends_with(".math")) {
                        math_imps.push_back(target);
                    }
                }
            }
        }
    }
    for (const auto& imp : math_imps) {
        load_math_rec(resolve_import_path(imp, dir, cli_root, ".math"), cli_root, inherited, visited, merged);
    }
    Program raw = parse_source_with_notations(txt, false, inherited);
    for (const auto& x : raw.structs) merged.structs.push_back(x);
    for (const auto& x : raw.funcs) merged.funcs.push_back(x);
    for (const auto& x : raw.proofs) merged.proofs.push_back(x);
}

Program load_math_with_imports(const std::string& path, const std::string& cli_root,
                               const std::vector<NotationDecl>& inherited) {
    Program merged; merged.is_spec = false;
    std::set<std::string> visited;
    load_math_rec(fs::path(path), cli_root, inherited, visited, merged);
    return merged;
}

int cmd_check_file(const std::string& math_path, const std::string& spec_path,
                   const std::string& ml_dir, bool as_json, const std::string& cli_root) {
    Program spec = load_spec_with_imports(spec_path, cli_root);
    typecheck_program(spec);
    Program pprog = parse_source_with_notations(read_text(math_path), false, spec.notations);
    if (pprog.proofs.empty()) throw CompileError("no proof declarations found in " + math_path);
    // Copy notations from spec into proof prog awareness only via passing spec to elaborator
    fs::path ml_root(ml_dir);
    fs::path store_root = ml_root / "store";
    int overall = 0;

    for (const auto& pr : pprog.proofs) {
        ElaboratedProof ep = elaborate_proof(spec, pprog, pr);
        static uint8_t ax_out[1024][32], dp_out[1024][32];
        VerifyReceipt r;
        int verdict = run_c11_inproc(ep.msp1_bytes, ep.mpb1_bytes, r, ax_out, dp_out);
        bool diverged = false;
        std::string rs_status = maybe_cross_check_rust(fs::path(cli_root), ep.msp1_bytes, ep.mpb1_bytes, r, diverged);
        if (diverged) { std::cerr << "KERNEL DIVERGENCE on " << pr.name << "\n"; return 5; }
        if (verdict != MATHV_VERDICT_ACCEPT) {
            std::cerr << "REJECT " << pr.name << ": " << mathv_error_name(r.error_code)
                      << " at offset " << r.error_offset << "\n";
            return 4;
        }
        std::vector<std::string> dax, ddp;
        for (uint32_t i = 0; i < r.axiom_hashes_len; i++) dax.push_back(hex32(r.axiom_hashes[i]));
        for (uint32_t i = 0; i < r.dependency_hashes_len; i++) ddp.push_back(hex32(r.dependency_hashes[i]));

        // Compute transitive axiom closure strictly inside the store from verified dependency receipts!
        std::string shx = hex32(r.spec_hash), thx = hex32(r.theorem_hash), phx = hex32(r.proof_hash);
        std::vector<std::string> tax = compute_transitive_axioms(store_root, thx, dax, ddp);

        // Persist immutable content-addressed artifacts ONLY after ACCEPT + acyclic verified deps
        write_bytes(store_root / "spec" / shx.substr(0, 2) / (shx + ".mspb"), ep.msp1_bytes);
        write_bytes(store_root / "mpb" / phx.substr(0, 2) / (phx + ".mpb"), ep.mpb1_bytes);
        std::string rjson = receipt_to_json(r, dax, ddp, tax, rs_status);
        // Never overwrite an already-verified immutable receipt for the same theorem hash
        if (!fs::exists(rcpt_path(store_root, thx))) {
            write_text(rcpt_path(store_root, thx), rjson);
        }
        update_alias(ml_root, pr.name, thx);

        if (as_json) std::cout << rjson;
        else {
            std::cout << "ACCEPT " << pr.name
                      << " | C11: ACCEPT | Rust: " << rs_status
                      << " | thm=" << thx.substr(0, 12)
                      << " | direct_ax=" << dax.size()
                      << " | direct_deps=" << ddp.size()
                      << " | trans_ax=" << tax.size()
                      << " | gas=" << r.step_gas_used
                      << " | bytes=" << r.byte_size
                      << " (raw=" << ep.raw_proof_bytes_no_dag
                      << ", store=" << ep.store_expr_count
                      << ", load=" << ep.load_expr_count << ")\n";
        }
    }
    return overall;
}

int cmd_verify_direct(const std::string& spec_path, const std::string& mpb_path,
                      bool as_json, const std::string& cli_root) {
    std::vector<uint8_t> spec_b;
    if (spec_path.size() >= 6 && spec_path.compare(spec_path.size() - 6, 6, ".mspec") == 0) {
        Program sp = load_spec_with_imports(spec_path, cli_root);
        typecheck_program(sp);
        spec_b = compile_spec_to_msp1(sp).msp1_bytes;
    } else {
        spec_b = read_bytes(spec_path);
    }
    std::vector<uint8_t> mpb_b = read_bytes(mpb_path);
    static uint8_t ax_out[1024][32], dp_out[1024][32];
    VerifyReceipt r;
    int verdict = run_c11_inproc(spec_b, mpb_b, r, ax_out, dp_out);
    bool diverged = false;
    std::string rs_status = maybe_cross_check_rust(fs::path(cli_root), spec_b, mpb_b, r, diverged);
    if (diverged) { std::cerr << "KERNEL DIVERGENCE!\n"; return 5; }
    std::vector<std::string> dax, ddp;
    for (uint32_t i = 0; i < r.axiom_hashes_len; i++) dax.push_back(hex32(r.axiom_hashes[i]));
    for (uint32_t i = 0; i < r.dependency_hashes_len; i++) ddp.push_back(hex32(r.dependency_hashes[i]));
    if (as_json) std::cout << receipt_to_json(r, dax, ddp, {}, rs_status);
    else std::cout << (verdict == MATHV_VERDICT_ACCEPT ? "ACCEPT" : "REJECT")
                   << " (" << mathv_error_name(r.error_code) << ") offset=" << r.error_offset
                   << " | C11: " << (verdict == MATHV_VERDICT_ACCEPT ? "ACCEPT" : "REJECT")
                   << " | Rust: " << rs_status
                   << " | gas=" << r.step_gas_used << " | bytes=" << r.byte_size << "\n";
    return (verdict == MATHV_VERDICT_ACCEPT) ? 0 : 4;
}

} // namespace mathlang
