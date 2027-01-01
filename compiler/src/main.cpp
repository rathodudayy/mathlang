#include "mathlang.hpp"
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>

using namespace mathlang;

static std::string read_file(const std::string& path) {
    std::ifstream f(path, std::ios::binary);
    if (!f) throw CompileError("cannot open file: " + path);
    std::ostringstream ss; ss << f.rdbuf();
    return ss.str();
}

static bool ends_with(const std::string& s, const std::string& suf) {
    return s.size() >= suf.size() && s.compare(s.size() - suf.size(), suf.size(), suf) == 0;
}

static std::string find_cli_root(const char* argv0) {
    namespace fs = std::filesystem;
    fs::path p = fs::absolute(fs::path(argv0)).parent_path();
    for (int i = 0; i < 4; i++) {
        if (fs::exists(p / "compiler" / "src" / "codegen_c" / "runtime" / "mathrt.h")) return p.string();
        if (fs::exists(p / "std" / "core" / "logic.mspec")) return p.string();
        if (p.has_parent_path()) p = p.parent_path();
    }
    return fs::current_path().string();
}

static void print_help() {
    std::cout << "MathLang CLI v0.3.0\n"
              << "  math run <file.math> [--bench]\n"
              << "  math build <file.math> -o <out>\n"
              << "  math check <file.math> --spec <file.mspec> [--store <dir>] [--json]\n"
              << "  math spine <file.math> --spec <file.mspec> [--target <thm>] [--out <file>] [--store <dir>] [--lock <reviews.lock.json>]\n"
              << "  math review status|approve <receipt.json|bundle_dir> [--lock <reviews.lock.json>] [--reviewer <name>] [--note <text>] [--target <thm>] [--json]\n"
              << "  math verify <spec.mspec|spec.mspb> <proof.mpb> [--json]\n"
              << "  math verify-bundle <bundle_dir> [--json]\n"
              << "  math disasm <proof.mpb> [spec.mspb]\n"
              << "  math export <file.mspec|.math> --latex|--mathml|--studio-schema|--mathjson [--target <thm>]\n"
              << "  math from-mathjson <expr.json> --spec <file.mspec>\n"
              << "  math hash <file.mspec> [--target <thm>] [--json]\n"
              << "  math import-mm <file.mm> --out <dir> [--limit N]\n"
              << "  math notebook emit|run|check|bundle <file.mnb> [-o <dir>] [--store <dir>] [--json]\n"
              << "  math lift-lean <export.ndjson> --map <map.json> --out <dir> [--targets a,b,...] [--json]\n"
              << "  math lift-mm <slice.mm> --out <dir> [--targets id,idi,...] [--json]\n"
              << "  math studio [--port 8765]\n"
              << "  math test\n"
              << "  math --version | --help\n";
}

int main(int argc, char** argv) {
    if (argc < 2) {
        print_help();
        return 1;
    }
    std::string cmd = argv[1];
    if (cmd == "--help" || cmd == "-h" || cmd == "help") { print_help(); return 0; }
    if (cmd == "--version" || cmd == "-v" || cmd == "version") { std::cout << "MathLang v0.3.0\n"; return 0; }
    std::string cli_root = find_cli_root(argv[0]);
    std::string mathrt_dir = (std::filesystem::path(cli_root) / "compiler" / "src" / "codegen_c" / "runtime").string();

    try {
        if (cmd == "run") {
            if (argc < 3) throw CompileError("usage: math run <file.math> [--bench]");
            bool bench = (argc >= 4 && std::string(argv[3]) == "--bench");
            Program p = load_math_with_imports(argv[2], cli_root);
            typecheck_program(p);
            return run_mathvm(p, bench);
        }
        if (cmd == "build") {
            if (argc < 5 || std::string(argv[3]) != "-o") throw CompileError("usage: math build <file.math> -o <out>");
            Program p = load_math_with_imports(argv[2], cli_root);
            typecheck_program(p);
            return build_native_c11(p, argv[4], mathrt_dir);
        }
        if (cmd == "check") {
            if (argc < 3) throw CompileError("usage: math check <file.math> --spec <file.mspec> [--store <dir>] [--json]");
            std::string math_path = argv[2], spec_path, store_dir = ".mathlang";
            bool as_json = false;
            for (int i = 3; i < argc; i++) {
                std::string a = argv[i];
                if (a == "--spec" && i + 1 < argc) spec_path = argv[++i];
                else if (a == "--store" && i + 1 < argc) store_dir = argv[++i];
                else if (a == "--json") as_json = true;
                else throw CompileError("unknown flag: " + a);
            }
            if (spec_path.empty()) throw CompileError("missing --spec <file.mspec>");
            return cmd_check_file(math_path, spec_path, store_dir, as_json, cli_root);
        }
        if (cmd == "spine") {
            if (argc < 3) throw CompileError("usage: math spine <file.math> --spec <file.mspec> [--target <thm>] [--out <file>] [--store <dir>] [--lock <reviews.lock.json>]");
            std::string math_path = argv[2], spec_path, target_thm, out_path, store_dir, lock_path;
            for (int i = 3; i < argc; i++) {
                std::string a = argv[i];
                if (a == "--spec" && i + 1 < argc) spec_path = argv[++i];
                else if (a == "--target" && i + 1 < argc) target_thm = argv[++i];
                else if ((a == "--out" || a == "-o") && i + 1 < argc) out_path = argv[++i];
                else if (a == "--store" && i + 1 < argc) store_dir = argv[++i];
                else if (a == "--lock" && i + 1 < argc) lock_path = argv[++i];
                else throw CompileError("unknown flag: " + a);
            }
            if (spec_path.empty()) throw CompileError("missing --spec <file.mspec>");
            return cmd_spine(math_path, spec_path, target_thm, out_path, store_dir, lock_path, cli_root);
        }
        if (cmd == "review") {
            if (argc < 4) throw CompileError("usage: math review status|approve <receipt.json|bundle_dir> [--lock <reviews.lock.json>] [--reviewer <name>] [--note <text>] [--target <thm>] [--json]");
            std::string sub = argv[2], tpath = argv[3], lock_path, reviewer, note, target_thm;
            bool as_json = false;
            for (int i = 4; i < argc; i++) {
                std::string a = argv[i];
                if (a == "--lock" && i + 1 < argc) lock_path = argv[++i];
                else if (a == "--reviewer" && i + 1 < argc) reviewer = argv[++i];
                else if (a == "--note" && i + 1 < argc) note = argv[++i];
                else if (a == "--target" && i + 1 < argc) target_thm = argv[++i];
                else if (a == "--json") as_json = true;
                else throw CompileError("unknown flag: " + a);
            }
            return cmd_review(sub, tpath, lock_path, reviewer, note, target_thm, as_json, cli_root);
        }
        if (cmd == "verify") {
            if (argc < 4) throw CompileError("usage: math verify <spec.mspec|spec.mspb> <proof.mpb> [--json]");
            bool as_json = (argc >= 5 && std::string(argv[4]) == "--json");
            return cmd_verify_direct(argv[2], argv[3], as_json, cli_root);
        }
        if (cmd == "verify-bundle") {
            if (argc < 3) throw CompileError("usage: math verify-bundle <bundle_dir> [--json]");
            bool as_json = (argc >= 4 && std::string(argv[3]) == "--json");
            return cmd_verify_bundle(argv[2], as_json, cli_root);
        }
        if (cmd == "disasm") {
            if (argc < 3) throw CompileError("usage: math disasm <proof.mpb> [spec.mspb]");
#ifdef _WIN32
            std::filesystem::path bin = std::filesystem::path(cli_root) / "kernel" / "mpb-disasm" / "build" / "mpb-disasm.exe";
            if (!std::filesystem::exists(bin)) bin = std::filesystem::path(cli_root) / "mpb-disasm.exe";
#else
            std::filesystem::path bin = std::filesystem::path(cli_root) / "kernel" / "mpb-disasm" / "build" / "mpb-disasm";
            if (!std::filesystem::exists(bin)) bin = std::filesystem::path(cli_root) / "mpb-disasm";
#endif
            std::string scmd = "\"" + bin.string() + "\"";
            for (int i = 2; i < argc; i++) scmd += " \"" + std::string(argv[i]) + "\"";
#ifdef _WIN32
            scmd = "\"" + scmd + "\"";
#endif
            return std::system(scmd.c_str());
        }
        if (cmd == "export") {
            if (argc < 4) throw CompileError("usage: math export <file> --latex|--mathml|--studio-schema|--mathjson [--target <thm>]");
            std::string path = argv[2], mode = argv[3], target_thm;
            for (int i = 4; i < argc; i++) {
                std::string a = argv[i];
                if (a == "--target" && i + 1 < argc) target_thm = argv[++i];
                else throw CompileError("unknown flag: " + a);
            }
            Program p = ends_with(path, ".mspec")
                ? load_spec_with_imports(path, cli_root)
                : load_math_with_imports(path, cli_root);
            typecheck_program(p);
            if (mode == "--latex") std::cout << export_latex(p);
            else if (mode == "--mathml") std::cout << export_mathml_html(p);
            else if (mode == "--studio-schema") std::cout << export_studio_schema_json(p, target_thm);
            else if (mode == "--mathjson") std::cout << export_mathjson_json(p);
            else throw CompileError("unknown export mode: " + mode);
            return 0;
        }
        if (cmd == "from-mathjson") {
            if (argc < 5 || std::string(argv[3]) != "--spec") throw CompileError("usage: math from-mathjson <expr.json> --spec <file.mspec>");
            Program spec = load_spec_with_imports(argv[4], cli_root);
            typecheck_program(spec);
            std::cout << translate_from_mathjson(read_file(argv[2]), spec) << "\n";
            return 0;
        }
        if (cmd == "hash") {
            if (argc < 3) throw CompileError("usage: math hash <file.mspec> [--target <thm>] [--json]");
            bool as_json = false;
            std::string target_thm;
            for (int i = 3; i < argc; i++) {
                std::string a = argv[i];
                if (a == "--json") as_json = true;
                else if (a == "--target" && i + 1 < argc) target_thm = argv[++i];
                else throw CompileError("unknown flag: " + a);
            }
            Program spec = load_spec_with_imports(argv[2], cli_root);
            typecheck_program(spec);
            auto h = compute_spec_hashes(spec, target_thm);
            if (as_json) {
                std::cout << "{\n  \"spec_hash\": \"" << h.spec_hash_hex
                          << "\",\n  \"target_theorem\": \"" << h.target_theorem
                          << "\",\n  \"theorem_spec_hashes\": {\n";
                for (size_t i = 0; i < h.theorem_spec_hashes.size(); i++) {
                    if (i) std::cout << ",\n";
                    std::cout << "    \"" << h.theorem_spec_hashes[i].first << "\": \"" << h.theorem_spec_hashes[i].second << "\"";
                }
                std::cout << "\n  },\n  \"declarations\": [\n";
                for (size_t i = 0; i < h.entries.size(); i++) {
                    if (i) std::cout << ",\n";
                    std::cout << "    {\"kind\": \"" << h.entries[i].kind << "\", \"name\": \"" << h.entries[i].name
                              << "\", \"hash\": \"" << h.entries[i].hex << "\"}";
                }
                std::cout << "\n  ]\n}\n";
            } else {
                std::cout << "SPEC " << h.spec_hash_hex << "\n";
                for (const auto& e : h.entries) std::cout << e.kind << " " << e.name << " " << e.hex << "\n";
            }
            return 0;
        }
        if (cmd == "import-mm") {
            if (argc < 3) throw CompileError("usage: math import-mm <file.mm> --out <dir> [--limit N]");
            std::string mm_path = argv[2], out_dir = "imported_mm";
            size_t limit = 0;
            for (int i = 3; i < argc; i++) {
                std::string a = argv[i];
                if (a == "--out" && i + 1 < argc) out_dir = argv[++i];
                else if (a == "--limit" && i + 1 < argc) limit = size_t(std::stoull(argv[++i]));
                else throw CompileError("unknown flag: " + a);
            }
            return cmd_import_mm(mm_path, out_dir, limit, cli_root);
        }
        if (cmd == "notebook") {
            if (argc < 4) throw CompileError("usage: math notebook emit|run|check|bundle <file.mnb> [-o <dir>] [--store <dir>] [--json]");
            std::string sub = argv[2], nb_path = argv[3], out_dir, store_dir = ".mathlang";
            bool as_json = false;
            for (int i = 4; i < argc; i++) {
                std::string a = argv[i];
                if ((a == "-o" || a == "--out" || a == "--out-dir") && i + 1 < argc) out_dir = argv[++i];
                else if (a == "--store" && i + 1 < argc) store_dir = argv[++i];
                else if (a == "--json") as_json = true;
                else throw CompileError("unknown flag: " + a);
            }
            return cmd_notebook(sub, nb_path, out_dir, store_dir, as_json, cli_root);
        }
        if (cmd == "lift-lean") {
            if (argc < 3) throw CompileError("usage: math lift-lean <export.ndjson> --map <map.json> --out <dir> [--targets a,b,...] [--json]");
            std::string nd = argv[2], map_p = (std::filesystem::path(cli_root) / "bridges" / "lean_to_mathlang.map.json").string(), out_d = "lifted_lean";
            std::vector<std::string> targets; bool as_json = false;
            for (int i = 3; i < argc; i++) {
                std::string a = argv[i];
                if (a == "--map" && i + 1 < argc) map_p = argv[++i];
                else if ((a == "--out" || a == "-o") && i + 1 < argc) out_d = argv[++i];
                else if (a == "--targets" && i + 1 < argc) {
                    std::istringstream ts(argv[++i]); std::string tk;
                    while (std::getline(ts, tk, ',')) if (!tk.empty()) targets.push_back(tk);
                } else if (a == "--json") as_json = true;
                else throw CompileError("unknown flag: " + a);
            }
            return cmd_lift_lean(nd, map_p, out_d, targets, as_json, cli_root);
        }
        if (cmd == "lift-mm") {
            if (argc < 3) throw CompileError("usage: math lift-mm <slice.mm> --out <dir> [--targets id,idi,...] [--json]");
            std::string mm_p = argv[2], out_d = "lifted_mm";
            std::vector<std::string> targets; bool as_json = false;
            for (int i = 3; i < argc; i++) {
                std::string a = argv[i];
                if ((a == "--out" || a == "-o") && i + 1 < argc) out_d = argv[++i];
                else if (a == "--targets" && i + 1 < argc) {
                    std::istringstream ts(argv[++i]); std::string tk;
                    while (std::getline(ts, tk, ',')) if (!tk.empty()) targets.push_back(tk);
                } else if (a == "--json") as_json = true;
                else throw CompileError("unknown flag: " + a);
            }
            return cmd_lift_mm(mm_p, out_d, targets, as_json, cli_root);
        }
        if (cmd == "studio") {
            std::string port = "8765";
            for (int i = 2; i < argc; i++) {
                std::string a = argv[i];
                if (a == "--port" && i + 1 < argc) port = argv[++i];
                else if (a.rfind("--port=", 0) == 0) port = a.substr(7);
                else throw CompileError("unknown flag: " + a);
            }
            if (port.empty()) throw CompileError("invalid --port");
            for (char c : port) if (c < '0' || c > '9') throw CompileError("invalid --port (digits only)");
            std::filesystem::path srv = std::filesystem::path(cli_root) / "studio" / "server.js";
            if (!std::filesystem::exists(srv)) throw CompileError("missing studio server: " + srv.string());
            std::string exe_abs = std::filesystem::absolute(argv[0]).string();
            std::string scmd = "node \"" + srv.string() + "\" --port " + port + " --math \"" + exe_abs + "\"";
#ifdef _WIN32
            scmd = "\"" + scmd + "\"";
#endif
            return std::system(scmd.c_str());
        }
        if (cmd == "test") {
            namespace fs = std::filesystem;
            const char* suites[] = {
                "tests/legacy_exploits/run_exploits.js",
                "tests/kernel_fuzz/run_phase1_tests.js",
                "tests/kernel_fuzz/dual_c_rs.js",
                "tests/lang_tests/run_phase2_tests.js",
                "tests/proof_tests/run_phase3_tests.js",
                "tests/gps_tests/run_phase4_tests.js",
                "tests/algebra_tests/run_release_tests.js",
                "tests/qa_suite/run_qa.js",
                "examples/imported_mm/verify_imported_mm.js",
                "tests/notebook_tests/run_v02_tests.js",
                "tests/mathir_tests/lift_audit.js",
                "tests/studio_tests/run_phase5_tests.js",
                "tests/spine_tests/run_pillar1_tests.js",
                "tests/order_tests/run_pillar2_tests.js",
            };
            for (const char* s : suites) {
                fs::path sp = fs::path(cli_root) / s;
                if (!fs::exists(sp)) continue;
                std::cout << "\n=== Running " << s << " ===\n";
                int rc = std::system(("node \"" + sp.string() + "\"").c_str());
                if (rc != 0) return 1;
            }
            return 0;
        }
        throw CompileError("unknown command '" + cmd + "' (run 'math --help' for usage)");
    } catch (const CompileError& e) {
        std::string msg = e.what();
        std::cerr << "COMPILE ERROR: " << msg << "\n";
        if (msg.find("implicit juxtaposition") != std::string::npos) {
            std::cerr << "HINT: MathLang forbids implicit multiplication; write explicit '*', e.g. '2 * x'.\n";
        } else if (msg.find("missing verified dependency receipt") != std::string::npos) {
            std::cerr << "HINT: Run 'math check' on the imported dependency .math file into the same --store first.\n";
        } else if (msg.find("cannot open file:") != std::string::npos) {
            std::cerr << "HINT: Check the file path relative to your current working directory.\n";
        } else if (msg.find("CYCLE DETECTED") != std::string::npos) {
            std::cerr << "HINT: Prove the theorem directly without referencing a theorem of identical structural hash.\n";
        }
        return 1;
    } catch (const std::exception& e) {
        std::cerr << "ERROR: " << e.what() << "\n";
        return 1;
    }
}
