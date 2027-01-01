#include "mathlang.hpp"
#include "mathv_abi.h"
#include "sha256.hpp"
#include <algorithm>
#include <atomic>
#include <cctype>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#ifdef _WIN32
#include <io.h>
#include <fcntl.h>
#include <process.h>
#define nb_dup _dup
#define nb_dup2 _dup2
#define nb_close _close
#define nb_fileno _fileno
#define nb_getpid _getpid
#else
#include <unistd.h>
#include <fcntl.h>
#define nb_dup dup
#define nb_dup2 dup2
#define nb_close close
#define nb_fileno fileno
#define nb_getpid getpid
#endif

namespace fs = std::filesystem;

namespace mathlang {

static std::string nb_read_text(const std::string& path) {
    std::ifstream f(path, std::ios::binary);
    if (!f) throw CompileError("cannot open notebook: " + path);
    std::ostringstream ss; ss << f.rdbuf(); return ss.str();
}
static void nb_write_text(const fs::path& p, const std::string& s) {
    if (p.has_parent_path()) fs::create_directories(p.parent_path());
    std::ofstream f(p, std::ios::binary);
    if (!f) throw CompileError("cannot write file: " + p.string());
    f << s;
}
static void nb_copy_file(const fs::path& src, const fs::path& dst) {
    if (dst.has_parent_path()) fs::create_directories(dst.parent_path());
    fs::copy_file(src, dst, fs::copy_options::overwrite_existing);
}
static std::string nb_trim(const std::string& s) {
    size_t a = 0, b = s.size();
    while (a < b && std::isspace(static_cast<unsigned char>(s[a]))) a++;
    while (b > a && std::isspace(static_cast<unsigned char>(s[b - 1]))) b--;
    return s.substr(a, b - a);
}
static std::string nb_strip_semi(const std::string& s) {
    std::string t = nb_trim(s);
    if (!t.empty() && t.back() == ';') { t.pop_back(); t = nb_trim(t); }
    return t;
}
static std::string nb_strip_comment(const std::string& line) {
    bool in_q = false;
    for (size_t i = 0; i < line.size(); i++) {
        if (line[i] == '"' && (i == 0 || line[i - 1] != '\\')) in_q = !in_q;
        if (!in_q && line[i] == '/' && i + 1 < line.size() && line[i + 1] == '/') return line.substr(0, i);
    }
    return line;
}
static std::string nb_json_esc(const std::string& s) {
    std::string o; o.reserve(s.size() + 8);
    for (unsigned char c : s) {
        if (c == '\\') o += "\\\\";
        else if (c == '"') o += "\\\"";
        else if (c == '\n') o += "\\n";
        else if (c == '\r') o += "\\r";
        else if (c == '\t') o += "\\t";
        else if (c < 0x20) {
            static const char H[] = "0123456789abcdef";
            o += "\\u00"; o.push_back(H[c >> 4]); o.push_back(H[c & 15]);
        } else o.push_back(static_cast<char>(c));
    }
    return o;
}
static std::string nb_html_esc(const std::string& s) {
    std::string o; o.reserve(s.size() + 8);
    for (char c : s) {
        if (c == '&') o += "&amp;";
        else if (c == '<') o += "&lt;";
        else if (c == '>') o += "&gt;";
        else if (c == '"') o += "&quot;";
        else if (c == '\'') o += "&#39;";
        else o.push_back(c);
    }
    return o;
}
static std::string nb_json_str_field(const std::string& json, const std::string& key) {
    std::string pat = "\"" + key + "\"";
    auto p = json.find(pat);
    if (p == std::string::npos) return "";
    p = json.find(':', p + pat.size());
    if (p == std::string::npos) return "";
    p = json.find('"', p + 1);
    if (p == std::string::npos) return "";
    auto q = json.find('"', p + 1);
    if (q == std::string::npos) return "";
    return json.substr(p + 1, q - p - 1);
}
static std::string nb_ident_chars(const std::string& s) {
    std::string o;
    for (char c : s) {
        if (std::isalnum(static_cast<unsigned char>(c)) || c == '_') o.push_back(c);
        else o.push_back('_');
    }
    return o;
}

// =========================================================================
// Notebook AST
// =========================================================================
struct NBDefine {
    int line = 0;
    std::string name;
    std::vector<std::string> params;
    std::string expr; // may include "A if C else B"
};
struct NBCompute {
    int line = 0;
    std::string expr;
};
struct NBTest {
    int line = 0;
    std::string var;
    std::string lo;
    std::string hi;
    std::string cond;
};
struct NBProveStep {
    int line = 0;
    std::string expr;
    std::string hint; // optional trailing "(note)" or "(by lemma)"
};
struct NBProve {
    int line = 0;
    std::string name;
    std::vector<std::pair<std::string, std::string>> binders; // (var, explicit_sort_or_empty)
    std::string lhs;
    std::string rhs;
    std::vector<NBProveStep> steps;
};
struct NotebookDoc {
    std::string name = "notebook";
    std::vector<std::string> uses; // e.g. "std.gps.chamber" or "std/gps/chamber.mspec"
    std::vector<NBDefine> defines;
    std::vector<NBCompute> computes;
    std::vector<NBTest> tests;
    std::vector<NBProve> proves;
};

static std::string use_to_mspec_path(const std::string& u) {
    std::string s = nb_trim(u);
    if (s.size() >= 2 && s.front() == '"' && s.back() == '"') s = s.substr(1, s.size() - 2);
    if (s.find('/') != std::string::npos || s.find('\\') != std::string::npos ||
        (s.size() >= 6 && s.substr(s.size() - 6) == ".mspec")) {
        return s;
    }
    std::replace(s.begin(), s.end(), '.', '/');
    return s + ".mspec";
}

// Split top-level "lhs = rhs" (ignoring ==, !=, <=, >=, and parens)
static bool split_top_eq(const std::string& s, std::string& lhs, std::string& rhs) {
    int depth = 0;
    for (size_t i = 0; i < s.size(); i++) {
        char c = s[i];
        if (c == '(' || c == '[') depth++;
        else if (c == ')' || c == ']') depth--;
        else if (depth == 0 && c == '=') {
            char prev = i > 0 ? s[i - 1] : 0;
            char next = i + 1 < s.size() ? s[i + 1] : 0;
            if (prev == '=' || prev == '!' || prev == '<' || prev == '>' || next == '=') continue;
            lhs = nb_trim(s.substr(0, i));
            rhs = nb_trim(s.substr(i + 1));
            return !lhs.empty() && !rhs.empty();
        }
    }
    return false;
}

// Split optional trailing "(hint)" from a prove step line if it doesn't belong to a function call
static void split_step_hint(const std::string& raw, std::string& expr_out, std::string& hint_out) {
    std::string s = nb_strip_semi(raw);
    hint_out.clear();
    if (!s.empty() && s.back() == ')') {
        int depth = 0;
        size_t open = std::string::npos;
        for (size_t i = s.size(); i > 0; i--) {
            char c = s[i - 1];
            if (c == ')') depth++;
            else if (c == '(') {
                depth--;
                if (depth == 0) { open = i - 1; break; }
            }
        }
        if (open != std::string::npos && open > 0) {
            // Check char immediately before '(' is whitespace (not identifier or operator)
            bool space_before = std::isspace(static_cast<unsigned char>(s[open - 1])) != 0;
            std::string before = nb_trim(s.substr(0, open));
            std::string inside = nb_trim(s.substr(open + 1, s.size() - open - 2));
            bool ends_op = before.empty() || std::string("+-*/^=,(").find(before.back()) != std::string::npos;
            if (space_before && !ends_op && !inside.empty()) {
                expr_out = before;
                hint_out = inside;
                return;
            }
        }
    }
    expr_out = s;
}

static bool split_top_range(const std::string& s, std::string& lo, std::string& hi) {
    int depth = 0;
    for (size_t i = 0; i + 1 < s.size(); i++) {
        char c = s[i];
        if (c == '(' || c == '[') depth++;
        else if (c == ')' || c == ']') depth--;
        else if (depth == 0 && c == '.' && s[i + 1] == '.') {
            lo = nb_trim(s.substr(0, i));
            hi = nb_trim(s.substr(i + 2));
            return !lo.empty() && !hi.empty();
        }
    }
    return false;
}

static NotebookDoc parse_notebook(const std::string& src) {
    NotebookDoc doc;
    std::vector<std::string> raw_lines;
    {
        std::istringstream iss(src);
        std::string l;
        while (std::getline(iss, l)) {
            if (!l.empty() && l.back() == '\r') l.pop_back();
            raw_lines.push_back(l);
        }
    }

    bool in_prove = false;
    for (size_t i = 0; i < raw_lines.size(); i++) {
        int lno = static_cast<int>(i + 1);
        std::string clean = nb_strip_comment(raw_lines[i]);
        std::string t = nb_trim(clean);
        if (t.empty()) { continue; }

        if (in_prove && t[0] == '=') {
            NBProveStep st; st.line = lno;
            split_step_hint(t.substr(1), st.expr, st.hint);
            if (st.expr.empty()) throw CompileError("empty step expression in prove block", {lno, 1});
            doc.proves.back().steps.push_back(std::move(st));
            continue;
        }
        in_prove = false;

        if (t.rfind("notebook ", 0) == 0) {
            doc.name = nb_strip_semi(t.substr(9));
            if (doc.name.empty()) throw CompileError("empty notebook name", {lno, 1});
            continue;
        }
        if (t.rfind("use ", 0) == 0) {
            std::string u = nb_strip_semi(t.substr(4));
            if (u.empty()) throw CompileError("empty 'use' import", {lno, 1});
            doc.uses.push_back(u);
            continue;
        }
        if (t.rfind("define ", 0) == 0) {
            std::string rest = nb_strip_semi(t.substr(7));
            auto lp = rest.find('(');
            auto rp = rest.find(')', lp == std::string::npos ? 0 : lp + 1);
            std::string lhs_part, rhs_part;
            if (!split_top_eq(rest, lhs_part, rhs_part))
                throw CompileError("define requires '=': " + t, {lno, 1});
            NBDefine d; d.line = lno; d.expr = rhs_part;
            if (lp != std::string::npos && rp != std::string::npos && rp < lhs_part.size()) {
                d.name = nb_trim(lhs_part.substr(0, lp));
                std::string pstr = nb_trim(lhs_part.substr(lp + 1, rp - lp - 1));
                if (!pstr.empty()) {
                    std::istringstream ps(pstr); std::string tok;
                    while (std::getline(ps, tok, ',')) {
                        std::string pm = nb_trim(tok);
                        auto col = pm.find(':');
                        if (col != std::string::npos) pm = nb_trim(pm.substr(0, col));
                        if (!pm.empty()) d.params.push_back(pm);
                    }
                }
            } else {
                d.name = nb_trim(lhs_part);
            }
            if (d.name.empty()) throw CompileError("invalid define name", {lno, 1});
            doc.defines.push_back(std::move(d));
            continue;
        }
        if (t.rfind("compute ", 0) == 0) {
            NBCompute c; c.line = lno; c.expr = nb_strip_semi(t.substr(8));
            if (c.expr.empty()) throw CompileError("empty compute expression", {lno, 1});
            doc.computes.push_back(std::move(c));
            continue;
        }
        if (t.rfind("test for ", 0) == 0) {
            std::string rest = nb_strip_semi(t.substr(9));
            auto in_pos = rest.find(" in ");
            if (in_pos == std::string::npos) throw CompileError("test syntax: test for <var> in <lo>..<hi>: <cond>", {lno, 1});
            std::string vname = nb_trim(rest.substr(0, in_pos));
            std::string after_in = rest.substr(in_pos + 4);
            auto col = after_in.find(':');
            if (col == std::string::npos) throw CompileError("test syntax missing ':' before condition", {lno, 1});
            std::string range = nb_trim(after_in.substr(0, col));
            std::string cond = nb_trim(after_in.substr(col + 1));
            std::string lo, hi;
            if (!split_top_range(range, lo, hi))
                throw CompileError("test range must use 'lo..hi': " + range, {lno, 1});
            if (vname.empty() || cond.empty())
                throw CompileError("invalid test cell", {lno, 1});
            doc.tests.push_back({lno, vname, lo, hi, cond});
            continue;
        }
        if (t.rfind("prove ", 0) == 0) {
            std::string rest = nb_trim(t.substr(6));
            if (!rest.empty() && rest.back() == ':') rest.pop_back();
            rest = nb_strip_semi(rest);
            // Parse "<name> [(binders)] : <lhs> = <rhs>" or "<lhs> = <rhs>" (auto-named)
            auto col = std::string::npos;
            int depth = 0;
            for (size_t k = 0; k < rest.size(); k++) {
                if (rest[k] == '(' || rest[k] == '[') depth++;
                else if (rest[k] == ')' || rest[k] == ']') depth--;
                else if (depth == 0 && rest[k] == ':') { col = k; break; }
            }
            if (col == std::string::npos)
                throw CompileError("prove syntax: prove <name> (<vars>): <lhs> = <rhs>:", {lno, 1});
            std::string hdr = nb_trim(rest.substr(0, col));
            std::string stmt = nb_trim(rest.substr(col + 1));
            std::string lhs, rhs;
            if (!split_top_eq(stmt, lhs, rhs))
                throw CompileError("prove statement must be an equality 'LHS = RHS': " + stmt, {lno, 1});
            NBProve pv; pv.line = lno; pv.lhs = lhs; pv.rhs = rhs;
            auto lp = hdr.find('(');
            if (lp == std::string::npos) {
                pv.name = hdr;
            } else {
                pv.name = nb_trim(hdr.substr(0, lp));
                // Parse "(a: Nat) (b: Nat)" or "(a, b)" or "(a: Nat, b: Nat)"
                size_t p = lp;
                while (p < hdr.size()) {
                    auto o = hdr.find('(', p);
                    if (o == std::string::npos) break;
                    auto cl = hdr.find(')', o + 1);
                    if (cl == std::string::npos) throw CompileError("unclosed '(' in prove binders", {lno, 1});
                    std::string inside = nb_trim(hdr.substr(o + 1, cl - o - 1));
                    std::istringstream bs(inside); std::string item;
                    while (std::getline(bs, item, ',')) {
                        std::string it = nb_trim(item);
                        if (it.empty()) continue;
                        auto bc = it.find(':');
                        if (bc != std::string::npos) {
                            pv.binders.push_back({nb_trim(it.substr(0, bc)), nb_trim(it.substr(bc + 1))});
                        } else {
                            pv.binders.push_back({it, ""});
                        }
                    }
                    p = cl + 1;
                }
            }
            if (pv.name.empty()) throw CompileError("missing theorem name in prove cell", {lno, 1});
            doc.proves.push_back(std::move(pv));
            in_prove = true;
            continue;
        }
        throw CompileError("unrecognized notebook statement: " + t, {lno, 1});
    }

    if (doc.uses.empty()) {
        throw CompileError("notebook requires an explicit domain header (e.g. 'use std.gps.chamber;' or 'use std.algebra.identities;')", {1, 1});
    }
    return doc;
}

// =========================================================================
// Pure-Math Executable Expression Lowering (`define`, `compute`, `test`)
// -> strictly deterministic `pure fn` with exact `Int` / `Bool`
// =========================================================================
struct ExecLowerCtx {
    std::vector<std::string> helpers;
    std::vector<std::string> placeholders;
    std::set<std::string> defined_fns;
    bool need_pow = false;
    bool need_nt = false;
    int aux_seq = 0;

    std::string stash_raw(const std::string& lowered) {
        std::string key = "__NBP" + std::to_string(placeholders.size()) + "__";
        placeholders.push_back(lowered);
        return key;
    }

    static const std::set<std::string>& nt_builtins() {
        static const std::set<std::string> S = {
            "is_prime", "isqrt", "nt_gcd", "mod_pow", "is_square", "euler_totient"
        };
        return S;
    }

    // Rewrite `sum(k = lo..hi, body)` and `count p in (lo, hi) where cond` bottom-up
    std::string lower_special_forms(const std::string& expr, const std::vector<std::string>& env_params) {
        std::string cur = expr;
        // Handle count p in (lo, hi) where cond  OR  count p in [lo, hi] where cond
        while (true) {
            size_t pos = std::string::npos;
            for (size_t i = 0; i + 6 < cur.size(); i++) {
                if (cur.compare(i, 6, "count ") == 0 &&
                    (i == 0 || (!std::isalnum(static_cast<unsigned char>(cur[i - 1])) && cur[i - 1] != '_'))) {
                    pos = i; break;
                }
            }
            if (pos == std::string::npos) break;
            // Parse "count <v> in (<lo>, <hi>) where <cond>" stopping at top-level delimiter
            size_t p = pos + 6;
            while (p < cur.size() && std::isspace(static_cast<unsigned char>(cur[p]))) p++;
            size_t vs = p;
            while (p < cur.size() && (std::isalnum(static_cast<unsigned char>(cur[p])) || cur[p] == '_')) p++;
            std::string vname = cur.substr(vs, p - vs);
            auto in_p = cur.find(" in ", p);
            if (in_p == std::string::npos) throw CompileError("invalid count syntax: missing 'in'");
            size_t bp = in_p + 4;
            while (bp < cur.size() && std::isspace(static_cast<unsigned char>(cur[bp]))) bp++;
            bool open_iv = (bp < cur.size() && cur[bp] == '(');
            char close_ch = open_iv ? ')' : ']';
            if (bp >= cur.size() || (cur[bp] != '(' && cur[bp] != '['))
                throw CompileError("count interval must use (lo, hi) or [lo, hi]");
            int depth = 1; size_t q = bp + 1; size_t comma = std::string::npos;
            while (q < cur.size() && depth > 0) {
                char c = cur[q];
                if (c == '(' || c == '[') depth++;
                else if (c == ')' || c == ']') depth--;
                else if (depth == 1 && c == ',' && comma == std::string::npos) comma = q;
                q++;
            }
            if (depth != 0 || cur[q - 1] != close_ch || comma == std::string::npos)
                throw CompileError("malformed count interval");
            std::string lo = nb_trim(cur.substr(bp + 1, comma - bp - 1));
            std::string hi = nb_trim(cur.substr(comma + 1, (q - 1) - comma - 1));
            auto wh = cur.find(" where ", q);
            if (wh == std::string::npos) throw CompileError("count syntax missing 'where'");
            size_t cs = wh + 7;
            // Condition runs until end of expression or unmatched ')' / ','
            int cd = 0; size_t ce = cs;
            while (ce < cur.size()) {
                char c = cur[ce];
                if (c == '(' || c == '[') cd++;
                else if (c == ')' || c == ']') { if (cd == 0) break; cd--; }
                else if (c == ',' && cd == 0) break;
                ce++;
            }
            std::string cond = nb_trim(cur.substr(cs, ce - cs));
            std::vector<std::string> sub_env = env_params;
            sub_env.push_back(vname);
            std::string lo_l = lower_expr(lo, env_params);
            std::string hi_l = lower_expr(hi, env_params);
            std::string cond_l = lower_expr(cond, sub_env);
            std::string hname = "__nb_cnt_" + std::to_string(++aux_seq);
            std::ostringstream fn;
            fn << "pure fn " << hname << "(";
            for (size_t k = 0; k < env_params.size(); k++) {
                if (k) fn << ", ";
                fn << env_params[k] << ": Int";
            }
            if (!env_params.empty()) fn << ", ";
            fn << "__lo: Int, __hi: Int) -> Int {\n"
               << "    let mut __acc: Int = Int(0);\n"
               << "    let mut " << vname << ": Int = " << (open_iv ? "(__lo + Int(1))" : "__lo") << ";\n"
               << "    while " << vname << (open_iv ? " < __hi" : " <= __hi") << " {\n"
               << "        if " << cond_l << " { __acc += Int(1); }\n"
               << "        " << vname << " += Int(1);\n"
               << "    }\n"
               << "    return __acc;\n}\n";
            helpers.push_back(fn.str());
            std::ostringstream call;
            call << hname << "(";
            for (size_t k = 0; k < env_params.size(); k++) { if (k) call << ", "; call << env_params[k]; }
            if (!env_params.empty()) call << ", ";
            call << lo_l << ", " << hi_l << ")";
            cur = cur.substr(0, pos) + stash_raw(call.str()) + cur.substr(ce);
        }

        // Handle sum(k = lo..hi, body)
        while (true) {
            size_t pos = std::string::npos;
            for (size_t i = 0; i + 4 < cur.size(); i++) {
                if (cur.compare(i, 4, "sum(") == 0 &&
                    (i == 0 || (!std::isalnum(static_cast<unsigned char>(cur[i - 1])) && cur[i - 1] != '_'))) {
                    pos = i; break;
                }
            }
            if (pos == std::string::npos) break;
            int depth = 1; size_t q = pos + 4; size_t comma = std::string::npos;
            while (q < cur.size() && depth > 0) {
                char c = cur[q];
                if (c == '(' || c == '[') depth++;
                else if (c == ')' || c == ']') depth--;
                else if (depth == 1 && c == ',' && comma == std::string::npos) comma = q;
                q++;
            }
            if (depth != 0 || comma == std::string::npos) throw CompileError("sum syntax: sum(k = lo..hi, body)");
            std::string spec = nb_trim(cur.substr(pos + 4, comma - (pos + 4)));
            std::string body = nb_trim(cur.substr(comma + 1, (q - 1) - (comma + 1)));
            std::string vname, range;
            if (!split_top_eq(spec, vname, range)) throw CompileError("sum syntax: sum(k = lo..hi, body)");
            std::string lo, hi;
            if (!split_top_range(range, lo, hi)) throw CompileError("sum range must use lo..hi");
            std::vector<std::string> sub_env = env_params;
            sub_env.push_back(vname);
            std::string lo_l = lower_expr(lo, env_params);
            std::string hi_l = lower_expr(hi, env_params);
            std::string body_l = lower_expr(body, sub_env);
            std::string hname = "__nb_sum_" + std::to_string(++aux_seq);
            std::ostringstream fn;
            fn << "pure fn " << hname << "(";
            for (size_t k = 0; k < env_params.size(); k++) { if (k) fn << ", "; fn << env_params[k] << ": Int"; }
            if (!env_params.empty()) fn << ", ";
            fn << "__lo: Int, __hi: Int) -> Int {\n"
               << "    let mut __acc: Int = Int(0);\n"
               << "    let mut " << vname << ": Int = __lo;\n"
               << "    while " << vname << " <= __hi {\n"
               << "        __acc = __acc + (" << body_l << ");\n"
               << "        " << vname << " += Int(1);\n"
               << "    }\n"
               << "    return __acc;\n}\n";
            helpers.push_back(fn.str());
            std::ostringstream call;
            call << hname << "(";
            for (size_t k = 0; k < env_params.size(); k++) { if (k) call << ", "; call << env_params[k]; }
            if (!env_params.empty()) call << ", ";
            call << lo_l << ", " << hi_l << ")";
            cur = cur.substr(0, pos) + stash_raw(call.str()) + cur.substr(q);
        }
        return cur;
    }

    // Minimal recursive-descent parser converting math expression -> exact Int/Bool MathLang string
    struct MTok { std::string kind; std::string text; };
    std::vector<MTok> tok_expr(const std::string& s) {
        std::vector<MTok> out;
        size_t i = 0;
        while (i < s.size()) {
            if (std::isspace(static_cast<unsigned char>(s[i]))) { i++; continue; }
            if (std::isdigit(static_cast<unsigned char>(s[i]))) {
                size_t j = i; while (j < s.size() && std::isdigit(static_cast<unsigned char>(s[j]))) j++;
                out.push_back({"NUM", s.substr(i, j - i)}); i = j; continue;
            }
            if (std::isalpha(static_cast<unsigned char>(s[i])) || s[i] == '_') {
                size_t j = i; while (j < s.size() && (std::isalnum(static_cast<unsigned char>(s[j])) || s[j] == '_')) j++;
                std::string w = s.substr(i, j - i);
                if (w == "and") out.push_back({"OP", "&&"});
                else if (w == "or") out.push_back({"OP", "||"});
                else if (w == "not") out.push_back({"OP", "!"});
                else out.push_back({"ID", w});
                i = j; continue;
            }
            if (i + 1 < s.size()) {
                std::string two = s.substr(i, 2);
                if (two == "==" || two == "!=" || two == "<=" || two == ">=" || two == "&&" || two == "||") {
                    out.push_back({"OP", two}); i += 2; continue;
                }
            }
            if (s[i] == '=') { out.push_back({"OP", "=="}); i++; continue; }
            out.push_back({"OP", std::string(1, s[i])}); i++;
        }
        out.push_back({"EOF", ""});
        return out;
    }

    struct MParser {
        ExecLowerCtx& ctx;
        std::vector<MTok> toks;
        size_t pos = 0;
        const MTok& peek() const { return toks[pos]; }
        const MTok& next() { return toks[pos++]; }
        bool match_op(const std::string& o) {
            if (peek().kind == "OP" && peek().text == o) { pos++; return true; }
            return false;
        }
        std::string parse_or() {
            std::string l = parse_and();
            while (match_op("||")) l = "(" + l + " || " + parse_and() + ")";
            return l;
        }
        std::string parse_and() {
            std::string l = parse_cmp();
            while (match_op("&&")) l = "(" + l + " && " + parse_cmp() + ")";
            return l;
        }
        std::string parse_cmp() {
            std::string l = parse_add();
            for (const char* op : {"==", "!=", "<=", ">=", "<", ">"}) {
                if (match_op(op)) return "(" + l + " " + op + " " + parse_add() + ")";
            }
            return l;
        }
        std::string parse_add() {
            std::string l = parse_mul();
            while (true) {
                if (match_op("+")) l = "(" + l + " + " + parse_mul() + ")";
                else if (match_op("-")) l = "(" + l + " - " + parse_mul() + ")";
                else break;
            }
            return l;
        }
        std::string parse_mul() {
            std::string l = parse_unary();
            while (true) {
                if (match_op("*")) l = "(" + l + " * " + parse_unary() + ")";
                else if (match_op("/")) l = "(" + l + " / " + parse_unary() + ")";
                else if (match_op("%")) l = "(" + l + " % " + parse_unary() + ")";
                else break;
            }
            return l;
        }
        std::string parse_unary() {
            if (match_op("-")) return "(-" + parse_unary() + ")";
            if (match_op("!")) return "(!" + parse_unary() + ")";
            return parse_pow();
        }
        std::string parse_pow() {
            std::string b = parse_atom();
            if (match_op("^")) {
                std::string e = parse_unary();
                ctx.need_pow = true;
                return "ml_pow(" + b + ", " + e + ")";
            }
            return b;
        }
        std::string parse_atom() {
            if (peek().kind == "NUM") {
                return "Int(" + next().text + ")";
            }
            if (peek().kind == "ID") {
                std::string id = next().text;
                if (id.rfind("__NBP", 0) == 0 && id.size() > 7 && id.substr(id.size() - 2) == "__") {
                    size_t idx = std::stoul(id.substr(5, id.size() - 7));
                    return ctx.placeholders.at(idx);
                }
                if (id == "true" || id == "false") return id;
                if (ExecLowerCtx::nt_builtins().count(id)) ctx.need_nt = true;
                if (match_op("(")) {
                    std::string args;
                    if (!match_op(")")) {
                        bool first = true;
                        do {
                            if (!first) args += ", ";
                            first = false;
                            args += parse_or();
                        } while (match_op(","));
                        if (!match_op(")")) throw CompileError("expected ')' in call to " + id);
                    }
                    return id + "(" + args + ")";
                }
                return id;
            }
            if (match_op("(")) {
                std::string e = parse_or();
                if (!match_op(")")) throw CompileError("expected ')'");
                return "(" + e + ")";
            }
            throw CompileError("unexpected token in notebook expression: '" + peek().text + "'");
        }
    };

    std::string lower_expr(const std::string& raw, const std::vector<std::string>& env_params) {
        std::string expanded = lower_special_forms(raw, env_params);
        MParser mp{*this, tok_expr(expanded), 0};
        std::string out = mp.parse_or();
        if (mp.peek().kind != "EOF")
            throw CompileError("unexpected trailing token in notebook expression: '" + mp.peek().text + "'");
        return out;
    }

    // Split top-level "then_expr if cond_expr else else_expr"
    static bool split_piecewise(const std::string& s, std::string& a, std::string& c, std::string& b) {
        int depth = 0;
        size_t p_if = std::string::npos, p_el = std::string::npos;
        for (size_t i = 0; i < s.size(); i++) {
            if (s[i] == '(' || s[i] == '[') depth++;
            else if (s[i] == ')' || s[i] == ']') depth--;
            else if (depth == 0) {
                if (p_if == std::string::npos && s.compare(i, 4, " if ") == 0) p_if = i;
                else if (p_if != std::string::npos && s.compare(i, 6, " else ") == 0) { p_el = i; break; }
            }
        }
        if (p_if == std::string::npos || p_el == std::string::npos) return false;
        a = nb_trim(s.substr(0, p_if));
        c = nb_trim(s.substr(p_if + 4, p_el - (p_if + 4)));
        b = nb_trim(s.substr(p_el + 6));
        return !a.empty() && !c.empty() && !b.empty();
    }
};

static std::string emit_exec_math(const NotebookDoc& doc) {
    ExecLowerCtx ctx;
    std::vector<std::string> def_code;
    for (const auto& d : doc.defines) {
        ctx.defined_fns.insert(d.name);
        std::string a, c, b;
        std::ostringstream fn;
        fn << "pure fn " << d.name << "(";
        for (size_t k = 0; k < d.params.size(); k++) { if (k) fn << ", "; fn << d.params[k] << ": Int"; }
        fn << ") -> Int {\n";
        if (ExecLowerCtx::split_piecewise(d.expr, a, c, b)) {
            std::string cl = ctx.lower_expr(c, d.params);
            std::string al = ctx.lower_expr(a, d.params);
            std::string bl = ctx.lower_expr(b, d.params);
            fn << "    if " << cl << " { return " << al << "; } else { return " << bl << "; }\n";
        } else {
            fn << "    return " << ctx.lower_expr(d.expr, d.params) << ";\n";
        }
        fn << "}\n";
        def_code.push_back(fn.str());
    }

    std::ostringstream main_body;
    for (size_t i = 0; i < doc.computes.size(); i++) {
        std::string el = ctx.lower_expr(doc.computes[i].expr, {});
        main_body << "    println(\"COMPUTE #" << (i + 1) << ": " << nb_json_esc(doc.computes[i].expr)
                  << " = \" + str(" << el << "));\n";
    }
    for (size_t i = 0; i < doc.tests.size(); i++) {
        const auto& tc = doc.tests[i];
        std::string lo = ctx.lower_expr(tc.lo, {});
        std::string hi = ctx.lower_expr(tc.hi, {});
        std::string cond = ctx.lower_expr(tc.cond, {tc.var});
        std::string tid = std::to_string(i + 1);
        main_body << "    {\n"
                  << "        let __lo_" << tid << ": Int = " << lo << ";\n"
                  << "        let __hi_" << tid << ": Int = " << hi << ";\n"
                  << "        let mut " << tc.var << ": Int = __lo_" << tid << ";\n"
                  << "        let mut __ok_" << tid << ": Bool = true;\n"
                  << "        let mut __chk_" << tid << ": Int = Int(0);\n"
                  << "        let __tot_" << tid << ": Int = __hi_" << tid << " - __lo_" << tid << " + Int(1);\n"
                  << "        while " << tc.var << " <= __hi_" << tid << " {\n"
                  << "            let __res_" << tid << ": Bool = " << cond << ";\n"
                  << "            __chk_" << tid << " += Int(1);\n"
                  << "            if __chk_" << tid << " <= Int(3) {\n"
                  << "                println(\"STEP test#" << tid << " " << tc.var << "=\" + str(" << tc.var << ") + \" -> \" + str(__res_" << tid << "));\n"
                  << "            }\n"
                  << "            if !__res_" << tid << " {\n"
                  << "                __ok_" << tid << " = false;\n"
                  << "                println(\"COUNTEREXAMPLE test#" << tid << " at " << tc.var << "=\" + str(" << tc.var << ") + \" (checked \" + str(__chk_" << tid << ") + \"/\" + str(__tot_" << tid << ") + \")\");\n"
                  << "                break;\n"
                  << "            }\n"
                  << "            " << tc.var << " += Int(1);\n"
                  << "        }\n"
                  << "        if __ok_" << tid << " {\n"
                  << "            println(\"EMPIRICAL PASS test#" << tid << " (\" + str(__chk_" << tid << ") + \"/\" + str(__chk_" << tid << ") + \" - NOT A FORMAL PROOF)\");\n"
                  << "        }\n"
                  << "    }\n";
    }

    std::ostringstream out;
    out << "// Generated by MathLang Notebook Mode (v0.2.0) - executable formulas & empirical checks\n";
    if (ctx.need_nt) out << "import \"std/math/number_theory.math\";\n";
    if (ctx.need_pow) {
        out << "\npure fn ml_pow(base: Int, exp: Int) -> Int {\n"
            << "    let mut r: Int = Int(1);\n"
            << "    let mut b: Int = base;\n"
            << "    let mut e: Int = exp;\n"
            << "    while e > Int(0) {\n"
            << "        if e % Int(2) == Int(1) { r = r * b; }\n"
            << "        b = b * b;\n"
            << "        e = e / Int(2);\n"
            << "    }\n"
            << "    return r;\n"
            << "}\n";
    }
    for (const auto& h : ctx.helpers) out << "\n" << h;
    for (const auto& f : def_code) out << "\n" << f;
    out << "\nfn main() {\n" << main_body.str() << "}\n";
    return out.str();
}

// =========================================================================
// Formal Proof Auto-Justification Engine (Strict Per-Step Budget!)
// =========================================================================
struct StepResult {
    int index = 0; // 1-based
    int line = 0;
    std::string from;
    std::string to;
    std::string tactic;
    bool ok = false;
    std::string error;
    double ms = 0.0;
};
struct ProveResult {
    std::string name;
    std::string fq_name;
    std::vector<std::pair<std::string, std::string>> resolved_binders;
    std::string lhs;
    std::string rhs;
    bool ok = true;
    std::vector<StepResult> steps;
    int failed_step = 0;
    std::string error;
};

static std::string detect_default_sort(const Program& spec) {
    for (const auto& s : spec.sorts) if (s.name == "Nat") return "Nat";
    for (const auto& s : spec.sorts) if (s.name == "R") return "R";
    for (const auto& s : spec.sorts) if ((s.flags & 0x01u) == 0 && s.name != "Prop" && s.name != "Interval") return s.name;
    throw CompileError("notebook domain spec has no primary value sort");
}

static bool spec_has_ring(const Program& spec) {
    bool has_neg = false, has_sub = false;
    for (const auto& t : spec.terms) {
        if (t.name == "neg") has_neg = true;
        if (t.name == "sub") has_sub = true;
    }
    return has_neg && has_sub;
}

static std::set<std::string> collect_idents(const std::string& s) {
    std::set<std::string> out;
    size_t i = 0;
    while (i < s.size()) {
        if (std::isalpha(static_cast<unsigned char>(s[i])) || s[i] == '_') {
            size_t j = i;
            while (j < s.size() && (std::isalnum(static_cast<unsigned char>(s[j])) || s[j] == '_')) j++;
            out.insert(s.substr(i, j - i));
            i = j;
        } else i++;
    }
    return out;
}

static bool expr_mentions_ident(const FExprPtr& e, const std::string& id) {
    if (!e) return false;
    if (e->name == id) return true;
    for (const auto& a : e->args) if (expr_mentions_ident(a, id)) return true;
    return false;
}

static std::vector<std::string> collect_step_unfolds(const Program& spec, const std::string& a, const std::string& b) {
    std::set<std::string> ids = collect_idents(a);
    auto b_ids = collect_idents(b);
    ids.insert(b_ids.begin(), b_ids.end());

    std::vector<std::string> out;
    std::set<std::string> seen;
    auto maybe_add = [&](const std::string& nm) {
        if (seen.count(nm) || out.size() >= 4) return;
        for (const auto& d : spec.defs) {
            if (d.name == nm && d.dummies.empty()) {
                // Avoid unfolding recursive combinators or interval pair defs
                if (expr_mentions_ident(d.body, nm)) return;
                out.push_back(nm); seen.insert(nm);
                return;
            }
        }
    };
    for (const auto& id : ids) maybe_add(id);
    // Depth-2 transitive defs (bounded)
    size_t base_n = out.size();
    for (size_t i = 0; i < base_n && out.size() < 4; i++) {
        for (const auto& d : spec.defs) {
            if (d.name == out[i]) {
                for (const auto& other : spec.defs) {
                    if (other.dummies.empty() && other.name != d.name && expr_mentions_ident(d.body, other.name)) {
                        maybe_add(other.name);
                    }
                }
            }
        }
    }
    return out;
}

static std::string extract_hint_lemma(const Program& spec, const std::string& hint) {
    if (hint.empty()) return "";
    auto ids = collect_idents(hint);
    for (const auto& ax : spec.axioms) if (ids.count(ax.name)) return ax.name;
    for (const auto& th : spec.theorems) if (ids.count(th.name)) return th.name;
    return "";
}

static bool try_step_tactic(const Program& base_spec,
                            const std::vector<std::pair<std::string, std::string>>& binders,
                            const std::string& from, const std::string& to,
                            const std::string& tactic_body,
                            std::string& err_out) {
    std::ostringstream sp_frag;
    sp_frag << "spec __nb_step_mod;\ntheorem __nb_step";
    for (const auto& [v, s] : binders) sp_frag << " (" << v << ": " << s << ")";
    sp_frag << " |- " << from << " = " << to << ";\n";

    std::ostringstream pf_frag;
    pf_frag << "proof __nb_step";
    for (const auto& [v, s] : binders) pf_frag << " (" << v << ": " << s << ")";
    pf_frag << " |- " << from << " = " << to << " := by { " << tactic_body << " };\n";

    try {
        Program sp_parsed = parse_source_with_notations(sp_frag.str(), true, base_spec.notations);
        Program merged = base_spec;
        if (sp_parsed.theorems.size() != 1) { err_out = "failed to parse step theorem"; return false; }
        merged.theorems.push_back(sp_parsed.theorems[0]);

        Program pf_parsed = parse_source_with_notations(pf_frag.str(), false, base_spec.notations);
        if (pf_parsed.proofs.size() != 1) { err_out = "failed to parse step proof"; return false; }

        ElaboratedProof ep = elaborate_proof(merged, pf_parsed, pf_parsed.proofs[0]);
        // Fast layer 0 verification of the individual step!
        static std::vector<uint8_t> arena(16u * 1024u * 1024u);
        static uint8_t ax_out[1024][32], dp_out[1024][32];
        VerifyLimits lim = { 16u * 1024u * 1024u, 10000000ULL, 4096u, 0u, 16u * 1024u * 1024u };
        VerifyReceipt rc; std::memset(&rc, 0, sizeof(rc));
        rc.axiom_hashes = ax_out; rc.axiom_hashes_cap = 1024;
        rc.dependency_hashes = dp_out; rc.dependency_hashes_cap = 1024;
        int v = mathv_verify(ep.msp1_bytes.data(), ep.msp1_bytes.size(),
                             ep.mpb1_bytes.data(), ep.mpb1_bytes.size(),
                             0u, &lim, arena.data(), arena.size(), &rc);
        if (v != MATHV_VERDICT_ACCEPT) {
            err_out = std::string("kernel rejected step: ") + mathv_error_name(rc.error_code);
            return false;
        }
        return true;
    } catch (const std::exception& e) {
        err_out = e.what();
        return false;
    }
}

static ProveResult verify_prove_cell(const NotebookDoc& doc, const NBProve& pv, const Program& base_spec) {
    ProveResult res;
    res.name = pv.name;
    res.fq_name = nb_ident_chars(doc.name) + "." + pv.name;
    res.lhs = pv.lhs;
    res.rhs = pv.rhs;
    std::string def_sort = detect_default_sort(base_spec);
    for (const auto& [v, s] : pv.binders) {
        res.resolved_binders.push_back({v, s.empty() ? def_sort : s});
    }

    // Build consecutive chain pairs: e_0 -> e_1 -> ... -> e_k
    std::vector<std::tuple<int, std::string, std::string, std::string>> pairs;
    if (pv.steps.empty()) {
        pairs.push_back({pv.line, pv.lhs, pv.rhs, ""});
    } else {
        std::string prev = pv.lhs;
        for (const auto& st : pv.steps) {
            pairs.push_back({st.line, prev, st.expr, st.hint});
            prev = st.expr;
        }
        if (nb_trim(prev) != nb_trim(pv.rhs)) {
            res.ok = false;
            res.failed_step = static_cast<int>(pv.steps.size());
            res.error = "final step does not end at declared RHS '" + pv.rhs + "' (got '" + prev + "')";
            return res;
        }
    }

    bool use_ring = spec_has_ring(base_spec);
    std::string ring_tac = use_ring ? "ring;" : "nat_ring;";
    static constexpr double STEP_BUDGET_MS = 2500.0;

    for (size_t i = 0; i < pairs.size(); i++) {
        auto [line_no, from, to, hint] = pairs[i];
        StepResult sr;
        sr.index = static_cast<int>(i + 1);
        sr.line = line_no;
        sr.from = from;
        sr.to = to;
        auto t0 = std::chrono::steady_clock::now();

        auto unfolds = collect_step_unfolds(base_spec, from, to);
        std::string unfold_prefix;
        for (const auto& u : unfolds) unfold_prefix += "unfold " + u + "; ";

        std::vector<std::string> cands;
        if (nb_trim(from) == nb_trim(to)) cands.push_back("refl;");
        std::string hint_lem = extract_hint_lemma(base_spec, hint);
        if (!hint_lem.empty()) {
            cands.push_back("rw " + hint_lem + ";");
            cands.push_back("rw <- " + hint_lem + ";");
            if (!unfold_prefix.empty()) {
                cands.push_back(unfold_prefix + "rw " + hint_lem + ";");
                cands.push_back(unfold_prefix + "rw <- " + hint_lem + ";");
            }
        }
        if (!unfold_prefix.empty()) cands.push_back(unfold_prefix + "refl;");
        // Prefer tight single-axiom/single-theorem rewrites before general polynomial normalization
        for (const auto& ax : base_spec.axioms) {
            if (!ax.hyps.empty() || !ax.concl || ax.concl->kind != FormalExpr::Call || ax.concl->name != "eq") continue;
            cands.push_back("rw " + ax.name + ";");
            cands.push_back("rw <- " + ax.name + ";");
        }
        for (const auto& th : base_spec.theorems) {
            if (!th.hyps.empty() || !th.concl || th.concl->kind != FormalExpr::Call || th.concl->name != "eq") continue;
            // Only rewrite with std/core theorems (guaranteed seeded in store) to avoid unverified deps
            if (th.name == "add_assoc" || th.name == "add_comm" || th.name == "zero_add" ||
                th.name == "succ_add" || th.name == "mul_comm" || th.name == "mul_assoc" ||
                th.name == "mul_add_left" || th.name == "mul_add_right" || th.name == "mul_one" ||
                th.name == "one_mul" || th.name == "pow_one" || th.name == "pow_two" || th.name == "two_mul") {
                cands.push_back("rw " + th.name + ";");
                cands.push_back("rw <- " + th.name + ";");
            }
        }
        cands.push_back(ring_tac);
        if (!unfold_prefix.empty()) cands.push_back(unfold_prefix + ring_tac);
        // Also try individual single unfolds if combined unfold touched something unnecessary
        for (const auto& u : unfolds) {
            cands.push_back("unfold " + u + "; refl;");
            cands.push_back("unfold " + u + "; " + ring_tac);
        }

        std::string last_err = "no justifying rule matched";
        for (const auto& tac : cands) {
            double elapsed = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
            if (elapsed > STEP_BUDGET_MS) {
                last_err = "step exceeded per-step solver budget";
                break;
            }
            if (try_step_tactic(base_spec, res.resolved_binders, from, to, tac, last_err)) {
                sr.ok = true;
                sr.tactic = tac;
                break;
            }
        }
        sr.ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
        if (!sr.ok) {
            sr.error = last_err;
            // Clean concise message for mismatched normalization
            auto nl = sr.error.find('\n');
            if (nl != std::string::npos) sr.error = sr.error.substr(0, nl);
            res.steps.push_back(std::move(sr));
            res.ok = false;
            res.failed_step = static_cast<int>(i + 1);
            res.error = "Step " + std::to_string(i + 1) + " failed (line " + std::to_string(line_no) + "): " +
                        from + " != " + to + " (" + res.steps.back().error + ")";
            return res;
        }
        res.steps.push_back(std::move(sr));
    }
    return res;
}

static std::string emit_notebook_mspec(const NotebookDoc& doc, const std::vector<ProveResult>& pres) {
    std::ostringstream o;
    o << "spec " << nb_ident_chars(doc.name) << ";\n";
    for (const auto& u : doc.uses) o << "import \"" << use_to_mspec_path(u) << "\";\n";
    o << "\n";
    for (const auto& pr : pres) {
        o << "theorem " << pr.name;
        for (const auto& [v, s] : pr.resolved_binders) o << " (" << v << ": " << s << ")";
        o << " |- " << pr.lhs << " = " << pr.rhs << ";\n";
    }
    return o.str();
}

static std::string emit_notebook_math(const NotebookDoc& doc, const std::vector<ProveResult>& pres,
                                      const std::string& mspec_import_path) {
    std::ostringstream o;
    o << "import \"" << mspec_import_path << "\";\n\n";
    for (const auto& pr : pres) {
        o << "proof " << nb_ident_chars(doc.name) << "." << pr.name;
        for (const auto& [v, s] : pr.resolved_binders) o << " (" << v << ": " << s << ")";
        o << " |- " << pr.lhs << " = " << pr.rhs << " := by {\n";
        if (pr.steps.size() == 1) {
            o << "    " << pr.steps[0].tactic << "\n";
        } else {
            o << "    calc {\n";
            for (size_t i = 0; i < pr.steps.size(); i++) {
                const auto& st = pr.steps[i];
                if (i == 0) o << "        " << st.from << " = " << st.to << " by { " << st.tactic << " };\n";
                else o << "            = " << st.to << " by { " << st.tactic << " };\n";
            }
            o << "    };\n";
        }
        o << "};\n\n";
    }
    return o.str();
}

static Program load_notebook_domain_spec(const NotebookDoc& doc, const fs::path& nb_dir, const std::string& cli_root) {
    if (doc.uses.size() == 1) {
        std::string rel = use_to_mspec_path(doc.uses[0]);
        fs::path cand = nb_dir / rel;
        if (!fs::exists(cand)) cand = fs::path(cli_root) / rel;
        if (!fs::exists(cand)) throw CompileError("cannot find domain spec '" + rel + "'");
        Program p = load_spec_with_imports(cand.string(), cli_root);
        typecheck_program(p);
        return p;
    }
    // Multiple `use` headers: create synthetic wrapper spec temporarily
    fs::path tmp_s = fs::temp_directory_path() / ("ml_nb_dom_" + std::to_string(std::chrono::steady_clock::now().time_since_epoch().count()) + ".mspec");
    std::ostringstream ss;
    ss << "spec __nb_domain;\n";
    for (const auto& u : doc.uses) ss << "import \"" << use_to_mspec_path(u) << "\";\n";
    nb_write_text(tmp_s, ss.str());
    Program p = load_spec_with_imports(tmp_s.string(), cli_root);
    std::error_code ec; fs::remove(tmp_s, ec);
    typecheck_program(p);
    return p;
}

static std::string build_report_html(const NotebookDoc& doc,
                                     const std::string& exec_stdout,
                                     const std::vector<ProveResult>& pres,
                                     const std::vector<std::pair<std::string, std::string>>& rcpt_jsons) {
    std::ostringstream o;
    o << "<!DOCTYPE html><html lang=\"en\"><head><meta charset=\"utf-8\">"
      << "<title>MathLang Notebook Report: " << nb_html_esc(doc.name) << "</title>"
      << "<style>body{font-family:Georgia,serif;max-width:860px;margin:2rem auto;padding:0 1rem;color:#181c24;line-height:1.5}"
      << "h1,h2{font-family:'Segoe UI',sans-serif}.card{border:1px solid #d7d1c4;border-radius:10px;padding:1rem;margin:1rem 0}"
      << ".emp{background:#fffbeb;border-color:#f59e0b}.emp-badge{color:#b45309;font-weight:700;font-family:'Segoe UI',sans-serif;font-size:.82rem}"
      << ".ok{background:#ecfdf5;border-color:#10b981}.ok-badge{color:#047857;font-weight:700;font-family:'Segoe UI',sans-serif;font-size:.82rem}"
      << ".fail{background:#fef2f2;border-color:#ef4444}.fail-badge{color:#b91c1c;font-weight:700;font-family:'Segoe UI',sans-serif;font-size:.82rem}"
      << "pre{background:#f5f3ee;padding:.75rem;border-radius:6px;overflow:auto;font-family:Consolas,monospace;font-size:.85rem}</style></head><body>\n"
      << "<h1>MathLang Notebook: " << nb_html_esc(doc.name) << "</h1>\n"
      << "<p>Domain: <code>";
    for (size_t i = 0; i < doc.uses.size(); i++) { if (i) o << ", "; o << nb_html_esc(doc.uses[i]); }
    o << "</code></p>\n";

    if (!doc.computes.empty() || !doc.tests.empty()) {
        o << "<h2>Computational &amp; Empirical Checks</h2>\n"
          << "<div class=\"card emp\"><div class=\"emp-badge\">EMPIRICAL CHECK - NOT A FORMAL PROOF</div>"
          << "<pre>" << nb_html_esc(exec_stdout) << "</pre></div>\n";
    }
    if (!pres.empty()) {
        o << "<h2>Formal Proofs (Frozen Layer 0)</h2>\n";
        for (size_t i = 0; i < pres.size(); i++) {
            const auto& pr = pres[i];
            std::string cls = pr.ok ? "ok" : "fail";
            o << "<div class=\"card " << cls << "\"><div class=\"" << cls << "-badge\">"
              << (pr.ok ? "DUAL-VERIFIED FORMAL PROOF (C11 + Rust)" : "REJECTED")
              << "</div><h3>" << nb_html_esc(pr.name) << ": <code>" << nb_html_esc(pr.lhs)
              << " = " << nb_html_esc(pr.rhs) << "</code></h3><ol>\n";
            for (const auto& st : pr.steps) {
                o << "<li>" << (st.ok ? "[PASS] " : "[FAIL] ")
                  << "<code>" << nb_html_esc(st.from) << " = " << nb_html_esc(st.to) << "</code>";
                if (!st.ok) o << " - " << nb_html_esc(st.error);
                o << "</li>\n";
            }
            o << "</ol>";
            if (i < rcpt_jsons.size()) o << "<pre>" << nb_html_esc(rcpt_jsons[i].second) << "</pre>";
            o << "</div>\n";
        }
    }
    o << "</body></html>\n";
    return o.str();
}

static std::string build_report_tex(const NotebookDoc& doc, const std::vector<ProveResult>& pres) {
    std::ostringstream o;
    o << "% Generated by MathLang Notebook Mode v0.2.0\n"
      << "\\documentclass{article}\n\\usepackage{amsmath,amssymb,amsthm}\n\\begin{document}\n"
      << "\\section*{MathLang Notebook: \\texttt{" << nb_ident_chars(doc.name) << "}}\n";
    for (const auto& pr : pres) {
        o << "\n\\begin{theorem}[" << nb_ident_chars(pr.name) << "]\n\\[" << pr.lhs << " = " << pr.rhs << "\\]\n\\end{theorem}\n";
        o << "\\begin{proof}\n\\begin{align*}\n";
        for (size_t i = 0; i < pr.steps.size(); i++) {
            const auto& st = pr.steps[i];
            if (i == 0) o << st.from << " &= " << st.to;
            else o << " &= " << st.to;
            if (i + 1 < pr.steps.size()) o << " \\\\\n";
            else o << "\n";
        }
        o << "\\end{align*}\n\\end{proof}\n";
    }
    o << "\\end{document}\n";
    return o.str();
}

static std::string capture_exec_run(const std::string& exec_src, const std::string& cli_root, int& exit_rc) {
    static std::atomic<uint64_t> run_seq{0};
    std::string stem = "ml_nb_exec_" + std::to_string(static_cast<uint64_t>(nb_getpid())) + "_" + std::to_string(++run_seq);
    fs::path tmp_m = fs::temp_directory_path() / (stem + ".math");
    fs::path tmp_o = fs::temp_directory_path() / (stem + ".out");
    nb_write_text(tmp_m, exec_src);

    std::fflush(stdout);
    int saved_fd = nb_dup(nb_fileno(stdout));
    FILE* cap_f = std::fopen(tmp_o.string().c_str(), "wb");
    if (saved_fd >= 0 && cap_f) {
        nb_dup2(nb_fileno(cap_f), nb_fileno(stdout));
        std::fclose(cap_f);
    }
    try {
        Program p = load_math_with_imports(tmp_m.string(), cli_root);
        typecheck_program(p);
        exit_rc = run_mathvm(p, false);
    } catch (const std::exception& e) {
        std::fflush(stdout);
        if (saved_fd >= 0) { nb_dup2(saved_fd, nb_fileno(stdout)); nb_close(saved_fd); }
        std::error_code ec; fs::remove(tmp_m, ec); fs::remove(tmp_o, ec);
        exit_rc = 1;
        return std::string("ERROR: ") + e.what();
    }
    std::cout.flush();
    std::fflush(stdout);
    if (saved_fd >= 0) { nb_dup2(saved_fd, nb_fileno(stdout)); nb_close(saved_fd); }
    std::string out;
    if (fs::exists(tmp_o)) out = nb_read_text(tmp_o.string());
    std::error_code ec; fs::remove(tmp_m, ec); fs::remove(tmp_o, ec);
    return out;
}

int cmd_notebook(const std::string& subcmd, const std::string& nb_path,
                 const std::string& out_dir, const std::string& store_root,
                 bool as_json, const std::string& cli_root) {
    std::string src = nb_read_text(nb_path);
    NotebookDoc doc = parse_notebook(src);
    fs::path nb_dir = fs::absolute(fs::path(nb_path)).parent_path();

    if (subcmd == "run") {
        std::string exec_src = emit_exec_math(doc);
        int rc = 0;
        std::string out = capture_exec_run(exec_src, cli_root, rc);
        if (as_json) {
            std::cout << "{\"ok\":" << (rc == 0 ? "true" : "false")
                      << ",\"notebook\":\"" << nb_json_esc(doc.name)
                      << "\",\"kind\":\"empirical_check\",\"is_formal_proof\":false"
                      << ",\"stdout\":\"" << nb_json_esc(out) << "\"}\n";
        } else {
            std::cout << out;
        }
        return rc;
    }

    Program base_spec = load_notebook_domain_spec(doc, nb_dir, cli_root);
    std::vector<ProveResult> pres;
    bool all_ok = true;
    for (const auto& pv : doc.proves) {
        ProveResult pr = verify_prove_cell(doc, pv, base_spec);
        if (!pr.ok) all_ok = false;
        pres.push_back(std::move(pr));
    }

    if (subcmd == "emit") {
        std::string mspec = emit_notebook_mspec(doc, pres);
        std::string mmath = emit_notebook_math(doc, pres, "generated.mspec");
        std::string mexec = emit_exec_math(doc);
        if (!out_dir.empty()) {
            nb_write_text(fs::path(out_dir) / "generated.mspec", mspec);
            nb_write_text(fs::path(out_dir) / "generated.math", mmath);
            nb_write_text(fs::path(out_dir) / "generated_exec.math", mexec);
        } else if (as_json) {
            std::cout << "{\"ok\":" << (all_ok ? "true" : "false")
                      << ",\"mspec\":\"" << nb_json_esc(mspec)
                      << "\",\"math\":\"" << nb_json_esc(mmath)
                      << "\",\"exec_math\":\"" << nb_json_esc(mexec) << "\"}\n";
        } else {
            std::cout << "=== generated.mspec ===\n" << mspec
                      << "\n=== generated.math ===\n" << mmath
                      << "\n=== generated_exec.math ===\n" << mexec;
        }
        return all_ok ? 0 : 4;
    }

    if (subcmd == "check" || subcmd == "bundle") {
        std::string stamp = std::to_string(std::chrono::steady_clock::now().time_since_epoch().count());
        fs::path tmp_dir = fs::temp_directory_path() / ("ml_nb_chk_" + stamp);
        fs::create_directories(tmp_dir);
        fs::path gen_spec = tmp_dir / "generated.mspec";
        fs::path gen_math = tmp_dir / "generated.math";

        std::string mspec_txt = emit_notebook_mspec(doc, pres);
        std::string mmath_txt = emit_notebook_math(doc, pres, "generated.mspec");
        nb_write_text(gen_spec, mspec_txt);
        nb_write_text(gen_math, mmath_txt);

        std::vector<std::pair<std::string, std::string>> rcpt_jsons;
        std::string check_log;
        int chk_rc = 0;

        if (all_ok && !pres.empty()) {
            // RAII guard ensures std::cout rdbuf is restored even if cmd_check_file throws!
            struct CoutGuard {
                std::streambuf* old;
                explicit CoutGuard(std::ostream& s) : old(std::cout.rdbuf(s.rdbuf())) {}
                ~CoutGuard() { std::cout.rdbuf(old); }
            };
            // Capture cmd_check_file output so JSON stays cleanly structured
            std::ostringstream cap;
            {
                CoutGuard cg(cap);
                // If store is fresh and notebook imports std/core/nat or std/algebra/ring, verify & populate prerequisites first
                bool needs_nat = false, needs_ring = false;
                for (const auto& u : doc.uses) {
                    if (u.find("std.core.nat") == 0 || u.find("std.math.") == 0 || u.find("std.gps.") == 0) {
                        needs_nat = true;
                    }
                    if (u == "std.algebra.ring") {
                        needs_ring = true;
                    }
                }
                if (needs_nat || needs_ring) {
                    fs::path ap = fs::path(store_root) / "aliases.json";
                    std::string al = fs::exists(ap) ? nb_read_text(ap.string()) : "";
                    if (needs_nat) {
                        fs::path lp = fs::path(cli_root) / "std" / "core" / "logic.mspec";
                        fs::path lm = fs::path(cli_root) / "std" / "core" / "logic.math";
                        fs::path np = fs::path(cli_root) / "std" / "core" / "nat.mspec";
                        fs::path nm = fs::path(cli_root) / "std" / "core" / "nat.math";
                        if (fs::exists(lm) && al.find("std.core.logic.imp_self") == std::string::npos) {
                            (void)cmd_check_file(lm.string(), lp.string(), store_root, false, cli_root);
                        }
                        if (fs::exists(nm) && al.find("std.core.nat.two_mul") == std::string::npos) {
                            (void)cmd_check_file(nm.string(), np.string(), store_root, false, cli_root);
                        }
                    }
                    if (needs_ring) {
                        fs::path rp = fs::path(cli_root) / "std" / "algebra" / "ring.mspec";
                        fs::path rm = fs::path(cli_root) / "std" / "algebra" / "ring.math";
                        if (fs::exists(rm) && al.find("std.algebra.ring.euclid_pythagorean") == std::string::npos) {
                            (void)cmd_check_file(rm.string(), rp.string(), store_root, false, cli_root);
                        }
                    }
                }
                chk_rc = cmd_check_file(gen_math.string(), gen_spec.string(), store_root, as_json, cli_root);
            }
            check_log = cap.str();

            if (chk_rc == 0) {
                std::string aliases_txt = nb_read_text((fs::path(store_root) / "aliases.json").string());
                for (const auto& pr : pres) {
                    std::string th = nb_json_str_field(aliases_txt, pr.fq_name);
                    if (th.size() != 64) {
                        chk_rc = 4;
                        break;
                    }
                    fs::path rp = fs::path(store_root) / "store" / "rcpt" / th.substr(0, 2) / (th + ".json");
                    rcpt_jsons.push_back({pr.name, nb_read_text(rp.string())});
                }
            }
        }

        if (subcmd == "bundle") {
            if (!all_ok || chk_rc != 0) {
                std::error_code ec; fs::remove_all(tmp_dir, ec);
                if (as_json) {
                    std::cout << "{\"ok\":false,\"verdict\":\"REJECT\",\"error\":\"cannot bundle failing notebook\"}\n";
                } else {
                    std::cerr << "REJECT: cannot export Proof Bundle for failing notebook.\n";
                    for (const auto& pr : pres) if (!pr.ok) std::cerr << "  " << pr.error << "\n";
                }
                return 4;
            }
            if (out_dir.empty()) throw CompileError("usage: math notebook bundle <file.mnb> -o <dir>");
            fs::path bdir(out_dir);
            fs::create_directories(bdir);
            nb_write_text(bdir / "notebook.mnb", src);
            nb_write_text(bdir / "generated.mspec", mspec_txt);
            nb_write_text(bdir / "generated.math", mmath_txt);
            std::string exec_src = emit_exec_math(doc);
            nb_write_text(bdir / "generated_exec.math", exec_src);
            int erc = 0;
            std::string exec_out = (doc.computes.empty() && doc.tests.empty()) ? "" : capture_exec_run(exec_src, cli_root, erc);

            std::ostringstream man;
            man << "{\n  \"notebook\": \"" << nb_json_esc(doc.name) << "\",\n"
                << "  \"format_version\": \"0.2.0\",\n"
                << "  \"domain\": [";
            for (size_t i = 0; i < doc.uses.size(); i++) { if (i) man << ", "; man << "\"" << nb_json_esc(doc.uses[i]) << "\""; }
            man << "],\n  \"empirical_output\": \"" << nb_json_esc(exec_out) << "\",\n"
                << "  \"theorems\": [\n";
            for (size_t i = 0; i < rcpt_jsons.size(); i++) {
                const auto& [tname, rj] = rcpt_jsons[i];
                std::string sh = nb_json_str_field(rj, "spec_hash");
                std::string ph = nb_json_str_field(rj, "proof_hash");
                std::string th = nb_json_str_field(rj, "theorem_hash");
                fs::path sp = fs::path(store_root) / "store" / "spec" / sh.substr(0, 2) / (sh + ".mspb");
                fs::path mp = fs::path(store_root) / "store" / "mpb" / ph.substr(0, 2) / (ph + ".mpb");
                nb_copy_file(sp, bdir / ("spec_" + tname + ".mspb"));
                nb_copy_file(mp, bdir / ("proof_" + tname + ".mpb"));
                nb_write_text(bdir / ("receipt_" + tname + ".json"), rj);
                if (i) man << ",\n";
                man << "    {\"name\": \"" << nb_json_esc(tname)
                    << "\", \"spec_file\": \"spec_" << tname << ".mspb\""
                    << ", \"proof_file\": \"proof_" << tname << ".mpb\""
                    << ", \"receipt_file\": \"receipt_" << tname << ".json\""
                    << ", \"spec_hash\": \"" << sh
                    << "\", \"theorem_hash\": \"" << th
                    << "\", \"proof_hash\": \"" << ph << "\"}";
            }
            man << "\n  ]\n}\n";
            nb_write_text(bdir / "manifest.json", man.str());
            nb_write_text(bdir / "report.html", build_report_html(doc, exec_out, pres, rcpt_jsons));
            nb_write_text(bdir / "report.tex", build_report_tex(doc, pres));
            std::error_code ec; fs::remove_all(tmp_dir, ec);
            if (as_json) std::cout << man.str();
            else std::cout << "BUNDLE EXPORTED: " << bdir.string() << " (" << rcpt_jsons.size() << " dual-verified theorem(s))\n";
            return 0;
        }

        // subcmd == "check"
        if (as_json) {
            std::cout << "{\n  \"ok\": " << ((all_ok && chk_rc == 0) ? "true" : "false")
                      << ",\n  \"verdict\": \"" << ((all_ok && chk_rc == 0) ? "ACCEPT" : "REJECT")
                      << "\",\n  \"notebook\": \"" << nb_json_esc(doc.name)
                      << "\",\n  \"generated_mspec\": \"" << nb_json_esc(mspec_txt)
                      << "\",\n  \"generated_math\": \"" << nb_json_esc(mmath_txt)
                      << "\",\n  \"proofs\": [\n";
            for (size_t i = 0; i < pres.size(); i++) {
                const auto& pr = pres[i];
                if (i) std::cout << ",\n";
                std::cout << "    {\"name\": \"" << nb_json_esc(pr.name)
                          << "\", \"ok\": " << (pr.ok ? "true" : "false")
                          << ", \"lhs\": \"" << nb_json_esc(pr.lhs)
                          << "\", \"rhs\": \"" << nb_json_esc(pr.rhs)
                          << "\", \"failed_step\": " << pr.failed_step
                          << ", \"error\": \"" << nb_json_esc(pr.error)
                          << "\", \"steps\": [";
                for (size_t j = 0; j < pr.steps.size(); j++) {
                    const auto& st = pr.steps[j];
                    if (j) std::cout << ", ";
                    std::cout << "{\"index\":" << st.index
                              << ",\"line\":" << st.line
                              << ",\"ok\":" << (st.ok ? "true" : "false")
                              << ",\"from\":\"" << nb_json_esc(st.from)
                              << "\",\"to\":\"" << nb_json_esc(st.to)
                              << "\",\"tactic\":\"" << nb_json_esc(st.tactic)
                              << "\",\"error\":\"" << nb_json_esc(st.error)
                              << "\",\"ms\":" << st.ms << "}";
                }
                std::cout << "]";
                if (i < rcpt_jsons.size()) std::cout << ", \"receipt\": " << rcpt_jsons[i].second;
                std::cout << "}";
            }
            std::cout << "\n  ]\n}\n";
        } else {
            for (const auto& pr : pres) {
                if (pr.ok) {
                    std::cout << "PROVE " << pr.name << " (" << pr.steps.size() << " step(s)) -> STEPS OK\n";
                    for (const auto& st : pr.steps) {
                        std::cout << "  [OK] step " << st.index << " (line " << st.line << "): "
                                  << st.from << " = " << st.to << "  [" << st.tactic << "]\n";
                    }
                } else {
                    std::cout << "REJECT " << pr.name << ": " << pr.error << "\n";
                    for (const auto& st : pr.steps) {
                        std::cout << (st.ok ? "  [OK]   " : "  [FAIL] ")
                                  << "step " << st.index << " (line " << st.line << "): "
                                  << st.from << " = " << st.to;
                        if (!st.ok) std::cout << "  (" << st.error << ")";
                        std::cout << "\n";
                    }
                }
            }
            if (!check_log.empty()) std::cout << check_log;
        }
        std::error_code ec; fs::remove_all(tmp_dir, ec);
        return (all_ok && chk_rc == 0) ? 0 : 4;
    }

    throw CompileError("unknown notebook subcommand '" + subcmd + "' (expected emit|run|check|bundle)");
}

int cmd_verify_bundle(const std::string& bundle_dir, bool as_json, const std::string& cli_root) {
    fs::path bdir(bundle_dir);
    fs::path man_p = bdir / "manifest.json";
    if (!fs::exists(man_p)) throw CompileError("bundle missing manifest.json: " + man_p.string());
    std::string man_txt = nb_read_text(man_p.string());
    std::string nb_name = nb_json_str_field(man_txt, "notebook");

    // Extract each theorem entry { ... } inside "theorems": [ ... ]
    struct BThm { std::string name, spec_file, proof_file, receipt_file, spec_h, thm_h, proof_h; };
    std::vector<BThm> thms;
    auto tp = man_txt.find("\"theorems\"");
    if (tp != std::string::npos) {
        auto lb = man_txt.find('[', tp);
        auto rb = (lb != std::string::npos) ? man_txt.find(']', lb) : std::string::npos;
        if (lb != std::string::npos && rb != std::string::npos) {
            size_t i = lb + 1;
            while (i < rb) {
                auto ob = man_txt.find('{', i);
                if (ob == std::string::npos || ob >= rb) break;
                auto cb = man_txt.find('}', ob);
                if (cb == std::string::npos || cb >= rb) break;
                std::string obj = man_txt.substr(ob, cb - ob + 1);
                BThm t;
                t.name = nb_json_str_field(obj, "name");
                t.spec_file = nb_json_str_field(obj, "spec_file");
                t.proof_file = nb_json_str_field(obj, "proof_file");
                t.receipt_file = nb_json_str_field(obj, "receipt_file");
                t.spec_h = nb_json_str_field(obj, "spec_hash");
                t.thm_h = nb_json_str_field(obj, "theorem_hash");
                t.proof_h = nb_json_str_field(obj, "proof_hash");
                if (!t.spec_file.empty() && !t.proof_file.empty()) thms.push_back(std::move(t));
                i = cb + 1;
            }
        }
    }
    if (thms.empty()) throw CompileError("bundle manifest contains no theorem entries: " + man_p.string());

    bool all_ok = true;
    std::vector<std::string> results;
    for (const auto& t : thms) {
        fs::path sp = bdir / t.spec_file;
        fs::path mp = bdir / t.proof_file;
        if (!fs::exists(sp) || !fs::exists(mp)) {
            all_ok = false;
            results.push_back("{\"name\":\"" + nb_json_esc(t.name) + "\",\"verdict\":\"REJECT\",\"error\":\"missing .mspb/.mpb\"}");
            if (!as_json) std::cerr << "REJECT " << t.name << ": missing " << t.spec_file << " or " << t.proof_file << "\n";
            continue;
        }
        std::ostringstream cap;
        int rc = 0;
        {
            struct CG { std::streambuf* o; explicit CG(std::ostream& s) : o(std::cout.rdbuf(s.rdbuf())) {} ~CG() { std::cout.rdbuf(o); } } cg(cap);
            rc = cmd_verify_direct(sp.string(), mp.string(), true, cli_root);
        }
        std::string rj = cap.str();
        std::string verdict = nb_json_str_field(rj, "verdict");
        std::string kc = nb_json_str_field(rj, "kernel_c11");
        std::string kr = nb_json_str_field(rj, "kernel_rust");
        std::string trust_tier = nb_json_str_field(rj, "trust_tier");
        std::string sh = nb_json_str_field(rj, "spec_hash");
        std::string th = nb_json_str_field(rj, "theorem_hash");
        std::string ph = nb_json_str_field(rj, "proof_hash");
        bool hash_ok = (sh == t.spec_h && th == t.thm_h && ph == t.proof_h);
        bool rcpt_ok = true;
        if (!t.receipt_file.empty()) {
            fs::path rp = bdir / t.receipt_file;
            if (!fs::exists(rp)) rcpt_ok = false;
            else {
                std::string old_r = nb_read_text(rp.string());
                rcpt_ok = (nb_json_str_field(old_r, "verdict") == "ACCEPT" &&
                           nb_json_str_field(old_r, "spec_hash") == sh &&
                           nb_json_str_field(old_r, "theorem_hash") == th &&
                           nb_json_str_field(old_r, "proof_hash") == ph);
            }
        }
        bool ok_one = (rc == 0 && verdict == "ACCEPT" && hash_ok && rcpt_ok);
        if (!ok_one) all_ok = false;
        std::string lock_file = fs::exists(bdir / "reviews.lock.json") ? (bdir / "reviews.lock.json").string() : "";
        ReviewStatus rv = resolve_review_status(sh, th, ph, t.name, lock_file);
        std::string err = ok_one ? "" : (!hash_ok ? "hash mismatch vs manifest.json" : (!rcpt_ok ? "receipt tampered or missing" : "kernel REJECT"));
        results.push_back("{\"name\":\"" + nb_json_esc(t.name) + "\",\"verdict\":\"" + (ok_one ? "ACCEPT" : "REJECT") +
                          "\",\"kernel_c11\":\"" + nb_json_esc(kc) + "\",\"kernel_rust\":\"" + nb_json_esc(kr) +
                          "\",\"trust_tier\":\"" + nb_json_esc(trust_tier) +
                          "\",\"review_state\":\"" + nb_json_esc(rv.state) +
                          "\",\"demoted_from\":\"" + nb_json_esc(rv.demoted_from) +
                          "\",\"theorem_hash\":\"" + th + "\",\"error\":\"" + nb_json_esc(err) + "\"}");
        if (!as_json) {
            if (ok_one) {
                std::cout << "DUAL-VERIFIED " << t.name << " | C11: " << kc << " | Rust: " << kr
                          << " | trust=" << trust_tier
                          << " | review=" << rv.state
                          << " | thm=" << th.substr(0, 12) << "\n";
            } else {
                std::cout << "REJECT " << t.name << " | " << err << "\n";
            }
        }
    }
    if (as_json) {
        std::cout << "{\"ok\":" << (all_ok ? "true" : "false")
                  << ",\"verdict\":\"" << (all_ok ? "ACCEPT" : "REJECT")
                  << "\",\"notebook\":\"" << nb_json_esc(nb_name)
                  << "\",\"empirical_is_proof\":false,\"theorems\":[";
        for (size_t i = 0; i < results.size(); i++) { if (i) std::cout << ","; std::cout << results[i]; }
        std::cout << "]}\n";
    } else {
        std::cout << "BUNDLE " << (all_ok ? "ACCEPT" : "REJECT") << ": " << thms.size()
                  << " formal proof(s) checked offline (EMPIRICAL outputs in manifest are NOT formal proofs)\n";
    }
    return all_ok ? 0 : 4;
}

} // namespace mathlang
