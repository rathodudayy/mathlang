#include "mathlang.hpp"
#include "sha256.hpp"
#include <cctype>
#include <functional>
#include <sstream>
#include <unordered_map>

namespace mathlang {

static std::string json_esc(const std::string& s) {
    std::string o; o.reserve(s.size() + 4);
    for (unsigned char c : s) {
        switch (c) {
        case '"': o += "\\\""; break;
        case '\\': o += "\\\\"; break;
        case '\n': o += "\\n"; break;
        case '\r': o += "\\r"; break;
        case '\t': o += "\\t"; break;
        default:
            if (c < 0x20) { char b[8]; std::snprintf(b, sizeof(b), "\\u%04x", c); o += b; }
            else o.push_back(char(c));
        }
    }
    return o;
}

static std::string xml_esc(const std::string& s) {
    std::string o;
    for (char c : s) {
        if (c == '&') o += "&amp;";
        else if (c == '<') o += "&lt;";
        else if (c == '>') o += "&gt;";
        else if (c == '"') o += "&quot;";
        else o.push_back(c);
    }
    return o;
}

static std::string apply_template(const std::string& tmpl, const std::vector<std::string>& args) {
    std::string o;
    for (size_t i = 0; i < tmpl.size(); i++) {
        if (tmpl[i] == '{' && i + 2 < tmpl.size() && std::isdigit(static_cast<unsigned char>(tmpl[i+1]))) {
            size_t j = i + 1; size_t idx = 0;
            while (j < tmpl.size() && std::isdigit(static_cast<unsigned char>(tmpl[j]))) { idx = idx * 10 + (tmpl[j] - '0'); j++; }
            if (j < tmpl.size() && tmpl[j] == '}' && idx < args.size()) { o += args[idx]; i = j; continue; }
        }
        o.push_back(tmpl[i]);
    }
    return o;
}

// =========================================================================
// UNIFIED STRUCTURAL SHA-256 HASHING (delegates directly to MSP1 emitter!)
// =========================================================================
SpecHashes compute_spec_hashes(const Program& prog, const std::string& target_thm_name) {
    std::string tgt = target_thm_name;
    auto dot = tgt.rfind('.');
    if (dot != std::string::npos) tgt = tgt.substr(dot + 1);
    CompiledSpec cs = compile_spec_to_msp1(prog, tgt);
    SpecHashes res;
    res.entries = std::move(cs.entries);
    res.spec_hash_hex = std::move(cs.spec_hash_hex);
    if (!tgt.empty()) res.target_theorem = tgt;
    else if (!prog.theorems.empty()) res.target_theorem = prog.theorems.back().name;
    for (const auto& th : prog.theorems) {
        if (th.name == res.target_theorem) {
            res.theorem_spec_hashes.push_back({th.name, res.spec_hash_hex});
        } else {
            CompiledSpec tc = compile_spec_to_msp1(prog, th.name);
            res.theorem_spec_hashes.push_back({th.name, tc.spec_hash_hex});
        }
    }
    return res;
}

// =========================================================================
// PRESENTATION EXPORTERS (LaTeX & Native MathML Core)
// =========================================================================
struct RenderCtx {
    std::unordered_map<std::string, PresMeta> metas;
    std::unordered_map<std::string, NotationDecl> not_by_target;
};

static RenderCtx build_render_ctx(const Program& prog) {
    RenderCtx rc;
    for (const auto& t : prog.terms) rc.metas[t.name] = t.meta;
    for (const auto& d : prog.defs) rc.metas[d.name] = d.meta;
    for (const auto& n : prog.notations) {
        rc.not_by_target[n.target] = n;
        if (!n.meta.latex.empty() && rc.metas[n.target].latex.empty()) rc.metas[n.target].latex = n.meta.latex;
        if (!n.meta.mathml.empty() && rc.metas[n.target].mathml.empty()) rc.metas[n.target].mathml = n.meta.mathml;
        if (n.meta.has_kbd && !rc.metas[n.target].has_kbd) { rc.metas[n.target].has_kbd = true; rc.metas[n.target].kbd = n.meta.kbd; }
    }
    return rc;
}

static std::string clean_tex_braces(const std::string& s) {
    // Collapse redundant ^{{x}} -> ^{x} produced when a pow template wraps an already-braced arg.
    std::string out;
    for (size_t i = 0; i < s.size(); i++) {
        if (i + 3 < s.size() && s[i] == '^' && s[i+1] == '{' && s[i+2] == '{') {
            int depth = 1; size_t j = i + 3;
            while (j < s.size() && depth > 0) {
                if (s[j] == '{') depth++;
                else if (s[j] == '}') depth--;
                if (depth > 0) j++;
            }
            if (depth == 0 && j + 1 < s.size() && s[j+1] == '}') {
                out += "^{" + s.substr(i + 3, j - (i + 3)) + "}";
                i = j + 1;
                continue;
            }
        }
        out.push_back(s[i]);
    }
    return out;
}

static std::string render_latex_expr(const RenderCtx& rc, const FExprPtr& e, int parent_prec = 0) {
    if (e->kind == FormalExpr::Var || e->kind == FormalExpr::IntConst) return e->name;
    if (e->kind == FormalExpr::BinderApp) {
        std::string body = render_latex_expr(rc, e->args[0], 0);
        auto mit = rc.metas.find(e->name);
        if (mit != rc.metas.end() && !mit->second.latex.empty())
            return clean_tex_braces(apply_template(mit->second.latex, {e->var_name, body}));
        std::string sym = e->name;
        auto nit = rc.not_by_target.find(e->name);
        if (nit != rc.not_by_target.end()) sym = nit->second.symbol;
        if (sym == "forall") return "\\forall " + e->var_name + ",\\; " + body;
        if (sym == "exists") return "\\exists " + e->var_name + ",\\; " + body;
        return "\\" + sym + " " + e->var_name + ",\\; " + body;
    }
    std::vector<std::string> rargs;
    int my_prec = 100;
    auto nit = rc.not_by_target.find(e->name);
    if (nit != rc.not_by_target.end()) my_prec = nit->second.prec;
    for (const auto& a : e->args) rargs.push_back(render_latex_expr(rc, a, (nit != rc.not_by_target.end() && nit->second.fixity != Fixity::Circumfix) ? my_prec : 0));
    std::string out;
    auto mit = rc.metas.find(e->name);
    if (mit != rc.metas.end() && !mit->second.latex.empty()) {
        out = apply_template(mit->second.latex, rargs);
    } else if (nit != rc.not_by_target.end() && nit->second.fixity == Fixity::Circumfix && rargs.size() == 2) {
        out = "\\left" + nit->second.symbol + rargs[0] + nit->second.sep_symbol + " " + rargs[1] + "\\right" + nit->second.close_symbol;
    } else if (nit != rc.not_by_target.end() && rargs.size() == 2) {
        out = rargs[0] + " " + nit->second.symbol + " " + rargs[1];
    } else {
        out = "\\mathrm{" + e->name + "}(";
        for (size_t i = 0; i < rargs.size(); i++) { if (i) out += ", "; out += rargs[i]; }
        out += ")";
    }
    out = clean_tex_braces(out);
    if (my_prec < parent_prec && e->name != "pow") return "(" + out + ")";
    return out;
}

std::string export_latex(const Program& prog) {
    RenderCtx rc = build_render_ctx(prog);
    auto hashes = compute_spec_hashes(prog);
    std::ostringstream o;
    o << "% Generated by MathLang (math export --latex) — presentation projection only\n";
    o << "% spec_hash: " << hashes.spec_hash_hex << "\n";
    o << "\\documentclass{article}\n\\usepackage{amsmath,amssymb,amsthm}\n\\begin{document}\n";
    o << "\\section*{MathLang Specification: \\texttt{" << prog.module_name << "}}\n\n";
    for (const auto& df : prog.defs) {
        // Always render the defined head name on the LHS (matching MathML Core)
        // instead of expanding its own @latex template into a tautology.
        std::string lhs = "\\mathrm{" + df.name + "}(";
        for (size_t i = 0; i < df.params.size(); i++) { if (i) lhs += ", "; lhs += df.params[i].name; }
        lhs += ")";
        o << "\\begin{definition}[" << df.name << "]\n\\[" << lhs << " := " << render_latex_expr(rc, df.body) << "\\]\n\\end{definition}\n\n";
    }
    for (const auto& ax : prog.axioms) {
        o << "\\begin{axiom}[" << ax.name << "]\n\\[" << render_latex_expr(rc, ax.concl) << "\\]\n\\end{axiom}\n\n";
    }
    for (const auto& th : prog.theorems) {
        o << "\\begin{theorem}[" << th.name << "]\n\\[" << render_latex_expr(rc, th.concl) << "\\]\n\\end{theorem}\n\n";
    }
    o << "\\end{document}\n";
    return o.str();
}

static std::string sanitize_mathml_fragment(const std::string& raw) {
    // Allowlist strictly MathML Core tags with safe attribute filtering; escape everything else!
    static const std::vector<std::string> kAllowed = {
        "math","mrow","mi","mn","mo","mtext","mspace","msup","msub","msubsup",
        "mfrac","msqrt","mroot","mtable","mtr","mtd","mover","munder","munderover","mpadded","mstyle"
    };
    auto is_allowed = [&](const std::string& tag) {
        for (const auto& a : kAllowed) if (a == tag) return true;
        return false;
    };
    std::string out;
    size_t i = 0;
    while (i < raw.size()) {
        if (raw[i] != '<') {
            out += xml_esc(std::string(1, raw[i++]));
            continue;
        }
        size_t close = raw.find('>', i + 1);
        if (close == std::string::npos) { out += xml_esc(raw.substr(i)); break; }
        std::string inside = raw.substr(i + 1, close - i - 1);
        bool is_end = (!inside.empty() && inside[0] == '/');
        bool self_close = (!inside.empty() && inside.back() == '/');
        std::string body = inside;
        if (is_end) body = body.substr(1);
        if (self_close && !body.empty()) body.pop_back();
        size_t sp = 0;
        while (sp < body.size() && std::isspace(static_cast<unsigned char>(body[sp]))) sp++;
        size_t tn_end = sp;
        while (tn_end < body.size() && std::isalpha(static_cast<unsigned char>(body[tn_end]))) tn_end++;
        std::string tname = body.substr(sp, tn_end - sp);
        for (char& c : tname) c = char(std::tolower(static_cast<unsigned char>(c)));
        if (!is_allowed(tname)) {
            out += xml_esc(raw.substr(i, close - i + 1));
            i = close + 1;
            continue;
        }
        if (is_end) { out += "</" + tname + ">"; i = close + 1; continue; }
        // Strip all attributes except safe display/mathvariant values (blocks onerror/javascript/style)
        std::string attrs;
        std::string rest = body.substr(tn_end);
        for (const char* allowed_attr : {"display", "mathvariant"}) {
            std::string pat = std::string(allowed_attr) + "=\"";
            auto ap = rest.find(pat);
            if (ap != std::string::npos) {
                auto ae = rest.find('"', ap + pat.size());
                if (ae != std::string::npos) {
                    std::string val = rest.substr(ap + pat.size(), ae - (ap + pat.size()));
                    bool safe = true;
                    for (char c : val) if (!std::isalpha(static_cast<unsigned char>(c)) && c != '-') safe = false;
                    if (safe) attrs += " " + std::string(allowed_attr) + "=\"" + val + "\"";
                }
            }
        }
        out += "<" + tname + attrs + (self_close ? "/>" : ">");
        i = close + 1;
    }
    return out;
}

static std::string render_mathml_expr(const RenderCtx& rc, const FExprPtr& e, int parent_prec = 0) {
    if (e->kind == FormalExpr::Var) return "<mi>" + xml_esc(e->name) + "</mi>";
    if (e->kind == FormalExpr::IntConst) return "<mn>" + xml_esc(e->name) + "</mn>";
    if (e->kind == FormalExpr::BinderApp) {
        std::string sym = e->name;
        auto nit = rc.not_by_target.find(e->name);
        if (nit != rc.not_by_target.end()) sym = nit->second.symbol;
        std::string op = (sym == "forall") ? "∀" : (sym == "exists" ? "∃" : xml_esc(sym));
        return "<mrow><mo>" + op + "</mo><mi>" + xml_esc(e->var_name) + "</mi><mo>,</mo>" + render_mathml_expr(rc, e->args[0], 0) + "</mrow>";
    }
    auto nit = rc.not_by_target.find(e->name);
    int my_prec = (nit != rc.not_by_target.end()) ? nit->second.prec : 100;
    std::vector<std::string> rargs;
    for (const auto& a : e->args) rargs.push_back(render_mathml_expr(rc, a, (nit != rc.not_by_target.end() && nit->second.fixity != Fixity::Circumfix) ? my_prec : 0));
    auto mit = rc.metas.find(e->name);
    if (mit != rc.metas.end() && !mit->second.mathml.empty()) return apply_template(sanitize_mathml_fragment(mit->second.mathml), rargs);
    std::string out;
    if (nit != rc.not_by_target.end() && nit->second.symbol == "^" && rargs.size() == 2) {
        out = "<msup>" + rargs[0] + rargs[1] + "</msup>";
    } else if (e->name == "sq" && rargs.size() == 1) {
        out = "<msup>" + rargs[0] + "<mn>2</mn></msup>";
    } else if (nit != rc.not_by_target.end() && nit->second.fixity == Fixity::Circumfix && rargs.size() == 2) {
        out = "<mrow><mo>" + xml_esc(nit->second.symbol) + "</mo>" + rargs[0] + "<mo>" + xml_esc(nit->second.sep_symbol) + "</mo>" + rargs[1] + "<mo>" + xml_esc(nit->second.close_symbol) + "</mo></mrow>";
    } else if (nit != rc.not_by_target.end() && rargs.size() == 2) {
        std::string op = (nit->second.symbol == "*") ? "·" : xml_esc(nit->second.symbol);
        out = "<mrow>" + rargs[0] + "<mo>" + op + "</mo>" + rargs[1] + "</mrow>";
    } else {
        out = "<mrow><mi mathvariant=\"normal\">" + xml_esc(e->name) + "</mi><mo>(</mo>";
        for (size_t i = 0; i < rargs.size(); i++) { if (i) out += "<mo>,</mo>"; out += rargs[i]; }
        out += "<mo>)</mo></mrow>";
    }
    if (my_prec < parent_prec && !(nit != rc.not_by_target.end() && nit->second.symbol == "^"))
        return "<mrow><mo>(</mo>" + out + "<mo>)</mo></mrow>";
    return out;
}

std::string export_mathml_html(const Program& prog) {
    RenderCtx rc = build_render_ctx(prog);
    auto hashes = compute_spec_hashes(prog);
    std::ostringstream o;
    o << "<!DOCTYPE html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">";
    o << "<title>MathLang — " << xml_esc(prog.module_name) << "</title>";
    o << "<style>body{font-family:system-ui,serif;max-width:820px;margin:2rem auto;padding:0 1rem;line-height:1.6}section{margin:1.2rem 0;padding:.8rem 1rem;border-left:3px solid #2563eb;background:#f8fafc}</style>";
    o << "</head><body>\n<h1>" << xml_esc(prog.module_name) << "</h1>\n";
    o << "<p><small>Native MathML Core projection · <code>spec_hash: " << hashes.spec_hash_hex << "</code></small></p>\n";
    for (const auto& df : prog.defs) {
        std::vector<std::string> pnames;
        for (const auto& p : df.params) pnames.push_back("<mi>" + xml_esc(p.name) + "</mi>");
        std::string lhs = "<mrow><mi mathvariant=\"normal\">" + xml_esc(df.name) + "</mi><mo>(</mo>";
        for (size_t i = 0; i < pnames.size(); i++) { if (i) lhs += "<mo>,</mo>"; lhs += pnames[i]; }
        lhs += "<mo>)</mo></mrow>";
        o << "<section><strong>Definition (" << xml_esc(df.name) << ")</strong>";
        o << "<math display=\"block\"><mrow>" << lhs << "<mo>:=</mo>" << render_mathml_expr(rc, df.body) << "</mrow></math></section>\n";
    }
    for (const auto& th : prog.theorems) {
        o << "<section><strong>Theorem (" << xml_esc(th.name) << ")</strong>";
        o << "<math display=\"block\">" << render_mathml_expr(rc, th.concl) << "</math></section>\n";
    }
    o << "</body></html>\n";
    return o.str();
}

// =========================================================================
// MATHJSON <-> MATHLANG BRIDGE & STUDIO SCHEMA
// =========================================================================
static std::string fexpr_to_mathjson(const RenderCtx& rc, const FExprPtr& e) {
    if (e->kind == FormalExpr::IntConst) return e->name;
    if (e->kind == FormalExpr::Var) return "\"" + json_esc(e->name) + "\"";
    if (e->kind == FormalExpr::BinderApp) {
        std::string head = e->name;
        auto nit = rc.not_by_target.find(e->name);
        if (nit != rc.not_by_target.end()) {
            if (nit->second.symbol == "forall") head = "ForAll";
            else if (nit->second.symbol == "exists") head = "Exists";
        }
        return "[\"" + json_esc(head) + "\", [\"TypedVar\", \"" + json_esc(e->var_name) + "\", \"" + json_esc(e->var_sort) + "\"], " + fexpr_to_mathjson(rc, e->args[0]) + "]";
    }
    std::string head = e->name;
    auto nit = rc.not_by_target.find(e->name);
    if (nit != rc.not_by_target.end()) {
        if (nit->second.symbol == "+") head = "Add";
        else if (nit->second.symbol == "-") head = "Subtract";
        else if (nit->second.symbol == "*") head = "Multiply";
        else if (nit->second.symbol == "/") head = "Divide";
        else if (nit->second.symbol == "^") head = "Power";
        else if (nit->second.symbol == "=") head = "Equal";
        else if (nit->second.symbol == "[" && nit->second.close_symbol == "]") head = "Interval";
    }
    std::string out = "[\"" + json_esc(head) + "\"";
    for (const auto& a : e->args) out += ", " + fexpr_to_mathjson(rc, a);
    return out + "]";
}

std::string export_mathjson_json(const Program& prog) {
    RenderCtx rc = build_render_ctx(prog);
    std::ostringstream o;
    o << "{\n  \"module\": \"" << json_esc(prog.module_name) << "\",\n  \"items\": [\n";
    bool first = true;
    for (const auto& df : prog.defs) {
        if (!first) o << ",\n";
        first = false;
        o << "    {\"kind\": \"def\", \"name\": \"" << json_esc(df.name) << "\", \"mathjson\": " << fexpr_to_mathjson(rc, df.body) << "}";
    }
    for (const auto& th : prog.theorems) {
        if (!first) o << ",\n";
        first = false;
        o << "    {\"kind\": \"theorem\", \"name\": \"" << json_esc(th.name) << "\", \"mathjson\": " << fexpr_to_mathjson(rc, th.concl) << "}";
    }
    o << "\n  ]\n}\n";
    return o.str();
}

static const char* fixity_name(Fixity f) {
    switch (f) {
    case Fixity::Prefix: return "prefix";
    case Fixity::Infix: return "infix";
    case Fixity::InfixL: return "infixl";
    case Fixity::InfixR: return "infixr";
    case Fixity::Postfix: return "postfix";
    case Fixity::Circumfix: return "circumfix";
    case Fixity::Binder: return "binder";
    }
    return "infixl";
}

std::string export_studio_schema_json(const Program& prog, const std::string& target_thm_name) {
    auto hashes = compute_spec_hashes(prog, target_thm_name);
    std::unordered_map<std::string, std::string> hmap;
    for (const auto& e : hashes.entries) hmap[e.name] = e.hex;
    std::ostringstream o;
    o << "{\n  \"schema_version\": 1,\n  \"module\": \"" << json_esc(prog.module_name) << "\",\n";
    o << "  \"spec_hash\": \"" << hashes.spec_hash_hex << "\",\n";
    o << "  \"target_theorem\": \"" << json_esc(hashes.target_theorem) << "\",\n";
    o << "  \"theorem_spec_hashes\": {\n";
    for (size_t i = 0; i < hashes.theorem_spec_hashes.size(); i++) {
        if (i) o << ",\n";
        o << "    \"" << json_esc(hashes.theorem_spec_hashes[i].first) << "\": \"" << hashes.theorem_spec_hashes[i].second << "\"";
    }
    o << "\n  },\n";
    o << "  \"symbols\": [\n";
    bool first = true;
    auto emit_sym = [&](const std::string& kind, const std::string& name, size_t arity, const PresMeta& meta) {
        if (!first) o << ",\n";
        first = false;
        o << "    {\"kind\": \"" << kind << "\", \"name\": \"" << json_esc(name) << "\", \"arity\": " << arity;
        o << ", \"hash\": \"" << (hmap.count(name) ? hmap[name] : "") << "\"";
        o << ", \"latex\": \"" << json_esc(meta.latex) << "\"";
        o << ", \"mathml\": \"" << json_esc(meta.mathml) << "\"}";
    };
    for (const auto& t : prog.terms) emit_sym("term", t.name, t.params.size(), t.meta);
    for (const auto& d : prog.defs) emit_sym("def", d.name, d.params.size(), d.meta);
    o << "\n  ],\n  \"notations\": [\n";
    for (size_t i = 0; i < prog.notations.size(); i++) {
        const auto& n = prog.notations[i];
        if (i) o << ",\n";
        o << "    {\"fixity\": \"" << fixity_name(n.fixity) << "\", \"prec\": " << n.prec
          << ", \"symbol\": \"" << json_esc(n.symbol) << "\", \"close\": \"" << json_esc(n.close_symbol)
          << "\", \"sep\": \"" << json_esc(n.sep_symbol) << "\", \"target\": \"" << json_esc(n.target) << "\"}";
    }
    o << "\n  ],\n  \"keyboard\": [\n";
    bool kf = true;
    auto emit_kbd = [&](const std::string& target, const PresMeta& m) {
        if (!m.has_kbd) return;
        if (!kf) o << ",\n";
        kf = false;
        o << "    {\"tab\": \"" << json_esc(m.kbd.tab) << "\", \"label\": \"" << json_esc(m.kbd.label)
          << "\", \"template\": \"" << json_esc(m.kbd.template_tex) << "\", \"target\": \"" << json_esc(target) << "\"}";
    };
    for (const auto& t : prog.terms) emit_kbd(t.name, t.meta);
    for (const auto& d : prog.defs) emit_kbd(d.name, d.meta);
    for (const auto& n : prog.notations) emit_kbd(n.target, n.meta);
    o << "\n  ],\n  \"theorems\": [\n";
    for (size_t i = 0; i < prog.theorems.size(); i++) {
        const auto& th = prog.theorems[i];
        if (i) o << ",\n";
        std::string shx = "";
        for (const auto& p : hashes.theorem_spec_hashes) if (p.first == th.name) { shx = p.second; break; }
        o << "    {\"name\": \"" << json_esc(th.name) << "\", \"hash\": \"" << (hmap.count(th.name) ? hmap[th.name] : "")
          << "\", \"spec_hash\": \"" << shx << "\"}";
    }
    o << "\n  ]\n}\n";
    return o.str();
}

// Minimal strict JSON parser for MathJSON translation (fail-closed)
struct JVal {
    enum Kind { Num, Str, Arr } kind = Str;
    std::string s;
    std::vector<JVal> arr;
};

class JParser {
public:
    explicit JParser(const std::string& src) : s_(src) {}
    JVal parse() {
        skip();
        JVal v = parse_val();
        skip();
        if (p_ != s_.size()) throw CompileError("trailing bytes in MathJSON input");
        return v;
    }
private:
    const std::string& s_; size_t p_ = 0;
    void skip() { while (p_ < s_.size() && std::isspace(static_cast<unsigned char>(s_[p_]))) p_++; }
    JVal parse_val() {
        skip();
        if (p_ >= s_.size()) throw CompileError("truncated MathJSON");
        if (s_[p_] == '[') {
            p_++; JVal v; v.kind = JVal::Arr; skip();
            if (p_ < s_.size() && s_[p_] == ']') { p_++; return v; }
            for (;;) {
                v.arr.push_back(parse_val()); skip();
                if (p_ < s_.size() && s_[p_] == ',') { p_++; continue; }
                if (p_ < s_.size() && s_[p_] == ']') { p_++; return v; }
                throw CompileError("expected ',' or ']' in MathJSON");
            }
        }
        if (s_[p_] == '"') {
            p_++; JVal v; v.kind = JVal::Str;
            while (p_ < s_.size() && s_[p_] != '"') {
                if (s_[p_] == '\\') {
                    p_++; if (p_ >= s_.size()) throw CompileError("bad escape in MathJSON");
                    char e = s_[p_++];
                    if (e == '"' || e == '\\' || e == '/') v.s.push_back(e);
                    else if (e == 'n') v.s.push_back('\n');
                    else if (e == 't') v.s.push_back('\t');
                    else throw CompileError("unsupported escape in MathJSON");
                } else v.s.push_back(s_[p_++]);
            }
            if (p_ >= s_.size()) throw CompileError("unterminated string in MathJSON");
            p_++; return v;
        }
        if (std::isdigit(static_cast<unsigned char>(s_[p_])) || s_[p_] == '-') {
            size_t st = p_;
            if (s_[p_] == '-') p_++;
            if (p_ >= s_.size() || !std::isdigit(static_cast<unsigned char>(s_[p_]))) throw CompileError("invalid number in MathJSON");
            while (p_ < s_.size() && std::isdigit(static_cast<unsigned char>(s_[p_]))) p_++;
            JVal v; v.kind = JVal::Num; v.s = s_.substr(st, p_ - st); return v;
        }
        throw CompileError("unsupported JSON token in MathJSON");
    }
};

std::string translate_from_mathjson(const std::string& json_src, const Program& spec) {
    JVal root = JParser(json_src).parse();
    std::unordered_map<std::string, size_t> arities;
    std::unordered_map<std::string, NotationDecl> not_by_sym, not_by_target;
    for (const auto& t : spec.terms) arities[t.name] = t.params.size();
    for (const auto& d : spec.defs) arities[d.name] = d.params.size();
    for (const auto& n : spec.notations) { not_by_sym[n.symbol] = n; not_by_target[n.target] = n; }

    std::function<std::string(const JVal&, int)> emit = [&](const JVal& v, int parent_prec) -> std::string {
        if (v.kind == JVal::Num) return v.s;
        if (v.kind == JVal::Str) {
            if (v.s.empty() || !std::isalpha(static_cast<unsigned char>(v.s[0])))
                throw CompileError("invalid MathJSON symbol '" + v.s + "'");
            for (char c : v.s) if (!std::isalnum(static_cast<unsigned char>(c)) && c != '_')
                throw CompileError("invalid MathJSON symbol char in '" + v.s + "'");
            return v.s;
        }
        if (v.arr.empty() || v.arr[0].kind != JVal::Str) throw CompileError("MathJSON array must start with operator string");
        const std::string& head = v.arr[0].s;
        if (head == "ForAll" || head == "Exists") {
            if (v.arr.size() != 3 || v.arr[1].kind != JVal::Arr || v.arr[1].arr.size() != 3 ||
                v.arr[1].arr[0].s != "TypedVar") throw CompileError("malformed " + head + " node in MathJSON");
            std::string kw = (head == "ForAll") ? "forall" : "exists";
            if (!not_by_sym.count(kw)) throw CompileError("spec does not declare binder '" + kw + "'");
            return kw + " " + v.arr[1].arr[1].s + ": " + v.arr[1].arr[2].s + ", " + emit(v.arr[2], 0);
        }
        // Standard MathJSON arithmetic/relation mapping (fail-closed if spec lacks operator)
        static const std::unordered_map<std::string, std::string> kStd = {
            {"Add", "+"}, {"Subtract", "-"}, {"Multiply", "*"}, {"Divide", "/"},
            {"Power", "^"}, {"Equal", "="}, {"Interval", "["},
        };
        auto kit = kStd.find(head);
        if (kit != kStd.end()) {
            auto nit = not_by_sym.find(kit->second);
            if (nit == not_by_sym.end()) throw CompileError("spec does not declare notation for '" + head + "'");
            const auto& nd = nit->second;
            if (nd.fixity == Fixity::Circumfix) {
                if (v.arr.size() != 3) throw CompileError(head + " expects exactly 2 arguments");
                return nd.symbol + emit(v.arr[1], 0) + nd.sep_symbol + " " + emit(v.arr[2], 0) + nd.close_symbol;
            }
            if (v.arr.size() != 3) throw CompileError(head + " expects exactly 2 arguments (fail-closed)");
            std::string l = emit(v.arr[1], nd.prec);
            std::string r = emit(v.arr[2], nd.fixity == Fixity::InfixR ? nd.prec : nd.prec + 1);
            std::string out = l + " " + nd.symbol + " " + r;
            if (nd.prec < parent_prec) return "(" + out + ")";
            return out;
        }
        if (head == "InvisibleOperator") throw CompileError("implicit multiplication (InvisibleOperator) is forbidden; use explicit Multiply");
        auto ait = arities.find(head);
        if (ait == arities.end()) throw CompileError("unknown MathJSON symbol/operator '" + head + "'");
        if (v.arr.size() - 1 != ait->second) throw CompileError("arity mismatch for '" + head + "'");
        std::string out = head + "(";
        for (size_t i = 1; i < v.arr.size(); i++) { if (i > 1) out += ", "; out += emit(v.arr[i], 0); }
        return out + ")";
    };
    return emit(root, 0);
}

} // namespace mathlang
