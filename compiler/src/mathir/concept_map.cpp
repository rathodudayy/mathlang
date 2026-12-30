#include "mathir_ast.hpp"
#include "mathlang.hpp"
#include <cctype>
#include <fstream>
#include <sstream>

namespace mathlang::mathir {

std::string mir_json_esc(const std::string& s) {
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

namespace {
struct JParser {
    const std::string& s;
    size_t pos = 0;
    int line_no = 1;

    void ws() {
        while (pos < s.size() && (s[pos] == ' ' || s[pos] == '\t' || s[pos] == '\r' || s[pos] == '\n')) pos++;
    }
    [[noreturn]] void fail(const std::string& msg) {
        throw CompileError("NDJSON/JSON error at line " + std::to_string(line_no) + ": " + msg);
    }
    std::string parse_str() {
        if (pos >= s.size() || s[pos] != '"') fail("expected '\"'");
        pos++;
        std::string out;
        while (pos < s.size()) {
            char c = s[pos++];
            if (c == '"') return out;
            if (c == '\\') {
                if (pos >= s.size()) fail("unterminated escape");
                char e = s[pos++];
                if (e == '"') out.push_back('"');
                else if (e == '\\') out.push_back('\\');
                else if (e == '/') out.push_back('/');
                else if (e == 'b') out.push_back('\b');
                else if (e == 'f') out.push_back('\f');
                else if (e == 'n') out.push_back('\n');
                else if (e == 'r') out.push_back('\r');
                else if (e == 't') out.push_back('\t');
                else if (e == 'u') {
                    if (pos + 4 > s.size()) fail("short \\u escape");
                    uint32_t cp = 0;
                    for (int k = 0; k < 4; k++) {
                        char h = s[pos++];
                        cp <<= 4;
                        if (h >= '0' && h <= '9') cp |= uint32_t(h - '0');
                        else if (h >= 'a' && h <= 'f') cp |= uint32_t(h - 'a' + 10);
                        else if (h >= 'A' && h <= 'F') cp |= uint32_t(h - 'A' + 10);
                        else fail("bad hex digit in \\u");
                    }
                    if (cp < 0x80) out.push_back(static_cast<char>(cp));
                    else if (cp < 0x800) {
                        out.push_back(static_cast<char>(0xC0 | (cp >> 6)));
                        out.push_back(static_cast<char>(0x80 | (cp & 0x3F)));
                    } else {
                        out.push_back(static_cast<char>(0xE0 | (cp >> 12)));
                        out.push_back(static_cast<char>(0x80 | ((cp >> 6) & 0x3F)));
                        out.push_back(static_cast<char>(0x80 | (cp & 0x3F)));
                    }
                } else fail("unknown escape");
            } else {
                out.push_back(c);
            }
        }
        fail("unterminated string");
    }
    JsonVal parse_val() {
        ws();
        if (pos >= s.size()) fail("unexpected EOF");
        char c = s[pos];
        JsonVal v;
        if (c == 'n') {
            if (s.compare(pos, 4, "null") != 0) fail("invalid literal");
            pos += 4; v.kind = JsonVal::Null; return v;
        }
        if (c == 't') {
            if (s.compare(pos, 4, "true") != 0) fail("invalid literal");
            pos += 4; v.kind = JsonVal::Bool; v.b = true; return v;
        }
        if (c == 'f') {
            if (s.compare(pos, 5, "false") != 0) fail("invalid literal");
            pos += 5; v.kind = JsonVal::Bool; v.b = false; return v;
        }
        if (c == '"') { v.kind = JsonVal::Str; v.s = parse_str(); return v; }
        if (c == '[') {
            pos++; v.kind = JsonVal::Arr; ws();
            if (pos < s.size() && s[pos] == ']') { pos++; return v; }
            while (true) {
                v.arr.push_back(parse_val());
                ws();
                if (pos >= s.size()) fail("unterminated array");
                if (s[pos] == ']') { pos++; return v; }
                if (s[pos] != ',') fail("expected ',' in array");
                pos++;
            }
        }
        if (c == '{') {
            pos++; v.kind = JsonVal::Obj; ws();
            if (pos < s.size() && s[pos] == '}') { pos++; return v; }
            while (true) {
                ws();
                std::string k = parse_str();
                ws();
                if (pos >= s.size() || s[pos] != ':') fail("expected ':' in object");
                pos++;
                v.obj[k] = parse_val();
                ws();
                if (pos >= s.size()) fail("unterminated object");
                if (s[pos] == '}') { pos++; return v; }
                if (s[pos] != ',') fail("expected ',' in object");
                pos++;
            }
        }
        if (c == '-' || std::isdigit(static_cast<unsigned char>(c))) {
            size_t st = pos;
            if (s[pos] == '-') pos++;
            if (pos >= s.size() || !std::isdigit(static_cast<unsigned char>(s[pos]))) fail("bad number");
            while (pos < s.size() && std::isdigit(static_cast<unsigned char>(s[pos]))) pos++;
            if (pos < s.size() && (s[pos] == '.' || s[pos] == 'e' || s[pos] == 'E')) {
                while (pos < s.size() && (std::isdigit(static_cast<unsigned char>(s[pos])) ||
                       s[pos] == '.' || s[pos] == 'e' || s[pos] == 'E' || s[pos] == '+' || s[pos] == '-')) pos++;
                v.kind = JsonVal::Str; v.s = s.substr(st, pos - st); return v;
            }
            v.kind = JsonVal::Int;
            v.s = s.substr(st, pos - st);
            try { v.i = std::stoll(v.s); } catch (...) { v.i = 0; }
            return v;
        }
        fail(std::string("unexpected character '") + c + "'");
    }
};
} // namespace

JsonVal parse_json_strict(const std::string& line, int line_no) {
    JParser p{line, 0, line_no};
    JsonVal v = p.parse_val();
    p.ws();
    if (p.pos != line.size()) p.fail("trailing garbage after JSON value");
    return v;
}

ConceptMap load_concept_map(const std::string& path) {
    std::ifstream f(path, std::ios::binary);
    if (!f) throw CompileError("cannot open concept map: " + path);
    std::ostringstream ss; ss << f.rdbuf();
    JsonVal root = parse_json_strict(ss.str(), 1);
    if (root.kind != JsonVal::Obj) throw CompileError("concept map must be a JSON object");

    ConceptMap cm;
    if (root.has("target_spec")) cm.target_spec = root.at("target_spec").s;
    if (root.has("forbidden_axioms")) {
        for (const auto& x : root.at("forbidden_axioms").arr) cm.forbidden_axioms.insert(x.s);
    }
    if (root.has("transparent_unwraps")) {
        for (const auto& x : root.at("transparent_unwraps").arr) cm.transparent_unwraps.insert(x.s);
    }
    if (root.has("types")) {
        for (const auto& [k, v] : root.at("types").obj) cm.types[k] = v.s;
    }
    if (root.has("constants")) {
        for (const auto& row : root.at("constants").arr) {
            ConceptRule r;
            r.lean_name = row.at("lean").s;
            r.target = row.at("target").s;
            r.arity = row.has("arity") ? static_cast<int>(row.at("arity").i) : 0;
            r.drop_args = row.has("drop_args") ? static_cast<int>(row.at("drop_args").i) : 0;
            r.drop_tail = row.has("drop_tail") ? static_cast<int>(row.at("drop_tail").i) : 0;
            r.is_infix = row.has("infix") ? row.at("infix").b : false;
            r.is_prefix = row.has("prefix") ? row.at("prefix").b : false;
            r.prec = row.has("prec") ? static_cast<int>(row.at("prec").i) : 0;
            r.bridge_id = row.has("bridge_id") ? row.at("bridge_id").s : "";
            cm.rules[r.lean_name] = std::move(r);
        }
    }
    return cm;
}

static void dump_ir_node(std::ostringstream& o, const IRNodePtr& n) {
    if (!n) { o << "null"; return; }
    o << "{\"kind\":";
    switch (n->kind) {
        case IRKind::Var: o << "\"Var\",\"name\":\"" << mir_json_esc(n->text) << "\""; break;
        case IRKind::Sym: o << "\"Sym\",\"name\":\"" << mir_json_esc(n->text) << "\""; break;
        case IRKind::LitNat: o << "\"LitNat\",\"value\":\"" << mir_json_esc(n->text) << "\""; break;
        case IRKind::App:
            o << "\"App\",\"fn\":\"" << mir_json_esc(n->text) << "\",\"args\":[";
            for (size_t i = 0; i < n->args.size(); i++) { if (i) o << ","; dump_ir_node(o, n->args[i]); }
            o << "]";
            break;
        case IRKind::Lam:
            o << "\"Lam\",\"name\":\"" << mir_json_esc(n->text) << "\",\"ty\":"; dump_ir_node(o, n->ty);
            o << ",\"body\":"; dump_ir_node(o, n->body);
            break;
        case IRKind::Forall:
            o << "\"Forall\",\"name\":\"" << mir_json_esc(n->text) << "\",\"ty\":"; dump_ir_node(o, n->ty);
            o << ",\"body\":"; dump_ir_node(o, n->body);
            break;
        case IRKind::Eq:
            o << "\"Eq\",\"lhs\":"; dump_ir_node(o, n->val);
            o << ",\"rhs\":"; dump_ir_node(o, n->body);
            break;
        case IRKind::Let:
            o << "\"Let\",\"name\":\"" << mir_json_esc(n->text) << "\",\"val\":"; dump_ir_node(o, n->val);
            o << ",\"body\":"; dump_ir_node(o, n->body);
            break;
        case IRKind::Island:
            o << "\"Island\",\"origin\":\"" << mir_json_esc(n->text)
              << "\",\"meta\":\"" << mir_json_esc(n->raw_meta) << "\"";
            break;
    }
    o << "}";
}

std::string serialize_mathir_json(const LiftBundle& bundle) {
    std::ostringstream o;
    o << "{\n  \"schema_version\": 1,\n"
      << "  \"source_system\": \"" << mir_json_esc(bundle.source_system) << "\",\n"
      << "  \"source_meta\": \"" << mir_json_esc(bundle.source_meta) << "\",\n"
      << "  \"stats\": {\"erased_mdata\":" << bundle.stats.erased_mdata
      << ",\"erased_ofnat\":" << bundle.stats.erased_ofnat
      << ",\"erased_typeclass_args\":" << bundle.stats.erased_typeclass_args
      << ",\"unwrapped_transparent\":" << bundle.stats.unwrapped_transparent
      << ",\"island_nodes\":" << bundle.stats.island_nodes
      << ",\"dead_lemmas_pruned\":" << bundle.stats.dead_lemmas_pruned << "},\n"
      << "  \"decls\": [\n";
    for (size_t i = 0; i < bundle.decls.size(); i++) {
        const auto& d = bundle.decls[i];
        if (i) o << ",\n";
        o << "    {\"source_system\":\"" << mir_json_esc(d.source_system)
          << "\",\"source_name\":\"" << mir_json_esc(d.source_name)
          << "\",\"target_name\":\"" << mir_json_esc(d.target_name)
          << "\",\"kind\":\"" << mir_json_esc(d.kind)
          << "\",\"lift_status\":\"" << mir_json_esc(d.lift_status)
          << "\",\"source_axioms\":[";
        for (size_t k = 0; k < d.source_axioms.size(); k++) { if (k) o << ","; o << "\"" << mir_json_esc(d.source_axioms[k]) << "\""; }
        o << "],\"islands\":[";
        bool first_is = true;
        for (const auto& is : d.islands) { if (!first_is) o << ","; first_is = false; o << "\"" << mir_json_esc(is) << "\""; }
        o << "],\"params\":[";
        for (size_t k = 0; k < d.params.size(); k++) {
            if (k) o << ",";
            o << "{\"name\":\"" << mir_json_esc(d.params[k].name) << "\",\"sort\":\"" << mir_json_esc(d.params[k].sort) << "\"}";
        }
        o << "],\"hyps\":[";
        for (size_t k = 0; k < d.hyps.size(); k++) {
            if (k) o << ",";
            o << "{\"name\":\"" << mir_json_esc(d.hyps[k].name) << "\",\"type\":";
            dump_ir_node(o, d.hyps[k].type);
            o << "}";
        }
        o << "],\"concl\":"; dump_ir_node(o, d.concl);
        o << "}";
    }
    o << "\n  ]\n}\n";
    return o.str();
}

} // namespace mathlang::mathir
