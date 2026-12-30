#include "mathlang.hpp"
#include <cctype>
#include <unordered_map>

namespace mathlang {

static const std::unordered_map<std::string, TokKind> kKeywords = {
    {"spec", TokKind::KwSpec}, {"import", TokKind::KwImport},
    {"sort", TokKind::KwSort}, {"provable", TokKind::KwProvable},
    {"strict", TokKind::KwStrict}, {"free", TokKind::KwFree}, {"pure", TokKind::KwPure},
    {"term", TokKind::KwTerm}, {"def", TokKind::KwDef},
    {"axiom", TokKind::KwAxiom}, {"theorem", TokKind::KwTheorem},
    {"proof", TokKind::KwProof}, {"by", TokKind::KwBy},
    {"prefix", TokKind::KwPrefix}, {"infix", TokKind::KwInfix},
    {"infixl", TokKind::KwInfixl}, {"infixr", TokKind::KwInfixr},
    {"postfix", TokKind::KwPostfix}, {"circumfix", TokKind::KwCircumfix},
    {"binder", TokKind::KwBinder}, {"sep", TokKind::KwSep},
    {"fn", TokKind::KwFn}, {"struct", TokKind::KwStruct},
    {"let", TokKind::KwLet}, {"mut", TokKind::KwMut},
    {"if", TokKind::KwIf}, {"else", TokKind::KwElse},
    {"while", TokKind::KwWhile}, {"for", TokKind::KwFor}, {"in", TokKind::KwIn},
    {"break", TokKind::KwBreak}, {"continue", TokKind::KwContinue},
    {"return", TokKind::KwReturn}, {"as", TokKind::KwAs},
    {"true", TokKind::KwTrue}, {"false", TokKind::KwFalse},
    {"and", TokKind::KwAnd}, {"or", TokKind::KwOr}, {"not", TokKind::KwNot},
};

std::vector<Token> tokenize(const std::string& src) {
    std::vector<Token> out;
    size_t i = 0, n = src.size();
    int line = 1, col = 1;
    auto adv = [&]() -> char {
        char c = src[i++];
        if (c == '\n') { line++; col = 1; } else col++;
        return c;
    };
    auto peek = [&](size_t k = 0) -> char { return (i + k < n) ? src[i + k] : '\0'; };

    bool had_sep = true;
    while (i < n) {
        char c = peek();
        if (c == ' ' || c == '\t' || c == '\r' || c == '\n') { adv(); had_sep = true; continue; }
        if (c == '/' && peek(1) == '/') {
            while (i < n && peek() != '\n') adv();
            had_sep = true; continue;
        }
        if (c == '/' && peek(1) == '*') {
            SrcLoc start{line, col};
            adv(); adv(); int depth = 1;
            while (i < n && depth > 0) {
                if (peek() == '/' && peek(1) == '*') { adv(); adv(); depth++; }
                else if (peek() == '*' && peek(1) == '/') { adv(); adv(); depth--; }
                else adv();
            }
            if (depth != 0) throw CompileError("unterminated block comment", start);
            had_sep = true; continue;
        }

        SrcLoc loc{line, col};
        bool adj = !had_sep;
        had_sep = false;

        if (c == '"') {
            adv(); std::string s;
            while (i < n && peek() != '"') {
                char ch = adv();
                if (ch == '\\') {
                    if (i >= n) throw CompileError("unterminated string escape", loc);
                    char e = adv();
                    switch (e) {
                    case 'n': s.push_back('\n'); break;
                    case 'r': s.push_back('\r'); break;
                    case 't': s.push_back('\t'); break;
                    case '\\': s.push_back('\\'); break;
                    case '"': s.push_back('"'); break;
                    case 'x': {
                        auto hx = [](char x) -> int {
                            if (x >= '0' && x <= '9') return x - '0';
                            if (x >= 'a' && x <= 'f') return x - 'a' + 10;
                            if (x >= 'A' && x <= 'F') return x - 'A' + 10;
                            return -1;
                        };
                        int a = hx(adv()), b = hx(adv());
                        if (a < 0 || b < 0) throw CompileError("invalid \\x escape", loc);
                        s.push_back(char((a << 4) | b));
                        break;
                    }
                    default: throw CompileError(std::string("unknown escape \\") + e, loc);
                    }
                } else s.push_back(ch);
            }
            if (i >= n) throw CompileError("unterminated string literal", loc);
            adv();
            out.push_back({TokKind::StrLit, std::move(s), loc, adj});
            continue;
        }

        if (std::isdigit(static_cast<unsigned char>(c))) {
            std::string num;
            bool is_float = false;
            if (c == '0' && (peek(1) == 'x' || peek(1) == 'X')) {
                num.push_back(adv()); num.push_back(adv());
                while (std::isxdigit(static_cast<unsigned char>(peek())) || peek() == '_') num.push_back(adv());
                if (num.size() == 2) throw CompileError("empty hex literal", loc);
            } else if (c == '0' && (peek(1) == 'b' || peek(1) == 'B')) {
                num.push_back(adv()); num.push_back(adv());
                while (peek() == '0' || peek() == '1' || peek() == '_') num.push_back(adv());
                if (num.size() == 2) throw CompileError("empty binary literal", loc);
            } else {
                while (std::isdigit(static_cast<unsigned char>(peek())) || peek() == '_') num.push_back(adv());
                if (peek() == '.' && std::isdigit(static_cast<unsigned char>(peek(1)))) {
                    is_float = true; num.push_back(adv());
                    while (std::isdigit(static_cast<unsigned char>(peek())) || peek() == '_') num.push_back(adv());
                    if (peek() == 'e' || peek() == 'E') {
                        num.push_back(adv());
                        if (peek() == '+' || peek() == '-') num.push_back(adv());
                        if (!std::isdigit(static_cast<unsigned char>(peek()))) throw CompileError("bad float exponent", loc);
                        while (std::isdigit(static_cast<unsigned char>(peek()))) num.push_back(adv());
                    }
                }
            }
            // Fail-closed: ban implicit multiplication like `2x` or malformed `123abc`
            if (std::isalpha(static_cast<unsigned char>(peek())) || peek() == '_') {
                throw CompileError("implicit juxtaposition or trailing identifier after number '" + num + "' is forbidden; write explicit '*'", loc);
            }
            out.push_back({is_float ? TokKind::FloatLit : TokKind::IntLit, std::move(num), loc, adj});
            continue;
        }

        if (std::isalpha(static_cast<unsigned char>(c)) || c == '_') {
            std::string id;
            while (std::isalnum(static_cast<unsigned char>(peek())) || peek() == '_') id.push_back(adv());
            auto it = kKeywords.find(id);
            TokKind k = (it != kKeywords.end()) ? it->second : TokKind::Ident;
            out.push_back({k, std::move(id), loc, adj});
            continue;
        }

        // Multi-char operators
        if (c == '=' && peek(1) == '=' && peek(2) == '>') { adv(); adv(); adv(); out.push_back({TokKind::Arrow, "==>", loc, adj}); continue; }
        if (c == '<' && peek(1) == '=' && peek(2) == '>') { adv(); adv(); adv(); out.push_back({TokKind::Iff, "<=>", loc, adj}); continue; }
        if (c == '/' && peek(1) == '\\') { adv(); adv(); out.push_back({TokKind::AmpAmp, "/\\", loc, adj}); continue; }
        if (c == '\\' && peek(1) == '/') { adv(); adv(); out.push_back({TokKind::PipePipe, "\\/", loc, adj}); continue; }
        if (c == '<' && peek(1) == '-' && peek(2) == '>') { adv(); adv(); adv(); out.push_back({TokKind::Iff, "<->", loc, adj}); continue; }
        if (c == '-' && peek(1) == '>') { adv(); adv(); out.push_back({TokKind::Arrow, "->", loc, adj}); continue; }
        if (c == ':' && peek(1) == '=') { adv(); adv(); out.push_back({TokKind::ColonEq, ":=", loc, adj}); continue; }
        if (c == '|' && peek(1) == '-') { adv(); adv(); out.push_back({TokKind::Turnstile, "|-", loc, adj}); continue; }
        if (c == '=' && peek(1) == '=') { adv(); adv(); out.push_back({TokKind::EqEq, "==", loc, adj}); continue; }
        if (c == '!' && peek(1) == '=') { adv(); adv(); out.push_back({TokKind::NotEq, "!=", loc, adj}); continue; }
        if (c == '<' && peek(1) == '=') { adv(); adv(); out.push_back({TokKind::Le, "<=", loc, adj}); continue; }
        if (c == '>' && peek(1) == '=') { adv(); adv(); out.push_back({TokKind::Ge, ">=", loc, adj}); continue; }
        if (c == '&' && peek(1) == '&') { adv(); adv(); out.push_back({TokKind::AmpAmp, "&&", loc, adj}); continue; }
        if (c == '|' && peek(1) == '|') { adv(); adv(); out.push_back({TokKind::PipePipe, "||", loc, adj}); continue; }
        if (c == '.' && peek(1) == '.') { adv(); adv(); out.push_back({TokKind::DotDot, "..", loc, adj}); continue; }
        if (c == '+' && peek(1) == '=') { adv(); adv(); out.push_back({TokKind::PlusEq, "+=", loc, adj}); continue; }
        if (c == '-' && peek(1) == '=') { adv(); adv(); out.push_back({TokKind::MinusEq, "-=", loc, adj}); continue; }
        if (c == '*' && peek(1) == '=') { adv(); adv(); out.push_back({TokKind::StarEq, "*=", loc, adj}); continue; }

        char ch = adv();
        std::string tx(1, ch);
        TokKind k = TokKind::End;
        switch (ch) {
        case '(': k = TokKind::LParen; break;
        case ')': k = TokKind::RParen; break;
        case '[': k = TokKind::LBracket; break;
        case ']': k = TokKind::RBracket; break;
        case '{': k = TokKind::LBrace; break;
        case '}': k = TokKind::RBrace; break;
        case ',': k = TokKind::Comma; break;
        case ';': k = TokKind::Semi; break;
        case ':': k = TokKind::Colon; break;
        case '.': k = TokKind::Dot; break;
        case '@': k = TokKind::At; break;
        case '=': k = TokKind::Eq; break;
        case '<': k = TokKind::Lt; break;
        case '>': k = TokKind::Gt; break;
        case '+': k = TokKind::Plus; break;
        case '-': k = TokKind::Minus; break;
        case '*': k = TokKind::Star; break;
        case '/': k = TokKind::Slash; break;
        case '%': k = TokKind::Percent; break;
        case '^': k = TokKind::Caret; break;
        case '|': k = TokKind::Pipe; break;
        case '!': k = TokKind::Bang; break;
        default: throw CompileError("unexpected character '" + tx + "'", loc);
        }
        out.push_back({k, std::move(tx), loc, adj});
    }
    out.push_back({TokKind::End, "", {line, col}, true});
    return out;
}

} // namespace mathlang
