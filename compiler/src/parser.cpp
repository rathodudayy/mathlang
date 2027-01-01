#include "mathlang.hpp"
#include <algorithm>
#include <unordered_map>

namespace mathlang {

class Parser {
public:
    Parser(const std::vector<Token>& toks, bool is_spec, const std::vector<NotationDecl>& inherited = {})
        : toks_(toks), is_spec_(is_spec) {
        for (const auto& nd : inherited) register_notation(nd);
    }

    Program parse_program() {
        Program p;
        p.is_spec = is_spec_;
        if (is_spec_) {
            expect(TokKind::KwSpec, "expected 'spec' header in .mspec file");
            p.module_name = parse_qual_ident();
            expect(TokKind::Semi, "expected ';' after spec name");
        }
        while (!at(TokKind::End)) {
            PresMeta leading;
            if (at(TokKind::At)) leading = parse_pres_attrs();
            if (at(TokKind::KwImport)) {
                if (!leading.idea.empty() || !leading.latex.empty() || !leading.mathml.empty() || leading.has_kbd)
                    throw CompileError("attributes cannot be attached to 'import'", cur().loc);
                adv();
                if (at(TokKind::StrLit)) p.imports.push_back(adv().text);
                else p.imports.push_back(parse_qual_ident());
                if (match(TokKind::KwAs)) expect(TokKind::Ident, "expected alias");
                expect(TokKind::Semi, "expected ';'");
            } else if (is_notation_kw(cur().kind)) {
                auto nd = parse_notation();
                merge_meta(nd.meta, leading);
                register_notation(nd);
                p.notations.push_back(std::move(nd));
            } else if (at(TokKind::KwSort)) {
                if (!leading.idea.empty() || !leading.latex.empty() || !leading.mathml.empty() || leading.has_kbd)
                    throw CompileError("attributes cannot be attached to 'sort'", cur().loc);
                if (!is_spec_) throw CompileError("'sort' is only allowed in .mspec files", cur().loc);
                p.sorts.push_back(parse_sort());
            } else if (at(TokKind::KwTerm)) {
                if (!is_spec_) throw CompileError("'term' is only allowed in .mspec files", cur().loc);
                auto t = parse_term();
                merge_meta(t.meta, leading);
                p.terms.push_back(std::move(t));
            } else if (at(TokKind::KwDef)) {
                if (!is_spec_) throw CompileError("'def' is only allowed in .mspec files", cur().loc);
                auto d = parse_def();
                merge_meta(d.meta, leading);
                p.defs.push_back(std::move(d));
            } else if (at(TokKind::KwAxiom)) {
                if (!is_spec_) throw CompileError("'axiom' is only allowed in .mspec files", cur().loc);
                auto ax = parse_stmt_sig(true);
                merge_meta(ax.meta, leading);
                p.axioms.push_back(std::move(ax));
            } else if (at(TokKind::KwTheorem)) {
                if (!is_spec_) throw CompileError("'theorem' is only allowed in .mspec files", cur().loc);
                auto th = parse_stmt_sig(false);
                merge_meta(th.meta, leading);
                p.theorems.push_back(std::move(th));
            } else if (at(TokKind::KwProof)) {
                if (is_spec_) throw CompileError("'proof' is forbidden in .mspec files", cur().loc);
                auto pr = parse_proof_stub();
                if (!leading.idea.empty() && pr.idea.empty()) pr.idea = leading.idea;
                p.proofs.push_back(std::move(pr));
            } else if (at(TokKind::KwStruct)) {
                if (!leading.idea.empty() || !leading.latex.empty() || !leading.mathml.empty() || leading.has_kbd)
                    throw CompileError("attributes cannot be attached to 'struct'", cur().loc);
                if (is_spec_) throw CompileError("'struct' is forbidden in .mspec files", cur().loc);
                p.structs.push_back(parse_struct());
            } else if (at(TokKind::KwPure) || at(TokKind::KwFn)) {
                if (!leading.idea.empty() || !leading.latex.empty() || !leading.mathml.empty() || leading.has_kbd)
                    throw CompileError("attributes cannot be attached to 'fn'", cur().loc);
                if (is_spec_) throw CompileError("'fn' is forbidden in .mspec files", cur().loc);
                p.funcs.push_back(parse_fn());
            } else {
                throw CompileError("unexpected token '" + cur().text + "'", cur().loc);
            }
        }
        return p;
    }

private:
    const std::vector<Token>& toks_;
    size_t pos_ = 0;
    bool is_spec_ = false;

    std::unordered_map<std::string, NotationDecl> prefix_ops_;
    std::unordered_map<std::string, NotationDecl> infix_ops_;
    std::unordered_map<std::string, NotationDecl> postfix_ops_;
    std::unordered_map<std::string, NotationDecl> circumfix_ops_; // keyed by open_sym + "\0" + close_sym
    std::unordered_map<std::string, NotationDecl> binder_ops_;

    const Token& cur() const { return toks_[pos_]; }
    const Token& peek(size_t k = 1) const { return (pos_ + k < toks_.size()) ? toks_[pos_ + k] : toks_.back(); }
    bool at(TokKind k) const { return cur().kind == k; }
    Token adv() { return toks_[pos_++]; }
    bool match(TokKind k) { if (at(k)) { pos_++; return true; } return false; }
    Token expect(TokKind k, const char* msg) {
        if (!at(k)) throw CompileError(std::string(msg) + ", got '" + cur().text + "'", cur().loc);
        return adv();
    }
    static bool is_notation_kw(TokKind k) {
        return k == TokKind::KwPrefix || k == TokKind::KwInfix || k == TokKind::KwInfixl ||
               k == TokKind::KwInfixr || k == TokKind::KwPostfix || k == TokKind::KwCircumfix ||
               k == TokKind::KwBinder;
    }
    std::string parse_qual_ident() {
        std::string s = expect(TokKind::Ident, "expected identifier").text;
        while (match(TokKind::Dot)) s += "." + expect(TokKind::Ident, "expected identifier after '.'").text;
        return s;
    }
    static void merge_meta(PresMeta& dst, const PresMeta& src) {
        if (dst.latex.empty() && !src.latex.empty()) dst.latex = src.latex;
        if (dst.mathml.empty() && !src.mathml.empty()) dst.mathml = src.mathml;
        if (dst.idea.empty() && !src.idea.empty()) dst.idea = src.idea;
        if (!dst.has_kbd && src.has_kbd) { dst.has_kbd = true; dst.kbd = src.kbd; }
    }
    PresMeta parse_pres_attrs() {
        PresMeta m;
        while (match(TokKind::At)) {
            Token tag = expect(TokKind::Ident, "expected attribute name after '@'");
            expect(TokKind::LParen, "expected '(' after attribute");
            if (tag.text == "latex") {
                m.latex = expect(TokKind::StrLit, "expected string in @latex(...)").text;
            } else if (tag.text == "mathml") {
                m.mathml = expect(TokKind::StrLit, "expected string in @mathml(...)").text;
            } else if (tag.text == "idea") {
                m.idea = expect(TokKind::StrLit, "expected string in @idea(...)").text;
            } else if (tag.text == "kbd") {
                m.has_kbd = true;
                do {
                    Token k = expect(TokKind::Ident, "expected kbd key (tab/label/template)");
                    expect(TokKind::Eq, "expected '=' in @kbd");
                    std::string v = expect(TokKind::StrLit, "expected string value in @kbd").text;
                    if (k.text == "tab") m.kbd.tab = v;
                    else if (k.text == "label") m.kbd.label = v;
                    else if (k.text == "template") m.kbd.template_tex = v;
                    else throw CompileError("unknown @kbd key '" + k.text + "'", k.loc);
                } while (match(TokKind::Comma));
            } else {
                throw CompileError("unknown attribute '@" + tag.text + "'", tag.loc);
            }
            expect(TokKind::RParen, "expected ')' after attribute");
        }
        return m;
    }

    int parse_prec() {
        Token t = expect(TokKind::IntLit, "expected integer precedence 0..100");
        int v = 0;
        for (char c : t.text) {
            if (c == '_') continue;
            if (c < '0' || c > '9') throw CompileError("precedence must be decimal integer 0..100", t.loc);
            v = v * 10 + (c - '0');
            if (v > 100) throw CompileError("precedence must be in 0..100", t.loc);
        }
        return v;
    }

    NotationDecl parse_notation() {
        NotationDecl nd;
        nd.loc = cur().loc;
        TokKind k = adv().kind;
        if (k == TokKind::KwCircumfix) {
            nd.fixity = Fixity::Circumfix;
            nd.symbol = expect(TokKind::StrLit, "expected opening delimiter string").text;
            nd.close_symbol = expect(TokKind::StrLit, "expected closing delimiter string").text;
            if (match(TokKind::KwSep)) nd.sep_symbol = expect(TokKind::StrLit, "expected separator string").text;
            nd.prec = 100;
        } else if (k == TokKind::KwBinder) {
            nd.fixity = Fixity::Binder;
            nd.prec = parse_prec();
            if (at(TokKind::StrLit)) nd.symbol = adv().text;
            else nd.symbol = expect(TokKind::Ident, "expected binder keyword").text;
        } else {
            if (k == TokKind::KwPrefix) nd.fixity = Fixity::Prefix;
            else if (k == TokKind::KwInfix) nd.fixity = Fixity::Infix;
            else if (k == TokKind::KwInfixl) nd.fixity = Fixity::InfixL;
            else if (k == TokKind::KwInfixr) nd.fixity = Fixity::InfixR;
            else nd.fixity = Fixity::Postfix;
            nd.prec = parse_prec();
            nd.symbol = expect(TokKind::StrLit, "expected operator symbol string").text;
        }
        expect(TokKind::Eq, "expected '=>' in notation declaration");
        // Lexer produces '=' then '>' for '=>'
        expect(TokKind::Gt, "expected '>' after '=' in '=>'");
        nd.target = parse_qual_ident();
        nd.meta = parse_pres_attrs();
        expect(TokKind::Semi, "expected ';' after notation declaration");
        return nd;
    }

    void register_notation(const NotationDecl& nd) {
        if (nd.fixity == Fixity::Prefix) {
            if (prefix_ops_.count(nd.symbol)) throw CompileError("duplicate prefix notation '" + nd.symbol + "'", nd.loc);
            prefix_ops_[nd.symbol] = nd;
        } else if (nd.fixity == Fixity::Postfix) {
            if (postfix_ops_.count(nd.symbol)) throw CompileError("duplicate postfix notation '" + nd.symbol + "'", nd.loc);
            postfix_ops_[nd.symbol] = nd;
        } else if (nd.fixity == Fixity::Circumfix) {
            std::string key = nd.symbol + '\0' + nd.close_symbol;
            if (circumfix_ops_.count(key)) throw CompileError("duplicate circumfix notation '" + nd.symbol + " " + nd.close_symbol + "'", nd.loc);
            circumfix_ops_[key] = nd;
        } else if (nd.fixity == Fixity::Binder) {
            if (binder_ops_.count(nd.symbol)) throw CompileError("duplicate binder notation '" + nd.symbol + "'", nd.loc);
            binder_ops_[nd.symbol] = nd;
        } else {
            if (infix_ops_.count(nd.symbol)) throw CompileError("duplicate infix notation '" + nd.symbol + "'", nd.loc);
            for (const auto& [sym, ex] : infix_ops_) {
                if (ex.prec == nd.prec && ex.fixity != nd.fixity) {
                    throw CompileError("ambiguous notation precedence " + std::to_string(nd.prec) +
                        " mixing associativity between '" + sym + "' and '" + nd.symbol + "'", nd.loc);
                }
            }
            infix_ops_[nd.symbol] = nd;
        }
    }

    SpecSort parse_sort() {
        SpecSort s; s.loc = cur().loc;
        adv();
        s.name = expect(TokKind::Ident, "expected sort name").text;
        if (match(TokKind::Colon)) {
            while (!at(TokKind::Semi)) {
                if (match(TokKind::KwProvable)) s.flags |= 1;
                else if (match(TokKind::KwStrict)) s.flags |= 2;
                else if (match(TokKind::KwFree)) s.flags |= 4;
                else if (match(TokKind::KwPure)) s.flags |= 8;
                else throw CompileError("unknown sort flag '" + cur().text + "'", cur().loc);
            }
        }
        expect(TokKind::Semi, "expected ';'");
        return s;
    }

    std::vector<FormalBinder> parse_param_sigs() {
        std::vector<FormalBinder> out;
        if (!match(TokKind::LParen)) return out;
        if (!at(TokKind::RParen)) {
            do {
                FormalBinder b;
                if (match(TokKind::LBrace)) {
                    b.is_bound = true;
                    b.name = expect(TokKind::Ident, "expected bound variable name").text;
                    expect(TokKind::RBrace, "expected '}'");
                } else {
                    b.name = expect(TokKind::Ident, "expected parameter name").text;
                }
                expect(TokKind::Colon, "expected ':'");
                b.sort = expect(TokKind::Ident, "expected sort name").text;
                if (match(TokKind::LBrace)) {
                    if (!at(TokKind::RBrace)) {
                        do { b.deps.push_back(expect(TokKind::Ident, "expected dep var").text); } while (match(TokKind::Comma));
                    }
                    expect(TokKind::RBrace, "expected '}'");
                }
                out.push_back(std::move(b));
            } while (match(TokKind::Comma));
        }
        expect(TokKind::RParen, "expected ')'");
        return out;
    }

    SpecTerm parse_term() {
        SpecTerm t; t.loc = cur().loc; adv();
        t.name = expect(TokKind::Ident, "expected term name").text;
        t.params = parse_param_sigs();
        expect(TokKind::Colon, "expected ':'");
        t.ret_sort = expect(TokKind::Ident, "expected return sort").text;
        t.meta = parse_pres_attrs();
        expect(TokKind::Semi, "expected ';'");
        return t;
    }

    SpecDef parse_def() {
        SpecDef d; d.loc = cur().loc; adv();
        if (match(TokKind::LParen)) {
            // Symbolic def pattern: def (a | b) : Prop := ...
            FExprPtr pat = parse_math_expr(0, -1, Fixity::InfixL, "");
            expect(TokKind::RParen, "expected ')' after def pattern");
            if (pat->kind != FormalExpr::Call) throw CompileError("def pattern must apply a notation operator", d.loc);
            d.name = pat->name;
            for (const auto& a : pat->args) {
                if (a->kind != FormalExpr::Var) throw CompileError("def pattern arguments must be parameter names", a->loc);
                d.params.push_back({a->name, "Any", false, {}});
            }
            if (match(TokKind::Colon)) d.ret_sort = expect(TokKind::Ident, "expected sort").text;
            else d.ret_sort = "Prop";
        } else {
            d.name = expect(TokKind::Ident, "expected def name").text;
            d.params = parse_param_sigs();
            expect(TokKind::Colon, "expected ':'");
            d.ret_sort = expect(TokKind::Ident, "expected return sort").text;
        }
        while (at(TokKind::Ident) && cur().text == "dummy") {
            adv();
            expect(TokKind::LParen, "expected '(' after dummy");
            FormalBinder db; db.is_bound = true;
            db.name = expect(TokKind::Ident, "expected dummy var name").text;
            expect(TokKind::Colon, "expected ':'");
            db.sort = expect(TokKind::Ident, "expected dummy sort").text;
            expect(TokKind::RParen, "expected ')'");
            d.dummies.push_back(std::move(db));
        }
        expect(TokKind::ColonEq, "expected ':=' in def");
        d.body = parse_math_expr(0, -1, Fixity::InfixL, "");
        d.meta = parse_pres_attrs();
        expect(TokKind::Semi, "expected ';'");
        return d;
    }

    SpecStmt parse_stmt_sig(bool is_ax) {
        SpecStmt s; s.is_axiom = is_ax; s.loc = cur().loc; adv();
        s.name = expect(TokKind::Ident, "expected statement name").text;
        if (match(TokKind::Colon)) {
            s.concl = parse_math_expr(0, -1, Fixity::InfixL, "");
        } else {
            while (at(TokKind::LParen)) {
                auto grp = parse_param_sigs();
                s.binders.insert(s.binders.end(), grp.begin(), grp.end());
            }
            while (match(TokKind::LBracket)) {
                std::string hn = expect(TokKind::Ident, "expected hypothesis name").text;
                expect(TokKind::Colon, "expected ':'");
                FExprPtr he = parse_math_expr(0, -1, Fixity::InfixL, "");
                expect(TokKind::RBracket, "expected ']'");
                s.hyps.push_back({hn, he});
            }
            expect(TokKind::Turnstile, "expected '|-'");
            s.concl = parse_math_expr(0, -1, Fixity::InfixL, "");
        }
        s.meta = parse_pres_attrs();
        expect(TokKind::Semi, "expected ';'");
        return s;
    }

    std::vector<TacticPtr> parse_tactic_block() {
        expect(TokKind::LBrace, "expected '{'");
        std::vector<TacticPtr> out;
        while (!at(TokKind::RBrace) && !at(TokKind::End)) {
            out.push_back(parse_tactic_stmt());
        }
        expect(TokKind::RBrace, "expected '}'");
        return out;
    }

    TacticPtr parse_tactic_stmt() {
        auto ts = std::make_shared<TacticStep>();
        if (at(TokKind::At)) {
            PresMeta pm = parse_pres_attrs();
            ts->idea = pm.idea;
        }
        ts->loc = cur().loc;
        Token kw = expect(TokKind::Ident, "expected tactic name");
        if (kw.text == "refl") {
            ts->kind = TacticStep::Refl;
            expect(TokKind::Semi, "expected ';'");
        } else if (kw.text == "ring") {
            ts->kind = TacticStep::Ring;
            expect(TokKind::Semi, "expected ';'");
        } else if (kw.text == "nat_ring") {
            ts->kind = TacticStep::NatRing;
            expect(TokKind::Semi, "expected ';'");
        } else if (kw.text == "nat_bin") {
            ts->kind = TacticStep::NatBin;
            expect(TokKind::Semi, "expected ';'");
        } else if (kw.text == "ac_refl") {
            ts->kind = TacticStep::AcRefl;
            expect(TokKind::Semi, "expected ';'");
        } else if (kw.text == "decide_finite" || kw.text == "eval_table") {
            ts->kind = TacticStep::DecideFinite;
            expect(TokKind::Semi, "expected ';'");
        } else if (kw.text == "linarith") {
            ts->kind = TacticStep::Linarith;
            expect(TokKind::Semi, "expected ';'");
        } else if (kw.text == "ordered_ring") {
            ts->kind = TacticStep::OrderedRing;
            expect(TokKind::Semi, "expected ';'");
        } else if (kw.text == "field_simp") {
            ts->kind = TacticStep::FieldSimp;
            expect(TokKind::Semi, "expected ';'");
        } else if (kw.text == "induction") {
            // induction n with { base => { ... }; step k ih => { ... }; };
            ts->kind = TacticStep::Induction;
            ts->name = expect(TokKind::Ident, "expected induction variable").text;
            if (!at(TokKind::Ident) || cur().text != "with") throw CompileError("expected 'with' after induction variable", cur().loc);
            adv();
            expect(TokKind::LBrace, "expected '{' in induction");
            if (!at(TokKind::Ident) || cur().text != "base") throw CompileError("expected 'base' branch in induction", cur().loc);
            adv();
            expect(TokKind::Eq, "expected '=>' after base");
            expect(TokKind::Gt, "expected '>' after '=' in '=>'");
            ts->sub = parse_tactic_block();
            expect(TokKind::Semi, "expected ';' after base branch");
            if (!at(TokKind::Ident) || cur().text != "step") throw CompileError("expected 'step' branch in induction", cur().loc);
            adv();
            ts->dummies.push_back(expect(TokKind::Ident, "expected step variable k").text);
            ts->dummies.push_back(expect(TokKind::Ident, "expected induction hypothesis name").text);
            expect(TokKind::Eq, "expected '=>' after step");
            expect(TokKind::Gt, "expected '>' after '=' in '=>'");
            ts->sub2 = parse_tactic_block();
            expect(TokKind::Semi, "expected ';' after step branch");
            expect(TokKind::RBrace, "expected '}' closing induction");
            expect(TokKind::Semi, "expected ';' after induction");
        } else if (kw.text == "symm") {
            ts->kind = TacticStep::Symm;
            expect(TokKind::Semi, "expected ';'");
        } else if (kw.text == "cong") {
            ts->kind = TacticStep::Cong;
            expect(TokKind::Semi, "expected ';'");
        } else if (kw.text == "unfold") {
            ts->kind = TacticStep::Unfold;
            ts->name = parse_qual_ident();
            if (at(TokKind::Ident) && cur().text == "with") {
                adv();
                do { ts->dummies.push_back(expect(TokKind::Ident, "expected dummy var name").text); } while (match(TokKind::Comma));
            }
            expect(TokKind::Semi, "expected ';'");
        } else if (kw.text == "trans") {
            ts->kind = TacticStep::Trans;
            ts->expr = parse_math_expr(0, -1, Fixity::InfixL, "");
            if (match(TokKind::KwBy)) {
                ts->sub = parse_tactic_block();
            }
            expect(TokKind::Semi, "expected ';'");
        } else if (kw.text == "exact") {
            ts->kind = TacticStep::Exact;
            ts->expr = parse_math_expr(0, -1, Fixity::InfixL, "");
            expect(TokKind::Semi, "expected ';'");
        } else if (kw.text == "apply") {
            ts->kind = TacticStep::Apply;
            ts->name = parse_qual_ident();
            if (match(TokKind::LParen)) {
                if (!at(TokKind::RParen)) {
                    do { ts->args.push_back(parse_math_expr(0, -1, Fixity::InfixL, "")); } while (match(TokKind::Comma));
                }
                expect(TokKind::RParen, "expected ')'");
            }
            if (at(TokKind::Ident) && cur().text == "using") {
                adv();
                do { ts->using_hyps.push_back(expect(TokKind::Ident, "expected hypothesis/local name").text); } while (match(TokKind::Comma));
            }
            expect(TokKind::Semi, "expected ';'");
        } else if (kw.text == "rw") {
            ts->kind = TacticStep::Rw;
            if (at(TokKind::Lt) && peek(1).kind == TokKind::Minus) { adv(); adv(); ts->reverse = true; }
            ts->name = parse_qual_ident();
            if (match(TokKind::LParen)) {
                if (!at(TokKind::RParen)) {
                    do { ts->args.push_back(parse_math_expr(0, -1, Fixity::InfixL, "")); } while (match(TokKind::Comma));
                }
                expect(TokKind::RParen, "expected ')'");
            }
            expect(TokKind::Semi, "expected ';'");
        } else if (kw.text == "have" || kw.text == "step") {
            ts->kind = TacticStep::Have;
            ts->is_step = (kw.text == "step");
            ts->name = expect(TokKind::Ident, "expected local lemma name").text;
            expect(TokKind::Colon, "expected ':'");
            ts->expr = parse_math_expr(0, -1, Fixity::InfixL, "");
            expect(TokKind::ColonEq, "expected ':='");
            if (match(TokKind::KwBy)) {
                ts->sub = parse_tactic_block();
            } else {
                auto ex = std::make_shared<TacticStep>();
                ex->kind = TacticStep::Exact; ex->loc = cur().loc;
                ex->expr = parse_math_expr(0, -1, Fixity::InfixL, "");
                ts->sub.push_back(ex);
            }
            expect(TokKind::Semi, "expected ';'");
        } else if (kw.text == "calc") {
            ts->kind = TacticStep::Calc;
            expect(TokKind::LBrace, "expected '{' after calc");
            bool first = true;
            while (!at(TokKind::RBrace) && !at(TokKind::End)) {
                CalcStep cs;
                if (at(TokKind::At)) cs.idea = parse_pres_attrs().idea;
                cs.loc = cur().loc;
                if (first) {
                    // Parse `lhs = rhs by { ... };` where '=' is top-level equality
                    FExprPtr eq_expr = parse_math_expr(0, -1, Fixity::InfixL, "");
                    if (eq_expr->kind != FormalExpr::Call || eq_expr->args.size() != 2)
                        throw CompileError("calc line must be an equality 'lhs = rhs'", cs.loc);
                    cs.lhs = eq_expr->args[0];
                    cs.rhs = eq_expr->args[1];
                    first = false;
                } else {
                    expect(TokKind::Eq, "expected '=' starting calc continuation step");
                    cs.rhs = parse_math_expr(0, -1, Fixity::InfixL, "");
                }
                expect(TokKind::KwBy, "expected 'by' after calc step");
                cs.tactic = parse_tactic_block();
                expect(TokKind::Semi, "expected ';' after calc step");
                ts->calc_steps.push_back(std::move(cs));
            }
            expect(TokKind::RBrace, "expected '}' closing calc");
            expect(TokKind::Semi, "expected ';' after calc block");
        } else {
            throw CompileError("unknown tactic '" + kw.text + "'", kw.loc);
        }
        return ts;
    }

    ProofDeclStub parse_proof_stub() {
        ProofDeclStub ps; ps.loc = cur().loc; adv();
        ps.name = parse_qual_ident();
        while (at(TokKind::LParen)) {
            auto grp = parse_param_sigs();
            ps.binders.insert(ps.binders.end(), grp.begin(), grp.end());
        }
        while (match(TokKind::LBracket)) {
            std::string hn = expect(TokKind::Ident, "expected hypothesis name").text;
            expect(TokKind::Colon, "expected ':'");
            FExprPtr he = parse_math_expr(0, -1, Fixity::InfixL, "");
            expect(TokKind::RBracket, "expected ']'");
            ps.hyps.push_back({hn, he});
        }
        expect(TokKind::Turnstile, "expected '|-' in proof");
        ps.concl = parse_math_expr(0, -1, Fixity::InfixL, "");
        if (at(TokKind::At)) {
            PresMeta pm = parse_pres_attrs();
            if (!pm.idea.empty()) ps.idea = pm.idea;
        }
        expect(TokKind::ColonEq, "expected ':=' in proof");
        if (match(TokKind::KwBy)) {
            ps.is_by_block = true;
            ps.tactics = parse_tactic_block();
        } else {
            ps.is_by_block = false;
            ps.proof_expr = parse_math_expr(0, -1, Fixity::InfixL, "");
        }
        expect(TokKind::Semi, "expected ';' after proof");
        return ps;
    }

    // Dynamic Pratt parser for symbol-first math expressions (fail-closed)
    FExprPtr parse_math_primary() {
        Token t = cur();
        // Binder notation: e.g. forall x: Nat, body
        if (binder_ops_.count(t.text) && (t.kind == TokKind::Ident)) {
            const NotationDecl& nd = binder_ops_[t.text];
            adv();
            std::string vn = expect(TokKind::Ident, "expected bound variable name").text;
            std::string vs = "Nat";
            if (match(TokKind::Colon)) vs = expect(TokKind::Ident, "expected binder sort").text;
            expect(TokKind::Comma, "expected ',' after binder variable");
            FExprPtr body = parse_math_expr(nd.prec, -1, Fixity::InfixL, "");
            auto e = std::make_shared<FormalExpr>();
            e->kind = FormalExpr::BinderApp; e->name = nd.target;
            e->var_name = vn; e->var_sort = vs; e->args.push_back(body); e->loc = t.loc;
            return e;
        }
        // Prefix notation
        if (prefix_ops_.count(t.text)) {
            const NotationDecl& nd = prefix_ops_[t.text];
            adv();
            FExprPtr arg = parse_math_expr(nd.prec, -1, Fixity::InfixL, "");
            auto e = std::make_shared<FormalExpr>();
            e->kind = FormalExpr::Call; e->name = nd.target; e->args.push_back(arg); e->loc = t.loc;
            return e;
        }
        // Circumfix notation (e.g. [a, b] or |x|)
        for (const auto& [key, nd] : circumfix_ops_) {
            if (t.text == nd.symbol) {
                adv();
                auto e = std::make_shared<FormalExpr>();
                e->kind = FormalExpr::Call; e->name = nd.target; e->loc = t.loc;
                if (cur().text != nd.close_symbol) {
                    e->args.push_back(parse_math_expr(0, -1, Fixity::InfixL, ""));
                    while (!nd.sep_symbol.empty() && cur().text == nd.sep_symbol) {
                        adv();
                        e->args.push_back(parse_math_expr(0, -1, Fixity::InfixL, ""));
                    }
                }
                if (cur().text != nd.close_symbol)
                    throw CompileError("expected closing '" + nd.close_symbol + "'", cur().loc);
                adv();
                return e;
            }
        }
        if (match(TokKind::LParen)) {
            FExprPtr inner = parse_math_expr(0, -1, Fixity::InfixL, "");
            expect(TokKind::RParen, "expected ')'");
            return inner;
        }
        if (at(TokKind::IntLit)) {
            adv();
            auto e = std::make_shared<FormalExpr>();
            e->kind = FormalExpr::IntConst; e->name = t.text; e->loc = t.loc;
            return e;
        }
        if (at(TokKind::Ident)) {
            std::string name = parse_qual_ident();
            auto e = std::make_shared<FormalExpr>();
            if (match(TokKind::LParen)) {
                e->kind = FormalExpr::Call; e->name = name; e->loc = t.loc;
                if (!at(TokKind::RParen)) {
                    do { e->args.push_back(parse_math_expr(0, -1, Fixity::InfixL, "")); } while (match(TokKind::Comma));
                }
                expect(TokKind::RParen, "expected ')'");
            } else {
                e->kind = FormalExpr::Var; e->name = name; e->loc = t.loc;
            }
            return e;
        }
        throw CompileError("expected math expression, got '" + t.text + "'", t.loc);
    }

    FExprPtr parse_math_expr(int min_prec, int prev_prec, Fixity prev_fix, const std::string& prev_sym) {
        FExprPtr lhs = parse_math_primary();
        int lp = prev_prec;
        Fixity lf = prev_fix;
        std::string ls = prev_sym;
        while (!at(TokKind::End)) {
            Token op = cur();
            // Postfix operator
            if (postfix_ops_.count(op.text)) {
                const NotationDecl& nd = postfix_ops_[op.text];
                if (nd.prec < min_prec) break;
                adv();
                auto e = std::make_shared<FormalExpr>();
                e->kind = FormalExpr::Call; e->name = nd.target; e->args.push_back(lhs); e->loc = op.loc;
                lhs = e;
                continue;
            }
            // Infix operator
            auto it = infix_ops_.find(op.text);
            if (it != infix_ops_.end()) {
                const NotationDecl& nd = it->second;
                if (nd.prec < min_prec) break;
                if (nd.prec == lp && (lf == Fixity::Infix || nd.fixity == Fixity::Infix)) {
                    throw CompileError("ambiguous unparenthesized chain '" + ls + "' and '" + nd.symbol + "'", op.loc);
                }
                adv();
                int next_min = (nd.fixity == Fixity::InfixR) ? nd.prec : (nd.prec + 1);
                FExprPtr rhs = parse_math_expr(next_min, nd.prec, nd.fixity, nd.symbol);
                auto e = std::make_shared<FormalExpr>();
                e->kind = FormalExpr::Call; e->name = nd.target; e->args = {lhs, rhs}; e->loc = op.loc;
                lhs = e;
                lp = nd.prec; lf = nd.fixity; ls = nd.symbol;
                continue;
            }
            // Fail-closed: detect implicit juxtaposition like `2 (x)`, `(a) (b)`, `x y`
            if (op.kind == TokKind::Ident || op.kind == TokKind::IntLit ||
                (op.kind == TokKind::LParen && op.adj_prev)) {
                // Only reject if not a delimiter/keyword closing the enclosing construct
                if (!is_notation_kw(op.kind)) {
                    throw CompileError("implicit juxtaposition before '" + op.text + "' is forbidden; write explicit '*'", op.loc);
                }
            }
            if (op.kind == TokKind::LParen && !op.adj_prev) {
                throw CompileError("implicit juxtaposition before '(' is forbidden; write explicit '*'", op.loc);
            }
            break;
        }
        return lhs;
    }

    // =====================================================================
    // EXECUTABLE CODE PARSER
    // =====================================================================
    Type parse_type() {
        Token t = cur();
        if (match(TokKind::LParen)) {
            Type tup; tup.kind = TypeKind::Tuple;
            tup.params.push_back(parse_type());
            while (match(TokKind::Comma)) tup.params.push_back(parse_type());
            expect(TokKind::RParen, "expected ')'");
            if (tup.params.size() == 1) return tup.params[0];
            return tup;
        }
        expect(TokKind::Ident, "expected type name");
        if (t.text == "Unit") return {TypeKind::Unit, "", {}};
        if (t.text == "Bool") return {TypeKind::Bool, "", {}};
        if (t.text == "i64") return {TypeKind::I64, "", {}};
        if (t.text == "u64") return {TypeKind::U64, "", {}};
        if (t.text == "f64") return {TypeKind::F64, "", {}};
        if (t.text == "Int") return {TypeKind::Int, "", {}};
        if (t.text == "Rat") return {TypeKind::Rat, "", {}};
        if (t.text == "String") return {TypeKind::String, "", {}};
        if (t.text == "Array") {
            expect(TokKind::Lt, "expected '<' after Array");
            Type elem = parse_type();
            expect(TokKind::Gt, "expected '>' after Array element type");
            return {TypeKind::Array, "", {elem}};
        }
        return {TypeKind::Struct, t.text, {}};
    }

    StructDecl parse_struct() {
        StructDecl sd; sd.loc = cur().loc; adv();
        sd.name = expect(TokKind::Ident, "expected struct name").text;
        expect(TokKind::LBrace, "expected '{'");
        while (!at(TokKind::RBrace)) {
            Token fn = expect(TokKind::Ident, "expected field name");
            expect(TokKind::Colon, "expected ':'");
            Type ft = parse_type();
            sd.fields.push_back({fn.text, ft, fn.loc});
            if (!match(TokKind::Comma)) match(TokKind::Semi);
        }
        expect(TokKind::RBrace, "expected '}'");
        return sd;
    }

    FnDecl parse_fn() {
        FnDecl f; f.loc = cur().loc;
        f.is_pure = match(TokKind::KwPure);
        expect(TokKind::KwFn, "expected 'fn'");
        f.name = expect(TokKind::Ident, "expected function name").text;
        expect(TokKind::LParen, "expected '('");
        if (!at(TokKind::RParen)) {
            do {
                Token pn = expect(TokKind::Ident, "expected param name");
                expect(TokKind::Colon, "expected ':'");
                Type pt = parse_type();
                f.params.push_back({pn.text, pt, pn.loc});
            } while (match(TokKind::Comma));
        }
        expect(TokKind::RParen, "expected ')'");
        if (match(TokKind::Arrow)) f.ret_type = parse_type();
        f.body = parse_block();
        return f;
    }

    std::vector<StmtPtr> parse_block() {
        expect(TokKind::LBrace, "expected '{'");
        std::vector<StmtPtr> stmts;
        while (!at(TokKind::RBrace)) stmts.push_back(parse_stmt());
        expect(TokKind::RBrace, "expected '}'");
        return stmts;
    }

    StmtPtr parse_stmt() {
        auto s = std::make_shared<Stmt>();
        s->loc = cur().loc;
        if (match(TokKind::KwLet)) {
            s->kind = Stmt::Let;
            s->is_mut = match(TokKind::KwMut);
            s->name = expect(TokKind::Ident, "expected variable name").text;
            if (match(TokKind::Colon)) { s->has_type = true; s->decl_type = parse_type(); }
            expect(TokKind::Eq, "expected '=' in let");
            s->expr = parse_expr(0);
            expect(TokKind::Semi, "expected ';'");
            return s;
        }
        if (match(TokKind::KwIf)) {
            s->kind = Stmt::If;
            s->expr = parse_expr(0);
            s->body = parse_block();
            if (match(TokKind::KwElse)) {
                if (at(TokKind::KwIf)) s->else_body.push_back(parse_stmt());
                else s->else_body = parse_block();
            }
            return s;
        }
        if (match(TokKind::KwWhile)) {
            s->kind = Stmt::While;
            s->expr = parse_expr(0);
            s->body = parse_block();
            return s;
        }
        if (match(TokKind::KwFor)) {
            s->kind = Stmt::For;
            s->name = expect(TokKind::Ident, "expected loop variable").text;
            expect(TokKind::KwIn, "expected 'in'");
            s->expr = parse_expr(0);
            expect(TokKind::DotDot, "expected '..' in for range");
            s->expr2 = parse_expr(0);
            s->body = parse_block();
            return s;
        }
        if (match(TokKind::KwReturn)) {
            s->kind = Stmt::Return;
            if (!at(TokKind::Semi)) s->expr = parse_expr(0);
            expect(TokKind::Semi, "expected ';'");
            return s;
        }
        if (match(TokKind::KwBreak)) { s->kind = Stmt::Break; expect(TokKind::Semi, "expected ';'"); return s; }
        if (match(TokKind::KwContinue)) { s->kind = Stmt::Continue; expect(TokKind::Semi, "expected ';'"); return s; }
        if (at(TokKind::LBrace)) { s->kind = Stmt::Block; s->body = parse_block(); return s; }

        ExprPtr lhs = parse_expr(0);
        if (at(TokKind::Eq) || at(TokKind::PlusEq) || at(TokKind::MinusEq) || at(TokKind::StarEq)) {
            s->kind = Stmt::Assign;
            s->assign_op = adv().text;
            s->target = lhs;
            s->expr = parse_expr(0);
            expect(TokKind::Semi, "expected ';'");
            return s;
        }
        s->kind = Stmt::ExprStmt;
        s->expr = lhs;
        expect(TokKind::Semi, "expected ';'");
        return s;
    }

    static int bin_prec(TokKind k, bool& right_assoc) {
        right_assoc = false;
        switch (k) {
        case TokKind::PipePipe: case TokKind::KwOr: return 10;
        case TokKind::AmpAmp: case TokKind::KwAnd: return 20;
        case TokKind::EqEq: case TokKind::NotEq:
        case TokKind::Lt: case TokKind::Le: case TokKind::Gt: case TokKind::Ge: return 30;
        case TokKind::Plus: case TokKind::Minus: return 40;
        case TokKind::Star: case TokKind::Slash: case TokKind::Percent: return 50;
        case TokKind::Caret: right_assoc = true; return 60;
        default: return -1;
        }
    }

    ExprPtr parse_primary() {
        Token t = cur();
        if (at(TokKind::IntLit)) {
            adv();
            if (at(TokKind::LParen) && cur().adj_prev)
                throw CompileError("implicit multiplication before '(' is forbidden; write explicit '*'", cur().loc);
            auto e = std::make_shared<Expr>(); e->kind = Expr::IntLit; e->text = t.text; e->loc = t.loc; return e;
        }
        if (at(TokKind::FloatLit)) {
            adv(); auto e = std::make_shared<Expr>(); e->kind = Expr::FloatLit; e->text = t.text; e->loc = t.loc; return e;
        }
        if (match(TokKind::KwTrue)) { auto e = std::make_shared<Expr>(); e->kind = Expr::BoolLit; e->text = "true"; e->loc = t.loc; return e; }
        if (match(TokKind::KwFalse)) { auto e = std::make_shared<Expr>(); e->kind = Expr::BoolLit; e->text = "false"; e->loc = t.loc; return e; }
        if (at(TokKind::StrLit)) {
            adv(); auto e = std::make_shared<Expr>(); e->kind = Expr::StrLit; e->text = t.text; e->loc = t.loc; return e;
        }
        if (match(TokKind::LBracket)) {
            auto e = std::make_shared<Expr>(); e->kind = Expr::ArrayLit; e->loc = t.loc;
            if (!at(TokKind::RBracket)) {
                do { e->args.push_back(parse_expr(0)); } while (match(TokKind::Comma));
            }
            expect(TokKind::RBracket, "expected ']'");
            return e;
        }
        if (match(TokKind::LParen)) {
            ExprPtr first = parse_expr(0);
            if (match(TokKind::Comma)) {
                auto e = std::make_shared<Expr>(); e->kind = Expr::TupleLit; e->loc = t.loc;
                e->args.push_back(first);
                do { e->args.push_back(parse_expr(0)); } while (match(TokKind::Comma));
                expect(TokKind::RParen, "expected ')'");
                return e;
            }
            expect(TokKind::RParen, "expected ')'");
            return first;
        }
        if (at(TokKind::Ident)) {
            adv();
            // Struct literal lookahead: Ident { field: expr ... }
            if (at(TokKind::LBrace) && peek(1).kind == TokKind::Ident && peek(2).kind == TokKind::Colon) {
                adv();
                auto e = std::make_shared<Expr>(); e->kind = Expr::StructLit; e->text = t.text; e->loc = t.loc;
                while (!at(TokKind::RBrace)) {
                    Token fn = expect(TokKind::Ident, "expected field name");
                    expect(TokKind::Colon, "expected ':'");
                    e->field_names.push_back(fn.text);
                    e->args.push_back(parse_expr(0));
                    if (!match(TokKind::Comma)) match(TokKind::Semi);
                }
                expect(TokKind::RBrace, "expected '}'");
                return e;
            }
            if (match(TokKind::LParen)) {
                auto e = std::make_shared<Expr>(); e->kind = Expr::Call; e->text = t.text; e->loc = t.loc;
                if (!at(TokKind::RParen)) {
                    do { e->args.push_back(parse_expr(0)); } while (match(TokKind::Comma));
                }
                expect(TokKind::RParen, "expected ')'");
                return e;
            }
            auto e = std::make_shared<Expr>(); e->kind = Expr::Var; e->text = t.text; e->loc = t.loc; return e;
        }
        throw CompileError("expected expression, got '" + t.text + "'", t.loc);
    }

    ExprPtr parse_postfix() {
        ExprPtr e = parse_primary();
        for (;;) {
            if (match(TokKind::LBracket)) {
                auto ix = std::make_shared<Expr>(); ix->kind = Expr::Index; ix->loc = e->loc;
                ix->args = {e, parse_expr(0)};
                expect(TokKind::RBracket, "expected ']'");
                e = ix;
            } else if (match(TokKind::Dot)) {
                Token fn = at(TokKind::IntLit) ? adv() : expect(TokKind::Ident, "expected field name");
                auto fl = std::make_shared<Expr>(); fl->kind = Expr::Field; fl->text = fn.text; fl->loc = fn.loc;
                fl->args = {e};
                e = fl;
            } else if (match(TokKind::KwAs)) {
                auto cs = std::make_shared<Expr>(); cs->kind = Expr::Cast; cs->loc = e->loc;
                cs->cast_type = parse_type(); cs->args = {e};
                e = cs;
            } else if (at(TokKind::LParen) && cur().adj_prev) {
                throw CompileError("implicit multiplication before '(' is forbidden; write explicit '*'", cur().loc);
            } else break;
        }
        return e;
    }

    ExprPtr parse_unary() {
        if (at(TokKind::Minus) || at(TokKind::Bang) || at(TokKind::KwNot)) {
            Token t = adv();
            auto e = std::make_shared<Expr>(); e->kind = Expr::Unary; e->text = (t.kind == TokKind::KwNot ? "!" : t.text);
            e->loc = t.loc; e->args = {parse_unary()}; return e;
        }
        return parse_postfix();
    }

    ExprPtr parse_expr(int min_prec) {
        ExprPtr lhs = parse_unary();
        for (;;) {
            bool ra = false;
            int p = bin_prec(cur().kind, ra);
            if (p < min_prec) break;
            Token op = adv();
            std::string op_txt = op.text;
            if (op.kind == TokKind::KwAnd) op_txt = "&&";
            if (op.kind == TokKind::KwOr) op_txt = "||";
            ExprPtr rhs = parse_expr(ra ? p : p + 1);
            auto e = std::make_shared<Expr>(); e->kind = Expr::Binary; e->text = op_txt; e->loc = op.loc;
            e->args = {lhs, rhs}; lhs = e;
        }
        return lhs;
    }
};

Program parse_source(const std::string& src, bool is_spec) {
    auto toks = tokenize(src);
    Parser p(toks, is_spec);
    return p.parse_program();
}

Program parse_source_with_notations(const std::string& src, bool is_spec, const std::vector<NotationDecl>& inherited) {
    auto toks = tokenize(src);
    Parser p(toks, is_spec, inherited);
    return p.parse_program();
}

} // namespace mathlang
