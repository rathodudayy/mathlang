#include "mathlang.hpp"
#include <unordered_map>
#include <unordered_set>

namespace mathlang {

std::string Type::str() const {
    switch (kind) {
    case TypeKind::Unit: return "Unit";
    case TypeKind::Bool: return "Bool";
    case TypeKind::I64: return "i64";
    case TypeKind::U64: return "u64";
    case TypeKind::F64: return "f64";
    case TypeKind::Int: return "Int";
    case TypeKind::Rat: return "Rat";
    case TypeKind::String: return "String";
    case TypeKind::Array: return "Array<" + (params.empty() ? "?" : params[0].str()) + ">";
    case TypeKind::Tuple: {
        std::string s = "(";
        for (size_t i = 0; i < params.size(); i++) { if (i) s += ", "; s += params[i].str(); }
        return s + ")";
    }
    case TypeKind::Struct: return name;
    default: return "Unknown";
    }
}

bool Type::contains_f64() const {
    if (kind == TypeKind::F64) return true;
    for (const auto& p : params) if (p.contains_f64()) return true;
    return false;
}

class TypeChecker {
public:
    explicit TypeChecker(Program& p) : prog_(p) {}

    void check() {
        check_spec_decls();
        for (const auto& sd : prog_.structs) {
            if (structs_.count(sd.name)) throw CompileError("duplicate struct '" + sd.name + "'", sd.loc);
            structs_[sd.name] = &sd;
        }
        for (const auto& fn : prog_.funcs) {
            if (funcs_.count(fn.name)) throw CompileError("duplicate function '" + fn.name + "'", fn.loc);
            funcs_[fn.name] = &fn;
        }
        for (auto& fn : prog_.funcs) {
            cur_pure_ = fn.is_pure;
            cur_ret_ = fn.ret_type;
            if (cur_pure_ && fn.ret_type.contains_f64())
                throw CompileError("pure fn '" + fn.name + "' cannot return f64", fn.loc);
            scopes_.clear();
            push_scope();
            for (const auto& pr : fn.params) {
                if (cur_pure_ && pr.type.contains_f64())
                    throw CompileError("pure fn '" + fn.name + "' cannot take f64 parameter '" + pr.name + "'", pr.loc);
                validate_type(pr.type, pr.loc);
                scopes_.back()[pr.name] = {pr.type, false};
            }
            for (auto& st : fn.body) check_stmt(st);
            pop_scope();
        }
    }

private:
    struct VarInfo { Type ty; bool is_mut; };
    Program& prog_;
    std::unordered_map<std::string, const StructDecl*> structs_;
    std::unordered_map<std::string, const FnDecl*> funcs_;
    std::vector<std::unordered_map<std::string, VarInfo>> scopes_;
    bool cur_pure_ = false;
    Type cur_ret_;
    int loop_depth_ = 0;

    void push_scope() { scopes_.emplace_back(); }
    void pop_scope() { scopes_.pop_back(); }
    VarInfo* lookup(const std::string& name) {
        for (size_t i = scopes_.size(); i > 0; i--) {
            auto it = scopes_[i-1].find(name);
            if (it != scopes_[i-1].end()) return &it->second;
        }
        return nullptr;
    }
    void validate_type(const Type& t, SrcLoc loc) {
        if (t.kind == TypeKind::Struct && !structs_.count(t.name))
            throw CompileError("unknown struct type '" + t.name + "'", loc);
        if (cur_pure_ && t.contains_f64())
            throw CompileError("f64 is forbidden inside pure fn", loc);
        if (t.kind == TypeKind::Struct && cur_pure_) {
            for (const auto& fl : structs_[t.name]->fields)
                if (fl.type.contains_f64()) throw CompileError("struct containing f64 forbidden inside pure fn", loc);
        }
        for (const auto& p : t.params) validate_type(p, loc);
    }

    void check_spec_decls() {
        std::unordered_set<std::string> sorts, declared_terms;
        for (const auto& s : prog_.sorts) sorts.insert(s.name);
        for (const auto& t : prog_.terms) {
            if (!sorts.count(t.ret_sort)) throw CompileError("unknown sort '" + t.ret_sort + "'", t.loc);
            declared_terms.insert(t.name);
        }
        for (const auto& d : prog_.defs) {
            if (!sorts.count(d.ret_sort)) throw CompileError("unknown sort '" + d.ret_sort + "'", d.loc);
            if (declared_terms.count(d.name)) throw CompileError("duplicate term/def '" + d.name + "'", d.loc);
            check_def_acyclic(d.body, d.name, declared_terms);
            declared_terms.insert(d.name);
        }
    }
    void check_def_acyclic(const FExprPtr& e, const std::string& self, const std::unordered_set<std::string>& seen) {
        if (!e) return;
        if (e->kind == FormalExpr::Call && e->name == self)
            throw CompileError("recursive definition '" + self + "' is forbidden (Layer 0 requires acyclic DAG)", e->loc);
        if (e->kind == FormalExpr::Call && !seen.empty() && !seen.count(e->name)) {
            // Allow references to declared terms; if forward-referencing another def, reject
            for (const auto& d : prog_.defs)
                if (d.name == e->name) throw CompileError("forward reference to def '" + e->name + "' is forbidden", e->loc);
        }
        for (const auto& a : e->args) check_def_acyclic(a, self, seen);
    }

    static bool is_int_type(TypeKind k) { return k == TypeKind::I64 || k == TypeKind::U64 || k == TypeKind::Int; }
    static bool is_num_type(TypeKind k) { return is_int_type(k) || k == TypeKind::Rat || k == TypeKind::F64; }

    void check_stmt(StmtPtr& s) {
        switch (s->kind) {
        case Stmt::Let: {
            Type expected{TypeKind::Unknown};
            if (s->has_type) { validate_type(s->decl_type, s->loc); expected = s->decl_type; }
            Type got = check_expr(s->expr, expected);
            if (s->has_type && got != s->decl_type) {
                throw CompileError("type mismatch in let '" + s->name + "': expected " + s->decl_type.str() + ", got " + got.str(), s->loc);
            }
            scopes_.back()[s->name] = {got, s->is_mut};
            break;
        }
        case Stmt::Assign: {
            if (s->target->kind == Expr::Var) {
                VarInfo* vi = lookup(s->target->text);
                if (!vi) throw CompileError("undefined variable '" + s->target->text + "'", s->loc);
                if (!vi->is_mut) throw CompileError("cannot assign to immutable variable '" + s->target->text + "'", s->loc);
                s->target->ty = vi->ty;
                Type rv = check_expr(s->expr, vi->ty);
                if (rv != vi->ty) throw CompileError("type mismatch in assignment", s->loc);
            } else if (s->target->kind == Expr::Index) {
                Type lt = check_expr(s->target, {TypeKind::Unknown});
                if (s->target->args[0]->kind == Expr::Var) {
                    VarInfo* vi = lookup(s->target->args[0]->text);
                    if (!vi || !vi->is_mut) throw CompileError("array must be mutable for indexed assignment", s->loc);
                }
                Type rv = check_expr(s->expr, lt);
                if (rv != lt) throw CompileError("type mismatch in array element assignment", s->loc);
            } else throw CompileError("invalid assignment target", s->loc);
            break;
        }
        case Stmt::If: {
            if (check_expr(s->expr, {TypeKind::Bool}).kind != TypeKind::Bool)
                throw CompileError("if condition must be Bool", s->loc);
            push_scope(); for (auto& x : s->body) check_stmt(x); pop_scope();
            if (!s->else_body.empty()) { push_scope(); for (auto& x : s->else_body) check_stmt(x); pop_scope(); }
            break;
        }
        case Stmt::While: {
            if (check_expr(s->expr, {TypeKind::Bool}).kind != TypeKind::Bool)
                throw CompileError("while condition must be Bool", s->loc);
            loop_depth_++; push_scope(); for (auto& x : s->body) check_stmt(x); pop_scope(); loop_depth_--;
            break;
        }
        case Stmt::For: {
            Type st = check_expr(s->expr, {TypeKind::I64});
            Type en = check_expr(s->expr2, st);
            if (st != en || (st.kind != TypeKind::I64 && st.kind != TypeKind::Int))
                throw CompileError("for range bounds must both be i64 or both be Int", s->loc);
            loop_depth_++; push_scope();
            scopes_.back()[s->name] = {st, false};
            for (auto& x : s->body) check_stmt(x);
            pop_scope(); loop_depth_--;
            break;
        }
        case Stmt::Return: {
            if (!s->expr) {
                if (cur_ret_.kind != TypeKind::Unit) throw CompileError("missing return value", s->loc);
            } else {
                Type rt = check_expr(s->expr, cur_ret_);
                if (rt != cur_ret_) throw CompileError("return type mismatch: expected " + cur_ret_.str() + ", got " + rt.str(), s->loc);
            }
            break;
        }
        case Stmt::Break:
        case Stmt::Continue:
            if (loop_depth_ == 0) throw CompileError("break/continue outside loop", s->loc);
            break;
        case Stmt::ExprStmt: check_expr(s->expr, {TypeKind::Unknown}); break;
        case Stmt::Block: push_scope(); for (auto& x : s->body) check_stmt(x); pop_scope(); break;
        }
    }

    Type check_expr(ExprPtr& e, const Type& hint) {
        switch (e->kind) {
        case Expr::IntLit:
            if (hint.kind == TypeKind::Int || hint.kind == TypeKind::U64 || hint.kind == TypeKind::I64) e->ty = hint;
            else e->ty = {TypeKind::I64};
            return e->ty;
        case Expr::FloatLit:
            if (cur_pure_) throw CompileError("f64 literal forbidden inside pure fn", e->loc);
            e->ty = {TypeKind::F64}; return e->ty;
        case Expr::BoolLit: e->ty = {TypeKind::Bool}; return e->ty;
        case Expr::StrLit: e->ty = {TypeKind::String}; return e->ty;
        case Expr::Var: {
            VarInfo* vi = lookup(e->text);
            if (!vi) throw CompileError("undefined variable '" + e->text + "'", e->loc);
            e->ty = vi->ty; return e->ty;
        }
        case Expr::Unary: {
            if (e->text == "-" && e->args[0]->kind == Expr::IntLit && hint.kind == TypeKind::I64) {
                std::string cl; for (char ch : e->args[0]->text) if (ch != '_') cl.push_back(ch);
                if (cl == "9223372036854775808") {
                    e->kind = Expr::IntLit;
                    e->text = "-9223372036854775808";
                    e->args.clear();
                    e->ty = {TypeKind::I64};
                    return e->ty;
                }
            }
            Type a = check_expr(e->args[0], hint);
            if (e->text == "!") {
                if (a.kind != TypeKind::Bool) throw CompileError("'!' requires Bool", e->loc);
                e->ty = {TypeKind::Bool};
            } else {
                if (a.kind == TypeKind::U64 || !is_num_type(a.kind))
                    throw CompileError("unary '-' invalid for type " + a.str(), e->loc);
                e->ty = a;
            }
            return e->ty;
        }
        case Expr::Binary: {
            const std::string& op = e->text;
            if (op == "&&" || op == "||") {
                if (check_expr(e->args[0], {TypeKind::Bool}).kind != TypeKind::Bool ||
                    check_expr(e->args[1], {TypeKind::Bool}).kind != TypeKind::Bool)
                    throw CompileError("logical operator requires Bool", e->loc);
                e->ty = {TypeKind::Bool}; return e->ty;
            }
            Type lt = check_expr(e->args[0], hint.kind == TypeKind::Bool ? Type{TypeKind::Unknown} : hint);
            Type rt = check_expr(e->args[1], lt);
            if (op == "+" && lt.kind == TypeKind::String && rt.kind == TypeKind::String) {
                e->ty = {TypeKind::String}; return e->ty;
            }
            if (lt != rt) throw CompileError("binary operator '" + op + "' type mismatch: " + lt.str() + " vs " + rt.str(), e->loc);
            if (op == "==" || op == "!=") { e->ty = {TypeKind::Bool}; return e->ty; }
            if (op == "<" || op == "<=" || op == ">" || op == ">=") {
                if (!is_num_type(lt.kind) && lt.kind != TypeKind::String)
                    throw CompileError("ordering invalid for type " + lt.str(), e->loc);
                e->ty = {TypeKind::Bool}; return e->ty;
            }
            if (!is_num_type(lt.kind)) throw CompileError("arithmetic invalid for type " + lt.str(), e->loc);
            if (op == "%" && !is_int_type(lt.kind)) throw CompileError("'%' requires integer type", e->loc);
            if (op == "^" && lt.kind == TypeKind::F64) throw CompileError("'^' not supported for f64", e->loc);
            e->ty = lt; return e->ty;
        }
        case Expr::ArrayLit: {
            Type eh = (hint.kind == TypeKind::Array && !hint.params.empty()) ? hint.params[0] : Type{TypeKind::Unknown};
            if (e->args.empty()) {
                if (eh.kind == TypeKind::Unknown) throw CompileError("empty array literal requires type annotation", e->loc);
                e->ty = {TypeKind::Array, "", {eh}}; return e->ty;
            }
            Type t0 = check_expr(e->args[0], eh);
            for (size_t i = 1; i < e->args.size(); i++) {
                if (check_expr(e->args[i], t0) != t0) throw CompileError("array literal elements must share one type", e->loc);
            }
            e->ty = {TypeKind::Array, "", {t0}}; return e->ty;
        }
        case Expr::TupleLit: {
            Type t; t.kind = TypeKind::Tuple;
            for (size_t i = 0; i < e->args.size(); i++) {
                Type h = (hint.kind == TypeKind::Tuple && i < hint.params.size()) ? hint.params[i] : Type{TypeKind::Unknown};
                t.params.push_back(check_expr(e->args[i], h));
            }
            e->ty = t; return e->ty;
        }
        case Expr::StructLit: {
            auto it = structs_.find(e->text);
            if (it == structs_.end()) throw CompileError("unknown struct '" + e->text + "'", e->loc);
            const StructDecl* sd = it->second;
            if (e->args.size() != sd->fields.size()) throw CompileError("struct field count mismatch", e->loc);
            for (size_t i = 0; i < sd->fields.size(); i++) {
                if (e->field_names[i] != sd->fields[i].name)
                    throw CompileError("expected field '" + sd->fields[i].name + "'", e->loc);
                if (check_expr(e->args[i], sd->fields[i].type) != sd->fields[i].type)
                    throw CompileError("struct field type mismatch", e->loc);
            }
            e->ty = {TypeKind::Struct, sd->name, {}};
            validate_type(e->ty, e->loc);
            return e->ty;
        }
        case Expr::Index: {
            Type at = check_expr(e->args[0], {TypeKind::Unknown});
            Type it = check_expr(e->args[1], {TypeKind::I64});
            if (at.kind != TypeKind::Array) throw CompileError("indexing requires Array<T>", e->loc);
            if (it.kind != TypeKind::I64) throw CompileError("array index must be i64", e->loc);
            e->ty = at.params[0]; return e->ty;
        }
        case Expr::Field: {
            Type st = check_expr(e->args[0], {TypeKind::Unknown});
            if (st.kind == TypeKind::Tuple) {
                size_t idx = size_t(std::stoul(e->text));
                if (idx >= st.params.size()) throw CompileError("tuple index out of bounds", e->loc);
                e->ty = st.params[idx]; return e->ty;
            }
            if (st.kind != TypeKind::Struct) throw CompileError("field access requires struct or tuple", e->loc);
            for (const auto& fl : structs_[st.name]->fields) {
                if (fl.name == e->text) { e->ty = fl.type; return e->ty; }
            }
            throw CompileError("unknown field '" + e->text + "'", e->loc);
        }
        case Expr::Cast: {
            validate_type(e->cast_type, e->loc);
            Type src = check_expr(e->args[0], {TypeKind::Unknown});
            if (cur_pure_ && (src.kind == TypeKind::F64 || e->cast_type.kind == TypeKind::F64))
                throw CompileError("f64 cast forbidden inside pure fn", e->loc);
            e->ty = e->cast_type; return e->ty;
        }
        case Expr::Call: return check_call(e);
        }
        throw CompileError("unreachable expr kind", e->loc);
    }

    Type check_call(ExprPtr& e) {
        const std::string& nm = e->text;
        // Impure I/O builtins
        if (nm == "print" || nm == "println") {
            if (cur_pure_) throw CompileError("impure call '" + nm + "' forbidden inside pure fn", e->loc);
            if (e->args.size() != 1) throw CompileError(nm + " expects 1 argument", e->loc);
            Type at = check_expr(e->args[0], {TypeKind::String});
            if (at.kind != TypeKind::String) throw CompileError(nm + " requires String argument", e->loc);
            e->ty = {TypeKind::Unit}; return e->ty;
        }
        if (nm == "clock_ms" || nm == "rand_u64" || nm == "read_file" || nm == "write_file") {
            if (cur_pure_) throw CompileError("impure call '" + nm + "' forbidden inside pure fn", e->loc);
        }
        // Pure builtins
        if (nm == "str") {
            if (e->args.size() != 1) throw CompileError("str expects 1 argument", e->loc);
            check_expr(e->args[0], {TypeKind::Unknown});
            e->ty = {TypeKind::String}; return e->ty;
        }
        if (nm == "len") {
            if (e->args.size() != 1) throw CompileError("len expects 1 argument", e->loc);
            Type at = check_expr(e->args[0], {TypeKind::Unknown});
            if (at.kind != TypeKind::Array && at.kind != TypeKind::String) throw CompileError("len requires Array or String", e->loc);
            e->ty = {TypeKind::I64}; return e->ty;
        }
        if (nm == "push") {
            if (e->args.size() != 2) throw CompileError("push expects (arr, val)", e->loc);
            Type at = check_expr(e->args[0], {TypeKind::Unknown});
            if (at.kind != TypeKind::Array) throw CompileError("push requires Array<T>", e->loc);
            if (check_expr(e->args[1], at.params[0]) != at.params[0]) throw CompileError("push element type mismatch", e->loc);
            e->ty = {TypeKind::Unit}; return e->ty;
        }
        if (nm == "Int") {
            if (e->args.size() != 1) throw CompileError("Int() expects 1 argument", e->loc);
            Type at = check_expr(e->args[0], {TypeKind::Int});
            if (!is_int_type(at.kind) && at.kind != TypeKind::String) throw CompileError("Int() expects integer or String", e->loc);
            e->ty = {TypeKind::Int}; return e->ty;
        }
        if (nm == "Rat") {
            if (e->args.size() != 2) throw CompileError("Rat() expects (num, den)", e->loc);
            Type a = check_expr(e->args[0], {TypeKind::Int});
            Type b = check_expr(e->args[1], {TypeKind::Int});
            if (a != b || !is_int_type(a.kind)) throw CompileError("Rat() expects two Int or two i64 args", e->loc);
            e->ty = {TypeKind::Rat}; return e->ty;
        }
        if (nm == "gcd") {
            if (e->args.size() != 2) throw CompileError("gcd expects 2 Int arguments", e->loc);
            Type a = check_expr(e->args[0], {TypeKind::Int});
            Type b = check_expr(e->args[1], {TypeKind::Int});
            if (a.kind != TypeKind::Int || b.kind != TypeKind::Int) throw CompileError("gcd expects Int, Int", e->loc);
            e->ty = {TypeKind::Int}; return e->ty;
        }
        if (nm == "repeat_bool") {
            if (e->args.size() != 2) throw CompileError("repeat_bool expects (count: i64, val: Bool)", e->loc);
            if (check_expr(e->args[0], {TypeKind::I64}).kind != TypeKind::I64 ||
                check_expr(e->args[1], {TypeKind::Bool}).kind != TypeKind::Bool)
                throw CompileError("repeat_bool requires (i64, Bool)", e->loc);
            e->ty = {TypeKind::Array, "", {{TypeKind::Bool}}}; return e->ty;
        }
        if (nm == "repeat_int") {
            if (e->args.size() != 2) throw CompileError("repeat_int expects (count: i64, val: Int)", e->loc);
            if (check_expr(e->args[0], {TypeKind::I64}).kind != TypeKind::I64 ||
                check_expr(e->args[1], {TypeKind::Int}).kind != TypeKind::Int)
                throw CompileError("repeat_int requires (i64, Int)", e->loc);
            e->ty = {TypeKind::Array, "", {{TypeKind::Int}}}; return e->ty;
        }
        auto it = funcs_.find(nm);
        if (it == funcs_.end()) throw CompileError("undefined function '" + nm + "'", e->loc);
        const FnDecl* fn = it->second;
        if (cur_pure_ && !fn->is_pure)
            throw CompileError("pure fn cannot call impure fn '" + nm + "'", e->loc);
        if (e->args.size() != fn->params.size())
            throw CompileError("argument count mismatch calling '" + nm + "'", e->loc);
        for (size_t i = 0; i < fn->params.size(); i++) {
            if (check_expr(e->args[i], fn->params[i].type) != fn->params[i].type)
                throw CompileError("argument type mismatch calling '" + nm + "'", e->loc);
        }
        e->ty = fn->ret_type; return e->ty;
    }
};

void typecheck_program(Program& prog) {
    TypeChecker tc(prog);
    tc.check();
}

} // namespace mathlang
