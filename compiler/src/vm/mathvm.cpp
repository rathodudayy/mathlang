#include "mathlang.hpp"
#include "bigint.hpp"
#include <chrono>
#include <cmath>
#include <cstdio>
#include <limits>
#include <unordered_map>
#include <variant>

namespace mathlang {

// =========================================================================
// CHECKED i64 / u64 HELPERS (matching mathrt.h trap semantics identically)
// =========================================================================
static int64_t ci_add(int64_t a, int64_t b) {
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) throw RuntimeTrap("i64 add overflow");
    return a + b;
}
static int64_t ci_sub(int64_t a, int64_t b) {
    if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b)) throw RuntimeTrap("i64 sub overflow");
    return a - b;
}
static int64_t ci_mul(int64_t a, int64_t b) {
    if (a == 0 || b == 0) return 0;
    if (a > 0) { if (b > 0 ? a > INT64_MAX / b : b < INT64_MIN / a) throw RuntimeTrap("i64 mul overflow"); }
    else { if (b > 0 ? a < INT64_MIN / b : a < INT64_MAX / b) throw RuntimeTrap("i64 mul overflow"); }
    return a * b;
}
static int64_t ci_div(int64_t a, int64_t b) {
    if (b == 0) throw RuntimeTrap("i64 division by zero");
    if (a == INT64_MIN && b == -1) throw RuntimeTrap("i64 div overflow");
    return a / b;
}
static int64_t ci_mod(int64_t a, int64_t b) {
    if (b == 0) throw RuntimeTrap("i64 modulo by zero");
    if (a == INT64_MIN && b == -1) return 0;
    return a % b;
}
static int64_t ci_pow(int64_t b, int64_t e) {
    if (e < 0) throw RuntimeTrap("i64 negative exponent");
    int64_t r = 1;
    while (e > 0) { if (e & 1) r = ci_mul(r, b); e >>= 1; if (e > 0) b = ci_mul(b, b); }
    return r;
}

// =========================================================================
// .mxb BYTECODE (MXB1) COMPILER + STACK VM
// =========================================================================
struct Val {
    TypeKind kind = TypeKind::Unit;
    bool b = false;
    int64_t i = 0;
    uint64_t u = 0;
    double f = 0.0;
    BigInt bi;
    BigRat br;
    std::string s;
    std::shared_ptr<std::vector<Val>> arr;
};

static std::string val_to_str(const Val& v) {
    switch (v.kind) {
    case TypeKind::Bool: return v.b ? "true" : "false";
    case TypeKind::I64: return std::to_string(v.i);
    case TypeKind::U64: return std::to_string(v.u);
    case TypeKind::F64: { char b[64]; std::snprintf(b, sizeof(b), "%.12g", v.f); return b; }
    case TypeKind::Int: return v.bi.to_str();
    case TypeKind::Rat: return v.br.to_str();
    case TypeKind::String: return v.s;
    default: return "<val>";
    }
}

enum class VmOp : uint8_t {
    PushConst, LoadLocal, StoreLocal, Pop,
    Neg, Not, BinOp,
    MakeArr, MakeTuple, GetIdx, SetIdx, GetField,
    Cast, CallBuiltin, CallFn,
    Jmp, JmpFalse, Ret,
};

struct Insn {
    VmOp op;
    int32_t a = 0;
    int32_t b = 0;
    TypeKind tk = TypeKind::Unit;
    std::string s;
    Insn(VmOp o, int32_t aa = 0, int32_t bb = 0, TypeKind t = TypeKind::Unit, std::string ss = "")
        : op(o), a(aa), b(bb), tk(t), s(std::move(ss)) {}
};

struct VmFunc {
    std::string name;
    bool is_pure = false;
    uint32_t param_count = 0;
    uint32_t local_count = 0;
    std::vector<Insn> code;
};

struct MxbModule {
    char magic[4] = {'M','X','B','1'};
    uint16_t abi_version = 1;
    uint16_t flags = 0;
    std::vector<Val> consts;
    std::vector<VmFunc> funcs;
    std::unordered_map<std::string, uint32_t> fn_map;
};

class MxbCompiler {
public:
    explicit MxbCompiler(const Program& p) : prog_(p) {}

    MxbModule compile() {
        for (const auto& sd : prog_.structs) {
            for (size_t i = 0; i < sd.fields.size(); i++) field_idx_[sd.name + "." + sd.fields[i].name] = uint32_t(i);
        }
        for (size_t i = 0; i < prog_.funcs.size(); i++) {
            VmFunc vf; vf.name = prog_.funcs[i].name; vf.is_pure = prog_.funcs[i].is_pure;
            vf.param_count = uint32_t(prog_.funcs[i].params.size());
            mod_.fn_map[vf.name] = uint32_t(i);
            mod_.funcs.push_back(std::move(vf));
        }
        for (size_t i = 0; i < prog_.funcs.size(); i++) compile_fn(prog_.funcs[i], mod_.funcs[i]);
        return std::move(mod_);
    }

private:
    const Program& prog_;
    MxbModule mod_;
    std::unordered_map<std::string, uint32_t> field_idx_;
    std::vector<std::unordered_map<std::string, uint32_t>> scopes_;
    std::vector<std::vector<size_t>> breaks_, conts_;
    uint32_t next_local_ = 0;

    uint32_t add_const(Val v) { uint32_t id = uint32_t(mod_.consts.size()); mod_.consts.push_back(std::move(v)); return id; }
    uint32_t find_local(const std::string& nm) {
        for (size_t i = scopes_.size(); i > 0; i--) {
            auto it = scopes_[i-1].find(nm);
            if (it != scopes_[i-1].end()) return it->second;
        }
        throw RuntimeTrap("VM internal: missing local " + nm);
    }

    void compile_fn(const FnDecl& fn, VmFunc& vf) {
        scopes_.clear(); scopes_.emplace_back(); next_local_ = 0;
        for (const auto& pr : fn.params) scopes_.back()[pr.name] = next_local_++;
        for (const auto& st : fn.body) compile_stmt(st, vf);
        Val u; u.kind = TypeKind::Unit;
        vf.code.push_back({VmOp::PushConst, int32_t(add_const(u)), 0, TypeKind::Unit, ""});
        vf.code.push_back({VmOp::Ret});
        vf.local_count = next_local_;
    }

    void compile_stmt(const StmtPtr& s, VmFunc& vf) {
        auto& c = vf.code;
        switch (s->kind) {
        case Stmt::Let: {
            compile_expr(s->expr, vf);
            uint32_t slot = next_local_++;
            scopes_.back()[s->name] = slot;
            c.push_back({VmOp::StoreLocal, int32_t(slot)});
            break;
        }
        case Stmt::Assign: {
            if (s->target->kind == Expr::Var) {
                uint32_t slot = find_local(s->target->text);
                if (s->assign_op == "=") compile_expr(s->expr, vf);
                else {
                    c.push_back({VmOp::LoadLocal, int32_t(slot)});
                    compile_expr(s->expr, vf);
                    std::string op = s->assign_op.substr(0, 1);
                    c.push_back({VmOp::BinOp, 0, 0, s->target->ty.kind, op});
                }
                c.push_back({VmOp::StoreLocal, int32_t(slot)});
            } else {
                compile_expr(s->target->args[0], vf);
                compile_expr(s->target->args[1], vf);
                if (s->assign_op == "=") compile_expr(s->expr, vf);
                else {
                    compile_expr(s->target, vf);
                    compile_expr(s->expr, vf);
                    c.push_back({VmOp::BinOp, 0, 0, s->target->ty.kind, s->assign_op.substr(0, 1)});
                }
                c.push_back({VmOp::SetIdx});
            }
            break;
        }
        case Stmt::If: {
            compile_expr(s->expr, vf);
            size_t jf = c.size(); c.push_back({VmOp::JmpFalse, 0});
            scopes_.emplace_back(); for (const auto& x : s->body) compile_stmt(x, vf); scopes_.pop_back();
            if (!s->else_body.empty()) {
                size_t je = c.size(); c.push_back({VmOp::Jmp, 0});
                c[jf].a = int32_t(c.size());
                scopes_.emplace_back(); for (const auto& x : s->else_body) compile_stmt(x, vf); scopes_.pop_back();
                c[je].a = int32_t(c.size());
            } else c[jf].a = int32_t(c.size());
            break;
        }
        case Stmt::While: {
            size_t loop_top = c.size();
            breaks_.emplace_back(); conts_.emplace_back();
            compile_expr(s->expr, vf);
            size_t jf = c.size(); c.push_back({VmOp::JmpFalse, 0});
            scopes_.emplace_back(); for (const auto& x : s->body) compile_stmt(x, vf); scopes_.pop_back();
            c.push_back({VmOp::Jmp, int32_t(loop_top)});
            size_t end_ip = c.size(); c[jf].a = int32_t(end_ip);
            for (size_t bi : breaks_.back()) c[bi].a = int32_t(end_ip);
            for (size_t ci : conts_.back()) c[ci].a = int32_t(loop_top);
            breaks_.pop_back(); conts_.pop_back();
            break;
        }
        case Stmt::For: {
            scopes_.emplace_back();
            uint32_t iv = next_local_++, ev = next_local_++;
            scopes_.back()[s->name] = iv;
            compile_expr(s->expr, vf); c.push_back({VmOp::StoreLocal, int32_t(iv)});
            compile_expr(s->expr2, vf); c.push_back({VmOp::StoreLocal, int32_t(ev)});
            TypeKind tk = s->expr->ty.kind;
            size_t loop_top = c.size();
            breaks_.emplace_back(); conts_.emplace_back();
            c.push_back({VmOp::LoadLocal, int32_t(iv)});
            c.push_back({VmOp::LoadLocal, int32_t(ev)});
            c.push_back({VmOp::BinOp, 0, 0, tk, "<"});
            size_t jf = c.size(); c.push_back({VmOp::JmpFalse, 0});
            for (const auto& x : s->body) compile_stmt(x, vf);
            size_t step_ip = c.size();
            Val one; one.kind = tk;
            if (tk == TypeKind::I64) one.i = 1; else one.bi = BigInt::from_u64(1);
            c.push_back({VmOp::LoadLocal, int32_t(iv)});
            c.push_back({VmOp::PushConst, int32_t(add_const(one))});
            c.push_back({VmOp::BinOp, 0, 0, tk, "+"});
            c.push_back({VmOp::StoreLocal, int32_t(iv)});
            c.push_back({VmOp::Jmp, int32_t(loop_top)});
            size_t end_ip = c.size(); c[jf].a = int32_t(end_ip);
            for (size_t bi : breaks_.back()) c[bi].a = int32_t(end_ip);
            for (size_t ci : conts_.back()) c[ci].a = int32_t(step_ip);
            breaks_.pop_back(); conts_.pop_back();
            scopes_.pop_back();
            break;
        }
        case Stmt::Break: breaks_.back().push_back(c.size()); c.push_back({VmOp::Jmp, 0}); break;
        case Stmt::Continue: conts_.back().push_back(c.size()); c.push_back({VmOp::Jmp, 0}); break;
        case Stmt::Return:
            if (s->expr) compile_expr(s->expr, vf);
            else { Val u; c.push_back({VmOp::PushConst, int32_t(add_const(u))}); }
            c.push_back({VmOp::Ret});
            break;
        case Stmt::ExprStmt:
            compile_expr(s->expr, vf);
            c.push_back({VmOp::Pop});
            break;
        case Stmt::Block:
            scopes_.emplace_back(); for (const auto& x : s->body) compile_stmt(x, vf); scopes_.pop_back();
            break;
        }
    }

    void compile_expr(const ExprPtr& e, VmFunc& vf) {
        auto& c = vf.code;
        switch (e->kind) {
        case Expr::IntLit: {
            Val v; v.kind = e->ty.kind;
            if (v.kind == TypeKind::I64) {
                std::string cl; for (char ch : e->text) if (ch != '_') cl.push_back(ch);
                try { v.i = std::stoll(cl, nullptr, 0); }
                catch (...) { throw RuntimeTrap("i64 literal out of range: " + e->text); }
            } else if (v.kind == TypeKind::U64) {
                std::string cl; for (char ch : e->text) if (ch != '_') cl.push_back(ch);
                try { v.u = std::stoull(cl, nullptr, 0); }
                catch (...) { throw RuntimeTrap("u64 literal out of range: " + e->text); }
            } else { v.kind = TypeKind::Int; v.bi = BigInt::from_str(e->text); }
            c.push_back({VmOp::PushConst, int32_t(add_const(std::move(v)))}); break;
        }
        case Expr::FloatLit: { Val v; v.kind = TypeKind::F64; v.f = std::stod(e->text); c.push_back({VmOp::PushConst, int32_t(add_const(v))}); break; }
        case Expr::BoolLit: { Val v; v.kind = TypeKind::Bool; v.b = (e->text == "true"); c.push_back({VmOp::PushConst, int32_t(add_const(v))}); break; }
        case Expr::StrLit: { Val v; v.kind = TypeKind::String; v.s = e->text; c.push_back({VmOp::PushConst, int32_t(add_const(std::move(v)))}); break; }
        case Expr::Var: c.push_back({VmOp::LoadLocal, int32_t(find_local(e->text))}); break;
        case Expr::Unary:
            compile_expr(e->args[0], vf);
            c.push_back({e->text == "!" ? VmOp::Not : VmOp::Neg, 0, 0, e->ty.kind});
            break;
        case Expr::Binary: {
            if (e->text == "&&") {
                compile_expr(e->args[0], vf);
                size_t jf = c.size(); c.push_back({VmOp::JmpFalse, 0});
                compile_expr(e->args[1], vf);
                size_t je = c.size(); c.push_back({VmOp::Jmp, 0});
                c[jf].a = int32_t(c.size());
                Val fv; fv.kind = TypeKind::Bool; fv.b = false;
                c.push_back({VmOp::PushConst, int32_t(add_const(fv))});
                c[je].a = int32_t(c.size());
                break;
            }
            if (e->text == "||") {
                compile_expr(e->args[0], vf);
                size_t jf = c.size(); c.push_back({VmOp::JmpFalse, 0});
                Val tv; tv.kind = TypeKind::Bool; tv.b = true;
                c.push_back({VmOp::PushConst, int32_t(add_const(tv))});
                size_t je = c.size(); c.push_back({VmOp::Jmp, 0});
                c[jf].a = int32_t(c.size());
                compile_expr(e->args[1], vf);
                c[je].a = int32_t(c.size());
                break;
            }
            compile_expr(e->args[0], vf);
            compile_expr(e->args[1], vf);
            c.push_back({VmOp::BinOp, 0, 0, e->args[0]->ty.kind, e->text});
            break;
        }
        case Expr::ArrayLit:
            for (const auto& a : e->args) compile_expr(a, vf);
            c.push_back({VmOp::MakeArr, int32_t(e->args.size())}); break;
        case Expr::TupleLit:
        case Expr::StructLit:
            for (const auto& a : e->args) compile_expr(a, vf);
            c.push_back({VmOp::MakeTuple, int32_t(e->args.size())}); break;
        case Expr::Index:
            compile_expr(e->args[0], vf); compile_expr(e->args[1], vf);
            c.push_back({VmOp::GetIdx}); break;
        case Expr::Field: {
            compile_expr(e->args[0], vf);
            uint32_t fi = (e->args[0]->ty.kind == TypeKind::Tuple)
                ? uint32_t(std::stoul(e->text))
                : field_idx_[e->args[0]->ty.name + "." + e->text];
            c.push_back({VmOp::GetField, int32_t(fi)}); break;
        }
        case Expr::Cast:
            compile_expr(e->args[0], vf);
            c.push_back({VmOp::Cast, 0, 0, e->cast_type.kind}); break;
        case Expr::Call: {
            static const std::unordered_map<std::string, int> kBuiltins = {
                {"print",1},{"println",2},{"str",3},{"len",4},{"push",5},{"Int",6},{"Rat",7},{"gcd",8},{"repeat_bool",9},{"repeat_int",9}
            };
            for (const auto& a : e->args) compile_expr(a, vf);
            auto bi = kBuiltins.find(e->text);
            if (bi != kBuiltins.end()) c.push_back({VmOp::CallBuiltin, bi->second, int32_t(e->args.size())});
            else c.push_back({VmOp::CallFn, int32_t(mod_.fn_map[e->text]), int32_t(e->args.size())});
            break;
        }
        }
    }
};

static Val eval_binop(const std::string& op, TypeKind tk, const Val& a, const Val& b) {
    Val r;
    if (tk == TypeKind::String) {
        if (op == "+") { r.kind = TypeKind::String; r.s = a.s + b.s; return r; }
        r.kind = TypeKind::Bool;
        if (op == "==") r.b = (a.s == b.s);
        else if (op == "!=") r.b = (a.s != b.s);
        else if (op == "<") r.b = (a.s < b.s);
        else if (op == "<=") r.b = (a.s <= b.s);
        else if (op == ">") r.b = (a.s > b.s);
        else if (op == ">=") r.b = (a.s >= b.s);
        return r;
    }
    if (tk == TypeKind::Bool) {
        r.kind = TypeKind::Bool; r.b = (op == "==") ? (a.b == b.b) : (a.b != b.b); return r;
    }
    if (tk == TypeKind::I64) {
        if (op == "+") { r.kind = tk; r.i = ci_add(a.i, b.i); return r; }
        if (op == "-") { r.kind = tk; r.i = ci_sub(a.i, b.i); return r; }
        if (op == "*") { r.kind = tk; r.i = ci_mul(a.i, b.i); return r; }
        if (op == "/") { r.kind = tk; r.i = ci_div(a.i, b.i); return r; }
        if (op == "%") { r.kind = tk; r.i = ci_mod(a.i, b.i); return r; }
        if (op == "^") { r.kind = tk; r.i = ci_pow(a.i, b.i); return r; }
        r.kind = TypeKind::Bool;
        if (op == "==") r.b = (a.i == b.i); else if (op == "!=") r.b = (a.i != b.i);
        else if (op == "<") r.b = (a.i < b.i); else if (op == "<=") r.b = (a.i <= b.i);
        else if (op == ">") r.b = (a.i > b.i); else if (op == ">=") r.b = (a.i >= b.i);
        return r;
    }
    if (tk == TypeKind::U64) {
        if (op == "+") { if (a.u > UINT64_MAX - b.u) throw RuntimeTrap("u64 add overflow"); r.kind = tk; r.u = a.u + b.u; return r; }
        if (op == "-") { if (a.u < b.u) throw RuntimeTrap("u64 sub underflow"); r.kind = tk; r.u = a.u - b.u; return r; }
        if (op == "*") { if (b.u && a.u > UINT64_MAX / b.u) throw RuntimeTrap("u64 mul overflow"); r.kind = tk; r.u = a.u * b.u; return r; }
        if (op == "/") { if (!b.u) throw RuntimeTrap("u64 div zero"); r.kind = tk; r.u = a.u / b.u; return r; }
        if (op == "%") { if (!b.u) throw RuntimeTrap("u64 mod zero"); r.kind = tk; r.u = a.u % b.u; return r; }
        r.kind = TypeKind::Bool;
        if (op == "==") r.b = (a.u == b.u); else if (op == "!=") r.b = (a.u != b.u);
        else if (op == "<") r.b = (a.u < b.u); else if (op == "<=") r.b = (a.u <= b.u);
        else if (op == ">") r.b = (a.u > b.u); else if (op == ">=") r.b = (a.u >= b.u);
        return r;
    }
    if (tk == TypeKind::Int) {
        if (op == "+") { r.kind = tk; r.bi = BigInt::add(a.bi, b.bi); return r; }
        if (op == "-") { r.kind = tk; r.bi = BigInt::sub(a.bi, b.bi); return r; }
        if (op == "*") { r.kind = tk; r.bi = BigInt::mul(a.bi, b.bi); return r; }
        if (op == "/") { r.kind = tk; r.bi = BigInt::div(a.bi, b.bi); return r; }
        if (op == "%") { r.kind = tk; r.bi = BigInt::mod(a.bi, b.bi); return r; }
        if (op == "^") { r.kind = tk; r.bi = BigInt::pow(a.bi, b.bi); return r; }
        int c = BigInt::cmp(a.bi, b.bi); r.kind = TypeKind::Bool;
        if (op == "==") r.b = (c == 0); else if (op == "!=") r.b = (c != 0);
        else if (op == "<") r.b = (c < 0); else if (op == "<=") r.b = (c <= 0);
        else if (op == ">") r.b = (c > 0); else if (op == ">=") r.b = (c >= 0);
        return r;
    }
    if (tk == TypeKind::Rat) {
        if (op == "+") { r.kind = tk; r.br = BigRat::add(a.br, b.br); return r; }
        if (op == "-") { r.kind = tk; r.br = BigRat::sub(a.br, b.br); return r; }
        if (op == "*") { r.kind = tk; r.br = BigRat::mul(a.br, b.br); return r; }
        if (op == "/") { r.kind = tk; r.br = BigRat::div(a.br, b.br); return r; }
        int c = BigRat::cmp(a.br, b.br); r.kind = TypeKind::Bool;
        if (op == "==") r.b = (c == 0); else if (op == "!=") r.b = (c != 0);
        else if (op == "<") r.b = (c < 0); else if (op == "<=") r.b = (c <= 0);
        else if (op == ">") r.b = (c > 0); else if (op == ">=") r.b = (c >= 0);
        return r;
    }
    if (tk == TypeKind::F64) {
        if (op == "+") { r.kind = tk; r.f = a.f + b.f; return r; }
        if (op == "-") { r.kind = tk; r.f = a.f - b.f; return r; }
        if (op == "*") { r.kind = tk; r.f = a.f * b.f; return r; }
        if (op == "/") { r.kind = tk; r.f = a.f / b.f; return r; }
        r.kind = TypeKind::Bool;
        if (op == "==") r.b = (a.f == b.f); else if (op == "!=") r.b = (a.f != b.f);
        else if (op == "<") r.b = (a.f < b.f); else if (op == "<=") r.b = (a.f <= b.f);
        else if (op == ">") r.b = (a.f > b.f); else if (op == ">=") r.b = (a.f >= b.f);
        return r;
    }
    throw RuntimeTrap("unsupported binary op");
}

static Val exec_func(const MxbModule& mod, uint32_t fidx, std::vector<Val> args) {
    const VmFunc& fn = mod.funcs[fidx];
    std::vector<Val> locals(fn.local_count);
    for (size_t i = 0; i < args.size(); i++) locals[i] = std::move(args[i]);
    std::vector<Val> stk; stk.reserve(64);
    size_t ip = 0;
    while (ip < fn.code.size()) {
        const Insn& ins = fn.code[ip++];
        switch (ins.op) {
        case VmOp::PushConst: stk.push_back(mod.consts[size_t(ins.a)]); break;
        case VmOp::LoadLocal: stk.push_back(locals[size_t(ins.a)]); break;
        case VmOp::StoreLocal: locals[size_t(ins.a)] = std::move(stk.back()); stk.pop_back(); break;
        case VmOp::Pop: stk.pop_back(); break;
        case VmOp::Not: stk.back().b = !stk.back().b; break;
        case VmOp::Neg:
            if (ins.tk == TypeKind::I64) { if (stk.back().i == INT64_MIN) throw RuntimeTrap("i64 neg overflow"); stk.back().i = -stk.back().i; }
            else if (ins.tk == TypeKind::Int) stk.back().bi = stk.back().bi.neg();
            else if (ins.tk == TypeKind::Rat) stk.back().br.num = stk.back().br.num.neg();
            else if (ins.tk == TypeKind::F64) stk.back().f = -stk.back().f;
            break;
        case VmOp::BinOp: {
            Val b = std::move(stk.back()); stk.pop_back();
            Val a = std::move(stk.back()); stk.pop_back();
            stk.push_back(eval_binop(ins.s, ins.tk, a, b)); break;
        }
        case VmOp::MakeArr:
        case VmOp::MakeTuple: {
            auto arr = std::make_shared<std::vector<Val>>(size_t(ins.a));
            for (int i = ins.a - 1; i >= 0; i--) { (*arr)[size_t(i)] = std::move(stk.back()); stk.pop_back(); }
            Val v; v.kind = (ins.op == VmOp::MakeArr ? TypeKind::Array : TypeKind::Tuple); v.arr = std::move(arr);
            stk.push_back(std::move(v)); break;
        }
        case VmOp::GetIdx: {
            int64_t idx = stk.back().i; stk.pop_back();
            Val av = std::move(stk.back()); stk.pop_back();
            if (idx < 0 || size_t(idx) >= av.arr->size()) throw RuntimeTrap("array index out of bounds");
            stk.push_back((*av.arr)[size_t(idx)]); break;
        }
        case VmOp::SetIdx: {
            Val val = std::move(stk.back()); stk.pop_back();
            int64_t idx = stk.back().i; stk.pop_back();
            Val av = std::move(stk.back()); stk.pop_back();
            if (idx < 0 || size_t(idx) >= av.arr->size()) throw RuntimeTrap("array index out of bounds");
            (*av.arr)[size_t(idx)] = std::move(val); break;
        }
        case VmOp::GetField: {
            Val tv = std::move(stk.back()); stk.pop_back();
            stk.push_back((*tv.arr)[size_t(ins.a)]); break;
        }
        case VmOp::Cast: {
            Val a = std::move(stk.back()); stk.pop_back();
            Val r; r.kind = ins.tk;
            if (ins.tk == TypeKind::I64) r.i = (a.kind == TypeKind::U64) ? int64_t(a.u) : (a.kind == TypeKind::F64 ? int64_t(a.f) : a.i);
            else if (ins.tk == TypeKind::U64) r.u = (a.kind == TypeKind::I64) ? uint64_t(a.i) : (a.kind == TypeKind::F64 ? uint64_t(a.f) : a.u);
            else if (ins.tk == TypeKind::F64) r.f = (a.kind == TypeKind::I64) ? double(a.i) : (a.kind == TypeKind::U64 ? double(a.u) : a.f);
            else if (ins.tk == TypeKind::Int) r.bi = (a.kind == TypeKind::I64) ? BigInt::from_i64(a.i) : (a.kind == TypeKind::U64 ? BigInt::from_u64(a.u) : a.bi);
            stk.push_back(std::move(r)); break;
        }
        case VmOp::CallBuiltin: {
            std::vector<Val> a(size_t(ins.b));
            for (int i = ins.b - 1; i >= 0; i--) { a[size_t(i)] = std::move(stk.back()); stk.pop_back(); }
            Val r; r.kind = TypeKind::Unit;
            switch (ins.a) {
            case 1: std::fputs(a[0].s.c_str(), stdout); break;
            case 2: std::fputs(a[0].s.c_str(), stdout); std::fputc('\n', stdout); break;
            case 3: r.kind = TypeKind::String; r.s = val_to_str(a[0]); break;
            case 4: r.kind = TypeKind::I64; r.i = int64_t(a[0].kind == TypeKind::String ? a[0].s.size() : a[0].arr->size()); break;
            case 5: a[0].arr->push_back(std::move(a[1])); break;
            case 6:
                r.kind = TypeKind::Int;
                if (a[0].kind == TypeKind::Int) r.bi = a[0].bi;
                else if (a[0].kind == TypeKind::I64) r.bi = BigInt::from_i64(a[0].i);
                else if (a[0].kind == TypeKind::U64) r.bi = BigInt::from_u64(a[0].u);
                else r.bi = BigInt::from_str(a[0].s);
                break;
            case 7: {
                r.kind = TypeKind::Rat;
                BigInt n = (a[0].kind == TypeKind::Int) ? a[0].bi : BigInt::from_i64(a[0].i);
                BigInt d = (a[1].kind == TypeKind::Int) ? a[1].bi : BigInt::from_i64(a[1].i);
                r.br = BigRat::make(n, d); break;
            }
            case 8: r.kind = TypeKind::Int; r.bi = BigInt::gcd(a[0].bi, a[1].bi); break;
            case 9: {
                if (a[0].i < 0) throw RuntimeTrap("negative array length");
                r.kind = TypeKind::Array;
                r.arr = std::make_shared<std::vector<Val>>(size_t(a[0].i), a[1]);
                break;
            }
            }
            stk.push_back(std::move(r)); break;
        }
        case VmOp::CallFn: {
            std::vector<Val> a(size_t(ins.b));
            for (int i = ins.b - 1; i >= 0; i--) { a[size_t(i)] = std::move(stk.back()); stk.pop_back(); }
            stk.push_back(exec_func(mod, uint32_t(ins.a), std::move(a))); break;
        }
        case VmOp::Jmp: ip = size_t(ins.a); break;
        case VmOp::JmpFalse: { bool b = stk.back().b; stk.pop_back(); if (!b) ip = size_t(ins.a); break; }
        case VmOp::Ret: return std::move(stk.back());
        }
    }
    return {};
}

int run_mathvm(const Program& prog, bool print_bench) {
    MxbCompiler comp(prog);
    MxbModule mod = comp.compile();
    auto it = mod.fn_map.find("main");
    if (it == mod.fn_map.end()) throw CompileError("missing 'fn main()'");
    try {
        auto t0 = std::chrono::steady_clock::now();
        exec_func(mod, it->second, {});
        auto ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
        if (print_bench) std::fprintf(stderr, "[mathvm] %.2f ms\n", ms);
        return 0;
    } catch (const RuntimeTrap& tr) {
        std::fprintf(stderr, "MATHLANG RUNTIME TRAP: %s\n", tr.what());
        return 2;
    }
}

} // namespace mathlang
