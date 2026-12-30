#pragma once
#include <cstdint>
#include <map>
#include <memory>
#include <set>
#include <string>
#include <vector>

namespace mathlang::mathir {

// Minimal de-Leaned / source-agnostic MathIR v0.1 AST (Layer 1, untrusted)
struct IRNode;
using IRNodePtr = std::shared_ptr<IRNode>;

enum class IRKind {
    Var,     // local variable name
    Sym,     // mapped native symbol (e.g. Nat, Prop, +, *, ^, =, ==>, succ)
    LitNat,  // natural number literal (arbitrary decimal string)
    App,     // application fn(args...)
    Lam,     // lambda fun (name: ty) => body
    Forall,  // forall (name: ty), body  (also represents implication p ==> q when unused)
    Eq,      // lhs = rhs (typed equality over sort)
    Let,     // let name: ty := val; body
    Island   // opaque unmapped construct preserving source origin metadata
};

struct IRNode {
    IRKind kind = IRKind::Var;
    std::string text;             // var name, sym name, decimal digits, binder name, or island origin
    IRNodePtr ty;                 // binder/let/eq sort annotation (optional)
    IRNodePtr val;                // let value or eq lhs
    IRNodePtr body;               // lam/forall/let body or eq rhs
    std::vector<IRNodePtr> args;  // App args or Island raw children
    std::string raw_meta;         // optional origin metadata (for Island)
};

inline IRNodePtr mk_var(const std::string& n) {
    auto p = std::make_shared<IRNode>(); p->kind = IRKind::Var; p->text = n; return p;
}
inline IRNodePtr mk_sym(const std::string& n) {
    auto p = std::make_shared<IRNode>(); p->kind = IRKind::Sym; p->text = n; return p;
}
inline IRNodePtr mk_lit(const std::string& dec) {
    auto p = std::make_shared<IRNode>(); p->kind = IRKind::LitNat; p->text = dec; return p;
}
inline IRNodePtr mk_app(const std::string& fn, std::vector<IRNodePtr> args) {
    auto p = std::make_shared<IRNode>(); p->kind = IRKind::App; p->text = fn; p->args = std::move(args); return p;
}
inline IRNodePtr mk_eq(IRNodePtr ty, IRNodePtr lhs, IRNodePtr rhs) {
    auto p = std::make_shared<IRNode>(); p->kind = IRKind::Eq; p->ty = std::move(ty); p->val = std::move(lhs); p->body = std::move(rhs); return p;
}
inline IRNodePtr mk_forall(const std::string& nm, IRNodePtr ty, IRNodePtr body) {
    auto p = std::make_shared<IRNode>(); p->kind = IRKind::Forall; p->text = nm; p->ty = std::move(ty); p->body = std::move(body); return p;
}
inline IRNodePtr mk_lam(const std::string& nm, IRNodePtr ty, IRNodePtr body) {
    auto p = std::make_shared<IRNode>(); p->kind = IRKind::Lam; p->text = nm; p->ty = std::move(ty); p->body = std::move(body); return p;
}
inline IRNodePtr mk_island(const std::string& origin, const std::string& meta = "", std::vector<IRNodePtr> kids = {}) {
    auto p = std::make_shared<IRNode>(); p->kind = IRKind::Island; p->text = origin; p->raw_meta = meta; p->args = std::move(kids); return p;
}

struct IRParam {
    std::string name;
    std::string sort; // "Nat", "Prop", or Island
};

struct IRHyp {
    std::string name;
    IRNodePtr type;
};

struct IRDecl {
    std::string source_system;       // "lean4" | "metamath"
    std::string source_name;
    std::string target_name;         // sanitized native MathLang identifier
    std::vector<std::string> source_axioms;
    std::string kind;                // "axiom" | "def" | "thm"
    std::vector<IRParam> params;
    std::vector<IRHyp> hyps;
    IRNodePtr concl;                 // conclusion expression (or decl type for def)
    IRNodePtr body;                  // optional proof/def body
    std::string lift_status;         // "native" | "hybrid_island" | "unsupported"
    std::vector<std::string> notes;
    std::set<std::string> islands;
};

struct ConceptRule {
    std::string lean_name;
    std::string target;
    int arity = 0;
    int drop_args = 0;
    int drop_tail = 0;
    bool is_infix = false;
    bool is_prefix = false;
    int prec = 0;
    std::string bridge_id;
};

struct ConceptMap {
    std::string target_spec = "std/core/nat.mspec";
    std::set<std::string> forbidden_axioms;
    std::set<std::string> transparent_unwraps;
    std::map<std::string, std::string> types;
    std::map<std::string, ConceptRule> rules;
};

struct LiftStats {
    uint64_t erased_mdata = 0;
    uint64_t erased_ofnat = 0;
    uint64_t erased_typeclass_args = 0;
    uint64_t unwrapped_transparent = 0;
    uint64_t island_nodes = 0;
    uint64_t dead_lemmas_pruned = 0;
};

struct LiftBundle {
    std::string source_system;
    std::string source_meta;
    std::vector<IRDecl> decls;
    LiftStats stats;
};

// JSON escaping & MathIR serialization
std::string mir_json_esc(const std::string& s);
std::string serialize_mathir_json(const LiftBundle& bundle);

// Concept map loader (bridges/lean_to_mathlang.map.json)
ConceptMap load_concept_map(const std::string& path);

// Minimal deterministic JSON value for NDJSON v3.1.0 parsing
struct JsonVal {
    enum Kind { Null, Bool, Int, Str, Arr, Obj } kind = Null;
    bool b = false;
    int64_t i = 0;
    std::string s;
    std::vector<JsonVal> arr;
    std::map<std::string, JsonVal> obj;
    bool has(const std::string& k) const { return kind == Obj && obj.count(k); }
    const JsonVal& at(const std::string& k) const { return obj.at(k); }
};
JsonVal parse_json_strict(const std::string& line, int line_no);

// Lean 4 NDJSON v3.1.0 reader & semantic lifter
LiftBundle lift_lean_ndjson(const std::string& ndjson_path,
                            const ConceptMap& cmap,
                            const std::vector<std::string>& targets);

// Emit clean textbook .mspec + .math + verify via frozen Layer 0 dual kernels
struct EmittedTheoremReport {
    std::string source_name;
    std::string target_name;
    std::string lift_status;
    std::string verdict;
    std::string kernel_c11;
    std::string kernel_rust;
    std::string theorem_hash;
    std::string proof_hash;
    std::string spec_hash;
    uint64_t step_gas_used = 0;
    uint64_t byte_size = 0;
    std::string tactic;
    std::vector<std::string> source_axioms;
    std::vector<std::string> native_axioms;
    std::vector<std::string> islands;
    std::string error;
};

int emit_and_verify_mathir(const LiftBundle& bundle,
                           const std::string& out_dir,
                           const std::string& cli_root,
                           bool as_json);

// Metamath -> MathIR thin convergence adapter
LiftBundle lift_mm_to_mathir(const std::string& mm_path,
                             const std::vector<std::string>& targets);

} // namespace mathlang::mathir
