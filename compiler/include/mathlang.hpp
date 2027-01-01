#pragma once
#include <array>
#include <cstdint>
#include <map>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

namespace mathlang {

struct SrcLoc { int line = 1; int col = 1; };

struct CompileError : std::runtime_error {
    SrcLoc loc;
    CompileError(const std::string& msg, SrcLoc l = {}) : std::runtime_error(
        "line " + std::to_string(l.line) + ":" + std::to_string(l.col) + ": " + msg), loc(l) {}
};

// =========================================================================
// LEXER TOKENS
// =========================================================================
enum class TokKind {
    End, Ident, IntLit, FloatLit, StrLit,
    // Punctuation / symbols
    LParen, RParen, LBracket, RBracket, LBrace, RBrace,
    Comma, Semi, Colon, Dot, DotDot, At,
    Eq, EqEq, NotEq, Lt, Le, Gt, Ge,
    Plus, Minus, Star, Slash, Percent, Caret, Pipe, Bang,
    AmpAmp, PipePipe, Arrow, Iff, ColonEq, Turnstile,
    PlusEq, MinusEq, StarEq,
    // Keywords
    KwSpec, KwImport, KwSort, KwProvable, KwStrict, KwFree, KwPure,
    KwTerm, KwDef, KwAxiom, KwTheorem, KwProof, KwBy,
    KwPrefix, KwInfix, KwInfixl, KwInfixr, KwPostfix, KwCircumfix, KwBinder, KwSep,
    KwFn, KwStruct, KwLet, KwMut, KwIf, KwElse, KwWhile, KwFor, KwIn,
    KwBreak, KwContinue, KwReturn, KwAs, KwTrue, KwFalse, KwAnd, KwOr, KwNot,
};

struct Token {
    TokKind kind = TokKind::End;
    std::string text;
    SrcLoc loc;
    bool adj_prev = false; // true iff ZERO whitespace/comment immediately preceded this token
};

std::vector<Token> tokenize(const std::string& src);

// =========================================================================
// PRESENTATION METADATA (STRICTLY EXCLUDED FROM STRUCTURAL HASHING & .mpb)
// =========================================================================
struct KbdMeta {
    std::string tab;
    std::string label;
    std::string template_tex;
};
struct PresMeta {
    std::string latex;
    std::string mathml;
    std::string idea;
    bool has_kbd = false;
    KbdMeta kbd;
};

// =========================================================================
// FORMAL / SYMBOL-FIRST MATH AST (.mspec & proof specs)
// =========================================================================
enum class Fixity { Prefix, Infix, InfixL, InfixR, Postfix, Circumfix, Binder };

struct NotationDecl {
    Fixity fixity = Fixity::InfixL;
    int prec = 0; // 0..100
    std::string symbol;
    std::string close_symbol; // circumfix only
    std::string sep_symbol;   // circumfix only (optional)
    std::string target;       // canonical term/def name
    PresMeta meta;
    SrcLoc loc;
};

struct FormalBinder {
    std::string name;
    std::string sort;
    bool is_bound = false;
    std::vector<std::string> deps;
};

struct FormalExpr {
    enum Kind { Var, IntConst, Call, BinderApp } kind = Var;
    std::string name;                      // var name, integer text, or target term/def
    std::string var_name;                  // binder bound var name
    std::string var_sort;                  // binder var sort
    std::vector<std::shared_ptr<FormalExpr>> args;
    SrcLoc loc;
};
using FExprPtr = std::shared_ptr<FormalExpr>;

struct SpecSort { std::string name; uint8_t flags = 0; SrcLoc loc; };
struct SpecTerm {
    std::string name; std::vector<FormalBinder> params; std::string ret_sort;
    PresMeta meta; SrcLoc loc;
};
struct SpecDef {
    std::string name; std::vector<FormalBinder> params; std::string ret_sort;
    std::vector<FormalBinder> dummies;
    FExprPtr body; PresMeta meta; SrcLoc loc;
};
struct SpecStmt {
    bool is_axiom = false;
    std::string name;
    std::vector<FormalBinder> binders;
    std::vector<std::pair<std::string, FExprPtr>> hyps;
    FExprPtr concl;
    PresMeta meta;
    SrcLoc loc;
};

// =========================================================================
// EXECUTABLE TYPES, EXPRESSIONS & STATEMENTS (Layer 1)
// =========================================================================
enum class TypeKind {
    Unknown, Unit, Bool, I64, U64, F64, Int, Rat, String, Array, Tuple, Struct
};

struct Type {
    TypeKind kind = TypeKind::Unknown;
    std::string name; // struct name
    std::vector<Type> params; // Array elem or Tuple elems
    Type(TypeKind k = TypeKind::Unknown, std::string n = "", std::vector<Type> p = {})
        : kind(k), name(std::move(n)), params(std::move(p)) {}
    bool operator==(const Type& o) const {
        return kind == o.kind && name == o.name && params == o.params;
    }
    bool operator!=(const Type& o) const { return !(*this == o); }
    std::string str() const;
    bool contains_f64() const;
};

struct Expr;
using ExprPtr = std::shared_ptr<Expr>;

struct Expr {
    enum Kind {
        IntLit, FloatLit, BoolLit, StrLit, Var,
        Unary, Binary, Call, Index, Field, ArrayLit, TupleLit, StructLit, Cast
    } kind = IntLit;
    SrcLoc loc;
    Type ty;
    std::string text; // literal text, ident, op, field, struct/fn name
    std::vector<ExprPtr> args;
    std::vector<std::string> field_names; // for StructLit
    Type cast_type;
};

struct Stmt;
using StmtPtr = std::shared_ptr<Stmt>;

struct Stmt {
    enum Kind { Let, Assign, If, While, For, Return, Break, Continue, ExprStmt, Block } kind = ExprStmt;
    SrcLoc loc;
    std::string name;
    bool is_mut = false;
    bool has_type = false;
    Type decl_type;
    std::string assign_op; // "=", "+=", "-=", "*="
    ExprPtr target; // lvalue for Assign
    ExprPtr expr;   // init, cond, return, for start, exprstmt
    ExprPtr expr2;  // for end
    std::vector<StmtPtr> body;
    std::vector<StmtPtr> else_body;
};

struct Param { std::string name; Type type; SrcLoc loc; };
struct StructDecl { std::string name; std::vector<Param> fields; SrcLoc loc; };
struct FnDecl {
    bool is_pure = false;
    std::string name;
    std::vector<Param> params;
    Type ret_type{TypeKind::Unit};
    std::vector<StmtPtr> body;
    SrcLoc loc;
};

struct TacticStep;
using TacticPtr = std::shared_ptr<TacticStep>;

struct CalcStep {
    FExprPtr lhs; // empty on continuation `= rhs by { ... };`
    FExprPtr rhs;
    std::vector<TacticPtr> tactic;
    std::string idea;
    SrcLoc loc;
};

struct TacticStep {
    enum Kind { Exact, Apply, Have, Unfold, Refl, Symm, Trans, Cong, Rw, Calc, Ring, NatRing, NatBin, AcRefl, Induction, DecideFinite, Linarith, OrderedRing, FieldSimp } kind = Refl;
    std::string name;              // lemma / def / hypothesis / local name
    std::string idea;              // optional @idea("...") prose (excluded from hashes)
    bool is_step = false;          // true when written with `step` milestone alias for `have`
    bool reverse = false;          // for `rw <- h`
    std::vector<FExprPtr> args;    // explicit term/proof args
    std::vector<std::string> dummies; // for `unfold d with v1, v2` or `induction n with k, ih`
    std::vector<std::string> using_hyps; // for `apply lem using h1, h2;`
    FExprPtr expr;                 // for `have` type, `trans` mid, `exact` expr
    std::vector<TacticPtr> sub;    // for `have` / `induction` base
    std::vector<TacticPtr> sub2;   // for `induction` step
    std::vector<CalcStep> calc_steps;
    SrcLoc loc;
};

struct ProofDeclStub {
    std::string name;
    std::vector<FormalBinder> binders;
    std::vector<std::pair<std::string, FExprPtr>> hyps;
    FExprPtr concl;
    bool is_by_block = false;
    std::vector<TacticPtr> tactics;
    FExprPtr proof_expr;
    std::string idea;              // optional @idea("...") prose (excluded from hashes)
    SrcLoc loc;
};

struct Program {
    bool is_spec = false;
    std::string module_name;
    std::vector<std::string> imports;
    std::vector<SpecSort> sorts;
    std::vector<SpecTerm> terms;
    std::vector<SpecDef> defs;
    std::vector<NotationDecl> notations;
    std::vector<SpecStmt> axioms;
    std::vector<SpecStmt> theorems;
    std::vector<ProofDeclStub> proofs;
    std::vector<StructDecl> structs;
    std::vector<FnDecl> funcs;
};

// Pipeline entrypoints
Program parse_source(const std::string& src, bool is_spec);
Program parse_source_with_notations(const std::string& src, bool is_spec, const std::vector<NotationDecl>& inherited);
void typecheck_program(Program& prog);

// Structural hashing & presentation exporters (zero presentation attrs in hashes!)
struct DeclHashEntry { std::string kind; std::string name; std::string hex; };
struct SpecHashes {
    std::vector<DeclHashEntry> entries;
    std::string spec_hash_hex;
    std::string target_theorem;
    std::vector<std::pair<std::string, std::string>> theorem_spec_hashes;
};
SpecHashes compute_spec_hashes(const Program& prog, const std::string& target_thm_name = "");

std::string export_latex(const Program& prog);
std::string export_mathml_html(const Program& prog);
std::string export_studio_schema_json(const Program& prog, const std::string& target_thm_name = "");
std::string export_mathjson_json(const Program& prog);
std::string translate_from_mathjson(const std::string& json_src, const Program& spec);

// Canonical MSP1 compilation, unified hashing, store & proof elaborator (Phase 3)
struct CompiledSpec {
    std::vector<uint8_t> msp1_bytes;
    std::string spec_hash_hex;
    std::array<uint8_t, 32> spec_hash{};
    std::vector<DeclHashEntry> entries;
    std::map<std::string, std::array<uint8_t, 32>> sort_hashes;
    std::map<std::string, std::array<uint8_t, 32>> term_hashes;
    std::map<std::string, std::array<uint8_t, 32>> axiom_hashes;
    std::map<std::string, std::array<uint8_t, 32>> thm_hashes;
    std::map<std::string, uint32_t> sort_idx;
    std::map<std::string, uint32_t> term_idx;
    std::map<std::string, uint32_t> stmt_idx;
};
CompiledSpec compile_spec_to_msp1(const Program& spec, const std::string& target_thm_name = "");

// Multi-file import loader (resolves .mspec / .math imports in topological order)
Program load_spec_with_imports(const std::string& path, const std::string& cli_root);
Program load_math_with_imports(const std::string& path, const std::string& cli_root, const std::vector<NotationDecl>& inherited = {});

struct ElaboratedProof {
    std::string thm_name;
    std::vector<uint8_t> msp1_bytes;
    std::vector<uint8_t> mpb1_bytes;
    std::string spec_hash_hex;
    std::string theorem_hash_hex;
    std::string proof_hash_hex;
    uint32_t store_expr_count = 0;
    uint32_t load_expr_count = 0;
    size_t raw_proof_bytes_no_dag = 0;
    std::string spine_json;
    std::string readability_status;
};
ElaboratedProof elaborate_proof(const Program& spec, const Program& proof_prog,
                                const ProofDeclStub& proof,
                                const std::map<std::string, std::vector<std::array<uint8_t, 32>>>& import_hashes = {});

struct TrustClassification {
    std::string tier;          // "CANONICAL (PEANO)", "CANONICAL (ZFC)", "PARAMETRIC (RING)", "CUSTOM AXIOMS"
    std::string short_label;   // "CANONICAL(PEANO)", "CANONICAL(ZFC)", "PARAMETRIC(RING)", "CUSTOM_AXIOMS(+K unknown: ...)"
    std::vector<std::string> unknown_axioms;
};
TrustClassification classify_trust_tier(const std::vector<std::string>& ax_hashes);

struct ReviewStatus {
    std::string state = "MACHINE_PROVED_UNREAD"; // "EMPIRICAL" | "MACHINE_PROVED_UNREAD" | "HUMAN_REVIEWED"
    std::string demoted_from;
    std::vector<std::string> mismatch_fields;
    std::string reviewer;
    std::string reviewed_at;
    std::string note;
};
ReviewStatus resolve_review_status(const std::string& spec_hash,
                                   const std::string& theorem_hash,
                                   const std::string& proof_hash,
                                   const std::string& theorem_name,
                                   const std::string& lock_path);

// Content-addressed .mathlang/store/ manager & direct libmathv-c binding
int cmd_check_file(const std::string& math_path, const std::string& spec_path,
                   const std::string& store_root, bool as_json, const std::string& cli_root);
int cmd_spine(const std::string& math_path, const std::string& spec_path,
              const std::string& target_thm, const std::string& out_path,
              const std::string& store_root, const std::string& lock_path,
              const std::string& cli_root);
int cmd_review(const std::string& subcmd, const std::string& target_path,
               const std::string& lock_path, const std::string& reviewer,
               const std::string& note, const std::string& target_thm,
               bool as_json, const std::string& cli_root);
int cmd_verify_direct(const std::string& spec_path, const std::string& mpb_path,
                      bool as_json, const std::string& cli_root);
int cmd_import_mm(const std::string& mm_path, const std::string& out_dir, size_t limit, const std::string& cli_root);
int cmd_notebook(const std::string& subcmd, const std::string& nb_path,
                 const std::string& out_dir, const std::string& store_root,
                 bool as_json, const std::string& cli_root);
int cmd_verify_bundle(const std::string& bundle_dir, bool as_json, const std::string& cli_root);
int cmd_lift_lean(const std::string& ndjson_path, const std::string& map_path,
                  const std::string& out_dir, const std::vector<std::string>& targets,
                  bool as_json, const std::string& cli_root);
int cmd_lift_mm(const std::string& mm_path, const std::string& out_dir,
                const std::vector<std::string>& targets,
                bool as_json, const std::string& cli_root);
int run_mathvm(const Program& prog, bool print_bench = false);
int build_native_c11(const Program& prog, const std::string& out_path, const std::string& mathrt_dir);

} // namespace mathlang
