# 03 - MathLang Unified Syntax & Symbol-First Grammar

**Status:** Current (`v0.3.0`, zero Layer 0 changes; desugars strictly to canonical `.mpb`)
**Extensions:** `.mspec` (statements only), `.math` (proofs, notation, and code), and `.mnb` (math-first notebooks that lower into `.mspec` + `.math`)

---

## 1. 3-Layer Projection Architecture

1. **Visual Input & Display (`studio/` & `site/`):** MathLive (`<math-field>` + auto-generated keyboard tabs), native MathML Core, and LaTeX export. Pure presentation, never trusted by Layer 0.
2. **Semantic Bridge (`mathc`):** Structured MathJSON <-> symbol-first MathLang AST (zero raw LaTeX string guessing). Rejects implicit multiplication and ambiguous precedence fail-closed.
3. **Frozen Proof Core (`libmathv`):** Canonical `.mpb` + `VerifyReceipt`. Never sees LaTeX, Unicode math, `@latex`, `@mathml`, or `@kbd` metadata.

---

## 2. Lexical Structure

- **Encoding:** UTF-8 (LF/CRLF normalized outside strings).
- **Comments:** `// line` and nestable `/* block */`.
- **Identifiers:** `[A-Za-z_][A-Za-z0-9_]*`.
- **Literals:** Decimal integers (`[0-9]+(_[0-9]+)*`), `0x...`, `0b...`, floats (impure `fn` only: `[0-9]+\.[0-9]+([eE][+-]?[0-9]+)?`), strings `"..."`, booleans `true`/`false`.
- **Fail-Closed Adjacent-Token Rule:** Implicit juxtaposition multiplication is **banned** everywhere. An integer literal immediately followed by an identifier (`2x`) or `(` (`2(x)`), or two adjacent value expressions without an explicit operator (`x y`), is a hard parse error. Write `2 * x`.
- **Symbolic Operator Tokens:** `+`, `-`, `*`, `/`, `%`, `^`, `=`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `|`, `!`, `&&`, `||`, `->`, `<->`, `:=`, `|-`, `,`, `;`, `:`, `(`, `)`, `[`, `]`, `{`, `}`, `..`, `@`, and quoted custom symbols inside notation declarations (e.g. `infix 40 "|"`).
- **Keywords:** `spec`, `import`, `sort`, `provable`, `strict`, `free`, `pure`, `term`, `def`, `axiom`, `theorem`, `proof`, `by`, `prefix`, `infix`, `infixl`, `infixr`, `postfix`, `circumfix`, `binder`, `forall`, `exists`, `sum`, `fn`, `struct`, `let`, `mut`, `if`, `else`, `while`, `for`, `in`, `break`, `continue`, `return`, `as`, `true`, `false`, `and`, `or`, `not`.

---

## 3. Declarative Symbol-First Notation (Pure Frontend Sugar)

Notation declarations appear inside `.mspec` or `.math` and **desugar deterministically** into canonical Layer 0 `term` applications:

```ebnf
notation_decl ::= "prefix"    prec_int string_lit "=>" qual_ident pres_attr* ";"
                | "infix"     prec_int string_lit "=>" qual_ident pres_attr* ";"
                | "infixl"    prec_int string_lit "=>" qual_ident pres_attr* ";"
                | "infixr"    prec_int string_lit "=>" qual_ident pres_attr* ";"
                | "postfix"   prec_int string_lit "=>" qual_ident pres_attr* ";"
                | "circumfix" string_lit string_lit ("sep" string_lit)? "=>" qual_ident pres_attr* ";"
                | "binder"    prec_int ident "=>" qual_ident pres_attr* ";"

prec_int      ::= 0..100
```

### Fail-Closed Ambiguity & Collision Rules
The parser **rejects at parse time** if:
1. Two notations register the same `symbol` in the same fixity slot (duplicate `prefix`, `infix*`, `postfix`, `circumfix` open/close pair, or `binder`).
2. `prec_int` is outside `0..100`.
3. A non-associative `infix` operator is chained without parentheses (e.g., `a = b = c` → error; write `(a = b) = c`).
4. Two different operators of conflicting associativity (`infixl` vs `infixr` or `infix`) share the **exact same precedence** in an unparenthesized expression (`a op1 b op2 c` → error; add parentheses).
5. Any implicit juxtaposition (`2x`, `2(x)`, `(a)(b)`) occurs.

---

## 4. Presentation Metadata (Strictly Excluded From Hashing & `.mpb`)

Optional annotations attach to `term`, `def`, `theorem`, or `notation` declarations:

```ebnf
pres_attr ::= "@latex"  "(" string_lit ")"
            | "@mathml" "(" string_lit ")"
            | "@kbd"    "(" kbd_arg ("," kbd_arg)* ")"
kbd_arg   ::= ("tab" | "label" | "template") "=" string_lit
```

- `@latex("{0}^{2}")`: TeX render template using positional slots `{0}`, `{1}`, ...
- `@mathml("<msup>{0}<mn>2</mn></msup>")`: Optional native MathML Core override (auto-derived from AST/notation when omitted).
- `@kbd(tab="GPS", label="C_s", template="\\left[{#0}^{2}, ({#0}+1)^{2}\\right]")`: MathLive placeholder button spec exported by `math export --studio-schema`.

**CRITICAL HASH INVARIANT:** All `@latex`, `@mathml`, and `@kbd` metadata is stored strictly outside the structural AST and **completely stripped before computing alpha-normalized SHA-256 hashes**. Editing how a symbol renders or adding keyboard buttons NEVER changes a declaration's hash, `spec_hash`, or `.mpb` bytes.

---

## 5. Formal Declarations & Executable Grammar

```ebnf
spec_file     ::= "spec" qual_ident ";" spec_item*
math_file     ::= math_item*
spec_item     ::= import_decl | sort_decl | term_decl | def_decl | notation_decl | axiom_decl | theorem_sig
math_item     ::= import_decl | notation_decl | proof_decl | struct_decl | fn_decl

sort_decl     ::= "sort" ident (":" sort_flag+)? ";"
sort_flag     ::= "provable" | "strict" | "free" | "pure"

term_decl     ::= "term" ident "(" param_sig_list? ")" ":" ident pres_attr* ";"
def_decl      ::= "def"  ident "(" param_sig_list? ")" ":" ident ":=" math_expr pres_attr* ";"
                | "def"  "(" math_pattern ")" (":" ident)? ":=" math_expr pres_attr* ";"

axiom_decl    ::= "axiom"   ident ":" math_expr pres_attr* ";"
                | "axiom"   ident binder_list hyp_list "|-" math_expr pres_attr* ";"
theorem_sig   ::= "theorem" ident ":" math_expr pres_attr* ";"
                | "theorem" ident binder_list hyp_list "|-" math_expr pres_attr* ";"

proof_decl    ::= "proof" qual_ident binder_list hyp_list "|-" math_expr ":=" proof_body ";"
proof_body    ::= "by" "{" tactic_stmt* "}" | proof_term

struct_decl   ::= "struct" ident "{" field_decl* "}"
fn_decl       ::= "pure"? "fn" ident "(" fn_params? ")" ("->" type_expr)? block
type_expr     ::= "Int" | "Rat" | "i64" | "u64" | "f64" | "Bool" | "String" | "Unit"
                | "Array" "<" type_expr ">" | "(" type_expr ("," type_expr)+ ")" | ident
```

---

## 6. Symbol-First GPS Example (`tests/lang_tests/gps_chamber_sample.mspec`)

```mathlang
spec std.gps.chamber_demo;

sort Prop : provable strict;
sort Nat;
sort Interval;

term zero : Nat @latex("0");
term succ(n: Nat) : Nat @latex("S({0})");
term add(a: Nat, b: Nat) : Nat @latex("{0} + {1}");
term mul(a: Nat, b: Nat) : Nat @latex("{0} \\cdot {1}");
term pow(a: Nat, b: Nat) : Nat @latex("{0}^{{{1}}}")
    @kbd(tab="Math", label="x^y", template="#@^{#?}");
term eq(a: Nat, b: Nat) : Prop @latex("{0} = {1}");
term pair(a: Nat, b: Nat) : Interval @latex("[{0}, {1}]");
term dvd_rel(a: Nat, b: Nat) : Prop;
term exists_nat({x}: Nat, p: Prop) : Prop @latex("\\exists {0},\\; {1}")
    @kbd(tab="Logic", label="∃", template="\\exists {#0}, {#1}");
term forall_nat({x}: Nat, p: Prop) : Prop @latex("\\forall {0},\\; {1}")
    @kbd(tab="Logic", label="∀", template="\\forall {#0}, {#1}");

infix  20 "="  => eq;
infixl 50 "+"  => add;
infixl 60 "*"  => mul;
infixr 70 "^"  => pow;
infix  30 "|"  => dvd_rel;
circumfix "[" "]" sep "," => pair;
binder 10 forall => forall_nat;
binder 10 exists => exists_nat;

def sq(n: Nat) : Nat := n * n
    @latex("{0}^{2}")
    @kbd(tab="GPS", label="x²", template="#@^{2}");

def gnomon(s: Nat) : Nat := 2 * s + 1
    @latex("\\mathrm{gnomon}({0})")
    @kbd(tab="GPS", label="gnomon", template="\\mathrm{gnomon}({#0})");

def chamber(s: Nat) : Interval := [s^2, (s + 1)^2]
    @latex("\\left[{0}^{2},\\, ({0}+1)^{2}\\right]")
    @kbd(tab="GPS", label="C_s", template="\\left[{#0}^{2}, ({#0}+1)^{2}\\right]");

def divides(a: Nat, b: Nat) : Prop := exists k: Nat, b = a * k
    @latex("{0} \\mid {1}")
    @kbd(tab="GPS", label="a|b", template="{#0} \\mid {#1}");

// Pure definitional theorem (closes by unfold + refl)
theorem sq_def : forall s: Nat, sq(s) = s * s;

// Arithmetic theorem (proved via calc or nat_ring in std/gps/chamber.math)
theorem gnomon_diff : forall s: Nat, s^2 + gnomon(s) = (s + 1)^2;
```

For an even lighter workflow without naming internal lemmas, see **Notebook Mode (`.mnb`)** examples under `examples/notebooks/` and [QUICKSTART.md](QUICKSTART.md).
