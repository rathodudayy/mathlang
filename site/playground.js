/* MathLang Browser Playground (zero eval, strict CSP, BigInt sandbox) */
(function () {
  'use strict';

  const PRESETS = {
    bin_peano: {
      name: 'binary_peano_demo.math',
      code: [
        'import "std/core/nat_bin.mspec";',
        '',
        '// Click "Prove & Verify (WASM)" to compile & verify this directly in your browser!',
        'theorem ramanujan_7 |- 5040 + 1 = 71 * 71;',
        '',
        'proof ramanujan_7 |- 5040 + 1 = 71 * 71 := by {',
        '  nat_bin;',
        '};',
      ].join('\n') + '\n',
    },
    gps_nb: {
      name: 'gps_oppermann_exploration.mnb',
      code: [
        'notebook gps_oppermann_exploration;',
        'use std.gps.chamber;',
        '',
        '// Pure-math helper definitions (run with exact BigInt in browser)',
        'define gnomon(s) = 2 * s + 1',
        'define pronic(s) = s * (s + 1)',
        'define prime_count(lo, hi) = count p in (lo, hi) where is_prime(p)',
        '',
        'compute gnomon(42)',
        'compute pronic(10)',
        'compute prime_count(100, 121)',
        '',
        '// Empirical hypothesis check (NOT a formal proof)',
        'test for s in 2..100: prime_count(s^2, s^2 + s) >= 1',
        '',
        '// Formal step proof (compile locally with math.exe for dual C11+Rust+WASM .mpb)',
        'prove gnomon_identity_nb (s: Nat): s^2 + gnomon(s) = (s + 1)^2:',
        '  = s^2 + (2 * s + 1)',
        '  = s^2 + 2 * s + 1',
        '  = (s + 1)^2',
      ].join('\n') + '\n',
    },
    euler_nb: {
      name: 'algebra_identities.mnb',
      code: [
        'notebook algebra_identities;',
        'use std.algebra.identities;',
        '',
        'define euler_poly(n) = n^2 + n + 41',
        '',
        'compute euler_poly(0)',
        'compute euler_poly(39)',
        'compute euler_poly(40)',
        '',
        '// Intentional counterexample: fails first at n = 40 (1681 = 41^2)',
        'test for n in 0..50: is_prime(euler_poly(n))',
        '',
        'prove sophie_germain_nb (a: R, b: R): a^4 + 4 * b^4 = (a^2 + 2 * b^2 + 2 * a * b) * (a^2 + 2 * b^2 - 2 * a * b):',
        '  = (a^2 + 2 * b^2)^2 - (2 * a * b)^2',
        '  = (a^2 + 2 * b^2 + 2 * a * b) * (a^2 + 2 * b^2 - 2 * a * b)',
      ].join('\n') + '\n',
    },
    collatz_math: {
      name: 'collatz_exact.math',
      code: [
        '// Exact arbitrary-precision Collatz trajectory in pure fn subset',
        'pure fn pow2(e: Int) -> Int {',
        '  let mut r: Int = Int(1);',
        '  let mut i: Int = Int(0);',
        '  while i < e {',
        '    r = r * Int(2);',
        '    i = i + Int(1);',
        '  }',
        '  return r;',
        '}',
        '',
        'pure fn collatz_steps(start: Int) -> Int {',
        '  let mut n: Int = start;',
        '  let mut steps: Int = Int(0);',
        '  while n > Int(1) {',
        '    if n % Int(2) == Int(0) {',
        '      n = n / Int(2);',
        '    } else {',
        '      n = Int(3) * n + Int(1);',
        '    }',
        '    steps = steps + Int(1);',
        '  }',
        '  return steps;',
        '}',
        '',
        'fn main() {',
        '  let n: Int = pow2(Int(100)) - Int(1);',
        '  println("collatz_steps(2^100 - 1) = " + str(collatz_steps(n)));',
        '  println("collatz_steps(27) = " + str(collatz_steps(Int(27))));',
        '}',
      ].join('\n') + '\n',
    },
    primes_math: {
      name: 'number_theory_helpers.math',
      code: [
        'pure fn sq(n: Int) -> Int {',
        '  return n * n;',
        '}',
        '',
        'pure fn gnomon(s: Int) -> Int {',
        '  return Int(2) * s + Int(1);',
        '}',
        '',
        'fn main() {',
        '  let s: Int = Int(1000000000000);',
        '  println("gnomon(10^12) = " + str(gnomon(s)));',
        '  println("s^2 + gnomon(s) == (s+1)^2: " + str(sq(s) + gnomon(s) == sq(s + Int(1))));',
        '  println("isqrt(10^24) = " + str(isqrt(sq(s))));',
        '  println("gcd(48, 18) = " + str(gcd(Int(48), Int(18))));',
        '  println("is_prime(1000003) = " + str(is_prime(Int(1000003))));',
        '}',
      ].join('\n') + '\n',
    },
    peano_spec: {
      name: 'minimal_peano.mspec',
      code: [
        'spec my.peano_demo;',
        '',
        'sort Prop : provable strict;',
        'sort Nat;',
        '',
        'term zero : Nat @latex("0");',
        'term succ(n: Nat) : Nat @latex("S({0})");',
        'term add(a: Nat, b: Nat) : Nat @latex("{0} + {1}");',
        'term eq(a: Nat, b: Nat) : Prop @latex("{0} = {1}");',
        '',
        'infix  20 "=" => eq;',
        'infixl 50 "+" => add;',
        '',
        'def one : Nat := succ(zero) @latex("1");',
        'def two : Nat := succ(one) @latex("2");',
        '',
        'axiom add_zero (a: Nat) |- a + zero = a;',
        'axiom add_succ (a: Nat) (b: Nat) |- a + succ(b) = succ(a + b);',
        'theorem one_plus_one |- one + one = two;',
      ].join('\n') + '\n',
    },
    blank: {
      name: 'scratchpad.mnb',
      code: [
        'notebook scratchpad;',
        'use std.gps.chamber;',
        '',
        'define f(n) = n^2 + 1',
        'compute f(10)',
        'test for n in 1..20: f(n) > 0',
      ].join('\n') + '\n',
    },
  };

  const KW = new Set([
    'notebook', 'use', 'define', 'compute', 'test', 'for', 'in', 'where', 'count', 'sum', 'prove',
    'spec', 'import', 'sort', 'provable', 'strict', 'free', 'pure', 'term', 'def', 'axiom', 'theorem',
    'proof', 'by', 'prefix', 'infix', 'infixl', 'infixr', 'postfix', 'circumfix', 'sep', 'binder',
    'forall', 'exists', 'fn', 'struct', 'let', 'mut', 'if', 'else', 'while', 'break', 'continue',
    'return', 'as', 'true', 'false', 'and', 'or', 'not', 'calc', 'rw', 'apply', 'unfold', 'have',
    'refl', 'symm', 'trans', 'cong', 'ring', 'nat_ring', 'induction', 'with', 'decide_finite',
  ]);
  const TY = new Set(['Int', 'Rat', 'Nat', 'Prop', 'Interval', 'R', 'i64', 'u64', 'f64', 'Bool', 'String', 'Unit', 'Array']);

  function mk(tag, cls, text) {
    const el = document.createElement(tag);
    if (cls) el.className = cls;
    if (text !== undefined) el.textContent = String(text);
    return el;
  }

  function detectMode(code, fallbackName) {
    if (/^\s*notebook\s+/m.test(code) || /^\s*(define|compute|test\s+for|prove)\s+/m.test(code)) return 'mnb';
    if (/^\s*spec\s+/m.test(code) && !/\bfn\s+main\s*\(/.test(code)) return 'mspec';
    if (fallbackName && fallbackName.endsWith('.mspec')) return 'mspec';
    if (fallbackName && fallbackName.endsWith('.mnb')) return 'mnb';
    return 'math';
  }

  /* ==================== SAFE SYNTAX HIGHLIGHTER ==================== */
  function highlightInto(pre, code) {
    const frag = document.createDocumentFragment();
    const re = /(\/\/[^\n]*|\/\*[\s\S]*?\*\/|"(?:\\.|[^"\\])*"|@[A-Za-z_][A-Za-z0-9_]*|\b\d+(?:_\d+)*\b|\b[A-Za-z_][A-Za-z0-9_]*\b)/g;
    let last = 0;
    let m;
    while ((m = re.exec(code)) !== null) {
      if (m.index > last) frag.appendChild(document.createTextNode(code.slice(last, m.index)));
      const tok = m[0];
      let cls = '';
      if (tok.startsWith('//') || tok.startsWith('/*')) cls = 'tok-com';
      else if (tok.startsWith('"')) cls = 'tok-str';
      else if (tok.startsWith('@')) cls = 'tok-ann';
      else if (/^\d/.test(tok)) cls = 'tok-num';
      else if (KW.has(tok)) cls = 'tok-kw';
      else if (TY.has(tok)) cls = 'tok-ty';
      if (cls) frag.appendChild(mk('span', cls, tok));
      else frag.appendChild(document.createTextNode(tok));
      last = m.index + tok.length;
    }
    if (last < code.length) frag.appendChild(document.createTextNode(code.slice(last)));
    if (code.endsWith('\n')) frag.appendChild(document.createTextNode(' '));
    pre.textContent = '';
    pre.appendChild(frag);
  }

  /* ==================== STATIC DIAGNOSTICS & LINTER ==================== */
  function lintSource(code, mode) {
    const diags = [];
    const lines = code.split('\n');
    const stack = [];
    const pairs = { '(': ')', '[': ']', '{': '}' };
    const closeSet = new Set([')', ']', '}']);

    let inBlock = false;
    let inPureFn = false;
    let pureDepth = 0;
    let braceDepth = 0;
    let sawUse = false;

    for (let li = 0; li < lines.length; li++) {
      const raw = lines[li];
      const ln = li + 1;
      // Strip comments & strings for lexical checks
      let clean = '';
      for (let i = 0; i < raw.length; i++) {
        if (inBlock) {
          if (raw[i] === '*' && raw[i + 1] === '/') { inBlock = false; i++; }
          continue;
        }
        if (raw[i] === '/' && raw[i + 1] === '/') break;
        if (raw[i] === '/' && raw[i + 1] === '*') { inBlock = true; i++; continue; }
        if (raw[i] === '"') {
          i++;
          while (i < raw.length && raw[i] !== '"') { if (raw[i] === '\\') i++; i++; }
          clean += ' "" ';
          continue;
        }
        clean += raw[i];
      }

      if (/^\s*use\s+[A-Za-z0-9_.]+\s*;/.test(clean)) sawUse = true;

      // Track pure fn scope
      if (/\bpure\s+fn\b/.test(clean)) { inPureFn = true; pureDepth = braceDepth; }
      if (inPureFn) {
        if (/\bf64\b/.test(clean)) {
          diags.push({ sev: 'err', line: ln, msg: 'f64 is forbidden inside pure fn (breaks determinism).' });
        }
        if (/\b(println|print|read_file|write_file)\s*\(/.test(clean)) {
          diags.push({ sev: 'err', line: ln, msg: 'I/O call is forbidden inside pure fn.' });
        }
      }

      // Implicit multiplication check (e.g. 2x, 2(x)) while allowing 1_000 numeric separators
      const impMul = clean.match(/(?:^|[^A-Za-z0-9_])(\d+(?:_\d+)*)([A-Za-z][A-Za-z0-9_]*|\()/);
      if (impMul && !/^0[xb]/i.test(impMul[1] + impMul[2])) {
        diags.push({
          sev: 'err',
          line: ln,
          msg: 'Implicit multiplication "' + impMul[1] + impMul[2] + '" is banned in MathLang. Write "' + impMul[1] + ' * ' + impMul[2] + '".',
        });
      }

      // Brackets
      for (let i = 0; i < clean.length; i++) {
        const ch = clean[i];
        if (pairs[ch]) {
          stack.push({ ch, ln });
          if (ch === '{') braceDepth++;
        } else if (closeSet.has(ch)) {
          if (ch === '}') braceDepth--;
          const top = stack.pop();
          if (!top || pairs[top.ch] !== ch) {
            diags.push({ sev: 'err', line: ln, msg: 'Unmatched closing "' + ch + '".' });
          }
          if (inPureFn && braceDepth <= pureDepth && ch === '}') inPureFn = false;
        }
      }
    }

    for (const u of stack) {
      diags.push({ sev: 'err', line: u.ln, msg: 'Unclosed "' + u.ch + '".' });
    }
    if (mode === 'mnb' && !sawUse) {
      diags.push({ sev: 'warn', line: 1, msg: 'Notebook is missing an explicit domain header (e.g. "use std.gps.chamber;"). MathLang CLI requires explicit imports.' });
    }
    if (mode === 'mspec' && /\bproof\s+/.test(code)) {
      diags.push({ sev: 'err', line: 1, msg: '.mspec files are statement-only and must not contain proof blocks.' });
    }
    if (diags.length === 0) {
      const annCount = (code.match(/@(latex|mathml|kbd)\b/g) || []).length;
      diags.push({
        sev: 'ok',
        line: 0,
        msg: 'No static issues detected (' + mode + ' mode).' + (annCount ? ' Found ' + annCount + ' presentation annotation(s) that are stripped before SHA-256 hashing.' : ''),
      });
    }
    return diags;
  }

  /* ==================== SAFE BIGINT BUILT-INS ==================== */
  function biAbs(n) { return n < 0n ? -n : n; }
  function biPow(base, exp) {
    if (exp < 0n) throw new Error('Negative exponent not supported on exact Int');
    if (exp > 2048n) throw new Error('Exponent capped at 2048 in browser sandbox');
    let res = 1n, b = base, e = exp;
    while (e > 0n) {
      if (e & 1n) res *= b;
      b *= b;
      e >>= 1n;
    }
    return res;
  }
  function biIsqrt(n) {
    if (n < 0n) throw new Error('isqrt domain error (n < 0)');
    if (n < 2n) return n;
    let x = n;
    let y = (x + 1n) >> 1n;
    while (y < x) { x = y; y = (x + n / x) >> 1n; }
    return x;
  }
  function biGcd(a, b) {
    a = biAbs(a); b = biAbs(b);
    while (b !== 0n) { const t = a % b; a = b; b = t; }
    return a;
  }
  function biIsPrime(n) {
    if (n < 2n) return false;
    if (n === 2n || n === 3n) return true;
    if (n % 2n === 0n || n % 3n === 0n) return false;
    if (n > 1000000000000n) {
      // Small deterministic Miller-Rabin bases for large sandbox inputs
      const bases = [2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n];
      let d = n - 1n, s = 0n;
      while ((d & 1n) === 0n) { d >>= 1n; s++; }
      const modPow = (b, e, m) => {
        let r = 1n; b %= m;
        while (e > 0n) { if (e & 1n) r = (r * b) % m; b = (b * b) % m; e >>= 1n; }
        return r;
      };
      for (const a of bases) {
        if (a >= n) continue;
        let x = modPow(a, d, n);
        if (x === 1n || x === n - 1n) continue;
        let comp = true;
        for (let r = 1n; r < s; r++) {
          x = (x * x) % n;
          if (x === n - 1n) { comp = false; break; }
        }
        if (comp) return false;
      }
      return true;
    }
    for (let i = 5n; i * i <= n; i += 6n) {
      if (n % i === 0n || n % (i + 2n) === 0n) return false;
    }
    return true;
  }

  /* ==================== SAFE EXPRESSION TOKENIZER & PARSER ==================== */
  function tokenizeExpr(src) {
    const toks = [];
    let i = 0;
    while (i < src.length) {
      const ch = src[i];
      if (/\s/.test(ch)) { i++; continue; }
      if (ch === '/' && src[i + 1] === '/') break;
      if (ch === '"') {
        let j = i + 1, s = '';
        while (j < src.length && src[j] !== '"') {
          if (src[j] === '\\' && j + 1 < src.length) { j++; s += src[j] === 'n' ? '\n' : src[j]; }
          else s += src[j];
          j++;
        }
        toks.push({ t: 'str', v: s });
        i = j + 1;
        continue;
      }
      const two = src.slice(i, i + 2);
      if (['==', '!=', '<=', '>=', '&&', '||', '..'].includes(two)) {
        toks.push({ t: 'op', v: two }); i += 2; continue;
      }
      if ('+-*/%^=<>(),:[];!'.includes(ch)) {
        toks.push({ t: 'op', v: ch }); i++; continue;
      }
      if (/\d/.test(ch)) {
        let j = i;
        while (j < src.length && /[\d_]/.test(src[j])) j++;
        if (j < src.length && /[A-Za-z_]/.test(src[j])) {
          throw new Error('Implicit multiplication is banned: ' + src.slice(i, j + 1));
        }
        toks.push({ t: 'num', v: BigInt(src.slice(i, j).replace(/_/g, '')) });
        i = j;
        continue;
      }
      if (/[A-Za-z_]/.test(ch)) {
        let j = i;
        while (j < src.length && /[A-Za-z0-9_]/.test(src[j])) j++;
        toks.push({ t: 'id', v: src.slice(i, j) });
        i = j;
        continue;
      }
      throw new Error('Unexpected character "' + ch + '"');
    }
    return toks;
  }

  function createEvaluator(fns, budget) {
    const tick = () => { if (++budget.steps > 250000) throw new Error('Sandbox step limit (250,000) exceeded'); };

    function evalExprStr(src, env) {
      const toks = tokenizeExpr(src);
      let pos = 0;
      const peek = () => toks[pos];
      const next = () => toks[pos++];

      const parseTernary = () => {
        const val = parseOr();
        if (peek() && peek().t === 'id' && peek().v === 'if') {
          next();
          const cond = parseOr();
          if (!peek() || peek().t !== 'id' || peek().v !== 'else') throw new Error('Expected "else" in conditional expression');
          next();
          const alt = parseTernary();
          return cond ? val : alt;
        }
        return val;
      };
      const parseOr = () => {
        let l = parseAnd();
        while (peek() && ((peek().t === 'op' && peek().v === '||') || (peek().t === 'id' && peek().v === 'or'))) {
          next();
          const r = parseAnd();
          l = Boolean(l) || Boolean(r);
        }
        return l;
      };
      const parseAnd = () => {
        let l = parseCmp();
        while (peek() && ((peek().t === 'op' && peek().v === '&&') || (peek().t === 'id' && peek().v === 'and'))) {
          next();
          const r = parseCmp();
          l = Boolean(l) && Boolean(r);
        }
        return l;
      };
      const parseCmp = () => {
        let l = parseAdd();
        while (peek() && peek().t === 'op' && ['==', '!=', '<', '<=', '>', '>=', '='].includes(peek().v)) {
          const op = next().v;
          const r = parseAdd();
          if (op === '==' || op === '=') l = (l === r);
          else if (op === '!=') l = (l !== r);
          else if (op === '<') l = (l < r);
          else if (op === '<=') l = (l <= r);
          else if (op === '>') l = (l > r);
          else if (op === '>=') l = (l >= r);
        }
        return l;
      };
      const parseAdd = () => {
        let l = parseMul();
        while (peek() && peek().t === 'op' && (peek().v === '+' || peek().v === '-')) {
          const op = next().v;
          const r = parseMul();
          tick();
          if (op === '+') l = (typeof l === 'string' || typeof r === 'string') ? String(l) + String(r) : (l + r);
          else l = l - r;
        }
        return l;
      };
      const parseMul = () => {
        let l = parsePow();
        while (peek() && peek().t === 'op' && (peek().v === '*' || peek().v === '/' || peek().v === '%')) {
          const op = next().v;
          const r = parsePow();
          tick();
          if (op === '*') l = l * r;
          else if (op === '/') { if (r === 0n) throw new Error('Division by zero'); l = l / r; }
          else { if (r === 0n) throw new Error('Modulo by zero'); l = l % r; }
        }
        return l;
      };
      const parsePow = () => {
        const b = parseUnary();
        if (peek() && peek().t === 'op' && peek().v === '^') {
          next();
          const e = parsePow();
          tick();
          return biPow(b, e);
        }
        return b;
      };
      const parseUnary = () => {
        if (peek() && peek().t === 'op' && peek().v === '-') { next(); return -parseUnary(); }
        if (peek() && ((peek().t === 'op' && peek().v === '!') || (peek().t === 'id' && peek().v === 'not'))) {
          next(); return !parseUnary();
        }
        return parsePrimary();
      };
      const parsePrimary = () => {
        const tk = peek();
        if (!tk) throw new Error('Unexpected end of expression');
        if (tk.t === 'num' || tk.t === 'str') { next(); return tk.v; }
        if (tk.t === 'op' && tk.v === '(') {
          next();
          const v = parseTernary();
          if (!peek() || peek().t !== 'op' || peek().v !== ')') throw new Error('Missing closing ")"');
          next();
          return v;
        }
        if (tk.t === 'id' && tk.v === 'true') { next(); return true; }
        if (tk.t === 'id' && tk.v === 'false') { next(); return false; }

        // Notebook aggregate: count p in (lo, hi)|[lo, hi] where cond
        if (tk.t === 'id' && tk.v === 'count') {
          next();
          const vname = next().v;
          if (next().v !== 'in') throw new Error('Expected "in" after count variable');
          const openCh = next().v; // ( or [
          const loTokStart = pos;
          let depth = 0;
          while (pos < toks.length && !(depth === 0 && toks[pos].t === 'op' && toks[pos].v === ',')) {
            if (toks[pos].v === '(') depth++;
            else if (toks[pos].v === ')') depth--;
            pos++;
          }
          const loExpr = toks.slice(loTokStart, pos).map(t => t.t === 'num' ? t.v.toString() : t.v).join(' ');
          next(); // ,
          const hiStart = pos;
          depth = 0;
          while (pos < toks.length && !(depth === 0 && toks[pos].t === 'op' && (toks[pos].v === ')' || toks[pos].v === ']'))) {
            if (toks[pos].v === '(') depth++;
            else if (toks[pos].v === ')') depth--;
            pos++;
          }
          const hiExpr = toks.slice(hiStart, pos).map(t => t.t === 'num' ? t.v.toString() : t.v).join(' ');
          const closeCh = next().v;
          if (next().v !== 'where') throw new Error('Expected "where" in count expression');
          const condToks = toks.slice(pos);
          pos = toks.length;
          const lo = evalExprStr(loExpr, env) + (openCh === '(' ? 1n : 0n);
          const hi = evalExprStr(hiExpr, env) - (closeCh === ')' ? 1n : 0n);
          const condSrc = condToks.map(t => t.t === 'num' ? t.v.toString() : (t.t === 'str' ? JSON.stringify(t.v) : t.v)).join(' ');
          let total = 0n;
          for (let x = lo; x <= hi; x++) {
            tick();
            const subEnv = Object.assign({}, env, { [vname]: x });
            if (evalExprStr(condSrc, subEnv)) total++;
          }
          return total;
        }

        // Notebook aggregate: sum(k = lo..hi, body)
        if (tk.t === 'id' && tk.v === 'sum' && toks[pos + 1] && toks[pos + 1].v === '(') {
          next(); next();
          const vname = next().v;
          if (next().v !== '=') throw new Error('Expected "=" in sum(k = lo..hi, body)');
          const loStart = pos;
          while (pos < toks.length && toks[pos].v !== '..') pos++;
          const loExpr = toks.slice(loStart, pos).map(t => t.t === 'num' ? t.v.toString() : t.v).join(' ');
          next(); // ..
          const hiStart = pos;
          while (pos < toks.length && toks[pos].v !== ',') pos++;
          const hiExpr = toks.slice(hiStart, pos).map(t => t.t === 'num' ? t.v.toString() : t.v).join(' ');
          next(); // ,
          const bStart = pos;
          let depth = 0;
          while (pos < toks.length && !(depth === 0 && toks[pos].v === ')')) {
            if (toks[pos].v === '(') depth++;
            else if (toks[pos].v === ')') depth--;
            pos++;
          }
          const bodySrc = toks.slice(bStart, pos).map(t => t.t === 'num' ? t.v.toString() : t.v).join(' ');
          next(); // )
          const lo = evalExprStr(loExpr, env);
          const hi = evalExprStr(hiExpr, env);
          let acc = 0n;
          for (let x = lo; x <= hi; x++) {
            tick();
            acc += evalExprStr(bodySrc, Object.assign({}, env, { [vname]: x }));
          }
          return acc;
        }

        if (tk.t === 'id') {
          const name = next().v;
          if (peek() && peek().t === 'op' && peek().v === '(') {
            next();
            const args = [];
            if (!(peek() && peek().t === 'op' && peek().v === ')')) {
              while (true) {
                args.push(parseTernary());
                if (peek() && peek().t === 'op' && peek().v === ',') { next(); continue; }
                break;
              }
            }
            if (!peek() || peek().t !== 'op' || peek().v !== ')') throw new Error('Missing ")" after call to ' + name);
            next();
            return callFn(name, args);
          }
          if (Object.prototype.hasOwnProperty.call(env, name)) return env[name];
          throw new Error('Undefined variable "' + name + '"');
        }
        throw new Error('Unexpected token "' + tk.v + '"');
      };

      const res = parseTernary();
      if (pos < toks.length) throw new Error('Unexpected trailing token "' + toks[pos].v + '"');
      return res;
    }

    function callFn(name, args) {
      tick();
      if (name === 'Int') {
        if (typeof args[0] === 'bigint') return args[0];
        if (typeof args[0] === 'string') return BigInt(args[0]);
        return BigInt(args[0]);
      }
      if (name === 'str') return String(args[0]);
      if (name === 'abs') return biAbs(BigInt(args[0]));
      if (name === 'isqrt') return biIsqrt(BigInt(args[0]));
      if (name === 'gcd') return biGcd(BigInt(args[0]), BigInt(args[1]));
      if (name === 'is_prime') return biIsPrime(BigInt(args[0]));
      const def = fns.get(name);
      if (!def) throw new Error('Unknown function "' + name + '"');
      if (def.kind === 'expr') {
        const subEnv = {};
        def.params.forEach((p, i) => { subEnv[p] = args[i]; });
        return evalExprStr(def.body, subEnv);
      }
      if (def.kind === 'block') {
        const subEnv = {};
        def.params.forEach((p, i) => { subEnv[p] = args[i]; });
        const out = execBlock(def.body, subEnv, []);
        return out.returned ? out.value : null;
      }
      throw new Error('Unsupported function kind');
    }

    function findMatchingBrace(src, openIdx) {
      let d = 0;
      for (let i = openIdx; i < src.length; i++) {
        const c = src[i];
        if (c === '"') {
          i++;
          while (i < src.length && src[i] !== '"') { if (src[i] === '\\') i++; i++; }
          continue;
        }
        if (c === '/' && src[i + 1] === '/') {
          while (i < src.length && src[i] !== '\n') i++;
          continue;
        }
        if (c === '{') d++;
        else if (c === '}') { d--; if (d === 0) return i; }
      }
      throw new Error('Unmatched "{"');
    }

    function execBlock(src, env, prints) {
      let i = 0;
      const skipWs = () => {
        while (i < src.length) {
          if (/\s/.test(src[i])) { i++; continue; }
          if (src[i] === '/' && src[i + 1] === '/') { while (i < src.length && src[i] !== '\n') i++; continue; }
          break;
        }
      };
      const readUntil = (chSet) => {
        const start = i;
        let p = 0, b = 0;
        while (i < src.length) {
          const c = src[i];
          if (c === '"') { i++; while (i < src.length && src[i] !== '"') { if (src[i] === '\\') i++; i++; } i++; continue; }
          if (c === '(') p++; else if (c === ')') p--;
          else if (c === '[') b++; else if (c === ']') b--;
          else if (p === 0 && b === 0 && chSet.includes(c)) break;
          i++;
        }
        return src.slice(start, i);
      };

      while (i < src.length) {
        skipWs();
        if (i >= src.length) break;
        tick();
        const rest = src.slice(i);
        if (/^let\s+/.test(rest)) {
          const stmt = readUntil(';').trim();
          if (src[i] === ';') i++;
          const m = stmt.match(/^let\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)(?:\s*:\s*[^=]+)?\s*=\s*([\s\S]+)$/);
          if (!m) throw new Error('Invalid let statement: ' + stmt);
          env[m[1]] = evalExprStr(m[2].trim(), env);
          continue;
        }
        if (/^return(?:\s|;)/.test(rest)) {
          const stmt = readUntil(';').trim();
          if (src[i] === ';') i++;
          const valSrc = stmt.slice(6).trim();
          return { returned: true, value: valSrc ? evalExprStr(valSrc, env) : null };
        }
        if (/^while(?:\s|\()/.test(rest)) {
          i += 5;
          const cond = readUntil('{').trim();
          if (src[i] !== '{') throw new Error('Expected "{" after while condition');
          const close = findMatchingBrace(src, i);
          const body = src.slice(i + 1, close);
          i = close + 1;
          while (evalExprStr(cond, env)) {
            tick();
            const r = execBlock(body, env, prints);
            if (r.returned) return r;
          }
          continue;
        }
        if (/^if(?:\s|\()/.test(rest)) {
          i += 2;
          const cond = readUntil('{').trim();
          if (src[i] !== '{') throw new Error('Expected "{" after if condition');
          const close1 = findMatchingBrace(src, i);
          const body1 = src.slice(i + 1, close1);
          i = close1 + 1;
          let body2 = null;
          skipWs();
          if (/^else\b/.test(src.slice(i))) {
            i += 4;
            skipWs();
            if (src[i] === '{') {
              const close2 = findMatchingBrace(src, i);
              body2 = src.slice(i + 1, close2);
              i = close2 + 1;
            } else {
              throw new Error('Expected "{" after else (nested "else if" can be wrapped in "{ if ... }")');
            }
          }
          const r = evalExprStr(cond, env) ? execBlock(body1, env, prints) : (body2 ? execBlock(body2, env, prints) : { returned: false });
          if (r.returned) return r;
          continue;
        }
        const stmt = readUntil(';').trim();
        if (src[i] === ';') i++;
        if (!stmt) continue;
        const assign = stmt.match(/^([A-Za-z_][A-Za-z0-9_]*)\s*=(?!=)\s*([\s\S]+)$/);
        if (assign) {
          env[assign[1]] = evalExprStr(assign[2].trim(), env);
          continue;
        }
        const pr = stmt.match(/^println\s*\(([\s\S]+)\)$/);
        if (pr) {
          prints.push(String(evalExprStr(pr[1].trim(), env)));
          continue;
        }
        evalExprStr(stmt, env);
      }
      return { returned: false, value: null };
    }

    return { evalExprStr, execBlock };
  }

  function runSandbox(code, mode) {
    const out = [];
    const budget = { steps: 0 };
    const fns = new Map();
    const t0 = performance.now();

    if (mode === 'mspec') {
      const decls = (code.match(/^\s*(sort|term|def|axiom|theorem)\b.*$/gm) || []);
      out.push({ kind: 'info', text: 'Specification mode (.mspec): ' + decls.length + ' declaration(s) parsed.' });
      out.push({ kind: 'line', text: 'To compute alpha-normalized SHA-256 hashes and compile proofs, run `math hash <file.mspec> --json` locally.' });
      return { items: out, ms: (performance.now() - t0).toFixed(1) };
    }

    if (mode === 'mnb') {
      const ev = createEvaluator(fns, budget);
      const lines = code.split(/\r?\n/);
      let i = 0;
      while (i < lines.length) {
        const line = lines[i].trim();
        i++;
        if (!line || line.startsWith('//') || line.startsWith('notebook ') || line.startsWith('use ')) continue;
        const dm = line.match(/^define\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)\s*=\s*(.+)$/);
        if (dm) {
          const params = dm[2].split(',').map(s => s.trim()).filter(Boolean);
          fns.set(dm[1], { kind: 'expr', params, body: dm[3].trim() });
          out.push({ kind: 'line', text: 'defined ' + dm[1] + '(' + params.join(', ') + ')' });
          continue;
        }
        const cm = line.match(/^compute\s+(.+)$/);
        if (cm) {
          const val = ev.evalExprStr(cm[1].trim(), {});
          out.push({ kind: 'line', text: 'compute ' + cm[1].trim() + '  =>  ' + String(val) });
          continue;
        }
        const tm = line.match(/^test\s+for\s+([A-Za-z_][A-Za-z0-9_]*)\s+in\s+([^:.]+)\.\.([^:]+):\s*(.+)$/);
        if (tm) {
          const [, vn, loS, hiS, condS] = tm;
          const lo = ev.evalExprStr(loS.trim(), {});
          const hi = ev.evalExprStr(hiS.trim(), {});
          let checked = 0;
          let failedAt = null;
          for (let x = lo; x <= hi; x++) {
            if (++budget.steps > 250000) throw new Error('Sandbox step limit (250,000) exceeded');
            checked++;
            if (!ev.evalExprStr(condS.trim(), { [vn]: x })) { failedAt = x; break; }
          }
          if (failedAt !== null) {
            out.push({ kind: 'ce', text: 'COUNTEREXAMPLE at ' + vn + ' = ' + failedAt + ' (after ' + checked + ' check(s)): ' + condS.trim() });
          } else {
            out.push({ kind: 'emp', text: 'EMPIRICAL PASS (' + checked + '/' + checked + ' on ' + lo + '..' + hi + ') - NOT A FORMAL PROOF' });
          }
          continue;
        }
        const pm = line.match(/^prove\s+([A-Za-z_][A-Za-z0-9_]*).*:\s*$/);
        if (pm) {
          const steps = [];
          while (i < lines.length && /^\s+=/.test(lines[i])) {
            steps.push(lines[i].trim());
            i++;
          }
          out.push({
            kind: 'info',
            text: 'Formal proof block "' + pm[1] + '" (' + steps.length + ' step(s)) queued. Run `math notebook check <file.mnb>` locally to emit a dual-verified C11+Rust+WASM .mpb certificate.',
          });
          continue;
        }
      }
      return { items: out, ms: (performance.now() - t0).toFixed(1) };
    }

    // .math subset: extract pure fn / fn blocks and execute main()
    const fnRe = /(?:pure\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)(?:\s*->\s*[^\{]+)?\s*\{/g;
    let fm;
    while ((fm = fnRe.exec(code)) !== null) {
      const name = fm[1];
      const params = fm[2].split(',').map(s => s.trim().split(':')[0].trim()).filter(Boolean);
      const openIdx = fm.index + fm[0].length - 1;
      let d = 0, closeIdx = -1;
      for (let k = openIdx; k < code.length; k++) {
        if (code[k] === '{') d++;
        else if (code[k] === '}') { d--; if (d === 0) { closeIdx = k; break; } }
      }
      if (closeIdx < 0) throw new Error('Unclosed function body for ' + name);
      fns.set(name, { kind: 'block', params, body: code.slice(openIdx + 1, closeIdx) });
    }
    if (!fns.has('main')) {
      out.push({ kind: 'info', text: 'Parsed ' + fns.size + ' function(s). Add `fn main() { println(...); }` to run output in the browser sandbox.' });
      return { items: out, ms: (performance.now() - t0).toFixed(1) };
    }
    const prints = [];
    const ev = createEvaluator(fns, budget);
    ev.execBlock(fns.get('main').body, {}, prints);
    if (prints.length === 0) out.push({ kind: 'line', text: '(main finished with no stdout)' });
    else for (const l of prints) out.push({ kind: 'line', text: l });
    out.push({ kind: 'info', text: 'Executed in browser BigInt sandbox (' + budget.steps.toLocaleString() + ' ops). Not a formal .mpb proof.' });
    return { items: out, ms: (performance.now() - t0).toFixed(1) };
  }

  function buildCliInstructions(name, mode) {
    if (mode === 'mnb') {
      return [
        '# Run empirical tests + compute cells:',
        'math notebook run ' + name,
        '',
        '# Compile & dual-verify formal prove blocks (C11 + Rust):',
        'math notebook check ' + name,
        '',
        '# Export standalone .mspb + .mpb Proof Bundle:',
        'math notebook bundle ' + name + ' -o ./bundle_out',
        'math verify-bundle ./bundle_out',
      ].join('\n');
    }
    if (mode === 'mspec') {
      return [
        '# Compute canonical SHA-256 hashes (strips @latex/@kbd):',
        'math hash ' + name + ' --json',
        '',
        '# Export textbook MathML Core / LaTeX:',
        'math export ' + name + ' --mathml > spec.html',
        'math export ' + name + ' --latex > spec.tex',
      ].join('\n');
    }
    return [
      '# Run on built-in bytecode VM (mathvm):',
      'math run ' + name,
      '',
      '# Compile to native C11 binary:',
      'math build ' + name + ' -o out.exe',
      '',
      '# Verify formal proof blocks against matching .mspec:',
      'math check ' + name + ' --spec my_spec.mspec',
    ].join('\n');
  }

  /* ==================== TEXTBOOK MATH RENDERER & LATEX HELPERS ==================== */
  function readBalancedGroup(s, idx) {
    if (idx >= s.length || s[idx] !== '{') return null;
    let depth = 0;
    for (let i = idx; i < s.length; i++) {
      if (s[i] === '{') depth++;
      else if (s[i] === '}') {
        depth--;
        if (depth === 0) return { inner: s.slice(idx + 1, i), next: i + 1 };
      }
    }
    return null;
  }

  function latexToMathLang(src) {
    let s = String(src || '');
    s = s.replace(/\$\$|\$/g, '');
    s = s.replace(/\\left\s*/g, '').replace(/\\right\s*/g, '');
    // Convert \frac{A}{B} (handles nested braces)
    let guard = 0;
    while (s.includes('\\frac') && guard++ < 40) {
      const p = s.indexOf('\\frac');
      let j = p + 5;
      while (j < s.length && /\s/.test(s[j])) j++;
      const num = readBalancedGroup(s, j);
      if (!num) break;
      let k = num.next;
      while (k < s.length && /\s/.test(s[k])) k++;
      const den = readBalancedGroup(s, k);
      if (!den) break;
      s = s.slice(0, p) + '(' + num.inner.trim() + ') / (' + den.inner.trim() + ')' + s.slice(den.next);
    }
    // Convert ^{exp} -> ^(exp) or ^exp for single token
    s = s.replace(/\^\{([^{}]+)\}/g, (_, ex) => (/^[A-Za-z0-9]+$/.test(ex.trim()) ? '^' + ex.trim() : '^(' + ex.trim() + ')'));
    s = s.replace(/\\forall\b/g, 'forall ')
      .replace(/\\exists\b/g, 'exists ')
      .replace(/\\vdash\b/g, ' |- ')
      .replace(/\\(iff|leftrightarrow)\b/g, ' <-> ')
      .replace(/\\(implies|rightarrow|to)\b/g, ' -> ')
      .replace(/\\(cdot|times)\b/g, ' * ')
      .replace(/\\(leq|le)\b/g, ' <= ')
      .replace(/\\(geq|ge)\b/g, ' >= ')
      .replace(/\\(neq|ne)\b/g, ' != ')
      .replace(/\\equiv\b/g, ' = ')
      .replace(/\\lnot\b|\\neg\b/g, 'neg ')
      .replace(/\\land\b/g, ' /\\ ')
      .replace(/\\lor\b/g, ' \\/ ')
      .replace(/[ \t]{2,}/g, ' ');
    return s;
  }

  function mathLangToLatex(src) {
    const lines = String(src || '').split(/\r?\n/);
    const out = [];
    for (const raw of lines) {
      let l = raw.trim();
      if (!l || l.startsWith('notebook ') || l.startsWith('use ')) continue;
      if (l.startsWith('//')) {
        out.push('% ' + l.slice(2).trim());
        continue;
      }
      l = l.replace(/^(define|compute|prove)\s+/, '');
      l = l.replace(/\bforall\b/g, '\\forall ')
        .replace(/\bexists\b/g, '\\exists ')
        .replace(/\|-/g, '\\vdash ')
        .replace(/<->/g, '\\leftrightarrow ')
        .replace(/==>|->/g, '\\to ')
        .replace(/<=/g, '\\le ')
        .replace(/>=/g, '\\ge ')
        .replace(/!=/g, '\\neq ')
        .replace(/==/g, '=')
        .replace(/\(([^()]+)\)\s*\/\s*\(([^()]+)\)/g, '\\frac{$1}{$2}')
        .replace(/\^(\([^()]+\)|[A-Za-z0-9]+)/g, (_, e) => '^{' + e.replace(/^\(|\)$/g, '') + '}')
        .replace(/\*/g, ' \\cdot ')
        .replace(/\b(is_prime|isqrt|gcd|prime_count|gnomon|pronic)\b/g, m => '\\mathrm{' + m.replace(/_/g, '\\_') + '}');
      out.push(l);
    }
    if (out.length === 0) return '';
    if (out.length === 1) return '\\[ ' + out[0] + ' \\]';
    return '\\begin{align*}\n' + out.map(x => '  ' + x + ' \\\\').join('\n') + '\n\\end{align*}';
  }

  function renderMathInline(text, target) {
    const symText = text
      .replace(/\bforall\b/g, '\u2200')
      .replace(/\bexists\b/g, '\u2203')
      .replace(/\|-/g, '\u22A2')
      .replace(/<->/g, '\u2194')
      .replace(/==>|->/g, '\u2192')
      .replace(/<=/g, '\u2264')
      .replace(/>=/g, '\u2265')
      .replace(/!=/g, '\u2260')
      .replace(/==/g, '=')
      .replace(/\s*\*\s*/g, ' \u00B7 ');

    // Tokenize superscripts ^(...) or ^word and known functions
    const re = /(\^\([^()]+\)|\^[A-Za-z0-9]+|\b(?:is_prime|isqrt|gcd|prime_count|gnomon|pronic|pow2)\b|[\u2200\u2203\u22A2\u2194\u2192\u2264\u2265\u2260])/g;
    let last = 0;
    let m;
    while ((m = re.exec(symText)) !== null) {
      if (m.index > last) target.appendChild(document.createTextNode(symText.slice(last, m.index)));
      const tok = m[0];
      if (tok.startsWith('^')) {
        const sup = document.createElement('sup');
        sup.className = 'math-sup';
        const inner = tok.slice(1).replace(/^\(|\)$/g, '');
        renderMathInline(inner, sup);
        target.appendChild(sup);
      } else if (/^(is_prime|isqrt|gcd|prime_count|gnomon|pronic|pow2)$/.test(tok)) {
        const fn = document.createElement('span');
        fn.className = 'math-fn';
        fn.textContent = tok;
        target.appendChild(fn);
      } else {
        const op = document.createElement('span');
        op.className = 'math-op';
        op.textContent = tok;
        target.appendChild(op);
      }
      last = m.index + tok.length;
    }
    if (last < symText.length) target.appendChild(document.createTextNode(symText.slice(last)));
  }

  function renderMathDom(text) {
    const frag = document.createDocumentFragment();
    // Split out simple parenthesized or atomic fractions: (A) / (B) or A / B
    const fracRe = /\(([^()]+)\)\s*\/\s*\(([^()]+)\)|([A-Za-z0-9_]+)\s*\/\s*([A-Za-z0-9_]+)/g;
    let last = 0;
    let m;
    while ((m = fracRe.exec(text)) !== null) {
      if (m.index > last) renderMathInline(text.slice(last, m.index), frag);
      const numStr = (m[1] !== undefined ? m[1] : m[3]).trim();
      const denStr = (m[2] !== undefined ? m[2] : m[4]).trim();
      const frac = document.createElement('span');
      frac.className = 'math-frac';
      const num = document.createElement('span');
      num.className = 'math-frac-num';
      renderMathInline(numStr, num);
      const den = document.createElement('span');
      den.className = 'math-frac-den';
      renderMathInline(denStr, den);
      frac.appendChild(num);
      frac.appendChild(den);
      frag.appendChild(frac);
      last = m.index + m[0].length;
    }
    if (last < text.length) renderMathInline(text.slice(last), frag);
    return frag;
  }

  /* ==================== WIRE UI ==================== */
  function initPlayground() {
    const editor = document.getElementById('pg-editor');
    const highlight = document.getElementById('pg-highlight');
    const gutter = document.getElementById('pg-gutter');
    const filenameEl = document.getElementById('pg-filename');
    const modeBadge = document.getElementById('pg-mode-badge');
    const cursorInfo = document.getElementById('pg-cursor-info');
    const sampleSel = document.getElementById('pg-sample');
    const btnRun = document.getElementById('pg-run');
    const btnProve = document.getElementById('pg-prove');
    const btnCheck = document.getElementById('pg-check');
    const btnCopy = document.getElementById('pg-copy');
    const btnDownload = document.getElementById('pg-download');
    const outBox = document.getElementById('pg-output');
    const nbBox = document.getElementById('pg-notebook');
    const diagBox = document.getElementById('pg-diagnostics');
    const cliCode = document.getElementById('pg-cli-cmd');
    const btnCopyCli = document.getElementById('pg-copy-cli');
    if (!editor) return;

    const outTabs = [
      { tab: document.getElementById('out-tab-nb'), panel: document.getElementById('out-panel-nb') },
      { tab: document.getElementById('out-tab-run'), panel: document.getElementById('out-panel-run') },
      { tab: document.getElementById('out-tab-lint'), panel: document.getElementById('out-panel-lint') },
      { tab: document.getElementById('out-tab-cli'), panel: document.getElementById('out-panel-cli') },
    ];
    function selectOutTab(idx) {
      outTabs.forEach((p, i) => {
        p.tab.setAttribute('aria-selected', i === idx ? 'true' : 'false');
        p.panel.hidden = i !== idx;
      });
    }
    outTabs.forEach((p, i) => {
      p.tab.addEventListener('click', () => selectOutTab(i));
      p.tab.addEventListener('keydown', (e) => {
        if (e.key === 'ArrowRight') { const n = (i + 1) % outTabs.length; selectOutTab(n); outTabs[n].tab.focus(); }
        if (e.key === 'ArrowLeft') { const n = (i + outTabs.length - 1) % outTabs.length; selectOutTab(n); outTabs[n].tab.focus(); }
      });
    });

    let currentName = PRESETS.gps_nb.name;
    let lastRunRes = null;
    let autoRunTimer = null;

    function syncEditor(skipNb) {
      const code = editor.value;
      const mode = detectMode(code, currentName);
      modeBadge.textContent = mode === 'mnb' ? '.mnb Notebook' : (mode === 'mspec' ? '.mspec Spec' : '.math Program');
      highlightInto(highlight, code);
      const count = code.split('\n').length;
      const nums = [];
      for (let i = 1; i <= count; i++) nums.push(String(i));
      gutter.textContent = nums.join('\n');
      cliCode.textContent = buildCliInstructions(currentName, mode);
      if (!skipNb) renderNotebookView(code, mode, lastRunRes);
    }

    function renderNotebookView(code, mode, runRes) {
      if (!nbBox) return;
      nbBox.textContent = '';
      const lines = code.split(/\r?\n/);
      const ansByPrefix = new Map();
      const testResults = [];
      const consoleLines = [];
      let evalCount = 0;
      if (runRes && Array.isArray(runRes.items)) {
        for (const it of runRes.items) {
          if (it.kind === 'emp' || it.kind === 'ce') testResults.push(it);
          else if (it.kind === 'line') {
            evalCount++;
            const arrow = it.text.indexOf(' => ');
            if (arrow !== -1) ansByPrefix.set(it.text.slice(0, arrow).trim(), it.text.slice(arrow + 4));
            else consoleLines.push(it.text);
          }
        }
      }
      if (runRes) {
        const msg = mode === 'mnb'
          ? 'Live Sandbox: ' + evalCount + ' computed, ' + testResults.length + ' empirical check(s) in ' + runRes.ms + ' ms'
          : (consoleLines.length ? 'Executed in ' + runRes.ms + ' ms' : 'Formal source parsed in ' + runRes.ms + ' ms (use local math check for WASM/C11 certificate)');
        const bar = mk('div', 'nb-status-bar' + (consoleLines.length || mode === 'mnb' ? '' : ' nb-status-info'), msg);
        nbBox.appendChild(bar);
      }

      if (mode === 'mnb') {
        let nbTitle = currentName;
        let nbUse = '';
        let testIdx = 0;
        let i = 0;
        const hdr = mk('div', 'nb-header', '');
        const titleEl = mk('div', 'nb-title', nbTitle);
        const useEl = mk('div', 'nb-use', '');
        hdr.appendChild(titleEl);
        hdr.appendChild(useEl);
        nbBox.appendChild(hdr);

        while (i < lines.length) {
          const raw = lines[i];
          const tr = raw.trim();
          i++;
          if (!tr) continue;
          if (tr.startsWith('notebook ')) {
            nbTitle = tr.slice(9).replace(/;$/, '').trim();
            titleEl.textContent = nbTitle.replace(/_/g, ' ');
            continue;
          }
          if (tr.startsWith('use ')) {
            nbUse = tr.slice(4).replace(/;$/, '').trim();
            useEl.textContent = 'domain: ' + nbUse;
            continue;
          }
          if (tr.startsWith('//')) {
            nbBox.appendChild(mk('p', 'nb-note', tr.slice(2).trim()));
            continue;
          }
          if (tr.startsWith('define ')) {
            const cell = mk('div', 'nb-cell nb-cell-def', '');
            cell.appendChild(mk('div', 'nb-cell-label', 'Definition'));
            const mEl = mk('div', 'nb-math math-typeset', '');
            mEl.appendChild(renderMathDom(tr.slice(7)));
            cell.appendChild(mEl);
            nbBox.appendChild(cell);
            continue;
          }
          if (tr.startsWith('compute ')) {
            const expr = tr.slice(8).trim();
            const cell = mk('div', 'nb-cell nb-cell-compute', '');
            cell.appendChild(mk('div', 'nb-cell-label', 'Evaluate'));
            const mEl = mk('div', 'nb-math math-typeset', '');
            mEl.appendChild(renderMathDom(expr));
            cell.appendChild(mEl);
            const key = 'compute ' + expr;
            if (ansByPrefix.has(key)) {
              cell.appendChild(mk('div', 'nb-ans', '= ' + ansByPrefix.get(key)));
            }
            nbBox.appendChild(cell);
            continue;
          }
          if (tr.startsWith('test ')) {
            const cell = mk('div', 'nb-cell nb-cell-test', '');
            cell.appendChild(mk('div', 'nb-cell-label', 'Empirical Check (Not Formal Proof)'));
            const mEl = mk('div', 'nb-math math-typeset', '');
            mEl.appendChild(renderMathDom(tr.slice(5)));
            cell.appendChild(mEl);
            if (testIdx < testResults.length) {
              const trItem = testResults[testIdx++];
              const ans = mk('div', 'nb-ans' + (trItem.kind === 'ce' ? ' nb-fail' : ''), trItem.text);
              cell.appendChild(ans);
            }
            nbBox.appendChild(cell);
            continue;
          }
          if (tr.startsWith('prove ')) {
            const cell = mk('div', 'nb-cell nb-cell-prove', '');
            cell.appendChild(mk('div', 'nb-cell-label', 'Formal Proof Step Chain'));
            const mEl = mk('div', 'nb-math math-typeset', '');
            mEl.appendChild(renderMathDom(tr.slice(6).replace(/:$/, '')));
            cell.appendChild(mEl);
            const ol = mk('ol', 'nb-steps math-typeset', '');
            while (i < lines.length && /^\s+=/.test(lines[i])) {
              const li = mk('li', '', '');
              li.appendChild(renderMathDom(lines[i].trim()));
              ol.appendChild(li);
              i++;
            }
            if (ol.children.length > 0) cell.appendChild(ol);
            nbBox.appendChild(cell);
            continue;
          }
        }
        return;
      }

      // .math or .mspec clean notebook projection
      const hdr = mk('div', 'nb-header', '');
      hdr.appendChild(mk('div', 'nb-title', currentName));
      hdr.appendChild(mk('div', 'nb-use', mode === 'mspec' ? 'Specification (.mspec)' : 'Program / Proof (.math)'));
      nbBox.appendChild(hdr);
      for (const raw of lines) {
        const tr = raw.trim();
        if (!tr) continue;
        if (tr.startsWith('//')) {
          nbBox.appendChild(mk('p', 'nb-note', tr.slice(2).trim()));
        } else if (tr.startsWith('theorem ') || tr.startsWith('axiom ') || tr.startsWith('proof ')) {
          const cell = mk('div', 'nb-cell nb-cell-prove', '');
          cell.appendChild(mk('div', 'nb-cell-label', tr.split(/\s+/)[0]));
          cell.appendChild(mk('div', 'nb-math', tr));
          nbBox.appendChild(cell);
        }
      }
      if (consoleLines.length > 0) {
        const cell = mk('div', 'nb-cell nb-cell-compute', '');
        cell.appendChild(mk('div', 'nb-cell-label', 'Computed Output'));
        cell.appendChild(mk('div', 'nb-ans', consoleLines.join('\n')));
        nbBox.appendChild(cell);
      }
    }

    function updateCursor() {
      const before = editor.value.slice(0, editor.selectionStart);
      const ls = before.split('\n');
      cursorInfo.textContent = 'Ln ' + ls.length + ', Col ' + (ls[ls.length - 1].length + 1);
    }

    function syncScroll() {
      highlight.scrollTop = editor.scrollTop;
      highlight.scrollLeft = editor.scrollLeft;
      gutter.scrollTop = editor.scrollTop;
    }

    function loadPreset(key) {
      const p = PRESETS[key] || PRESETS.gps_nb;
      currentName = p.name;
      filenameEl.textContent = p.name;
      editor.value = p.code;
      syncEditor();
      updateCursor();
      runLint();
    }

    function runLint() {
      const mode = detectMode(editor.value, currentName);
      const diags = lintSource(editor.value, mode);
      diagBox.textContent = '';
      for (const d of diags) {
        const div = mk('div', 'diag-item diag-' + d.sev, (d.line ? 'Line ' + d.line + ': ' : '') + d.msg);
        diagBox.appendChild(div);
      }
      return diags;
    }

    function execute(keepTab) {
      const mode = detectMode(editor.value, currentName);
      runLint();
      outBox.textContent = '';
      try {
        const res = runSandbox(editor.value, mode);
        lastRunRes = res;
        for (const it of res.items) {
          if (it.kind === 'emp') outBox.appendChild(mk('div', 'log-emp', it.text));
          else if (it.kind === 'ce') outBox.appendChild(mk('div', 'log-ce', it.text));
          else if (it.kind === 'info') outBox.appendChild(mk('div', 'log-info', it.text));
          else outBox.appendChild(mk('div', 'log-line', it.text));
        }
        outBox.appendChild(mk('div', 'muted small spacer-top', 'Completed in ' + res.ms + ' ms'));
        renderNotebookView(editor.value, mode, res);
        if (!keepTab) {
          const hasOnlyInfo = res.items.length > 0 && res.items.every(it => it.kind === 'info');
          if (mode !== 'mnb' && hasOnlyInfo) selectOutTab(1);
        }
      } catch (err) {
        lastRunRes = null;
        outBox.appendChild(mk('div', 'log-ce', 'Sandbox error: ' + (err && err.message ? err.message : String(err))));
        if (!keepTab) selectOutTab(1);
      }
    }

    function scheduleAutoRun() {
      clearTimeout(autoRunTimer);
      autoRunTimer = setTimeout(() => {
        if (detectMode(editor.value, currentName) === 'mnb') execute(true);
      }, 200);
    }

    editor.addEventListener('input', () => { syncEditor(); updateCursor(); scheduleAutoRun(); });
    editor.addEventListener('click', updateCursor);
    editor.addEventListener('keyup', updateCursor);
    editor.addEventListener('scroll', syncScroll);
    editor.addEventListener('keydown', (e) => {
      if ((e.ctrlKey || e.metaKey) && e.key === 'Enter') { e.preventDefault(); execute(); return; }
      if (e.key === 'Tab') {
        e.preventDefault();
        const s = editor.selectionStart, end = editor.selectionEnd;
        editor.value = editor.value.slice(0, s) + '  ' + editor.value.slice(end);
        editor.selectionStart = editor.selectionEnd = s + 2;
        syncEditor(); updateCursor();
      }
    });

    sampleSel.addEventListener('change', () => loadPreset(sampleSel.value));
    btnRun.addEventListener('click', () => execute(false));
    let coreSpecsCache = null;
    if (btnProve) {
      btnProve.addEventListener('click', async () => {
        outBox.textContent = '';
        selectOutTab(1);
        if (!window.MathLangWasm || !window.MathLangWasm.wasmReady) {
          outBox.appendChild(mk('div', 'log-ce', 'WASM kernel is still loading. Try again in a moment.'));
          return;
        }
        if (!window.MathLangProver) {
          outBox.appendChild(mk('div', 'log-ce', 'Browser prover module not loaded.'));
          return;
        }
        btnProve.disabled = true;
        try {
          if (!coreSpecsCache) {
            const res = await fetch('./specs_core.json', { cache: 'no-cache' });
            if (!res.ok) throw new Error('Could not load specs_core.json');
            coreSpecsCache = await res.json();
          }
          // Extract theorem goal `|- LHS = RHS;` or bare `LHS = RHS`
          const src = editor.value;
          let eqGoal = '';
          const thmM = src.match(/theorem\s+[^|]*\|-\s*([^;]+);/) || src.match(/proof\s+[^|]*\|-\s*([^:=]+):=/);
          if (thmM) eqGoal = thmM[1].trim();
          else {
            const eqLine = src.split(/\r?\n/).map(l => l.trim()).find(l => l && !l.startsWith('//') && l.includes('=') && !l.startsWith('define '));
            if (eqLine) eqGoal = eqLine.replace(/;$/, '').trim();
          }
          if (!eqGoal) throw new Error('Write an equation like "theorem my_thm |- 5040 + 1 = 71 * 71;" or "12345 * 67890 = 838102050".');

          const t0 = performance.now();
          const compiled = await window.MathLangProver.compileNatBinProof(eqGoal, coreSpecsCache.nat_bin);
          const compileMs = (performance.now() - t0).toFixed(1);
          const r = window.MathLangWasm.verifyBytes(compiled.specBytes, compiled.mpbBytes);

          const hdr = mk('div', 'receipt-head', '');
          hdr.appendChild(mk('span', 'badge ' + (r.verdict === 'ACCEPT' ? 'badge-accept' : 'badge-reject'),
            r.verdict === 'ACCEPT' ? 'WASM VERIFIED: ACCEPT' : 'WASM REJECT: ' + r.error_name));
          hdr.appendChild(mk('span', 'badge badge-trust-peano', 'CANONICAL PEANO'));
          outBox.appendChild(hdr);

          const summary = [
            'goal         : ' + eqGoal,
            'compile_time : ' + compileMs + ' ms (in-browser MPB1 DAG)',
            'wasm_verify  : ' + r.verdict + ' in ' + r.elapsed_ms + ' ms (gas=' + r.step_gas_used.toLocaleString() + ', bytes=' + r.byte_size.toLocaleString() + ' B)',
            'spec_hash    : ' + r.spec_hash,
            'theorem_hash : ' + r.theorem_hash,
            'proof_hash   : ' + r.proof_hash,
          ].join('\n');
          outBox.appendChild(mk('pre', 'receipt-mono', summary));

          const dlRow = mk('div', 'inspector-actions', '');
          const dlSpec = mk('button', 'btn btn-sm', 'Download .mspb');
          dlSpec.type = 'button';
          dlSpec.addEventListener('click', () => {
            const u = URL.createObjectURL(new Blob([compiled.specBytes], { type: 'application/octet-stream' }));
            const a = document.createElement('a'); a.href = u; a.download = 'browser_proof.mspb'; a.click(); URL.revokeObjectURL(u);
          });
          const dlMpb = mk('button', 'btn btn-sm', 'Download .mpb');
          dlMpb.type = 'button';
          dlMpb.addEventListener('click', () => {
            const u = URL.createObjectURL(new Blob([compiled.mpbBytes], { type: 'application/octet-stream' }));
            const a = document.createElement('a'); a.href = u; a.download = 'browser_proof.mpb'; a.click(); URL.revokeObjectURL(u);
          });
          dlRow.appendChild(dlSpec);
          dlRow.appendChild(dlMpb);
          outBox.appendChild(dlRow);
        } catch (err) {
          outBox.appendChild(mk('div', 'log-ce', 'Prover error: ' + (err && err.message ? err.message : String(err))));
        } finally {
          btnProve.disabled = false;
        }
      });
    }
    btnCheck.addEventListener('click', () => { runLint(); selectOutTab(1); });
    btnCopy.addEventListener('click', async () => {
      try {
        await navigator.clipboard.writeText(editor.value);
        btnCopy.textContent = 'Copied!';
        setTimeout(() => { btnCopy.textContent = 'Copy'; }, 1200);
      } catch {
        editor.select();
      }
    });
    const btnCopyLatex = document.getElementById('pg-copy-latex');
    if (btnCopyLatex) {
      btnCopyLatex.addEventListener('click', async () => {
        const tex = mathLangToLatex(editor.value);
        try {
          await navigator.clipboard.writeText(tex);
          btnCopyLatex.textContent = 'Copied LaTeX!';
          setTimeout(() => { btnCopyLatex.textContent = 'Copy LaTeX'; }, 1400);
        } catch {}
      });
    }
    const btnCleanLatex = document.getElementById('pg-clean-latex');
    if (btnCleanLatex) {
      btnCleanLatex.addEventListener('click', () => {
        editor.value = latexToMathLang(editor.value);
        syncEditor(); updateCursor(); scheduleAutoRun();
      });
    }
    editor.addEventListener('paste', (e) => {
      const pasted = e.clipboardData ? e.clipboardData.getData('text') : '';
      if (!pasted || !/\\(frac|forall|exists|cdot|times|to|rightarrow|iff|vdash|leq?|geq?|neq?)/.test(pasted)) return;
      e.preventDefault();
      const conv = latexToMathLang(pasted);
      const s = editor.selectionStart ?? editor.value.length;
      const end = editor.selectionEnd ?? editor.value.length;
      editor.value = editor.value.slice(0, s) + conv + editor.value.slice(end);
      editor.selectionStart = editor.selectionEnd = s + conv.length;
      syncEditor(); updateCursor(); scheduleAutoRun();
    });
    btnCopyCli.addEventListener('click', async () => {
      try {
        await navigator.clipboard.writeText(cliCode.textContent);
        btnCopyCli.textContent = 'Copied!';
        setTimeout(() => { btnCopyCli.textContent = 'Copy CLI Commands'; }, 1200);
      } catch {}
    });
    btnDownload.addEventListener('click', () => {
      const blob = new Blob([editor.value], { type: 'text/plain;charset=utf-8' });
      const url = URL.createObjectURL(blob);
      const a = document.createElement('a');
      a.href = url;
      a.download = currentName;
      a.click();
      URL.revokeObjectURL(url);
    });

    const CALC_TEMPLATES = {
      prime_test: {
        name: 'prime_explorer.mnb',
        code: [
          'notebook prime_explorer;',
          'use std.math.number_theory;',
          '',
          '// Check prime numbers and Mersenne candidates in exact BigInt',
          'compute is_prime(2^31 - 1)',
          'compute is_prime(1000003)',
          'compute gcd(48, 18)',
          'test for n in 0..39: is_prime(n^2 + n + 41)',
        ].join('\n') + '\n',
      },
      identity_proof: {
        name: 'identity_demo.mnb',
        code: [
          'notebook identity_demo;',
          'use std.gps.chamber;',
          '',
          'define gnomon(s) = 2 * s + 1',
          'compute gnomon(100)',
          'test for s in 1..25: s^2 + gnomon(s) == (s + 1)^2',
          '',
          'prove gnomon_check (s: Nat): s^2 + gnomon(s) = (s + 1)^2:',
          '  = s^2 + (2 * s + 1)',
          '  = (s + 1)^2',
        ].join('\n') + '\n',
      },
    };

    document.querySelectorAll('.sci-key[data-insert], .kbd-key[data-insert]').forEach((btn) => {
      btn.addEventListener('click', () => {
        const snip = btn.getAttribute('data-insert') || '';
        const s = editor.selectionStart ?? editor.value.length;
        const end = editor.selectionEnd ?? editor.value.length;
        editor.value = editor.value.slice(0, s) + snip + editor.value.slice(end);
        editor.focus();
        const caretOffset = snip.endsWith('()') ? snip.length - 1 : (snip.endsWith('(, )') ? snip.length - 3 : snip.length);
        editor.selectionStart = editor.selectionEnd = s + caretOffset;
        syncEditor(); updateCursor();
      });
    });

    document.querySelectorAll('.sci-key[data-template]').forEach((btn) => {
      btn.addEventListener('click', () => {
        const key = btn.getAttribute('data-template');
        const t = CALC_TEMPLATES[key];
        if (!t) return;
        currentName = t.name;
        filenameEl.textContent = t.name;
        editor.value = t.code;
        syncEditor(); updateCursor(); execute();
      });
    });

    loadPreset('gps_nb');
    execute(true);

    window.MathLangPlayground.loadSnippet = function (name, code) {
      currentName = name || 'snippet.math';
      filenameEl.textContent = currentName;
      editor.value = code || '';
      syncEditor(true);
      updateCursor();
      execute(true);
    };
  }

  window.MathLangPlayground = { init: initPlayground, loadSnippet: null, toLatex: mathLangToLatex };
})();
