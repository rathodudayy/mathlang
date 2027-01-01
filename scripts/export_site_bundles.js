'use strict';
/**
 * Builds static preloaded certificate bundles under site/bundles/ and site/index.json
 * for the zero-install GitHub Pages WASM verifier demo.
 * Zero absolute local paths are written into site/index.json.
 */
const fs = require('fs');
const os = require('os');
const path = require('path');
const crypto = require('crypto');
const { spawnSync } = require('child_process');
const { READABLE_PROOFS } = require('./readable_proofs');
const { enrichSpine } = require('../sentinel/readability_gate');

const ROOT = path.resolve(__dirname, '..');
const MATH = path.join(ROOT, 'compiler', 'build', process.platform === 'win32' ? 'math.exe' : 'math');
const WASM_SRC = path.join(ROOT, 'studio', 'wasm', 'libmathv.wasm');
const SITE = path.join(ROOT, 'site');
const BUNDLES = path.join(SITE, 'bundles');
const SPINES = path.join(SITE, 'spines');
const REVIEW_LOCK = path.join(ROOT, 'reviews.lock.json');

function run(args) {
  const r = spawnSync(MATH, args, { cwd: ROOT, encoding: 'utf8', maxBuffer: 64 * 1024 * 1024 });
  if (r.status !== 0) throw new Error(`math ${args.join(' ')} failed:\n${r.stdout}\n${r.stderr}`);
  return r.stdout;
}

function parseConcatJson(s) {
  const out = []; let i = 0;
  while (i < s.length) {
    while (i < s.length && /\s/.test(s[i])) i++;
    if (i >= s.length) break;
    let d = 0, j = i, q = false;
    for (; j < s.length; j++) {
      const c = s[j];
      if (q) { if (c === '\\') j++; else if (c === '"') q = false; }
      else { if (c === '"') q = true; else if (c === '{') d++; else if (c === '}') { d--; if (d === 0) { j++; break; } } }
    }
    out.push(JSON.parse(s.slice(i, j)));
    i = j;
  }
  return out;
}

function sha256(buf) {
  return crypto.createHash('sha256').update(buf).digest('hex');
}

const FRIENDLY_TITLES = {
  imp_self: 'Implication Reflexivity (p -> p)',
  imp_trans: 'Implication Transitivity',
  add_comm: 'Addition is Commutative (a + b = b + a)',
  mul_assoc: 'Multiplication is Associative',
  mul_add_left: 'Left Distributivity: a(b + c) = ab + ac',
  div_trans: 'Divisibility is Transitive',
  pronic_eq_sq_add: 'Pronic Identity: s(s + 1) = s^2 + s',
  gnomon_identity: 'Gnomon Advance: s^2 + (2s + 1) = (s + 1)^2',
  pronic_chamber_split: 'Pronic Chamber Split: s(s + 1) + (s + 1) = (s + 1)^2',
  double_chamber_span: 'Double Chamber Span',
  cm_left_id_not_comm: 'Left Identity != Commutative (Magma)',
  cm_comm_not_assoc: 'Commutative != Associative (Magma)',
  cm_idemp_not_comm: 'Idempotent != Commutative (Magma)',
  cm_assoc_not_comm: 'Associative != Commutative (Magma)',
  sophie_germain: 'Sophie Germain Identity: a^4 + 4b^4',
  brahmagupta_pos: 'Brahmagupta-Fibonacci Two-Square Identity',
  euclid_pythagorean: 'Euclid Pythagorean Triple Formula',
  lagrange_3sq_id: 'Three-Square Polynomial Identity',
  det_row3_cofactor: '3x3 Determinant Row-3 Cofactor Expansion',
  m31_ts: 'Jacobian Minor M31 Factored in (t, u, s)',
  neg_j32_m32_ts: 'Jacobian Term -J32 * M32 in (t, u, s)',
  j33_m33_ts: 'Jacobian Term J33 * M33 in (t, u, s)',
  collapse_ts: '2-Variable (t, s) Polynomial Collapse = -2',
  jacobian_det_eq_neg2: 'Jacobian Conjecture Counterexample: det J(F) = -2',
  eval_p1_f1: 'Collision Point p1 = (0, 0, -h^2): F1',
  eval_p1_f2: 'Collision Point p1 = (0, 0, -h^2): F2',
  eval_p1_f3: 'Collision Point p1 = (0, 0, -h^2): F3',
  collision_p2_f1: '3-to-1 Collision at p2 = (1, -3h, 13h): F1',
  collision_p2_f2: '3-to-1 Collision at p2 = (1, -3h, 13h): F2',
  collision_p2_f3: '3-to-1 Collision at p2 = (1, -3h, 13h): F3',
  collision_p3_f1: '3-to-1 Collision at p3 = (-1, 3h, 13h): F1',
  collision_p3_f2: '3-to-1 Collision at p3 = (-1, 3h, 13h): F2',
  collision_p3_f3: '3-to-1 Collision at p3 = (-1, 3h, 13h): F3',
  brocard_sol_4: 'Brocard-Ramanujan n = 4 (4! + 1 = 5^2)',
  brocard_sol_5: 'Brocard-Ramanujan n = 5 (5! + 1 = 11^2)',
  fact_7_eq: 'Base-10 Factorization of 7! = 5040',
  ten_50_plus_4: 'Base-10 Cross-Term Split for 504',
  ten_7_plus_1: 'Base-10 Identity 10*7 + 1 = 71',
  brocard_sol_7: 'Brocard-Ramanujan n = 7 (7! + 1 = 71^2)',
  brocard_excl_6_mod7: 'Exclusion n = 6: 6! + 1 = 7 * 103',
  brocard_mod_n2_p7: 'Modular Witness: 2! + 1 + 2^2 = 7 * 1',
  brocard_mod_n8_p11: 'Modular Exclusion n = 8 (mod 11)',
  brocard_mod_n9_p11: 'Modular Exclusion n = 9 (mod 11)',
  brocard_mod_n10_p19: 'Modular Exclusion n = 10 (mod 19)',
  brocard_mod_n15_p43: 'Modular Exclusion n = 15 (mod 43)',
  z4_sq_rem_3: 'Squares Mod 4: (4k + 3)^2 = 1 (mod 4)',
  z7_neg1_nsq_3: '-1 Is Not a Square Mod 7 (Class 3)',
  z11_neg1_nsq_4: '-1 Is Not a Square Mod 11 (Class 4)',
  z19_neg1_nsq_3: '-1 Is Not a Square Mod 19 (Class 3)',
  cantor_base_zero: 'Cantor Pairing Base: D(0, 0) = 0',
  cantor_even_ex_even: 'Cantor Even Diagonal Witness',
  cantor_diag_wrap: 'Cantor Diagonal Wrap: D(y + 1, 0) = D(0, y) + 2',
  tag_mem_ne_zero: 'Membership Tag Separation (tag_mem != 0)',
  imp_base_zero: 'Implication Tag Base: tag_imp(0, 0) = 3',
  zf_imp_self: 'Hilbert Identity (p -> p) in zf_157',
  bin_ramanujan_7: '7! + 1 = 71^2 in Canonical Binary Peano',
  bin_big_mul: '838 Million Multiplication in Canonical Peano',
  ord_am_gm: 'AM-GM Inequality: 2ab <= a^2 + b^2',
  ord_cauchy_schwarz_2: 'Cauchy-Schwarz (2D): (ac + bd)^2 <= (a^2 + b^2)(c^2 + d^2)',
  ord_cyc_sq_3_doubled: 'Cyclic Inequality: 2(ab + bc + ca) <= 2(a^2 + b^2 + c^2)',
  ord_lin_combo_example: 'Linear Farkas Combination: x <= 2z - 5',
  f_rat_half_plus_third: 'Exact Rational Sum: 1/2 + 1/3 = 5/6',
  f_bound_inv_sq_plus_one: 'Bounded Rational: 1 / (x^2 + 1) <= 1',
  f_hm_le_am: 'Harmonic Mean <= Arithmetic Mean (a, b > 0)',
  f_cyc_sq_3: 'Cyclic Inequality over Ordered Field: ab + bc + ca <= a^2 + b^2 + c^2',
  gnomon_identity_spine: 'Gnomon Square Identity (Textbook Spine)',
  det2_shear_spine: '2x2 Determinant Shear Invariance (Textbook Spine)',
  brahmagupta_spine: 'Brahmagupta-Fibonacci Identity (Textbook Spine)',
  sophie_germain_spine: 'Sophie Germain Factorization (Textbook Spine)',
  opaque_lagrange_3sq: 'Lagrange 3-Square Identity (Opaque Anti-Slop Fixture)',
};

function friendlyTitle(nm) {
  if (FRIENDLY_TITLES[nm]) return FRIENDLY_TITLES[nm];
  return nm.replace(/_/g, ' ').replace(/\b\w/g, c => c.toUpperCase());
}

function extractProofSnippet(specSrc, mathSrc, nm) {
  const esc = nm.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
  const stmtM = specSrc.match(new RegExp(`^theorem\\s+${esc}\\b[^;]*;`, 'm'));
  const prfM = mathSrc.match(new RegExp(`^proof\\s+(?:[\\w.]+\\.)?${esc}\\b[\\s\\S]*?^\\};`, 'm'));
  const parts = [];
  if (stmtM) parts.push('// Statement (.mspec)\n' + stmtM[0].trim());
  if (prfM) parts.push('// Proof (.math)\n' + prfM[0].trim());
  return parts.join('\n\n');
}

function main() {
  fs.mkdirSync(path.join(SITE, 'wasm'), { recursive: true });
  fs.rmSync(BUNDLES, { recursive: true, force: true });
  fs.mkdirSync(BUNDLES, { recursive: true });
  fs.rmSync(SPINES, { recursive: true, force: true });
  fs.mkdirSync(SPINES, { recursive: true });

  const wasmBuf = fs.readFileSync(WASM_SRC);
  fs.writeFileSync(path.join(SITE, 'wasm', 'libmathv.wasm'), wasmBuf);

  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'ml-site-'));
  const store = path.join(tmp, 'store');
  const entries = [];

  try {
    // Check required std/ modules
    const stdMods = [
      { math: 'std/core/logic.math', spec: 'std/core/logic.mspec', domain: 'Core', pick: ['imp_self', 'imp_trans'] },
      { math: 'std/core/nat.math', spec: 'std/core/nat.mspec', domain: 'Peano', pick: ['add_comm', 'mul_assoc', 'mul_add_left'] },
      { math: 'std/core/nat_bin.math', spec: 'std/core/nat_bin.mspec', domain: 'Canonical Binary Peano', pick: [
        'mul_bit0_l', 'mul_bit0_r', 'mul_bit1_l', 'mul_bit1_bit1',
        'add_bit0_bit0', 'add_bit0_bit1', 'add_bit1_bit0', 'add_bit1_bit1',
        'succ_add_bit0_bit0', 'succ_add_bit0_bit1', 'succ_add_bit1_bit0', 'succ_add_bit1_bit1',
      ] },
      { math: 'std/math/number_theory.math', spec: 'std/math/number_theory.mspec', domain: 'Number Theory', pick: ['div_trans', 'pronic_eq_sq_add'] },
      { math: 'std/gps/chamber.math', spec: 'std/gps/chamber.mspec', domain: 'GPS', pick: ['gnomon_identity', 'pronic_chamber_split', 'double_chamber_span'] },
      { math: 'std/algebra/countermodels.math', spec: 'std/algebra/countermodels.mspec', domain: 'Countermodels', pick: ['cm_left_id_not_comm', 'cm_comm_not_assoc', 'cm_idemp_not_comm', 'cm_assoc_not_comm'] },
      { math: 'std/algebra/identities.math', spec: 'std/algebra/identities.mspec', domain: 'Ring Identities', pick: ['sophie_germain', 'brahmagupta_pos', 'euclid_pythagorean', 'lagrange_3sq_id'] },
      {
        math: 'std/algebra/ordered_ring.math',
        spec: 'std/algebra/ordered_ring.mspec',
        domain: 'Ordered Ring & Field',
        descriptions: {
          ord_am_gm: 'Linearly ordered commutative ring: 2ab <= a^2 + b^2 via SOS completing-the-square (ordered_ring;)',
          ord_cauchy_schwarz_2: '2D Cauchy-Schwarz inequality proved automatically via Lagrange SOS residual (ad - bc)^2 >= 0',
          ord_cyc_sq_3_doubled: 'Doubled cyclic inequality decomposed as (a - b)^2 + (b - c)^2 + (c - a)^2 >= 0',
          ord_lin_combo_example: 'Exact BigRat Farkas linear-arithmetic certificate (linarith;): x <= 2y + 1, y <= z - 3 |- x <= 2z - 5',
        },
        pick: ['ord_am_gm', 'ord_cauchy_schwarz_2', 'ord_cyc_sq_3_doubled', 'ord_lin_combo_example'],
      },
      {
        math: 'std/algebra/ordered_field.math',
        spec: 'std/algebra/ordered_field.mspec',
        domain: 'Ordered Ring & Field',
        descriptions: {
          f_rat_half_plus_third: 'Cleared-denominator rational arithmetic (field_simp;): 1/2 + 1/3 = 5/6',
          f_bound_inv_sq_plus_one: 'Automatic SOS denominator positivity (0 < x^2 + 1) + cleared denominator bound 1/(x^2 + 1) <= 1',
          f_hm_le_am: 'Harmonic mean <= arithmetic mean for positive a, b: 2/(1/a + 1/b) <= (a + b)/2 (field_simp;)',
          f_cyc_sq_3: 'Cyclic inequality scaled via inv(4) > 0 into exact sum of squares (ordered_ring;)',
        },
        pick: ['f_rat_half_plus_third', 'f_bound_inv_sq_plus_one', 'f_hm_le_am', 'f_cyc_sq_3'],
      },
      {
        math: 'examples/jacobian_2026.math',
        spec: 'examples/jacobian_2026.mspec',
        domain: 'Jacobian 2026',
        descriptions: {
          det_row3_cofactor: 'Jacobian 2026 DAG step 1: generic row-3 cofactor expansion for any 3x3 matrix',
          m31_ts: 'Jacobian 2026 DAG step 2: cofactor M31 factored in t = xy, u = 1+xy, s = x^2*z',
          neg_j32_m32_ts: 'Jacobian 2026 DAG step 3: -J32*M32 factored in t, u, s',
          j33_m33_ts: 'Jacobian 2026 DAG step 4: J33*M33 factored in t, u, s via entry lemmas',
          collapse_ts: 'Jacobian 2026 DAG step 5: 2-variable (t, s) collapse = -2 (16.5 MB raw -> 288 KB)',
          jacobian_det_eq_neg2: '2026 Jacobian Conjecture Counterexample (Alpoge-Fable, dim >= 3): det J(F) = -2',
          eval_p1_f1: 'Jacobian 2026 collision point p1 = (0, 0, -h^2): F1(p1) = -h^2',
          eval_p1_f2: 'Jacobian 2026 collision point p1 = (0, 0, -h^2): F2(p1) = 0',
          eval_p1_f3: 'Jacobian 2026 collision point p1 = (0, 0, -h^2): F3(p1) = 0',
          collision_p2_f1: '2026 Jacobian Conjecture 3-to-1 collision (2h = 1): F1(1, -3h, 13h) = -h^2',
          collision_p2_f2: '2026 Jacobian Conjecture 3-to-1 collision (2h = 1): F2(1, -3h, 13h) = 0',
          collision_p2_f3: '2026 Jacobian Conjecture 3-to-1 collision (2h = 1): F3(1, -3h, 13h) = 0',
          collision_p3_f1: '2026 Jacobian Conjecture 3-to-1 collision (2h = 1): F1(-1, 3h, 13h) = -h^2',
          collision_p3_f2: '2026 Jacobian Conjecture 3-to-1 collision (2h = 1): F2(-1, 3h, 13h) = 0',
          collision_p3_f3: '2026 Jacobian Conjecture 3-to-1 collision (2h = 1): F3(-1, 3h, 13h) = 0',
        },
        pick: [
          'det_row3_cofactor', 'm31_ts', 'neg_j32_m32_ts', 'j33_m33_ts', 'collapse_ts', 'jacobian_det_eq_neg2',
          'eval_p1_f1', 'eval_p1_f2', 'eval_p1_f3',
          'collision_p2_f1', 'collision_p2_f2', 'collision_p2_f3',
          'collision_p3_f1', 'collision_p3_f2', 'collision_p3_f3',
        ],
      },
      {
        math: 'examples/brocard_ramanujan_2026.math',
        spec: 'examples/brocard_ramanujan_2026.mspec',
        domain: 'Brocard-Ramanujan 2026',
        descriptions: {
          brocard_sol_4: 'Brocard-Ramanujan (arXiv:2612.26449): solution n=4 (4! + 1 = 5^2). Note: n >= 10^6 bound lives in Lean 4',
          brocard_sol_5: 'Brocard-Ramanujan (arXiv:2612.26449): solution n=5 (5! + 1 = 11^2)',
          fact_7_eq: 'Brocard-Ramanujan DAG step: 7! = 10*(10*50 + 4) (1.66 MB raw -> 33.8 KB)',
          ten_50_plus_4: 'Brocard-Ramanujan DAG step: 10*50 + 4 = 10*(7*7) + (7*1 + 1*7)',
          ten_7_plus_1: 'Brocard-Ramanujan DAG step: 10*7 + 1 = 71',
          brocard_sol_7: 'Brocard-Ramanujan (arXiv:2612.26449): solution n=7 (7! + 1 = 71^2, finite range only)',
          brocard_excl_6_mod7: 'Brocard-Ramanujan exclusion n=6: 6! + 1 = 7 * 103 (0 mod 7)',
          brocard_mod_n2_p7: 'Brocard-Ramanujan mod witness n=2: 2! + 1 + 2^2 = 7 * 1 (p=7 == 3 mod 4)',
          brocard_mod_n8_p11: 'Brocard-Ramanujan stepwise mod witness n=8: f8 + 1 + 4^2 = 11 * 3667 (via mf_p11_k8, mc_n8_p11, mod_close)',
          brocard_mod_n9_p11: 'Brocard-Ramanujan stepwise mod witness n=9: f9 + 1 + 3^2 = 11 * 32990 (via mf_p11_k9, mc_n9_p11, mod_close)',
          brocard_mod_n10_p19: 'Brocard-Ramanujan stepwise mod witness n=10: f10 + 1 + 3^2 = 19 * 190990 (via mf_p19_k10, mc_n10_p19, mod_close)',
          brocard_mod_n15_p43: 'Brocard-Ramanujan stepwise mod witness n=15: f15 + 1 + 1^2 = 43 * 30411031814 (via mf_p43_k15, mc_n15_p43, mod_close)',
          z4_sq_rem_3: 'Representative residue class (full mod-4 cover in examples/brocard_ramanujan_2026.math): (4k+3)^2 = 4*(...) + 1 (zero new axioms)',
          z7_neg1_nsq_3: 'Representative residue class (full mod-7 cover in examples/brocard_ramanujan_2026.math): (7k+3)^2 + 1 = 7*(...) + 3 (zero new axioms)',
          z11_neg1_nsq_4: 'Representative residue class (full mod-11 cover in examples/brocard_ramanujan_2026.math): (11k+4)^2 + 1 = 11*(...) + 6 (zero new axioms)',
          z19_neg1_nsq_3: 'Representative residue class (full mod-19 cover in examples/brocard_ramanujan_2026.math): (19k+3)^2 + 1 = 19*(...) + 10 (zero new axioms)',
        },
        pick: [
          'brocard_sol_4', 'brocard_sol_5', 'fact_7_eq', 'ten_50_plus_4', 'ten_7_plus_1', 'brocard_sol_7',
          'brocard_excl_6_mod7', 'brocard_mod_n2_p7', 'brocard_mod_n8_p11', 'brocard_mod_n9_p11',
          'brocard_mod_n10_p19', 'brocard_mod_n15_p43',
          'z4_sq_rem_3', 'z7_neg1_nsq_3',
          'z11_neg1_nsq_0', 'z11_neg1_nsq_1', 'z11_neg1_nsq_2', 'z11_neg1_nsq_3', 'z11_neg1_nsq_4', 'z11_neg1_nsq_5',
          'z19_neg1_nsq_3',
        ],
      },
      {
        math: 'examples/zf_157_core.math',
        spec: 'examples/zf_157_core.mspec',
        domain: 'zf_157 Core',
        descriptions: {
          cantor_base_zero: 'zf_157 core (google-deepmind/cryptids): D(0,0) = 0. Note: full 157-state TM & BB(157) live in Lean 4',
          cantor_even_ex_even: 'zf_157 core: existential evenness witness on even-sum diagonals via ex_intro (zero new axioms)',
          cantor_diag_wrap: 'zf_157 core: diagonal wrap D(y+1, 0) = D(0, y) + 2',
          tag_mem_ne_zero: 'zf_157 core: universal separation tag_mem(a, b) != 0 via Peano succ_ne_zero',
          imp_base_zero: 'zf_157 core: implication tag base equals 3 and is non-zero',
          zf_imp_self: 'zf_157 core: Hilbert p -> p (converges to exact std.core.logic.imp_self hash f8f31b4ca74a)',
        },
        pick: [
          'cantor_base_zero', 'cantor_even_ex_even', 'cantor_diag_wrap',
          'tag_mem_ne_zero', 'imp_base_zero', 'zf_imp_self',
        ],
      },
      {
        math: 'examples/nat_bin_stress.math',
        spec: 'examples/nat_bin_stress.mspec',
        domain: 'Canonical Binary Peano',
        descriptions: {
          bin_ramanujan_7: 'Canonical Binary Peano (zero new axioms): 7! + 1 = 71^2 (5040 + 1 = 71 * 71) via nat_bin;',
          bin_big_mul: 'Canonical Binary Peano (zero new axioms): 12345 * 67890 = 838102050 (~838M) via nat_bin;',
        },
        pick: ['bin_ramanujan_7', 'bin_big_mul'],
      },
      {
        math: 'examples/visual_proof_lemmas.math',
        spec: 'examples/visual_proof_lemmas.mspec',
        domain: 'Visual Proofs',
        descriptions: {
          det2_shear: '2x2 determinant invariance under shear: a(d + kb) - b(c + ka) = ad - bc over any commutative ring',
        },
        pick: ['det2_shear', 'z11_neg1_nsq_6', 'z11_neg1_nsq_7', 'z11_neg1_nsq_8', 'z11_neg1_nsq_9', 'z11_neg1_nsq_10'],
      },
      {
        math: 'examples/readable_spines.math',
        spec: 'examples/readable_spines.mspec',
        domain: 'Readable Spines',
        isolated: true,
        seed: { math: 'std/algebra/ring.math', spec: 'std/algebra/ring.mspec' },
        descriptions: {
          gnomon_identity_spine: 'Textbook-chunked gnomon square identity with @idea prose and named milestones (0 new axioms)',
          det2_shear_spine: 'Textbook-chunked 2x2 determinant shear invariance with explicit expansion and cancellation steps (0 new axioms)',
          brahmagupta_spine: 'Textbook-chunked Brahmagupta-Fibonacci identity exposing binomial expansions and cross-term cancellation (0 new axioms)',
          sophie_germain_spine: 'Textbook-chunked Sophie Germain factorization via completing the square and difference of squares (0 new axioms)',
        },
        pick: ['gnomon_identity_spine', 'det2_shear_spine', 'brahmagupta_spine', 'sophie_germain_spine'],
      },
      {
        math: 'examples/anti_slop_fixtures/opaque_lagrange.math',
        spec: 'examples/anti_slop_fixtures/opaque_lagrange.mspec',
        domain: 'Anti-Slop Fixture',
        isolated: true,
        seed: { math: 'std/algebra/ring.math', spec: 'std/algebra/ring.mspec' },
        descriptions: {
          opaque_lagrange_3sq: 'Intentionally monolithic unchunked ring; proof with zero @idea prose: passes WASM Layer 0 (ACCEPT) yet flagged OPAQUE by the Anti-Slop Readability Gate.',
        },
        pick: ['opaque_lagrange_3sq'],
      },
    ];

    // Seed std/algebra/ring.math into temp store for modules importing ring theorems
    run(['check', 'std/algebra/ring.math', '--spec', 'std/algebra/ring.mspec', '--store', store]);
    const reviewLock = fs.existsSync(REVIEW_LOCK)
      ? JSON.parse(fs.readFileSync(REVIEW_LOCK, 'utf8'))
      : { schema_version: 1, entries: {} };

    for (const mod of stdMods) {
      // Isolated store prevents content-addressed reuse of older unchunked proofs with identical theorem_hash
      const modStore = mod.isolated ? path.join(tmp, 'iso_' + mod.domain.toLowerCase().replace(/[^a-z0-9]+/g, '_')) : store;
      if (mod.isolated && mod.seed) {
        fs.rmSync(modStore, { recursive: true, force: true });
        run(['check', mod.seed.math, '--spec', mod.seed.spec, '--store', modStore]);
      }
      const txtOut = run(['check', mod.math, '--spec', mod.spec, '--store', modStore]);
      const rawMap = {};
      for (const ln of txtOut.split(/\r?\n/)) {
        const m = ln.match(/^ACCEPT\s+\S+\.(\S+)\s+.*bytes=(\d+)\s+\(raw=(\d+)/);
        if (m) rawMap[m[1]] = { bytes: Number(m[2]), raw_bytes: Number(m[3]) };
      }
      const hJ = JSON.parse(run(['hash', mod.spec, '--json']));
      const nameByH = {};
      for (const d of hJ.declarations) nameByH[d.hash] = d.name;
      const aliases = JSON.parse(fs.readFileSync(path.join(modStore, 'aliases.json'), 'utf8'));
      const specSrc = fs.readFileSync(path.join(ROOT, mod.spec), 'utf8');
      const mathSrc = fs.readFileSync(path.join(ROOT, mod.math), 'utf8');

      for (const nm of mod.pick) {
        const fq = Object.keys(aliases).find(k => k.endsWith('.' + nm) && nameByH[aliases[k]] === nm);
        if (!fq) continue;
        const th = aliases[fq];
        const rc = JSON.parse(fs.readFileSync(path.join(modStore, 'store', 'rcpt', th.slice(0, 2), th + '.json'), 'utf8'));
        const id = `${mod.domain.toLowerCase().replace(/\s+/g, '_')}_${nm}`;
        const sp = fs.readFileSync(path.join(modStore, 'store', 'spec', rc.spec_hash.slice(0, 2), rc.spec_hash + '.mspb'));
        const mp = fs.readFileSync(path.join(modStore, 'store', 'mpb', rc.proof_hash.slice(0, 2), rc.proof_hash + '.mpb'));
        fs.writeFileSync(path.join(BUNDLES, id + '.mspb'), sp);
        fs.writeFileSync(path.join(BUNDLES, id + '.mpb'), mp);
        const rm = rawMap[nm] || { bytes: rc.byte_size, raw_bytes: rc.byte_size };
        const snippet = extractProofSnippet(specSrc, mathSrc, nm);
        // Prefer compiled Proof Spine persisted by `math check` inside content-addressed store
        const storeSpinePath = path.join(modStore, 'store', 'spine', rc.proof_hash.slice(0, 2), rc.proof_hash + '.spine.json');
        let spineMeta = { review_state: 'MACHINE_PROVED_UNREAD' };
        if (fs.existsSync(storeSpinePath)) {
          const rawSp = JSON.parse(fs.readFileSync(storeSpinePath, 'utf8'));
          const re = reviewLock.entries && reviewLock.entries[rc.theorem_hash];
          const spObj = enrichSpine(rawSp, mod.math, re || null);
          if (spObj.review_state === 'HUMAN_REVIEWED' && re) {
            spObj.reviewer = re.reviewer || '';
            spObj.reviewed_at = re.reviewed_at || '';
            spObj.review_note = re.scope_note || re.note || '';
            spObj.self_audit = Boolean(re.self_audit);
          }
          fs.writeFileSync(path.join(SPINES, id + '.spine.json'), JSON.stringify(spObj, null, 2) + '\n');
          spineMeta = {
            spine_file: `spines/${id}.spine.json`,
            spine_hash: spObj.spine_hash,
            audit_grade: spObj.audit_grade,
            review_state: spObj.review_state || 'MACHINE_PROVED_UNREAD',
            readability_status: spObj.readability ? spObj.readability.status : (spObj.metrics ? spObj.metrics.readability_status : 'REVIEWABLE'),
            milestone_count: spObj.readability ? spObj.readability.chunk_count : (spObj.metrics ? spObj.metrics.milestone_count : 0),
            max_unmilestoned_bytes: spObj.metrics ? spObj.metrics.max_unmilestoned_bytes : 0,
            review_cone_reduction_pct: spObj.readability ? spObj.readability.review_cone_reduction_pct : 0,
          };
        }
        entries.push({
          id,
          name: nm,
          title: friendlyTitle(nm),
          ...(snippet ? { source_code: snippet } : {}),
          ...(mod.descriptions && mod.descriptions[nm] ? { description: mod.descriptions[nm] } : {}),
          ...(READABLE_PROOFS[nm] ? { readable: READABLE_PROOFS[nm] } : {}),
          module: mod.spec,
          domain: mod.domain,
          kind: 'formal',
          spec_file: `bundles/${id}.mspb`,
          proof_file: `bundles/${id}.mpb`,
          ...spineMeta,
          spec_hash: rc.spec_hash,
          theorem_hash: rc.theorem_hash,
          proof_hash: rc.proof_hash,
          direct_axioms: rc.axiom_hashes.length,
          transitive_axioms: rc.transitive_axiom_hashes.length,
          transitive_axiom_hashes: rc.transitive_axiom_hashes,
          step_gas_used: rc.step_gas_used,
          byte_size: rc.byte_size,
          raw_bytes: rm.raw_bytes,
          compression_pct: rm.raw_bytes > 0 ? Number((((rm.raw_bytes - rc.byte_size) / rm.raw_bytes) * 100).toFixed(1)) : 0,
        });
      }
    }

    // Notebooks (formal proof cells only, clearly labeled)
    for (const nbRel of ['examples/notebooks/gps_oppermann_exploration.mnb', 'examples/notebooks/algebra_identities.mnb', 'examples/notebooks/divisibility_scratchpad.mnb']) {
      const bOut = path.join(tmp, path.basename(nbRel, '.mnb'));
      const man = JSON.parse(run(['notebook', 'bundle', nbRel, '-o', bOut, '--store', store, '--json']));
      for (const t of man.theorems) {
        const rc = JSON.parse(fs.readFileSync(path.join(bOut, t.receipt_file), 'utf8'));
        const id = `nb_${t.name}`;
        fs.copyFileSync(path.join(bOut, t.spec_file), path.join(BUNDLES, id + '.mspb'));
        fs.copyFileSync(path.join(bOut, t.proof_file), path.join(BUNDLES, id + '.mpb'));
        const baseNm = t.name.replace(/_nb$/, '');
        entries.push({
          id,
          name: t.name,
          title: friendlyTitle(baseNm),
          ...(READABLE_PROOFS[baseNm] ? { readable: READABLE_PROOFS[baseNm] } : {}),
          module: nbRel,
          domain: 'Notebooks',
          kind: 'formal',
          spec_file: `bundles/${id}.mspb`,
          proof_file: `bundles/${id}.mpb`,
          spec_hash: rc.spec_hash,
          theorem_hash: rc.theorem_hash,
          proof_hash: rc.proof_hash,
          direct_axioms: rc.axiom_hashes.length,
          transitive_axioms: rc.transitive_axiom_hashes.length,
          transitive_axiom_hashes: rc.transitive_axiom_hashes,
          step_gas_used: rc.step_gas_used,
          byte_size: rc.byte_size,
          raw_bytes: rc.byte_size,
          compression_pct: 0,
        });
      }
    }

    // Metamath set.mm highlights (prop + predicate + ZFC)
    const mmManPath = path.join(ROOT, 'examples', 'imported_mm', 'out', 'manifest.json');
    if (fs.existsSync(mmManPath)) {
      const mmMan = JSON.parse(fs.readFileSync(mmManPath, 'utf8'));
      const picks = ['id', 'ax-1', 'equid', 'exexw', 'disjxiun'];
      for (const lb of picks) {
        const row = mmMan.theorems.find(x => x.label === lb);
        if (!row) continue;
        const id = `setmm_${row.file}`;
        fs.copyFileSync(path.join(ROOT, 'examples', 'imported_mm', 'out', 'bundles', row.file + '.mspb'), path.join(BUNDLES, id + '.mspb'));
        fs.copyFileSync(path.join(ROOT, 'examples', 'imported_mm', 'out', 'bundles', row.file + '.mpb'), path.join(BUNDLES, id + '.mpb'));
        const mmName = `set.mm:${lb}`;
        entries.push({
          id,
          name: mmName,
          title: `Metamath set.mm: ${lb}`,
          ...(READABLE_PROOFS[mmName] ? { readable: READABLE_PROOFS[mmName] } : {}),
          module: 'examples/imported_mm/set_mm_prefix.mm',
          domain: 'Metamath set.mm',
          kind: 'formal',
          spec_file: `bundles/${id}.mspb`,
          proof_file: `bundles/${id}.mpb`,
          spec_hash: row.spec_hash,
          theorem_hash: row.theorem_hash,
          proof_hash: row.proof_hash,
          direct_axioms: null,
          transitive_axioms: null,
          step_gas_used: row.gas,
          byte_size: row.bytes,
          raw_bytes: row.raw_bytes,
          compression_pct: row.raw_bytes > 0 ? Number((((row.raw_bytes - row.bytes) / row.raw_bytes) * 100).toFixed(1)) : 0,
        });
      }
    }

    // Export canonical nat_bin prefix spec for in-browser formal proof compilation (site/prover.js)
    const phDir = path.join(tmp, 'ph_spec');
    fs.mkdirSync(phDir, { recursive: true });
    const phSpec = path.join(phDir, 'ph.mspec');
    const phMath = path.join(phDir, 'ph.math');
    fs.writeFileSync(phSpec, 'spec browser_ph;\nimport "std/core/nat_bin.mspec";\ntheorem __ph__ |- 0 = 0;\n');
    fs.writeFileSync(phMath, 'import "' + phSpec.replace(/\\/g, '/') + '";\nproof browser_ph.__ph__ |- 0 = 0 := by { refl; };\n');
    const phOut = run(['check', phMath, '--spec', phSpec, '--store', store, '--json']);
    const phRc = JSON.parse(phOut);
    const phMspb = fs.readFileSync(path.join(store, 'store', 'spec', phRc.spec_hash.slice(0, 2), phRc.spec_hash + '.mspb'));
    const nbHash = JSON.parse(run(['hash', path.join(ROOT, 'std/core/nat_bin.mspec'), '--json']));
    const termIdx = {};
    const termHashes = {};
    const sortHashes = {};
    const stmtHashes = {};
    const stmtIdx = {};
    const axiomNames = [];
    let tCounter = 0;
    const axDecls = [];
    const thmDecls = [];
    for (const d of nbHash.declarations) {
      if (d.kind === 'SORT') sortHashes[d.name] = d.hash;
      else if (d.kind === 'TERM' || d.kind === 'DEF') { termIdx[d.name] = tCounter++; termHashes[d.name] = d.hash; }
      else if (d.kind === 'AXIOM') { stmtHashes[d.name] = d.hash; axDecls.push(d.name); axiomNames.push(d.name); }
      else if (d.kind === 'THEOREM') { stmtHashes[d.name] = d.hash; thmDecls.push(d.name); }
    }
    let sCounter = 0;
    for (const nm of axDecls) stmtIdx[nm] = sCounter++;
    for (const nm of thmDecls) stmtIdx[nm] = sCounter++;
    // __ph__ |- 0 = 0 is the final 12 bytes of phMspb: [0x06, 0x00, 0x00, 0x01, eq, 0x02, 0x01, zero, 0x00, 0x01, zero, 0x00]
    const tail = phMspb.slice(phMspb.length - 12);
    if (tail[0] !== 0x06 || tail[1] !== 0x00 || tail[2] !== 0x00 || tail[3] !== 0x01 || tail[4] !== termIdx.eq) {
      throw new Error('Unexpected MSP1 placeholder tail layout');
    }
    const prefixBody = phMspb.slice(12, phMspb.length - 12);
    fs.writeFileSync(path.join(SITE, 'specs_core.json'), JSON.stringify({
      nat_bin: {
        prefix_body_b64: prefixBody.toString('base64'),
        sort_hashes: sortHashes,
        term_idx: termIdx,
        term_hashes: termHashes,
        stmt_hashes: stmtHashes,
        stmt_idx: stmtIdx,
        axiom_names: axiomNames,
      },
    }));

    const index = {
      version: '0.4.0-dev',
      wasm_file: 'wasm/libmathv.wasm',
      wasm_bytes: wasmBuf.length,
      wasm_sha256: sha256(wasmBuf),
      opcodes: 17,
      summary: {
        std_theorems: 145,
        std_modules: 12,
        setmm_theorems: 5340,
        setmm_helpers: 61,
        setmm_closed_proofs: 5401,
        setmm_skipped: 0,
        countermodels: 5,
      },
      entries,
    };
    if (fs.existsSync(REVIEW_LOCK)) {
      fs.copyFileSync(REVIEW_LOCK, path.join(SITE, 'reviews.lock.json'));
    }
    fs.writeFileSync(path.join(SITE, 'index.json'), JSON.stringify(index, null, 2) + '\n');
    console.log(`Exported ${entries.length} preloaded bundles to site/index.json (wasm=${wasmBuf.length} B)`);
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

main();
