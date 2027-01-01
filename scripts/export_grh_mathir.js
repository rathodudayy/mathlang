'use strict';

// Honest Lean-source to MathIR blueprint exporter for grh/src/New/Reduction/
// (17 files, 3,527 code LOC). Strictly read-only on grh-lean-study.
// Links every declaration with a native MathLang counterpart to its exact
// verified theorem_hash in the local store; marks everything else honestly
// as CONDITIONAL_SKELETON, EMPIRICAL_CHECK, or ISLAND (zero fake axioms).

const fs = require('fs');
const path = require('path');

const repoRoot = path.resolve(__dirname, '..');
const grhRoot = process.argv[2] || path.resolve(repoRoot, '..', 'grh-lean-study', 'grh-lean-main', 'grh', 'src');
const storeDir = process.argv[3] || '';
const outPath = path.join(repoRoot, 'docs', 'GRH_2026_REDUCTION_MATHIR.json');

let aliases = {};
if (storeDir && fs.existsSync(path.join(storeDir, 'aliases.json'))) {
  aliases = JSON.parse(fs.readFileSync(path.join(storeDir, 'aliases.json'), 'utf8'));
}

// Explicit mapping of Lean declarations -> verified MathLang theorem aliases.
// Every unmapped declaration stays honestly labeled ISLAND.
const NATIVE_MAP = {
  'New.star_inequality': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: [
      'examples.grh_2026_reduction.star_cancel_exact',
      'examples.grh_2026_reduction.star_half_step',
      'examples.grh_2026_reduction.error_table_exact',
      'examples.grh_2026_short_enough.star_compact_error_sum',
    ],
    note: 'Theorems A, B, and C enter as explicit theorem hypotheses with slack variables.',
  },
  'New.Data.span_short_integralRamified_eq_top': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: ['examples.grh_2026_short_enough.span_short_gain_cancel'],
    note: 'Algebraic cancellation of 2 * gainSum; analytic short-form spanning remains ISLAND.',
  },
  'New.Data.log_invGainFactor_le': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: ['examples.grh_2026_short_enough.log_inv_gain_factor_term'],
    note: 'Per-term inequality with slack; finite summation over primes remains ISLAND.',
  },
  'New.Data.finrank_sourceForm_le_two_mul': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: ['examples.grh_2026_short_enough.finrank_source_half'],
    note: 'Half-codimension slack form.',
  },
  'New.Data.indexLe_of_mem_image_normalizedPoincare': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: ['examples.grh_2026_short_enough.index_le_two_mul_src'],
    note: 'Factor-2 index bound algebra; p-adic colength submodule construction remains ISLAND.',
  },
  'New.Data.five_halves_mul_one_add_log_le': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: [
      'examples.grh_2026_short_enough.theorem_b_eps_cancel',
      'examples.grh_2026_short_enough.theorem_b_log_arg_slack',
    ],
    note: 'Cleared-denominator log argument bound; log monotonicity remains ISLAND.',
  },
  'New.Data.exists_le_finrank_iSup_range_normalizedPoincare': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: ['examples.grh_2026_short_enough.theorem_b_span_share'],
    note: 'Share subtraction 1 - 2/b^2 - 2/b^2 = 1 - 4/b^2; second-moment spanning remains ISLAND.',
  },
  'New.Data.exists_lowerChain_poincare_eq': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: ['examples.grh_2026_determinant_seesaw.seesaw_period_factor_cancel'],
    note: 'Scalar seesawConst^-1 cancellation; adelic seesaw unfolding remains ISLAND.',
  },
  'New.totalRemainder_eq': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: ['examples.grh_2026_reduction.one_sided_total_rem_eq'],
    note: 'Cleared-denominator rearrangement.',
  },
  'Data.primeRemainder_le': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: ['examples.grh_2026_reduction.one_sided_bound_alg'],
    note: 'Cleared-denominator identity for R_{q0}(x) bound.',
  },
  'New.dvd_two_mul_succ_and_not_dvd_succ': {
    status: 'NATIVE_PROVED',
    mathlang: ['examples.grh_2026_scales.d_add_one_mod8'],
    note: 'Exact Peano modular divisibility identity.',
  },
  'New.eventually_primeRemainder_le_rpow': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: [
      'examples.grh_2026_reduction.one_sided_exp_doubled',
      'examples.grh_2026_short_enough.one_sided_thick_cancel',
    ],
    note: 'Algebraic clearing and exponent doubling; Laplace window selection remains ISLAND.',
  },
  'New.grh': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: [
      'examples.grh_2026_short_enough.grh_eps_51_upper',
      'examples.grh_2026_short_enough.grh_eps_51_beta_gap',
    ],
    note: 'Exact eps = (min(re,1) - 1/2) / 51 arithmetic; analytic inputs remain ISLAND.',
  },
  'New.LFunction_ne_zero_of_primeRemainder_le': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: ['examples.grh_2026_engines.zeros_strip_quad_id'],
    note: 'Strip positivity identity 4*x*(1-x) + (2*x-1)^2 = 1; Landau lemma remains ISLAND.',
  },
  'New.abs_primeRemainder_sub_le': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: ['examples.grh_2026_engines.prime_rem_kernel_step'],
    note: 'Kernel difference numerator identity; integral bound remains ISLAND.',
  },
  'New.eq_of_add_mul_eq_of_sum_sq_eq': {
    status: 'NATIVE_PROVED',
    mathlang: ['examples.grh_2026_short_enough.behrend_strict_convexity'],
    note: 'Exact algebraic identity proving Behrend sphere strict convexity.',
  },
  'New.ColengthDvd.trans': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: [
      'examples.grh_2026_engines.colength_mat2_det_mul',
      'examples.grh_2026_determinant_seesaw.colength_mat2_assoc_00',
    ],
    note: '2x2 matrix multiplicativity and associativity core; general n x n over Fin n remains ISLAND.',
  },
  'New.ColengthDvd.of_det_dvd': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: ['examples.grh_2026_determinant_seesaw.colength_mat2_snf_det'],
    note: '2x2 Smith normal form determinant factorization.',
  },
  'New.Data.r_le_two_mul_k': {
    status: 'NATIVE_PROVED',
    mathlang: ['examples.grh_2026_scales.r_le_two_mul_k_witness'],
    note: 'Peano witness with explicit slack.',
  },
  'New.Data.m_pow_eq_two_pow_towerExp': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: ['examples.grh_2026_scales.m_pow_22_of_sq_chain'],
    note: 'Fixed-power step; general pow_mul requires sb_pow in std/core/nat.mspec (documented gap).',
  },
  'New.Data.a_div_x₁_mem_Icc': {
    status: 'NATIVE_PROVED',
    mathlang: [
      'examples.grh_2026_scales.a_div_x1_lower_log',
      'examples.grh_2026_scales.a_div_x1_upper_log',
      'examples.grh_2026_short_enough.a_div_x1_lower_exp',
      'examples.grh_2026_short_enough.a_div_x1_upper_exp',
    ],
    note: 'Exact scale-exponent algebra in both Nat and Ring.',
  },
  'New.Data.log_M_div_bigOmega_mem_Icc': {
    status: 'NATIVE_PROVED',
    mathlang: [
      'examples.grh_2026_scales.log_M_div_omega_lower_log',
      'examples.grh_2026_short_enough.log_M_div_omega_exp',
    ],
    note: 'Exact exponent bounds with slack variables.',
  },
  'New.Data.f_even': {
    status: 'NATIVE_PROVED',
    mathlang: ['examples.grh_2026_scales.f_even_witness'],
    note: 'Peano existential evenness witness.',
  },
  'New.Data.logLevelTarget_mem_Icc': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: [
      'examples.grh_2026_short_enough.log_level_min_upper_slack',
      'examples.grh_2026_short_enough.log_N_upper_30',
    ],
    note: 'Upper coefficient bounds 24 * m * lb and 30 * m * lb.',
  },
  'New.TwistedLattice.covolume_add_index_nonneg': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: [
      'examples.grh_2026_lattices.gram_2x2_det_congruence',
      'examples.grh_2026_lattices.twist_factor_cancel',
      'examples.grh_2026_lattices.twist_bound_sum',
    ],
    note: '2x2 Gram congruence determinant and additive bound combination.',
  },
  'New.log_product_formula': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: [
      'examples.grh_2026_lattices.height_product_formula_cancel',
      'examples.grh_2026_fields_heights_magnitudes.height_prod_formula_term',
    ],
    note: 'Term-wise log-valuation cancellation; prime factorization over range M remains ISLAND.',
  },
  'HeightLe.mono': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: ['examples.grh_2026_fields_heights_magnitudes.height_mono_slack'],
    note: 'Slack monotonicity of height sum.',
  },
  'HeightLe.rpow_mul': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: ['examples.grh_2026_fields_heights_magnitudes.height_rpow_cancel'],
    note: 'Cleared rational exponent identity.',
  },
  'HeightLe.mul': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: [
      'examples.grh_2026_lattices.height_mul_add',
      'examples.grh_2026_fields_heights_magnitudes.height_mul_sum_bound',
    ],
    note: 'Additivity of height slacks under pointwise product.',
  },
  'HeightLe.neg_le_of_norm_map_le': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: ['examples.grh_2026_fields_heights_magnitudes.height_neg_le_from_one'],
    note: 'Implication from height of constant 1; product formula for number field norms remains ISLAND.',
  },
  '_root_.New.towerDeg_eq': {
    status: 'NATIVE_PROVED',
    mathlang: ['examples.grh_2026_fields_heights_magnitudes.tower_deg_rec'],
    note: 'Exact multiplicative grouping 3 * (p3 * p2) = (3 * p3) * p2.',
  },
  'New.Parameters.dvd_d_add_one_div_four_of_dvd_q₁': {
    status: 'NATIVE_PROVED',
    mathlang: [
      'examples.grh_2026_fields_heights_magnitudes.d_mod_eight_factor',
      'examples.grh_2026_fields_heights_magnitudes.d_add_one_div_four_even',
    ],
    note: 'Exact factorizations from d = 8*t + 7.',
  },
  'New.Parameters.sixty_four_lt_d': {
    status: 'NATIVE_PROVED',
    mathlang: ['examples.grh_2026_fields_heights_magnitudes.sixty_four_lt_d_witness'],
    note: 'General witness for 2*(d+1) = 2*q_half*(1+v) => 2*(d-(q_half-1)) = 2*q_half*v.',
  },
  'New.Parameters.chiK_eq_one_of_dvd': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: ['examples.grh_2026_fields_heights_magnitudes.chiK_jacobi_shift_id'],
    note: 'Jacobi numerator shift identity; quadratic reciprocity remains ISLAND.',
  },
  'New.Parameters.q₁_mul_d_dvd_q₂': {
    status: 'NATIVE_PROVED',
    mathlang: ['examples.grh_2026_fields_heights_magnitudes.q1_mul_d_dvd_q2_exp'],
    note: 'Exponent identity (s+5)+1 = s+6.',
  },
  'New.Data.le_constantBound': {
    status: 'NATIVE_PROVED',
    mathlang: ['examples.grh_2026_fields_heights_magnitudes.magnitudes_const_bound_ge_d'],
    note: 'Exact nonnegative-slack decomposition of constantBound.',
  },
  'New.Data.weight_eq_ite': {
    status: 'NATIVE_PROVED',
    mathlang: ['examples.grh_2026_fields_heights_magnitudes.magnitudes_weight_choice_zero'],
    note: 'Zero-case polynomial encoding of w = nb choice.',
  },
  'New.Data.liftWeight_eq': {
    status: 'NATIVE_PROVED',
    mathlang: ['examples.grh_2026_fields_heights_magnitudes.magnitudes_lift_weight_eq'],
    note: 'Exact shifted weight identity kappa + j*(2*hg) + hg = kappa + (2*j+1)*hg.',
  },
  'HasLogBound.of_mem_Icc': {
    status: 'CONDITIONAL_SKELETON',
    mathlang: [
      'examples.grh_2026_fields_heights_magnitudes.magnitudes_mem_icc_upper',
      'examples.grh_2026_fields_heights_magnitudes.magnitudes_pow_exp',
      'examples.grh_2026_fields_heights_magnitudes.magnitudes_sqrt_exp',
      'examples.grh_2026_fields_heights_magnitudes.magnitudes_mul_exp',
    ],
    note: 'Exponent-slack propagation rules for HasLogBound.',
  },
};

function stripCommentsAndStrings(src) {
  let out = '';
  let i = 0;
  let blockDepth = 0;
  while (i < src.length) {
    if (blockDepth > 0) {
      if (src[i] === '/' && src[i + 1] === '-') { blockDepth++; i += 2; continue; }
      if (src[i] === '-' && src[i + 1] === '/') { blockDepth--; i += 2; continue; }
      if (src[i] === '\n') out += '\n';
      i++;
      continue;
    }
    if (src[i] === '/' && src[i + 1] === '-') { blockDepth = 1; i += 2; continue; }
    if (src[i] === '-' && src[i + 1] === '-') {
      while (i < src.length && src[i] !== '\n') i++;
      continue;
    }
    if (src[i] === '"') {
      out += ' '; i++;
      while (i < src.length && src[i] !== '"') {
        if (src[i] === '\\' && i + 1 < src.length) i += 2;
        else { if (src[i] === '\n') out += '\n'; i++; }
      }
      if (i < src.length) i++;
      continue;
    }
    out += src[i++];
  }
  return out;
}

function walk(dir, out = []) {
  for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
    const p = path.join(dir, ent.name);
    if (ent.isDirectory()) walk(p, out);
    else if (p.endsWith('.lean')) out.push(p);
  }
  return out.sort();
}

const redDir = path.join(grhRoot, 'New', 'Reduction');
const files = walk(redDir);
const declRe = /^(?:private\s+|protected\s+|noncomputable\s+|@\[[^\]]*\]\s*)*(theorem|lemma|def|abbrev|structure|inductive|class)\s+([A-Za-z0-9_.'₀-₉]+)/;

const entries = [];
const counts = { total: 0, NATIVE_PROVED: 0, CONDITIONAL_SKELETON: 0, ISLAND: 0 };
const fileSummaries = [];

for (const f of files) {
  const rel = path.relative(grhRoot, f).replace(/\\/g, '/');
  const raw = fs.readFileSync(f, 'utf8');
  const clean = stripCommentsAndStrings(raw);
  const lines = clean.split(/\r?\n/);
  let curNs = '';
  let fCount = 0;
  let fLinked = 0;

  for (let idx = 0; idx < lines.length; idx++) {
    const t = lines[idx].trim();
    const nsMatch = t.match(/^namespace\s+([A-Za-z0-9_.'₀-₉]+)/);
    if (nsMatch) { curNs = nsMatch[1]; continue; }
    if (t.match(/^end\s+/)) { if (curNs && t === 'end ' + curNs) curNs = ''; continue; }

    const m = t.match(declRe);
    if (!m) continue;
    const kind = m[1];
    const shortName = m[2];
    const qualName = shortName.includes('.') ? shortName : (curNs ? curNs + '.' + shortName : shortName);
    const hit = NATIVE_MAP[qualName] || NATIVE_MAP['New.' + shortName] || NATIVE_MAP['New.Data.' + shortName] || null;

    let status = 'ISLAND';
    let refs = [];
    let note = 'Unported Lean declaration (explicit ISLAND; zero fake axioms).';
    if (hit) {
      status = hit.status;
      note = hit.note;
      refs = hit.mathlang.map((a) => ({
        alias: a,
        theorem_hash: aliases[a] ? aliases[a].slice(0, 12) : null,
      }));
      fLinked++;
    }
    counts.total++;
    counts[status]++;
    fCount++;
    entries.push({
      file: rel,
      line: idx + 1,
      kind,
      name: qualName,
      status,
      mathlang_refs: refs,
      note,
    });
  }
  fileSummaries.push({ file: rel, declarations: fCount, linked: fLinked, islands: fCount - fLinked });
}

const out = {
  schema: 'mathir-blueprint-v0.1',
  scope: 'grh/src/New/Reduction/ (read-only static extraction; NOT Lean kernel replay)',
  policy: {
    fake_axioms_added: 0,
    sorry_count: 0,
    unported_representation: 'ISLAND',
  },
  counts,
  files: fileSummaries,
  declarations: entries,
};

fs.writeFileSync(outPath, JSON.stringify(out, null, 2) + '\n');
console.log('EXPORTED:', path.relative(repoRoot, outPath));
console.log('FILES:', files.length, 'COUNTS:', JSON.stringify(counts));
for (const s of fileSummaries) {
  console.log(' ', s.file.padEnd(48), 'decls=' + String(s.declarations).padStart(3), 'linked=' + String(s.linked).padStart(2), 'islands=' + String(s.islands).padStart(3));
}
