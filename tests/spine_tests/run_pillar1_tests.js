'use strict';
/**
 * Pillar 1 Verification Suite:
 *  - @idea("...") prose annotations on specs, theorems, proofs, step, have, and calc steps
 *  - Strict SHA-256 hash invariance (editing @idea never alters spec/theorem/proof hash)
 *  - Deterministic mathlang-spine-v1 JSON emission and exact byte/milestone accounting
 *  - Anti-slop lint (REVIEWABLE vs OPAQUE, including anti-wrapper control)
 *  - Hash-pinned 3-state reviews.lock.json (unlisted -> approved -> auto-demote on any 1-byte edit)
 *  - math verify-bundle surfaces honest review_state
 *  - site/ Generic Spine Viewer integrity (zero innerHTML, CSP intact, all spine_file URLs exist)
 */
const assert = require('assert');
const fs = require('fs');
const os = require('os');
const path = require('path');
const { spawnSync } = require('child_process');

const ROOT = path.resolve(__dirname, '..', '..');
const MATH = path.join(ROOT, 'compiler', 'build', process.platform === 'win32' ? 'math.exe' : 'math');

function run(args, cwd = ROOT) {
  return spawnSync(MATH, args, { cwd, encoding: 'utf8', maxBuffer: 64 * 1024 * 1024 });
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

function main() {
  let passed = 0;
  const check = (name, fn) => { fn(); console.log(`  [PASS] ${name}`); passed++; };
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'ml-pillar1-'));

  try {
    console.log('=== Pillar 1: Proof Spines, @idea, reviews.lock.json & Site Viewer ===');

    const baseSpec = path.join(tmp, 'base.mspec');
    const baseMath = path.join(tmp, 'base.math');
    const ideaSpec = path.join(tmp, 'idea.mspec');
    const ideaMath = path.join(tmp, 'idea.math');
    const ideaEditMath = path.join(tmp, 'idea_edit.math');
    const altMath = path.join(tmp, 'alt.math');
    const mutThmSpec = path.join(tmp, 'mut_thm.mspec');
    const mutThmMath = path.join(tmp, 'mut_thm.math');
    const mutSpec = path.join(tmp, 'mut_spec.mspec');

    fs.writeFileSync(baseSpec, [
      'spec spine_test;',
      'import "std/core/nat.mspec";',
      'def twice(n: Nat) : Nat := n + n;',
      'theorem twice_comm (a: Nat, b: Nat) |- twice(a) + b = b + twice(a);',
      '',
    ].join('\n'));
    fs.writeFileSync(baseMath, [
      'proof spine_test.twice_comm (a: Nat, b: Nat) |- twice(a) + b = b + twice(a) := by {',
      '  step s1: twice(a) + b = b + twice(a) := by {',
      '    apply add_comm(twice(a), b);',
      '  };',
      '  exact s1;',
      '};',
      '',
    ].join('\n'));

    fs.writeFileSync(ideaSpec, [
      'spec spine_test;',
      'import "std/core/nat.mspec";',
      '@idea("Double a natural number via addition.")',
      'def twice(n: Nat) : Nat := n + n;',
      '@idea("Adding twice(a) and b commutes.")',
      'theorem twice_comm (a: Nat, b: Nat) |- twice(a) + b = b + twice(a);',
      '',
    ].join('\n'));
    fs.writeFileSync(ideaMath, [
      '@idea("High-level commutativity wrapper over twice(a).")',
      'proof spine_test.twice_comm (a: Nat, b: Nat) |- twice(a) + b = b + twice(a) := by {',
      '  @idea("Apply Peano addition commutativity directly.")',
      '  step s1: twice(a) + b = b + twice(a) := by {',
      '    apply add_comm(twice(a), b);',
      '  };',
      '  exact s1;',
      '};',
      '',
    ].join('\n'));
    fs.writeFileSync(ideaEditMath, fs.readFileSync(ideaMath, 'utf8').replace('High-level commutativity', 'Updated explanatory'));

    const seedStore = path.join(tmp, 'seed_store');
    assert.strictEqual(run(['check', 'std/core/logic.math', '--spec', 'std/core/logic.mspec', '--store', seedStore]).status, 0);
    assert.strictEqual(run(['check', 'std/core/nat.math', '--spec', 'std/core/nat.mspec', '--store', seedStore]).status, 0);
    const freshStore = (nm) => {
      const dst = path.join(tmp, nm);
      fs.cpSync(seedStore, dst, { recursive: true });
      return dst;
    };
    const s1 = freshStore('s1');
    const s2 = freshStore('s2');
    const rBase = run(['check', baseMath, '--spec', baseSpec, '--store', s1, '--json']);
    const rIdea = run(['check', ideaMath, '--spec', ideaSpec, '--store', s2, '--json']);
    const rIdeaEdit = run(['check', ideaEditMath, '--spec', ideaSpec, '--store', s2, '--json']);
    assert.strictEqual(rBase.status, 0, rBase.stderr);
    assert.strictEqual(rIdea.status, 0, rIdea.stderr);
    assert.strictEqual(rIdeaEdit.status, 0, rIdeaEdit.stderr);
    const jBase = parseConcatJson(rBase.stdout)[0];
    const jIdea = parseConcatJson(rIdea.stdout)[0];
    const jIdeaEdit = parseConcatJson(rIdeaEdit.stdout)[0];

    check('@idea on def/theorem/proof/step is 100% hash-invariant', () => {
      assert.strictEqual(jBase.spec_hash, jIdea.spec_hash);
      assert.strictEqual(jBase.theorem_hash, jIdea.theorem_hash);
      assert.strictEqual(jBase.proof_hash, jIdea.proof_hash);
      assert.strictEqual(jIdea.proof_hash, jIdeaEdit.proof_hash);
    });

    check('math spine emits valid mathlang-spine-v1 JSON with defs, @idea, and exact metrics', () => {
      const rSp = run(['spine', ideaMath, '--spec', ideaSpec, '--store', path.join(tmp, 's2')]);
      assert.strictEqual(rSp.status, 0, rSp.stderr);
      const sp = JSON.parse(rSp.stdout);
      assert.strictEqual(sp.schema, 'mathlang-spine-v1');
      assert.strictEqual(sp.spec_hash, jIdea.spec_hash);
      assert.strictEqual(sp.theorem_hash, jIdea.theorem_hash);
      assert.strictEqual(sp.proof_hash, jIdea.proof_hash);
      assert.ok(sp.idea.includes('High-level commutativity'));
      assert.ok(sp.definitions.some(d => d.name === 'twice' && d.idea.includes('Double a natural')));
      assert.strictEqual(sp.metrics.readability_status, 'REVIEWABLE');
      assert.ok(sp.metrics.milestone_count >= 1);
      assert.ok(sp.metrics.idea_count >= 3);
      assert.strictEqual(sp.milestones[0].kind, 'step');
      assert.strictEqual(sp.milestones[0].name, 's1');
      assert.ok(sp.milestones[0].byte_size > 0);
      assert.strictEqual(sp.review_state, 'MACHINE_PROVED_UNREAD');
      assert.ok(sp.trust_tier === 'CANONICAL (PEANO)');
    });

    check('calc block with per-step @idea compiles to nested calc_step milestones', () => {
      const cSpec = path.join(tmp, 'calc.mspec');
      const cMath = path.join(tmp, 'calc.math');
      fs.writeFileSync(cSpec, 'spec cs;\nimport "std/core/nat.mspec";\ntheorem c_ex (a: Nat, b: Nat) |- (a + 0) + b = b + a;\n');
      fs.writeFileSync(cMath, [
        'proof cs.c_ex (a: Nat, b: Nat) |- (a + 0) + b = b + a := by {',
        '  @idea("Rewrite step by step using zero identity and commutativity.")',
        '  calc {',
        '    @idea("Drop + 0 on the left.")',
        '    (a + 0) + b = a + b by { cong; apply add_zero(a); };',
        '    @idea("Swap operands.")',
        '    = b + a by { apply add_comm(a, b); };',
        '  };',
        '};',
        '',
      ].join('\n'));
      const rC = run(['spine', cMath, '--spec', cSpec]);
      assert.strictEqual(rC.status, 0, rC.stderr);
      const sp = JSON.parse(rC.stdout);
      assert.strictEqual(sp.milestones[0].kind, 'calc');
      assert.strictEqual(sp.milestones[0].children.length, 2);
      assert.strictEqual(sp.milestones[0].children[0].kind, 'calc_step');
      assert.ok(sp.milestones[0].children[0].idea.includes('Drop + 0'));
      assert.strictEqual(sp.metrics.readability_status, 'REVIEWABLE');
    });

    check('store persists mutable spine separately from immutable .mpb/.mspb/rcpt', () => {
      const ph = jIdea.proof_hash;
      const spFile = path.join(tmp, 's2', 'store', 'spine', ph.slice(0, 2), ph + '.spine.json');
      assert.ok(fs.existsSync(spFile));
      const sp = JSON.parse(fs.readFileSync(spFile, 'utf8'));
      assert.ok(sp.idea.includes('Updated explanatory'));
    });

    check('reviews.lock.json enforces 3-state lock and auto-demotes on proof, theorem, or spec edit', () => {
      const lock = path.join(tmp, 'reviews.lock.json');
      const rBaseFile = path.join(tmp, 'rcpt_base.json');
      fs.writeFileSync(rBaseFile, JSON.stringify({ ...jBase, theorem_name: 'twice_comm' }, null, 2));
      assert.strictEqual(JSON.parse(run(['review', 'status', rBaseFile, '--lock', lock, '--json']).stdout).review_state, 'MACHINE_PROVED_UNREAD');

      const rApp = run(['review', 'approve', rBaseFile, '--lock', lock, '--reviewer', 'alice', '--note', 'checked by hand', '--json']);
      assert.strictEqual(rApp.status, 0, rApp.stderr);
      assert.strictEqual(JSON.parse(run(['review', 'status', rBaseFile, '--lock', lock, '--json']).stdout).review_state, 'HUMAN_REVIEWED');

      // Prose-only edit keeps identical hashes -> stays HUMAN_REVIEWED
      const rIdeaFile = path.join(tmp, 'rcpt_idea.json');
      fs.writeFileSync(rIdeaFile, JSON.stringify({ ...jIdeaEdit, theorem_name: 'twice_comm' }, null, 2));
      assert.strictEqual(JSON.parse(run(['review', 'status', rIdeaFile, '--lock', lock, '--json']).stdout).review_state, 'HUMAN_REVIEWED');

      // Proof change -> demoted
      fs.writeFileSync(altMath, 'proof spine_test.twice_comm (a: Nat, b: Nat) |- twice(a) + b = b + twice(a) := by {\n  apply add_comm(twice(a), b);\n};\n');
      const jAlt = parseConcatJson(run(['check', altMath, '--spec', baseSpec, '--store', freshStore('s3'), '--json']).stdout)[0];
      const rAltFile = path.join(tmp, 'rcpt_alt.json');
      fs.writeFileSync(rAltFile, JSON.stringify({ ...jAlt, theorem_name: 'twice_comm' }, null, 2));
      const d1 = JSON.parse(run(['review', 'status', rAltFile, '--lock', lock, '--json']).stdout);
      assert.strictEqual(d1.review_state, 'MACHINE_PROVED_UNREAD');
      assert.strictEqual(d1.demoted_from, 'HUMAN_REVIEWED');
      assert.ok(d1.mismatch_fields.includes('proof_hash'));

      // Theorem statement change -> demoted
      fs.writeFileSync(mutThmSpec, 'spec spine_test;\nimport "std/core/nat.mspec";\ntheorem twice_comm (a: Nat) |- a + 0 = a;\n');
      fs.writeFileSync(mutThmMath, 'proof spine_test.twice_comm (a: Nat) |- a + 0 = a := by {\n  apply add_zero(a);\n};\n');
      const jMt = parseConcatJson(run(['check', mutThmMath, '--spec', mutThmSpec, '--store', freshStore('s4'), '--json']).stdout)[0];
      const rMtFile = path.join(tmp, 'rcpt_mt.json');
      fs.writeFileSync(rMtFile, JSON.stringify({ ...jMt, theorem_name: 'twice_comm' }, null, 2));
      const d2 = JSON.parse(run(['review', 'status', rMtFile, '--lock', lock, '--json']).stdout);
      assert.strictEqual(d2.review_state, 'MACHINE_PROVED_UNREAD');
      assert.strictEqual(d2.demoted_from, 'HUMAN_REVIEWED');
      assert.ok(d2.mismatch_fields.includes('theorem_hash'));

      // Spec change -> demoted
      fs.writeFileSync(mutSpec, 'spec spine_test;\nimport "std/core/nat.mspec";\ndef twice(n: Nat) : Nat := n + n;\ntheorem extra (a: Nat) |- a = a;\ntheorem twice_comm (a: Nat, b: Nat) |- twice(a) + b = b + twice(a);\n');
      const jMs = parseConcatJson(run(['check', baseMath, '--spec', mutSpec, '--store', freshStore('s5'), '--json']).stdout)[0];
      const rMsFile = path.join(tmp, 'rcpt_ms.json');
      fs.writeFileSync(rMsFile, JSON.stringify({ ...jMs, theorem_name: 'twice_comm' }, null, 2));
      const d3 = JSON.parse(run(['review', 'status', rMsFile, '--lock', lock, '--json']).stdout);
      assert.strictEqual(d3.review_state, 'MACHINE_PROVED_UNREAD');
      assert.strictEqual(d3.demoted_from, 'HUMAN_REVIEWED');
      assert.ok(d3.mismatch_fields.includes('spec_hash'));

      // Rejecting approval of a non-ACCEPT receipt
      const badRcpt = path.join(tmp, 'bad_rcpt.json');
      fs.writeFileSync(badRcpt, JSON.stringify({ ...jBase, verdict: 'REJECT' }));
      assert.notStrictEqual(run(['review', 'approve', badRcpt, '--lock', lock, '--reviewer', 'mallory']).status, 0);
    });

    check('anti-slop flags monolithic ring; proof as OPAQUE while leaving soundness ACCEPT', () => {
      const rSp = run(['spine', path.join(ROOT, 'std/algebra/identities.math'),
        '--spec', path.join(ROOT, 'std/algebra/identities.mspec'), '--target', 'lagrange_3sq_id']);
      assert.strictEqual(rSp.status, 0, rSp.stderr);
      const sp = JSON.parse(rSp.stdout);
      assert.strictEqual(sp.metrics.readability_status, 'OPAQUE');
      assert.ok(sp.metrics.max_unmilestoned_bytes > 2048);
      assert.ok(sp.metrics.readability_reasons.length > 0);
    });

    check('math verify-bundle reports honest review_state from reviews.lock.json', () => {
      const bOut = path.join(tmp, 'nb_bundle');
      const rB = run(['notebook', 'bundle', 'examples/notebooks/gps_oppermann_exploration.mnb', '-o', bOut, '--store', path.join(tmp, 'nb_store'), '--json']);
      assert.strictEqual(rB.status, 0, rB.stderr);
      const rV = run(['verify-bundle', bOut, '--json']);
      assert.strictEqual(rV.status, 0, rV.stderr);
      const jV = JSON.parse(rV.stdout);
      assert.strictEqual(jV.verdict, 'ACCEPT');
      assert.ok(jV.theorems.every(t => t.review_state === 'MACHINE_PROVED_UNREAD'));
    });

    check('repo-root reviews.lock.json stays honest (self-audit tagged, zero fake reviewers)', () => {
      const rl = JSON.parse(fs.readFileSync(path.join(ROOT, 'reviews.lock.json'), 'utf8'));
      assert.strictEqual(rl.schema_version, 1);
      for (const [k, re] of Object.entries(rl.entries || {})) {
        assert.strictEqual(k, re.theorem_hash);
        assert.strictEqual(re.state, 'HUMAN_REVIEWED');
        assert.strictEqual(re.self_audit, true, `Entry ${k} must declare self_audit: true`);
        assert.ok(/self-audit/i.test((re.reviewer || '') + ' ' + (re.scope_note || re.note || '')), `Entry ${k} must note prototype self-audit honestly`);
        assert.ok(/^[0-9a-f]{64}$/.test(re.spec_hash) && /^[0-9a-f]{64}$/.test(re.theorem_hash) && /^[0-9a-f]{64}$/.test(re.proof_hash));
      }
    });

    check('site/ Generic Spine Viewer integrity (zero innerHTML, CSP intact, all spine URLs present)', () => {
      const appJs = fs.readFileSync(path.join(ROOT, 'site/app.js'), 'utf8');
      assert.ok(!/\.innerHTML\s*=/.test(appJs), 'site/app.js must not assign innerHTML');
      assert.ok(!/\.outerHTML\s*=/.test(appJs), 'site/app.js must not assign outerHTML');
      const idxHtml = fs.readFileSync(path.join(ROOT, 'site/index.html'), 'utf8');
      assert.ok(idxHtml.includes('Content-Security-Policy'));
      assert.ok(idxHtml.includes("object-src 'none'"));
      const rl = JSON.parse(fs.readFileSync(path.join(ROOT, 'reviews.lock.json'), 'utf8'));
      const sidx = JSON.parse(fs.readFileSync(path.join(ROOT, 'site/index.json'), 'utf8'));
      let spineCount = 0;
      for (const e of sidx.entries) {
        if (e.spine_file) {
          const sp = path.join(ROOT, 'site', e.spine_file);
          assert.ok(fs.existsSync(sp), `Missing spine file ${e.spine_file}`);
          const so = JSON.parse(fs.readFileSync(sp, 'utf8'));
          assert.strictEqual(so.schema, 'mathlang-spine-v1');
          assert.strictEqual(so.theorem_hash, e.theorem_hash);
          assert.strictEqual(so.proof_hash, e.proof_hash);
          const le = rl.entries && rl.entries[e.theorem_hash];
          if (so.review_state === 'HUMAN_REVIEWED') {
            assert.ok(le && le.self_audit === true && le.spec_hash === so.spec_hash && le.proof_hash === so.proof_hash && (!le.spine_hash || le.spine_hash === so.spine_hash),
              `Unbacked HUMAN_REVIEWED on ${e.id}`);
          } else {
            assert.strictEqual(so.review_state, 'MACHINE_PROVED_UNREAD');
          }
          spineCount++;
        }
      }
      assert.ok(spineCount >= 50, `Expected >= 50 compiled site spines, got ${spineCount}`);
    });

    console.log(`=== Pillar 1 Result: ${passed}/9 checks PASSED ===`);
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

main();
