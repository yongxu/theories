// Focused tests for the proposal-only drift-ladder action over `split_witness_v1`
// (wen/spec/split_witness_v1.json -> Op 15 `drift_ladder`).
// Run: `node --test wen/tests/test_split_witness_workbench.mjs`
// The wider headless workbench suite lives in wen/tests/test_wen4_workbench.mjs.

import assert from 'node:assert/strict';
import { existsSync, readFileSync } from 'node:fs';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import {
  createWasmClient,
  createWen4WorkbenchController,
  proposeDriftLadderFromSplitWitness,
  splitWitnessFromCompoundPair,
  validateSplitWitnessV1,
} from '../web/wen4_workbench.mjs';

const WEB_DIR = path.join(path.dirname(fileURLToPath(import.meta.url)), '../web');
const SPEC = JSON.parse(readFileSync(path.join(WEB_DIR, '../spec/split_witness_v1.json'), 'utf8'));
const example = (id) => structuredClone(SPEC.canonical_examples.find((e) => e.id === id).witness);

// Real Op 15 when a seed WASM is present; otherwise the explicit unverified path is under test.
const SEED_WASM = [
  path.join(WEB_DIR, 'dist/daoli_seed_wasm.wasm'),
  path.join(WEB_DIR, '../target/wasm32-unknown-unknown/release/daoli_seed_wasm.wasm'),
].find((p) => existsSync(p));
const callOp = SEED_WASM ? await createWasmClient(new Uint8Array(readFileSync(SEED_WASM))) : null;

function assertProposalEnvelope(res) {
  assert.equal(res.proposal_only, true);
  assert.equal(res.never_auto_commits_to_session, true);
  assert.equal(res.epistemic_status, 'unmapped_yet');
  if (callOp) {
    assert.equal(res.verified, true);
    assert.equal(res.engine_mode, 'LIVE_SEED_WASM_OP15');
  } else {
    assert.equal(res.verified, false);
    assert.equal(res.engine_mode, 'WASM_UNAVAILABLE');
    assert.equal(res.ladder.wasm_unavailable, true);
    assert.notEqual(res.ladder.gluing_status, 'preserved', 'no WASM: must not claim a gluing status');
  }
}

test('constituent slice differs -> DECOMPRESS_LOCALIZED, nothing proposed', () => {
  const res = proposeDriftLadderFromSplitWitness(example('SW2-compound-lens-order-pair'), { callOp });
  assert.equal(res.ok, true);
  assert.equal(res.rejected, false);
  assert.equal(res.stage, 'DECOMPRESS_LOCALIZED');
  assert.deepEqual(res.drifted_slices, ['序']);
  assert.equal(res.proposed_glyph, null);
  assert.equal(res.proposed_wen4_source, null);
  assert.equal(res.ladder.synthesized_wen4, null);
  assertProposalEnvelope(res);

  // The user-confirmed compound-lens helper lowers to the same localized answer.
  const built = splitWitnessFromCompoundPair({ word_a: '牛奶', word_b: '奶牛', live_a: true, live_b: false, user_confirmed: true });
  assert.equal(built.ok, true);
  assert.equal(proposeDriftLadderFromSplitWitness(built.witness, { callOp }).stage, 'DECOMPRESS_LOCALIZED');
  assert.equal(splitWitnessFromCompoundPair({ word_a: '牛奶', word_b: '奶牛', live_a: true, live_b: false }).ok, false);
});

test('slices identical, live outcomes differ -> proposes 立开维曰, never commits into the session', () => {
  const doc = createMockDocument();
  const ctrl = createWen4WorkbenchController({ doc, callOp });
  ctrl.bindEvents();
  const session = ctrl.loadPreset('c01');
  const before = JSON.stringify(session);

  doc.getElementById('w4-split-witness-input').value = JSON.stringify(example('SW1-mirror-open-locus'));
  doc.getElementById('w4-drift-propose-btn').dispatch('click');
  const res = ctrl.state.driftProposal;

  assert.equal(res.ok, true);
  assert.equal(res.stage, 'ESCALATE_ENDOGENOUS_GENESIS');
  assert.equal(res.proposed_glyph, '立开维曰');
  assert.ok(res.proposed_wen4_source.includes('立开维曰') && res.proposed_wen4_source.includes('冷瓷杯与烫瓷杯同观异果'));
  assertProposalEnvelope(res);

  // Never auto-commits: the session result object and its contents are untouched.
  assert.equal(ctrl.state.sessionResult, session);
  assert.equal(JSON.stringify(ctrl.state.sessionResult), before);
  assert.ok(!doc.getElementById('w4-source').value.includes('立开维曰'));
  const shown = doc.collectText(doc.getElementById('w4-drift-proposal-out'));
  assert.ok(shown.includes('立开维曰') && shown.includes('只提不写'));
  if (!callOp) assert.ok(shown.includes('未核验'));

  // MAB1 private-monitor example (no state labels) takes the same path through the adapter.
  const mab = proposeDriftLadderFromSplitWitness(example('SW3-mab1-private-monitor'), { callOp });
  assert.equal(mab.proposed_glyph, '立开维曰');
  assert.deepEqual(mab.request.traces.map((t) => t.state_label), ['迹甲', '迹乙']);
});

test('tampered or malformed split_witness_v1 -> rejected cleanly, Op 15 never called', () => {
  let calls = 0;
  const spyOp = (...args) => {
    calls += 1;
    return callOp ? callOp(...args) : { ok: false, error_code: 'E-UNUSED' };
  };
  const tampered = SPEC.tampered_example;
  const r0 = proposeDriftLadderFromSplitWitness(tampered.witness, { callOp: spyOp });
  assert.equal(r0.ok, false);
  assert.equal(r0.rejected, true);
  assert.equal(r0.error_code, tampered.expected_reject_code);
  assert.ok(r0.errors.some((e) => e.includes('never_auto_commits_to_session')));
  assert.ok(r0.errors.some((e) => e.includes('boundary_guards')));
  assert.ok(r0.errors.some((e) => e.includes('trace_b.outcome_live')));
  assert.equal(r0.proposal_only, true);

  const mutate = (fn) => {
    const w = example('SW1-mirror-open-locus');
    fn(w);
    return w;
  };
  const cases = [
    ['not JSON', '{"schema_version":', 'E-SPLIT-WITNESS-PARSE'],
    ['version', mutate((w) => { w.schema_version = 'split_witness_v2'; }), 'E-SPLIT-WITNESS-INVALID'],
    ['source', mutate((w) => { w.source = 'oracle'; }), 'E-SPLIT-WITNESS-INVALID'],
    ['epistemic', mutate((w) => { w.epistemic_status = 'certified'; }), 'E-SPLIT-WITNESS-INVALID'],
    ['guard swap', mutate((w) => { w.boundary_guards = ['NEVER_CERTIFIED_BY_FINITE_LOGS', 'NEVER_CERTIFIED_BY_FINITE_LOGS']; }), 'E-SPLIT-WITNESS-INVALID'],
    ['extra field', mutate((w) => { w.auto_commit = true; }), 'E-SPLIT-WITNESS-INVALID'],
    ['slice type', mutate((w) => { w.trace_a.constituent_slices['储'] = 1; }), 'E-SPLIT-WITNESS-INVALID'],
    ['history type', mutate((w) => { w.trace_b.action_history = '握'; }), 'E-SPLIT-WITNESS-INVALID'],
    ['missing trace', mutate((w) => { delete w.trace_b; }), 'E-SPLIT-WITNESS-INVALID'],
    ['view differs', mutate((w) => { w.trace_b.coarse_obs = '异象'; }), 'E-SPLIT-WITNESS-NOT-A-SPLIT'],
    ['outcomes agree', mutate((w) => { w.trace_b.outcome_live = true; }), 'E-SPLIT-WITNESS-NOT-A-SPLIT'],
  ];
  for (const [label, input, code] of cases) {
    const r = proposeDriftLadderFromSplitWitness(input, { callOp: spyOp });
    assert.equal(r.rejected, true, label);
    assert.equal(r.error_code, code, label);
    assert.equal(validateSplitWitnessV1(input).ok, false, label);
  }
  assert.equal(calls, 0, 'rejected witnesses must never reach Op 15');

  // The three canonical examples validate.
  for (const ex of SPEC.canonical_examples) assert.equal(validateSplitWitnessV1(ex.witness).ok, true, ex.id);
});

function createMockDocument() {
  const registry = new Map();
  const makeNode = (tag) => ({
    tagName: tag.toUpperCase(),
    attrs: {},
    children: [],
    textContent: '',
    value: '',
    checked: true,
    hidden: false,
    selectionStart: 0,
    listeners: {},
    className: '',
    setAttribute(k, v) {
      this.attrs[k] = String(v);
      if (k === 'id') registry.set(String(v), this);
      if (k === 'class') this.className = String(v);
    },
    getAttribute(k) {
      return this.attrs[k] ?? null;
    },
    append(...kids) {
      this.children.push(...kids);
    },
    replaceChildren(...kids) {
      this.children = [...kids];
    },
    addEventListener(ev, cb) {
      (this.listeners[ev] ??= []).push(cb);
    },
    dispatch(ev) {
      for (const cb of this.listeners[ev] ?? []) cb({ target: this });
    },
  });
  for (const id of ['w4-source', 'w4-status', 'w4-drift-ladder-box']) {
    makeNode(id === 'w4-source' ? 'textarea' : 'div').setAttribute('id', id);
  }
  return {
    createElement: (tag) => makeNode(tag),
    createElementNS: (_ns, tag) => makeNode(tag),
    getElementById: (id) => registry.get(id) ?? null,
    collectText(node) {
      if (!node) return '';
      return [node.textContent ?? '', ...(node.children ?? []).map((c) => this.collectText(c))].join('\n');
    },
  };
}
