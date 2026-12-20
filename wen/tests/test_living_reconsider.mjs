// Regression for REASON-IN-USE.zh.md. No compiled assets needed here.
// test_web_ide_living_v1 runs the same entry points against the actual WASMs.
import assert from 'node:assert/strict';
import test from 'node:test';
import golden from '../spec/wenli_sitop_golden_v1.json' with { type: 'json' };
import { FALLBACK_COMPARE_PRESETS } from '../web/living_content.mjs';
import { initLivingWorkbench, renderCompareVerdict } from '../web/living_workbench.mjs';
import {
  comparisonDraft, hasComparisonSeal, presetDraft, runSitopCompare, runSitopTamper,
} from '../web/living_worker_ops.mjs';

const preset = FALLBACK_COMPARE_PRESETS.find((p) => p.id === 'drain_pond_vs_rl_proxy');
const example = golden.vectors.find((v) => v.id === 'GV01_jieze_vs_rl_proxy_drain');
const draft = presetDraft(preset, 'zh');
const S2 = 'S2_UNTRUSTED_SKETCH';
const L1 = 'L1_NATIVE_WEN';
const signed = 'VERIFIED_S1_DUAL_KERNEL';
const encode = (value) => new TextEncoder().encode(JSON.stringify(value));
const decode = (bytes) => JSON.parse(new TextDecoder().decode(bytes));

function assertOpen(result) {
  assert.equal(result.verdict, 'OPEN_LOCUS');
  assert.equal(result.trust_badge, S2);
  assert.equal(result.skeleton_trust_badge, S2);
  for (const key of ['bijection', 'bijection_raw', 'positive_witness', 'counterexample_witness',
    'horizon_delta', 'consensus_4q', 'dcert_sha256', 'core7_asm', 'proof']) {
    assert.ok(!result[key], `unexpected ${key}`);
  }
  assert.deepEqual(result.matched_laws, []);
  assert.deepEqual(result.dropped_terms, []);
  assert.equal(result.dual_kernel_agree, false);
}

test('deleting any field or losing the engine clears the whole comparison', async () => {
  let scriptureCalls = 0;
  const offline = (edits) => runSitopCompare({
    input: { ...draft, preset_meta: preset, ...edits },
    tryGetModuleInvoker: async () => null,
    handleElab: async () => { scriptureCalls++; return { ok: true, agree: true }; },
  });
  for (const key of ['left_sketch', 'right_sketch', 'left_prose', 'right_prose']) {
    for (const clear of ['', ' \u3000\n']) {
      const result = await offline({ [key]: clear });
      assert.equal(result.status, 'incomplete');
      assertOpen(result);
    }
  }
  for (const edits of [
    {}, { left_sketch: draft.right_sketch }, { right_sketch: '止' },
    { left_sketch: '甲', right_sketch: '甲', sketch_origin: L1 },
    { active_toggles: { replenish_right: preset.toggles[0].values[1] }, right_sketch: preset.toggles[0].alt_sketch },
  ]) {
    assertOpen(await offline(edits));
  }
  assert.equal(scriptureCalls, 0);
});

function reviewed(input) {
  return { ...input, sketch_origin: L1, reviewed_input: comparisonDraft(input) };
}

// A deliberately optimistic comparator. Its own badge and proof fields
// must not bypass review, Op 9 or the two actual verifier responses.
const bijection = { carriers: [['x', 'x']], ops: [['o', 'o']] };
const goal = { goal_kind: 'ISO_BIJECTION', bijection };
const receipt = {
  ok: true, goal_origin: 'lowered-s1->daoli-goal', goal_kind: goal.goal_kind,
  root_name: 'sitop_s1_sealed', root_id: 2, root_eff: { stratum: 'S1' },
  dcert: [3, 2, 1], goal_dcert: [4], sha256: 'b'.repeat(64), canonical_s1_wen: 'test goal',
};
const verdict = { ok: true, stratum: 'S1', root_id: 2, sha256: receipt.sha256 };
const mirror = {
  agree: true, rust_verdict: verdict, wen_verdict: verdict,
  dcert_sha256: 'a'.repeat(64), dcert_bytes: 3,
};
function fakeModules({ parsed = {}, output = {}, proof = {}, replay = {} } = {}) {
  const calls = [];
  function compare(op, input) {
    calls.push([op, input]);
    if (op === 1) return encode({
      schema: 'wenli-sitop-graph-v1', source_sketch_wen: input, sketch_origin: L1, has_s2_provenance: false,
      carriers: [{ id: 'x' }], ops: [{ id: 'o' }], ...parsed,
    });
    if (op === 6) return encode({ verified: false, left_val: false, right_val: false });
    return encode({
      schema: 'wenli-sitop-compare-v1', verdict: 'OPERATOR_ISOMORPHIC', trust_badge: signed,
      layer_badges: { prose_to_sketch: L1, skeleton_relation: signed }, bijection, s1_obligation_spec: goal,
      dcert_sha256: 'not a receipt', dual_kernel_agree: true, core7_asm: 'wrong chapter',
      positive_witness: { sigma_a: { bools: {} } }, ...output,
    });
  }
  return {
    calls,
    tryGetModuleInvoker: async () => compare,
    readDistJson: async (file) => file.includes('golden') ? golden : { laws: [] },
    getElab: async () => (op, bytes) => {
      calls.push([op, decode(bytes)]);
      return encode({ ...receipt, ...proof });
    },
    verifyDualMirror: async (cert, target) => {
      calls.push(['verify', [...cert], [...target]]);
      return { ...mirror, ...replay };
    },
    handleElab: async () => { calls.push(['scripture']); return { ok: true }; },
  };
}

test('fresh target, explicit review and two accepting kernels are all necessary', async () => {
  const input = reviewed(draft);
  const modules = fakeModules();
  const good = await runSitopCompare({ input, ...modules });
  assert.ok(hasComparisonSeal(good));
  assert.equal(good.positive_witness, null);
  assert.deepEqual(modules.calls.map(([op]) => op), [1, 1, 4, 9, 'verify']);
  const target = modules.calls[3][1];
  assert.equal(target.left.source_sketch_wen, draft.left_sketch);
  assert.equal(target.right.source_sketch_wen, draft.right_sketch);
  assert.deepEqual(target.s1_obligation_spec, goal);
  assert.deepEqual(modules.calls.at(-1), ['verify', receipt.dcert, receipt.goal_dcert]);

  for (const failure of [
    { input: draft },
    { input: { ...input, reviewed_input: { ...draft, left_prose: '旧稿' } } },
    { parsed: { sketch_origin: S2 } }, { parsed: { has_s2_provenance: true } },
    { output: { s1_obligation_spec: null } }, { output: { s1_obligation_spec: { ...goal, bijection: {} } } },
    { proof: { goal_origin: 'daoli-goal' } }, { proof: { goal_kind: 'LAW_INSTANTIATION' } },
    { proof: { ok: false } }, { proof: { goal_dcert: [] } }, { replay: { agree: false } },
    { replay: { wen_verdict: { ...verdict, ok: false } } }, { replay: { rust_verdict: { ...verdict, root_id: 9 } } },
  ]) {
    const mods = fakeModules(failure);
    const r = await runSitopCompare({ input: failure.input || input, ...mods });
    assert.equal(r.status, 'compared');
    assert.equal(r.trust_badge, S2);
    assert.equal(r.layer_badges.skeleton_relation, S2);
    assert.equal(hasComparisonSeal(r), false);
    assert.equal(r.core7_asm, undefined);
    assert.equal(r.dcert_sha256, undefined);
    assert.ok(!mods.calls.some(([op]) => op === 'scripture'));
    if (failure.input || failure.parsed || failure.output) assert.ok(!mods.calls.some(([op]) => op === 9));
  }
  for (const change of [
    (r) => { r.reviewed = false; }, (r) => { r.layer_badges.prose_to_sketch = S2; },
    (r) => { r.graphs.left.ops = []; }, (r) => { r.input_snapshot.right_sketch += '!'; },
    (r) => { r.s1_obligation_spec.goal_kind = 'STRICT_REFINEMENT_ENUM'; },
    (r) => { r.proof.origin = 'daoli-goal'; }, (r) => { r.dcert_sha256 = '0'.repeat(64); },
  ]) {
    const stale = structuredClone(good);
    change(stale);
    assert.equal(hasComparisonSeal(stale), false);
    const testResult = await runSitopTamper({ input: { compare_result: stale }, ...modules });
    assert.equal(testResult.rejected, false);
    assert.equal(testResult.code, 'E-NO-CERT');
  }
  assert.equal(modules.calls.length, 5);
});

test('only exact sketches reuse authored graphs, failure to replay a split stays open', async () => {
  const initial = presetDraft(example, 'zh');
  const modules = fakeModules();
  const original = await runSitopCompare({ ...modules, input: initial });
  assert.equal(original.graphs.origin, 'example');
  assert.deepEqual(modules.calls.map(([op]) => op), [4]);
  const edited = { ...initial, left_sketch: initial.left_sketch.replace('。', '') };
  const changed = await runSitopCompare({ ...modules, input: edited });
  assert.equal(changed.graphs.origin, 'parser');
  assert.deepEqual(modules.calls.slice(1, 3), [[1, edited.left_sketch], [1, edited.right_sketch]]);
  const prose = await runSitopCompare({ ...modules, input: { ...reviewed(initial), right_prose: '另一句话' } });
  assert.equal(prose.status, 'review');
  assertOpen(prose);
  const empty = await runSitopCompare({ input: reviewed(draft), ...fakeModules({ parsed: { ops: [] } }) });
  assert.equal(empty.status, 'empty');
  assertOpen(empty);
  const split = await runSitopCompare({ input: initial, ...fakeModules({
    output: { verdict: 'FIBER_SPLIT_HOMONYM', counterexample_witness: { sigma_star: { bools: {} } } },
  }) });
  assert.equal(split.status, 'witness');
  assertOpen(split);
});

test('Op 6 requires a typed assignment covering constraints and guards after renaming', async () => {
  const variable = (name) => ({ op: 'var', name, sort: 'Bool' });
  for (const [sigma_star, complete] of [
    [{ bools: { a: true, ready: true, expired: false } }, true],
    [{ bools: { a: true, ready: true } }, false],
    [{ bools: { a: true, expired: false } }, false],
    [{ bools: { a: true, ready: 'yes', expired: false } }, false],
    [{ bools: { a: true, b: true, ready: true, expired: false } }, false],
    [{ bools: { a: true, ready: true, expired: false }, labels: { a: 'duplicate' } }, false],
  ]) {
    let evaluated = false;
    const sitop = (op, text) => {
      if (op === 1) return encode({
        schema: 'wenli-sitop-graph-v1', carriers: [], ops: [], source_sketch_wen: text,
        constraints: [variable(text === draft.left_sketch ? 'a' : 'b')],
        lue_guards: [{ predicate: variable('ready'), invalidated_by: [variable('expired')] }],
      });
      if (op === 4) return encode({
        schema: 'wenli-sitop-compare-v1', verdict: 'FIBER_SPLIT_HOMONYM',
        bijection: { carriers: [['a', 'b']] }, counterexample_witness: { sigma_star },
      });
      evaluated = true;
      return encode({ verified: true, left_val: true, right_val: false });
    };
    const result = await runSitopCompare({ input: draft, tryGetModuleInvoker: async () => sitop });
    assert.equal(evaluated, complete);
    if (!complete) assertOpen(result);
    else assert.equal(result.counterexample_witness.right_val, false);
  }
});

// Only the comparison nodes are mounted, but every event goes through the
// real controller, including the non-blocking preset fetch and worker replies.
function node() {
  return {
    children: [], attrs: {}, events: {}, value: '',
    setAttribute(key, value) { this.attrs[key] = value; },
    append(...children) { this.children.push(...children); },
    replaceChildren(...children) { this.children = children; },
    addEventListener(key, fn) { this.events[key] = fn; },
    get childElementCount() { return this.children.length; },
  };
}
const text = (n) => typeof n === 'string' ? n : n.children.map(text).join(' ');
const find = (n, attr, value) => {
  if (typeof n === 'string') return null;
  if (n.attrs[attr] === value) return n;
  return n.children.map((child) => find(child, attr, value)).find(Boolean);
};
const flush = () => new Promise((resolve) => setImmediate(resolve));

test('editing withdraws the old answer immediately, even across fetch, language and worker races', async (t) => {
  const nodes = Object.fromEntries([
    'living-workbench', 'lw-left-prose', 'lw-right-prose', 'lw-left-sketch', 'lw-right-sketch',
    'lw-origin-l1', 'lw-run-compare', 'lw-compare-result', 'lw-compare-presets', 'lw-hidden-toggles',
  ].map((id) => ['#' + id, node()]));
  const $ = (id) => nodes['#lw-' + id];
  const fetched = Promise.withResolvers();
  const beforeFetch = globalThis.fetch;
  globalThis.fetch = () => fetched.promise;
  globalThis.document = {
    createElement: node, createTextNode: String, querySelector: (id) => nodes[id], querySelectorAll: () => [],
  };
  t.after(() => { globalThis.fetch = beforeFetch; delete globalThis.document; });
  const pending = [];
  const tabs = [];
  const app = initLivingWorkbench({ runWorker({ tab, input }) {
    tabs.push(tab);
    const reply = Promise.withResolvers();
    pending.push({ input, ...reply });
    return reply.promise;
  } });
  async function answer(request, result) {
    request.resolve(result || await runSitopCompare({ input: request.input, ...fakeModules() }));
    await flush();
  }
  const out = $('compare-result');
  const check = $('origin-l1');
  const edit = (key, value) => { $(key).value = value; $(key).events.input(); };
  const confirm = () => { check.checked = true; check.events.change(); };
  const button = (id) => find(out, 'id', 'lw-' + id);
  const boot = pending.shift();
  edit('left-prose', '严冬之后，来年仍有鱼');
  fetched.resolve({ ok: true, json: async () => golden });
  await answer(boot);
  assert.match(text(out), /骨架仍是旧版/);
  assert.equal($('left-prose').value, '严冬之后，来年仍有鱼');
  await app.executeCompare();
  assert.equal(pending.length, 0);
  confirm();
  await answer(pending.shift());
  assert.match(text(out), /两套独立内核已验/);
  assert.ok(button('compare-tamper-btn'));
  button('audit-drawer-btn').events.click();
  assert.doesNotMatch(text(out), /wrong chapter/);
  assert.match(text(out), /严冬之后/);
  assert.ok(!tabs.includes('core7_print'));

  edit('right-prose', '改写乙');
  assert.equal(check.checked, false);
  assert.match(text(out), /只对应旧版映射/);
  assert.ok(!button('compare-tamper-btn'));
  app.applyLanguage('en');
  assert.equal($('right-prose').value, '改写乙');
  assert.match(text(out), /old skeleton/);
  confirm();
  const delayed = pending.shift();
  edit('left-sketch', '');
  assert.equal(check.checked, false);
  assert.match(text(out), /Fill in A skeleton/);
  await answer(delayed);
  assert.doesNotMatch(text(out), /Dual-Kernel Verified|certificate|Operator Isomorphic/);

  edit('left-prose', draft.left_prose);
  edit('right-prose', draft.right_prose);
  edit('left-sketch', draft.left_sketch);
  $('run-compare').events.click();
  const first = pending.shift();
  confirm();
  const second = pending.shift();
  const signedResult = await runSitopCompare({ input: second.input, ...fakeModules() });
  await answer(second, signedResult);
  first.reject(new Error('late failure'));
  await flush();
  assert.match(text(out), /Dual-Kernel Verified/);
  button('compare-tamper-btn').events.click();
  pending.shift().reject(new Error('no connection to verifier'));
  await flush();
  assert.doesNotMatch(text(out), /Tamper Test Passed/);
  assert.match(text(out), /no connection to verifier/);

  const oldProof = structuredClone(signedResult);
  oldProof.proof.origin = 'other proof';
  const sandbox = node();
  renderCompareVerdict(sandbox, oldProof, {}, 'en');
  assert.doesNotMatch(text(sandbox), /Dual-Kernel Verified|Flip 1 Bit/);
  find($('hidden-toggles'), 'data-toggle-val', preset.toggles[0].values[1]).events.click();
  assert.equal(check.checked, false);
  assert.equal($('right-sketch').value, preset.toggles[0].alt_sketch);
  assert.ok(!button('compare-tamper-btn'));
  const toggled = pending.shift();
  find($('compare-presets'), 'data-preset-id', example.id).events.click();
  const fresh = pending.shift();
  await answer(toggled);
  assert.match(text(out), /Comparing these two/);
  await answer(fresh);
  assert.match(text(out), /Prose Draft Mode/);
  assert.ok(!button('compare-tamper-btn'));
  confirm();
  await answer(pending.shift(), signedResult);
  assert.match(text(out), /Could not obtain/);
  // An edit after a toggle belongs to the new skeleton even if its reply
  // has not arrived yet, or an older reviewed comparison is still on file.
  const bay = golden.vectors.find((v) => v.id === 'GV03_single_vs_multi_agent_shared_bay');
  for (const delay of [true, false]) {
    find($('compare-presets'), 'data-preset-id', bay.id).events.click();
    await answer(pending.shift());
    confirm();
    await answer(pending.shift());
    find($('hidden-toggles'), 'data-toggle-val', '1').events.click();
    const switched = pending.shift();
    if (!delay) await answer(switched);
    edit('right-prose', 'new bay');
    await app.executeCompare();
    assert.equal(pending.length, 0);
    if (delay) await answer(switched);
    assert.match(text(out), /old skeleton/);
  }

  for (const key of ['right-sketch', 'left-prose', 'right-prose']) {
    const before = $(key).value;
    edit(key, '');
    assert.match(text(out), /Fill in/);
    assert.ok(!button('compare-tamper-btn'));
    edit(key, before);
  }
});
