// A missing, failed or unread input on the web pages gives 未 or an explicit error, never a
// positive verdict or a green badge. Every engine here is a stand-in, so no wasm build is needed.
// Run: `node --no-maglev --test wen/tests/test_honest_web_verdicts.mjs`
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import test from 'node:test';
import {
  advanceHolonomyWalk,
  annotateStatementFidelity,
  evaluateDeterministicWen4,
  evaluateF7CalculusPanel,
  evaluateIntersubjectiveMirror,
  evaluateWen4Session,
  normalizeWasmFrame,
  readWallTaint,
  wallLabels,
  WEN4_PRESETS,
} from '../web/wen4_workbench.mjs';
import { runCore7Print } from '../web/living_worker_ops.mjs';
import { core7DisplayText, renderSelfProofTimeline } from '../web/living_workbench.mjs';
import * as wb from '../web/workbench.mjs';
import { renderVisual } from '../web/viz.mjs';

// ---------------------------------------------------------------- wen4_workbench: F7 self-test
const F7_REPLIES = {
  diff_ring: { ok: true, verdict: '定', eq_verified: true, symbolic_val: '14', symbolic_deriv_val: '18' },
  exp: { ok: true, verdict: '定', interval: { lo: '1', hi: '22802601/8388608' } },
  compare: { ok: true, verdict: '缺', report: { subcode: 'INTERVAL_UNRESOLVED' } },
  log: { ok: false, verdict: '悖', error_code: 'DOMAIN_GUARD_NONPOS_LN' },
};
const f7With = (changes = {}) => evaluateF7CalculusPanel((op, req) => {
  assert.equal(op, 16);
  const reply = { ...F7_REPLIES, ...changes }[req.mode];
  if (reply instanceof Error) throw reply;
  return reply;
});

test('F7: positive only when every item came from the live call and is as expected', () => {
  const good = f7With();
  assert.equal(good.source_mode, 'LIVE_SEED_WASM_OP16');
  assert.equal(good.all_as_expected, true);
  assert.equal(good.diff_ring.symbolic_deriv_val, '18');

  const none = evaluateF7CalculusPanel(null);
  assert.equal(none.all_as_expected, false);
  assert.ok(!none.source_mode.startsWith('LIVE'));
  for (const key of ['diff_ring', 'exp_bracket', 'overlap_compare', 'domain_guard']) {
    assert.equal(none[key].verdict, '未', key);
    assert.ok(none[key].reason, key);
  }
  assert.equal(none.diff_ring.eq_verified, null);
  assert.equal(none.diff_ring.symbolic_val, null);
  assert.equal(none.exp_bracket.lo, null);

  const { eq_verified: _eq, ...noEq } = F7_REPLIES.diff_ring;
  const { verdict: _v, ...noVerdict } = F7_REPLIES.diff_ring;
  for (const [mode, key, reply] of [
    ['diff_ring', 'diff_ring', noEq],
    ['diff_ring', 'diff_ring', noVerdict],
    ['diff_ring', 'diff_ring', { ...F7_REPLIES.diff_ring, eq_verified: false }],
    ['diff_ring', 'diff_ring', { ...F7_REPLIES.diff_ring, symbolic_val: '15' }],
    ['diff_ring', 'diff_ring', new Error('trap')],
    ['diff_ring', 'diff_ring', null],
    ['exp', 'exp_bracket', { ok: true, verdict: '定' }],
    ['exp', 'exp_bracket', { ok: true, verdict: '定', interval: { lo: '1', hi: '2' } }],
    ['exp', 'exp_bracket', { ok: true, verdict: '定', interval: { lo: '1', hi: '3/0' } }],
    ['compare', 'overlap_compare', { ok: true, verdict: '缺' }],
    ['log', 'domain_guard', { ok: true, verdict: '定' }],
  ]) {
    const bad = f7With({ [mode]: reply });
    assert.equal(bad.all_as_expected, false);
    assert.ok(!bad.source_mode.startsWith('LIVE'));
    assert.equal(bad[key].verdict, '未', JSON.stringify(reply));
    for (const [name, value] of Object.entries(bad[key])) {
      if (name !== 'verdict' && name !== 'reason') assert.equal(value, null, `${key}.${name}`);
    }
  }
});

// ---------------------------------------------------------------- wen4_workbench: frames
const ROOTS = ['EnvRoot', 'WindowRoot', 'ClaimRoot', 'GoalRoot', 'CausalRoot', 'ScaleRoot', 'StochRoot', 'TaintRoot', 'AtlasRoot', 'LedgerRoot'];
const roots = (n, changes = {}) => ({ ...Object.fromEntries(ROOTS.map((r) => [r, n])), state_digest64: `d${n}`, ...changes });

test('a frame with fields left out reads 未 or unknown', () => {
  const jsTr = evaluateDeterministicWen4(WEN4_PRESETS.c11.source).transitions[0];
  for (const base of [undefined, jsTr]) {
    const fr = normalizeWasmFrame({ glyph: '立', utf8_span: [0, 3] }, 0, base);
    assert.equal(fr.delta_phi.verdict, '未');
    assert.equal(fr.frame_verified, null);
    assert.equal(fr.delta_info.pure_s1, false);
    assert.deepEqual(fr.walls_active, ['壁未知']);
    assert.equal(fr.zoom_span.closure_identity_verified, null);
    assert.deepEqual(fr.delta_zi.shielded_peers, []);
    assert.deepEqual(fr.delta_zi.vertical_chain, []);
    assert.doesNotMatch(JSON.stringify(fr.delta_zi.self_health), /定/);
    assert.notEqual(fr.delta_phi.precond_dag.status, '定');
  }
  const partial = normalizeWasmFrame({
    glyph: '立', utf8_span: [0, 3], verdict: '定',
    delta_phi: { precond_outcome: { verdict: '定', eval_trace: [{ node_kind: 'Leaf', detail: 'x' }] } },
    zoom_span: { micro_frames: [{ glyph: '域' }] },
    delta_zi: {
      self_health: [{ zi_id: 1, zi_name: '甲', pre_criteria: { write_isolated: true }, post_criteria: null }],
      shielded_peers: [{ peer_name: '乙', frame_digest_unchanged: false }, { peer_name: '丙' }],
      vertical_chain: [{ ancestor_name: '母' }],
    },
  }, 0);
  assert.equal(partial.delta_phi.precond_dag.children[0].status, '未');
  assert.equal(partial.zoom_span.closure_identity_verified, null);
  assert.deepEqual(partial.delta_zi.self_health.criteria_before.slice(0, 3), ['多态:未知', '闭蕴:未知', '写隔离:定']);
  assert.deepEqual(partial.delta_zi.self_health.criteria_after, ['五判准:未知']);
  assert.match(partial.delta_zi.shielded_peers[0], /乙.*不成立/);
  assert.match(partial.delta_zi.shielded_peers[1], /丙.*未知/);
  assert.equal(partial.delta_zi.vertical_chain[0].tag, 'UNKNOWN');
});

test('a frame is verified only by its own roots and footprint', () => {
  const frame = (post, allowed = ['ClaimRoot']) => normalizeWasmFrame({
    glyph: '立', utf8_span: [0, 3], pre_roots: roots(1), post_roots: post, footprint: { allowed_roots: allowed },
  }, 0).frame_verified;
  assert.equal(frame(roots(1, { ClaimRoot: 2 })), true);
  assert.equal(frame(roots(1, { ScaleRoot: 2 })), false);
  const { ScaleRoot: _s, ...missing } = roots(1);
  assert.equal(frame(missing), null);
  assert.equal(frame(roots(1), undefined), true);
  assert.equal(frame(roots(1), 'ClaimRoot'), null);
});

test('missing walls are unknown, not 理', () => {
  assert.deepEqual(wallLabels(readWallTaint(undefined)), ['壁未知']);
  assert.deepEqual(wallLabels(readWallTaint({ has_s2: false })), ['壁未知']);
  assert.deepEqual(wallLabels(readWallTaint({ has_s2: false, has_s3: false, has_u: false, has_eff: false })), ['理']);
  assert.deepEqual(wallLabels(null), ['壁未知']);
});

// ---------------------------------------------------------------- wen4_workbench: session
const PURE = { has_s2: false, has_s3: false, has_u: false, has_eff: false };
const PLAIN = '立定域曰器。';
const THEOREM = '立律曰甲：凡甲属自然数，甲同甲。证：算得。毕。';
const FRAME = { glyph: '立定域曰', utf8_span: [0, 12], verdict: '定' };
const session = (source, reply) => evaluateWen4Session(source, {
  callOp: (op, req) => (op === 10 ? { session_id: req.session_id, ...reply } : {}),
});

test('a failed or empty reply is not live and not 定', () => {
  for (const reply of [
    { ok: false, error_code: 'E-X' },
    { verdict: '定', frames: [FRAME] },
    { ok: true, verdict: '定' },
    { ok: true, verdict: '定', frames: [] },
    { ok: true, verdict: '定', frames: [FRAME], error: true },
  ]) {
    const res = session(PLAIN, reply);
    assert.ok(!res.engine_mode.startsWith('LIVE'), JSON.stringify(reply));
    assert.ok(res.engine_error);
    assert.match(res.overall_verdict, /^未/);
  }
  const trapped = evaluateWen4Session(PLAIN, { callOp() { throw new Error('unreachable'); } });
  assert.ok(!trapped.engine_mode.startsWith('LIVE') && trapped.overall_verdict.startsWith('未'));
  const op8 = evaluateWen4Session(PLAIN, { callOp(op) { if (op === 8) return { steps: [1] }; throw new Error('x'); } });
  assert.equal(op8.engine_mode, 'JS_ANALYSIS_SEED_OP8_ONLY');
  assert.match(op8.overall_verdict, /^未/);
});

test('a live 定 survives only with nothing missing, unread or unchecked', () => {
  const live = { ok: true, verdict: '定', wall_taint: PURE, frames: [FRAME] };
  const good = session(PLAIN, live);
  assert.equal(good.engine_mode, 'LIVE_SEED_WASM');
  assert.equal(good.overall_verdict, '定');
  const { verdict: _v, ...silent } = live;
  assert.match(session(PLAIN, silent).overall_verdict, /^未/);
  assert.match(session(PLAIN, { ...live, unread_clauses: ['某句'] }).overall_verdict, /^未/);
  assert.match(session(PLAIN, { ...live, unchecked_claims: ['甲'] }).overall_verdict, /^未/);
  const thm = { ...live, frames: [{ glyph: '立律曰', utf8_span: [0, 9], verdict: '定' }] };
  assert.doesNotMatch(session(THEOREM, thm).overall_verdict, /^定/);
  assert.doesNotMatch(session(THEOREM, { ...thm, proof_checked: false }).overall_verdict, /^定/);
  assert.equal(session(THEOREM, { ...thm, proof_checked: true }).engine_verdict, '定');
});

test('a JS reading joins a live frame only at the same bytes and glyph, and is named', () => {
  const source = '辞曰「示例」。凡甲、乙皆属器，其储足。';
  const js = evaluateDeterministicWen4(source);
  const tie = js.transitions.find((t) => t.delta_info.focus_tie_warning);
  assert.ok(tie);
  const at = (span, glyph) => session(source, {
    ok: true, verdict: '缺', wall_taint: PURE, frames: [{ glyph, utf8_span: span, verdict: '缺' }],
  }).transitions[0];
  const same = at(tie.utf8_span, tie.glyph);
  assert.ok(same.delta_info.focus_tie_warning);
  assert.ok(same.js_supplied.includes('代词平票'));
  assert.ok(same.delta_info.notes.some((n) => n.includes('JS 源文分析')));
  for (const other of [at([tie.utf8_span[0] + 3, tie.utf8_span[1] + 3], tie.glyph), at(tie.utf8_span, '别')]) {
    assert.equal(other.delta_info.focus_tie_warning, null);
    assert.deepEqual(other.js_supplied, []);
  }
  assert.equal(source.slice(...same.char_span), tie.glyph);
});

// ---------------------------------------------------------------- wen4_workbench: JS reader
test('the JS reader gives no 定 except for a program it replayed', () => {
  for (const [id, preset] of Object.entries(WEN4_PRESETS)) {
    const res = evaluateDeterministicWen4(preset.source);
    if (id !== 'c08') assert.doesNotMatch(res.overall_verdict, /^(定|闭|五态完备)/, id);
    assert.ok(!res.engine_mode.startsWith('LIVE'));
    for (const tr of res.transitions) {
      assert.ok(!['定', '闭'].includes(tr.delta_phi.verdict), `${id} ${tr.glyph}`);
      assert.notEqual(tr.delta_phi.precond_dag.status, '定', `${id} ${tr.glyph}`);
      assert.equal(tr.delta_phi.scale_deficit_rat === '-9990/1', false);
    }
    if (id !== 'c14') assert.equal(res.f5_report, null, `${id}: the coin table belongs to one example`);
  }
  assert.match(evaluateDeterministicWen4('').overall_verdict, /^未/);
  assert.match(evaluateDeterministicWen4(THEOREM).overall_verdict, /^未/);
  assert.match(evaluateDeterministicWen4(THEOREM.replace('毕。', '')).overall_verdict, /^缺/);
  assert.equal(evaluateDeterministicWen4('混并。').f5_report, null);
});

test('unknown gluing and unfinished runs stay unknown', () => {
  const edges = [{}, {}, {}];
  assert.match(advanceHolonomyWalk({ edges }, 2).status, /^未/);
  assert.match(advanceHolonomyWalk({ edges, twisted: true }, 2).status, /^悖/);
  const inter = evaluateIntersubjectiveMirror({
    shared_base_dims: ['底一'],
    agents: [{ agent_id: '甲', preserved_qi: ['底一'] }, { agent_id: '乙', preserved_qi: ['底一'] }],
  });
  assert.equal(inter.gluing_status, 'not_supplied');
  assert.doesNotMatch(inter.synthesized_wen4, /环贯/);
  const failed = annotateStatementFidelity({
    overall_verdict: '未（引擎未给可用结果）', engine_error: 'E-X',
    source_analysis: { theorem_names: ['甲'], statements: [], corpus_file: null },
  }, { files: {} });
  assert.match(failed.overall_verdict, /引擎未给/);
});

test('the frame badge is not green before anything ran', () => {
  const html = readFileSync(new URL('../web/wen4_workbench.html', import.meta.url), 'utf8');
  assert.doesNotMatch(html, /id="w4-frame-badge"[^>]*is-ok/);
});

// ---------------------------------------------------------------- living worker: core-7
test('core-7: no invented acceptance, no summary after a failure', async () => {
  const run = (reply) => runCore7Print({ input: { source: 'x' }, handleElab: async () => reply });
  const absent = await run({ ok: true });
  assert.match(absent.core7_asm, /Rust 核=未运行 ⇄ 自举文核=未运行/);
  assert.doesNotMatch(absent.core7_asm, /ACCEPTED/);
  const half = await run({ ok: true, rust_verdict: { code: 'ACCEPTED' } });
  assert.match(half.core7_asm, /Rust 核=ACCEPTED ⇄ 自举文核=未运行/);
  for (const reply of [null, {}, { ok: false, verdict: 'E-ELAB-TRAP', rust_verdict: null }, { ok: false, core7_asm: 'term' }]) {
    const res = await run(reply);
    assert.equal(res.ok, false);
    assert.equal(res.core7_asm, null);
    assert.ok(res.error);
    assert.match(core7DisplayText(res), /^未/);
  }
  assert.match(core7DisplayText({ ok: false, core7_asm: 'term' }), /^未/);
  assert.match(core7DisplayText(null, true), /^Not available/);
  assert.equal(core7DisplayText({ ok: true, core7_asm: 'term' }), 'term');
});

// ---------------------------------------------------------------- the older views
function fakeTree() {
  const make = (tag) => ({
    tag, children: [], className: '', textContent: '', style: {}, dataset: {},
    append(...c) { this.children.push(...c.filter(Boolean)); },
    replaceChildren(...c) { this.children = c; },
    setAttribute(k, v) { if (k === 'class') this.className = v; },
    addEventListener() {},
  });
  globalThis.document = {
    createElement: make, createElementNS: (_ns, tag) => make(tag),
    createTextNode: (textContent) => ({ textContent, children: [], className: '' }),
  };
  const all = (node) => [node, ...(node.children ?? []).flatMap(all)];
  const box = make('div');
  return { box, nodes: () => all(box), text: () => all(box).map((n) => n.textContent ?? (typeof n === 'string' ? n : '')).join('\n') };
}

test('older views: absent verdicts and step data are not green', () => {
  let tree = fakeTree();
  renderVisual(tree.box, 'audit', {});
  const audit = tree.nodes().find((n) => String(n.textContent).startsWith('Audit:'));
  assert.equal(audit.textContent, 'Audit: NO VERDICT');
  assert.match(audit.className, /warn/);

  tree = fakeTree();
  renderVisual(tree.box, 'trace', { schema: 'daoli-trace-v1', steps: [{}] });
  const dims = tree.nodes().filter((n) => /trace-dim-box/.test(n.className));
  assert.ok(dims.length > 0);
  assert.deepEqual(dims.filter((n) => /is-ok/.test(n.className)), []);

  tree = fakeTree();
  renderSelfProofTimeline(tree.box, { ok: true, steps: [] });
  assert.equal(tree.nodes().filter((n) => /is-ok/.test(n.className)).length, 0);
  assert.match(tree.text(), /本链未核成/);
});

test('older views: only a known positive verdict is green', () => {
  const badge = (verdict) => {
    const tree = fakeTree();
    renderVisual(tree.box, 'audit', { verdict });
    return tree.nodes().find((n) => String(n.textContent).startsWith('Audit:')).className;
  };
  for (const v of ['OPEN_LOCUS', 'UNDECIDED_BOUNDED', 'FUEL_EXHAUSTED', 'REJECTED', '未', '缺', 'ACCEPTEDish']) {
    assert.doesNotMatch(badge(v), /ok/, v);
  }
  assert.match(badge('ACCEPTED'), /ok/);
});

// ---------------------------------------------------------------- unified workbench
function fakePage() {
  const nodes = new Map();
  const make = () => ({
    children: [], events: {}, className: '', textContent: '', value: '', attrs: {},
    replaceChildren(...c) { this.children = c; },
    append(...c) { this.children.push(...c); },
    setAttribute(k, v) { this.attrs[k] = v; },
    addEventListener(type, fn) { this.events[type] = fn; },
  });
  globalThis.document = {
    createElement: make,
    createTextNode: (textContent) => ({ textContent, children: [], className: '' }),
    getElementById(id) {
      if (!nodes.has(id)) nodes.set(id, make());
      return nodes.get(id);
    },
  };
  const $ = globalThis.document.getElementById;
  const greens = (...ids) => ids.flatMap((id) => [$(id), ...$(id).children]).filter((n) => n.className.includes('is-ok'));
  return { $, greens, global: () => $('badge-global-verdict') };
}
const HEX = 'a'.repeat(64);
const chapter = { id: 'C', zh_label: '', en_label: '', stratum: 0, face_hex: HEX, root_hex: HEX, wall_bits: 0, dual_edition_verified: true, readings: [], fill_backs: [] };
const bundle = (...chapters) => ({ ok: true, schema: 'wen-general-bundle/v1', chapters });
const dong = {
  ok: true, schema: 'wen-dong-report/v1', verdict: 'DING', verdict_zh: '定', recheck_ok: true,
  item: { wall_bits: 0 }, drop: null, obligations: [], telescope: { entries: [] },
  checked: [{ face_hex: HEX, root_hex: HEX, wall_bits: 0, walls: [], stratum: 0, held: true }],
};
const without = (obj, key) => Object.fromEntries(Object.entries(obj).filter(([k]) => k !== key));

test('wall bits: only a stated zero is 理, and a self-reported one is not green', () => {
  assert.equal(wb.readWallBits(0), 0);
  for (const bad of [undefined, null, '0', 1.5, -1, 16, NaN]) assert.equal(wb.readWallBits(bad), null);
  const badge = (bits, opts) => {
    fakePage();
    const box = document.createElement();
    wb.renderWallBadges(box, bits, opts);
    return box.children[0];
  };
  assert.match(badge(0).className, /is-ok/);
  assert.match(badge(undefined).textContent, /未知/);
  assert.match(badge(undefined).className, /is-warn/);
  assert.match(badge(0, { selfReported: true }).textContent, /自报/);
  assert.doesNotMatch(badge(0, { selfReported: true }).className, /is-ok/);
});

test('compile: a fill-back that failed or was not reported is not green', () => {
  const page = fakePage();
  const fill = (verified) => ({ theorem_name: '甲', orig_name: '乙', gen_name: '丙', verified });
  for (const fill_backs of [[fill(false)], [fill(undefined)], [fill(true), fill(false)], undefined]) {
    wb.renderWenBundle(bundle({ ...chapter, fill_backs }));
    assert.doesNotMatch(page.global().className, /ok/, JSON.stringify(fill_backs));
  }
  wb.renderWenBundle(bundle({ ...chapter, fill_backs: [fill(true)] }));
  assert.match(page.global().className, /ok/);
});

test('compile: missing chapters or fields are not green', () => {
  const page = fakePage();
  wb.renderWenBundle(bundle(chapter));
  assert.match(page.global().className, /is-ok/);
  for (const bad of [
    bundle(), without(bundle(chapter), 'chapters'), without(bundle(chapter), 'ok'), { ok: false },
    ...['dual_edition_verified', 'wall_bits', 'face_hex', 'root_hex'].map((k) => bundle(without(chapter, k))),
  ]) {
    wb.renderWenBundle(bundle(chapter));
    wb.renderWenBundle(bad);
    assert.doesNotMatch(page.global().className, /is-ok/, JSON.stringify(bad));
    assert.equal(page.greens('wen-chapters').length, 0, JSON.stringify(bad));
  }
  wb.renderWenBundle(bundle({ ...chapter, readings: [{}], fill_backs: [{}] }));
  assert.equal(page.greens('wen-readings').length, 0);
});

test('analysis: 定 needs its recheck, witness, walls and obligation list', () => {
  const page = fakePage();
  wb.renderDongReport(dong);
  assert.match(page.global().className, /is-ok/);
  assert.equal(page.greens('dong-obligations').length, 1);
  for (const bad of [
    ...['recheck_ok', 'item', 'checked', 'obligations'].map((k) => without(dong, k)),
    { ...dong, checked: [] }, { ...dong, drop: { dropped: 3, class: 'Unused' } }, { ...dong, item: {} }, { ok: false },
  ]) {
    wb.renderDongReport(dong);
    wb.renderDongReport(bad);
    assert.doesNotMatch(page.global().className, /is-ok/, JSON.stringify(bad));
    assert.doesNotMatch(page.global().textContent, /^定/);
    assert.ok(!page.$('dong-verdict-badges').children.some((n) => n.textContent.startsWith('定')));
  }
  wb.renderDongReport(without(dong, 'obligations'));
  assert.equal(page.greens('dong-obligations').length, 0);
});

test('comparisons: missing fields give no agreement, and a failure resets the global badge', () => {
  const page = fakePage();
  const cmp = {
    ok: true, schema: 'wen-bundle-comparison/v1', same_faces: true, same_roots: true, surface_conventions_equal: true,
    kernel_identical_but_surface_divergent: false,
    notation_diffs: [], precedence_diffs: [], rule_diffs: [], implicit_diffs: [], import_diffs: [],
  };
  wb.renderWenCompare(cmp);
  assert.equal(page.greens('wen-diff-list').length, 1);
  for (const key of ['same_faces', 'same_roots', 'surface_conventions_equal', 'import_diffs']) {
    wb.renderWenCompare(without(cmp, key));
    assert.equal(page.greens('wen-diff-list').length, 0, key);
  }
  wb.renderWenDefComparison({ ok: true, schema: 'wen-def-comparison/v1', verdict: 'DING', subkind: 'AgreedOnSamplesOnly' });
  assert.equal(page.greens('wen-diff-badges', 'wen-diff-list').length, 0);
  for (const fail of [wb.renderWenCompare, wb.renderWenDefComparison]) {
    wb.renderWenBundle(bundle(chapter));
    fail({ ok: false, code: 'E-X' });
    assert.doesNotMatch(page.global().className, /is-ok/);
  }
});

test('a trap or an unreadable reply is 未, and the instance is not used again', () => {
  const page = fakePage();
  const bytes = (text) => new TextEncoder().encode(text);
  for (const [code, fn] of [
    ['E-WASM-TRAP', () => { throw new WebAssembly.RuntimeError('unreachable'); }],
    ['E-WASM-REPLY', () => bytes('{"ok":tr')],
    ['E-WASM-REPLY', () => new Uint8Array([0xff, 0xfe])],
    ['E-WASM-REPLY', () => bytes('null')],
  ]) {
    wb.invokers.native = fn;
    const res = wb.invokeJson('native', 1, {});
    assert.equal(res.ok, false);
    assert.equal(res.verdict_zh, '未');
    assert.equal(res.code, code);
    assert.match(res.message, /重新探测|刷新/);
    assert.equal(wb.invokers.native, null);
    assert.doesNotMatch(page.$('badge-native-wasm').className, /is-ok/);
    assert.equal(wb.invokeJson('native', 1, {}).code, 'WASM_NOT_LOADED');
  }
  wb.renderWenBundle(bundle(chapter));
  wb.runAirgap('verdict', 1, {});
  assert.doesNotMatch(page.global().className, /is-ok/);
});

test('airgap: booleans that were not returned are not green', () => {
  const page = fakePage();
  wb.invokers.verdict = () => new TextEncoder().encode('{"ok":true}');
  wb.runAirgap('verdict', 2, {});
  assert.equal(page.greens('airgap-badges').length, 0);
  assert.ok(page.$('airgap-badges').children.some((n) => n.textContent === 'taint_path=未返回'));
  wb.invokers.verdict = null;
});

test('analysis input: an unusable fuel or index is refused, not sent', () => {
  const build = (fuel, drop) => wb.buildDongPayload({ mode: 'gwen', source: 's', fuel: { value: fuel }, drop: { value: drop } });
  assert.deepEqual(build('5000', '').payload, { fuel: 5000, gwen_source: 's' });
  assert.deepEqual(build('5000', '3').payload, { fuel: 5000, gwen_source: 's', drop_entry: 3 });
  for (const [fuel, drop] of [['abc', ''], ['', ''], ['0', ''], ['1.5', ''], ['1e400', ''], ['5000', 'x'], ['5000', '-1']]) {
    assert.match(build(fuel, drop).error, /未运行/);
  }
  const badInput = { value: '', validity: { badInput: true } };
  assert.ok(wb.buildDongPayload({ mode: 'gwen', source: '', fuel: { value: '5' }, drop: badInput }).error);
});

test('page: editing an input, or changing mode or sample, ends the green state', async () => {
  const page = fakePage();
  const realFetch = globalThis.fetch;
  globalThis.fetch = async () => ({ ok: false });
  try { await wb.init(); } finally { globalThis.fetch = realFetch; }
  const reply = (obj) => () => new TextEncoder().encode(JSON.stringify(obj));
  const fire = (id, type) => page.$(id).events[type]();
  const wenGreen = () => page.greens('badge-global-verdict', 'wen-chapters', 'wen-diff-list').length;
  for (const [id, type] of [
    ['wen-source-a', 'input'], ['wen-source-b', 'input'], ['wen-def-samples', 'input'],
    ['btn-wen-load-g2', 'click'], ['btn-wen-load-g7', 'click'],
  ]) {
    wb.invokers.native = reply(bundle(chapter));
    fire('btn-wen-compile', 'click');
    assert.ok(wenGreen() >= 2, id);
    fire(id, type);
    assert.equal(wenGreen(), 0, id);
    assert.match(page.global().textContent, /过时/);
  }
  const dongGreen = () => page.greens('badge-global-verdict', 'dong-verdict-badges', 'dong-checked-list', 'dong-obligations').length;
  page.$('dong-fuel').value = '5000';
  for (const [id, type] of [['dong-wenz', 'input'], ['dong-item', 'input'], ['dong-fuel', 'input'], ['btn-dong-mode-wenz', 'click']]) {
    wb.invokers.native = reply(dong);
    fire('btn-dong-run', 'click');
    assert.ok(dongGreen() >= 3, id);
    fire(id, type);
    assert.equal(dongGreen(), 0, id);
  }
  fire('btn-dong-run', 'click');
  page.$('dong-fuel').value = 'abc';
  fire('btn-dong-run', 'click');
  assert.equal(dongGreen(), 0, 'a refused run must not leave the earlier result current');
  assert.match(page.$('dong-status').textContent, /未运行/);

  // An edit in one view leaves the result another view set.
  page.$('dong-fuel').value = '5000';
  fire('btn-dong-run', 'click');
  fire('wen-source-a', 'input');
  assert.match(page.global().className, /is-ok/);

  page.$('mirror-json').value = JSON.stringify({ receipt_id: 'r', wall_bits: 0, verdict: 'DING', verified: true });
  await wb.inspectMirrorReceipt();
  assert.equal(page.greens('mirror-badges').length, 0);
  page.$('mirror-json').value = 'null';
  await wb.inspectMirrorReceipt();
  assert.match(page.$('mirror-badges').children[0].textContent, /未/);
  wb.invokers.native = null;
});
