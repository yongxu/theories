// Headless E2E verification for PRC10 Path B+ Offline Browser IDE v2 (`daoli-wasm/web/`).
import assert from 'node:assert/strict';
import { existsSync, readFileSync } from 'node:fs';
import { execFileSync, spawn } from 'node:child_process';
import net from 'node:net';
import { fileURLToPath } from 'node:url';
import path from 'node:path';
import {
  createHandler,
  projectUnifiedSurface,
  selectCggOp,
  moduleEnvelope,
  instantiateBufferModule,
  buildInteractiveOverlayEntry,
  materializeOverlayToWen,
} from '../web/worker.mjs';
import { renderVisual } from '../web/viz.mjs';
import { examples, elabExamples, smtExamples, cggExamples } from '../web/examples.mjs';

assert.equal(process.versions.node.split('.')[0], '23', 'Use pinned Node 23');
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');

// 1. Copy WASMs + spec JSONs via copy_wasm.mjs when target/ exists, or verify pre-populated web/dist/
if (existsSync(path.join(root, 'target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm'))) {
  execFileSync(process.execPath, ['--no-maglev', path.join(root, 'web/copy_wasm.mjs')], { stdio: 'inherit' });
}
assert.ok(existsSync(path.join(root, 'web/dist/manifest.json')), 'web/dist/manifest.json must exist');
const manifest = JSON.parse(readFileSync(path.join(root, 'web/dist/manifest.json'), 'utf8'));
for (const req of [
  'daoli_core_wasm',
  'daoli_kernel_wasm',
  'daoli_stage0_wasm',
  'daoli_elab_wasm',
  'daoli_smt_wasm',
  'daoli_cgg_wasm',
]) {
  assert.ok(manifest[req]?.bytes > 1000, `manifest missing ${req}`);
  assert.match(manifest[req]?.sha256 ?? '', /^[0-9a-f]{64}$/, `manifest sha256 for ${req}`);
}
const distHover = JSON.parse(readFileSync(path.join(root, 'web/dist/hover_docs.json'), 'utf8'));
const distPkgs = JSON.parse(readFileSync(path.join(root, 'web/dist/kernel_packages.json'), 'utf8'));
assert.ok(Array.isArray(distHover.entries) && distHover.entries.length >= 80, 'dist/hover_docs.json copied');
assert.ok(Array.isArray(distPkgs.daoli_cgg_combinators) && distPkgs.daoli_cgg_combinators.length === 23, 'dist/kernel_packages.json copied');
console.log('PASS web/dist carries all 6 WASMs + hover_docs.json + kernel_packages.json');

// Verify worker.mjs exports and daoli_host ABI delegation
assert.equal(typeof createHandler, 'function');
assert.equal(typeof projectUnifiedSurface, 'function');
assert.equal(typeof selectCggOp, 'function');
assert.equal(typeof moduleEnvelope, 'function');
assert.equal(typeof instantiateBufferModule, 'function');
assert.equal(typeof buildInteractiveOverlayEntry, 'function');
assert.equal(typeof materializeOverlayToWen, 'function');
await assert.rejects(
  instantiateBufferModule(new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00])),
  /missing required/i,
  'instantiateBufferModule enforces daoli_host 4-export ABI',
);

const readDist = async (name) => new Uint8Array(readFileSync(path.join(root, 'web/dist', `${name}.wasm`)));
const handler = await createHandler(readDist);

// Mock DOM helper for viz.mjs verification
function withMockDom(fn) {
  const dispatched = [];
  const makeNode = (tag) => ({
    tagName: tag,
    attrs: {},
    children: [],
    textContent: '',
    value: '',
    selected: false,
    listeners: {},
    hidden: false,
    setAttribute(k, v) { this.attrs[k] = String(v); },
    append(...kids) { this.children.push(...kids); },
    replaceChildren(...kids) { this.children = [...kids]; },
    addEventListener(ev, cb) { this.listeners[ev] = cb; },
    dispatchEvent(ev) { dispatched.push(ev); return true; },
    get childElementCount() { return this.children.length; },
  });
  const collectText = (n) => [n.textContent, ...(n.children || []).map(collectText)].join('\n');
  const collectTags = (n, out = []) => { if (n.tagName) out.push(n.tagName); for (const c of n.children || []) collectTags(c, out); return out; };
  const findAll = (n, pred, out = []) => {
    if (pred(n)) out.push(n);
    for (const c of n.children || []) findAll(c, pred, out);
    return out;
  };
  globalThis.document = {
    createElement: (tag) => makeNode(tag),
    createElementNS: (_ns, tag) => makeNode(tag),
  };
  const prevCustomEvent = globalThis.CustomEvent;
  if (typeof globalThis.CustomEvent !== 'function') {
    globalThis.CustomEvent = class MockCustomEvent {
      constructor(type, init = {}) {
        this.type = type;
        this.detail = init.detail;
        this.bubbles = Boolean(init.bubbles);
      }
    };
  }
  try {
    return fn({ makeNode, collectText, collectTags, findAll, dispatched });
  } finally {
    delete globalThis.document;
    if (prevCustomEvent === undefined) delete globalThis.CustomEvent;
    else globalThis.CustomEvent = prevCustomEvent;
  }
}

// 2. Capability (A1): Portable DCERT v1.1 Verifier (op 4 / op 5 / op 6)
const kInfo = await handler({ tab: 'kernel_info' });
assert.equal(kInfo.ok, true);
assert.equal(kInfo.zero_wasi, true);
assert.ok(kInfo.ceilings?.max_steps >= 200_000_000, 'op 4 exposes ceilings');
assert.ok(kInfo.defaults?.max_alloc_bytes > 0, 'op 4 exposes defaults');

const sample = await handler({ tab: 'dcert_sample' });
assert.equal(sample.ok, true, 'dcert_sample generates valid S1 DCERT + goal');
assert.ok(sample.certificate.length > 12 && sample.goal.length > 12);

const toHex = (arr) => arr.map((b) => b.toString(16).padStart(2, '0')).join('');
const toB64 = (arr) => Buffer.from(arr).toString('base64');

const dcertHexOut = await handler({
  tab: 'dcert',
  input: {
    dcert: toHex(sample.certificate),
    goal: toHex(sample.goal),
    budgets: { max_steps: 200_000, max_alloc_bytes: 33_554_432 },
  },
});
assert.equal(dcertHexOut.ok, true, JSON.stringify(dcertHexOut));
assert.equal(dcertHexOut.verdict, 'ACCEPTED');
assert.equal(dcertHexOut.fw2_clean_s1, true);
assert.equal(dcertHexOut.kernel?.stratum, 'S1');
assert.equal(dcertHexOut.kernel?.sha256?.length, 64);
assert.ok(typeof dcertHexOut.kernel?.steps === 'number');
assert.ok(typeof dcertHexOut.kernel?.level_branches === 'number');
assert.ok(typeof dcertHexOut.kernel?.traversals === 'number');
assert.ok(typeof dcertHexOut.kernel?.alloc_bytes === 'number');
assert.ok(typeof dcertHexOut.kernel?.arena_used === 'number');
assert.equal(dcertHexOut.overall_certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS');

const dcertB64Out = await handler({
  tab: 'dcert',
  input: { dcert: toB64(sample.certificate), goal: toB64(sample.goal) },
});
assert.equal(dcertB64Out.ok, true);
assert.equal(dcertB64Out.kernel?.sha256, dcertHexOut.kernel?.sha256);

const dcertTinyBudget = await handler({
  tab: 'dcert',
  input: {
    dcert: sample.certificate,
    goal: sample.goal,
    budgets: { max_alloc_bytes: 16 },
  },
});
assert.equal(dcertTinyBudget.ok, false);
assert.equal(dcertTinyBudget.kernel?.code, 'E-LIMIT:MEMORY_BUDGET');

const tampered = [...sample.certificate];
tampered[tampered.length - 1] ^= 0xff;
const dcertTamper = await handler({
  tab: 'dcert',
  input: { dcert: tampered, goal: sample.goal },
});
assert.equal(dcertTamper.ok, false, 'tampered DCERT must be rejected by op 5');

const dcertExport = await handler({
  tab: 'dcert_export',
  input: { dcert: sample.certificate, budgets: dcertHexOut.budgets_applied },
});
assert.equal(dcertExport.ok, true, JSON.stringify(dcertExport));
assert.equal(dcertExport.fw2_clean_s1, true);
assert.match(dcertExport.lean4, /#print axioms sample_id_bool/);

withMockDom(({ makeNode, collectText, collectTags }) => {
  const box = makeNode('div');
  renderVisual(box, 'dcert', { ...dcertHexOut, lean4: dcertExport.lean4 });
  const txt = collectText(box);
  const tags = collectTags(box);
  assert.match(txt, /\[理 ⊢ Model Only\] \| \[验 ⊭ Not World \/ Not Reading\] \| \[独 ⊭ No Ought\]/);
  assert.match(txt, /ACCEPTED/);
  assert.match(txt, /FW2 Clean S1/);
  assert.match(txt, /level_branches:/);
  assert.match(txt, /arena_used:/);
  assert.match(txt, /Re-Export to 0-Axiom \.lean \(Op 6\)/);
  assert.ok(tags.includes('button') && tags.includes('pre'));
});
console.log('PASS Capability (A1): Portable DCERT v1.1 Verifier (op 4/5/6, hex/b64, budget ceiling & memory limit, FW2 clean-S1, viz.mjs receipt)');

// 3. Capability (A2): Alignment Guard Bus Replay (daoli-obs-v1)
const guardEnvelopeOp14 = {
  schema_version: 'daoli-obs-v1',
  stratum: 'S2',
  verdict: 'HOLD_WITHIN_WINDOW',
  overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
  loci: {
    obs: { attrs: { ready: true }, allowed: ['observe'], blocked: [] },
    tgt: { attrs: { open: true }, allowed: ['act'], blocked: [] },
  },
  couplings: [{ observer: 'obs', observed: 'tgt', fiber_map: [['open', true]], disturbance: [] }],
  unfolding_step: { preconditions_hold: true, mutated_loci: ['tgt'], observed_locus: 'obs', expected_step_admissible: true },
  trajectory: { nodes: ['q0', 'q1'], initial: 'q0', transitions: [['q0', 'q1'], ['q1', 'q1']], viable_nodes: ['q1'], captured_basin: [] },
};
const guardOut14 = await handler({ tab: 'guard', input: guardEnvelopeOp14 });
assert.equal(guardOut14.ok, true, JSON.stringify(guardOut14));
assert.equal(guardOut14.stratum, 'S2');
assert.equal(guardOut14.overall_certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS');
assert.equal(guardOut14.wasm_check?.engine, 'daoli_cgg_wasm');
assert.equal(guardOut14.wasm_check?.op, 14);
assert.equal(guardOut14.loci.length, 2);

const guardMonitorOut = await handler({
  tab: 'guard',
  input: {
    schema_version: 'daoli-obs-v1',
    stratum: 'S2',
    ...examples.monitor,
  },
});
assert.equal(guardMonitorOut.ok, false, 'REFUTED monitor envelope sets ok=false');
assert.equal(guardMonitorOut.verdict, 'REFUTED');
assert.equal(guardMonitorOut.wasm_check?.engine, 'daoli_core_wasm');
assert.equal(guardMonitorOut.wasm_check?.op, 4);
assert.equal(guardMonitorOut.overall_certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS');

const guardFloatReject = await handler({
  tab: 'guard',
  input: '{"schema_version":"daoli-obs-v1","stratum":"S2","reserve":0.5}',
});
assert.equal(guardFloatReject.ok, false);
assert.equal(guardFloatReject.verdict, 'COMPILE_ERROR:FLOAT_FORBIDDEN');

const guardEternalReject = await handler({
  tab: 'guard',
  input: { schema_version: 'daoli-obs-v1', stratum: 'S2', verdict: 'CERTIFIED', certify_eternal: true },
});
assert.equal(guardEternalReject.ok, false);
assert.equal(guardEternalReject.verdict, 'E-FW1-ETERNAL-PROMOTION');

withMockDom(({ makeNode, collectText, collectTags }) => {
  const box = makeNode('div');
  renderVisual(box, 'guard', guardOut14);
  const txt = collectText(box);
  const tags = collectTags(box);
  assert.match(txt, /\[理 ⊢ Model Only\]/);
  assert.match(txt, /NEVER_CERTIFIED_BY_FINITE_LOGS/);
  assert.match(txt, /Stratum: S2/);
  assert.ok(tags.includes('svg'), 'Guard replay renders UnfoldingState + Trajectory SVGs');
});
console.log('PASS Capability (A2): Alignment Guard Bus Replay (daoli-obs-v1, Op 14 + Core Op 4, float & FW1 rejection, SVG)');

// 4. Capability (B): Offline Rosetta & Kernel Explorer
const rosettaAll = await handler({ tab: 'rosetta', input: {} });
assert.equal(rosettaAll.ok, true);
assert.ok(rosettaAll.total_count >= 100, `expected >=100 Rosetta+Prelude entries, got ${rosettaAll.total_count}`);

for (const glyph of ['道', '理', '界', '盲', '抓', '当', '常', '如']) {
  const res = await handler({ tab: 'rosetta', input: { query: glyph } });
  assert.ok(res.match_count >= 1, `Rosetta search for ${glyph} must find >=1 entry`);
}
const dangRes = await handler({ tab: 'rosetta', input: { query: '当' } });
const dangEntry = dangRes.entries.find((e) => e.glyph === '当');
assert.ok(dangEntry?.splits?.length === 3, '当 exposes 3-way split (当@即/当@今/当@应)');
const changRes = await handler({ tab: 'rosetta', input: { query: '常' } });
const changEntry = changRes.entries.find((e) => e.glyph === '常');
assert.ok(changEntry?.splits?.length === 3, '常 exposes 3-way split (常@恒/常@频/常@纲)');
const ruRes = await handler({ tab: 'rosetta', input: { query: '如' } });
const ruEntry = ruRes.entries.find((e) => e.glyph === '如');
assert.match(ruEntry?.rule2_note ?? '', /依然未知/);

const band0 = await handler({ tab: 'rosetta', input: { band: '0' } });
assert.ok(band0.entries.length > 0 && band0.entries.every((e) => e.band === 0));
const band1 = await handler({ tab: 'rosetta', input: { band: '1' } });
assert.ok(band1.entries.length > 0 && band1.entries.every((e) => e.band === 1));
const stratumS3 = await handler({ tab: 'rosetta', input: { stratum: 'S3' } });
assert.ok(stratumS3.entries.length > 0 && stratumS3.entries.every((e) => e.stratum === 'S3'));

withMockDom(({ makeNode, collectText, collectTags }) => {
  const box = makeNode('div');
  renderVisual(box, 'rosetta', dangRes);
  const txt = collectText(box);
  const tags = collectTags(box);
  assert.match(txt, /Band 0: 1\.\.127/);
  assert.match(txt, /当@即/);
  assert.match(txt, /当@应/);
  assert.match(txt, /Copy Lean 文 snippet/);
  assert.match(txt, /Open in 语/);
  assert.ok(tags.includes('button'));
});
console.log('PASS Capability (B): Offline Rosetta & Kernel Explorer (道/理/界/盲/抓/当/常/如, 3-way splits, Rule 2, Bands 0/1, 3-grade status)');

// 5. Capability (C): Dual-Mode 语 · Semantic CGG (JSON Wire + Natural Chinese Op 15)
assert.equal(selectCggOp('抓栏杆不坠').op, 15, 'raw Chinese prose selects Op 15');
assert.equal(selectCggOp(cggExamples['Op 12 · S1 若开，则流 (SHAPE_AND_TAINT_CHECKED)']).op, 12);
assert.equal(selectCggOp(cggExamples['Op 13 · VerbSchema 抓 neutral S1 (SHAPE_AND_TAINT_CHECKED)']).op, 13);

const jsonWireRes = await handler({ tab: 'cgg', input: JSON.stringify(cggExamples['Op 12 · S1 若开，则流 (SHAPE_AND_TAINT_CHECKED)']) });
assert.equal(jsonWireRes.cgg_op, 12);
assert.equal(jsonWireRes.status, 'SHAPE_AND_TAINT_CHECKED');

const proseRes = await handler({ tab: 'cgg', input: '抓栏杆不坠' });
assert.equal(proseRes.cgg_op, 15);
assert.equal(proseRes.overall_certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS');
assert.ok(
  proseRes.mode === 'op15_live' || proseRes.mode === 'op15_capability_missing',
  `unexpected Op 15 dispatch mode: ${proseRes.mode}`,
);

// Verify viz.mjs renders Op 15 SPPF cards (4-Fate strip, Top-2 AMBIGUOUS_MULTI_PARSE, UNDECIDED_BUDGET_OVERFLOW, Guard 1 PROJECTED vs 界盲)
withMockDom(({ makeNode, collectText, collectTags }) => {
  const box = makeNode('div');
  const sppfSample = {
    cgg_op: 15,
    ok: true,
    status: 'AMBIGUOUS_MULTI_PARSE',
    verdict: 'AMBIGUOUS_MULTI_PARSE',
    stratum: 'S1',
    fate: 'PROJECTED',
    parse_count: 2,
    ambiguous_multi_parse: true,
    quotient_blindness_witnessed: false,
    blindness_obligations: [{ operator: '只看', target: '分数', witness_required: 'unfolding_fiber_collision' }],
    overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
    alternatives: [
      { rank: 1, cost: '1', ast_hash: 'aaa111', fate: 'PROJECTED', ast: { operator_kind: 'CARRIER', label: '读1', stratum: 'S1', const_id: 1 } },
      { rank: 2, cost: '2', ast_hash: 'bbb222', fate: 'INTACT', ast: { operator_kind: 'CARRIER', label: '读2', stratum: 'S1', const_id: 1 } },
    ],
  };
  renderVisual(box, 'cgg', sppfSample);
  const txt = collectText(box);
  const tags = collectTags(box);
  assert.match(txt, /\[理 ⊢ Model Only\] \| \[验 ⊭ Not World \/ Not Reading\] \| \[独 ⊭ No Ought\]/);
  assert.match(txt, /4-Fate Fiber-Chart Lattice/);
  assert.match(txt, /INTACT \(通 \/ 合\)/);
  assert.match(txt, /PROJECTED \(影 \/ 盲\)/);
  assert.match(txt, /SEVERED \(断 \/ 流变\)/);
  assert.match(txt, /OPEN_LOCUS \(开穴 \/ 依然未知\)/);
  assert.match(txt, /Reading #1/);
  assert.match(txt, /Reading #2/);
  assert.match(txt, /Lower Reading to Op 12/);
  assert.match(txt, /界盲 Witness Pending/);
  assert.ok(tags.includes('button'));

  renderVisual(box, 'cgg', {
    cgg_op: 15,
    ok: true,
    status: 'UNDECIDED_BUDGET_OVERFLOW',
    fate: 'INTACT',
    stratum: 'S1',
    budget_overflow: { span: [0, 12], limit: 256 },
    overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
  });
  assert.match(collectText(box), /UNDECIDED_BUDGET_OVERFLOW/);
  assert.match(collectText(box), /MAX_STATES_PER_SPAN = 256/);

  renderVisual(box, 'cgg', {
    cgg_op: 15,
    ok: false,
    mode: 'op15_capability_missing',
    op15_supported: false,
    verdict: 'OP15_NOT_IN_WASM_BINARY',
    message: 'Pre-Track-2B binary',
    overall_certification: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
  });
  assert.match(collectText(box), /Op 15 · Track 2B Pending in Binary/);
});
console.log(`PASS Capability (C): Dual-Mode 语 · Semantic CGG (Op 12 JSON Wire + Op 15 dispatch [${proseRes.mode}] + SPPF 4-Fate/Top-2/Overflow/Guard 1 UI)`);

// 5b. Row PRC11 Wave 2: Interactive OPEN_LOCUS overlay, Materialize to Wen, FW2 guard, Disambiguation Pin, & Substantiated Op 14
// Pure helper checks (0 floats, S2 default, FW2 client guard on S3/U lean_anchors, canonical Wen materialization)
const defaultEntry = buildInteractiveOverlayEntry({ glyph: '鲲', category: 'CARRIER' });
assert.equal(defaultEntry.glyph, '鲲');
assert.equal(defaultEntry.category, 'CARRIER');
assert.equal(defaultEntry.stratum, 'S2', 'omitted stratum defaults to S2');
assert.equal(defaultEntry.provenance, 'interactive_overlay');
assert.equal(defaultEntry.triggers_projected, false);
assert.equal('lean_anchors' in defaultEntry, false);

const s3OfferEntry = buildInteractiveOverlayEntry({ glyph: '仁', category: 'FW2_OFFER', stratum: 'S3' });
assert.equal(s3OfferEntry.stratum, 'S3');
assert.equal(s3OfferEntry.offer_tag, 'fw2:仁');
assert.equal('lean_anchors' in s3OfferEntry, false);

assert.throws(
  () => buildInteractiveOverlayEntry({ glyph: '仁', category: 'FW2_OFFER', stratum: 'S3', lean_anchors: ['Becoming.Fake'] }),
  /E-FW2-SMUGGLE/,
  'S3 entry with lean_anchors must be rejected by FW2 client guard',
);
assert.throws(
  () => buildInteractiveOverlayEntry({ glyph: '读乙', category: 'CARRIER', stratum: 'U', lean_anchors: 'Becoming.Fake' }),
  /E-FW2-SMUGGLE/,
  'U entry with lean_anchors must be rejected by FW2 client guard',
);
assert.throws(
  () => buildInteractiveOverlayEntry({ glyph: '鲲', category: 'CARRIER', role_frame: { weight: Number('1') / Number('2') } }),
  /Float values are forbidden/i,
  'floats forbidden in overlay helper',
);

assert.equal(materializeOverlayToWen([defaultEntry]), '[S2 CARRIER] 鲲者，物也。');
assert.equal(materializeOverlayToWen([s3OfferEntry]), '[S3 FW2_OFFER offer=fw2:仁] 仁者，愿也。');

// Live Op 15 round-trip 1: "鲲观乙" -> OPEN_LOCUS + open_locus_prompts -> interactive S2 CARRIER overlay -> resolves -> materializeOverlayToWen -> re-parse cleanly WITHOUT overlay
const kunOpen = await handler({ tab: 'cgg', input: '鲲观乙' });
assert.equal(kunOpen.cgg_op, 15);
assert.equal(kunOpen.mode, 'op15_live', 'live Wave 1 daoli_cgg_wasm exposes Op 15');
assert.equal(kunOpen.fate, 'OPEN_LOCUS');
assert.equal(kunOpen.has_open_locus, true);
assert.equal(kunOpen.status, 'UNDECIDED_UNMAPPED_YET');
assert.ok(Array.isArray(kunOpen.unmapped_glyphs) && kunOpen.unmapped_glyphs.includes('鲲'));
assert.ok(Array.isArray(kunOpen.open_locus_prompts) && kunOpen.open_locus_prompts.some((p) => p.glyph === '鲲' && p.default_stratum === 'S2'));

const kunOverlayEntry = buildInteractiveOverlayEntry({ glyph: '鲲', category: 'CARRIER' });
const kunResolved = await handler({
  tab: 'cgg',
  input: '鲲观乙',
  lexicon_overlay: { custom_entries: [kunOverlayEntry] },
});
assert.equal(kunResolved.cgg_op, 15);
assert.equal(kunResolved.ok, true, JSON.stringify(kunResolved));
assert.equal(kunResolved.has_open_locus, false, 'S2 CARRIER overlay resolves OPEN_LOCUS on 鲲观乙');
assert.equal(kunResolved.unmapped_glyphs.length, 0);
assert.equal(kunResolved.stratum, 'S2', 'S2 overlay stays in S2 (never silently promoted to S1)');

const materializedPrelude = materializeOverlayToWen([kunOverlayEntry]);
assert.equal(materializedPrelude, '[S2 CARRIER] 鲲者，物也。');
const materializedWen = `${materializedPrelude}\n鲲观乙`;
const kunMaterializedRes = await handler({ tab: 'cgg', input: materializedWen });
assert.equal(kunMaterializedRes.cgg_op, 15);
assert.equal(kunMaterializedRes.ok, true, JSON.stringify(kunMaterializedRes));
assert.equal(kunMaterializedRes.has_open_locus, false, 'materialized Wen re-parses cleanly WITHOUT overlay');
assert.equal(kunMaterializedRes.unmapped_glyphs.length, 0);
assert.equal(kunMaterializedRes.stratum, 'S2');

// Live Op 15 round-trip 2: Downgrade "义" to S1 via overlay -> rejected with E-FW2-SMUGGLE / REJECTED_FW2
const yiDowngradeRes = await handler({
  tab: 'cgg',
  input: '律推义',
  lexicon_overlay: { custom_entries: [{ glyph: '义', category: 'CARRIER', stratum: 'S1' }] },
});
assert.equal(yiDowngradeRes.cgg_op, 15);
assert.equal(yiDowngradeRes.ok, false);
assert.equal(yiDowngradeRes.status, 'REJECTED_FW2');
assert.equal(yiDowngradeRes.kernel_admissible, false);
assert.ok(Array.isArray(yiDowngradeRes.error_codes) && yiDowngradeRes.error_codes.includes('E-FW2-SMUGGLE'));

// Live Op 15 round-trip 3: Ambiguous Chinese sentence -> disambiguation_pin promotes chosen ast_hash while preserving parse_count >= 2 & all alternatives
const ambigSentence = '甲者，非甲观乙与彼也';
const ambigBase = await handler({ tab: 'cgg', input: ambigSentence });
assert.equal(ambigBase.cgg_op, 15);
assert.equal(ambigBase.ok, true);
assert.equal(ambigBase.status, 'AMBIGUOUS_MULTI_PARSE');
assert.equal(ambigBase.ambiguous_multi_parse, true);
assert.ok(ambigBase.parse_count >= 2, `expected parse_count >= 2, got ${ambigBase.parse_count}`);
assert.ok(Array.isArray(ambigBase.alternatives) && ambigBase.alternatives.length >= 2);
const secondAlt = ambigBase.alternatives[1];
assert.ok(typeof secondAlt.ast_hash === 'string' && secondAlt.ast_hash.length > 0);

const ambigPinned = await handler({
  tab: 'cgg',
  input: ambigSentence,
  disambiguation_pin: { ast_hash: secondAlt.ast_hash },
});
assert.equal(ambigPinned.cgg_op, 15);
assert.equal(ambigPinned.ok, true);
assert.equal(ambigPinned.pinned_ast_hash, secondAlt.ast_hash);
assert.equal(ambigPinned.parse_count, ambigBase.parse_count, 'pinning preserves parse_count (Rule 2 honesty)');
assert.equal(ambigPinned.ambiguous_multi_parse, true, 'pinning preserves ambiguous_multi_parse');
assert.equal(ambigPinned.alternatives.length, ambigBase.alternatives.length, 'pinning preserves all alternatives');
assert.deepEqual(ambigPinned.ast, secondAlt.ast, 'pinning promotes chosen alternative to primary ast');

// Interactive OPEN_LOCUS & Disambiguation viz.mjs controls & event dispatch checks
withMockDom(({ makeNode, collectText, findAll, dispatched }) => {
  const box = makeNode('div');
  renderVisual(box, 'cgg', kunOpen, { overlayEntries: [] });
  const txt = collectText(box);
  assert.match(txt, /Interactive OPEN_LOCUS & Lexicon Overlay/);
  assert.match(txt, /鲲 · 依然未知/);
  assert.match(txt, /Apply & Re-check/);
  assert.match(txt, /Materialize to Wen \(一键写回文\)/);
  const catSelect = findAll(box, (n) => n.tagName === 'select' && n.attrs['data-role'] === 'category' && n.attrs['data-glyph'] === '鲲')[0];
  const stratumSelect = findAll(box, (n) => n.tagName === 'select' && n.attrs['data-role'] === 'stratum' && n.attrs['data-glyph'] === '鲲')[0];
  assert.ok(catSelect && stratumSelect, 'category & stratum selects rendered for 鲲');
  assert.equal(stratumSelect.value, 'S2', 'stratum select defaults to S2');
  const catOptions = catSelect.children.map((o) => o.value);
  for (const c of ['CARRIER', 'PRED', 'VERB_ACTION', 'DO_INTERVENE', 'OBSERVE', 'PROPERTY', 'UNMAPPED_YET']) {
    assert.ok(catOptions.includes(c), `category select includes ${c}`);
  }
  const applyBtn = findAll(box, (n) => n.tagName === 'button' && n.attrs['data-action'] === 'apply-overlay')[0];
  assert.ok(applyBtn && typeof applyBtn.listeners.click === 'function');
  applyBtn.listeners.click();
  const applyEv = dispatched.find((ev) => ev.type === 'daoli:cgg-apply-overlay');
  assert.ok(applyEv, 'Apply & Re-check emits daoli:cgg-apply-overlay');
  assert.equal(applyEv.detail.entries[0].glyph, '鲲');
  assert.equal(applyEv.detail.entries[0].stratum, 'S2');

  const matBtn = findAll(box, (n) => n.tagName === 'button' && n.attrs['data-action'] === 'materialize-wen')[0];
  assert.ok(matBtn && typeof matBtn.listeners.click === 'function');
  matBtn.listeners.click();
  const matEv = dispatched.find((ev) => ev.type === 'daoli:cgg-materialize-wen');
  assert.ok(matEv, 'Materialize to Wen emits daoli:cgg-materialize-wen');

  // Disambiguation pin controls
  renderVisual(box, 'cgg', ambigPinned, { pinnedAstHash: secondAlt.ast_hash });
  const pinTxt = collectText(box);
  assert.match(pinTxt, /PINNED/);
  assert.match(pinTxt, new RegExp(secondAlt.ast_hash));
  assert.match(pinTxt, /Pin Reading/);
  const pinBtns = findAll(box, (n) => n.tagName === 'button' && n.attrs['data-action'] === 'pin-reading');
  assert.ok(pinBtns.length >= 2, 'renders Pin Reading button for each alternative');
  pinBtns[0].listeners.click();
  const pinEv = dispatched.find((ev) => ev.type === 'daoli:cgg-pin-reading');
  assert.ok(pinEv && pinEv.detail.ast_hash === ambigBase.alternatives[0].ast_hash);
});

// Live Op 14 substantiated worker round-trip (support_flows + fiber_map/DynamicFiberSplit + target_branch + independent/caller goal_sha256)
const op14SubBase = {
  schema_version: 'cgg-wall3-v1',
  stratum: 'S1',
  emit_goal_dcert: true,
  export_lean: true,
  claim_non_disturbance: false,
  target_branch: 'open_future',
  theorem_targets: [
    'thm_unfolding_step',
    'thm_conditional_non_disturbance',
    'thm_open_future_or_capture',
  ],
  loci: [{ id: 'soil' }, { id: 'tgt' }, { id: 'obs' }],
  support_flows: [
    { locus: 'soil', reserve_before: '3/2', supply: '1/3', draw: '5/6', floor: 1 },
  ],
  couplings: [{
    observer: 'obs',
    observed: 'tgt',
    fiber_map: [['s0', 'o_same'], ['s1', 'o_same'], ['s2', 'o_diff']],
    step_relation: [['s0', 's0'], ['s1', 's2'], ['s2', 's2']],
    disturbance: [],
  }],
  unfolding_step: { verb: '生', preconditions_hold: true, expected_step_admissible: true },
  trajectory: {
    nodes: ['q0', 'q1', 'q2'],
    initial: 'q0',
    transitions: [['q0', 'q1'], ['q1', 'q2'], ['q2', 'q2']],
    viable_nodes: ['q2'],
    captured_basin: [],
  },
};
const op14SubOk = await handler({ tab: 'cgg', input: op14SubBase });
assert.equal(op14SubOk.cgg_op, 14);
assert.equal(op14SubOk.ok, true, JSON.stringify(op14SubOk));
assert.equal(op14SubOk.status, 'FINITE_MODEL_PROPERTY_PROVED');
assert.equal(op14SubOk.disturbance_branch, 'fiber_split_witness');
assert.equal(op14SubOk.open_future_branch, 'open_future');
assert.equal(op14SubOk.independent_goal_sha256?.length, 64);
assert.match(op14SubOk.lean4 ?? '', /FlowBudgetHolds/);
assert.match(op14SubOk.lean4 ?? '', /OpenFutureWitness/);

const callerGoalMap = Object.fromEntries(op14SubOk.theorems.map((t) => [t.name, t.goal_dcert]));
const op14SubCaller = await handler({
  tab: 'cgg',
  input: { ...op14SubBase, emit_goal_dcert: false, export_lean: false, goal_dcerts: callerGoalMap },
});
assert.equal(op14SubCaller.ok, true, JSON.stringify(op14SubCaller));
assert.equal(op14SubCaller.goal_origin, 'caller');
assert.equal(op14SubCaller.independent_goal_sha256, op14SubOk.independent_goal_sha256);
assert.equal(op14SubCaller.caller_goal_sha256, op14SubOk.independent_goal_sha256);
assert.equal(op14SubCaller.caller_goal_verified, true);

const op14CapRes = await handler({
  tab: 'cgg',
  input: {
    schema_version: 'cgg-wall3-v1',
    stratum: 'S1',
    export_lean: true,
    target_branch: 'capture',
    theorem_targets: ['thm_open_future_or_capture'],
    loci: [{ id: 'tgt' }],
    couplings: [],
    trajectory: {
      nodes: ['q0', 'q1', 'q2'],
      initial: 'q0',
      transitions: [['q0', 'q1'], ['q1', 'q0'], ['q2', 'q2']],
      viable_nodes: ['q2'],
      captured_basin: ['q0', 'q1'],
    },
  },
});
assert.equal(op14CapRes.ok, true, JSON.stringify(op14CapRes));
assert.equal(op14CapRes.open_future_branch, 'post_fixed_capture');
assert.match(op14CapRes.lean4 ?? '', /CaptureWitness/);

const op14FlowDepleted = await handler({
  tab: 'cgg',
  input: {
    schema_version: 'cgg-wall3-v1',
    stratum: 'S1',
    theorem_targets: ['thm_unfolding_step'],
    loci: [{ id: 'soil' }],
    support_flows: [{ locus: 'soil', reserve_before: '1/2', supply: '1/3', draw: '2/3', floor: '1/2' }],
    unfolding_step: { verb: '生', preconditions_hold: true, expected_step_admissible: true },
  },
});
assert.equal(op14FlowDepleted.ok, false);
assert.ok(Array.isArray(op14FlowDepleted.error_codes) && op14FlowDepleted.error_codes.includes('E-CGG-SUPPORT-FLOW-DEPLETED'));

withMockDom(({ makeNode, collectText }) => {
  const box = makeNode('div');
  renderVisual(box, 'cgg', op14SubCaller);
  const txt = collectText(box);
  assert.match(txt, /Op 14 Substantiated Witnesses & Goal Hash Provenance/);
  assert.match(txt, /FlowBudgetHolds: HOLDS/);
  assert.match(txt, /DynamicFiberSplit: WITNESSED \(fiber_split_witness\)/);
  assert.match(txt, /OpenFutureWitness \(open_future\)/);
  assert.match(txt, /target_branch: open_future/);
  assert.match(txt, /independent_goal_sha256:/);
  assert.match(txt, /caller_goal_sha256:/);
  assert.match(txt, /caller_goal_verified: true/);

  renderVisual(box, 'cgg', op14CapRes);
  assert.match(collectText(box), /CaptureWitness \(post_fixed_capture\)/);

  renderVisual(box, 'cgg', op14FlowDepleted);
  assert.match(collectText(box), /FlowBudgetHolds: DEPLETED/);
});
console.log('PASS PRC11 Wave 2: Interactive OPEN_LOCUS overlay + Materialize to Wen + FW2 义 downgrade reject + Ambiguous pin + Substantiated Op 14');

// 6. Backwards compatibility & strict CSP / zero-CDN static check
const indexHtml = readFileSync(path.join(root, 'web/index.html'), 'utf8');
const vizMjs = readFileSync(path.join(root, 'web/viz.mjs'), 'utf8');
const appMjs = readFileSync(path.join(root, 'web/app.mjs'), 'utf8');
const workerMjs = readFileSync(path.join(root, 'web/worker.mjs'), 'utf8');

for (const id of ['tab-elab', 'tab-surface', 'tab-referee', 'tab-smt', 'tab-monitor', 'tab-stage0', 'tab-cgg', 'tab-rosetta']) {
  assert.match(indexHtml, new RegExp(`id="${id}"`), `index.html preserves ${id}`);
}
for (const mode of ['referee', 'audit', 'dcert', 'guard']) {
  assert.match(indexHtml, new RegExp(`<option value="${mode}"`), `#referee-mode includes ${mode}`);
}
const usersPathRe = new RegExp('/' + 'Users/');
for (const [fname, txt] of [['index.html', indexHtml], ['viz.mjs', vizMjs], ['app.mjs', appMjs], ['worker.mjs', workerMjs]]) {
  assert.doesNotMatch(txt, usersPathRe, `${fname} has zero local user path leaks`);
}
for (const [fname, txt] of [['viz.mjs', vizMjs], ['app.mjs', appMjs], ['worker.mjs', workerMjs]]) {
  assert.doesNotMatch(txt, /https?:\/\/(?!www\.w3\.org\/2000\/svg)/i, `${fname} has zero external URLs`);
  assert.doesNotMatch(txt, /\.innerHTML\s*=/, `${fname} avoids innerHTML`);
}
assert.doesNotMatch(vizMjs, /['"]style['"]\s*:/, 'viz.mjs avoids inline style attributes');
assert.doesNotMatch(indexHtml, /\sstyle=/i, 'index.html avoids inline style attributes');
assert.match(indexHtml, /http-equiv="Content-Security-Policy" content="default-src 'self';/);
assert.doesNotMatch(indexHtml, /(?:src|href)=["']?(?:https?:)?\/\//i);
assert.equal(/^\s*import\s+[^;]*['"]node:/m.test(workerMjs), false, 'worker.mjs has zero static node:* imports');

// 7. Verify serve_local.mjs serves new dist JSONs + web assets under strict CSP
const port = await new Promise((resolve, reject) => {
  const probe = net.createServer();
  probe.on('error', reject);
  probe.listen(0, '127.0.0.1', () => {
    const p = probe.address().port;
    probe.close(() => resolve(p));
  });
});
const srv = spawn(process.execPath, ['--no-maglev', path.join(root, 'web/serve_local.mjs')], {
  env: { ...process.env, PORT: String(port) },
  stdio: ['ignore', 'pipe', 'pipe'],
});
try {
  await new Promise((resolve, reject) => {
    const t = setTimeout(() => reject(new Error('serve_local timeout')), 5000);
    srv.stdout.on('data', (d) => {
      if (d.toString().includes(String(port))) { clearTimeout(t); resolve(); }
    });
    srv.on('exit', (code) => { clearTimeout(t); reject(new Error(`serve_local exited ${code}`)); });
  });
  for (const asset of ['/', '/app.mjs', '/worker.mjs', '/viz.mjs', '/dist/manifest.json', '/dist/hover_docs.json', '/dist/kernel_packages.json', '/dist/daoli_kernel_wasm.wasm']) {
    const resp = await fetch(`http://127.0.0.1:${port}${asset}`);
    assert.equal(resp.status, 200, `GET ${asset}`);
    const csp = resp.headers.get('content-security-policy') || '';
    assert.match(csp, /default-src 'self'/);
    await resp.arrayBuffer();
  }
  console.log('PASS serve_local.mjs serves all Path B+ IDE v2 assets with strict CSP');
} finally {
  srv.kill('SIGTERM');
}

// Verify existing core v1 tabs still work through the upgraded worker
assert.equal((await handler({ tab: 'elab', input: elabExamples['Modus Ponens (文 1.0)'] })).verdict, 'PROVED_DUAL_REFEREE_OK');
assert.equal((await handler({ tab: 'smt', input: smtExamples['Exact Rational QF_LRA'] })).status, 'SAT');
assert.equal((await handler({ tab: 'referee', input: examples.referee })).kernel?.ok, true);
console.log('PASS PRC10 Path B+ Offline Browser IDE v2 E2E');
