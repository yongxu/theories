// Headless E2E verification for PRC10 Path B+ Offline Browser IDE v2 (`daoli-wasm/web/`).
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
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
} from '../web/worker.mjs';
import { renderVisual } from '../web/viz.mjs';
import { examples, elabExamples, smtExamples, cggExamples } from '../web/examples.mjs';

assert.equal(process.versions.node.split('.')[0], '23', 'Use pinned Node 23');
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');

// 1. Copy WASMs + spec JSONs via copy_wasm.mjs and verify web/dist/
execFileSync(process.execPath, [path.join(root, 'web/copy_wasm.mjs')], { stdio: 'inherit' });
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
await assert.rejects(
  instantiateBufferModule(new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00])),
  /missing required/i,
  'instantiateBufferModule enforces daoli_host 4-export ABI',
);

const readDist = async (name) => new Uint8Array(readFileSync(path.join(root, 'web/dist', `${name}.wasm`)));
const handler = await createHandler(readDist);

// Mock DOM helper for viz.mjs verification
function withMockDom(fn) {
  const makeNode = (tag) => ({
    tagName: tag,
    attrs: {},
    children: [],
    textContent: '',
    listeners: {},
    hidden: false,
    setAttribute(k, v) { this.attrs[k] = String(v); },
    append(...kids) { this.children.push(...kids); },
    replaceChildren(...kids) { this.children = [...kids]; },
    addEventListener(ev, cb) { this.listeners[ev] = cb; },
    dispatchEvent() { return true; },
    get childElementCount() { return this.children.length; },
  });
  const collectText = (n) => [n.textContent, ...(n.children || []).map(collectText)].join('\n');
  const collectTags = (n, out = []) => { if (n.tagName) out.push(n.tagName); for (const c of n.children || []) collectTags(c, out); return out; };
  globalThis.document = {
    createElement: (tag) => makeNode(tag),
    createElementNS: (_ns, tag) => makeNode(tag),
  };
  try {
    return fn({ makeNode, collectText, collectTags });
  } finally {
    delete globalThis.document;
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
const srv = spawn(process.execPath, [path.join(root, 'web/serve_local.mjs')], {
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
