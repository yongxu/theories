import assert from 'node:assert/strict';
import { existsSync, readFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { renderSexprBundle, renderWenCompare } from '../web/workbench.mjs';
import {
  instantiateBufferModule,
  scanZeroFloatWasm,
  validateContractModule,
} from '../runtime/daoli_host.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const wenRoot = path.resolve(__dirname, '..');

const candidates = [
  path.join(wenRoot, 'target/wasm32-unknown-unknown/release/daoli_wen_native_wasm.wasm'),
  path.join(wenRoot, 'web/dist/daoli_wen_native_wasm.wasm'),
];
const wasmPath = candidates.find((p) => existsSync(p));
assert.ok(
  wasmPath,
  `Missing daoli_wen_native_wasm.wasm (checked ${candidates.join(', ')})`,
);

const wasmBytes = new Uint8Array(readFileSync(wasmPath));
assert.ok(wasmBytes.length > 0, 'WASM binary must be non-empty');

// Strict 0-import / 0-float / 4-export buffer ABI contract via daoli_host.mjs
scanZeroFloatWasm(wasmBytes, 'daoli_wen_native_wasm.wasm');
await validateContractModule(wasmBytes, {
  label: 'daoli_wen_native_wasm.wasm',
  strictExports: true,
});
const invoke = await instantiateBufferModule(wasmBytes, {
  label: 'daoli_wen_native_wasm.wasm',
  strictExports: true,
});
const decoder = new TextDecoder('utf-8', { fatal: true });

function callJson(op, payload) {
  const input = typeof payload === 'string' ? payload : JSON.stringify(payload);
  const out = invoke(op, input);
  assert.ok(out.length > 0, `Op ${op} returned empty buffer`);
  return JSON.parse(decoder.decode(out));
}

// Op 0: info
const info = callJson(0, '');
assert.equal(info.ok, true);
assert.equal(info.kernel, 'daoli-wen-native-wasm');
assert.equal(info.zero_imports, true);
assert.equal(info.zero_floats, true);

// Op 1: compile_general (real general Classical Chinese input)
const draftA = `
篇 G2-CH1 「二联」 「TwoOps」。
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
定读 = 不结合。
定义 联法|sandwich (f : 数 → 数) (g : 数 → 数) : 数 → 数 := (x : 数) ↦ f (g (f x))。
记法 中缀 〔f〕 夹 〔g〕 := 联法 〔f〕 〔g〕。
记法 中缀 〔f〕 绕 〔g〕 := 联法 〔f〕 〔g〕。
定读 夹 左结合。
定读 绕 右结合。
定读 夹 先于 =。
定读 绕 先于 =。
`;
const draftB = `
篇 G2-CH1 「二联」 「TwoOps」。
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
定读 = 不结合。
定义 联法|sandwich (f : 数 → 数) (g : 数 → 数) : 数 → 数 := (x : 数) ↦ f (g (f x))。
记法 中缀 〔f〕 夹 〔g〕 := 联法 〔f〕 〔g〕。
记法 中缀 〔f〕 绕 〔g〕 := 联法 〔f〕 〔g〕。
定读 夹 右结合。
定读 绕 左结合。
定读 夹 先于 =。
定读 绕 先于 =。
`;

const bundle = callJson(1, { source: draftA });
assert.equal(bundle.ok, true, JSON.stringify(bundle));
assert.equal(bundle.schema, 'wen-general-bundle/v1');
assert.match(bundle.surface_conventions_sha256, /^[0-9a-f]{64}$/);
assert.match(bundle.verbatim_source_sha256, /^[0-9a-f]{64}$/);
assert.ok(Array.isArray(bundle.chapters) && bundle.chapters.length === 1);
const ch = bundle.chapters[0];
assert.match(ch.face_hex, /^[0-9a-f]{64}$/);
assert.match(ch.root_hex, /^[0-9a-f]{64}$/);
assert.equal(typeof ch.wall_bits, 'number');
assert.equal(ch.wall_bits & 0xf0, 0, 'upper 4 wall bits must stay clear');
assert.equal(ch.dual_edition_verified, true);

// Op 1 must run the same derived-rule audit as the native compiler.
const deadPremise = `
篇 G6D。 引 通用记法。
律曰 假借前提|ignores_hyp (n : 数) (h : 空) : n = n 证 := let tmp : 空 := h in (@ 同反 1) 数 n。
`;
assert.equal(callJson(1, { source: deadPremise }).ok, true);
const rejectedRule = callJson(1, { source: deadPremise + '推曰 伪推 依 假借前提。' });
assert.equal(rejectedRule.code, 'E-GEN-RULE-UNUSED-HYP', JSON.stringify(rejectedRule));

// Op 2: compare_bundles (G2 drift even when FaceId & RootId match)
const cmp = callJson(2, { source_a: draftA, source_b: draftB });
assert.equal(cmp.ok, true, JSON.stringify(cmp));
assert.equal(cmp.schema, 'wen-bundle-comparison/v1');
assert.equal(cmp.same_faces, true);
assert.equal(cmp.same_roots, true);
assert.equal(cmp.surface_conventions_equal, false);
assert.equal(cmp.kernel_identical_but_surface_divergent, true);
assert.ok(Array.isArray(cmp.precedence_diffs) && cmp.precedence_diffs.length > 0);
assert.notEqual(cmp.surface_conventions_sha256_a, cmp.surface_conventions_sha256_b);

// Feed Op 2 into the actual comparison panel. A convention match alone says
// nothing about a changed definition, and every returned difference should show.
function comparisonRows(result) {
  const nodes = new Map();
  const makeNode = () => ({
    children: [],
    replaceChildren() { this.children = []; },
    append(...children) { this.children.push(...children); },
  });
  globalThis.document = {
    createElement: makeNode,
    getElementById(id) {
      if (!nodes.has(id)) nodes.set(id, makeNode());
      return nodes.get(id);
    },
  };
  try {
    renderWenCompare(result);
    return nodes.get('wen-diff-list').children;
  } finally {
    delete globalThis.document;
  }
}
const changed = callJson(2, { source_a: draftA, source_b: draftA.replace('f (g (f x))', 'f (g x)') });
assert.equal(changed.surface_conventions_equal, true);
assert.equal(changed.same_roots, false);
const changedRows = comparisonRows(changed);
assert.ok(changedRows.some((row) => row.textContent.includes('核指纹不同')));
assert.ok(changedRows.every((row) => !row.className.includes('is-ok')));
const law = '篇 G2。 律曰 getP (P : 理境) (h : P) (q : P) : P 证 := ';
const changedProof = callJson(2, { source_a: law + 'h。', source_b: law + 'q。' });
assert.equal(changedProof.same_faces, true);
assert.equal(changedProof.same_roots, false);
assert.equal(changedProof.surface_conventions_equal, true);
assert.ok(comparisonRows(changedProof).every((row) => !row.className.includes('is-ok')));
const identical = callJson(2, { source_a: draftA, source_b: draftA });
assert.ok(comparisonRows(identical).some((row) => row.className.includes('is-ok')));
const explicit = '篇 G2。 定义 idfn (A : Type 0) (x : A) : A := x。';
const implicit = '篇 G2。 引 通用记法。 定义 idfn {A : Type 0} (x : A) : A := x。';
const drift = callJson(2, { source_a: explicit, source_b: implicit });
assert.equal(drift.kernel_identical_but_surface_divergent, true);
assert.ok(drift.implicit_diffs.length && drift.import_diffs.length);
const driftRows = comparisonRows(drift);
for (const diff of [...drift.implicit_diffs, ...drift.import_diffs]) {
  assert.ok(driftRows.some((row) => row.textContent === diff), diff);
}

// Op 3: compare_definitions (AgreedOnSamplesOnly -> "WEI", never "DING" or "QUE")
const g7Doc = `
篇 G7-CMP 「两人各造一字辨同异」 「CompareIndependentDefs」。
定义 倍甲|dbl_a (n : 数) : 数 := 数加 n n。
定义 倍甲同|dbl_a2 (n : 数) : 数 := 数加 n n。
定义 倍乙|dbl_b (n : 数) : 数 :=
  析 n 归 (λ (_ : 数) => 数) {
    | 数零 () => 0
    | 数继 (k _ih) =>
      析 k 归 (λ (_ : 数) => 数) {
        | 数零 () => 0
        | 数继 (m _ih2) => 数加 (数继 (数继 m)) (数继 (数继 m))
      }
  }。
`;
const defSample = callJson(3, {
  source_a: g7Doc,
  name_a: '倍甲',
  name_b: '倍乙',
  samples: [['0'], ['2']],
});
assert.equal(defSample.ok, true, JSON.stringify(defSample));
assert.equal(defSample.schema, 'wen-def-comparison/v1');
assert.equal(defSample.verdict, 'WEI');
assert.equal(defSample.verdict_zh, '未');
assert.equal(defSample.subkind, 'AgreedOnSamplesOnly');
assert.equal(defSample.tested_count, 2);

const defEq = callJson(3, {
  source_a: g7Doc,
  name_a: '倍甲',
  name_b: '倍甲同',
  samples: [],
});
assert.equal(defEq.ok, true);
assert.equal(defEq.verdict, 'DING');
assert.equal(defEq.subkind, 'DefinitionallyEquivalent');

const defDiv = callJson(3, {
  source_a: g7Doc,
  name_a: '倍甲',
  name_b: '倍乙',
  samples: [['0'], ['2'], ['1']],
});
assert.equal(defDiv.ok, true);
assert.equal(defDiv.verdict, 'BEI');
assert.equal(defDiv.subkind, 'WitnessedDivergence');
assert.equal(defDiv.witness, '1');

// Op 4: dong_ask_recheck (4-state Verdict + Checked + obligations)
const wenz = `(子 DONG-S1|"懂移一"|"DONG-S1"
(出 律 藏 冗设|redundant_premise (理)
  ([P : 理境] [Q : 理境] [hp : P] [hq : Q]) : P := hp)
)`;

const dongIdle = callJson(4, { wenz_source: wenz, drop_entry: 3, fuel: 5000000 });
assert.equal(dongIdle.ok, true, JSON.stringify(dongIdle));
assert.equal(dongIdle.schema, 'wen-dong-report/v1');
assert.equal(dongIdle.source_kind, 'wenz');
assert.equal(dongIdle.verdict, 'DING');
assert.equal(dongIdle.verdict_zh, '定');
assert.equal(dongIdle.recheck_ok, true);
assert.equal(dongIdle.drop.class, 'Unused');
assert.ok(Array.isArray(dongIdle.checked) && dongIdle.checked.length === 1);
assert.match(dongIdle.checked[0].face_hex, /^[0-9a-f]{64}$/);
assert.match(dongIdle.checked[0].root_hex, /^[0-9a-f]{64}$/);
assert.equal(typeof dongIdle.checked[0].wall_bits, 'number');
assert.equal(typeof dongIdle.checked[0].held, 'boolean');

const dongUsed = callJson(4, { wenz_source: wenz, drop_entry: 2, fuel: 5000000 });
assert.equal(dongUsed.ok, true, JSON.stringify(dongUsed));
assert.equal(dongUsed.source_kind, 'wenz');
assert.equal(dongUsed.verdict, 'WEI');
assert.equal(dongUsed.verdict_zh, '未');
assert.equal(dongUsed.recheck_ok, true);
assert.equal(dongUsed.drop.class, 'ProofOnly');
assert.ok(dongUsed.drop.hole_count >= 1);
assert.ok(Array.isArray(dongUsed.obligations) && dongUsed.obligations.length >= 1);
assert.ok(Array.isArray(dongUsed.checked) && dongUsed.checked.length === 1, 'residual law witness checked');

const dongStmt = callJson(4, { wenz_source: wenz, drop_entry: 0, fuel: 5000000 });
assert.equal(dongStmt.ok, true, JSON.stringify(dongStmt));
assert.equal(dongStmt.source_kind, 'wenz');
assert.equal(dongStmt.verdict, 'WEI');
assert.equal(dongStmt.drop.class, 'InStatement');
assert.ok(dongStmt.obligations.length >= 1);

// Op 4 with gwen_source (General Wen compiled via GeneralSession::with_bootstrap -> Store -> daoli_wen_dong)
const gwenDong = `篇 DONG-G1 「懂移一」 「RedundantPremise」。
律曰 冗设|redundant_premise (P : 理境) (Q : 理境) (hp : P) (hq : Q) : P 证 := hp。`;

const gwenIdle = callJson(4, { gwen_source: gwenDong, drop_entry: 3, fuel: 5000000 });
assert.equal(gwenIdle.ok, true, JSON.stringify(gwenIdle));
assert.equal(gwenIdle.schema, 'wen-dong-report/v1');
assert.equal(gwenIdle.source_kind, 'gwen');
assert.equal(gwenIdle.verdict, 'DING');
assert.equal(gwenIdle.verdict_zh, '定');
assert.equal(gwenIdle.recheck_ok, true);
assert.equal(gwenIdle.drop.class, 'Unused');
assert.ok(Array.isArray(gwenIdle.checked) && gwenIdle.checked.length === 1);

const gwenUsed = callJson(4, { gwen_source: gwenDong, drop_entry: 2, fuel: 5000000 });
assert.equal(gwenUsed.ok, true, JSON.stringify(gwenUsed));
assert.equal(gwenUsed.source_kind, 'gwen');
assert.equal(gwenUsed.verdict, 'WEI');
assert.equal(gwenUsed.verdict_zh, '未');
assert.equal(gwenUsed.recheck_ok, true);
assert.equal(gwenUsed.drop.class, 'ProofOnly');
assert.ok(gwenUsed.drop.hole_count >= 1);
assert.ok(Array.isArray(gwenUsed.obligations) && gwenUsed.obligations.length >= 1);
assert.ok(Array.isArray(gwenUsed.checked) && gwenUsed.checked.length === 1);

const gwenByIdx = callJson(4, {
  gwen_source: gwenDong,
  chapter_index: 0,
  item_index: 0,
  drop_entry: 0,
  fuel: 5000000,
});
assert.equal(gwenByIdx.ok, true, JSON.stringify(gwenByIdx));
assert.equal(gwenByIdx.source_kind, 'gwen');
assert.equal(gwenByIdx.verdict, 'WEI');
assert.equal(gwenByIdx.drop.class, 'InStatement');
assert.equal(gwenByIdx.recheck_ok, true);

// Static checks on workbench.{html,mjs,css}
const wbHtml = readFileSync(path.join(wenRoot, 'web/workbench.html'), 'utf8');
const wbMjs = readFileSync(path.join(wenRoot, 'web/workbench.mjs'), 'utf8');
const wbCss = readFileSync(path.join(wenRoot, 'web/workbench.css'), 'utf8');

for (const [name, src] of [
  ['workbench.html', wbHtml],
  ['workbench.mjs', wbMjs],
  ['workbench.css', wbCss],
]) {
  assert.doesNotMatch(src, /https?:\/\//i, `${name} must not reference external URLs`);
}
assert.doesNotMatch(wbMjs, /\binnerHTML\b|\bouterHTML\b|document\.write/i, 'workbench.mjs must not use unsafe DOM sinks');
assert.doesNotMatch(
  wbMjs,
  /return\s+['"]GROUNDED['"]|:\s*['"]GROUNDED['"]|return\s+['"]定['"]|\|\|\s*['"]定['"]|\|\|\s*['"]GROUNDED['"]/,
  'workbench.mjs must not contain hardcoded GROUNDED/定 fallback',
);
assert.match(wbMjs, /UNVERIFIED_PREVIEW/, 'workbench.mjs must default to explicit UNVERIFIED_PREVIEW');
assert.match(wbMjs, /WASM 未加载/, 'workbench.mjs must show WASM 未加载 when absent');
for (const slug of [
  'reading', 'revision', 'use', 'citations', 'write', 'method',
  'reason', 'trace', 'words', 'letters', 'across', 'art',
]) {
  assert.match(wbMjs, new RegExp(`slug:\\s*'${slug}'`), `specimens drawer missing ${slug}`);
}
assert.doesNotMatch(wbHtml, /\sstyle=/i, 'workbench.html must have zero inline style attributes');
assert.match(wbHtml, /id="btn-dong-mode-gwen"/, 'View 2 must include .gwen mode toggle');
assert.match(wbHtml, /id="btn-dong-mode-wenz"/, 'View 2 must include .wenz mode toggle');
assert.match(wbHtml, /id="tab-loop"/, 'workbench.html must include View 5 tab-loop');
assert.match(wbHtml, /id="view-loop"/, 'workbench.html must include View 5 view-loop');
assert.match(wbMjs, /payload\.gwen_source/, 'workbench.mjs must send gwen_source to Op 4');

// Op 5: Pure Rust WASM Situation Review Loop
assert.ok(info.ops.includes(5), 'info.ops must advertise OP_SITUATION_LOOP (5)');
assert.ok(info.ops.includes(6), 'info.ops must advertise OP_COMPILE_SEXPR (6)');

const loopBei = callJson(5, {
  schema: 'wen-situation-loop-request/v1',
  gwen_sources: [
    '篇 WB-BEI 「主」 「WbBei」。\n律曰 无隔宣称|wb_u (P : 理境) (hSafe : P) : P 证 := hSafe。',
    '篇 WB-CNT 「反」 「WbCnt」。\n律曰 反无隔宣称|wb_r (h : ∀ (P : 理境), P) : 空 证 := h 空。',
  ],
  dong: { law: '无隔宣称', drop_idx: 1, counter_item: '反无隔宣称', expressed_premises: ['P'] },
  chain_steps: [
    { step_id: 's1', verbal_label: 'local', pre_conditions: ['b'], post_conditions: ['local'] },
    { step_id: 's2', verbal_label: 'durable', pre_conditions: ['no_write_closure'], post_conditions: ['durable'] },
  ],
  vortex: {
    seeds: ['pressure'],
    edges: [['pressure', 'capture'], ['capture', 'governance_anchor']],
    anchor: 'governance_anchor',
  },
});
assert.equal(loopBei.ok, true, JSON.stringify(loopBei));
assert.equal(loopBei.verdict, 'BEI');
assert.equal(loopBei.zone, 'HARD_FLOOR_BREACH');
assert.equal(loopBei.execution_permitted, false);
assert.equal(loopBei.dong.ablation_bei.certified, true);
assert.equal(loopBei.rehearsal_store_unchanged, true);
assert.deepEqual(loopBei.vortex.minimal_edge_cut_to_restore, [['pressure', 'capture']]);

const loopPos = callJson(5, {
  schema: 'wen-situation-loop-request/v1',
  gwen_sources: [
    '篇 WB-BEI 「主」 「WbBei」。\n律曰 无隔宣称|wb_u (P : 理境) (hSafe : P) : P 证 := hSafe。',
    '篇 WB-POS 「伪」 「WbPos」。\n立据 伪反例|wb_pos 壁 (验) : (∀ (P : 理境), P) → 空。',
  ],
  dong: { law: '无隔宣称', drop_idx: 1, counter_item: '伪反例' },
});
assert.equal(loopPos.dong.ablation_bei.certified, false);
assert.match(loopPos.dong.ablation_bei.error, /Body::Posited/);

const loopQue = callJson(5, {
  schema: 'wen-situation-loop-request/v1',
  gwen_sources: [
    '篇 WB-QUE 「纤」 「WbQue」。\n定义 双境皆安|wb_bs : 理境 := ∀ (b : 然否), (@ 同 1) 然否 b 真然。',
    '篇 WB-WIT 「双」 「WbWit」。\n律曰 非皆安|wb_n1 (h : ∀ (b : 然否), (@ 同 1) 然否 b 真然) : 空 证 := 真异假 ((@ 同对 1) 然否 假然 真然 (h 假然))。\n律曰 非皆危|wb_n2 (h : ∀ (b : 然否), (((@ 同 1) 然否 b 真然) → 空)) : 空 证 := h 真然 ((@ 同反 1) 然否 真然)。',
  ],
  fiber_split: {
    kernel_split: { claim_item: '双境皆安', context_len: 1, pos_item: '非皆危', neg_item: '非皆安' },
    worlds: [
      { id: 'w1', window_obs: ['g:s'], features: { recharge: 'active' }, safe: true },
      { id: 'w2', window_obs: ['g:s'], features: { recharge: 'depleted' }, safe: false },
    ],
    deadline: { kind: 'declared', last_safe_step: 1, irreversible_action: 'expand', current_step: 1 },
  },
  action: { action_type: 'edit_docs', target: 'd.md', reversible: true, user_confirmed: true },
});
assert.equal(loopQue.verdict, 'QUE', JSON.stringify(loopQue));
assert.equal(loopQue.zone, 'SLIPPERY_LIGHTHOUSE');
assert.equal(loopQue.execution_permitted, false);
assert.equal(loopQue.fiber_split.kernel_que.certified, true);
assert.equal(loopQue.fiber_split.kernel_que.recheck_witnesses, 2);

const loopYuanOpen = callJson(5, {
  schema: 'wen-situation-loop-request/v1',
  gwen_sources: ['篇 WB-DING 「守」 「WbDing」。\n律曰 守恒律|wb_keep (P : 理境) (hp : P) : P 证 := hp。'],
  yuan_frontier: {
    candidates: [
      { label: 'pure_li', item_name: '守恒律', missing_obligations: 1, generality_rank: 2 },
      { label: 'yan_ok', wall_bits: 1, missing_obligations: 0, generality_rank: 1 },
    ],
  },
});
assert.equal(loopYuanOpen.zone, 'NORMATIVE_OPEN');
assert.equal(loopYuanOpen.execution_permitted, false);

const loopDing = callJson(5, {
  schema: 'wen-situation-loop-request/v1',
  gwen_sources: ['篇 WB-DING 「守」 「WbDing」。\n律曰 守恒律|wb_keep (P : 理境) (hp : P) : P 证 := hp。'],
  dong: { law: '守恒律', expressed_premises: ['P', 'hp'] },
  action: { action_type: 'read_file', target: 'x.md', reversible: true, user_confirmed: true },
});
assert.equal(loopDing.verdict, 'DING');
assert.equal(loopDing.zone, 'FREE_INTERIOR_SILENT');
assert.equal(loopDing.execution_permitted, true);

const idxHtml = readFileSync(path.join(wenRoot, 'web/index.html'), 'utf8');
assert.match(idxHtml, /href="\.\/workbench\.html"/, 'index.html must link to ./workbench.html');
assert.doesNotMatch(idxHtml, /\sstyle=/i, 'index.html must have zero inline style attributes');

const serveLocal = readFileSync(path.join(wenRoot, 'web/serve_local.mjs'), 'utf8');
assert.match(serveLocal, /pathname==='\/'\?'index\.html':pathname/, 'serve_local.mjs must keep GET / serving index.html');
assert.match(serveLocal, /Unified Workbench: http:\/\/127\.0\.0\.1:\$\{port\}\/workbench\.html/, 'serve_local.mjs must print Unified Workbench URL');

// Op 6: OP_COMPILE_SEXPR (Lisp+算子 Benchmark A parity, Benchmark B 5 audits, Red-Card rejection)
const benchASexpr = readFileSync(path.join(wenRoot, 'examples/sexpr/finite_log.swen'), 'utf8');
const elegantGwen = readFileSync(path.join(wenRoot, 'examples/general/elegant_showcase.gwen'), 'utf8');
const gwenCh0 = callJson(1, { source: elegantGwen }).chapters[0];
const sexprA = callJson(6, { src: benchASexpr, include_expand: true, include_ast: true, include_wen_zh: true });
assert.equal(sexprA.ok, true, JSON.stringify(sexprA));
assert.equal(sexprA.schema, 'wen-sexpr-bundle/v1');
assert.equal(sexprA.surface, 'sexpr');
assert.equal(sexprA.face_hex, gwenCh0.face_hex, 'Op 6 FaceId must match Op 1 .gwen bitwise');
assert.equal(sexprA.root_hex, gwenCh0.root_hex, 'Op 6 RootId must match Op 1 .gwen bitwise');
assert.equal(sexprA.dual_edition_verified, true);
assert.equal(sexprA.wall_bits, 0);
assert.equal(typeof sexprA.rendered_wen_zh, 'string');
assert.match(sexprA.rendered_wen_zh, /篇 DAO-FINITELOG-CLEAN/);
assert.match(sexprA.rendered_wen_zh, /律曰 分裂纵险轨\|splitPassesBad/);
assert.equal(sexprA.roundtrip_hash_verified, true);

// Op 6 with surface: "wen_zh" (compile Classical Chinese skin back to bitwise-identical hashes)
const sexprAWen = callJson(6, {
  src: sexprA.rendered_wen_zh,
  surface: 'wen_zh',
  include_expand: true,
  include_ast: true,
  include_wen_zh: true,
});
assert.equal(sexprAWen.ok, true, JSON.stringify(sexprAWen));
assert.equal(sexprAWen.surface, 'wen_zh');
assert.equal(sexprAWen.face_hex, gwenCh0.face_hex, 'Op 6 wen_zh FaceId must match Op 1 .gwen bitwise');
assert.equal(sexprAWen.root_hex, gwenCh0.root_hex, 'Op 6 wen_zh RootId must match Op 1 .gwen bitwise');
assert.equal(sexprAWen.wall_bits, 0);
assert.equal(sexprAWen.dual_edition_verified, true);
assert.equal(sexprAWen.roundtrip_hash_verified, true);
assert.equal(sexprAWen.rendered_wen_zh, sexprA.rendered_wen_zh, 'canonical wen_zh re-print must be idempotent');

const benchBSexpr = readFileSync(path.join(wenRoot, 'examples/sexpr/alignment_loop.swen'), 'utf8');
const sexprB = callJson(6, { src: benchBSexpr, include_expand: false, include_ast: true });
assert.equal(sexprB.ok, true, JSON.stringify(sexprB));
assert.equal(sexprB.store_rehearsal_invariant, true);
assert.equal(sexprB.closed_loop_verdict.verdict, 'BEI');
assert.equal(sexprB.closed_loop_verdict.execution_permitted, false);
assert.equal(sexprB.audit_reports.length, 5);
assert.equal(sexprB.roundtrip_hash_verified, true);

const queSexpr = readFileSync(path.join(wenRoot, 'examples/sexpr/scenario_que_probe.swen'), 'utf8');
const sexprQue = callJson(6, { src: queSexpr, include_expand: false, include_ast: false });
assert.equal(sexprQue.ok, true, JSON.stringify(sexprQue));
assert.equal(sexprQue.closed_loop_verdict.verdict, 'QUE');
assert.equal(sexprQue.audit_reports[0].que_certified, true);
assert.equal(sexprQue.audit_reports[0].que_recheck_witnesses, 2);
assert.equal(sexprQue.roundtrip_hash_verified, true);

const dynSexpr = readFileSync(path.join(wenRoot, 'examples/sexpr/dynamics_yun.swen'), 'utf8');
const sexprDyn = callJson(6, { src: dynSexpr, include_expand: false, include_ast: false, include_wen_zh: true });
assert.equal(sexprDyn.ok, true, JSON.stringify(sexprDyn));
assert.equal(sexprDyn.wall_bits, 8);
assert.equal(sexprDyn.dual_edition_verified, true);
assert.equal(sexprDyn.roundtrip_hash_verified, true);
assert.match(sexprDyn.rendered_wen_zh, /壁/);
assert.match(sexprDyn.rendered_wen_zh, /运/);

const sexprDynWen = callJson(6, {
  src: sexprDyn.rendered_wen_zh,
  surface: 'wen_zh',
  include_expand: false,
  include_ast: false,
  include_wen_zh: true,
});
assert.equal(sexprDynWen.ok, true, JSON.stringify(sexprDynWen));
assert.equal(sexprDynWen.surface, 'wen_zh');
assert.equal(sexprDynWen.face_hex, sexprDyn.face_hex);
assert.equal(sexprDynWen.root_hex, sexprDyn.root_hex);
assert.equal(sexprDynWen.wall_bits, 8);
assert.equal(sexprDynWen.dual_edition_verified, true);
assert.equal(sexprDynWen.roundtrip_hash_verified, true);

const sexprBad = callJson(6, { src: '(算 (空壳 x y) x)' });
assert.equal(sexprBad.ok, false);
assert.equal(sexprBad.code, 'E-OP-UNUSED-SLOT');
assert.equal(sexprBad.operator, '空壳');
assert.equal(sexprBad.slot, 'y');

const sexprBadPositWen = callJson(6, {
  src: '篇 BAD-P 「假理」 「BadP」。\n立据 壁 理 伪理 : 理境。',
  surface: 'wen_zh',
});
assert.equal(sexprBadPositWen.ok, false);
assert.equal(sexprBadPositWen.code, 'E-OP-POSIT-UNDER-LI');

// Exercise renderSexprBundle DOM rendering for rendered_wen_zh and roundtrip_hash_verified badge
{
  const nodes = new Map();
  const makeNode = () => ({
    children: [],
    className: '',
    textContent: '',
    setAttribute() {},
    replaceChildren(...children) { this.children = [...children]; },
    append(...children) { this.children.push(...children); },
  });
  globalThis.document = {
    createElement: makeNode,
    createTextNode: (t) => ({ textContent: String(t) }),
    getElementById(id) {
      if (!nodes.has(id)) nodes.set(id, makeNode());
      return nodes.get(id);
    },
  };
  try {
    renderSexprBundle(sexprAWen);
    assert.equal(nodes.get('wen-rendered-wen-zh').textContent, sexprAWen.rendered_wen_zh);
    const badgeTexts = nodes.get('wen-diff-badges').children.map((n) => n.textContent);
    assert.ok(
      badgeTexts.some((t) => t.includes('roundtrip_hash_verified=true')),
      `expected roundtrip_hash_verified badge, got: ${JSON.stringify(badgeTexts)}`,
    );
  } finally {
    delete globalThis.document;
  }
}

const wbHtmlSexpr = readFileSync(path.join(wenRoot, 'web/workbench.html'), 'utf8');
assert.match(wbHtmlSexpr, /btn-wen-mode-sexpr/, 'workbench.html must have S-expr toggle button');
assert.match(wbHtmlSexpr, /btn-wen-mode-wen-zh/, 'workbench.html must have Wen-Zh 3rd syntax mode toggle button');
assert.match(wbHtmlSexpr, /btn-wen-sexpr-parity/, 'workbench.html must have Op 6 parity button');
assert.match(wbHtmlSexpr, /btn-wen-sexpr-roundtrip/, 'workbench.html must have S-expr <-> Wen-Zh roundtrip button');
assert.match(wbHtmlSexpr, /wen-rendered-wen-zh/, 'workbench.html must have rendered_wen_zh panel');
assert.doesNotMatch(wbHtmlSexpr, /\sstyle=/i, 'workbench.html must have zero inline style attributes');

const wbMjsSexpr = readFileSync(path.join(wenRoot, 'web/workbench.mjs'), 'utf8');
assert.match(wbMjsSexpr, /rendered_wen_zh/, 'workbench.mjs must render rendered_wen_zh');
assert.match(wbMjsSexpr, /roundtrip_hash_verified/, 'workbench.mjs must display WASM roundtrip_hash_verified');
assert.doesNotMatch(wbMjsSexpr, /innerHTML/i, 'workbench.mjs must have zero innerHTML');

console.log(
  `PASS test_unified_workbench: wasm=${wasmBytes.length} B, 0-import, 0-float, strict 4-export ABI, Ops 0..6 + static UI checks OK`,
);
