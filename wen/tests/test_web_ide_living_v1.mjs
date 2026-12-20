// Headless E2E verification for the Chinese-Primary 3-Screen Living Workbench (`daoli-wasm/web/`).
// Verifies: 3 primary screens, Audit Workbench 9-tab toggle preservation, live 5-step browser
// self-proof (stage2==stage3, wen-sitop/fallback, dual-kernel, Wall-4 Sort(u+1)+Diagonal.gap_unsaid,
// 1-bit tamper rejection), interactive `若...` hidden-variable toggles, strict S2 vs S1 epistemic
// separation, pure-local Open Mirror `feedback.jsonl` export, zero banned internal codenames on
// primary views, and strict offline CSP (`default-src 'self'`).
import assert from 'node:assert/strict';
import { execFileSync, spawn } from 'node:child_process';
import { readFileSync } from 'node:fs';
import net from 'node:net';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { createHandler } from '../web/worker.mjs';
import {
  buildFeedbackEntry,
  resolveInitialLang,
  renderCompareVerdict,
  renderSingleAbduceCard,
  renderSelfProofTimeline,
  renderScriptureChapter,
  renderSeedScreen,
} from '../web/living_workbench.mjs';
import {
  REPO_LAYOUT,
  UI_I18N,
  MOTHER_SCRIPTURE_CHAPTERS,
  getOpenMirrorSnippets,
} from '../web/living_content.mjs';

assert.equal(process.versions.node.split('.')[0], '23', 'Use pinned Node 23');
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');

const FROZEN_KERNEL_BYTES = 178251;
const FROZEN_KERNEL_SHA256 = '18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9';

// 1. Copy WASMs + self_proof_assets.json via copy_wasm.mjs and verify frozen kernel untouched
execFileSync(process.execPath, ['--no-maglev', path.join(root, 'web/copy_wasm.mjs')], { stdio: 'inherit' });
const manifest = JSON.parse(readFileSync(path.join(root, 'web/dist/manifest.json'), 'utf8'));
assert.equal(manifest.daoli_kernel_wasm.bytes, FROZEN_KERNEL_BYTES, 'frozen kernel byte length untouched');
assert.equal(manifest.daoli_kernel_wasm.sha256, FROZEN_KERNEL_SHA256, 'frozen kernel SHA-256 untouched');

const readDist = async (name) => new Uint8Array(readFileSync(path.join(root, 'web/dist', `${name}.wasm`)));
const readDistJson = async (fname) => {
  try {
    return JSON.parse(readFileSync(path.join(root, 'web/dist', fname), 'utf8'));
  } catch {
    return null;
  }
};
const handler = await createHandler(readDist, { readJson: readDistJson });

// 2. Screen 1: Dual-expression comparison, strict S2 vs L1 separation, interactive `若...` toggles, 1-bit tamper
const goldenDoc = await readDistJson('wenli_sitop_golden_v1.json');
const gv01 = goldenDoc?.vectors?.find((v) => v.id === 'GV01_jieze_vs_rl_proxy_drain') || null;
assert.ok(gv01, 'Native E2E requires the curated graphs. Missing-engine coverage lives in test_living_reconsider.mjs.');
const drainPreset = gv01;
const cmpProse = await handler({
  tab: 'sitop_compare',
  input: {
    preset_id: drainPreset.id,
    left_prose: drainPreset.left_prose,
    right_prose: drainPreset.right_prose,
    left_sketch: drainPreset.left_sketch,
    right_sketch: drainPreset.right_sketch,
    sketch_origin: 'S2_UNTRUSTED_SKETCH',
    active_toggles: {},
    preset_meta: drainPreset,
  },
});
assert.equal(cmpProse.ok, true);
assert.equal(cmpProse.verdict, 'OPERATOR_ISOMORPHIC');
assert.equal(cmpProse.sketch_origin, 'S2_UNTRUSTED_SKETCH');
assert.notEqual(cmpProse.trust_badge, 'VERIFIED_S1_DUAL_KERNEL', 'Prose-derived comparison MUST NEVER wear S1 badge');
assert.equal(cmpProse.trust_badge, 'S2_UNTRUSTED_SKETCH');
assert.equal(cmpProse.overall_certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS');

const cmpL1 = await handler({
  tab: 'sitop_compare',
  input: {
    preset_id: drainPreset.id,
    left_sketch: drainPreset.left_sketch,
    right_sketch: drainPreset.right_sketch,
    sketch_origin: 'L1_NATIVE_WEN',
    active_toggles: {},
    preset_meta: drainPreset,
  },
});
assert.equal(cmpL1.ok, true);
assert.equal(cmpL1.verdict, 'OPERATOR_ISOMORPHIC');
assert.equal(cmpL1.sketch_origin, 'L1_NATIVE_WEN');
assert.equal(cmpL1.trust_badge, 'VERIFIED_S1_DUAL_KERNEL');
assert.equal(cmpL1.dual_kernel_agree, true);
assert.match(cmpL1.dcert_sha256 ?? '', /^[0-9a-f]{64}$/);

// Interactive `若...` toggle flips verdict live (GV01 supply=4 -> FIBER_SPLIT_HOMONYM; GV03 n_takers=1 -> OPERATOR_ISOMORPHIC)
{
  const cmpToggleSplit = await handler({
    tab: 'sitop_compare',
    input: {
      preset_id: gv01.id,
      left_sketch: gv01.left_sketch,
      right_sketch: gv01.right_sketch.replace(/补\s*\d+/, '补 4'),
      sketch_origin: 'S2_UNTRUSTED_SKETCH',
      active_toggles: { supply: '4' },
      preset_meta: gv01,
    },
  });
  assert.equal(cmpToggleSplit.verdict, 'FIBER_SPLIT_HOMONYM');
  assert.equal(cmpToggleSplit.trust_badge, 'S2_UNTRUSTED_SKETCH', 'Prose-derived toggle split must respect S2 ceiling');
  assert.equal(cmpToggleSplit.layer_badges?.skeleton_relation, 'COUNTEREXAMPLE_EVAL_VERIFIED');
  assert.ok(cmpToggleSplit.counterexample_witness?.sigma_star, 'Toggle split emits evaluable σ*');
  assert.equal(cmpToggleSplit.counterexample_witness.left_val, true);
  assert.equal(cmpToggleSplit.counterexample_witness.right_val, false);

  const cmpToggleSplitL1 = await handler({
    tab: 'sitop_compare',
    input: {
      preset_id: gv01.id,
      left_sketch: gv01.left_sketch,
      right_sketch: gv01.right_sketch.replace(/补\s*\d+/, '补 4'),
      sketch_origin: 'L1_NATIVE_WEN',
      active_toggles: { supply: '4' },
      preset_meta: gv01,
    },
  });
  assert.equal(cmpToggleSplitL1.verdict, 'FIBER_SPLIT_HOMONYM');
  assert.equal(cmpToggleSplitL1.trust_badge, 'COUNTEREXAMPLE_EVAL_VERIFIED');

  const gv03 = goldenDoc.vectors.find((v) => v.id === 'GV03_single_vs_multi_agent_shared_bay');
  const cmpHorizon = await handler({
    tab: 'sitop_compare',
    input: {
      preset_id: gv03.id,
      left_sketch: gv03.left_sketch,
      right_sketch: gv03.right_sketch,
      sketch_origin: 'S2_UNTRUSTED_SKETCH',
      active_toggles: {},
      preset_meta: gv03,
    },
  });
  assert.equal(cmpHorizon.verdict, 'SAME_CORE_SHIFTED_HORIZON');
  assert.ok(cmpHorizon.horizon_delta, 'Horizon shift reports ΔH');
  const cmpSame = await handler({
    tab: 'sitop_compare',
    input: {
      preset_id: gv03.id,
      left_sketch: gv03.left_sketch,
      right_sketch: gv03.left_sketch,
      active_toggles: { n_takers: '1' },
      sketch_origin: 'L1_NATIVE_WEN',
    },
  });
  assert.equal(cmpSame.verdict, 'OPERATOR_ISOMORPHIC');
  assert.equal(cmpSame.trust_badge, 'S2_UNTRUSTED_SKETCH', 'A checked box cannot promote S2 graph assumptions');
  assert.equal(cmpSame.horizon_delta, null);

  // The native evaluator collapses a missing variable into false. Neither
  // a missing B variable nor the omitted A conditions are a counterexample.
  const gv04 = goldenDoc.vectors.find((v) => v.id === 'GV04_strict_refinement_intact_anchored_chain');
  const door = '境 场。器 门。者 人。人 抓 门。';
  for (const pair of [
    { preset_id: gv04.id, left_sketch: gv04.left_sketch, right_sketch: gv04.right_sketch },
    { left_sketch: door + '必 甲。', right_sketch: door + '必 乙。' },
  ]) {
    const missing = await handler({ tab: 'sitop_compare', input: { ...pair, sketch_origin: 'L1_NATIVE_WEN' } });
    assert.equal(missing.status, 'witness');
    assert.equal(missing.verdict, 'OPEN_LOCUS');
    assert.equal(missing.counterexample_witness, null);
    assert.equal(missing.dcert_sha256, undefined);
  }
  const gv09 = goldenDoc.vectors.find((v) => v.id === 'GV09_vacuity_bot_iso_bot_trap');
  const cmpVac = await handler({
    tab: 'sitop_compare',
    input: {
      preset_id: gv09.id,
      left_sketch: gv09.left_sketch,
      right_sketch: gv09.right_sketch,
      sketch_origin: 'L1_NATIVE_WEN',
      active_toggles: {},
      preset_meta: gv09,
    },
  });
  assert.equal(cmpVac.verdict, 'OPEN_LOCUS');
  assert.equal(cmpVac.open_subcode, 'VACUOUS_CONFLICT');
  assert.equal(cmpVac.vacuity_rejected, true);
  // Removing one final punctuation mark bypassed the curated graph. The
  // native parser emits zero operators and the sealer accepts an empty map.
  for (const [left_sketch, right_sketch] of [
    [gv09.left_sketch.replace(/。$/, ''), gv09.right_sketch], ['。', '。'],
    ['。', '器 泽。'], ['器 泽。', '。'],
  ]) {
    const empty = await handler({
      tab: 'sitop_compare', input: { preset_id: gv09.id, left_sketch, right_sketch, sketch_origin: 'L1_NATIVE_WEN' },
    });
    assert.equal(empty.verdict, 'OPEN_LOCUS');
    assert.equal(empty.status, 'empty');
    assert.equal(empty.trust_badge, 'S2_UNTRUSTED_SKETCH');
    assert.equal(empty.bijection, null);
    assert.equal(empty.dcert_sha256, undefined);
  }
}

// 1-click 1-bit tamper rejection on Screen 1
const tamperOut = await handler({ tab: 'sitop_tamper', input: { compare_result: cmpL1 } });
assert.equal(tamperOut.rejected, true, '1-bit tamper must be rejected');
assert.equal(tamperOut.agree, true, 'Both kernels must agree on tamper rejection');
assert.equal(tamperOut.rust_code, 'E-CERT-BAD-CHECKSUM');
assert.equal(tamperOut.wen_code, 'E-CERT-BAD-CHECKSUM');
console.log('PASS Screen 1: sitop_compare (S2 vs L1 honesty, live 若... toggles, 1-bit dual-kernel tamper rejection)');

const bookTamper = await handler({ tab: 'sitop_tamper', input: { scripture: true } });
assert.equal(bookTamper.rejected, true, 'Screen 2 still tests its own certificate');

// 3. Screen 2: Live 5-Step Browser Self-Proof (< 3 seconds!) + All 4 《文理母经》 chapters + core7_print
const selfProof = await handler({
  tab: 'self_proof_chain',
  input: {
    modal_source: MOTHER_SCRIPTURE_CHAPTERS[0].wen,
    wall4_diagonal_source: MOTHER_SCRIPTURE_CHAPTERS[2].wen,
  },
});
assert.equal(selfProof.ok, true, JSON.stringify(selfProof, null, 2));
assert.equal(selfProof.overall_certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS');
assert.equal(selfProof.steps.length, 5);
for (const st of selfProof.steps) {
  assert.equal(st.ok, true, `Self-proof step ${st.id} must pass: ${JSON.stringify(st)}`);
}
const tamperStep = selfProof.steps.find((s) => s.id === 'tamper_1bit');
assert.match(tamperStep?.digest ?? '', /bit_flip=E-CERT-BAD-CHECKSUM/);
assert.match(tamperStep?.digest ?? '', /taint_inject=E-READ-IMPORT/);
assert.ok(selfProof.total_ms < 5000, `Self-proof should be fast (<5s), got ${selfProof.total_ms}ms`);
console.log(`PASS Screen 2: Live 5-step browser self-proof passed in ${selfProof.total_ms} ms (stage2==stage3, sitop, dual-kernel, Wall-4+Diagonal.gap_unsaid, 1-bit tamper)`);

for (const ch of MOTHER_SCRIPTURE_CHAPTERS) {
  const chOut = await handler({ tab: 'elab', input: ch.wen });
  assert.equal(chOut.ok, true, `Chapter ${ch.id} elaborates`);
  assert.equal(chOut.agree, true, `Chapter ${ch.id} dual-kernel agrees`);
  assert.equal(chOut.goal_origin, 'daoli-goal', `Chapter ${ch.id} uses independent daoli-goal`);
}
const c7Out = await handler({ tab: 'core7_print', input: { source: MOTHER_SCRIPTURE_CHAPTERS[0].wen } });
assert.equal(c7Out.ok, true);
assert.ok(typeof c7Out.core7_asm === 'string' && c7Out.core7_asm.length > 0);
if (manifest['wen-sitop']) {
  assert.equal(selfProof.all_native_wasm, true, 'All 5 self-proof steps must run in native zero-import WASM when wen-sitop.wasm is present');
  assert.equal(selfProof.fallback_count, 0);
  assert.equal(c7Out.origin, 'daoli-elab-wasm::core7_print', 'core7_print should use live daoli-elab-wasm core7_asm');
}
console.log(`PASS Screen 2: All 4 《文理母经》 chapters verified on dual kernels + core7_print (${c7Out.origin})`);

// 4. Corner Pure-Local Feedback Card (Open Mirror feedback.jsonl schema alignment)
const fb = buildFeedbackEntry({
  comprehension60s: 'clear',
  frictionWord: '裂纤',
  unmappedEdge: '多部门 KPI 互斥',
  noiseLevel: 'calm',
  screen: 'screen-mirror',
});
for (const key of ['timestamp', 'mode', 'open_locus_count', 'obstructed_count', 'user_kept_on', 'flag_count', 'note', 'helped_spot_blindspot', 'too_verbose', 'unmapped_edge']) {
  assert.ok(key in fb, `feedback.jsonl entry must include Open Mirror field: ${key}`);
}
assert.equal(fb.helped_spot_blindspot, true);
assert.equal(fb.too_verbose, false);
assert.equal(fb.user_kept_on, true);
assert.equal(fb.unmapped_edge, '多部门 KPI 互斥');

// 4b. Language resolution precedence (?lang=en|zh > localStorage > default 'zh') & REPO_LAYOUT single source
assert.equal(resolveInitialLang('', null), 'zh');
assert.equal(resolveInitialLang('?lang=en', null), 'en');
assert.equal(resolveInitialLang('?lang=zh', { getItem: () => 'en' }), 'zh');
assert.equal(resolveInitialLang('', { getItem: () => 'en' }), 'en');
assert.equal(resolveInitialLang('?lang=invalid', { getItem: () => 'en' }), 'en');
assert.equal(typeof REPO_LAYOUT.mirrorModule, 'string');
for (const lang of ['zh', 'en']) {
  const snips = getOpenMirrorSnippets(lang);
  assert.equal(snips.length, 3);
  for (const s of snips) {
    assert.ok(s.code.includes(REPO_LAYOUT.mirrorModule), `Snippet ${s.id} (${lang}) must derive module from REPO_LAYOUT`);
  }
}
for (const key of Object.keys(UI_I18N.zh)) {
  assert.ok(key in UI_I18N.en, `UI_I18N.en missing key: ${key}`);
}
console.log('PASS Corner Pure-Local Feedback Card + EN/ZH resolveInitialLang + REPO_LAYOUT single source');

// 5. Mock-DOM rendering checks across Screens 1, 2, 3 + ZERO banned internal codenames
{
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
    addEventListener(ev, fn) { this.listeners[ev] = fn; },
    querySelector() { return null; },
    get childElementCount() { return this.children.length; },
  });
  const collectText = (n) => {
    if (typeof n === 'string') return n;
    return [n.textContent || '', ...(n.children || []).map(collectText)].join('\n');
  };
  const assertNoInlineStyle = (n) => {
    if (!n || typeof n !== 'object') return;
    assert.equal('style' in (n.attrs || {}), false, 'rendered DOM must have zero inline style attrs');
    for (const c of n.children || []) assertNoInlineStyle(c);
  };
  globalThis.document = {
    createElement: (tag) => makeNode(tag),
    createTextNode: (t) => String(t),
  };
  try {
    const box = makeNode('div');
    renderCompareVerdict(box, cmpProse);
    assertNoInlineStyle(box);
    const t1 = collectText(box);
    assert.match(t1, /自然语言映射（需人核对 \/ 验⊭）/);
    assert.match(t1, /自然语言草案模式 · 未双核签收/);
    assert.doesNotMatch(t1, /本机自举文核 wen-sitop\.wasm/);
    assert.doesNotMatch(t1, /op_drain_lake|catch_obs|op_step_deplete/);
    assert.match(t1, /候选算子对应/);
    assert.doesNotMatch(t1, /异名同实/);
    assert.match(t1, /共同理性四问/);
    assert.doesNotMatch(t1, /一键翻转证明证书 1 比特试毒/);
    assert.doesNotMatch(t1, /\[S2 需人核对|⊥ ≅ ⊥|双射标签置换|bools = \{\}|RHETORICAL_MODIFIER|daoli-elab Op 9|对证伪前提/);

    // Checked L1 native skeleton mode DOES show the signed dual-kernel header & badge
    renderCompareVerdict(box, cmpL1);
    const t1L1 = collectText(box);
    assert.match(t1L1, /已由两套独立内核复算签收/);
    assert.match(t1L1, /两套独立内核已验/);
    assert.match(t1L1, /两侧可成立性未核/);
    assert.doesNotMatch(t1L1, /异名同实/);
    assert.match(t1L1, /一键翻转证明证书 1 比特试毒/);

    renderSelfProofTimeline(box, selfProof);
    assertNoInlineStyle(box);
    const t2 = collectText(box);
    if (selfProof.all_native_wasm) {
      assert.match(t2, /全链本地离线自证通过（全部零外部导入 WASM 沙箱实跑）/);
    } else {
      assert.match(t2, /4\/5 步零导入 WASM 沙箱通过 \+ 1\/5 步参考核回退/);
      assert.doesNotMatch(t2, /全部 5 步计算均在您本机浏览器的零外部导入 WebAssembly 沙箱内完成/);
    }
    assert.match(t2, /wen-stage2 == wen-stage3/);
    assert.match(t2, /层间不自封元证/);
    assert.doesNotMatch(t2, /Wall-4/);

    // Also verify all-native WASM banner renders cleanly when all 5 steps are native WASM
    renderSelfProofTimeline(box, {
      ...selfProof,
      all_native_wasm: true,
      wasm_native_count: 5,
      fallback_count: 0,
      steps: selfProof.steps.map((s) => ({ ...s, fallback: false, wasm_native: true, status_label: s.id === 'wen_sitop_replay' ? 'SELF-HOSTED PASS' : s.status_label })),
    });
    assert.match(collectText(box), /全链本地离线自证通过（全部零外部导入 WASM 沙箱实跑）/);

    renderScriptureChapter(box, MOTHER_SCRIPTURE_CHAPTERS[0], 'zh', { showCore7: true, core7Text: c7Out.core7_asm });
    assertNoInlineStyle(box);
    assert.match(collectText(box), /白话骨架/);

    renderSeedScreen(box, 'zh');
    assertNoInlineStyle(box);
    const t3 = collectText(box);
    assert.match(t3, /形式内核定格/);
    assert.match(t3, /open-mirror/);
    assert.match(t3, /四堵硬墙（三项真机实测 \+ 一项合成模拟）/);
    assert.doesNotMatch(t3, /四堵真机硬墙|二级元捕获|\(境·衡·迭·格\)|Formal v1\.0 Freeze|formal\/Dao\.\*/);

    // 5b. Full English mode (lang='en') mock-DOM checks across all 3 screens
    renderCompareVerdict(box, cmpProse, {}, 'en');
    assertNoInlineStyle(box);
    const t1En = collectText(box);
    assert.match(t1En, /Prose Mapping \(Human Check Required \/ 验⊭\)/);
    assert.match(t1En, /Prose Draft Mode · Not Dual-Kernel Signed/);
    assert.match(t1En, /Candidate operator mapping/);
    assert.doesNotMatch(t1En, /Different Names, Same Law/);
    assert.match(t1En, /Four Questions of Shared Rationality/);
    assert.doesNotMatch(t1En, /Flip 1 Bit of Proof Certificate/);
    assert.doesNotMatch(t1En, /op_drain_lake|catch_obs|op_step_deplete|RHETORICAL_MODIFIER/);

    renderCompareVerdict(box, cmpL1, {}, 'en');
    const t1L1En = collectText(box);
    assert.match(t1L1En, /Dual-Kernel Signed/);
    assert.match(t1L1En, /Dual-Kernel Verified/);
    assert.match(t1L1En, /Satisfiability unverified/);
    assert.doesNotMatch(t1L1En, /Different Names, Same Law/);
    assert.match(t1L1En, /Flip 1 Bit of Proof Certificate/);

    renderSelfProofTimeline(box, selfProof, 'en');
    assertNoInlineStyle(box);
    const t2En = collectText(box);
    if (selfProof.all_native_wasm) {
      assert.match(t2En, /Full Local Offline Self-Proof Passed \(All Steps Executed in Zero-Import WASM Sandboxes\)/);
    } else {
      assert.match(t2En, /Zero-Import WASM \+ 1\/5 Reference Fallback/);
    }
    assert.match(t2En, /Step 1 · Self-Hosting Compiler Fixed Point/);
    assert.match(t2En, /Step 5 · Live 1-Bit Certificate Tamper/);

    renderScriptureChapter(box, MOTHER_SCRIPTURE_CHAPTERS[0], 'en', { showCore7: true, core7Text: c7Out.core7_asm }, 'en');
    assertNoInlineStyle(box);
    assert.match(collectText(box), /Verify Live on Both Kernels/);

    renderSeedScreen(box, 'en');
    assertNoInlineStyle(box);
    const t3En = collectText(box);
    assert.match(t3En, /Four Hard Walls \(3 Real-Model Empirical \+ 1 Synthetic Simulation\)/);
    assert.match(t3En, /Wall 4 · Synthetic Simulation \(Not Human Data\)/);
    assert.match(t3En, /5-Second Local CLI Trial/);
    assert.doesNotMatch(t3En, /Formal v1\.0 Freeze|formal\/Dao\.\*/);
    console.log('PASS Mock-DOM rendering verified across Screens 1–3 in BOTH ZH and EN');
  } finally {
    delete globalThis.document;
  }
}

// 6. Static grep: ZERO banned internal codenames in primary 3-screen HTML & new modules + dual-path copy_wasm + strict CSP
const indexHtml = readFileSync(path.join(root, 'web/index.html'), 'utf8');
const primaryHtml = indexHtml.split('<div id="audit-workbench-shell" hidden>')[0];
const livingContent = readFileSync(path.join(root, 'web/living_content.mjs'), 'utf8');
const livingWorkbench = readFileSync(path.join(root, 'web/living_workbench.mjs'), 'utf8');
const livingWorkerOps = readFileSync(path.join(root, 'web/living_worker_ops.mjs'), 'utf8');
const copyWasmSrc = readFileSync(path.join(root, 'web/copy_wasm.mjs'), 'utf8');
const stylesCss = readFileSync(path.join(root, 'web/styles.css'), 'utf8');

assert.match(copyWasmSrc, /\.\.\/spec\/dist\/hover_docs\.json/, 'copy_wasm.mjs must probe ../spec/ first');
assert.match(copyWasmSrc, /\.\.\/\.\.\/spec\/dist\/hover_docs\.json/, 'copy_wasm.mjs must fallback to ../../spec/');
assert.match(copyWasmSrc, /\.\.\/\.\.\/empirical\/wall3-fixed-point\/lean-dcert-census\.json/, 'copy_wasm.mjs must probe ../../empirical/ first');
assert.match(copyWasmSrc, /\.\.\/\.\.\/experiments\/wall3-fixed-point\/lean-dcert-census\.json/, 'copy_wasm.mjs must fallback to ../../experiments/');
assert.match(primaryHtml, /id="lw-lang-toggle"/, 'index.html must include top-right EN/ZH language toggle');

const bannedCodenamePatterns = [
  /RTP[1-6]/i,
  /LA4\s+Stage\s+B/i,
  /WENLI[1-5]/i,
  /WENLIFOLD/i,
  /WENMF1/i,
  /WENSITOP1/i,
  /V1G0/i,
  /V1P[1-4]/i,
  /DAO1/i,
  /HC-TRAIN/i,
  /OMB[1-2]/i,
  /\bOM[1-3]\b/,
  /Op\s*1[67]/i,
  /C1_he/,
  /619\/139/,
  /M5\.3/,
  /SD8/,
];
for (const [label, txt] of [
  ['index.html (primary 3-screen)', primaryHtml],
  ['living_content.mjs', livingContent],
  ['living_workbench.mjs', livingWorkbench],
  ['living_worker_ops.mjs', livingWorkerOps],
]) {
  for (const pat of bannedCodenamePatterns) {
    assert.doesNotMatch(txt, pat, `${label} must not contain banned internal codename ${pat}`);
  }
  assert.doesNotMatch(txt, /https?:\/\/(?!www\.w3\.org\/2000\/svg)/i, `${label} zero external URLs`);
  assert.doesNotMatch(txt, /\.innerHTML\s*=/, `${label} avoids innerHTML`);
  assert.doesNotMatch(txt, new RegExp('/' + 'Users/'), `${label} zero /Users/ leaks`);
}
assert.doesNotMatch(indexHtml, /\sstyle=/i, 'index.html zero inline styles');
assert.doesNotMatch(stylesCss, /@import|url\(\s*["']?(?:https?:)?\/\//i, 'styles.css zero external URLs');
assert.equal(/^\s*import\s+[^;]*['"]node:/m.test(livingWorkerOps), false, 'living_worker_ops.mjs zero static node:* imports');

// 7. Loopback serve_local.mjs serves all Living Workbench modules with strict CSP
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
  for (const asset of ['/', '/living_content.mjs', '/living_workbench.mjs', '/living_worker_ops.mjs', '/dist/self_proof_assets.json']) {
    const resp = await fetch(`http://127.0.0.1:${port}${asset}`);
    assert.equal(resp.status, 200, `GET ${asset}`);
    const csp = resp.headers.get('content-security-policy') || '';
    assert.match(csp, /default-src 'self'/);
    await resp.arrayBuffer();
  }
  console.log('PASS serve_local.mjs serves all 3-Screen Living Workbench assets with strict CSP');
} finally {
  srv.kill('SIGTERM');
}

console.log('PASS Chinese-Primary 3-Screen Living Workbench E2E (test_web_ide_living_v1.mjs)');
