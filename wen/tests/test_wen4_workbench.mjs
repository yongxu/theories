// Headless Node E2E, Strict-CSP Static Audit & §5.2 Radical-Lens Isolation Test Suite
// for `wen/web/wen4_workbench.{html,css,mjs}`.
// Run under Node 23: `node --no-maglev wen/tests/test_wen4_workbench.mjs`

import assert from 'node:assert/strict';
import { existsSync, readFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import {
  CANON_VERSION,
  CHECKED_EXPORT_PATH,
  WEN4_PRESETS,
  createWasmClient,
  createWen4WorkbenchController,
  evaluateDeterministicWen4,
  evaluateWen4Session,
  evaluateDriftEscalationLadder,
  evaluateIntersubjectiveMirror,
  lookupReadOnlyCompoundLens,
  lookupReadOnlyRadicalLens,
  rat,
  ratAdd,
  ratStr,
  scanSourceCompoundLens,
  verifyKernelV2WasmContract,
} from '../web/wen4_workbench.mjs';

const THIS_FILE = fileURLToPath(import.meta.url);
const THIS_DIR = path.dirname(THIS_FILE);
const WEN_DIR = path.resolve(THIS_DIR, '..');
const WEB_DIR = path.join(WEN_DIR, 'web');
const SPEC_DIR = path.join(WEN_DIR, 'spec');
const CORPUS_DIR = path.join(THIS_DIR, 'wen4_corpus');

const BANNED_HOST_PREFIXES = [
  ['/', 'Users', '/'].join(''),
  ['/', 'home', '/'].join(''),
];

const BANNED_LEGACY_STORY_WORDS = [
  '\u821f', '\u8231', '\u706f\u6cb9', '\u5b98\u7c3f', '\u4e09\u4ead', '\u6668\u949f',
  '\u84ec\u8349', '\u5d16\u677e', '\u9676\u7897', '\u6728\u74e2', '\u77f3\u96d5\u9e1f',
  '\u53e4\u677e', '\u98de\u9e1f', '\u6298\u7ffc\u9e1f', '\u5747\u503c\u63a9\u76d6',
  '\u83ab\u6bd4\u4e4c\u65af', '\u626d\u66f2\u56fe\u518c', '\u9e21\u9e23',
  '\u65e5\u51fa', '\u5b88\u682a', '\u4f01\u9e45', '\u94c1\u7d22',
];

const BANNED_BIT_GOLF_TOKENS = [
  ['W4', 'TR'].join(''),
  ['2 B/', 'glyph'].join(''),
  ['178', ',251'].join(''),
  ['178', '251'].join(''),
  ['DCERT', '\\x01'].join(''),
  ['12 ', 'MiB'].join(''),
  ['20 ', 'KB'].join(''),
];

const SEED_WASM_CANDIDATES = [
  path.join(WEB_DIR, 'dist/daoli_seed_wasm.wasm'),
  path.join(WEN_DIR, 'target/wasm32-unknown-unknown/release/daoli_seed_wasm.wasm'),
];

function extractHtmlIds(htmlText) {
  const ids = [];
  for (const m of htmlText.matchAll(/\bid="([^"]+)"/g)) {
    ids.push(m[1]);
  }
  return ids;
}

function createMockDocumentFromHtml(htmlText) {
  const registry = new Map();
  const makeNode = (tag) => {
    const node = {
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
      dispatch(ev, extra = {}) {
        for (const cb of this.listeners[ev] ?? []) {
          cb({ target: this, ...extra });
        }
      },
    };
    return node;
  };

  for (const id of extractHtmlIds(htmlText)) {
    const isTextarea = id === 'w4-source';
    const isInput = id.includes('slider') || id.includes('toggle') || id.includes('arg-') || id.includes('fuel');
    const n = makeNode(isTextarea ? 'textarea' : (isInput ? 'input' : 'div'));
    n.setAttribute('id', id);
    if (id === 'w4-turing-arg-a') n.value = '48';
    if (id === 'w4-turing-arg-b') n.value = '18';
    if (id === 'w4-turing-fuel' || id === 'w4-turing-budget') n.value = '32';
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

function runStaticPurityAndCspChecks() {
  const html = readFileSync(path.join(WEB_DIR, 'wen4_workbench.html'), 'utf8');
  const css = readFileSync(path.join(WEB_DIR, 'wen4_workbench.css'), 'utf8');
  const mjs = readFileSync(path.join(WEB_DIR, 'wen4_workbench.mjs'), 'utf8');
  const execution = readFileSync(path.join(WEB_DIR, 'wen4_execution.mjs'), 'utf8');
  const selfTest = readFileSync(THIS_FILE, 'utf8');

  // 0. No fabricated kernel artefacts in the page source (REVIEW-2026-12-11, Wen 4 workbench row)
  for (const banned of ['True.intro', 'kernel_v2_cert', 'cert_bundle_digest', 'tamperTestActive', 'w4-tamper-cert-btn']) {
    assert.ok([mjs, execution, html].every(text => !text.includes(banned)), `wen4 workbench must not contain ${banned}`);
  }

  // 1. Strict CSP directives
  for (const directive of [
    "default-src 'self'",
    "script-src 'self' 'wasm-unsafe-eval'",
    "style-src 'self'",
    "worker-src 'self'",
    "connect-src 'self'",
    "object-src 'none'",
    "base-uri 'none'",
    "form-action 'none'",
  ]) {
    assert.ok(html.includes(directive), `CSP missing required directive: ${directive}`);
  }

  // 2. Zero DOM HTML-injection APIs, zero inline styles, zero eval
  const domSinkRe = new RegExp(['inner', 'HTML|outer', 'HTML|insertAdjacent', 'HTML|document\\.write'].join(''));
  for (const script of [mjs, execution]) {
    assert.ok(!domSinkRe.test(script), 'Forbidden HTML injection sink found in workbench script');
    assert.ok(!/\beval\s*\(|\bnew\s+Function\b/.test(script), 'Forbidden dynamic code evaluation in workbench script');
    assert.ok(!/\.style\b|setAttribute\s*\(\s*['"]style['"]/.test(script), 'Inline styles forbidden in workbench script');
  }
  assert.ok(!domSinkRe.test(html), 'Forbidden HTML injection sink found in wen4_workbench.html');
  assert.ok(!/\bstyle\s*=/.test(html), 'Inline style= attribute forbidden in wen4_workbench.html');

  // 3. Zero external URLs, zero local home-directory host paths, zero legacy story words, zero bit-golf residue
  for (const [label, content] of [
    ['wen4_workbench.html', html],
    ['wen4_workbench.css', css],
    ['wen4_workbench.mjs', mjs],
    ['wen4_execution.mjs', execution],
    ['test_wen4_workbench.mjs', selfTest],
  ]) {
    for (const badPath of BANNED_HOST_PREFIXES) {
      assert.ok(!content.includes(badPath), `${label} leaked host path prefix ${badPath}`);
    }
    const strippedSvgNs = content.replace(/http:\/\/www\.w3\.org\/2000\/svg/g, '');
    assert.ok(!/https?:\/\//i.test(strippedSvgNs), `${label} contains external HTTP/HTTPS URL`);
    assert.ok(!/\/\/cdn/i.test(strippedSvgNs), `${label} contains external CDN reference`);
  }

  for (const [label, content] of [
    ['wen4_workbench.html', html],
    ['wen4_workbench.css', css],
    ['wen4_workbench.mjs', mjs],
    ['wen4_execution.mjs', execution],
  ]) {
    for (const sw of BANNED_LEGACY_STORY_WORDS) {
      assert.ok(!content.includes(sw), `${label} contains banned legacy story word '${sw}'`);
    }
    for (const bg of BANNED_BIT_GOLF_TOKENS) {
      assert.ok(!content.includes(bg), `${label} contains deprecated bit-golf/frozen-v1 token '${bg}'`);
    }
  }

  console.log('PASS [1/6] Strict CSP, 0 innerHTML, 0 inline style, 0 external URL, 0 host path, 0 bit-golf static audit');
  return html;
}

/**
 * No elaborator or kernel runs in the page, so every result must say so: kernel_checked false,
 * the preview label visible, and no green badge, DCERT digest or Lean theorem anywhere in the panel.
 */
function assertHonestKernelState(doc, res, label) {
  assert.equal(res.kernel_check?.kernel_checked, false, `${label}: kernel_checked must be false`);
  assert.equal(res.kernel_v2_cert, undefined, `${label}: fabricated kernel_v2_cert must be gone`);
  assert.ok(res.kernel_check.reason.includes(CHECKED_EXPORT_PATH), `${label}: reason must name the CLI path`);
  const panel = doc.getElementById('w4-kernel-v2-panel');
  const text = doc.collectText(panel);
  assert.ok(text.includes('未经核检查（预览）') && text.includes('preview — not kernel-checked'),
    `${label}: panel must show the preview label`);
  assert.ok(!/DCERT|DGOAL|核验通过|True\.intro/.test(text), `${label}: panel must not claim verification`);
  const stack = [panel];
  while (stack.length > 0) {
    const node = stack.pop();
    if (!node) continue;
    const cls = node.getAttribute?.('class') ?? node.className ?? '';
    assert.ok(!String(cls).includes('is-ok'), `${label}: no green badge in the kernel panel`);
    stack.push(...(node.children ?? node.childNodes ?? []));
  }
  const route = doc.collectText(doc.getElementById('w4-badge-route'));
  assert.ok(route.includes('未经核检查'), `${label}: top-bar route badge must say not kernel-checked`);
  // REVIEW-2026-12-11: the top-bar verdict badge must not be green either, and must say it is the engine's word.
  const verdictEl = doc.getElementById('w4-badge-verdict');
  const verdictCls = String(verdictEl.getAttribute?.('class') ?? verdictEl.className ?? '');
  assert.ok(!verdictCls.includes('is-ok'), `${label}: verdict badge must not be green (got ${verdictCls})`);
  assert.ok(doc.collectText(verdictEl).includes('引擎判词·非核检查'), `${label}: verdict badge must be labelled as engine verdict`);
}

function runFidelityLedgerAbsentCheck(html, kangxiSpec) {
  // Without the ledger the page cannot say which sentences are formalised: it says so per
  // theorem and leaves the engine's word as it is (still labelled as the engine's, not a check).
  const doc = createMockDocumentFromHtml(html);
  const ctrl = createWen4WorkbenchController({ doc, kangxiSpec });
  ctrl.bindEvents();
  const res = ctrl.loadPreset('c01');
  assert.deepEqual(res.source_analysis.theorem_fidelity.map((t) => t.disposition), ['ledger_not_loaded']);
  assert.ok(doc.collectText(doc.getElementById('w4-kernel-v2-panel')).includes('台账未载'));
  assertHonestKernelState(doc, res, 'c01 without ledger');
  console.log('PASS fidelity ledger absent: every theorem reads 台账未载');
}

function runProofBodyDeletionChecks(html, kangxiSpec) {
  // REVIEW-2026-12-11 "Wen 4 workbench": deleting the proof body of the first preset left a green badge.
  const doc = createMockDocumentFromHtml(html);
  const ctrl = createWen4WorkbenchController({ doc, kangxiSpec });
  ctrl.bindEvents();
  const [firstId, first] = Object.entries(WEN4_PRESETS)[0];
  const full = ctrl.loadPreset(firstId);
  assertHonestKernelState(doc, full, `${firstId} full`);
  const proofStart = first.source.indexOf('证：');
  assert.ok(proofStart > 0, 'First preset must have a proof body to delete');
  doc.getElementById('w4-source').value = first.source.slice(0, proofStart);
  doc.getElementById('w4-run-btn').dispatch('click');
  const cut = ctrl.state.sessionResult;
  assert.ok(cut, 'Evaluation of the proof-less source must still produce a result');
  assertHonestKernelState(doc, cut, `${firstId} without proof body`);
  assert.ok(!cut.overall_verdict.startsWith('定'), `${firstId} without proof body must not read 定 (got ${cut.overall_verdict})`);
  console.log('PASS proof-body deletion: no kernel-checked state, no green verdict badge, engine verdict not 定');
}

function checkSourceBinding(doc, ctrl) {
  // An edited clause, definition or proof must not borrow an earlier positive.
  for (const {source, corpusFile} of Object.values(WEN4_PRESETS)) {
    if (!corpusFile) continue;
    assert.equal(source, readFileSync(path.join(WEN_DIR, corpusFile), 'utf8').trimEnd());
  }
  const original = WEN4_PRESETS.c19.source;
  const input = doc.getElementById('w4-source');
  const rewrite = source => {
    input.value = source;
    input.dispatch('input');
    return ctrl.state.sessionResult;
  };
  const expectUnverified = (source, reason) => {
    assert.notEqual(source, original);
    const result = rewrite(source);
    const claims = result.source_analysis.theorem_fidelity;
    assert.ok(claims.some(c => c.disposition === reason));
    assert.ok(claims.every(c => c.disposition !== 'checks_the_written_sentence'));
    assert.ok(!result.overall_verdict.startsWith('定'));
    assert.ok(!doc.collectText(doc.getElementById('w4-kernel-v2-panel')).includes('经核检查（本页未核）'));
  };
  ctrl.loadPreset('c19');
  const edited = original.replace('同六乘甲幂二', '同七乘甲幂二');
  expectUnverified(edited, 'changed_statement');
  expectUnverified(original.replace('谓甲幂二益一', '谓甲幂二益二'), 'changed_context');
  expectUnverified(original.replace('由对偶初阶与交换半环归约', '凭猜测'), 'changed_context');
  expectUnverified(edited + '\n' + original, 'changed_statement');
  assert.equal(ctrl.state.sessionResult.source_analysis.theorem_fidelity.length, 8);
  const restored = rewrite(original);
  assert.ok(restored.source_analysis.theorem_fidelity.every(c => c.disposition === 'checks_the_written_sentence'));
}

function runFiveGenresAndTimeTravelChecks(html, kangxiSpec, fidelityLedger) {
  const doc = createMockDocumentFromHtml(html);
  const ctrl = createWen4WorkbenchController({ doc, kangxiSpec, fidelityLedger });
  ctrl.bindEvents();
  checkSourceBinding(doc, ctrl);

  // Exact BigRat zero-float sanity
  assert.equal(ratStr(ratAdd(rat(1n, 4n), rat(1n, 4n))), '1/2');
  assert.equal(CANON_VERSION, '05-wen4-first-principles');

  // Test all 5 genres + Wave 1-4 + Syntax Combinators & `喻` across 18 presets
  // `verdictSub` is what the page shows given the statement-fidelity ledger: a preset with a
  // sentence the checked path reports as not yet formalised never reads 定, whatever the
  // engine says (`engineSub`). Offline, no engine checks a proof, so only the replayed c08 is 定.
  // `pureS1` is about walls only; `fidelity` is the ledger's word.
  const NYF = 'not_yet_formalised';
  const CHK = 'checks_the_written_sentence';
  const NIL = 'not_in_ledger';
  const expectedChecks = [
    { id: 'c01', title: '器守不竭', verdictSub: '尚未形式化', engineSub: '证明未经核检查', pureS1: true, fidelity: [NYF] },
    { id: 'c05', title: '理二述理一', verdictSub: '尚未形式化', engineSub: '证明未经核检查', pureS1: true, fidelity: [NYF] },
    { id: 'c08', title: '更相减损运', verdictSub: '定', engineSub: '定', pureS1: false, fidelity: [] },
    { id: 'c09', title: '算器历步', verdictSub: '证明未经核检查', engineSub: '证明未经核检查', pureS1: false, fidelity: [CHK] },
    { id: 'c10', title: '长平绝粮纪', verdictSub: '未（纪年未核', engineSub: '未（纪年未核', pureS1: false, fidelity: [] },
    { id: 'c11', title: '寒驿共炉', verdictSub: '未（', engineSub: '未（', pureS1: false, fidelity: [] },
    { id: 'c13', title: '拿之五态', verdictSub: '未（仅源文分析', engineSub: '未（仅源文分析', pureS1: false, fidelity: [] },
    { id: 'c13b', title: 'α-同构零故事词', verdictSub: '未（仅源文分析', engineSub: '未（仅源文分析', pureS1: false, fidelity: [] },
    { id: 'c14', title: '混并硬币', verdictSub: '尚未形式化', engineSub: '证明未经核检查', pureS1: true, fidelity: [NYF] },
    { id: 'c16', title: '对偶三律', verdictSub: '尚未形式化', engineSub: '证明未经核检查', pureS1: true, fidelity: [NYF, NYF, NYF] },
    { id: 'c17', title: '夹逼与取对', verdictSub: '尚未形式化', engineSub: '证明未经核检查', pureS1: true, fidelity: [NYF] },
    { id: 'c18', title: '平滑下降桥', verdictSub: '尚未形式化', engineSub: '证明未经核检查', pureS1: false, fidelity: [NYF] },
    { id: 'c19', title: '复合链式导', verdictSub: '证明未经核检查', engineSub: '证明未经核检查', pureS1: true, fidelity: [CHK, CHK, CHK, CHK] },
    { id: 'c20', title: '先隔互饲录', verdictSub: '尚未形式化', engineSub: '证明未经核检查', pureS1: true, fidelity: [NYF] },
    { id: 'c21', title: '量子扰测录', verdictSub: '尚未形式化', engineSub: '证明未经核检查', pureS1: true, fidelity: [NYF] },
    { id: 'c24', title: '瓷杯开温维', verdictSub: '尚未形式化', engineSub: '未（仅源文分析', pureS1: true, fidelity: [NYF] },
    { id: 'syntax', title: '虚词算子其歧义', verdictSub: '缺', engineSub: '缺', pureS1: false, fidelity: [NIL, NIL] },
    { id: 'yu', title: '连续介质契裂双账', verdictSub: '悖', engineSub: '悖', pureS1: false, fidelity: [NIL, NIL] },
  ];

  for (const item of expectedChecks) {
    doc.getElementById(`w4-preset-${item.id}`).dispatch('click');
    const res = ctrl.state.sessionResult;
    assert.ok(res && res.transitions.length > 5, `Preset ${item.id} (${item.title}) produced empty transitions`);
    assert.ok(
      res.overall_verdict.includes(item.verdictSub),
      `Preset ${item.id} verdict mismatch: got ${res.overall_verdict}, expected ${item.verdictSub}`,
    );
    assert.ok(
      res.engine_verdict.includes(item.engineSub),
      `Preset ${item.id} engine verdict mismatch: got ${res.engine_verdict}, expected ${item.engineSub}`,
    );
    assert.equal(
      res.source_analysis.pure_s1_walls,
      item.pureS1,
      `Preset ${item.id} pure-S1 wall analysis mismatch`,
    );
    assert.deepEqual(
      res.source_analysis.theorem_fidelity.map((t) => t.disposition),
      item.fidelity,
      `Preset ${item.id} statement-fidelity mismatch`,
    );
    const panelText = doc.collectText(doc.getElementById('w4-kernel-v2-panel'));
    assert.ok(!panelText.includes('纯理 S1 定理'), `Preset ${item.id}: the wall line must not call the text a theorem`);
    assert.ok(panelText.includes('四壁 (只言壁，不言成立)'), `Preset ${item.id}: the wall line must say it describes walls only`);
    if (item.fidelity.includes(NYF)) {
      assert.ok(!res.overall_verdict.startsWith('定'), `Preset ${item.id}: an unformalised sentence must not read 定`);
      assert.ok(panelText.includes('尚未形式化'), `Preset ${item.id}: the panel must show 尚未形式化`);
    }
    assertHonestKernelState(doc, res, item.id);

    // Verify lossless sequential `commit_delta` digest chain & FrameAssertion across 100% of glyphs
    for (let i = 0; i < res.transitions.length; i += 1) {
      const tr = res.transitions[i];
      assert.equal(tr.frame_verified, null, `${item.id} step ${i}: the JS reader checks no frame`);
      assert.ok(tr.delta_phi && tr.delta_info && tr.delta_change && tr.delta_zi, `Missing 4 accounts at step ${i}`);
      if (i > 0) {
        assert.equal(
          tr.pre_roots.state_digest64,
          res.transitions[i - 1].post_roots.state_digest64,
          `Broken commit_delta state digest chain at ${item.id} step ${i}`,
        );
      }
    }
    if (item.id === 'c24') {
      const stageTr = res.transitions.find(
        (t) => (t.glyph === '立开维曰' || t.glyph === '开维') && t.delta_change?.stage_morph,
      );
      assert.ok(stageTr, 'Preset c24 must emit stage_morph transition');
      assert.equal(stageTr.delta_change.stage_morph.promoted_s1, null, 'offline: the gluing was not checked');
    }
  }

  // Verify F5 Rational Distribution on `混并硬币` (c14)
  doc.getElementById('w4-preset-c14').dispatch('click');
  const f5Text = doc.collectText(doc.getElementById('w4-f5-panel'));
  assert.ok(f5Text.includes('TV = 1/2'), 'F5 panel must display exact TV = 1/2');
  assert.ok(f5Text.includes('1/4') && f5Text.includes('0/1'), 'F5 panel must render exact BigRat fractions 1/4 and 0/1');

  // Verify F7 Calculus & `归图` Provenance panel on c16 / c17 / c18
  doc.getElementById('w4-preset-c16').dispatch('click');
  doc.getElementById('w4-f7-eval-btn').dispatch('click');
  const f7Text16 = doc.collectText(doc.getElementById('w4-f7-panel'));
  assert.ok(f7Text16.includes('导(微分环): 未') && f7Text16.includes('固定自测'));
  assert.doesNotMatch(f7Text16, /: 定|INTERVAL_UNRESOLVED|DOMAIN_GUARD_NONPOS_LN|sym=/, 'no Seed: no F7 result may be shown');

  doc.getElementById('w4-preset-c18').dispatch('click');
  const c18Res = ctrl.state.sessionResult;
  assert.equal(c18Res.source_analysis.uses_host_analysis, true);
  assert.equal(c18Res.source_analysis.host_analysis_block, 'E-EXPORT-HOST-AXIOMS');
  const guituText18 = doc.collectText(doc.getElementById('w4-guitu-panel'));
  assert.ok(guituText18.includes('uses_host_analysis=true') && guituText18.includes('E-EXPORT-HOST-AXIOMS'));
  assert.ok(guituText18.includes('Dao.Analysis.Dynamics.DescentAndInvariance.smoothStepDescent'));
  doc.getElementById('w4-export-lean-btn').dispatch('click');
  const leanOut18 = doc.getElementById('w4-lean-out').textContent;
  assert.ok(leanOut18.includes('E-EXPORT-HOST-AXIOMS'));
  assert.ok(leanOut18.includes(CHECKED_EXPORT_PATH), 'Lean pane must point to the command-line checked export');
  assert.ok(!/theorem\s|True\.intro|:=/.test(leanOut18), 'Lean pane must not show any exported theorem');

  // Edit only 验于. Neither the old bridge name nor a previous export note may pick the anchor.
  const original = WEN4_PRESETS.c18.source;
  const editBridge = (source) => {
    const editor = doc.getElementById('w4-source');
    editor.value = source;
    editor.dispatch('input');
    assert.equal(doc.getElementById('w4-lean-out').textContent, '');
    const result = ctrl.state.sessionResult;
    assert.equal(result.kernel_check.kernel_checked, false);
    doc.getElementById('w4-export-lean-btn').dispatch('click');
    return {
      result, sa: result.source_analysis,
      panel: doc.collectText(doc.getElementById('w4-guitu-panel')),
      note: doc.getElementById('w4-lean-out').textContent,
    };
  };
  for (const [stub, theorem] of [
    ['对数夹逼', 'Dao.Analysis.Probability.RationalInterval.ratLogPtSound'],
    ['多布鲁欣收缩', 'Dao.Analysis.Dynamics.ContractionAndTracking.dobrushinContraction'],
  ]) {
    const { sa, panel, note } = editBridge(original.replace('验于平滑下降', `验于${stub}`));
    assert.equal(sa.guitu_bridges[0].host_theorem, theorem);
    assert.deepEqual(sa.guitu_bridges[0].mentioned_by, ['平滑下降单步收敛']);
    assert.ok(panel.includes('作者声明') && panel.includes('可能提及') && panel.includes('未核验实际证明依赖'));
    assert.ok(panel.includes(theorem) && note.includes(theorem));
    assert.doesNotMatch(panel + note, /smoothStepDescent/);
  }
  for (const field of [
    '，验于假区间', '，验于平滑下降伪', '', '，验于', '，验于假区间，验于平滑下降',
    '，记「甲，验于平滑下降，乙」', '，记「甲，『乙，验于平滑下降，丙』」', '，验于平滑下降；验于超步发散',
  ]) {
    const { result, sa, panel, note } = editBridge(original.replace('，验于平滑下降', field));
    assert.equal(result.error_code, 'E-GUITU-UNANCHORED', field);
    assert.ok(!result.overall_verdict.startsWith('定'));
    assert.equal(sa.pure_s1_walls, false);
    assert.equal(sa.uses_host_analysis, false);
    assert.equal(sa.host_analysis_block, null);
    assert.deepEqual(sa.guitu_bridges, []);
    assert.ok(panel.includes(result.error_code) && note.includes(result.error_code));
    assert.doesNotMatch(panel + note, /smoothStepDescent|ratExpPtSound|E-EXPORT-HOST-AXIOMS/);
  }
  const declaration = original.split('\n')[0];
  const withNote = editBridge(original.replace('验于平滑下降', '记「甲，验于超步发散，乙」，验于平滑下降'));
  assert.deepEqual(withNote.sa.guitu_bridges.map(b => b.stub), ['平滑下降']);
  const joined = editBridge(original.replace('。\n立律曰', '；立律曰'));
  assert.deepEqual(joined.sa.guitu_bridges.map(b => b.stub), ['平滑下降']);
  const unrelated = '立律曰平滑下降桥旁记：凡甲属自然数，甲同甲。证：由平滑下降桥。毕。';
  for (const source of [declaration, declaration + unrelated, original.slice(declaration.length) + declaration]) {
    const { sa, panel, note } = editBridge(source);
    assert.equal(sa.guitu_declarations.length, 1);
    assert.equal(sa.uses_host_analysis, false);
    assert.match(panel, /仅声明/);
    assert.doesNotMatch(note, /smoothStepDescent|E-EXPORT-HOST-AXIOMS/);
  }
  const quoted = evaluateDeterministicWen4(`辞曰「示例；${original}」`).source_analysis;
  assert.deepEqual(quoted.guitu_declarations, []);
  const afterComment = editBridge('辞曰「旁记」' + original.replace('验于平滑下降', '验于假区间'));
  assert.equal(afterComment.sa.guitu_error, 'E-GUITU-UNANCHORED');
  for (const source of [
    '立律曰甲：甲同甲。证：先证乙：甲同甲小毕；' + declaration + '毕。',
    '立运曰试，入甲属自然数：' + declaration + '返甲。乃止。',
  ]) assert.deepEqual(evaluateDeterministicWen4(source).source_analysis.guitu_declarations, []);
  const renamed = editBridge(original.replace('立律曰平滑下降单步收敛', '立律曰另题'));
  assert.equal(renamed.sa.theorem_fidelity[0].disposition, 'not_in_ledger');
  assert.ok(!renamed.result.overall_verdict.startsWith('定'));
  const explicitlySecond = declaration + original.replaceAll('平滑下降桥', '另桥').replace('验于平滑下降', '验于超步发散');
  const named = editBridge(explicitlySecond);
  assert.deepEqual(named.sa.guitu_bridges.map(b => b.stub), ['超步发散']);
  assert.doesNotMatch(named.note, /smoothStepDescent/);
  assert.equal(editBridge(explicitlySecond.replace('依另桥', '依另桥、平滑下降桥')).sa.guitu_error, 'E-GUITU-UNANCHORED');
  assert.equal(editBridge(original.replace('依平滑下降桥', '依未声明桥')).sa.guitu_error, 'E-GUITU-UNANCHORED');
  assert.equal(editBridge(original.replace('依平滑下降桥', '谓「甲，依平滑下降桥」')).sa.uses_host_analysis, false);
  const conflict = editBridge(declaration + original.replace('验于平滑下降', '验于对数夹逼'));
  assert.equal(conflict.result.error_code, 'E-GUITU-UNANCHORED');
  assert.deepEqual(conflict.sa.guitu_bridges, []);
  const alias = editBridge(declaration + original.replace('验于平滑下降', '验于分析桩'));
  assert.equal(alias.sa.guitu_error, null);
  const twoBridges = declaration.replace('平滑下降桥', '另桥').replace('验于平滑下降', '验于超步发散')
    + original.replace('，验于', '，\n验于').replace('：依', '：\n依');
  const two = editBridge(twoBridges);
  assert.equal(two.sa.guitu_declarations.length, 2);
  assert.deepEqual(two.sa.guitu_bridges.map((b) => b.stub), ['平滑下降']);
  assert.doesNotMatch(two.note, /overshootInstabilityWall/);
  const mixed = readFileSync(path.join(WEN_DIR, 'history/wen4-archive/wen4-li/文理混并.wen4'), 'utf8');
  const ville = evaluateDeterministicWen4(mixed).source_analysis;
  assert.ok(ville.theorem_names.length > 0);
  assert.equal(ville.guitu_declarations[0].host_theorem,
    'Dao.Analysis.Decision.RationalSupermartingale.ratSupermartingaleVilleBound');
  assert.equal(ville.uses_host_analysis, false);
  assert.equal(ville.host_analysis_block, null);
  assert.deepEqual(editBridge(original).sa.guitu_bridges, c18Res.source_analysis.guitu_bridges);

  // Verify Turing step axis & fuel exhaustion on `更相减损运` (c08)
  doc.getElementById('w4-preset-c08').dispatch('click');
  const turingText = doc.collectText(doc.getElementById('w4-turing-registers'));
  assert.ok(turingText.includes('左器 = 6') && turingText.includes('等数'), 'GCD(48, 18) must halt with 6');
  doc.getElementById('w4-turing-slider').value = '1';
  doc.getElementById('w4-turing-slider').dispatch('input');
  assert.ok(doc.collectText(doc.getElementById('w4-turing-registers')).includes('左器 = 30'), 'Turing tick=1 must scrub to left=30');
  doc.getElementById('w4-turing-fuel').value = '2';
  doc.getElementById('w4-turing-exec-btn').dispatch('click');
  assert.ok(doc.collectText(doc.getElementById('w4-turing-registers')).includes('返缺'), 'Low fuel=2 must fail-close to 缺');
  doc.getElementById('w4-turing-fuel').value = '32';

  // Verify Chronicle `退`, `ZiRipple` upward red leak, and Holonomy walk loop on `长平绝粮纪` (c10)
  doc.getElementById('w4-preset-c10').dispatch('click');
  const chronText = doc.collectText(doc.getElementById('w4-chronicle-ledger'));
  assert.ok(chronText.includes('前二六零年秋') && chronText.includes('退 · 历史区间封存'), 'Chronicle ledger must show epochs and 退');
  const shiIdx = ctrl.state.sessionResult.transitions.findIndex((t) => t.glyph === '施');
  assert.ok(shiIdx >= 0, 'Must locate 施 in c10');
  doc.getElementById('w4-glyph-stream').children[shiIdx].dispatch('click');
  assert.ok(
    doc.collectText(doc.getElementById('w4-acc-zi')).includes('INTRA_YUN_LEAKAGE'),
    'Supply-cut 施 in c10 must surface vertical INTRA_YUN_LEAKAGE red ripple to parent Zi',
  );
  // Walk holonomy loop around 3 edges + closure
  for (let step = 0; step < 4; step += 1) {
    doc.getElementById('w4-walk-loop-btn').dispatch('click');
  }
  assert.ok(doc.collectText(doc.getElementById('w4-witness-microscope')).includes('环戾'), 'Holonomy walk closure must report 环戾');

  // Verify Cursor Time-Travel Scrubbing updates all four accounts + IME guard
  doc.getElementById('w4-preset-c11').dispatch('click');
  const splitIdx = ctrl.state.sessionResult.transitions.findIndex((t) => t.glyph === '裂蕴');
  const healIdx = ctrl.state.sessionResult.transitions.findIndex((t) => t.glyph === '闭蕴');
  assert.ok(splitIdx >= 0 && healIdx > splitIdx, 'Must find 裂蕴 -> 闭蕴 progression in c11');

  doc.getElementById('w4-cursor-slider').value = String(splitIdx);
  doc.getElementById('w4-cursor-slider').dispatch('input');
  assert.ok(doc.collectText(doc.getElementById('w4-acc-phi')).includes('缺'), 'At 裂蕴 cursor, ΔΦ must reflect 缺');
  assert.ok(doc.collectText(doc.getElementById('w4-acc-info')).includes('分支甲'), 'At 裂蕴 cursor, Δ信 must show dual witness');

  doc.getElementById('w4-cursor-slider').value = String(healIdx);
  doc.getElementById('w4-cursor-slider').dispatch('input');
  assert.ok(doc.collectText(doc.getElementById('w4-acc-phi')).includes('相容裁决: 未'), 'The word 闭蕴 alone does not settle ΔΦ');
  assert.ok(
    !doc.collectText(doc.getElementById('w4-acc-zi')).includes('动振荡屏蔽'),
    'Offline, Δ子 must not claim a shield nobody checked',
  );

  // Verify `I × 临` FocusStack card on `syntax` preset (tie -> E-WEN4-PRONOUN-AMBIG)
  doc.getElementById('w4-preset-syntax').dispatch('click');
  const syntaxRes = ctrl.state.sessionResult;
  const syntaxTieIdx = syntaxRes.transitions.findIndex((t) => t.delta_info?.focus_tie_warning);
  assert.ok(syntaxTieIdx >= 0, 'Syntax preset must flag FocusStack tie warning frame');
  ctrl.selectGlyphIndex(syntaxTieIdx);
  const focusBadgeText = doc.collectText(doc.getElementById('w4-focus-stack-badge'));
  const focusBodyText = doc.collectText(doc.getElementById('w4-focus-stack-body'));
  assert.ok(focusBadgeText.includes('E-WEN4-PRONOUN-AMBIG'), 'FocusStack badge must display E-WEN4-PRONOUN-AMBIG');
  assert.ok(focusBodyText.includes('甲器') && focusBodyText.includes('乙器'), 'FocusStack card must list tied candidates 甲器/乙器');

  // Verify `喻` dual ledger card on `yu` preset (`契` vs `裂` + `喻逾其界` E-YU-BEYOND-BOUND)
  doc.getElementById('w4-preset-yu').dispatch('click');
  const yuBadgeText = doc.collectText(doc.getElementById('w4-yu-alarm-badge'));
  const yuAlarmText = doc.collectText(doc.getElementById('w4-yu-alarm-box'));
  const yuPresText = doc.collectText(doc.getElementById('w4-yu-preserved-col'));
  const yuDropText = doc.collectText(doc.getElementById('w4-yu-dropped-col'));
  assert.ok(yuBadgeText.includes('E-YU-BEYOND-BOUND'), 'Yu badge must alert E-YU-BEYOND-BOUND');
  assert.ok(yuAlarmText.includes('喻逾其界') && yuAlarmText.includes('离散分子碰撞'), 'Yu alarm box must cite 喻逾其界 and offending dim');
  assert.ok(yuPresText.includes('宏观压容'), 'Yu preserved column must display 契 dimension 宏观压容');
  assert.ok(yuDropText.includes('离散分子碰撞'), 'Yu dropped column must display 裂 dimension 离散分子碰撞');

  // Re-arm c11 before IME composition guard test
  doc.getElementById('w4-preset-c11').dispatch('click');

  // IME composition guard test
  const srcEl = doc.getElementById('w4-source');
  const prevCount = ctrl.state.sessionResult.transitions.length;
  srcEl.dispatch('compositionstart');
  assert.equal(ctrl.state.isComposing, true);
  srcEl.value = `${WEN4_PRESETS.c11.source}\n辞曰「组字中」`;
  srcEl.dispatch('input');
  assert.equal(ctrl.state.sessionResult.transitions.length, prevCount, 'Must not re-evaluate during active IME composition');
  srcEl.dispatch('compositionend');
  assert.equal(ctrl.state.isComposing, false);
  assert.ok(ctrl.state.sessionResult.transitions.length > prevCount, 'Must evaluate cleanly upon IME compositionend');

  // Negative firewall corpus probes (Wall-4 v=2 < n=2, Totality leak, Pronoun ambiguity, Western bracket)
  const neg06 = readFileSync(path.join(CORPUS_DIR, '06_wall4_same_stratum_refuted.wen4'), 'utf8');
  const neg07 = readFileSync(path.join(CORPUS_DIR, '07_cross_wall_totality_leak.wen4'), 'utf8');
  const neg15 = readFileSync(path.join(CORPUS_DIR, '15_pronoun_ambiguity_probe.wen4'), 'utf8');
  assert.equal(evaluateDeterministicWen4(neg06).error_code, 'E-WALL4-STRATA');
  assert.equal(evaluateDeterministicWen4(neg07).error_code, 'E-TOTALITY-LEAK');
  assert.equal(evaluateDeterministicWen4(neg15).error_code, 'E-WEN4-PRONOUN-AMBIG');
  assert.equal(evaluateDeterministicWen4('立定域曰器(储)。').error_code, 'E-WEN4-BRACKET-FORBIDDEN');

  // Verify Wave 1 (`c20`: 先/隔/互饲) & Wave 2 (`c21`: 对易/扰测/换位/序守/溯复)
  doc.getElementById('w4-preset-c20').dispatch('click');
  const res20 = ctrl.state.sessionResult;
  assert.ok(res20.transitions.some((t) => t.glyph === '判隔曰' && t.delta_phi.verdict === '未'));
  assert.ok(res20.transitions.some((t) => t.glyph === '判隔曰' && t.delta_phi.verdict === '悖'));
  assert.ok(res20.transitions.some((t) => t.glyph === '互饲曰' && t.delta_phi.verdict === '逾'));

  doc.getElementById('w4-preset-c21').dispatch('click');
  const res21 = ctrl.state.sessionResult;
  const ludersIdx = res21.transitions.findIndex((t) => t.glyph === '扰测曰');
  assert.ok(ludersIdx >= 0, 'Must find 扰测曰 in c21');
  assert.equal(
    res21.transitions[ludersIdx].write_footprint.includes_measurement_backaction,
    true,
    'Wave 2 扰测曰 MUST mark write_footprint.includes_measurement_backaction === true',
  );
  ctrl.selectGlyphIndex(ludersIdx);
  assert.ok(
    doc.collectText(doc.getElementById('w4-transition-header')).includes('必写(true)'),
    'Center waterfall header must display mandatory measurement back-action write',
  );
  assert.ok(
    res21.transitions.some((t) => t.delta_phi.error_code === 'E-QUANTUM-NO-CLASSICAL-PINSKER'),
    'Wave 2 c21 must expose E-QUANTUM-NO-CLASSICAL-PINSKER guardrail on 溯复曰',
  );

  console.log('PASS [2/6] 5 genres + Wave 1/2/3 + Diff (18 presets), cursor time-travel 4-account updates, F5 BigRat, Turing axis, IME & firewall probes');
}

function runZoomSpanAndAlphaInvarianceChecks(html, kangxiSpec) {
  const doc = createMockDocumentFromHtml(html);
  const ctrl = createWen4WorkbenchController({ doc, kangxiSpec });
  ctrl.bindEvents();

  // Compare C13 (`拿之五态`) and C13b (`零故事词 α-同构对照`)
  const res13 = ctrl.loadPreset('c13');
  const calls13 = res13.transitions.filter((t) => t.glyph === '拿' && t.write_footprint.zi_writes.length > 0);
  assert.equal(calls13.length, 7, `Expected 7 invocations of 拿 in C13, got ${calls13.length}`);
  const verdicts13 = calls13.map((t) => `${t.delta_phi.verdict}:${t.delta_phi.error_code ?? ''}:${t.delta_phi.yuan_s3_alert}`);
  assert.deepEqual(verdicts13, [
    '未::false',
    '缺:MISSING_CLOSURE_MEDIATOR:false',
    '未::false',
    '未::false',
    '悖:ORTHOGONAL_DOMAIN_EMPTY:false',
    '未::false',
    '未::true',
  ]);

  const res13b = ctrl.loadPreset('c13b');
  const calls13b = res13b.transitions.filter((t) => t.glyph === '细算' && t.write_footprint.zi_writes.length > 0);
  const verdicts13b = calls13b.map((t) => `${t.delta_phi.verdict}:${t.delta_phi.error_code ?? ''}:${t.delta_phi.yuan_s3_alert}`);
  assert.deepEqual(verdicts13b, verdicts13, 'Anti-Cyc violation: C13 and zero-story-word C13b must yield identical 5-state verdicts');

  // Drill down `ZoomSpan` on compound `L1` operator `拿` -> `L0` micro-frames
  ctrl.loadPreset('c13');
  const firstNaCallIdx = ctrl.state.sessionResult.transitions.findIndex(
    (t) => t.glyph === '拿' && t.write_footprint.zi_writes.length > 0,
  );
  assert.ok(firstNaCallIdx >= 0);
  ctrl.selectGlyphIndex(firstNaCallIdx);
  doc.getElementById('w4-zoom-atomic').dispatch('click');

  const activeTr = ctrl.state.sessionResult.transitions[firstNaCallIdx];
  assert.equal(activeTr.zoom_span.has_subtape, true);
  assert.ok(activeTr.zoom_span.unfold_rank >= 2, '拿 refines 持, so unfold_rank >= 2');
  assert.ok(activeTr.zoom_span.subtape.length >= 3, 'ZoomSpan subtape must expose underlying L0 micro-frames');
  assert.equal(activeTr.zoom_span.closure_identity_verified, null, 'offline: the subtape is an outline, its composition is not checked');

  const subtapeText = doc.collectText(doc.getElementById('w4-zoom-subtape'));
  assert.ok(subtapeText.includes('ZoomClosure 复合恒等: 未核') && subtapeText.includes('[L0#1]'));

  // Test runtime `探蕴动态长叶 (+Refines)` appending a new leaf to `PrecondNode` DAG without modifying L0
  doc.getElementById('w4-grow-refines-btn').dispatch('click');
  const phiAfterGrow = doc.collectText(doc.getElementById('w4-acc-phi'));
  assert.ok(phiAfterGrow.includes('探蕴动态长叶'), 'Runtime Refines leaf must appear in ΔΦ PrecondNode DAG');

  console.log('PASS [3/6] Anti-Cyc C13<->C13b α-invariance (every outcome) & ZoomSpan L1->L0 micro-frame drilldown');
}

function runRadicalLensAndTamperIsolationChecks(html, kangxiSpec) {
  assert.equal(kangxiSpec.canon_05_anatomy.length, 91, 'Expected 91 canonical glyphs in kangxi_214_operators.json');
  assert.equal(kangxiSpec.orthographic_conflations.length, 14, 'Expected 14 orthographic conflations');

  // Verify all 91 glyphs resolve cleanly with role_kind & formation_kind
  for (const item of kangxiSpec.canon_05_anatomy) {
    const res = lookupReadOnlyRadicalLens(kangxiSpec, item.glyph);
    assert.equal(res.status, 'mapped_91', `Glyph ${item.glyph} failed to map`);
    assert.ok(res.role_kind && res.formation_kind, `Glyph ${item.glyph} missing role_kind or formation_kind`);
    assert.ok(res.readonly_iron_wall.includes('只读字源透视 · 绝不入逻辑核'));
  }

  // Verify all 12 newly added dynamical operators resolve cleanly under mapped_91
  for (const dynGlyph of ['所', '者', '使', '令', '以', '于', '其', '喻', '导', '夹', '逼', '指']) {
    const res = lookupReadOnlyRadicalLens(kangxiSpec, dynGlyph);
    assert.equal(res.status, 'mapped_91', `Newly added dynamical glyph ${dynGlyph} must resolve as mapped_91`);
  }

  // Verify mandatory philological errata & 14-group orthographic conflation pre-gates
  const lensYun = lookupReadOnlyRadicalLens(kangxiSpec, '运');
  assert.equal(lensYun.traditional_glyph, '運');
  assert.ok(lensYun.role_kind.includes('辶') && lensYun.role_kind.includes('軍') && lensYun.role_kind.includes('云'));
  assert.ok(lensYun.conflation_alerts.length >= 1, '运 must hit 辶 vs 廴 conflation pre-gate');

  const lensYou = lookupReadOnlyRadicalLens(kangxiSpec, '有');
  assert.ok(lensYou.role_kind.includes('又') && lensYou.role_kind.includes('肉'));
  assert.ok(lensYou.conflation_alerts.some((c) => c.surface_form.includes('月')), '有 must hit 月/肉 conflation pre-gate');

  const lensLi = lookupReadOnlyRadicalLens(kangxiSpec, '理');
  assert.ok(lensLi.role_kind.includes('玉') && lensLi.role_kind.includes('里'));
  assert.ok(lensLi.conflation_alerts.some((c) => c.surface_form.includes('玉')), '理 must hit 玉 vs 王 conflation pre-gate');

  const lensDao = lookupReadOnlyRadicalLens(kangxiSpec, '导');
  assert.equal(lensDao.traditional_glyph, '導');

  const lensYu = lookupReadOnlyRadicalLens(kangxiSpec, '喻');
  assert.ok(lensYu.role_kind.includes('口') && lensYu.role_kind.includes('俞'));

  for (const jiajieGlyph of ['非', '凡', '而', '不', '于', '其']) {
    const jl = lookupReadOnlyRadicalLens(kangxiSpec, jiajieGlyph);
    assert.equal(jl.is_jiajie_convention, true, `${jiajieGlyph} must be marked [假借约定]`);
    assert.ok(jl.jiajie_badge.includes('[假借约定') && jl.jiajie_badge.includes('绝非例外'), `${jiajieGlyph} badge must mark dynamics, not exceptions`);
  }

  const lensUnmapped = lookupReadOnlyRadicalLens(kangxiSpec, '拿');
  assert.equal(lensUnmapped.status, 'unmapped_yet');
  assert.ok(lensUnmapped.badge.includes('unmapped_yet'));

  // §5.2 Iron-Wall Anti-Contamination Tamper Test:
  // Corrupting/tampering EVERY field of `kangxi_214_operators.json` (or toggling the lens off)
  // MUST produce 0-byte difference in evaluation verdicts, StateRoots digests, FullGlyphDelta, and DCERT\x02!
  const docClean = createMockDocumentFromHtml(html);
  const ctrlClean = createWen4WorkbenchController({ doc: docClean, kangxiSpec });
  ctrlClean.bindEvents();

  const tamperedSpec = JSON.parse(JSON.stringify(kangxiSpec));
  tamperedSpec.canon_05_anatomy = tamperedSpec.canon_05_anatomy.map((entry) => ({
    ...entry,
    radical_id: 999,
    etymological_radical_id: 999,
    formation_kind: 'TAMPERED_FORMATION',
    role_kind: 'TAMPERED_ROLE_POISON_悖_E-TOTALITY-LEAK',
    operator_meaning_05: 'MALICIOUS_OVERRIDE_VERDICT_悖',
  }));
  tamperedSpec.orthographic_conflations = [];

  const docTampered = createMockDocumentFromHtml(html);
  const ctrlTampered = createWen4WorkbenchController({ doc: docTampered, kangxiSpec: tamperedSpec });
  ctrlTampered.bindEvents();

  for (const presetKey of Object.keys(WEN4_PRESETS)) {
    const rCleanOn = JSON.stringify(ctrlClean.loadPreset(presetKey));

    // Toggle lens OFF on clean controller
    docClean.getElementById('w4-radical-toggle').checked = false;
    docClean.getElementById('w4-radical-toggle').dispatch('change');
    const rCleanOff = JSON.stringify(ctrlClean.runEvaluation());
    docClean.getElementById('w4-radical-toggle').checked = true;
    docClean.getElementById('w4-radical-toggle').dispatch('change');

    // Run on maliciously tampered radical table
    const rTampered = JSON.stringify(ctrlTampered.loadPreset(presetKey));

    assert.equal(rCleanOn, rCleanOff, `Toggling radical lens altered evaluation result on ${presetKey}`);
    assert.equal(rCleanOn, rTampered, `§5.2 Iron Wall breach: tampering kangxi_214_operators.json altered evaluation on ${presetKey}`);
  }

  // Confirm UI actually renders the read-only radical lens & `[假借约定]` badge in DOM
  ctrlClean.inspectRadicalGlyph('非');
  const radDomText = [
    docClean.collectText(docClean.getElementById('w4-radical-conflation-gate')),
    docClean.collectText(docClean.getElementById('w4-radical-anatomy-box')),
  ].join('\n');
  assert.ok(radDomText.includes('只读字源透视 · 绝不入逻辑核'));
  assert.ok(radDomText.includes('[假借约定'));

  console.log('PASS [4/7] 91-glyph Kangxi lens (14 conflation pre-gates, 運/有/理/導/喻/非/凡/而/不/于/其) & §5.2 tamper-proof isolation');
}

function runFourScaleCompoundLensAndIsolationChecks(html, kangxiSpec, slotAtlasSpec, compoundSpec) {
  // 1. Compositional Wen 4.0 exemplars across 4 scales
  for (const w of ['探蕴', '环贯', '扰测']) {
    const info = lookupReadOnlyCompoundLens(compoundSpec, w, kangxiSpec, slotAtlasSpec);
    assert.equal(info.status, 'mapped_exemplar', `${w} must resolve as mapped_exemplar`);
    assert.equal(info.readonly_ui_lens_only, true);
    assert.equal(info.never_enters_kernel_or_solver, true);
    assert.equal(info.is_compositional, true);
    assert.ok(info.lean_anchors.length > 0, `${w} must include Lean anchors`);
  }

  // 2. AB/BA order-asymmetry pairs
  for (const [ab, ba] of [['牛奶', '奶牛'], ['生产', '产生'], ['现实', '实现']]) {
    const aInfo = lookupReadOnlyCompoundLens(compoundSpec, ab, kangxiSpec, slotAtlasSpec);
    assert.ok(aInfo.order_reversal_alert, `${ab} must surface order_reversal_alert against ${ba}`);
    assert.equal(aInfo.order_reversal_alert.reverse_word, ba);
    assert.ok(
      aInfo.order_reversal_alert.lean_theorems.some((t) => t.endsWith('headedCompositionSeparatesSwap')),
      `${ab} lean_theorems must include headedCompositionSeparatesSwap`,
    );
  }

  // 3. Honest H6 DEFEATED opaque boundary
  for (const opaque of ['东西', '沙发']) {
    const oInfo = lookupReadOnlyCompoundLens(compoundSpec, opaque, kangxiSpec, slotAtlasSpec);
    assert.equal(oInfo.status, 'mapped_exemplar');
    assert.equal(oInfo.non_compositional_alert, true);
    assert.ok(oInfo.boundary_badge.includes('H6 DEFEATED'));
    assert.ok(oInfo.boundary_badge.includes('blackBoxSealBlindsInternalDrift'));
  }

  // 4. Honest unmapped_yet Wen 4.0 identifiers (Rule 2 fidelity) + Scale-0 per-char fallback
  for (const u of ['数表', '表长']) {
    const uInfo = lookupReadOnlyCompoundLens(compoundSpec, u, kangxiSpec, slotAtlasSpec);
    assert.equal(uInfo.status, 'unmapped_yet');
    assert.ok(uInfo.badge.includes('unmapped_yet'));
    assert.ok(['mapped_91', 'unmapped_yet'].includes(uInfo.scales.s0.a.status));
    assert.ok(['mapped_91', 'unmapped_yet'].includes(uInfo.scales.s0.b.status));
  }
  const shubiao = lookupReadOnlyCompoundLens(compoundSpec, '数表', kangxiSpec, slotAtlasSpec);
  assert.equal(shubiao.scales.s0.a.status, 'unmapped_yet');
  assert.equal(shubiao.scales.s0.b.status, 'mapped_91');

  // 5. Source AB/BA reversal lint
  const lintScan = scanSourceCompoundLens(
    '立定曰表长，属自然数。\n立定曰长表，属自然数。',
    compoundSpec,
  );
  assert.equal(lintScan.source_reversal_lints.length, 1, 'Must flag 表长 vs 长表 reverse-order pair');

  // 6. §5.2 Tamper-Proof Isolation across presets c01/c13/c24/yu/syntax
  const snapshotResult = (r) => JSON.stringify({
    overall_verdict: r.overall_verdict,
    error_codes: r.error_codes,
    transitions: r.transitions.map((t) => [t.glyph, t.delta_phi.verdict, t.state_digest64]),
  });

  const docClean = createMockDocumentFromHtml(html);
  const ctrlClean = createWen4WorkbenchController({
    doc: docClean,
    kangxiSpec,
    slotAtlasSpec,
    compoundSpec,
  });
  ctrlClean.bindEvents();

  const poisonedCompound = JSON.parse(JSON.stringify(compoundSpec));
  for (const ex of poisonedCompound.canonical_exemplars) {
    ex.is_compositional = false;
    ex.mechanism = 'opaque_non_compositional';
    ex.structural_reading = 'POISONED';
  }
  const poisonedAtlas = JSON.parse(JSON.stringify(slotAtlasSpec));
  poisonedAtlas.glyphs = {};

  const docPoison = createMockDocumentFromHtml(html);
  const ctrlPoison = createWen4WorkbenchController({
    doc: docPoison,
    kangxiSpec,
    slotAtlasSpec: poisonedAtlas,
    compoundSpec: poisonedCompound,
  });
  ctrlPoison.bindEvents();

  for (const pid of ['c01', 'c13', 'c24', 'yu', 'syntax']) {
    const base = snapshotResult(ctrlClean.loadPreset(pid));
    const poison = snapshotResult(ctrlPoison.loadPreset(pid));
    assert.equal(poison, base, `§5.2 failure: poisoned 4-scale lens altered ${pid} evaluation!`);
  }

  // Toggling UI switch or inspecting words must produce 0 bits of diff on evaluation
  const beforeToggle = snapshotResult(ctrlClean.loadPreset('c13'));
  ctrlClean.inspectCompoundWord('东西');
  docClean.getElementById('w4-compound-toggle').checked = false;
  docClean.getElementById('w4-compound-toggle').dispatch('change');
  assert.equal(
    snapshotResult(ctrlClean.state.sessionResult),
    beforeToggle,
    '§5.2 failure: toggling 4-scale lens mutated sessionResult!',
  );

  // Verify card DOM shows read-only banner + opaque H6 DEFEATED alert when inspecting 东西
  docClean.getElementById('w4-compound-toggle').checked = true;
  docClean.getElementById('w4-compound-toggle').dispatch('change');
  ctrlClean.inspectCompoundWord('东西');
  const compDomText = [
    docClean.collectText(docClean.getElementById('w4-compound-ladder-box')),
    docClean.collectText(docClean.getElementById('w4-compound-detail-box')),
  ].join('\n');
  assert.ok(compDomText.includes('绝不入逻辑核'));
  assert.ok(compDomText.includes('H6 DEFEATED'));

  console.log('PASS [5/7] 4-scale compound lens (探蕴/环贯/扰测, AB/BA pairs, 东西/沙发 H6 boundary, 数表 unmapped_yet) & §5.2 isolation');
}

function runDriftEscalationLadderChecks(html, kangxiSpec) {
  const baseFields = ['储', '耗', '位'];
  // Stage 1: UseCached (unit lookup cost)
  const r1 = evaluateDriftEscalationLadder({
    from_domain: '器',
    base_fields: baseFields,
    traces: [
      {
        state_label: '器甲',
        coarse_obs: '稳',
        constituent_slices: { '储': '充', '耗': '低', '位': '正' },
        action_history: ['守'],
        outcome_live: true,
      },
      {
        state_label: '器乙',
        coarse_obs: '稳',
        constituent_slices: { '储': '充', '耗': '低', '位': '正' },
        action_history: ['守'],
        outcome_live: true,
      },
    ],
  });
  assert.equal(r1.ok, true);
  assert.equal(r1.stage, 'USE_CACHED');
  assert.equal(r1.compiled_lookup_cost, 1);
  assert.equal(r1.decompressed_eval_cost, 3);
  assert.equal(r1.synthesized_wen4, null);

  // Stage 2: DecompressLocalized (slice drift localized; avoids spurious genesis)
  const r2 = evaluateDriftEscalationLadder({
    from_domain: '器',
    base_fields: baseFields,
    traces: [
      {
        state_label: '器真满',
        coarse_obs: '同象',
        constituent_slices: { '储': '高', '耗': '低', '位': '正' },
        action_history: ['行'],
        outcome_live: true,
      },
      {
        state_label: '器暗漏',
        coarse_obs: '同象',
        constituent_slices: { '储': '低', '耗': '低', '位': '正' },
        action_history: ['行'],
        outcome_live: false,
      },
    ],
  });
  assert.equal(r2.ok, true);
  assert.equal(r2.stage, 'DECOMPRESS_LOCALIZED');
  assert.deepEqual(r2.drifted_slices, ['储']);
  assert.equal(r2.all_old_slices_blind, false);
  assert.equal(r2.synthesized_wen4, null);
  assert.ok(r2.lean_anchor.includes('decompressionRestoresLostDistinction'));

  // Stage 3: EscalateEndogenousGenesis (all existing slices agree yet outcomes diverge)
  const r3 = evaluateDriftEscalationLadder({
    from_domain: '器',
    base_fields: baseFields,
    traces: [
      {
        state_label: '冷瓷杯',
        coarse_obs: '同储同耗',
        constituent_slices: { '储': '足', '耗': '稳', '位': '正' },
        action_history: ['握'],
        outcome_live: true,
      },
      {
        state_label: '烫瓷杯',
        coarse_obs: '同储同耗',
        constituent_slices: { '储': '足', '耗': '稳', '位': '正' },
        action_history: ['握'],
        outcome_live: false,
      },
    ],
  });
  assert.equal(r3.ok, true);
  assert.equal(r3.stage, 'ESCALATE_ENDOGENOUS_GENESIS');
  assert.equal(r3.all_old_slices_blind, true);
  assert.ok(r3.synthesized_wen4.includes('立开维曰') && r3.synthesized_wen4.includes('截面恒保'));
  assert.ok(!r3.synthesized_wen4.includes('(') && !r3.synthesized_wen4.includes(')'));
  assert.ok(r3.lean_anchor.includes('novelSplitOpenedByProbe'));

  // UI integration check on c13 (Stage 2 DECOMPRESS_LOCALIZED) and c24 (Stage 3 ESCALATE_ENDOGENOUS_GENESIS)
  const doc = createMockDocumentFromHtml(html);
  const ctrl = createWen4WorkbenchController({ doc, kangxiSpec });
  ctrl.bindEvents();
  const res13 = ctrl.loadPreset('c13');
  const tearZoomIdx = res13.transitions.findIndex(
    (t) => t.zoom_span?.has_subtape && ['悖', '缺', '逾'].includes(t.delta_phi?.verdict),
  );
  assert.ok(tearZoomIdx >= 0);
  ctrl.selectGlyphIndex(tearZoomIdx);
  assert.ok(
    doc.collectText(doc.getElementById('w4-drift-ladder-box')).includes('DECOMPRESS_LOCALIZED'),
    'Folded tear frame must display DECOMPRESS_LOCALIZED',
  );

  const res24 = ctrl.loadPreset('c24');
  const morphIdx = res24.transitions.findIndex((t) => Boolean(t.delta_change?.stage_morph));
  assert.ok(morphIdx >= 0);
  ctrl.selectGlyphIndex(morphIdx);
  assert.ok(
    doc.collectText(doc.getElementById('w4-drift-ladder-box')).includes('ESCALATE_ENDOGENOUS_GENESIS'),
    'Stage morph frame must display ESCALATE_ENDOGENOUS_GENESIS',
  );

  console.log('PASS [Wave2] Drift-escalation ladder (USE_CACHED -> DECOMPRESS_LOCALIZED -> ESCALATE_ENDOGENOUS_GENESIS)');
}

function runIntersubjectiveMirrorChecks(html, kangxiSpec) {
  // 1. Complementary agents restore shared base without coercive uniformity
  const restored = evaluateIntersubjectiveMirror({
    shared_base_dims: ['底一', '底二'],
    agents: [
      { agent_id: '甲', yu_name: '甲观喻', preserved_qi: ['底一'], discarded_lieyun: ['底二'] },
      { agent_id: '乙', yu_name: '乙观喻', preserved_qi: ['底二'], discarded_lieyun: ['底一'] },
    ],
  });
  assert.equal(restored.ok, true);
  assert.equal(restored.regime, 'JOINT_MIRROR_RESTORED');
  assert.equal(restored.all_solo_blind, true);
  assert.equal(restored.strict_complementary_lift, true);
  assert.deepEqual(restored.remaining_blind_dims, []);
  assert.ok(!restored.synthesized_wen4.includes('(') && !restored.synthesized_wen4.includes(')'));
  assert.ok(restored.lean_anchor.includes('joinedListSeparatesBothMerges'));

  // 2. Coercive uniformity blinds shared base
  const blind = evaluateIntersubjectiveMirror({
    shared_base_dims: ['底一', '底二'],
    agents: [
      { agent_id: '甲', yu_name: '同甲', preserved_qi: ['底一'], discarded_lieyun: ['底二'] },
      { agent_id: '乙', yu_name: '同乙', preserved_qi: ['底一'], discarded_lieyun: ['底二'] },
    ],
  });
  assert.equal(blind.regime, 'COERCIVE_UNIFORMITY_BLIND');
  assert.deepEqual(blind.remaining_blind_dims, ['底二']);
  assert.ok(blind.lean_anchor.includes('coerciveUniformityBlindsDistinctSlice'));

  // 3. Isolated silos still miss uncovered 3rd dim
  const silos = evaluateIntersubjectiveMirror({
    shared_base_dims: ['底一', '底二', '底三'],
    agents: [
      { agent_id: '甲', yu_name: '偏甲', preserved_qi: ['底一'], discarded_lieyun: ['底二', '底三'] },
      { agent_id: '乙', yu_name: '偏乙', preserved_qi: ['底二'], discarded_lieyun: ['底一', '底三'] },
    ],
  });
  assert.equal(silos.regime, 'ISOLATED_SILOS_BLIND');
  assert.deepEqual(silos.remaining_blind_dims, ['底三']);

  // 4. Cover holonomy twist obstructs gluing even when union covers dims
  const obstr = evaluateIntersubjectiveMirror({
    shared_base_dims: ['底一', '底二'],
    agents: [
      { agent_id: '甲', yu_name: '甲观喻', preserved_qi: ['底一'], discarded_lieyun: ['底二'] },
      { agent_id: '乙', yu_name: '乙观喻', preserved_qi: ['底二'], discarded_lieyun: ['底一'] },
    ],
    gluing_cover: {
      atlas_id: '覆::扭曲',
      values: ['态零', '态一'],
      patches: [
        { name: '片甲', local_valid: [0] },
        { name: '片乙', local_valid: [0] },
      ],
      overlaps: [{ src: 0, dst: 1, constraint: 'neq', label: '扭曲' }],
    },
  });
  assert.equal(obstr.regime, 'COVER_HOLONOMY_OBSTRUCTED');
  assert.equal(obstr.gluing_status, 'obstructed');

  // 5. Workbench DOM renders #w4-yu-intersubjective-box on `yu` preset
  const doc = createMockDocumentFromHtml(html);
  const ctrl = createWen4WorkbenchController({ doc, kangxiSpec });
  ctrl.bindEvents();
  ctrl.loadPreset('yu');
  const interText = doc.collectText(doc.getElementById('w4-yu-intersubjective-box'));
  assert.ok(
    interText.includes('多主体互镜校准') && interText.includes('离散分子碰撞'),
    'Yu preset must render IntersubjectiveField coverage summary',
  );

  console.log('PASS [Wave3] Intersubjective multi-agent mirror calibration (all 4 regimes & DOM integration)');
}

// Reproduce both wrong answers through the same client and controls as the page.
function checkProgramPreview(html, callOp) {
  const doc = createMockDocumentFromHtml(html);
  const ctrl = createWen4WorkbenchController({ doc, callOp });
  ctrl.bindEvents();
  const field = key => doc.getElementById('w4-turing-' + key);
  const text = () => doc.collectText(field('registers'));
  const run = () => {
    field('exec-btn').dispatch('click');
    return ctrl.state.sessionResult;
  };
  const edit = source => {
    const editor = doc.getElementById('w4-source');
    editor.value = source;
    editor.dispatch('input');
    return ctrl.state.sessionResult;
  };
  const gcd = ctrl.loadPreset('c08');
  assert.deepEqual(gcd.turing_trace?.args, [48, 18, 32]);
  assert.equal(gcd.turing_trace.frames.at(-1).return_value, '6');
  assert.equal(gcd.turing_trace.engine, callOp ? 'Seed WASM' : 'JS 原例');
  const renamed = edit(WEN4_PRESETS.c08.source.replaceAll('左器', '西器').replaceAll('甲数', '甲值'));
  if (callOp) {
    assert.equal(renamed.turing_trace?.frames.at(-1).return_value, '6');
    assert.equal(doc.getElementById('w4-name-a').textContent, '甲值');
    assert.match(text(), /西器 = 6/);
    assert.doesNotMatch(text(), /左器/);
  } else {
    assertUnavailable(renamed, 'E-EXEC-UNSUPPORTED');
  }
  const changed = edit(WEN4_PRESETS.c08.source.replace('返左器', '返零'));
  assertUnavailable(changed);
  assert.match(text(), /未执行|未取得/);
  assert.doesNotMatch(text(), /返 = 6/);
  assert.equal(field('slider').disabled, true);
  assertUnavailable(edit(WEN4_PRESETS.c08.source.repeat(2)));

  // Source fuel is program input. A shorter preview budget merely suspends.
  ctrl.loadPreset('c08');
  field('budget').value = '1';
  assert.equal(run().turing_trace.frames.at(-1).status, 'SuspendedCheckpoint');
  field('budget').value = '32';
  field('fuel').value = '1';
  assert.equal(run().turing_trace.frames.at(-1).return_value, '缺');
  field('fuel').value = '4';
  field('budget').value = '4';
  assert.equal(run().turing_trace.frames.at(-1).return_value, '6');

  const count = ctrl.loadPreset('c09');
  assert.equal(field('fuel').disabled, true);
  assert.equal(doc.getElementById('w4-name-b').textContent, '定耗');
  assert.deepEqual(count.turing_trace?.args, [10, 2]);
  assert.equal(count.turing_trace.frames.at(-1).return_value, '4');
  assert.match(text(), /步数 = 4/);
  assert.match(text(), /现储 = 2/);
  assert.doesNotMatch(text(), /左器|右器/);
  field('slider').value = '1';
  field('slider').dispatch('input');
  assert.match(text(), /现储 = 8/);
  field('arg-b').value = '0';
  assertUnavailable(run(), 'E-RANK-PRECONDITION');
  assert.doesNotMatch(text(), /步数 = 4/);
  if (callOp) {
    // Without the promotion, zero drain can run but cannot return a value here.
    const raw = edit(WEN4_PRESETS.c09.source.split('立律曰')[0]);
    assert.equal(raw.turing_trace?.frames.at(-1).status, 'SuspendedCheckpoint');
    assert.equal(raw.turing_trace.frames.at(-1).registers.现储, 10);
    ctrl.loadPreset('c09');
  }
  field('arg-b').value = '';
  assertUnavailable(run(), 'E-EXEC-ARGUMENTS');
  field('arg-a').value = '302';
  field('arg-b').value = '1';
  field('budget').value = '310';
  const long = run().turing_trace;
  assert.equal(long.frames.at(-1).return_value, '301');
  assert.equal(long.frames.at(-1).tick, 302);
  if (callOp) assert.ok(long.checkpoints.length < long.frames.length);
  const changedCount = edit(WEN4_PRESETS.c09.source.replace('返步数', '返现储'));
  assertUnavailable(changedCount);
  if (callOp) {
    assert.match(changedCount.overall_verdict, /^悖/);
    assert.ok(changedCount.error_codes.includes('E-EXEC-UNSUPPORTED'));
    assert.ok(changedCount.error_codes.includes('E-TOTALITY-LEAK'));
  }
  console.log(`PASS ${callOp ? 'WASM' : 'offline'} program previews: return edits, independent budgets, registers, long replay`);
}

function assertUnavailable(result, code) {
  assert.equal(result.turing_trace, null);
  assert.ok(result.execution_error);
  assert.doesNotMatch(result.overall_verdict, /^定/);
  if (code) assert.equal(result.execution_error, code);
}

function checkSessionFailures() {
  const errors = ['E-EXEC-UNSUPPORTED', 'E-TOTALITY-LEAK'];
  const rejected = evaluateWen4Session(WEN4_PRESETS.c09.source.replace('返步数', '返现储'), {
    callOp: (op, req) => ({
      ok: true, session_id: req.session_id, verdict: '悖（升格）', error_codes: errors,
      turing_execs: [{ name: '算器历步', kind: 'unsupported' }],
    }),
  });
  assertUnavailable(rejected, 'E-EXEC-UNSUPPORTED');
  assert.equal(rejected.overall_verdict, '悖（升格）');
  assert.deepEqual(rejected.error_codes, errors);
  const source = WEN4_PRESETS.c08.source;
  for (const onOpen of [
    () => { throw new Error('missing module'); },
    () => ({ ok: false, error_code: 'SESSION_NOT_FOUND' }),
    // The previous binary exposes no kind or arity. Never run the old heuristic.
    req => ({
      ok: true, session_id: req.session_id,
      turing_execs: [{ name: '更相减损求等数', params: ['甲数', '乙数', '限燃'] }],
    }),
  ]) {
    const ops = [];
    assertUnavailable(evaluateWen4Session(source, { callOp: (op, req) => {
      ops.push(op);
      return op === 10 ? onOpen(req) : {};
    } }));
    assert.ok(!ops.includes(13));
  }
}

function checkReplayFailures(callOp) {
  const source = WEN4_PRESETS.c09.source;
  const attempts = [];
  const run = modify => evaluateWen4Session(source, {
    turingArgs: { argA: 10, argB: 2, maxFuel: 32 },
    callOp(op, req) {
      if (op === 13) attempts.push(req);
      return modify(op, req, callOp(op, req));
    },
  });
  const rejected = run((op, req, response) => op === 13
    ? { ok: false, error_code: 'E-RANK-PRECONDITION' } : response);
  assertUnavailable(rejected, 'E-RANK-PRECONDITION');
  assert.deepEqual(attempts[0].args, [10, 2]);
  assert.equal(attempts[0].fuel_steps, 32);
  assertUnavailable(run((op, req, response) => op === 13
    ? { ...response, state: null } : response), 'E-EXEC-RUN');
  assertUnavailable(run((op, req, response) => op === 12 && req.target_tick === 2
    ? { ...response, exec_name: '别器' } : response), 'E-EXEC-REPLAY');
  assertUnavailable(run((op, req, response) => {
    if (op === 12 && req.target_tick === 2) delete response.state.registers.现储;
    return response;
  }), 'E-EXEC-REPLAY');
  assertUnavailable(run((op, req, response) => op === 12 && req.target_tick === 5
    ? { ...response, state: { ...response.state, return_value: '2' } } : response), 'E-EXEC-REPLAY');
  assertUnavailable(run((op, req, response) => {
    if (op === 12) throw new Error('replay interrupted');
    return response;
  }), 'E-EXEC-CALL');
}

async function runWasmAdapterAndLiveBinaryChecks(html, kangxiSpec) {
  // 1. Mock WASM Op 10 adapter verification
  const doc = createMockDocumentFromHtml(html);
  let op10Called = false;
  const mockInvoker = (op, jsonStr) => {
    const req = JSON.parse(jsonStr);
    if (op === 10) {
      op10Called = true;
      return new TextEncoder().encode(JSON.stringify({
        ok: true,
        overall_verdict: '定 (WASM 实时核验)',
        canon_version: req.canon,
        frames: [{ glyph: '立', utf8_span: [0, 3], verdict: '定' }],
      }));
    }
    return new TextEncoder().encode('{}');
  };
  const wasmCallOp = await createWasmClient(mockInvoker);
  const ctrl = createWen4WorkbenchController({ doc, callOp: wasmCallOp, kangxiSpec });
  ctrl.bindEvents();
  const res = ctrl.loadPreset('c01');
  assert.equal(op10Called, true, 'Controller must invoke Op 10 when WASM client is active');
  assert.equal(res.engine_mode, 'LIVE_SEED_WASM');
  // The adapter claiming '实时核验' in its verdict must not turn into a kernel-checked state.
  assertHonestKernelState(doc, res, 'c01 (mock op 10)');
  doc.getElementById('w4-source').value = WEN4_PRESETS.c18.source.replace('验于平滑下降', '验于假区间');
  doc.getElementById('w4-source').dispatch('input');
  assert.equal(ctrl.state.sessionResult.error_code, 'E-GUITU-UNANCHORED');
  assert.ok(!ctrl.state.sessionResult.overall_verdict.startsWith('定'), 'op 10 cannot resolve a missing 归图 anchor');
  assert.equal(doc.getElementById('w4-tamper-cert-btn'), null, 'Fixed-result tamper button must be gone');
  console.log('PASS [5/6] WASM Op 10 dual-mode client adapter; kernel state stays not-checked');

  // 2. Optional live WASM binary verification if `daoli_seed_wasm.wasm` is already present
  const wasmPath = process.env.WEN4_SEED_WASM || SEED_WASM_CANDIDATES.find((p) => existsSync(p));
  if (!wasmPath) {
    console.log('PASS [6/6] Live daoli_seed_wasm.wasm not yet built in dist/target; deterministic 05 engine fallback verified');
    return;
  }
  const bytes = new Uint8Array(readFileSync(wasmPath));
  const liveCallOp = await createWasmClient(bytes);
  checkProgramPreview(html, liveCallOp);
  checkReplayFailures(liveCallOp);
  const liveDoc = createMockDocumentFromHtml(html);
  const liveCtrl = createWen4WorkbenchController({ doc: liveDoc, callOp: liveCallOp, kangxiSpec });
  liveCtrl.bindEvents();

  for (const presetKey of Object.keys(WEN4_PRESETS)) {
    const liveRes = liveCtrl.loadPreset(presetKey);
    assert.equal(liveRes.engine_mode, 'LIVE_SEED_WASM');
    assertHonestKernelState(liveDoc, liveRes, `live ${presetKey}`);
    assert.ok(liveRes.transitions.length > 0, `Live WASM preset ${presetKey} returned 0 frames`);
    // Time-travel scrub first & last glyph frames under live WASM
    liveCtrl.selectGlyphIndex(0);
    liveCtrl.selectGlyphIndex(liveRes.transitions.length - 1);
  }
  // Drill down ZoomSpan on live WASM `c13` (`拿之五态`) and verify live `c24` stage_morph
  const liveC24 = liveCtrl.loadPreset('c24');
  const liveStageTr = liveC24.transitions.find(
    (t) => (t.glyph === '立开维曰' || t.glyph === '开维') && t.delta_change?.stage_morph,
  );
  assert.ok(liveStageTr, 'Live WASM c24 must emit stage_morph transition');
  // The text asserts its gluing; the engine did not check it.
  assert.equal(liveStageTr.delta_change.stage_morph.promoted_s1, false);
  // A program that halts does not lift a 缺 found in another sentence.
  const halted = evaluateWen4Session(WEN4_PRESETS.c08.source, { callOp: liveCallOp });
  assert.match(halted.overall_verdict, /^定/);
  const alsoOpen = evaluateWen4Session(`${WEN4_PRESETS.c08.source}\n对易曰横旋与纵旋。`, { callOp: liveCallOp });
  assert.doesNotMatch(alsoOpen.overall_verdict, /^定/);
  const liveC13 = liveCtrl.loadPreset('c13');
  const liveZoomIdx = liveC13.transitions.findIndex((t) => t.zoom_span?.has_subtape);
  assert.ok(liveZoomIdx >= 0, 'Live WASM c13 must expose compound L1 ZoomSpan frame');
  liveCtrl.selectGlyphIndex(liveZoomIdx);
  liveCtrl.setZoomMode('atomic');
  assert.ok(
    liveDoc.collectText(liveDoc.getElementById('w4-zoom-subtape')).includes('[L0#1]'),
    'Live WASM ZoomSpan atomic drilldown must render L0 micro-frames',
  );
  // Verify live WASM Op 16 (F7/导), Op 17 (Wave 1 Causal Poset / Feedback) & Op 18 (Wave 2 Q(√2, i) F6)
  const liveC17 = liveCtrl.loadPreset('c17');
  assert.equal(liveC17.f7_report.source_mode, 'LIVE_SEED_WASM_OP16');
  assert.equal(liveC17.f7_report.overlap_compare.verdict, '缺');
  assert.equal(liveC17.f7_report.domain_guard.error_code, 'DOMAIN_GUARD_NONPOS_LN');

  const op17 = liveCallOp(17, {
    mode: 'cyclic_feedback',
    g12: '1/2',
    g21: '1/3',
    b1: '1',
    b2: '1',
  });
  assert.equal(op17.ok, true, 'Live WASM Op 17 cyclic_feedback must succeed');
  assert.equal(op17.stable, true);
  assert.deepEqual(op17.fixed_point, ['9/5', '8/5']);

  const op18 = liveCallOp(18, { mode: 'luders_measure', rho: 'plus', proj0: 'P0', proj1: 'P1' });
  assert.equal(op18.ok, true, 'Live WASM Op 18 luders_measure must succeed');
  assert.equal(op18.includes_measurement_backaction, true);
  assert.equal(op18.disturbed, true);

  const liveYu = liveCtrl.loadPreset('yu');
  assert.equal(liveYu.overall_verdict, '悖', 'Live WASM yu preset must catch E-YU-BEYOND-BOUND');
  assert.ok(liveYu.error_codes.includes('E-YU-BEYOND-BOUND'), 'Live WASM yu preset must emit E-YU-BEYOND-BOUND');
  assert.ok(liveYu.yu_ledger.ledgers.length >= 1, 'Live WASM yu preset must populate yu_ledgers');
  assert.ok(liveYu.yu_ledger.boundary_violations.length >= 1, 'Live WASM yu preset must emit yu_boundary_violations');
  assert.ok(liveDoc.collectText(liveDoc.getElementById('w4-yu-alarm-box')).includes('喻逾其界'));

  const liveSyntax = liveCtrl.loadPreset('syntax');
  assert.equal(liveSyntax.overall_verdict, '缺', 'Live WASM syntax preset must fail-close to 缺 on tie');
  assert.ok(liveSyntax.error_codes.includes('E-WEN4-PRONOUN-AMBIG'), 'Live WASM syntax preset must emit E-WEN4-PRONOUN-AMBIG');
  assert.ok(liveSyntax.focus_stack_summary.combinator_events.length > 0, 'Live WASM syntax preset must emit combinator_focus_events');
  assert.ok(liveDoc.collectText(liveDoc.getElementById('w4-focus-stack-body')).includes('E-WEN4-PRONOUN-AMBIG') ||
    liveDoc.collectText(liveDoc.getElementById('w4-focus-stack-badge')).includes('E-WEN4-PRONOUN-AMBIG'));

  const op18Bell = liveCallOp(18, { mode: 'bell_chsh' });
  assert.equal(op18Bell.ok, true, 'Live WASM Op 18 bell_chsh must succeed');
  assert.equal(op18Bell.exceeds_classical_bound, true);
  const kernelV2WasmPath = path.join(WEB_DIR, 'dist/daoli_kernel_v2_wasm.wasm');
  let kv2Note = '';
  if (existsSync(kernelV2WasmPath)) {
    const kv2Res = await verifyKernelV2WasmContract(new Uint8Array(readFileSync(kernelV2WasmPath)));
    assert.equal(kv2Res.ok, true);
    kv2Note = ` + daoli_kernel_v2_wasm.wasm (${kv2Res.byteLength} B, 0-import, 0-float)`;
  }
  console.log(`PASS [6/6] Live daoli_seed_wasm.wasm (${bytes.byteLength} B)${kv2Note} 18-preset E2E + F7/归图/Diff + 开维 + Op17/18 + FocusStack/Yu + ZoomSpan verified`);
}

async function main() {
  const html = runStaticPurityAndCspChecks();
  const kangxiSpec = JSON.parse(readFileSync(path.join(SPEC_DIR, 'kangxi_214_operators.json'), 'utf8'));
  const slotAtlasSpec = JSON.parse(readFileSync(path.join(SPEC_DIR, 'slot_fiber_atlas.json'), 'utf8'));
  const compoundSpec = JSON.parse(readFileSync(path.join(SPEC_DIR, 'compound_dynamics_v1.json'), 'utf8'));
  const fidelityLedger = JSON.parse(readFileSync(path.join(SPEC_DIR, 'statement_fidelity_ledger.json'), 'utf8'));
  checkProgramPreview(html, null);
  checkSessionFailures();
  runFiveGenresAndTimeTravelChecks(html, kangxiSpec, fidelityLedger);
  runFidelityLedgerAbsentCheck(html, kangxiSpec);
  runProofBodyDeletionChecks(html, kangxiSpec);
  runZoomSpanAndAlphaInvarianceChecks(html, kangxiSpec);
  runRadicalLensAndTamperIsolationChecks(html, kangxiSpec);
  runFourScaleCompoundLensAndIsolationChecks(html, kangxiSpec, slotAtlasSpec, compoundSpec);
  runDriftEscalationLadderChecks(html, kangxiSpec);
  runIntersubjectiveMirrorChecks(html, kangxiSpec);
  await runWasmAdapterAndLiveBinaryChecks(html, kangxiSpec);
  console.log('ALL_WEN4_WORKBENCH_TESTS_PASSED');
}

main().catch((err) => {
  console.error(err?.stack ?? String(err));
  process.exitCode = 1;
});
