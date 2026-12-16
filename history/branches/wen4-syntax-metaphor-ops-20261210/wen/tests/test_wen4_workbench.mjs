// Headless Node E2E, Strict-CSP Static Audit & §5.2 Radical-Lens Isolation Test Suite
// for `wen/web/wen4_workbench.{html,css,mjs}`.
// Run under Node 23: `node --no-maglev wen/tests/test_wen4_workbench.mjs`

import assert from 'node:assert/strict';
import { existsSync, readFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import {
  CANON_VERSION,
  WEN4_PRESETS,
  createWasmClient,
  createWen4WorkbenchController,
  evaluateDeterministicWen4,
  lookupReadOnlyRadicalLens,
  rat,
  ratAdd,
  ratStr,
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
    if (id === 'w4-turing-fuel') n.value = '32';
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
  const selfTest = readFileSync(THIS_FILE, 'utf8');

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
  assert.ok(!domSinkRe.test(mjs), 'Forbidden HTML injection sink found in wen4_workbench.mjs');
  assert.ok(!domSinkRe.test(html), 'Forbidden HTML injection sink found in wen4_workbench.html');
  assert.ok(!/\beval\s*\(|\bnew\s+Function\b/.test(mjs), 'Forbidden dynamic code evaluation in wen4_workbench.mjs');
  assert.ok(!/\bstyle\s*=/.test(html), 'Inline style= attribute forbidden in wen4_workbench.html');
  assert.ok(!/\.style\b|setAttribute\s*\(\s*['"]style['"]/.test(mjs), 'Inline style manipulation forbidden in wen4_workbench.mjs');

  // 3. Zero external URLs, zero local home-directory host paths, zero legacy story words, zero bit-golf residue
  for (const [label, content] of [
    ['wen4_workbench.html', html],
    ['wen4_workbench.css', css],
    ['wen4_workbench.mjs', mjs],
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

function runFiveGenresAndTimeTravelChecks(html, kangxiSpec) {
  const doc = createMockDocumentFromHtml(html);
  const ctrl = createWen4WorkbenchController({ doc, kangxiSpec });
  ctrl.bindEvents();

  // Exact BigRat zero-float sanity
  assert.equal(ratStr(ratAdd(rat(1n, 4n), rat(1n, 4n))), '1/2');
  assert.equal(CANON_VERSION, '05-wen4-first-principles');

  // Test all 6 genres across 10 presets (8 existing + 2 new syntax/metaphor presets)
  const expectedChecks = [
    { id: 'c01', title: '器守不竭', verdictSub: '定', leanExport: true },
    { id: 'c05', title: '理二述理一', verdictSub: '定', leanExport: true },
    { id: 'c08', title: '更相减损运', verdictSub: '定', leanExport: false },
    { id: 'c10', title: '长平绝粮纪', verdictSub: '闭', leanExport: false },
    { id: 'c11', title: '寒驿共炉', verdictSub: '定', leanExport: false },
    { id: 'c13', title: '拿之五态', verdictSub: '五态完备', leanExport: false },
    { id: 'c13b', title: 'α-同构零故事词', verdictSub: '五态完备', leanExport: false },
    { id: 'c14', title: '混并硬币', verdictSub: '定', leanExport: true },
    { id: 'c16', title: '对偶三律', verdictSub: '定', leanExport: true },
    { id: 'c17', title: '夹逼与取对', verdictSub: '定', leanExport: true },
    { id: 'c18', title: '平滑下降桥', verdictSub: '定', leanExport: false },
    { id: 'syntax', title: '语法算子：所者使以于与临焦点栈', verdictSub: '缺', leanExport: false },
    { id: 'yu', title: '科学建模与隐喻：立喻曰与喻逾其界', verdictSub: '悖', leanExport: false },
  ];

  for (const item of expectedChecks) {
    doc.getElementById(`w4-preset-${item.id}`).dispatch('click');
    const res = ctrl.state.sessionResult;
    assert.ok(res && res.transitions.length > 5, `Preset ${item.id} (${item.title}) produced empty transitions`);
    assert.ok(
      res.overall_verdict.includes(item.verdictSub),
      `Preset ${item.id} verdict mismatch: got ${res.overall_verdict}, expected ${item.verdictSub}`,
    );
    assert.equal(
      res.kernel_v2_cert.allows_lean_0ax_export,
      item.leanExport,
      `Preset ${item.id} 0-ax Lean export gate mismatch`,
    );

    // Verify lossless sequential `commit_delta` digest chain & FrameAssertion across 100% of glyphs
    for (let i = 0; i < res.transitions.length; i += 1) {
      const tr = res.transitions[i];
      assert.equal(tr.frame_verified, true, `FrameAssertion failed at ${item.id} step ${i}`);
      assert.ok(tr.delta_phi && tr.delta_info && tr.delta_change && tr.delta_zi, `Missing 4 accounts at step ${i}`);
      if (i > 0) {
        assert.equal(
          tr.pre_roots.state_digest64,
          res.transitions[i - 1].post_roots.state_digest64,
          `Broken commit_delta state digest chain at ${item.id} step ${i}`,
        );
      }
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
  assert.ok(f7Text16.includes('导(微分环)') && f7Text16.includes('INTERVAL_OVERLAP_UNSEPARATED'));
  assert.ok(f7Text16.includes('DOMAIN_GUARD_NONPOS_LN'));

  doc.getElementById('w4-preset-c18').dispatch('click');
  const c18Res = ctrl.state.sessionResult;
  assert.equal(c18Res.kernel_v2_cert.uses_host_analysis, true);
  assert.equal(c18Res.kernel_v2_cert.lean4_export_error, 'E-EXPORT-HOST-AXIOMS');
  const guituText18 = doc.collectText(doc.getElementById('w4-guitu-panel'));
  assert.ok(guituText18.includes('uses_host_analysis=true') && guituText18.includes('E-EXPORT-HOST-AXIOMS'));
  assert.ok(guituText18.includes('Dao.Analysis.Dynamics.smoothStepDescent'));
  doc.getElementById('w4-export-lean-btn').dispatch('click');
  assert.ok(doc.getElementById('w4-lean-out').textContent.includes('E-EXPORT-HOST-AXIOMS'));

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
  assert.ok(doc.collectText(doc.getElementById('w4-acc-phi')).includes('闭'), 'At 闭蕴 cursor, ΔΦ must update to 闭');
  assert.ok(
    doc.collectText(doc.getElementById('w4-acc-zi')).includes('动振荡屏蔽'),
    'At 闭蕴 cursor, Δ子 must show green DYNAMIC_OSCILLATION_SHIELDED',
  );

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

  // Verify live FocusStack updates, tie warning (E-WEN4-ELLIPSIS-AMBIG), and combinator transitions on `syntax` preset
  doc.getElementById('w4-preset-syntax').dispatch('click');
  const syntaxRes = ctrl.state.sessionResult;
  assert.equal(syntaxRes.error_code, 'E-WEN4-ELLIPSIS-AMBIG');
  const uniqueQiIdx = syntaxRes.transitions.findIndex((t) => t.glyph === '其' && t.delta_phi.verdict === '定');
  const tiedEllipsisIdx = syntaxRes.transitions.findIndex((t) => (t.glyph === '零省略' || t.glyph === '其') && t.delta_phi.error_code === 'E-WEN4-ELLIPSIS-AMBIG');
  assert.ok(uniqueQiIdx >= 0 && tiedEllipsisIdx > uniqueQiIdx, 'syntax preset must progress from unique top 定 to tied E-WEN4-ELLIPSIS-AMBIG');

  ctrl.selectGlyphIndex(uniqueQiIdx);
  const fsUniqueText = doc.collectText(doc.getElementById('w4-focus-stack-body'));
  assert.ok(fsUniqueText.includes('甲炉') && fsUniqueText.includes('唯一栈顶消解 -> 定'), 'At unique 其 cursor, FocusStack must highlight 甲炉');

  ctrl.selectGlyphIndex(tiedEllipsisIdx);
  const fsTiedText = [
    doc.collectText(doc.getElementById('w4-focus-stack-badge')),
    doc.collectText(doc.getElementById('w4-focus-stack-body')),
  ].join('\n');
  assert.ok(fsTiedText.includes('E-WEN4-ELLIPSIS-AMBIG'), 'At tied cursor, FocusStack must raise E-WEN4-ELLIPSIS-AMBIG');
  assert.ok(fsTiedText.includes('乙炉') && fsTiedText.includes('丙炉'), 'FocusStack must display tied candidates 乙炉 and 丙炉');
  for (const combOp of ['所', '者', '使', '令', '以', '于']) {
    assert.ok(fsTiedText.includes(`组合子「${combOp}」`), `FocusStack panel must display combinator ${combOp}`);
  }

  // Verify `喻` 保真—失真双账卡 & live `喻逾其界` red alarm on `yu` preset
  doc.getElementById('w4-preset-yu').dispatch('click');
  const yuPresText = doc.collectText(doc.getElementById('w4-yu-preserved-col'));
  const yuDropText = doc.collectText(doc.getElementById('w4-yu-dropped-col'));
  const yuAlarmText = [
    doc.collectText(doc.getElementById('w4-yu-alarm-badge')),
    doc.collectText(doc.getElementById('w4-yu-alarm-box')),
  ].join('\n');
  assert.ok(yuPresText.includes('通量守恒') && yuPresText.includes('阻降顺阶'), 'Preserved column must list preserved_invariants');
  assert.ok(yuDropText.includes('惯性涡旋') && yuDropText.includes('欧姆热耗'), 'Dropped column must list dropped_fibers');
  assert.ok(yuPresText.includes('复合: 流电喻 ∘ 电群喻'), 'Preserved column must show chained composition');
  assert.ok(yuAlarmText.includes('喻逾其界') && yuAlarmText.includes('E-YU-OUT-OF-FIDELITY'), 'Must raise live red alarm on 喻逾其界');
  assert.ok(yuAlarmText.includes('E-YU-UNAUDITED-DIM'), 'Must report unaudited dimension E-YU-UNAUDITED-DIM');

  console.log('PASS [2/6] 6 genres (10 presets), FocusStack & 喻 dual-ledger UI, F5 BigRat, Turing axis, IME & firewall probes');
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
    '定::false',
    '缺:MISSING_CLOSURE_MEDIATOR:false',
    '定::false',
    '逾:SCALE_BOUND_EXCEEDED:false',
    '悖:ORTHOGONAL_DOMAIN_EMPTY:false',
    '定::false',
    '定::true',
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
  assert.equal(activeTr.zoom_span.closure_identity_verified, true, 'ZoomClosure identity compose(subtape) == Δ_拿 must hold');

  const subtapeText = doc.collectText(doc.getElementById('w4-zoom-subtape'));
  assert.ok(subtapeText.includes('ZoomClosure 复合恒等: PASS') && subtapeText.includes('[L0#1]'));

  // Test runtime `探蕴动态长叶 (+Refines)` appending a new leaf to `PrecondNode` DAG without modifying L0
  doc.getElementById('w4-grow-refines-btn').dispatch('click');
  const phiAfterGrow = doc.collectText(doc.getElementById('w4-acc-phi'));
  assert.ok(phiAfterGrow.includes('探蕴动态长叶'), 'Runtime Refines leaf must appear in ΔΦ PrecondNode DAG');

  // Verify `22 ↔ 22b` α-invariance for `立喻曰` dual ledger & corpus 19/20/21/23 evaluations
  const src16 = readFileSync(path.join(CORPUS_DIR, '19_syntax_suo_zhe_combinators.wen4'), 'utf8');
  const src17 = readFileSync(path.join(CORPUS_DIR, '20_syntax_shi_causative_yi_mediator.wen4'), 'utf8');
  const src18 = readFileSync(path.join(CORPUS_DIR, '21_focus_stack_qi_ellipsis_and_ambig.wen4'), 'utf8');
  const src19 = readFileSync(path.join(CORPUS_DIR, '22_metaphor_yu_fidelity_and_overreach.wen4'), 'utf8');
  const src19b = readFileSync(path.join(CORPUS_DIR, '22b_metaphor_yu_alpha_isomorph.wen4'), 'utf8');
  const src20 = readFileSync(path.join(CORPUS_DIR, '23_syntax_metaphor_classical_fusion.wen4'), 'utf8');

  const r16 = evaluateDeterministicWen4(src16);
  const r17 = evaluateDeterministicWen4(src17);
  const r18 = evaluateDeterministicWen4(src18);
  const r19 = evaluateDeterministicWen4(src19);
  const r19b = evaluateDeterministicWen4(src19b);
  const r20 = evaluateDeterministicWen4(src20);

  assert.equal(r16.overall_verdict, '定');
  assert.equal(r16.kernel_v2_cert.allows_lean_0ax_export, true);
  assert.ok(r17.transitions.some((t) => t.delta_phi.error_code === 'MISSING_CLOSURE_MEDIATOR'), 'C20 must catch missing closure mediator before 以杯盛水');
  assert.equal(r18.error_code, 'E-WEN4-ELLIPSIS-AMBIG');
  assert.equal(r20.overall_verdict, '定');
  assert.equal(r20.kernel_v2_cert.allows_lean_0ax_export, true);

  assert.equal(r19.overall_verdict, r19b.overall_verdict, 'C22 and C22b must have identical overall_verdict');
  assert.equal(r19.error_code, r19b.error_code, 'C22 and C22b must have identical error_code');
  assert.equal(r19.yu_ledger.analogies.length, r19b.yu_ledger.analogies.length);
  assert.deepEqual(
    r19.yu_ledger.analogies.map((a) => [a.preserved_invariants.length, a.dropped_fibers.length]),
    r19b.yu_ledger.analogies.map((a) => [a.preserved_invariants.length, a.dropped_fibers.length]),
    'C22 and C22b dual-ledger sizes must match bijectively',
  );
  assert.deepEqual(
    r19.yu_ledger.queries.map((q) => `${q.verdict}:${q.error_code ?? ''}`),
    r19b.yu_ledger.queries.map((q) => `${q.verdict}:${q.error_code ?? ''}`),
    'Anti-Cyc violation: C22 and zero-story-word C22b must yield identical 喻 verdicts',
  );

  console.log('PASS [3/6] Anti-Cyc C13<->C13b & C22<->C22b α-invariance, corpus 19..23 & ZoomSpan L1->L0 drilldown');
}

function runRadicalLensAndTamperIsolationChecks(html, kangxiSpec) {
  assert.equal(kangxiSpec.canon_05_anatomy.length, 79, 'Expected 79 canonical glyphs in kangxi_214_operators.json');
  assert.equal(kangxiSpec.orthographic_conflations.length, 14, 'Expected 14 orthographic conflations');

  // Verify all 79 glyphs resolve cleanly with role_kind & formation_kind
  for (const item of kangxiSpec.canon_05_anatomy) {
    const res = lookupReadOnlyRadicalLens(kangxiSpec, item.glyph);
    assert.equal(res.status, 'mapped_79', `Glyph ${item.glyph} failed to map`);
    assert.ok(res.role_kind && res.formation_kind, `Glyph ${item.glyph} missing role_kind or formation_kind`);
    assert.ok(res.readonly_iron_wall.includes('只读字源透视 · 绝不入逻辑核'));
  }

  // Verify the 8 new syntax/metaphor glyphs resolve cleanly
  for (const gNew of ['所', '者', '使', '令', '以', '于', '其', '喻']) {
    const resNew = lookupReadOnlyRadicalLens(kangxiSpec, gNew);
    assert.equal(resNew.status, 'mapped_79', `New glyph ${gNew} must resolve in 79-glyph lens`);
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

  for (const jiajieGlyph of ['非', '凡', '而', '不', '于', '其']) {
    const jl = lookupReadOnlyRadicalLens(kangxiSpec, jiajieGlyph);
    assert.equal(jl.is_jiajie_convention, true, `${jiajieGlyph} must be marked [假借约定]`);
    assert.ok(jl.jiajie_badge.includes('[假借约定'), `${jiajieGlyph} badge must contain [假借约定`);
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

  console.log('PASS [4/6] 79-glyph Kangxi lens (14 conflation pre-gates, 所/者/使/令/以/于/其/喻 & 假借约定) & §5.2 tamper-proof isolation');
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
        overall_verdict: '定 (WASM 实时核验)',
        canon_version: req.canon,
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
  console.log('PASS [5/6] WASM Op 10 dual-mode client adapter & 1-bit DCERT\\x02 tamper UI check');

  // 1-bit certificate tamper UI button check
  doc.getElementById('w4-tamper-cert-btn').dispatch('click');
  assert.ok(
    doc.collectText(doc.getElementById('w4-kernel-v2-panel')).includes('E-CERT-PRECOND-MISMATCH'),
    '1-bit cert tamper test must trigger fail-closed rejection badge',
  );

  // 2. Optional live WASM binary verification if `daoli_seed_wasm.wasm` is already present
  const wasmPath = SEED_WASM_CANDIDATES.find((p) => existsSync(p));
  if (!wasmPath) {
    console.log('PASS [6/6] Live daoli_seed_wasm.wasm not yet built in dist/target; deterministic 05 engine fallback verified');
    return;
  }
  const bytes = new Uint8Array(readFileSync(wasmPath));
  const liveCallOp = await createWasmClient(bytes);
  const liveDoc = createMockDocumentFromHtml(html);
  const liveCtrl = createWen4WorkbenchController({ doc: liveDoc, callOp: liveCallOp, kangxiSpec });
  liveCtrl.bindEvents();

  for (const presetKey of Object.keys(WEN4_PRESETS)) {
    const liveRes = liveCtrl.loadPreset(presetKey);
    assert.equal(liveRes.engine_mode, 'LIVE_SEED_WASM');
    assert.ok(liveRes.transitions.length > 0, `Live WASM preset ${presetKey} returned 0 frames`);
    // Time-travel scrub first & last glyph frames under live WASM
    liveCtrl.selectGlyphIndex(0);
    liveCtrl.selectGlyphIndex(liveRes.transitions.length - 1);
  }
  // Drill down ZoomSpan on live WASM `c13` (`拿之五态`)
  const liveC13 = liveCtrl.loadPreset('c13');
  const liveZoomIdx = liveC13.transitions.findIndex((t) => t.zoom_span?.has_subtape);
  assert.ok(liveZoomIdx >= 0, 'Live WASM c13 must expose compound L1 ZoomSpan frame');
  liveCtrl.selectGlyphIndex(liveZoomIdx);
  liveCtrl.setZoomMode('atomic');
  assert.ok(
    liveDoc.collectText(liveDoc.getElementById('w4-zoom-subtape')).includes('[L0#1]'),
    'Live WASM ZoomSpan atomic drilldown must render L0 micro-frames',
  );
  const liveC17 = liveCtrl.loadPreset('c17');
  assert.equal(liveC17.f7_report.source_mode, 'LIVE_SEED_WASM_OP16');
  assert.equal(liveC17.f7_report.overlap_compare.verdict, '缺');
  assert.equal(liveC17.f7_report.domain_guard.error_code, 'DOMAIN_GUARD_NONPOS_LN');
  const kernelV2WasmPath = path.join(WEB_DIR, 'dist/daoli_kernel_v2_wasm.wasm');
  let kv2Note = '';
  if (existsSync(kernelV2WasmPath)) {
    const kv2Res = await verifyKernelV2WasmContract(new Uint8Array(readFileSync(kernelV2WasmPath)));
    assert.equal(kv2Res.ok, true);
    kv2Note = ` + daoli_kernel_v2_wasm.wasm (${kv2Res.byteLength} B, 0-import, 0-float)`;
  }
  console.log(`PASS [6/6] Live daoli_seed_wasm.wasm (${bytes.byteLength} B)${kv2Note} 13-preset E2E + F7/归图 + 语法组合子/立喻 + ZoomSpan verified`);
}

async function main() {
  const html = runStaticPurityAndCspChecks();
  const kangxiSpec = JSON.parse(readFileSync(path.join(SPEC_DIR, 'kangxi_214_operators.json'), 'utf8'));
  runFiveGenresAndTimeTravelChecks(html, kangxiSpec);
  runZoomSpanAndAlphaInvarianceChecks(html, kangxiSpec);
  runRadicalLensAndTamperIsolationChecks(html, kangxiSpec);
  await runWasmAdapterAndLiveBinaryChecks(html, kangxiSpec);
  console.log('ALL_WEN4_WORKBENCH_TESTS_PASSED');
}

main().catch((err) => {
  console.error(err?.stack ?? String(err));
  process.exitCode = 1;
});
