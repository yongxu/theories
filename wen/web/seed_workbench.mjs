// Seed Wen Workbench (`wen/web/seed_workbench.mjs`)
// 100% offline, zero external HTTP/HTTPS fetches, pure DOM element APIs, zero inline styles,
// zero hardcoded story/inference rules (purely renders `daoli_seed_wasm.wasm` Ops 1/2/4/8/9).

import { instantiateBufferModule } from '../runtime/daoli_host.mjs';

const SVG_NS = 'http://www.w3.org/2000/svg';
const utf8Decoder = new TextDecoder('utf-8', { fatal: true });

export const OVERALL_CERTIFICATION = 'NEVER_CERTIFIED_BY_FINITE_LOGS';
export const NORMATIVE_FIREWALL = 'NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS';

const DELTA_GLYPH = Object.freeze({
  LOSS: { symbol: '\u25bc', cls: 'lw-tok is-loss', label: '\u0394I < 0' },
  PRESERVE: { symbol: '\u2261', cls: 'lw-tok is-preserve', label: '\u0394I = 0' },
  GAIN: { symbol: '\u25b2', cls: 'lw-tok is-gain', label: '\u0394I > 0' },
  FALSIFY: { symbol: '\u26a1', cls: 'lw-tok is-falsify', label: '\u22a5' },
  OPEN: { symbol: '\u25c7', cls: 'lw-tok is-open', label: '\u7f3a/\u7565' },
  '\u25bc': { symbol: '\u25bc', cls: 'lw-tok is-loss', label: '\u0394I < 0' },
  '\u2261': { symbol: '\u2261', cls: 'lw-tok is-preserve', label: '\u0394I = 0' },
  '\u25b2': { symbol: '\u25b2', cls: 'lw-tok is-gain', label: '\u0394I > 0' },
  '\u26a1': { symbol: '\u26a1', cls: 'lw-tok is-falsify', label: '\u22a5' },
  '\u25c7': { symbol: '\u25c7', cls: 'lw-tok is-open', label: '\u7f3a/\u7565' },
});

const SHIELD_LABELS = Object.freeze({
  INTRA_YUN_LEAKAGE: '\u5185\u8574\u4e0a\u900f (\u9759\u6001\u4e0d\u53ef\u5c4f\u853d)',
  INTER_YUN_AGGREGATION_LEAKAGE: '\u8de8\u8574\u5408\u900f (\u9ad8\u5c42\u5408\u5e76\u81f4\u76f2)',
  DYNAMIC_OSCILLATION_SHIELDED: '\u52a8\u632f\u8361\u5c4f\u853d (\u52a8\u6001\u5145\u5206\u975e\u5fc5\u8981)',
});

function el(doc, tag, attrs = {}, text = null) {
  const node = doc.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (v === null || v === undefined || v === false) continue;
    node.setAttribute(k, String(v));
  }
  if (text !== null) node.textContent = String(text);
  return node;
}

function svgEl(doc, tag, attrs = {}, text = null) {
  const node = doc.createElementNS(SVG_NS, tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (v === null || v === undefined || v === false) continue;
    node.setAttribute(k, String(v));
  }
  if (text !== null) node.textContent = String(text);
  return node;
}

function verdictBadgeClass(status) {
  if (status === '\u5b9a') return 'lw-badge is-ok';
  if (status === '\u22a5') return 'lw-badge is-bad';
  return 'lw-badge is-warn';
}

export async function createWasmClient(bytesOrInvoker) {
  if (typeof bytesOrInvoker === 'function') {
    return (op, payload) => {
      const raw = bytesOrInvoker(op, JSON.stringify(payload ?? {}));
      return JSON.parse(utf8Decoder.decode(raw));
    };
  }
  const invoke = await instantiateBufferModule(bytesOrInvoker, {
    label: 'daoli_seed_wasm',
    strictExports: false,
  });
  return (op, payload) => {
    const raw = invoke(op, JSON.stringify(payload ?? {}));
    return JSON.parse(utf8Decoder.decode(raw));
  };
}

export function evaluateSingle(callOp, source, opts = {}) {
  const evalRes = callOp(1, { source, ...opts });
  const traceRes = callOp(8, { source, def_env: evalRes.def_env, ...opts });
  return { evalRes, traceRes };
}

export function evaluateDraftBridge(callOp, prose, opts = {}) {
  return callOp(2, { prose, source: prose, ...opts });
}

export function evaluateAnalogy(callOp, sourceA, sourceB, opts = {}) {
  return callOp(4, { source_a: sourceA, source_b: sourceB, ...opts });
}

export function unfoldGlyph(callOp, glyph, targetRank = 0, defEnv = null, opts = {}) {
  const payload = { glyph, target_rank: targetRank, ...opts };
  if (defEnv !== null && defEnv !== undefined) payload.def_env = defEnv;
  return callOp(9, payload);
}

export function advanceWalkLoop(holonomy, currentStep = -1) {
  const edges = Array.isArray(holonomy?.edges)
    ? holonomy.edges
    : (Array.isArray(holonomy?.patch_relations) ? holonomy.patch_relations : []);
  if (!edges.length) return { step: -1, nodeIdx: 0, twisted: Boolean(holonomy?.twisted), status: '\u7f3a' };
  const nextStep = (currentStep + 1) % (edges.length + 1);
  if (nextStep === edges.length) {
    return {
      step: nextStep,
      nodeIdx: 0,
      twisted: Boolean(holonomy?.twisted),
      status: holonomy?.twisted ? '\u22a5' : '\u5b9a',
    };
  }
  return { step: nextStep, nodeIdx: (nextStep + 1) % edges.length, twisted: false, status: '\u22a4' };
}

export function renderHolonomySvg(doc, holonomy, walkState = null) {
  const w = 320;
  const h = 150;
  const svg = svgEl(doc, 'svg', { viewBox: `0 0 ${w} ${h}`, class: 'lw-svg', role: 'img', 'aria-label': 'Holonomy Cycle' });
  const nodes = Array.isArray(holonomy?.cycle_nodes) && holonomy.cycle_nodes.length
    ? [...new Set(holonomy.cycle_nodes)]
    : (Array.isArray(holonomy?.cycle) && holonomy.cycle.length ? [...new Set(holonomy.cycle)] : ['p0', 'p1', 'p2']);
  const coords = nodes.length === 3
    ? [[160, 28], [62, 118], [258, 118]]
    : nodes.map((_, idx) => [48 + ((w - 96) * idx) / Math.max(1, nodes.length - 1), h / 2]);
  const rels = Array.isArray(holonomy?.edges)
    ? holonomy.edges
    : (Array.isArray(holonomy?.patch_relations) ? holonomy.patch_relations : []);

  for (let i = 0; i < nodes.length && nodes.length >= 2; i += 1) {
    const j = (i + 1) % nodes.length;
    const [x1, y1] = coords[i];
    const [x2, y2] = coords[j];
    const rel = rels[i] ?? {};
    const isTwist = Boolean(rel.twisted) || rel.locally_consistent === false || String(rel.transition ?? '').includes('flip');
    svg.append(svgEl(doc, 'line', {
      x1: String(x1),
      y1: String(y1),
      x2: String(x2),
      y2: String(y2),
      class: isTwist ? 'lw-hol-edge-twist' : 'lw-hol-edge-ok',
    }));
  }

  nodes.forEach((label, idx) => {
    const [cx, cy] = coords[idx];
    const isActive = walkState && walkState.nodeIdx === idx;
    const isBad = isActive && walkState.status === '\u22a5';
    const cls = isBad ? 'lw-hol-node is-bad' : (isActive ? 'lw-hol-node is-active' : 'lw-hol-node');
    svg.append(svgEl(doc, 'circle', { cx: String(cx), cy: String(cy), r: '17', class: cls }));
    svg.append(svgEl(doc, 'text', { x: String(cx), y: String(cy + 4), 'text-anchor': 'middle', class: 'lw-hol-text' }, label));
  });
  return svg;
}

export function renderMicroscope(doc, container, traceResult, selectedIdx, onSelect) {
  if (!container) return;
  container.replaceChildren();
  const steps = Array.isArray(traceResult?.steps)
    ? traceResult.steps
    : (Array.isArray(traceResult?.tokens) ? traceResult.tokens : []);
  if (!steps.length) {
    container.append(el(doc, 'span', { class: 'lw-badge' }, '无逐字轨迹'));
    return;
  }
  steps.forEach((step, idx) => {
    const di = step.delta_info ?? step.delta_i ?? 'PRESERVE';
    const meta = DELTA_GLYPH[di] ?? DELTA_GLYPH.PRESERVE;
    const cls = idx === selectedIdx ? `${meta.cls} is-selected` : meta.cls;
    const rankStr = step.op_rank !== undefined ? `#${step.op_rank}` : '';
    const tokIdx = step.token_idx ?? step.idx ?? idx;
    const btn = el(
      doc,
      'button',
      { type: 'button', class: cls, 'data-token-idx': String(tokIdx), title: `${meta.label} · ${step.stratum ?? 'S1'}` },
      `${step.glyph ?? ''}${rankStr}${meta.symbol}`,
    );
    btn.addEventListener('click', () => onSelect?.(step, idx));
    container.append(btn);
  });
}

function flattenTreeNodes(node, out = []) {
  if (!node || typeof node !== 'object') return out;
  out.push(node);
  if (Array.isArray(node.children)) {
    for (const ch of node.children) flattenTreeNodes(ch, out);
  }
  return out;
}

export function renderUnfoldDag(doc, container, unfoldResult) {
  if (!container) return;
  container.replaceChildren();
  const nodes = Array.isArray(unfoldResult?.nodes)
    ? unfoldResult.nodes
    : (unfoldResult?.tree ? flattenTreeNodes(unfoldResult.tree) : []);
  const stops = Array.isArray(unfoldResult?.s2_guard_stops) ? unfoldResult.s2_guard_stops : [];
  if (!nodes.length && !stops.length) {
    container.append(el(doc, 'span', { class: 'lw-badge' }, '点击派生词或拖动滑块展开'));
    return;
  }
  for (const n of nodes) {
    const shareTag = n.shared_ref ? ` (同见 #${n.shared_ref})` : '';
    const txt = `L${n.rank ?? n.layer ?? 0} ${n.glyph ?? n.label ?? n.id ?? ''}${shareTag}`;
    container.append(el(doc, 'div', { class: n.stratum === 'S2' ? 'lw-dag-node is-s2-stop' : 'lw-dag-node' }, txt));
    if (n.s2_guard) {
      container.append(el(doc, 'div', { class: 'lw-dag-node is-s2-stop' }, `S2 守卫: ${n.s2_guard}`));
    }
  }
  for (const s of stops) {
    const msg = `S2 守卫闸门: ${s.glyph ?? ''} · 境 ${s.horizon ?? ''} · 失效条件 ${s.invalidated_by ?? ''}`;
    container.append(el(doc, 'div', { class: 'lw-dag-node is-s2-stop' }, msg));
  }
}

export function renderTokenDiff(doc, container, step) {
  if (!container) return;
  container.replaceChildren();
  if (!step) {
    container.textContent = '点击任意词元以查看 C_{k-1} → C_k 状态差分。';
    return;
  }
  const lines = [
    `词元: ${step.glyph ?? ''} (#${step.token_idx ?? step.idx ?? 0})`,
    `层级: ${step.stratum ?? 'S1'} · ΔI: ${step.delta_info ?? step.delta_i ?? 'PRESERVE'} · 判后: ${step.verdict_after ?? step.verdict_so_far ?? ''}`,
    `Δ蕴: ${JSON.stringify(step.delta_fiber ?? step.delta_yun ?? {})}`,
    `账本差分: ${JSON.stringify(step.ledger_diff ?? { cursor_focus: step.cursor_focus, cursor_depth: step.cursor_depth, retired: step.retired })}`,
  ];
  container.textContent = lines.join('\n');
}

export function renderWitnessPanel(doc, container, evalRes, walkState, onWalkStep) {
  if (!container) return;
  container.replaceChildren();
  const shieldCode = evalRes?.firewall_code ?? evalRes?.witness?.shield_tag ?? '';
  if (SHIELD_LABELS[shieldCode]) {
    const cls = shieldCode === 'DYNAMIC_OSCILLATION_SHIELDED' ? 'lw-badge is-ok' : 'lw-badge is-bad';
    container.append(el(doc, 'div', { class: cls }, `${shieldCode}: ${SHIELD_LABELS[shieldCode]}`));
  }
  const w = evalRes?.witness;
  if ((!w || w.kind === 'none') && !evalRes?.holonomy_loop) {
    container.append(el(doc, 'div', { class: 'lw-kv-box' }, evalRes?.summary ?? '当前无反例见证'));
    return;
  }
  if (w?.kind === 'yun_split_pair' || w?.pair || evalRes?.witness_pair) {
    const wp = w ?? evalRes.witness_pair;
    const grid = el(doc, 'div', { class: 'lw-witness-grid' });
    const u1 = Array.isArray(wp.pair) ? wp.pair[0] : (wp.u1 ?? wp.state_a ?? 'u1');
    const u2 = Array.isArray(wp.pair) ? wp.pair[1] : (wp.u2 ?? wp.state_b ?? 'u2');
    grid.append(
      el(doc, 'div', { class: 'lw-witness-cell' }, `u₁: ${typeof u1 === 'object' ? JSON.stringify(u1) : u1}`),
      el(doc, 'div', { class: 'lw-witness-cell' }, `u₂: ${typeof u2 === 'object' ? JSON.stringify(u2) : u2}`),
    );
    container.append(grid);
  } else if (w) {
    container.append(el(doc, 'div', { class: 'lw-kv-box' }, `${w.kind ?? 'witness'}: ${JSON.stringify(w)}`));
  }
  const hol = w?.kind === 'holonomy_cycle' ? w : evalRes?.holonomy_loop;
  if (hol) {
    container.append(renderHolonomySvg(doc, hol, walkState));
    const btn = el(doc, 'button', { type: 'button', class: 'lw-quiet', 'data-action': 'walk-loop' }, '绕环走一圈 (Walk Loop)');
    btn.addEventListener('click', () => onWalkStep?.(hol));
    container.append(btn);
  }
}

export function renderAnalogyPanel(doc, container, analogyRes) {
  if (!container) return;
  container.replaceChildren();
  if (!analogyRes) return;
  const rep = analogyRes.analogy_report ?? analogyRes;
  container.append(
    el(doc, 'div', { class: 'lw-kv-box' }, `归 (ker φ): ${JSON.stringify(rep.quotient_kernel ?? [])}`),
    el(doc, 'div', { class: 'lw-kv-box' }, `契 (bijection): ${JSON.stringify(rep.equivariant_map ?? {})}`),
    el(doc, 'div', { class: 'lw-kv-box' }, `属 (B \\ im φ): ${JSON.stringify(rep.ambient_sidechannels ?? [])}`),
  );
  if (Array.isArray(rep.torn_fibers) && rep.torn_fibers.length) {
    container.append(el(doc, 'div', { class: 'lw-badge is-bad' }, `撕裂之蕴: ${JSON.stringify(rep.torn_fibers)}`));
  }
}

export function renderDraftBridgePanel(doc, container, draftRes, onAdopt) {
  if (!container) return;
  container.replaceChildren();
  if (!draftRes) return;
  container.append(
    el(doc, 'div', { class: 'lw-badge is-warn' }, `信任封顶: ${draftRes.trust_badge ?? 'S2_UNTRUSTED_SKETCH'}`),
    el(doc, 'div', { class: 'lw-kv-box' }, `dropped_terms: ${JSON.stringify(draftRes.dropped_terms ?? [])}`),
    el(doc, 'div', { class: 'lw-kv-box' }, `候选文言草案: ${draftRes.draft_wen ?? ''}`),
  );
  if (draftRes.draft_wen) {
    const adoptBtn = el(doc, 'button', { type: 'button', class: 'lw-primary', 'data-action': 'adopt-draft' }, '人工采纳为 L1_NATIVE_WEN');
    adoptBtn.addEventListener('click', () => onAdopt?.(draftRes.draft_wen));
    container.append(adoptBtn);
  }
}

export function renderLexiconSidebar(doc, defsEl, guardsEl, evalRes, onUnfold) {
  if (defsEl) {
    defsEl.replaceChildren();
    const defs = Array.isArray(evalRes?.defined_symbols) ? evalRes.defined_symbols : [];
    for (const d of defs) {
      const btn = el(
        doc,
        'button',
        { type: 'button', class: d.stratum === 'S2' ? 'lw-badge is-warn' : 'lw-badge is-ok' },
        `${d.glyph} #${d.rank ?? 0} · ${d.stratum ?? 'S1'} [展开]`,
      );
      btn.addEventListener('click', () => onUnfold?.(d.glyph));
      defsEl.append(btn);
    }
  }
  if (guardsEl) {
    guardsEl.replaceChildren();
    const guards = Array.isArray(evalRes?.s2_guards) ? evalRes.s2_guards : [];
    for (const g of guards) {
      guardsEl.append(el(doc, 'div', { class: 'lw-badge is-warn' }, `${g.glyph ?? ''} (${g.horizon ?? ''})`));
    }
  }
}

export function createWorkbenchController({ doc, callOp, elements = {} }) {
  const state = {
    mode: 'single',
    zoomRank: 5,
    simulateShift: false,
    selectedTokenIdx: -1,
    focusedGlyph: null,
    walkState: null,
    lastEval: null,
    lastTrace: null,
    lastUnfold: null,
    lastAnalogy: null,
    lastDraft: null,
  };

  function getEl(id) {
    return elements[id] ?? doc.getElementById(id);
  }

  function syncUi() {
    const sourceBCol = getEl('lw-source-b-col');
    const editorWrap = getEl('lw-editor-wrap');
    const analogyCard = getEl('lw-analogy-card');
    const draftCard = getEl('lw-draft-card');
    if (sourceBCol) sourceBCol.hidden = state.mode !== 'analogy';
    if (editorWrap) editorWrap.className = state.mode === 'analogy' ? 'lw-editors is-dual' : 'lw-editors';
    if (analogyCard) analogyCard.hidden = state.mode !== 'analogy';
    if (draftCard) draftCard.hidden = state.mode !== 'draft';

    for (const [m, id] of [['single', 'lw-mode-single'], ['analogy', 'lw-mode-analogy'], ['draft', 'lw-mode-draft']]) {
      const btn = getEl(id);
      if (btn) btn.setAttribute('aria-pressed', String(state.mode === m));
    }

    const active = state.mode === 'draft' ? state.lastDraft : (state.mode === 'analogy' ? state.lastAnalogy : state.lastEval);
    const vBadge = getEl('lw-badge-verdict');
    const sBadge = getEl('lw-badge-stratum');
    const tBadge = getEl('lw-badge-trust');
    const verdict = active?.epistemic_status ?? active?.verdict ?? '待检';
    if (vBadge) {
      vBadge.className = verdictBadgeClass(verdict);
      vBadge.textContent = verdict;
    }
    if (sBadge) sBadge.textContent = active?.stratum ?? 'S1';
    if (tBadge) tBadge.textContent = active?.trust_badge ?? (active?.sealable_to_dcert ? 'S1_SEALABLE' : 'LOCAL_OFFLINE');

    const clauseBox = getEl('lw-clause-badges');
    if (clauseBox) {
      clauseBox.replaceChildren();
      const clauses = Array.isArray(state.lastEval?.clause_badges) ? state.lastEval.clause_badges : [];
      for (const c of clauses) {
        clauseBox.append(el(doc, 'span', { class: verdictBadgeClass(c.epistemic_status) }, c.label ?? c.epistemic_status));
      }
    }

    renderMicroscope(doc, getEl('lw-microscope'), state.lastTrace, state.selectedTokenIdx, (step, idx) => {
      state.selectedTokenIdx = idx;
      renderTokenDiff(doc, getEl('lw-token-diff'), step);
      if (step?.glyph) runUnfold(step.glyph);
      else syncUi();
    });
    renderUnfoldDag(doc, getEl('lw-unfold-dag'), state.lastUnfold);
    renderWitnessPanel(doc, getEl('lw-witness-panel'), active, state.walkState, (hol) => {
      state.walkState = advanceWalkLoop(hol, state.walkState?.step ?? -1);
      syncUi();
    });
    renderAnalogyPanel(doc, getEl('lw-analogy-panel'), state.lastAnalogy);
    renderDraftBridgePanel(doc, getEl('lw-draft-panel'), state.lastDraft, (wenText) => {
      const srcEl = getEl('lw-source');
      if (srcEl) srcEl.value = wenText;
      state.mode = 'single';
      runCurrent();
    });
    renderLexiconSidebar(doc, getEl('lw-live-defs'), getEl('lw-s2-guards'), state.lastEval, (g) => runUnfold(g));
  }

  function runUnfold(glyph) {
    state.focusedGlyph = glyph;
    state.lastUnfold = unfoldGlyph(callOp, glyph, state.zoomRank, state.lastEval?.def_env ?? null, {
      simulate_shift: state.simulateShift,
    });
    syncUi();
    return state.lastUnfold;
  }

  function runCurrent() {
    const source = getEl('lw-source')?.value ?? '';
    const sourceB = getEl('lw-source-b')?.value ?? '';
    const statusEl = getEl('lw-status');
    state.walkState = null;
    if (state.mode === 'single') {
      const { evalRes, traceRes } = evaluateSingle(callOp, source, { simulate_shift: state.simulateShift });
      state.lastEval = evalRes;
      state.lastTrace = traceRes;
      const defs = Array.isArray(evalRes?.defined_symbols) ? evalRes.defined_symbols : [];
      if (defs.length && !state.focusedGlyph) state.focusedGlyph = defs[0].glyph;
      if (state.focusedGlyph) {
        state.lastUnfold = unfoldGlyph(callOp, state.focusedGlyph, state.zoomRank, evalRes?.def_env ?? null, {
          simulate_shift: state.simulateShift,
        });
      }
    } else if (state.mode === 'analogy') {
      state.lastAnalogy = evaluateAnalogy(callOp, source, sourceB);
    } else if (state.mode === 'draft') {
      state.lastDraft = evaluateDraftBridge(callOp, source);
    }
    if (statusEl) statusEl.textContent = '完成';
    syncUi();
    return state;
  }

  function setMode(mode) {
    state.mode = mode;
    syncUi();
  }

  function setZoomRank(rank) {
    state.zoomRank = Number(rank);
    const label = getEl('lw-zoom-label');
    if (label) label.textContent = `L${state.zoomRank}`;
    if (state.focusedGlyph) runUnfold(state.focusedGlyph);
    else syncUi();
  }

  function setSimulateShift(enabled) {
    state.simulateShift = Boolean(enabled);
    runCurrent();
  }

  function bindEvents() {
    getEl('lw-mode-single')?.addEventListener('click', () => setMode('single'));
    getEl('lw-mode-analogy')?.addEventListener('click', () => setMode('analogy'));
    getEl('lw-mode-draft')?.addEventListener('click', () => setMode('draft'));
    getEl('lw-run-btn')?.addEventListener('click', () => runCurrent());
    getEl('lw-clear-btn')?.addEventListener('click', () => {
      const src = getEl('lw-source');
      if (src) src.value = '';
      state.lastEval = null;
      state.lastTrace = null;
      state.lastUnfold = null;
      syncUi();
    });
    getEl('lw-zoom-slider')?.addEventListener('input', (ev) => setZoomRank(ev.target.value));
    getEl('lw-shift-toggle')?.addEventListener('change', (ev) => setSimulateShift(ev.target.checked));
    getEl('lw-export-lean')?.addEventListener('click', () => {
      const out = getEl('lw-export-out');
      if (!out) return;
      out.hidden = false;
      const active = state.lastEval;
      if (!active || active.stratum === 'S3' || active.stratum === 'U' || !active.lean4_skeleton) {
        out.textContent = '[不可导出] 无 S1 Lean 4 骨架（S2/S3/U 受防火墙保护）';
      } else {
        out.textContent = active.lean4_skeleton;
      }
    });
    getEl('lw-export-wen')?.addEventListener('click', () => {
      const out = getEl('lw-export-out');
      if (!out) return;
      out.hidden = false;
      out.textContent = getEl('lw-source')?.value ?? '';
    });
  }

  return { state, bindEvents, runCurrent, runUnfold, setMode, setZoomRank, setSimulateShift, syncUi };
}

async function bootBrowser() {
  if (typeof window === 'undefined' || typeof document === 'undefined') return;
  if (!document.getElementById('lw-source')) return;
  const statusEl = document.getElementById('lw-status');
  try {
    const resp = await fetch('./dist/daoli_seed_wasm.wasm');
    if (!resp.ok) throw new Error(`HTTP ${resp.status}`);
    const bytes = new Uint8Array(await resp.arrayBuffer());
    const callOp = await createWasmClient(bytes);
    const ctrl = createWorkbenchController({ doc: document, callOp });
    ctrl.bindEvents();
    ctrl.syncUi();
  } catch (err) {
    if (statusEl) statusEl.textContent = `未加载 WASM: ${err?.message ?? err}`;
  }
}

bootBrowser();
