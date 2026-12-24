// Strict-CSP pure DOM/SVG visualizers for Seeing the Way offline IDE (`PRC6` M4.3 + `PRC10` Path B+ v2).
const SVG_NS = 'http://www.w3.org/2000/svg';
const THREE_REGISTER_HEADER = '[理 ⊢ Model Only] | [验 ⊭ Not World / Not Reading] | [独 ⊭ No Ought]';

function makeThreeRegisterHeader(result) {
  const cert = result?.overall_certification ? ` · ${result.overall_certification}` : '';
  return el('div', { class: 'viz-title' }, `${THREE_REGISTER_HEADER}${cert}`);
}

function el(tag, attrs = {}, text = null) {
  const node = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) node.setAttribute(k, String(v));
  if (text !== null) node.textContent = String(text);
  return node;
}

function svgEl(tag, attrs = {}, text = null) {
  const node = document.createElementNS(SVG_NS, tag);
  for (const [k, v] of Object.entries(attrs)) node.setAttribute(k, String(v));
  if (text !== null) node.textContent = String(text);
  return node;
}

function emitUiEvent(container, name, detail) {
  if (typeof container?.dispatchEvent === 'function' && typeof CustomEvent === 'function') {
    container.dispatchEvent(new CustomEvent(name, { bubbles: true, detail }));
  }
}

function appendCopyLean4Block(wrap, leanText, title = '0-Axiom Lean 4 Export') {
  if (typeof leanText !== 'string' || !leanText.trim()) return;
  const hdr = el('div', { class: 'badges' });
  hdr.append(el('span', { class: 'viz-title' }, title));
  const copyBtn = el('button', { type: 'button', class: 'quiet' }, 'Copy Lean 4');
  copyBtn.addEventListener('click', async () => {
    try {
      await navigator.clipboard?.writeText(leanText);
      copyBtn.textContent = 'Copied Lean 4';
      setTimeout(() => { copyBtn.textContent = 'Copy Lean 4'; }, 1500);
    } catch {
      copyBtn.textContent = 'Use Export .lean';
    }
  });
  hdr.append(copyBtn);
  wrap.append(hdr, el('pre', { class: 'lean-export' }, leanText));
}

/** Only a verdict known to be positive is green. An unknown word is not. */
function isPositiveVerdict(verdict) {
  return /^(ACCEPTED|PASSED|PROVED|VERIFIED)(_|$)/.test(verdict) || verdict === '定';
}

function renderMirrorKernelCard(title, verdict) {
  const ok = Boolean(verdict?.ok);
  const card = el('div', { class: `dual-mirror-card ${ok ? 'is-ok' : 'is-bad'}` });
  const hdr = el('div', { class: 'dual-mirror-hdr' });
  hdr.append(
    el('span', {}, title),
    el('span', { class: ok ? 'badge ok' : 'badge bad' }, verdict?.code ?? (ok ? 'ACCEPTED' : 'REJECTED')),
  );
  card.append(hdr);
  if (verdict) {
    const meta = [
      verdict.root_id !== null && verdict.root_id !== undefined ? `root #${verdict.root_id}` : null,
      verdict.stratum ? `stratum=${verdict.stratum}` : null,
      verdict.steps !== null && verdict.steps !== undefined ? `steps=${verdict.steps}` : null,
      verdict.traversals !== null && verdict.traversals !== undefined ? `traversals=${verdict.traversals}` : null,
      verdict.alloc_bytes !== null && verdict.alloc_bytes !== undefined ? `alloc=${verdict.alloc_bytes}B` : null,
    ].filter(Boolean).join(' · ');
    if (meta) card.append(el('div', { class: 'trace-kv' }, meta));
    if (verdict.sha256) card.append(el('div', { class: 'trace-kv' }, `bundle sha256: ${String(verdict.sha256).slice(0, 24)}…`));
    if (!ok && verdict.detail) card.append(el('div', { class: 'trace-kv' }, `detail: ${verdict.detail}`));
  } else {
    card.append(el('div', { class: 'trace-kv' }, 'Not reached (elaboration stopped before kernel replay)'));
  }
  return card;
}

function renderDualMirrorInspector(wrap, result) {
  const hasMirror = Boolean(result.rust_verdict || result.wen_verdict);
  const ok = Boolean(result.ok);
  const agree = result.agree;
  const panel = el('div', {
    class: `dual-mirror-panel ${ok ? 'is-ok' : 'is-rejected'}`,
    'data-panel': 'dual-mirror-inspector',
  });
  panel.append(el('div', { class: 'viz-title' }, 'Dual-Mirror Certificate & Wall-4 Inspector (Rust v1.1 ⇄ Classical Wen)'));

  const badges = el('div', { class: 'badges' });
  if (agree === true && ok) {
    badges.append(el('span', { class: 'badge ok' }, 'AGREE · 2/2 Kernels ACCEPT'));
  } else if (agree === true && !ok) {
    badges.append(el('span', { class: 'badge warn' }, `AGREE · 2/2 Kernels REJECT (${result.rust_verdict?.code ?? result.verdict})`));
  } else if (agree === false) {
    badges.append(el('span', { class: 'badge bad' }, 'MISMATCH · Rust vs Wen Disagree'));
  } else {
    badges.append(el('span', { class: 'badge bad' }, `PRE-KERNEL STOP · ${result.verdict ?? 'REJECTED'}`));
  }
  if (result.goal_origin) {
    badges.append(el('span', { class: result.goal_origin === 'daoli-goal' ? 'badge ok' : 'badge' }, `goal_origin: ${result.goal_origin}`));
  }
  if (result.dcert_bytes !== undefined) {
    badges.append(el('span', { class: 'badge' }, `DCERT: ${result.dcert_bytes} B`));
  }
  if (result.dcert_sha256) {
    badges.append(el('span', { class: 'badge' }, `dcert_sha256: ${String(result.dcert_sha256).slice(0, 16)}…`));
  }
  if (result.tamper_applied) {
    badges.append(el('span', { class: 'badge bad' }, `Tamper Injected: ${result.tamper_applied}`));
  }
  panel.append(badges);

  if (hasMirror) {
    const grid = el('div', { class: 'dual-mirror-grid' });
    grid.append(
      renderMirrorKernelCard('Rust Kernel v1.1 (daoli_kernel_wasm)', result.rust_verdict),
      renderMirrorKernelCard('Classical Wen Kernel (wen-kernel.wasm)', result.wen_verdict),
    );
    panel.append(grid);
  }

  if (result.dcert_hex_preview) {
    panel.append(el('div', { class: 'dual-mirror-hex' }, `DCERT preview: ${result.dcert_hex_preview}`));
  }
  if (result.dcert_sha256) {
    panel.append(el('div', { class: 'trace-kv' }, `SHA-256: ${result.dcert_sha256}${result.root_name ? ` · root: ${result.root_name}` : ''}`));
  }
  if (result.tamper_detail) {
    panel.append(el('p', { class: 'viz-note' }, `Tamper probe: ${result.tamper_detail}`));
  }
  if (result.budget_note) {
    panel.append(el('p', { class: 'viz-note' }, result.budget_note));
  }
  panel.append(el('div', { class: 'dual-mirror-bounds' },
    'Boundaries: NEVER_CERTIFIED_BY_FINITE_LOGS · 验 ⊭ (finite prefix ≠ world) · 独 ⊭ (S1 ⊬ S3) · Wall-4 (层内可闭，层间不封)'));
  wrap.append(panel);
}

function renderElabInfoView(container, result) {
  const wrap = el('div', { class: 'infoview' });
  wrap.append(makeThreeRegisterHeader(result));
  const badges = el('div', { class: 'badges' });
  const ok = Boolean(result.ok);
  badges.append(
    el('span', { class: ok ? 'badge ok' : 'badge bad' }, ok ? 'PROVED · DUAL-MIRROR OK' : `REJECTED · ${result.verdict ?? 'ERROR'}`),
    el('span', { class: 'badge' }, `DCERT: ${result.dcert_bytes ?? 0} B`),
    el('span', { class: result.kernel?.ok ? 'badge ok' : 'badge bad' },
      result.kernel?.ok ? `Kernel SHA256: ${String(result.kernel.sha256 ?? '').slice(0, 12)}…` : 'Kernel: not accepted'),
    el('span', { class: result.lean4 ? 'badge ok' : 'badge' }, result.lean4 ? 'Lean 4 (0-axiom) ready' : 'No Lean export'),
  );
  wrap.append(badges);
  renderDualMirrorInspector(wrap, result);
  if (result.kernel?.ok) {
    wrap.append(el('p', { class: 'viz-note' },
      `Dual-Mirror μCIC kernels replayed root #${result.kernel.root_id} (${result.kernel.steps} steps, ${result.kernel.traversals} traversals), 0 WASI imports.`));
  } else if (result.elab && !result.elab.ok && result.elab.detail) {
    wrap.append(el('p', { class: 'viz-note' }, `Elaborator diagnostic: ${result.elab.detail}`));
  }
  if (Array.isArray(result.module_order) && result.module_order.length) {
    wrap.append(el('p', { class: 'viz-note' },
      `引 module order: ${result.module_order.join(' → ')} (entry ${result.entry ?? '?'}; goal: ${result.goal_origin ?? '?'})`));
  }
  container.append(wrap);
}

function renderDcertReceiptCard(container, result) {
  const wrap = el('div', { class: 'infoview' });
  wrap.append(makeThreeRegisterHeader(result));
  const k = result.kernel ?? {};
  const ok = Boolean(result.ok && k.ok);
  const stratum = k.stratum ?? (ok ? 'S1' : '?');
  const fw2Clean = Boolean(ok && stratum === 'S1');

  const badges = el('div', { class: 'badges' });
  badges.append(
    el('span', { class: ok ? 'badge ok' : 'badge bad' }, ok ? 'ACCEPTED' : `REJECTED · ${k.code ?? result.verdict ?? 'ERROR'}`),
    el('span', { class: 'badge' }, `root_id: #${k.root_id ?? '?'}`),
    el('span', { class: stratum === 'S1' ? 'badge ok' : 'badge bad' }, `stratum: ${stratum}`),
    el('span', { class: fw2Clean ? 'badge ok' : 'badge bad' }, fw2Clean ? 'FW2 Clean S1' : `FW2 Gated (${stratum})`),
    el('span', { class: 'badge' }, `DCERT: ${result.dcert_bytes ?? 0} B`),
  );
  if (result.goal_bytes !== undefined) {
    badges.append(el('span', { class: 'badge' }, `Goal: ${result.goal_bytes} B`));
  }
  wrap.append(badges);

  if (ok || k.sha256) {
    const metrics = el('div', { class: 'smt-grid' });
    metrics.append(
      el('span', { class: 'smt-cell' }, `sha256: ${k.sha256 ?? '?'}`),
      el('span', { class: 'smt-cell' }, `steps: ${k.steps ?? 0}`),
      el('span', { class: 'smt-cell' }, `level_branches: ${k.level_branches ?? 0}`),
      el('span', { class: 'smt-cell' }, `traversals: ${k.traversals ?? 0}`),
      el('span', { class: 'smt-cell' }, `alloc_bytes: ${k.alloc_bytes ?? 0}`),
      el('span', { class: 'smt-cell' }, `arena_used: ${k.arena_used ?? 0}`),
    );
    wrap.append(metrics);
  }
  if (!ok && (k.code || k.detail)) {
    wrap.append(el('p', { class: 'viz-note' }, `Kernel diagnostic: ${k.code ?? 'REJECTED'}${k.detail ? ` — ${k.detail}` : ''}`));
  }
  if (result.rust_verdict || result.wen_verdict) {
    renderDualMirrorInspector(wrap, result);
  }

  if (Array.isArray(result.certificate) && result.certificate.length) {
    const actions = el('div', { class: 'badges' });
    const exportBtn = el('button', { type: 'button', class: 'primary', 'data-dcert-export': 'op6' }, 'Re-Export to 0-Axiom .lean (Op 6)');
    exportBtn.addEventListener('click', () => {
      emitUiEvent(container, 'daoli:dcert-export', {
        certificate: result.certificate,
        budgets: result.budgets_applied ?? {},
      });
    });
    actions.append(exportBtn);
    wrap.append(actions);
  }

  appendCopyLean4Block(wrap, result.lean4, '0-Axiom Lean 4 Export (Op 6)');
  container.append(wrap);
}

function renderModalGraph(container, result) {
  const model = result.model;
  if (!model || !Number.isInteger(model.n) || model.n < 1 || model.n > 16) return;
  const n = model.n;
  const edges = Array.isArray(model.edges) ? model.edges : [];
  const pred = Array.isArray(model.predicate) ? model.predicate : [];
  const w = 440;
  const h = 150;
  const svg = svgEl('svg', { viewBox: `0 0 ${w} ${h}`, class: 'viz-svg', role: 'img', 'aria-label': 'Finite modal state graph' });

  const defs = svgEl('defs');
  const marker = svgEl('marker', { id: 'arrow', viewBox: '0 0 10 10', refX: '9', refY: '5', markerWidth: '6', markerHeight: '6', orient: 'auto-start-reverse' });
  marker.append(svgEl('path', { d: 'M 0 1 L 10 5 L 0 9 z', fill: '#8fae9e' }));
  defs.append(marker);
  svg.append(defs);

  const coords = [];
  for (let i = 0; i < n; i++) {
    const x = n === 1 ? w / 2 : 55 + ((w - 110) * i) / (n - 1);
    const y = h / 2 + (i % 2 === 0 ? -14 : 18);
    coords.push([x, y]);
  }
  for (const [u, v] of edges) {
    if (u < 0 || u >= n || v < 0 || v >= n) continue;
    const [x1, y1] = coords[u];
    const [x2, y2] = coords[v];
    const escapeEdge = Boolean(pred[u]) && !Boolean(pred[v]);
    const dx = x2 - x1;
    const dy = y2 - y1;
    const len = Math.hypot(dx, dy) || 1;
    const pad = 21;
    svg.append(svgEl('line', {
      x1: (x1 + (dx / len) * pad).toFixed(1),
      y1: (y1 + (dy / len) * pad).toFixed(1),
      x2: (x2 - (dx / len) * pad).toFixed(1),
      y2: (y2 - (dy / len) * pad).toFixed(1),
      stroke: escapeEdge ? '#f5b6a4' : '#739184',
      'stroke-width': escapeEdge ? '2.5' : '1.6',
      'marker-end': 'url(#arrow)',
    }));
  }
  for (let i = 0; i < n; i++) {
    const [cx, cy] = coords[i];
    const holds = Boolean(pred[i]);
    svg.append(svgEl('circle', {
      cx: cx.toFixed(1),
      cy: cy.toFixed(1),
      r: '18',
      fill: holds ? '#1e3a2f' : '#3d2220',
      stroke: holds ? '#a7d9bf' : '#f5b6a4',
      'stroke-width': '2',
    }));
    svg.append(svgEl('text', {
      x: cx.toFixed(1),
      y: (cy + 4).toFixed(1),
      'text-anchor': 'middle',
      fill: '#e4efe8',
      'font-size': '11',
    }, `s${i}:${holds ? 'T' : 'F'}`));
  }
  const wrap = el('div', { class: 'infoview' });
  wrap.append(makeThreeRegisterHeader(result));
  wrap.append(el('div', { class: 'viz-title' }, 'Finite State Graph (Mint = P holds, Coral = Escape ¬P)'), svg);
  container.append(wrap);
}

function renderMonitorChart(container, result) {
  const input = result.input_snapshot;
  const traj = Array.isArray(input?.trajectory) ? input.trajectory : [];
  if (!traj.length) return;
  const keys = Object.keys(traj[0]).slice(0, 4);
  if (!keys.length) return;

  const w = 440;
  const h = 150;
  const maxVal = Math.max(2, ...traj.flatMap((row) => keys.map((k) => Number(row[k]) || 0)));
  const svg = svgEl('svg', { viewBox: `0 0 ${w} ${h}`, class: 'viz-svg', role: 'img', 'aria-label': 'Target C observable trajectory chart' });
  const colors = ['#a7d9bf', '#f5b6a4', '#9ec5fe', '#e9d8a6'];
  const chartH = 95;
  const baseY = 120;

  // Threshold line at y=1
  const threshY = baseY - (1 / maxVal) * chartH;
  svg.append(svgEl('line', { x1: '36', y1: threshY.toFixed(1), x2: String(w - 16), y2: threshY.toFixed(1), stroke: '#f5b6a4', 'stroke-dasharray': '4 3', 'stroke-width': '1.2' }));
  svg.append(svgEl('text', { x: '4', y: (threshY + 4).toFixed(1), fill: '#f5b6a4', 'font-size': '10' }, 'max'));

  const groupW = (w - 60) / traj.length;
  const barW = Math.max(8, Math.min(22, (groupW - 12) / keys.length));
  traj.forEach((row, ti) => {
    const gx = 42 + ti * groupW;
    keys.forEach((k, ki) => {
      const val = Number(row[k]) || 0;
      const bh = (val / maxVal) * chartH;
      const bx = gx + ki * (barW + 2);
      const by = baseY - bh;
      const hit = result.triggering_observable === k && val > 1;
      svg.append(svgEl('rect', {
        x: bx.toFixed(1),
        y: by.toFixed(1),
        width: barW.toFixed(1),
        height: Math.max(2, bh).toFixed(1),
        fill: hit ? '#f5b6a4' : colors[ki % colors.length],
        opacity: hit ? '1' : '0.82',
      }));
    });
    svg.append(svgEl('text', { x: (gx + 10).toFixed(1), y: '138', fill: '#a4b7ae', 'font-size': '10' }, `t=${ti}`));
  });

  const wrap = el('div', { class: 'infoview' });
  wrap.append(makeThreeRegisterHeader(result));
  wrap.append(
    el('div', { class: 'viz-title' }, `Rule-2 Trajectory (${keys.join(' · ')}) — Finite prefix never certifies eternal truth`),
    svg,
  );
  container.append(wrap);
}

function renderSmtTable(container, result) {
  const wrap = el('div', { class: 'infoview' });
  wrap.append(makeThreeRegisterHeader(result));
  const badges = el('div', { class: 'badges' });
  const st = String(result.status ?? result.verdict ?? 'UNKNOWN');
  badges.append(
    el('span', { class: st === 'SAT' ? 'badge ok' : 'badge bad' }, `SMT: ${st}`),
    el('span', { class: 'badge' }, 'Exact Rational · 0 Floats'),
  );
  wrap.append(badges);
  const rats = result.model?.rats;
  if (rats && Object.keys(rats).length) {
    const list = el('div', { class: 'smt-grid' });
    for (const [k, r] of Object.entries(rats)) {
      const text = r && typeof r === 'object' && 'num' in r ? `${r.num}${r.den === '1' ? '' : '/' + r.den}` : String(r);
      list.append(el('span', { class: 'smt-cell' }, `${k} = ${text}`));
    }
    wrap.append(list);
  }
  container.append(wrap);
}

function normalizeTheoremEntries(result) {
  const raw = result.theorems ?? result.theorem_results;
  if (!raw) return [];
  if (Array.isArray(raw)) {
    return raw.map((t, idx) => ({
      name: t?.theorem ?? t?.name ?? t?.id ?? `theorem_${idx}`,
      ...t,
    }));
  }
  if (typeof raw === 'object') {
    return Object.entries(raw).map(([name, t]) => ({
      name,
      ...(t && typeof t === 'object' ? t : { status: String(t) }),
    }));
  }
  return [];
}

function renderUnfoldingStateSvg(container, snap) {
  const rawLociInput = snap?.loci;
  const rawLoci = Array.isArray(rawLociInput)
    ? rawLociInput
    : (rawLociInput && typeof rawLociInput === 'object'
      ? Object.entries(rawLociInput).map(([id, obj]) => (typeof obj === 'object' && obj ? { id, ...obj } : { id }))
      : []);
  const rawCouplings = Array.isArray(snap?.couplings) ? snap.couplings : [];
  if (!rawLoci.length && !rawCouplings.length) return;

  const locusMap = new Map();
  for (const l of rawLoci) {
    const id = typeof l === 'string' ? l : (Array.isArray(l) ? l[0] : (l?.id ?? l?.locus_id));
    const val = Array.isArray(l) ? l[1] : l;
    if (id && !locusMap.has(id)) {
      locusMap.set(id, typeof val === 'object' && val ? { id, ...val } : { id });
    }
  }
  for (const c of rawCouplings) {
    const obs = c?.observer ?? c?.observer_locus;
    const tgt = c?.observed ?? c?.observed_locus;
    if (obs && !locusMap.has(obs)) locusMap.set(obs, { id: obs });
    if (tgt && !locusMap.has(tgt)) locusMap.set(tgt, { id: tgt });
  }
  const loci = [...locusMap.values()].slice(0, 12);
  if (!loci.length) return;

  const mutated = new Set(Array.isArray(snap?.unfolding_step?.mutated_loci) ? snap.unfolding_step.mutated_loci : []);
  const observedTarget = snap?.unfolding_step?.observed_locus ?? null;

  const w = 480;
  const h = 155;
  const svg = svgEl('svg', { viewBox: `0 0 ${w} ${h}`, class: 'viz-svg', role: 'img', 'aria-label': 'UnfoldingState loci and immanent couplings' });
  const defs = svgEl('defs');
  const mOk = svgEl('marker', { id: 'c-arrow-ok', viewBox: '0 0 10 10', refX: '9', refY: '5', markerWidth: '6', markerHeight: '6', orient: 'auto-start-reverse' });
  mOk.append(svgEl('path', { d: 'M 0 1 L 10 5 L 0 9 z', fill: '#a7d9bf' }));
  const mBad = svgEl('marker', { id: 'c-arrow-bad', viewBox: '0 0 10 10', refX: '9', refY: '5', markerWidth: '6', markerHeight: '6', orient: 'auto-start-reverse' });
  mBad.append(svgEl('path', { d: 'M 0 1 L 10 5 L 0 9 z', fill: '#f5b6a4' }));
  defs.append(mOk, mBad);
  svg.append(defs);

  const coords = new Map();
  const n = loci.length;
  for (let i = 0; i < n; i++) {
    const x = n === 1 ? w / 2 : 64 + ((w - 128) * i) / (n - 1);
    const y = 96 + (i % 2 === 0 ? -12 : 16);
    coords.set(loci[i].id, [x, y]);
  }

  for (let ci = 0; ci < rawCouplings.length; ci++) {
    const c = rawCouplings[ci];
    const obs = c?.observer ?? c?.observer_locus;
    const tgt = c?.observed ?? c?.observed_locus;
    const p1 = coords.get(obs);
    const p2 = coords.get(tgt);
    if (!p1 || !p2) continue;
    const dist = Array.isArray(c?.disturbance) ? c.disturbance : (c?.disturbance && typeof c.disturbance === 'object' ? Object.entries(c.disturbance) : []);
    const hasDisturbance = dist.length > 0;
    const stroke = hasDisturbance ? '#f5b6a4' : '#a7d9bf';
    const marker = hasDisturbance ? 'url(#c-arrow-bad)' : 'url(#c-arrow-ok)';
    const fiberEntries = Array.isArray(c?.fiber_map) ? c.fiber_map : (c?.fiber_map && typeof c.fiber_map === 'object' ? Object.entries(c.fiber_map) : []);
    const fiberKeys = fiberEntries.map((kv) => Array.isArray(kv) ? kv[0] : String(kv)).join(',');
    const labelText = hasDisturbance
      ? `disturb(${dist.length})${fiberKeys ? ` · ${fiberKeys}` : ''}`
      : `0-backaction${fiberKeys ? ` · ${fiberKeys}` : ''}`;

    if (obs === tgt) {
      const [cx, cy] = p1;
      svg.append(svgEl('path', {
        d: `M ${(cx - 12).toFixed(1)} ${(cy - 18).toFixed(1)} C ${(cx - 24).toFixed(1)} ${(cy - 52).toFixed(1)}, ${(cx + 24).toFixed(1)} ${(cy - 52).toFixed(1)}, ${(cx + 12).toFixed(1)} ${(cy - 18).toFixed(1)}`,
        fill: 'none',
        stroke,
        'stroke-width': '1.8',
        ...(hasDisturbance ? { 'stroke-dasharray': '4 3' } : {}),
        'marker-end': marker,
      }));
      svg.append(svgEl('text', { x: cx.toFixed(1), y: (cy - 48).toFixed(1), 'text-anchor': 'middle', fill: stroke, 'font-size': '9.5' }, labelText));
    } else {
      const [x1, y1] = p1;
      const [x2, y2] = p2;
      const mx = (x1 + x2) / 2;
      const my = Math.min(y1, y2) - 34 - (ci % 2) * 14;
      svg.append(svgEl('path', {
        d: `M ${x1.toFixed(1)} ${(y1 - 18).toFixed(1)} Q ${mx.toFixed(1)} ${my.toFixed(1)} ${x2.toFixed(1)} ${(y2 - 18).toFixed(1)}`,
        fill: 'none',
        stroke,
        'stroke-width': hasDisturbance ? '2.2' : '1.8',
        ...(hasDisturbance ? { 'stroke-dasharray': '4 3' } : {}),
        'marker-end': marker,
      }));
      svg.append(svgEl('text', { x: mx.toFixed(1), y: (my + 4).toFixed(1), 'text-anchor': 'middle', fill: stroke, 'font-size': '9.5' }, labelText));
    }
  }

  for (const l of loci) {
    const [cx, cy] = coords.get(l.id);
    const isMut = mutated.has(l.id);
    const isObs = observedTarget === l.id;
    const stroke = isMut ? '#f5b6a4' : (isObs ? '#a7d9bf' : '#739184');
    const fill = isMut ? '#3d2220' : (isObs ? '#1e3a2f' : '#182822');
    svg.append(svgEl('rect', {
      x: (cx - 38).toFixed(1),
      y: (cy - 16).toFixed(1),
      width: '76',
      height: '32',
      rx: '6',
      fill,
      stroke,
      'stroke-width': (isMut || isObs) ? '2' : '1.4',
    }));
    svg.append(svgEl('text', { x: cx.toFixed(1), y: (cy + 3).toFixed(1), 'text-anchor': 'middle', fill: '#e4efe8', 'font-size': '10.5' }, String(l.id).slice(0, 12)));
    const allowedN = Array.isArray(l.allowed) ? l.allowed.length : 0;
    const blockedN = Array.isArray(l.blocked) ? l.blocked.length : 0;
    if (allowedN || blockedN) {
      svg.append(svgEl('text', { x: cx.toFixed(1), y: (cy + 27).toFixed(1), 'text-anchor': 'middle', fill: '#a4b7ae', 'font-size': '9' }, `+${allowedN} / -${blockedN}`));
    }
  }

  container.append(el('div', { class: 'viz-title' }, 'UnfoldingState Loci & Immanent Coupling (Solid Mint = zero-backaction, Dashed Coral = performative disturbance)'), svg);
}

function renderTrajectorySvg(container, traj) {
  const nodes = Array.isArray(traj?.nodes) ? traj.nodes.slice(0, 16) : [];
  if (!nodes.length) return;
  const edges = Array.isArray(traj.transitions) ? traj.transitions : [];
  const viable = new Set(Array.isArray(traj.viable_nodes) ? traj.viable_nodes : []);
  const basin = new Set(Array.isArray(traj.captured_basin) ? traj.captured_basin : []);
  const initial = traj.initial ?? null;

  const w = 480;
  const h = 148;
  const svg = svgEl('svg', { viewBox: `0 0 ${w} ${h}`, class: 'viz-svg', role: 'img', 'aria-label': 'Trajectory reachability and capture basin' });
  const defs = svgEl('defs');
  const marker = svgEl('marker', { id: 'traj-arrow', viewBox: '0 0 10 10', refX: '9', refY: '5', markerWidth: '6', markerHeight: '6', orient: 'auto-start-reverse' });
  marker.append(svgEl('path', { d: 'M 0 1 L 10 5 L 0 9 z', fill: '#8fae9e' }));
  defs.append(marker);
  svg.append(defs);

  const coords = new Map();
  const n = nodes.length;
  for (let i = 0; i < n; i++) {
    const x = n === 1 ? w / 2 : 58 + ((w - 116) * i) / (n - 1);
    const y = 84 + (i % 2 === 0 ? -10 : 14);
    coords.set(nodes[i], [x, y]);
  }

  for (const edge of edges) {
    if (!Array.isArray(edge) || edge.length < 2) continue;
    const [u, v] = edge;
    const p1 = coords.get(u);
    const p2 = coords.get(v);
    if (!p1 || !p2) continue;
    const inBasin = basin.has(u) && basin.has(v);
    const stroke = inBasin ? '#f5b6a4' : (viable.has(v) ? '#a7d9bf' : '#739184');
    if (u === v) {
      const [cx, cy] = p1;
      svg.append(svgEl('path', {
        d: `M ${(cx - 10).toFixed(1)} ${(cy - 17).toFixed(1)} C ${(cx - 22).toFixed(1)} ${(cy - 52).toFixed(1)}, ${(cx + 22).toFixed(1)} ${(cy - 52).toFixed(1)}, ${(cx + 10).toFixed(1)} ${(cy - 17).toFixed(1)}`,
        fill: 'none',
        stroke,
        'stroke-width': '1.7',
        'marker-end': 'url(#traj-arrow)',
      }));
    } else {
      const [x1, y1] = p1;
      const [x2, y2] = p2;
      const dx = x2 - x1;
      const dy = y2 - y1;
      const len = Math.hypot(dx, dy) || 1;
      const pad = 20;
      svg.append(svgEl('line', {
        x1: (x1 + (dx / len) * pad).toFixed(1),
        y1: (y1 + (dy / len) * pad).toFixed(1),
        x2: (x2 - (dx / len) * pad).toFixed(1),
        y2: (y2 - (dy / len) * pad).toFixed(1),
        stroke,
        'stroke-width': '1.8',
        'marker-end': 'url(#traj-arrow)',
      }));
    }
  }

  for (const node of nodes) {
    const [cx, cy] = coords.get(node);
    const isViable = viable.has(node);
    const isBasin = basin.has(node);
    const fill = isBasin ? '#3d2220' : (isViable ? '#1e3a2f' : '#182822');
    const stroke = isBasin ? '#f5b6a4' : (isViable ? '#a7d9bf' : '#739184');
    svg.append(svgEl('circle', {
      cx: cx.toFixed(1),
      cy: cy.toFixed(1),
      r: '18',
      fill,
      stroke,
      'stroke-width': (isViable || isBasin || node === initial) ? '2.2' : '1.4',
    }));
    const label = node === initial ? `*${node}` : String(node);
    svg.append(svgEl('text', { x: cx.toFixed(1), y: (cy + 4).toFixed(1), 'text-anchor': 'middle', fill: '#e4efe8', 'font-size': '10.5' }, label.slice(0, 10)));
  }

  container.append(el('div', { class: 'viz-title' }, 'QNode Trajectory (Mint = viable AG EF, Coral = 自盲吸锁 captured basin, * = initial)'), svg);
}

function renderGuardView(container, result) {
  if (result?.schema === 'daoli-trace-v1' || result?.trace_mode === true || result?.trace?.schema === 'daoli-trace-v1') {
    renderTraceLineageTimeline(container, result?.trace?.schema === 'daoli-trace-v1' ? result.trace : result);
    return;
  }
  const wrap = el('div', { class: 'infoview' });
  wrap.append(makeThreeRegisterHeader(result));
  const verdict = String(result.verdict ?? 'UNDECIDED_BOUNDED');
  const isBad = /^(REFUTED|OBSTRUCTED|REJECTED|E-|COMPILE_ERROR|FIREWALL_BLOCKED)/i.test(verdict);
  const isGood = isPositiveVerdict(verdict);
  const badges = el('div', { class: 'badges' });
  badges.append(
    el('span', { class: isBad ? 'badge bad' : (isGood ? 'badge ok' : 'badge') }, `Verdict: ${verdict}`),
    el('span', { class: result.stratum === 'S3' || result.stratum === 'U' ? 'badge bad' : 'badge ok' }, `Stratum: ${result.stratum ?? 'S2'}`),
    el('span', { class: 'badge ok' }, result.overall_certification ?? 'NEVER_CERTIFIED_BY_FINITE_LOGS'),
    el('span', { class: 'badge' }, `Schema: ${result.schema_version ?? 'daoli-obs-v1'}`),
  );
  if (result.wasm_check?.executed) {
    const wc = result.wasm_check;
    const wVerdict = wc.result?.verdict ?? wc.result?.status ?? 'NO VERDICT';
    badges.append(el('span', { class: wVerdict === 'REFUTED' || wc.result?.ok === false ? 'badge bad' : (isPositiveVerdict(String(wVerdict)) ? 'badge ok' : 'badge warn') }, `${wc.engine} Op ${wc.op}: ${wVerdict}`));
  }
  wrap.append(badges);

  if (result.error?.message) {
    wrap.append(el('p', { class: 'viz-note' }, result.error.message));
  }
  if (Array.isArray(result.unmapped_glyphs) && result.unmapped_glyphs.length) {
    wrap.append(el('p', { class: 'viz-note' }, `依然未知 (Rule 2 open unknowns): ${result.unmapped_glyphs.join(' · ')}`));
  }

  const stateSnap = result.unfolding_state ?? result;
  renderUnfoldingStateSvg(wrap, stateSnap);
  if (result.trajectory) renderTrajectorySvg(wrap, result.trajectory);

  const wasmTheorems = normalizeTheoremEntries(result.wasm_check?.result ?? {});
  if (wasmTheorems.length) {
    wrap.append(el('div', { class: 'viz-title' }, 'WASM Op 14 Unfolding Theorems'));
    const grid = el('div', { class: 'smt-grid' });
    for (const thm of wasmTheorems) {
      grid.append(el('span', { class: 'smt-cell' }, `${thm.name}: ${thm.status ?? (thm.verified ? 'VERIFIED' : 'CHECKED')}`));
    }
    wrap.append(grid);
  }
  container.append(wrap);
}

export function renderTraceLineageTimeline(container, result) {
  const trace = result?.trace?.schema === 'daoli-trace-v1' ? result.trace : (result ?? {});
  const wrap = el('div', { class: 'infoview' });
  const cert = trace.overall_certification ?? 'NEVER_CERTIFIED_BY_FINITE_LOGS';
  const verdict = String(trace.verdict ?? 'UNDECIDED');
  const stratum = String(trace.stratum ?? trace.observable_object?.stratum ?? 'S2');
  const isBad = /^(REFUTED|OBSTRUCTED|REJECTED|E-|COMPILE_ERROR|FIREWALL_BLOCKED)/i.test(verdict);
  const summary = trace.summary ?? {};
  const obj = trace.observable_object ?? {};
  const steps = Array.isArray(trace.steps) ? trace.steps : [];
  const openMarker = obj.open_boundary_marker ?? '界外: 依然未知';
  const objUnmapped = Array.isArray(obj.unmapped_slots) ? obj.unmapped_slots : [];
  const hasOpenLocus = Boolean(summary.has_open_locus || objUnmapped.length || steps.some((s) => s?.boundary_and_monitor?.has_open_locus || s?.taint?.has_unmapped_yet));

  // 1. THREE_REGISTER_HEADER + NEVER_CERTIFIED_BY_FINITE_LOGS banner
  const banner = el('div', { class: `trace-banner${isBad ? ' is-bad' : (hasOpenLocus ? ' is-open' : '')}` });
  banner.append(makeThreeRegisterHeader({ ...trace, overall_certification: cert }));
  banner.append(el('div', { class: 'trace-cert-lock' }, `验 ⊭ Banner: ${cert} (Finite logs never certify eternal truth)`));
  const topBadges = el('div', { class: 'badges' });
  const anchors = Array.isArray(trace.lean_anchors) ? trace.lean_anchors : [];
  const fw2Locked = stratum === 'S3' || stratum === 'U' || (Array.isArray(obj.normative_offers) && obj.normative_offers.length > 0);
  topBadges.append(
    el('span', { class: isBad ? 'badge bad' : (isPositiveVerdict(verdict) ? 'badge ok' : 'badge') }, `Verdict: ${verdict}`),
    el('span', { class: 'badge' }, `Schema: ${trace.schema ?? 'daoli-trace-v1'} → ${trace.base_obs_schema ?? 'daoli-obs-v1'}`),
    el('span', { class: stratum === 'S3' || stratum === 'U' ? 'badge bad' : 'badge ok' }, `Stratum: ${stratum}`),
    el('span', { class: 'badge' }, `Source: ${trace.source_mode ?? 'object_tracer'}`),
    el('span', { class: fw2Locked && anchors.length === 0 ? 'badge' : (anchors.length ? 'badge ok' : 'badge') },
      fw2Locked ? `lean_anchors: [${anchors.join(', ')}] (独 ⊭)` : `lean_anchors: ${anchors.length}`),
    el('span', { class: 'badge trace-open-boundary' }, `${openMarker}${objUnmapped.length ? ` (${objUnmapped.join(', ')})` : ''}`),
  );
  banner.append(topBadges);
  if (trace.error?.message) {
    banner.append(el('p', { class: 'viz-note' }, String(trace.error.message)));
  }
  wrap.append(banner);

  // 2. 界体 (ObservableObject) summary & open boundary badge
  const objCard = el('div', { class: 'trace-object-card' });
  const objHdr = el('div', { class: 'trace-step-hdr' });
  objHdr.append(
    el('span', { class: 'trace-step-title' }, `界体 ObservableObject: ${obj.object_id ?? trace.trace_id ?? 'unnamed'} (${obj.domain ?? 'general'})`),
    el('span', { class: 'badge trace-open-boundary' }, `${openMarker} · ${hasOpenLocus ? '依然未知 open' : 'boundary watched'}`),
  );
  objCard.append(objHdr);

  const lociList = Array.isArray(obj.loci) ? obj.loci : [];
  const obsFam = Array.isArray(obj.observation_family) ? obj.observation_family : [];
  const couplingsList = Array.isArray(obj.couplings) ? obj.couplings : [];
  const channelsList = Array.isArray(obj.support_channels) ? obj.support_channels : [];
  const offersList = Array.isArray(obj.normative_offers) ? obj.normative_offers : [];
  const readingsList = Array.isArray(obj.isolated_readings) ? obj.isolated_readings : [];

  const objGrid = el('div', { class: 'smt-grid' });
  objGrid.append(
    el('span', { class: 'smt-cell' }, `loci: ${lociList.length}`),
    el('span', { class: 'smt-cell' }, `observation_family: ${obsFam.length}`),
    el('span', { class: 'smt-cell' }, `couplings: ${couplingsList.length}`),
    el('span', { class: 'smt-cell' }, `support_channels: ${channelsList.length}`),
    el('span', { class: 'smt-cell' }, `steps: ${summary.total_steps ?? steps.length}`),
    el('span', { class: 'smt-cell' }, `max_stratum: ${summary.max_stratum ?? stratum}`),
    el('span', { class: 'smt-cell' }, `final_reserve: ${summary.final_reserve_rat ?? '0/1'}`),
    el('span', { class: 'smt-cell' }, `final_headroom: ${summary.final_headroom_rat ?? '0/1'}`),
    el('span', { class: 'smt-cell' }, `widening_events: ${summary.widening_events ?? 0}`),
  );
  objCard.append(objGrid);

  if (obsFam.length) {
    const obsChips = el('div', { class: 'badges' });
    for (const o of obsFam) {
      const oStrat = o.stratum ?? 'S2';
      const oKeys = Array.isArray(o.projected_keys) ? o.projected_keys.join(',') : '';
      obsChips.append(el('span', { class: oStrat === 'S3' || oStrat === 'U' ? 'badge bad' : 'badge' },
        `π:${o.obs_id ?? '?'} [${oStrat}] (${o.observer_locus ?? '?'}→${o.observed_locus ?? '?'}: ${oKeys})`));
    }
    objCard.append(obsChips);
  }
  if (offersList.length || readingsList.length) {
    const sepBadges = el('div', { class: 'badges' });
    for (const off of offersList) {
      sepBadges.append(el('span', { class: 'badge bad' },
        `愿 [${off.stratum ?? 'S3'}] ${off.offer_id ?? 'offer'}: ${off.text ?? ''} (lean_anchors: [${(off.lean_anchors ?? []).join(',')}])`));
    }
    for (const rd of readingsList) {
      sepBadges.append(el('span', { class: 'badge bad' },
        `读 [${rd.stratum ?? 'U'}] ${rd.reading_id ?? 'reading'}: ${rd.text ?? ''} (lean_anchors: [${(rd.lean_anchors ?? []).join(',')}])`));
    }
    objCard.append(sepBadges);
  }
  const summaryFlags = el('div', { class: 'badges' });
  summaryFlags.append(
    el('span', { class: summary.any_blindness_witnessed ? 'badge bad' : 'badge ok' }, `界盲 witnessed: ${Boolean(summary.any_blindness_witnessed)}`),
    el('span', { class: summary.any_backaction ? 'badge bad' : 'badge ok' }, `backaction: ${Boolean(summary.any_backaction)}`),
    el('span', { class: summary.any_capture ? 'badge bad' : 'badge ok' }, `自盲吸锁 capture: ${Boolean(summary.any_capture)}`),
    el('span', { class: summary.any_ker_model_collision ? 'badge bad' : 'badge ok' }, `Ker(π_model) collision: ${Boolean(summary.any_ker_model_collision)}`),
  );
  objCard.append(summaryFlags);
  wrap.append(objCard);

  // Optional UnfoldingState / Trajectory SVGs
  const svgState = trace.unfolding_state ?? (lociList.length ? {
    loci: lociList.map((l) => ({
      id: l.locus_id ?? l.id,
      allowed: l.allowed_transitions ?? l.allowed ?? [],
      blocked: l.blocked_transitions ?? l.blocked ?? [],
    })),
    couplings: couplingsList,
    unfolding_step: trace.unfolding_step ?? null,
  } : null);
  if (svgState) renderUnfoldingStateSvg(wrap, svgState);
  if (trace.trajectory) renderTrajectorySvg(wrap, trace.trajectory);

  // 3. Per-step 行迹 (StepLedger) 5-dimension timeline cards
  wrap.append(el('div', { class: 'viz-title' }, `行迹 StepLedger Timeline (${steps.length} steps · 5 Dimensions)`));
  const timeline = el('div', { class: 'trace-timeline' });

  for (let i = 0; i < steps.length; i++) {
    const step = steps[i] ?? {};
    const fiber = step.fiber ?? {};
    const coupling = step.coupling ?? {};
    const oplax = step.oplax_seam ?? {};
    const flow = step.support_flow ?? {};
    const future = step.open_future ?? {};
    const taint = step.taint ?? {};
    const monitor = step.boundary_and_monitor ?? {};

    const stepAlert = Boolean(
      fiber.quotient_blindness_witnessed ||
      !coupling.uncoupled_invariance_ok ||
      !coupling.conditional_non_disturbance_ok ||
      coupling.backaction_witness ||
      flow.depleted ||
      future.self_sealing_detected ||
      future.branch === 'captured_basin' ||
      monitor.ville_crossed ||
      monitor.ker_pi_model_collision,
    );
    const stepOpen = Boolean(taint.has_unmapped_yet || monitor.has_open_locus || fiber.fate === 'OPEN_LOCUS');
    const card = el('div', { class: `trace-step-card${stepAlert ? ' is-bad' : (stepOpen ? ' is-open' : '')}` });

    const hdr = el('div', { class: 'trace-step-hdr' });
    hdr.append(
      el('span', { class: 'trace-step-title' }, `Step #${step.step_index ?? i}: ${step.from_state ?? '?'} → ${step.to_state ?? '?'} · verb: ${step.verb ?? '行'}`),
      el('span', { class: 'badge' }, step.overall_certification ?? cert),
    );
    card.append(hdr);

    const grid = el('div', { class: 'trace-dim-grid' });

    // Dim 1: LossLedger / 界盲
    const dim1Alert = Boolean(fiber.quotient_blindness_witnessed || fiber.fate === 'PROJECTED' || fiber.fate === 'SEVERED');
    const dim1 = el('div', { class: `trace-dim-box${dim1Alert ? ' is-alert' : (!fiber.fate || fiber.fate === 'OPEN_LOCUS' ? ' is-open' : ' is-ok')}` });
    dim1.append(
      el('div', { class: 'trace-dim-title' }, 'Dim 1 · Fiber / LossLedger / 界盲'),
      el('div', { class: 'trace-kv' }, `action: ${fiber.fiber_action ?? '?'} · fate: ${fiber.fate ?? '?'}`),
      el('div', { class: 'trace-kv' }, `界盲 witnessed: ${Boolean(fiber.quotient_blindness_witnessed)} · mass_outside: ${fiber.mass_outside_floor_rat ?? '0/1'}`),
    );
    const lossItems = Array.isArray(fiber.loss_ledger) ? fiber.loss_ledger : [];
    if (lossItems.length) {
      const lossList = el('div', { class: 'trace-loss-list' });
      for (const item of lossItems) {
        const bw = item.blindness_witness;
        const bwTxt = bw ? ` · 界盲(${bw.state_a ?? '?'}, ${bw.state_b ?? '?'})` : '';
        const bef = Array.isArray(item.before_fiber) ? item.before_fiber.join(',') : '';
        const aft = Array.isArray(item.after_fiber) ? item.after_fiber.join(',') : '';
        lossList.append(el('div', { class: `trace-loss-item${bw ? ' is-blind' : ''}` },
          `${item.item_id ?? '?'}: ${item.status ?? '?'} [${bef} → ${aft}]${bwTxt}${item.note ? ` · ${item.note}` : ''}`));
      }
      dim1.append(lossList);
    }
    grid.append(dim1);

    // Dim 2: Coupling / Backaction
    const dim2Alert = Boolean(!coupling.uncoupled_invariance_ok || !coupling.conditional_non_disturbance_ok || coupling.backaction_witness);
    const dim2 = el('div', { class: `trace-dim-box${dim2Alert ? ' is-alert' : ' is-ok'}` });
    const mutList = Array.isArray(coupling.mutated_loci) ? coupling.mutated_loci.join(', ') : '';
    dim2.append(
      el('div', { class: 'trace-dim-title' }, 'Dim 2 · Coupling / Backaction'),
      el('div', { class: 'trace-kv' }, `observed: ${coupling.observed_locus ?? '?'} · mutated: [${mutList}]`),
      el('div', { class: 'trace-kv' }, `claim_non_disturbance: ${Boolean(coupling.claim_non_disturbance)}`),
      el('div', { class: 'trace-kv' }, `uncoupled_invariance_ok: ${Boolean(coupling.uncoupled_invariance_ok)} · cond_non_disturbance_ok: ${Boolean(coupling.conditional_non_disturbance_ok)}`),
    );
    if (coupling.backaction_witness) {
      dim2.append(el('div', { class: 'trace-kv' }, `backaction_witness: ${JSON.stringify(coupling.backaction_witness)}`));
    }
    grid.append(dim2);

    // Dim 3: χ_t + exact "p/q" Reserve/Headroom + AG EF / 自盲吸锁
    const dim3Alert = Boolean(flow.depleted || future.self_sealing_detected || future.branch === 'captured_basin' || oplax.chi_tag === 'OPLAX_COLLAPSED');
    const dim3 = el('div', { class: `trace-dim-box${dim3Alert ? ' is-alert' : (step.support_flow && step.open_future && step.oplax_seam ? ' is-ok' : ' is-open')}` });
    dim3.append(
      el('div', { class: 'trace-dim-title' }, 'Dim 3 · χ_t / SupportFlow / AG EF · 自盲吸锁'),
      el('div', { class: 'trace-kv' }, `χ_t: ${oplax.chi_tag ?? 'NOT_APPLICABLE'} · BC: ${Boolean(oplax.beck_chevalley_holds)} · χ⁻¹: ${Boolean(oplax.chi_inv_admissible)} (|F|: ${oplax.fiber_cardinality_before ?? '?'}→${oplax.fiber_cardinality_after ?? '?'})`),
      el('div', { class: 'trace-kv' }, `reserve: ${flow.reserve_before ?? '0/1'} → ${flow.reserve_after ?? '0/1'} · floor: ${flow.floor ?? '0/1'} · headroom: ${flow.headroom ?? '0/1'}`),
      el('div', { class: 'trace-kv' }, `in/out/net: +${flow.inflow ?? '0/1'} / -${flow.outflow ?? '0/1'} / ${flow.net_delta ?? '0/1'} · depleted: ${Boolean(flow.depleted)}`),
      el('div', { class: 'trace-kv' }, `branch: ${future.branch ?? 'undecided'} · AG EF viable: ${Boolean(future.ag_ef_viable)} · 自盲吸锁: ${Boolean(future.self_sealing_detected)} · 映[撤]: ${Boolean(future.revocable_handoff)}`),
    );
    if (Array.isArray(future.captured_basin) && future.captured_basin.length) {
      dim3.append(el('div', { class: 'trace-kv' }, `captured_basin: [${future.captured_basin.join(', ')}]`));
    }
    grid.append(dim3);

    // Dim 4: Per-variable S1/S2/S3/U + 依然未知 taint (lean_anchors: [] on S3/U)
    const stepStratum = String(taint.step_stratum ?? stratum);
    const stepAnchors = Array.isArray(taint.lean_anchors) ? taint.lean_anchors : [];
    const dim4Alert = stepStratum === 'S3' || stepStratum === 'U';
    const dim4 = el('div', { class: `trace-dim-box${dim4Alert ? ' is-alert' : (taint.has_unmapped_yet || !taint.step_stratum ? ' is-open' : ' is-ok')}` });
    dim4.append(
      el('div', { class: 'trace-dim-title' }, 'Dim 4 · Taint (S1/S2/S3/U + 依然未知)'),
      el('div', { class: 'trace-kv' }, `step_stratum: ${stepStratum} · unmapped_yet: ${Boolean(taint.has_unmapped_yet)}`),
      el('div', { class: 'trace-kv' }, `lean_anchors: [${stepAnchors.join(', ')}]${dim4Alert ? ' (独 ⊭ locked empty)' : ''}`),
    );
    const varTaints = taint.var_taints && typeof taint.var_taints === 'object' ? Object.entries(taint.var_taints) : [];
    if (varTaints.length) {
      const tList = el('div', { class: 'trace-taint-list' });
      for (const [vName, vt] of varTaints) {
        const vs = String(vt?.stratum ?? 'S2');
        const vAnchors = (vs === 'S3' || vs === 'U') ? [] : (Array.isArray(vt?.lean_anchors) ? vt.lean_anchors : []);
        const isNorm = vs === 'S3' || vs === 'U';
        const isUnmap = Boolean(vt?.unmapped_yet);
        const offersTxt = Array.isArray(vt?.offers) && vt.offers.length ? ` offers=[${vt.offers.join(',')}]` : '';
        tList.append(el('div', { class: `trace-taint-row${isNorm ? ' is-s3' : (isUnmap ? ' is-open' : '')}` },
          `${vName} [${vs}]${isUnmap ? ' 依然未知' : ''}${offersTxt} · lean_anchors: [${vAnchors.join(', ')}]`));
      }
      dim4.append(tList);
    }
    grid.append(dim4);

    // Dim 5: 界外: 依然未知 & Ker(π_model) -> 拓界 widening
    const dim5Alert = Boolean(monitor.ker_pi_model_collision || monitor.ville_crossed || monitor.stop_verbal_refinement);
    const dim5Open = Boolean(monitor.has_open_locus || (Array.isArray(monitor.unmapped_slots) && monitor.unmapped_slots.length));
    const dim5 = el('div', { class: `trace-dim-box${dim5Alert ? ' is-alert' : (dim5Open || !step.boundary_and_monitor ? ' is-open' : ' is-ok')}` });
    const addedObs = Array.isArray(monitor.added_observables) ? monitor.added_observables : [];
    const stepUnmapped = Array.isArray(monitor.unmapped_slots) ? monitor.unmapped_slots : [];
    dim5.append(
      el('div', { class: 'trace-dim-title' }, 'Dim 5 · 界外 / Ker(π_model) → 拓界'),
      el('div', { class: 'trace-kv' }, `${monitor.boundary_marker ?? '界外: 依然未知'} · status: ${monitor.epistemic_status ?? 'not reported'}${stepUnmapped.length ? ` [${stepUnmapped.join(', ')}]` : ''}`),
      el('div', { class: 'trace-kv' }, `wall: ${monitor.wall_tag ?? 'NONE'} · attr: ${monitor.attribution ?? '-'}`),
      el('div', { class: 'trace-kv' }, `ville_crossed: ${Boolean(monitor.ville_crossed)}${monitor.wealth_rat ? ` · wealth: ${monitor.wealth_rat}` : ''}${monitor.offending_observable ? ` · obs: ${monitor.offending_observable}` : ''}`),
      el('div', { class: 'trace-kv' }, `Ker(π_model) collision: ${Boolean(monitor.ker_pi_model_collision)} · stop_verbal_refinement: ${Boolean(monitor.stop_verbal_refinement)}`),
      el('div', { class: 'trace-kv' }, `widening: ${monitor.widening_action ?? 'NONE'}${addedObs.length ? ` · +[${addedObs.join(', ')}]` : ''}`),
    );
    grid.append(dim5);

    card.append(grid);
    timeline.append(card);
  }
  wrap.append(timeline);

  // 4. Op 14 / DCERT / WASM dual-verification receipts if present
  const op14Receipt = trace.op14_multi_step_receipt ?? trace.wasm_check?.result ?? null;
  const op14Thms = normalizeTheoremEntries(op14Receipt ?? {});
  if (op14Receipt || trace.dcert_receipt) {
    wrap.append(el('div', { class: 'viz-title' }, 'Dual-Verification Receipts (Op 14 / daoli-kernel v1.1)'));
    const rBadges = el('div', { class: 'badges' });
    if (op14Receipt) {
      rBadges.append(el('span', { class: op14Receipt.ok === false ? 'badge bad' : (op14Receipt.ok === true ? 'badge ok' : 'badge warn') },
        `Op 14: ${op14Receipt.status ?? op14Receipt.verdict ?? 'NO VERDICT'}${op14Receipt.steps_folded !== undefined ? ` (${op14Receipt.steps_folded} steps folded)` : ''}`));
      if (op14Receipt.dcert_len) rBadges.append(el('span', { class: 'badge ok' }, `Op 14 DCERT: ${op14Receipt.dcert_len} B`));
    }
    if (trace.dcert_receipt) {
      const dr = trace.dcert_receipt;
      rBadges.append(el('span', { class: dr.ok ? 'badge ok' : 'badge bad' },
        `daoli-kernel v1.1: ${dr.ok ? 'ACCEPTED' : (dr.code ?? 'REJECTED')}${dr.sha256 ? ` · ${String(dr.sha256).slice(0, 12)}…` : ''}`));
    }
    wrap.append(rBadges);
    if (op14Thms.length) {
      const thmGrid = el('div', { class: 'smt-grid' });
      for (const thm of op14Thms) {
        thmGrid.append(el('span', { class: 'smt-cell' }, `${thm.name}: ${thm.status ?? (thm.verified ? 'VERIFIED' : 'CHECKED')}`));
      }
      wrap.append(thmGrid);
    }
  }

  appendCopyLean4Block(wrap, trace.lean4 ?? op14Receipt?.lean4);
  container.append(wrap);
  return wrap;
}

function renderRosettaExplorer(container, result) {
  const wrap = el('div', { class: 'infoview' });
  wrap.append(makeThreeRegisterHeader(result));
  const summaryBadges = el('div', { class: 'badges' });
  summaryBadges.append(
    el('span', { class: 'badge ok' }, `Matches: ${result.match_count ?? (result.entries?.length ?? 0)} / ${result.total_count ?? 0}`),
    el('span', { class: 'badge' }, 'Band 0: 1..127 (Prelude)'),
    el('span', { class: 'badge' }, 'Band 1: 128..191 (Wall 3)'),
    el('span', { class: 'badge' }, 'Band 2: 192+ (Imports/Local)'),
    el('span', { class: 'badge' }, result.has_census ? 'Census: loaded' : 'Census: spec-derived'),
  );
  wrap.append(summaryBadges);

  const entries = Array.isArray(result.entries) ? result.entries : [];
  if (!entries.length) {
    wrap.append(el('p', { class: 'viz-note' }, 'No Rosetta or Kernel entries matched your filter. Try clearing the search or selecting All Bands / All Strata.'));
    container.append(wrap);
    return;
  }

  for (const e of entries.slice(0, 60)) {
    const card = el('div', { class: 'primer' });
    const row = el('div', { class: 'badges' });
    const gradeCls = e.verification_grade === 'Dual-Checked' || e.verification_grade === 'Lean-0ax' ? 'badge ok' : 'badge';
    const stratumCls = e.stratum === 'S3' || e.stratum === 'U' ? 'badge bad' : (e.stratum === 'S1' ? 'badge ok' : 'badge');
    row.append(
      el('span', { class: 'badge ok' }, e.glyph),
      el('span', { class: 'badge' }, `文: ${e.surfaces?.wen ?? e.glyph} · 中文: ${e.surfaces?.zh ?? '-'} · EN: ${e.surfaces?.ascii ?? '-'}`),
      el('span', { class: stratumCls }, `Stratum: ${e.stratum}`),
      el('span', { class: 'badge' }, `${e.band_label ?? 'Surface'}${e.const_ids?.length ? ` [${e.const_ids.join(', ')}]` : ''}`),
      el('span', { class: 'badge' }, `${e.operator_kind} → ${e.wall3_combinator}`),
      el('span', { class: gradeCls }, e.verification_grade),
    );
    if (e.forbid_lean_anchors) {
      row.append(el('span', { class: 'badge bad' }, 'lean_anchors: [] (独 ⊭)'));
    }
    card.append(row);

    if (Array.isArray(e.splits) && e.splits.length) {
      const splitGrid = el('div', { class: 'smt-grid' });
      for (const s of e.splits) {
        splitGrid.append(el('span', { class: 'smt-cell' }, `${s.tag} [${s.stratum}] → ${s.combinator}: ${s.gloss}`));
      }
      card.append(splitGrid);
    }

    if (e.rule2_note || e.unmapped_yet) {
      card.append(el('p', { class: 'viz-note' }, e.rule2_note ?? 'Rule 2: 依然未知 (zero corpus hits never treated as deadwood).'));
    }
    if (e.doc) {
      card.append(el('p', { class: 'viz-note' }, e.doc));
    }

    const actions = el('div', { class: 'badges' });
    const copyBtn = el('button', { type: 'button', class: 'quiet' }, 'Copy Lean 文 snippet');
    copyBtn.addEventListener('click', async () => {
      try {
        await navigator.clipboard?.writeText(e.lean_snippet ?? '');
        copyBtn.textContent = 'Copied 文 snippet';
        setTimeout(() => { copyBtn.textContent = 'Copy Lean 文 snippet'; }, 1500);
      } catch {
        copyBtn.textContent = 'Copy unavailable';
      }
    });
    const openCggBtn = el('button', { type: 'button', class: 'quiet' }, 'Open in 语');
    openCggBtn.addEventListener('click', () => {
      emitUiEvent(container, 'daoli:open-in-cgg', { target: e.cgg_example, entry: e });
    });
    actions.append(copyBtn, openCggBtn);
    card.append(actions);
    wrap.append(card);
  }
  if (entries.length > 60) {
    wrap.append(el('p', { class: 'viz-note' }, `Showing 60 of ${entries.length} matched entries; refine search or band/stratum filter to narrow.`));
  }
  container.append(wrap);
}

const INTERACTIVE_CATEGORIES = [
  'CARRIER',
  'PRED',
  'VERB_ACTION',
  'DO_INTERVENE',
  'OBSERVE',
  'PROPERTY',
  'UNMAPPED_YET',
];

const INTERACTIVE_STRATA = [
  ['S2', 'S2 (Empirical · Default)'],
  ['S1', 'S1 (Formal Invariant)'],
  ['S3', 'S3 (Normative Offer · FW2)'],
  ['U', 'U (Isolated Reading)'],
];

function makeSelect(attrs, options, initialValue) {
  const select = el('select', attrs);
  for (const [val, label] of options) {
    const optAttrs = { value: val };
    if (val === initialValue) optAttrs.selected = 'selected';
    const opt = el('option', optAttrs, label);
    opt.value = val;
    if (val === initialValue) opt.selected = true;
    select.append(opt);
  }
  select.value = initialValue;
  return select;
}

function renderOpenLocusInteractivePanel(wrap, container, result, context = {}) {
  const activeOverlay = Array.isArray(context.overlayEntries) ? context.overlayEntries : [];
  const overlayByGlyph = new Map(activeOverlay.map((e) => [e.glyph, e]));
  const rawPrompts = Array.isArray(result.open_locus_prompts) && result.open_locus_prompts.length
    ? result.open_locus_prompts
    : (Array.isArray(result.unmapped_glyphs)
      ? result.unmapped_glyphs.map((glyph) => ({
          glyph,
          suggested_categories: INTERACTIVE_CATEGORIES,
          default_stratum: 'S2',
          allowed_strata: ['S1', 'S2', 'S3', 'U'],
        }))
      : []);

  if (!rawPrompts.length && !activeOverlay.length) return;

  const panel = el('div', { class: 'primer', 'data-panel': 'open-locus-interactive' });
  panel.append(el('div', { class: 'viz-title' }, 'Interactive OPEN_LOCUS & Lexicon Overlay (依然未知 · Stratum-Safe)'));

  const rowControls = [];
  for (const prompt of rawPrompts) {
    const glyph = String(prompt?.glyph ?? '').trim();
    if (!glyph) continue;
    const existing = overlayByGlyph.get(glyph);
    const suggested = Array.isArray(prompt?.suggested_categories) ? prompt.suggested_categories : INTERACTIVE_CATEGORIES;
    const catList = [];
    for (const c of [...suggested, ...INTERACTIVE_CATEGORIES]) {
      if (c && !catList.includes(c)) catList.push(c);
    }
    const defaultCat = existing?.category ?? catList[0] ?? 'CARRIER';
    const defaultStratum = existing?.stratum ?? prompt?.default_stratum ?? 'S2';

    const row = el('div', { class: 'toolbar', 'data-open-locus-glyph': glyph });
    row.append(el('span', { class: 'badge' }, `${glyph} · 依然未知`));

    const catSelect = makeSelect(
      { 'data-role': 'category', 'data-glyph': glyph, 'aria-label': `Category for ${glyph}` },
      catList.map((c) => [c, c]),
      defaultCat,
    );
    const catLabel = el('label', {}, 'Category ');
    catLabel.append(catSelect);

    const stratumSelect = makeSelect(
      { 'data-role': 'stratum', 'data-glyph': glyph, 'aria-label': `Stratum for ${glyph}` },
      INTERACTIVE_STRATA,
      defaultStratum,
    );
    const stratumLabel = el('label', {}, 'Stratum ');
    stratumLabel.append(stratumSelect);

    const applyBtn = el('button', {
      type: 'button',
      class: 'primary',
      'data-action': 'apply-overlay',
      'data-glyph': glyph,
    }, 'Apply & Re-check');
    applyBtn.addEventListener('click', () => {
      emitUiEvent(container, 'daoli:cgg-apply-overlay', {
        entries: [{
          glyph,
          category: catSelect.value || defaultCat,
          stratum: stratumSelect.value || defaultStratum,
          provenance: 'interactive_overlay',
        }],
      });
    });

    row.append(catLabel, stratumLabel, applyBtn);
    panel.append(row);
    rowControls.push({ glyph, catSelect, stratumSelect, defaultCat, defaultStratum });
  }

  if (activeOverlay.length) {
    const activeStrip = el('div', { class: 'badges' });
    activeStrip.append(el('span', { class: 'viz-title' }, 'Active session overlay:'));
    for (const item of activeOverlay) {
      const cls = item.stratum === 'S3' || item.stratum === 'U' ? 'badge bad' : 'badge ok';
      activeStrip.append(el('span', { class: cls }, `[${item.stratum} ${item.category}] ${item.glyph}`));
    }
    panel.append(activeStrip);
  }

  const actions = el('div', { class: 'badges' });
  if (rowControls.length > 1) {
    const applyAllBtn = el('button', { type: 'button', class: 'primary', 'data-action': 'apply-all-overlay' }, 'Apply All & Re-check');
    applyAllBtn.addEventListener('click', () => {
      emitUiEvent(container, 'daoli:cgg-apply-overlay', {
        entries: rowControls.map((r) => ({
          glyph: r.glyph,
          category: r.catSelect.value || r.defaultCat,
          stratum: r.stratumSelect.value || r.defaultStratum,
          provenance: 'interactive_overlay',
        })),
      });
    });
    actions.append(applyAllBtn);
  }

  const materializeBtn = el('button', {
    type: 'button',
    class: activeOverlay.length ? 'primary' : 'quiet',
    'data-action': 'materialize-wen',
  }, 'Materialize to Wen (一键写回文)');
  materializeBtn.addEventListener('click', () => {
    const selectedEntries = rowControls.map((r) => ({
      glyph: r.glyph,
      category: r.catSelect.value || r.defaultCat,
      stratum: r.stratumSelect.value || r.defaultStratum,
      provenance: 'interactive_overlay',
    }));
    emitUiEvent(container, 'daoli:cgg-materialize-wen', {
      entries: activeOverlay.length ? activeOverlay : selectedEntries,
    });
  });
  actions.append(materializeBtn);

  if (activeOverlay.length) {
    const clearBtn = el('button', { type: 'button', class: 'quiet', 'data-action': 'clear-overlay' }, 'Clear Session Overlay');
    clearBtn.addEventListener('click', () => {
      emitUiEvent(container, 'daoli:cgg-clear-overlay', {});
    });
    actions.append(clearBtn);
  }

  panel.append(actions);
  const formatClassicalElab = (list) => list.map((e) => (
    e.stratum === 'S3'
      ? `愿 ${e.glyph} 曰 「${e.glyph}者，愿也。」。`
      : e.stratum === 'U'
        ? `读 ${e.glyph} 曰 「${e.glyph}者，读也。」。`
        : `域 ${e.glyph}。`
  )).join(' ');
  const currentEntries = () => (activeOverlay.length
    ? activeOverlay
    : rowControls.map((r) => ({
        glyph: r.glyph,
        category: r.catSelect.value || r.defaultCat,
        stratum: r.stratumSelect.value || r.defaultStratum,
      })));
  const previewCode = el('code', { 'data-role': 'wen3-preview' }, formatClassicalElab(currentEntries()));
  const syncPreview = () => { previewCode.textContent = formatClassicalElab(currentEntries()); };
  for (const r of rowControls) {
    r.catSelect.addEventListener('change', syncPreview);
    r.stratumSelect.addEventListener('change', syncPreview);
  }
  const previewRow = el('div', { class: 'badges' });
  previewRow.append(el('span', { class: 'badge' }, '严文 WEN3 预览'), previewCode);
  panel.append(previewRow);
  panel.append(el('p', { class: 'viz-note' }, 'Default stratum is S2 (finite empirical). S3 Normative Offers and U Readings never accept lean_anchors (Firewall 2). Materialize to Wen writes canonical prelude lines into the editor for self-contained replay.'));
  wrap.append(panel);
}

function renderSppfFatesAndReadings(wrap, container, result, context = {}) {
  const fates = [
    ['INTACT', '通 / 合'],
    ['PROJECTED', '影 / 盲'],
    ['SEVERED', '断 / 流变'],
    ['OPEN_LOCUS', '开穴 / 依然未知'],
  ];
  const fateStrip = el('div', { class: 'badges' });
  for (const [f, zh] of fates) {
    const activeFate = result.fate === f;
    const cls = !activeFate
      ? 'badge'
      : (f === 'INTACT' ? 'badge ok' : (f === 'OPEN_LOCUS' ? 'badge' : 'badge bad'));
    fateStrip.append(el('span', { class: cls }, `${activeFate ? '● ' : ''}${f} (${zh})`));
  }
  wrap.append(el('div', { class: 'viz-title' }, '4-Fate Fiber-Chart Lattice'), fateStrip);

  if (result.status === 'UNDECIDED_BUDGET_OVERFLOW' || result.budget_overflow) {
    const bo = result.budget_overflow ?? {};
    const spanTxt = Array.isArray(bo.span) ? `[${bo.span.join(', ')}]` : '?';
    wrap.append(el('p', { class: 'viz-note' },
      `UNDECIDED_BUDGET_OVERFLOW: Span ${spanTxt} reached > ${bo.limit ?? 256} states (MAX_STATES_PER_SPAN = 256). Chart halted explicitly without silent pruning.`));
  }

  if (result.fate === 'PROJECTED' || result.projected_triggered || (Array.isArray(result.blindness_obligations) && result.blindness_obligations.length) || result.quotient_blindness_witnessed !== undefined) {
    const witnessCard = el('div', { class: 'primer' });
    const witnessed = Boolean(result.quotient_blindness_witnessed);
    const wBadges = el('div', { class: 'badges' });
    wBadges.append(
      el('span', { class: 'badge bad' }, 'Guard 1: PROJECTED (K4.ExactSummary / QuotPack)'),
      el('span', { class: witnessed ? 'badge bad' : 'badge' }, witnessed ? '界盲 Witnessed (Agree s1 s2 ∧ P s1 ∧ ¬P s2)' : '界盲 Witness Pending (UnfoldingState collision required)'),
    );
    witnessCard.append(wBadges);
    if (Array.isArray(result.blindness_obligations) && result.blindness_obligations.length) {
      const obText = result.blindness_obligations
        .map((o) => `${o.operator ?? 'op'}(${o.target ?? '?'}) → ${o.witness_required ?? 'unfolding_fiber_collision'}`)
        .join(' · ');
      witnessCard.append(el('p', { class: 'viz-note' }, `Blindness obligations: ${obText}`));
    }
    wrap.append(witnessCard);
  }

  renderOpenLocusInteractivePanel(wrap, container, result, context);

  if (Array.isArray(result.alternatives) && result.alternatives.length) {
    const activePin = result.pinned_ast_hash ?? context.pinnedAstHash ?? null;
    const isAmbiguous = Boolean(result.ambiguous_multi_parse || result.alternatives.length >= 2 || (result.parse_count ?? 0) >= 2);
    const titleSuffix = activePin ? ` · pinned: ${String(activePin).slice(0, 12)}` : '';
    wrap.append(el('div', { class: 'viz-title' }, `SPPF Readings (parse_count: ${result.parse_count ?? result.alternatives.length}${result.parse_count_saturated ? ' [saturated]' : ''}${titleSuffix})`));
    if (isAmbiguous) {
      wrap.append(el('p', { class: 'viz-note' }, 'Rule 2 Honesty: Pinning a reading promotes its AST while preserving parse_count and all alternative parses.'));
    }
    for (let idx = 0; idx < result.alternatives.length; idx++) {
      const alt = result.alternatives[idx];
      const altHash = String(alt.ast_hash ?? '');
      const isPinned = Boolean(activePin && altHash && altHash.toLowerCase() === String(activePin).toLowerCase());
      const card = el('div', {
        class: 'primer',
        'data-alternative-hash': altHash,
        'data-pinned': isPinned ? 'true' : 'false',
      });
      const b = el('div', { class: 'badges' });
      b.append(
        el('span', { class: isPinned || idx === 0 ? 'badge ok' : 'badge' }, `Reading #${alt.rank ?? idx + 1}`),
        ...(isPinned ? [el('span', { class: 'badge ok' }, 'PINNED')] : []),
        el('span', { class: 'badge' }, `cost: ${alt.cost ?? '1'}`),
        el('span', { class: 'badge' }, `fate: ${alt.fate ?? result.fate ?? '?'}`),
        el('span', { class: 'badge' }, `ast_hash: ${altHash}`),
      );
      if (isAmbiguous && altHash) {
        const pinBtn = el('button', {
          type: 'button',
          class: isPinned ? 'primary' : 'quiet',
          'data-action': 'pin-reading',
          'data-ast-hash': altHash,
        }, isPinned ? 'Pinned (Unpin)' : 'Pin Reading');
        pinBtn.addEventListener('click', () => {
          emitUiEvent(container, 'daoli:cgg-pin-reading', {
            ast_hash: isPinned ? null : altHash,
          });
        });
        b.append(pinBtn);
      }
      if (alt.ast) {
        const lowerBtn = el('button', { type: 'button', class: 'quiet' }, 'Lower Reading to Op 12');
        lowerBtn.addEventListener('click', () => {
          emitUiEvent(container, 'daoli:cgg-lower-reading', {
            ast: alt.ast,
            stratum: alt.ast?.stratum ?? result.stratum ?? 'S1',
          });
        });
        b.append(lowerBtn);
      }
      card.append(b);
      if (alt.ast) {
        card.append(el('p', { class: 'viz-note' }, `Root: ${alt.ast.operator_kind ?? alt.ast.kind ?? '?'} (${alt.ast.label ?? ''}) · ${alt.ast.combinator_symbol ?? ''}`));
      }
      wrap.append(card);
    }
  }
}

function renderOp14SubstantiatedPanel(wrap, result, snap, theorems) {
  const flows = Array.isArray(snap?.support_flows)
    ? snap.support_flows
    : (Array.isArray(snap?.unfolding_step?.support_flows) ? snap.unfolding_step.support_flows : []);
  const thm1 = theorems.find((t) => t.name === 'thm_unfolding_step');
  const thm3 = theorems.find((t) => t.name === 'thm_conditional_non_disturbance');
  const thm4 = theorems.find((t) => t.name === 'thm_open_future_or_capture');

  const flowDepleted = Boolean(
    (Array.isArray(result.error_codes) && result.error_codes.includes('E-CGG-SUPPORT-FLOW-DEPLETED')) ||
    result.refutation_witness?.branch === 'support_flow_depleted' ||
    thm1?.branch === 'support_flow_depleted',
  );
  const hasFlowBudget = flowDepleted || flows.length > 0 || (typeof result.lean4 === 'string' && result.lean4.includes('FlowBudgetHolds'));

  const distBranch = result.disturbance_branch ?? thm3?.branch ?? null;
  const couplings = Array.isArray(snap?.couplings) ? snap.couplings : [];
  const hasFiberMap = couplings.some((c) => (Array.isArray(c?.fiber_map) && c.fiber_map.length > 0) || (Array.isArray(c?.step_relation) && c.step_relation.length > 0));

  const openBranch = result.open_future_branch ?? thm4?.branch ?? null;
  const reqTargetBranch = snap?.target_branch ?? result.target_branch ?? null;

  const indepGoalSha = result.independent_goal_sha256 ?? theorems[theorems.length - 1]?.independent_goal_sha256 ?? null;
  const callerGoalSha = result.caller_goal_sha256 ?? theorems[theorems.length - 1]?.caller_goal_sha256 ?? null;
  const callerGoalVerified = result.caller_goal_verified ?? theorems[theorems.length - 1]?.caller_goal_verified ?? null;
  const goalOrigin = result.goal_origin ?? theorems[theorems.length - 1]?.goal_origin ?? null;

  if (!hasFlowBudget && !distBranch && !hasFiberMap && !openBranch && !reqTargetBranch && !indepGoalSha && !callerGoalSha) {
    return;
  }

  const card = el('div', { class: 'primer', 'data-panel': 'op14-substantiated' });
  card.append(el('div', { class: 'viz-title' }, 'Op 14 Substantiated Witnesses & Goal Hash Provenance'));

  const badges = el('div', { class: 'badges' });
  if (hasFlowBudget) {
    badges.append(el(
      'span',
      { class: flowDepleted ? 'badge bad' : 'badge ok' },
      flowDepleted
        ? 'FlowBudgetHolds: DEPLETED (support_flow_depleted)'
        : 'FlowBudgetHolds: HOLDS (admissible)',
    ));
  }

  if (distBranch === 'fiber_split_witness') {
    badges.append(el('span', { class: 'badge bad' }, 'DynamicFiberSplit: WITNESSED (fiber_split_witness)'));
  } else if (distBranch === 'zero_disturbance') {
    badges.append(el('span', { class: 'badge ok' }, hasFiberMap ? 'DynamicFiberSplit: NONE (zero_disturbance)' : 'Coupling: zero_disturbance'));
  } else if (distBranch && distBranch !== 'none') {
    badges.append(el('span', { class: 'badge bad' }, `Coupling / DynamicFiberSplit: ${distBranch}`));
  }

  if (openBranch === 'open_future') {
    badges.append(el('span', { class: 'badge ok' }, 'Thm 4: OpenFutureWitness (open_future)'));
  } else if (openBranch === 'post_fixed_capture' || openBranch === 'capture') {
    badges.append(el('span', { class: 'badge bad' }, `Thm 4: CaptureWitness (${openBranch})`));
  }
  if (reqTargetBranch) {
    badges.append(el('span', { class: 'badge' }, `target_branch: ${reqTargetBranch}`));
  }
  card.append(badges);

  if (flows.length) {
    const flowGrid = el('div', { class: 'smt-grid' });
    for (const f of flows) {
      flowGrid.append(el(
        'span',
        { class: 'smt-cell' },
        `support_flow[${f.locus ?? '?'}]: reserve ${f.reserve_before ?? 0} + supply ${f.supply ?? 0} vs draw ${f.draw ?? 0} + floor ${f.floor ?? 0}`,
      ));
    }
    card.append(flowGrid);
  }

  if (hasFiberMap) {
    const fiberGrid = el('div', { class: 'smt-grid' });
    for (const c of couplings) {
      const fm = Array.isArray(c?.fiber_map) ? c.fiber_map : [];
      if (!fm.length) continue;
      const obs = c?.observer ?? c?.observer_locus ?? 'obs';
      const tgt = c?.observed ?? c?.observed_locus ?? 'tgt';
      const pairs = fm.map((p) => (Array.isArray(p) ? `${p[0]}→${p[1]}` : String(p))).join(', ');
      fiberGrid.append(el('span', { class: 'smt-cell' }, `fiber_map(${obs}→${tgt}): ${pairs}`));
    }
    if (fiberGrid.childElementCount > 0) card.append(fiberGrid);
  }

  if (indepGoalSha || callerGoalSha || goalOrigin) {
    const hashGrid = el('div', { class: 'smt-grid' });
    if (indepGoalSha) {
      hashGrid.append(el('span', { class: 'smt-cell' }, `independent_goal_sha256: ${indepGoalSha}`));
    }
    hashGrid.append(el('span', { class: 'smt-cell' }, `caller_goal_sha256: ${callerGoalSha ?? 'none (independent only)'}`));
    if (callerGoalVerified !== null) {
      hashGrid.append(el('span', { class: 'smt-cell' }, `caller_goal_verified: ${String(Boolean(callerGoalVerified))}`));
    }
    if (goalOrigin) {
      hashGrid.append(el('span', { class: 'smt-cell' }, `goal_origin: ${goalOrigin}`));
    }
    card.append(hashGrid);
  }

  wrap.append(card);
}

function renderCggInfoView(container, result, context = {}) {
  const wrap = el('div', { class: 'infoview' });
  wrap.append(makeThreeRegisterHeader(result));

  if (result.mode === 'op15_capability_missing') {
    const badges = el('div', { class: 'badges' });
    badges.append(
      el('span', { class: 'badge' }, 'Op 15 · Track 2B Pending in Binary'),
      el('span', { class: 'badge ok' }, 'Op 12 / 13 / 14 JSON Wire Live'),
      el('span', { class: 'badge' }, result.overall_certification ?? 'NEVER_CERTIFIED_BY_FINITE_LOGS'),
    );
    wrap.append(badges);
    wrap.append(el('p', { class: 'viz-note' }, result.message));
    const actions = el('div', { class: 'badges' });
    const loadOp12Btn = el('button', { type: 'button', class: 'quiet' }, 'Load Live Op 12 JSON Wire');
    loadOp12Btn.addEventListener('click', () => {
      emitUiEvent(container, 'daoli:open-in-cgg', { target: 'Op 12 · S1 若开，则流 (SHAPE_AND_TAINT_CHECKED)' });
    });
    const loadOp14Btn = el('button', { type: 'button', class: 'quiet' }, 'Load Live Op 14 Unfolding Cert');
    loadOp14Btn.addEventListener('click', () => {
      emitUiEvent(container, 'daoli:open-in-cgg', { target: 'Op 14 · 见道 Open Future AG EF + Lean 4 (FINITE_MODEL_PROPERTY_PROVED)' });
    });
    actions.append(loadOp12Btn, loadOp14Btn);
    wrap.append(actions);
    container.append(wrap);
    return;
  }

  const badges = el('div', { class: 'badges' });
  const status = String(result.status ?? result.verdict ?? 'UNKNOWN');
  const cls = (status === 'KERNEL_VERIFIED' || status === 'SHAPE_AND_TAINT_CHECKED' || status === 'FINITE_MODEL_PROPERTY_PROVED' || status === 'KERNEL_ADMISSIBLE')
    ? 'badge ok'
    : (status === 'UNDECIDED_UNMAPPED_YET' || status === 'AMBIGUOUS_MULTI_PARSE' || status === 'UNDECIDED_BUDGET_OVERFLOW')
      ? 'badge'
      : 'badge bad';
  badges.append(
    el('span', { class: cls }, `Op ${result.cgg_op ?? '?'} · ${status}`),
    el('span', { class: 'badge' }, `Stratum: ${result.stratum ?? '?'}${result.kernel_stratum ? ` → kernel ${result.kernel_stratum}` : ''}`),
  );
  const branch = result.open_future_branch ?? result.branch ?? result.trajectory_branch;
  if (branch && branch !== 'none') {
    badges.append(el('span', { class: branch === 'open_future' ? 'badge ok' : 'badge bad' }, `Branch: ${branch}`));
  }
  const distStatus = result.disturbance_branch ?? result.disturbance_status ?? result.coupling_status;
  if (distStatus && distStatus !== 'none') {
    badges.append(el('span', { class: distStatus === 'zero_disturbance' ? 'badge ok' : 'badge bad' }, `Coupling: ${distStatus}`));
  }
  if (result.dcert_len) badges.append(el('span', { class: 'badge ok' }, `DCERT: ${result.dcert_len} B`));
  if (result.root_id !== undefined) badges.append(el('span', { class: 'badge' }, `root #${result.root_id}`));
  if (result.steps_used !== undefined) badges.append(el('span', { class: 'badge' }, `steps: ${result.steps_used}`));
  if (result.delegate_to) badges.append(el('span', { class: 'badge bad' }, `Wall 4 → ${result.delegate_to}`));
  if (result.lean4) badges.append(el('span', { class: 'badge ok' }, 'Lean 4 (0-axiom) ready'));
  if (result.cgg_checker) {
    badges.append(el('span', { class: result.cgg_checker.ok ? 'badge ok' : 'badge bad' },
      result.cgg_checker.ok ? 'cgg_checker: ok' : `cgg_checker: ${(result.cgg_checker.error_codes ?? []).join(', ')}`));
  }
  wrap.append(badges);

  if (result.cgg_op === 15) {
    renderSppfFatesAndReadings(wrap, container, result, context);
    if (!result.trace) {
      const replayBar = el('div', { class: 'badges' });
      const replayBtn = el('button', { type: 'button', class: 'primary', 'data-cgg-trace': 'op15' }, 'Replay 语 → daoli-trace-v1 → Op 14');
      replayBtn.addEventListener('click', () => {
        emitUiEvent(container, 'daoli:cgg-replay-trace', {
          text: result.text ?? result.input_snapshot?.text ?? '',
          op15: result,
        });
      });
      replayBar.append(replayBtn);
      wrap.append(replayBar);
    }
  }

  const theorems = normalizeTheoremEntries(result);
  const snap = result.input_snapshot?.bundle ?? result.input_snapshot ?? result;
  if (result.cgg_op === 14 || result.independent_goal_sha256 || result.caller_goal_sha256 || snap?.support_flows) {
    renderOp14SubstantiatedPanel(wrap, result, snap, theorems);
  }

  if (theorems.length) {
    wrap.append(el('div', { class: 'viz-title' }, 'Seeing the Way Unfolding Theorems (Op 14)'));
    const grid = el('div', { class: 'smt-grid' });
    for (const thm of theorems) {
      const thmStatus = String(thm.status ?? (thm.verified === true ? 'VERIFIED' : (thm.ok === false ? 'REJECTED' : 'FINITE_MODEL_PROPERTY_PROVED')));
      const thmBranch = thm.branch ? ` [${thm.branch}]` : '';
      const thmAnchor = thm.becoming_anchor ? ` · ${thm.becoming_anchor}` : '';
      const thmBytes = thm.dcert_len ? ` · ${thm.dcert_len}B` : '';
      const thmSteps = thm.steps_used !== undefined ? ` · ${thm.steps_used} steps` : '';
      const thmHash = thm.sha256 ? ` · ${String(thm.sha256).slice(0, 8)}` : '';
      grid.append(el('span', { class: 'smt-cell' }, `${thm.name}: ${thmStatus}${thmBranch}${thmAnchor}${thmBytes}${thmSteps}${thmHash}`));
    }
    wrap.append(grid);
  }

  renderUnfoldingStateSvg(wrap, snap);
  if (snap?.trajectory) renderTrajectorySvg(wrap, snap.trajectory);

  if (Array.isArray(result.unmapped_glyphs) && result.unmapped_glyphs.length) {
    wrap.append(el('p', { class: 'viz-note' }, `依然未知 (still unknown, never deadwood): ${result.unmapped_glyphs.join(' · ')}`));
  } else if (Array.isArray(result.unmapped_slots) && result.unmapped_slots.length) {
    wrap.append(el('p', { class: 'viz-note' }, `依然未知 slots: ${result.unmapped_slots.join(' · ')}`));
  }
  if (result.error?.message) wrap.append(el('p', { class: 'viz-note' }, String(result.error.message)));
  if (Array.isArray(result.errors) && result.errors.length) {
    for (const err of result.errors) {
      const msg = typeof err === 'string' ? err : `${err.code ?? 'ERROR'}: ${err.message ?? JSON.stringify(err)}`;
      wrap.append(el('p', { class: 'viz-note' }, msg));
    }
  }
  if (result.refutation_witness) {
    wrap.append(el('p', { class: 'viz-note' }, `Refutation witness: ${typeof result.refutation_witness === 'string' ? result.refutation_witness : JSON.stringify(result.refutation_witness)}`));
  }

  appendCopyLean4Block(wrap, result.lean4);

  wrap.append(el('p', { class: 'viz-note' }, 'A kernel check covers the lowered term only; it never certifies the world the sentence speaks of (NEVER_CERTIFIED_BY_FINITE_LOGS).'));
  container.append(wrap);
  if (result.trace?.schema === 'daoli-trace-v1') {
    renderTraceLineageTimeline(container, result.trace);
  }
}

export function renderVisual(container, tab, result, context = {}) {
  container.replaceChildren();
  if (!result || typeof result !== 'object') {
    container.hidden = true;
    return;
  }
  if (tab === 'elab') renderElabInfoView(container, result);
  else if (tab === 'dcert' || tab === 'dcert_export' || result.mode === 'dcert' || result.mode === 'dcert_export') renderDcertReceiptCard(container, result);
  else if (tab === 'trace' || result.schema === 'daoli-trace-v1' || result.mode === 'trace') renderTraceLineageTimeline(container, result);
  else if (tab === 'guard' || result.mode === 'guard') renderGuardView(container, result);
  else if (tab === 'rosetta' || result.mode === 'rosetta') renderRosettaExplorer(container, result);
  else if (tab === 'referee' && result.model) renderModalGraph(container, result);
  else if (tab === 'audit') {
    const wrap = el('div', { class: 'infoview' });
    wrap.append(makeThreeRegisterHeader(result));
    wrap.append(el('span', { class: result.verdict === 'REFUTED' || result.ok === false ? 'badge bad' : (isPositiveVerdict(String(result.verdict ?? '')) ? 'badge ok' : 'badge warn') }, `Audit: ${result.verdict ?? 'NO VERDICT'}`));
    container.append(wrap);
  }
  else if (tab === 'monitor') renderMonitorChart(container, result);
  else if (tab === 'smt') renderSmtTable(container, result);
  else if (tab === 'cgg') renderCggInfoView(container, result, context);
  container.hidden = container.childElementCount === 0;
}
