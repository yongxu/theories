// Strict-CSP pure DOM/SVG visualizers for Seeing the Way offline IDE (`PRC6` M4.3).
const SVG_NS = 'http://www.w3.org/2000/svg';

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

function renderElabInfoView(container, result) {
  const wrap = el('div', { class: 'infoview' });
  const badges = el('div', { class: 'badges' });
  const ok = Boolean(result.ok);
  badges.append(
    el('span', { class: ok ? 'badge ok' : 'badge bad' }, ok ? 'PROVED · DUAL REFEREE OK' : `REJECTED · ${result.verdict ?? 'ERROR'}`),
    el('span', { class: 'badge' }, `DCERT: ${result.dcert_bytes ?? 0} B`),
    el('span', { class: result.kernel?.ok ? 'badge ok' : 'badge bad' },
      result.kernel?.ok ? `Kernel SHA256: ${String(result.kernel.sha256 ?? '').slice(0, 12)}…` : 'Kernel: not accepted'),
    el('span', { class: result.lean4 ? 'badge ok' : 'badge' }, result.lean4 ? 'Lean 4 (0-axiom) ready' : 'No Lean export'),
  );
  wrap.append(badges);
  if (result.kernel?.ok) {
    wrap.append(el('p', { class: 'viz-note' },
      `Independent μCIC kernel replayed root #${result.kernel.root_id} in ${result.kernel.steps} steps (${result.kernel.traversals} traversals), 0 WASI imports.`));
  }
  if (Array.isArray(result.module_order) && result.module_order.length) {
    wrap.append(el('p', { class: 'viz-note' },
      `引 module order: ${result.module_order.join(' → ')} (entry ${result.entry ?? '?'}; goal: ${result.goal_origin ?? '?'})`));
  }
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
  wrap.append(
    el('div', { class: 'viz-title' }, `Rule-2 Trajectory (${keys.join(' · ')}) — Finite prefix never certifies eternal truth`),
    svg,
  );
  container.append(wrap);
}

function renderSmtTable(container, result) {
  const wrap = el('div', { class: 'infoview' });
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

function renderCggInfoView(container, result) {
  const wrap = el('div', { class: 'infoview' });
  const badges = el('div', { class: 'badges' });
  const status = String(result.status ?? result.verdict ?? 'UNKNOWN');
  const cls = status === 'KERNEL_VERIFIED' ? 'badge ok' : status === 'UNDECIDED_UNMAPPED_YET' ? 'badge' : 'badge bad';
  badges.append(
    el('span', { class: cls }, `Op ${result.cgg_op ?? '?'} · ${status}`),
    el('span', { class: 'badge' }, `Stratum: ${result.stratum ?? '?'}${result.kernel_stratum ? ` → kernel ${result.kernel_stratum}` : ''}`),
  );
  if (result.dcert_len) badges.append(el('span', { class: 'badge ok' }, `DCERT: ${result.dcert_len} B`));
  if (result.cgg_checker) {
    badges.append(el('span', { class: result.cgg_checker.ok ? 'badge ok' : 'badge bad' },
      result.cgg_checker.ok ? 'cgg_checker: ok' : `cgg_checker: ${(result.cgg_checker.error_codes ?? []).join(', ')}`));
  }
  wrap.append(badges);
  if (Array.isArray(result.unmapped_glyphs) && result.unmapped_glyphs.length) {
    wrap.append(el('p', { class: 'viz-note' }, `依然未知 (still unknown, never deadwood): ${result.unmapped_glyphs.join(' · ')}`));
  } else if (Array.isArray(result.unmapped_slots) && result.unmapped_slots.length) {
    wrap.append(el('p', { class: 'viz-note' }, `依然未知 slots: ${result.unmapped_slots.join(' · ')}`));
  }
  if (result.error?.message) wrap.append(el('p', { class: 'viz-note' }, String(result.error.message)));
  wrap.append(el('p', { class: 'viz-note' }, 'A kernel check covers the lowered term only; it never certifies the world the sentence speaks of (NEVER_CERTIFIED_BY_FINITE_LOGS).'));
  container.append(wrap);
}

export function renderVisual(container, tab, result) {
  container.replaceChildren();
  if (!result || typeof result !== 'object') {
    container.hidden = true;
    return;
  }
  if (tab === 'elab') renderElabInfoView(container, result);
  else if (tab === 'referee' && result.model) renderModalGraph(container, result);
  else if (tab === 'monitor') renderMonitorChart(container, result);
  else if (tab === 'smt') renderSmtTable(container, result);
  else if (tab === 'cgg') renderCggInfoView(container, result);
  container.hidden = container.childElementCount === 0;
}
