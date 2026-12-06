// Strict-CSP pure DOM/SVG visualizers for Seeing the Way offline IDE (`PRC6` M4.3).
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

function renderElabInfoView(container, result) {
  const wrap = el('div', { class: 'infoview' });
  wrap.append(makeThreeRegisterHeader(result));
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
  const rawLoci = Array.isArray(snap?.loci) ? snap.loci : [];
  const rawCouplings = Array.isArray(snap?.couplings) ? snap.couplings : [];
  if (!rawLoci.length && !rawCouplings.length) return;

  const locusMap = new Map();
  for (const l of rawLoci) {
    const id = typeof l === 'string' ? l : (l?.id ?? l?.locus_id);
    if (id && !locusMap.has(id)) {
      locusMap.set(id, typeof l === 'object' && l ? l : { id });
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
    const dist = Array.isArray(c?.disturbance) ? c.disturbance : [];
    const hasDisturbance = dist.length > 0;
    const stroke = hasDisturbance ? '#f5b6a4' : '#a7d9bf';
    const marker = hasDisturbance ? 'url(#c-arrow-bad)' : 'url(#c-arrow-ok)';
    const fiberKeys = Array.isArray(c?.fiber_map) ? c.fiber_map.map((kv) => Array.isArray(kv) ? kv[0] : String(kv)).join(',') : '';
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

function renderCggInfoView(container, result) {
  const wrap = el('div', { class: 'infoview' });
  wrap.append(makeThreeRegisterHeader(result));
  const badges = el('div', { class: 'badges' });
  const status = String(result.status ?? result.verdict ?? 'UNKNOWN');
  const cls = (status === 'KERNEL_VERIFIED' || status === 'SHAPE_AND_TAINT_CHECKED' || status === 'FINITE_MODEL_PROPERTY_PROVED')
    ? 'badge ok'
    : status === 'UNDECIDED_UNMAPPED_YET'
      ? 'badge'
      : 'badge bad';
  badges.append(
    el('span', { class: cls }, `Op ${result.cgg_op ?? '?'} · ${status}`),
    el('span', { class: 'badge' }, `Stratum: ${result.stratum ?? '?'}${result.kernel_stratum ? ` → kernel ${result.kernel_stratum}` : ''}`),
  );
  const branch = result.open_future_branch ?? result.branch ?? result.trajectory_branch;
  if (branch) {
    badges.append(el('span', { class: branch === 'open_future' ? 'badge ok' : 'badge bad' }, `Branch: ${branch}`));
  }
  const distStatus = result.disturbance_branch ?? result.disturbance_status ?? result.coupling_status;
  if (distStatus) {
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

  const theorems = normalizeTheoremEntries(result);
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

  const snap = result.input_snapshot?.bundle ?? result.input_snapshot ?? result;
  renderUnfoldingStateSvg(wrap, snap);
  if (snap?.trajectory) renderTrajectorySvg(wrap, snap.trajectory);

  if (Array.isArray(result.unmapped_glyphs) && result.unmapped_glyphs.length) {
    wrap.append(el('p', { class: 'viz-note' }, `依然未知 (still unknown, never deadwood): ${result.unmapped_glyphs.join(' · ')}`));
  } else if (Array.isArray(result.unmapped_slots) && result.unmapped_slots.length) {
    wrap.append(el('p', { class: 'viz-note' }, `依然未知 slots: ${result.unmapped_slots.join(' · ')}`));
  }
  if (result.error?.message) wrap.append(el('p', { class: 'viz-note' }, String(result.error.message)));
  if (result.refutation_witness) {
    wrap.append(el('p', { class: 'viz-note' }, `Refutation witness: ${typeof result.refutation_witness === 'string' ? result.refutation_witness : JSON.stringify(result.refutation_witness)}`));
  }

  if (typeof result.lean4 === 'string' && result.lean4.trim()) {
    const hdr = el('div', { class: 'badges' });
    hdr.append(el('span', { class: 'viz-title' }, '0-Axiom Lean 4 Export'));
    const copyBtn = el('button', { type: 'button', class: 'quiet' }, 'Copy Lean 4');
    copyBtn.addEventListener('click', async () => {
      try {
        await navigator.clipboard?.writeText(result.lean4);
        copyBtn.textContent = 'Copied Lean 4';
        setTimeout(() => { copyBtn.textContent = 'Copy Lean 4'; }, 1500);
      } catch {
        copyBtn.textContent = 'Use Export .lean';
      }
    });
    hdr.append(copyBtn);
    wrap.append(hdr, el('pre', { class: 'lean-export' }, result.lean4));
  }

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
