// Bilingual (Chinese-primary + 1-click English toggle), Zero-Dependency Offline 3-Screen Living Workbench.
// Strict CSP safe: zero innerHTML, zero inline style attributes, zero external URLs, zero telemetry.
import {
  UI_I18N,
  TRUST_BADGE_META,
  PLAIN_PRESET_TITLES,
  PLAIN_PRESET_TITLES_EN,
  DROP_REASON_ZH,
  DROP_REASON_EN,
  VERDICT_META,
  OPEN_SUBCODE_META,
  OPEN_SUBCODE_META_EN,
  FALLBACK_COMPARE_PRESETS,
  FALLBACK_SINGLE_PRESETS,
  FALLBACK_PARENT_LAWS,
  MOTHER_SCRIPTURE_CHAPTERS,
  LIVING_SEED_DISTILLED,
  EMPIRICAL_WALLS,
  EMPIRICAL_WALLS_EN,
  getOpenMirrorSnippets,
} from './living_content.mjs';
import {
  applyToggleToSketch, comparisonDraft, hasComparisonSeal,
  matchingToggle, missingComparisonFields, presetDraft,
} from './living_worker_ops.mjs';

export const LANG_STORAGE_KEY = 'jiandao_living_lang';

export function resolveInitialLang(search = '', storage = null) {
  try {
    const params = new URLSearchParams(String(search || ''));
    const q = (params.get('lang') || '').trim().toLowerCase();
    if (q === 'en' || q === 'zh') return q;
  } catch {}
  try {
    const saved = storage && typeof storage.getItem === 'function'
      ? String(storage.getItem(LANG_STORAGE_KEY) || '').trim().toLowerCase()
      : '';
    if (saved === 'en' || saved === 'zh') return saved;
  } catch {}
  return 'zh';
}

function el(tag, attrs = {}, ...children) {
  const node = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (v === null || v === undefined || v === false) continue;
    if (k === 'className') node.setAttribute('class', String(v));
    else if (k === 'text') node.textContent = String(v);
    else if (k === 'disabled' || k === 'hidden' || k === 'checked' || k === 'selected') {
      node[k] = Boolean(v);
      if (v) node.setAttribute(k, '');
    } else {
      node.setAttribute(k, String(v));
    }
  }
  for (const child of children.flat()) {
    if (child === null || child === undefined || child === false) continue;
    if (typeof child === 'string' || typeof child === 'number') {
      node.append(document.createTextNode(String(child)));
    } else {
      node.append(child);
    }
  }
  return node;
}

function formatWitnessValue(val, isEn = false) {
  if (val === null || val === undefined) return '∅';
  if (typeof val === 'boolean') return isEn ? (val ? 'true' : 'false') : (val ? '然 (true)' : '否 (false)');
  if (typeof val === 'object' && 'num' in val && 'den' in val) {
    return String(val.den) === '1' ? String(val.num) : `${val.num}/${val.den}`;
  }
  if (typeof val === 'object') return JSON.stringify(val);
  return String(val);
}

function renderAssignmentChips(assignment, isEn = false) {
  const grid = el('div', { class: 'lw-chip-grid' });
  const emptyMsg = isEn ? 'No assignments supplied' : '未提供赋值';
  if (!assignment || typeof assignment !== 'object') {
    grid.append(el('span', { class: 'lw-chip' }, emptyMsg));
    return grid;
  }
  let hasStructuredBuckets = false;
  for (const section of ['bools', 'rats', 'labels']) {
    const obj = assignment[section];
    if (!obj || typeof obj !== 'object') continue;
    hasStructuredBuckets = true;
    for (const [k, v] of Object.entries(obj)) {
      grid.append(el('span', { class: 'lw-chip' }, `${k} = ${formatWitnessValue(v, isEn)}`));
    }
  }
  if (!grid.childElementCount && !hasStructuredBuckets) {
    for (const [k, v] of Object.entries(assignment)) {
      grid.append(el('span', { class: 'lw-chip' }, `${k} = ${formatWitnessValue(v, isEn)}`));
    }
  }
  if (!grid.childElementCount) {
    grid.append(el('span', { class: 'lw-chip is-accent' }, emptyMsg));
  }
  return grid;
}

export function buildFeedbackEntry({
  comprehension60s = 'clear',
  frictionWord = '',
  unmappedEdge = '',
  noiseLevel = 'calm',
  screen = 'screen-mirror',
  lang = 'zh',
  note = '',
  openLocusCount = 0,
  obstructedCount = 0,
  flagCount = 0,
  timestamp = null,
} = {}) {
  const ts = timestamp || new Date().toISOString().replace(/\.\d{3}Z$/, 'Z');
  const helped = comprehension60s === 'clear' ? true : comprehension60s === 'unclear' ? false : null;
  const tooVerbose = noiseLevel === 'noisy';
  const userKeptOn = noiseLevel !== 'noisy';
  const noteParts = [];
  if (comprehension60s) noteParts.push(`60s=${comprehension60s}`);
  if (frictionWord && frictionWord.trim()) noteParts.push(`friction=${frictionWord.trim()}`);
  if (noiseLevel) noteParts.push(`noise=${noiseLevel}`);
  if (screen) noteParts.push(`screen=${screen}`);
  if (lang) noteParts.push(`lang=${lang}`);
  if (note && note.trim()) noteParts.push(note.trim());
  return {
    timestamp: ts,
    mode: 'compact',
    open_locus_count: Number.isInteger(openLocusCount) ? openLocusCount : 0,
    obstructed_count: Number.isInteger(obstructedCount) ? obstructedCount : 0,
    user_kept_on: Boolean(userKeptOn),
    flag_count: Number.isInteger(flagCount) ? flagCount : 0,
    note: noteParts.join(' | '),
    helped_spot_blindspot: helped,
    too_verbose: Boolean(tooVerbose),
    unmapped_edge: String(unmappedEdge || '').trim(),
    comprehension_60s: String(comprehension60s || 'clear'),
    friction_word: String(frictionWord || '').trim(),
    noise_level: String(noiseLevel || 'calm'),
    source_surface: 'living_workbench_local',
  };
}

function renderComparisonStatus(container, result, isEn) {
  const missing = missingComparisonFields(result.input_snapshot || {});
  const names = isEn
    ? { left_prose: 'A text', right_prose: 'B text', left_sketch: 'A skeleton', right_sketch: 'B skeleton' }
    : { left_prose: '甲侧原句', right_prose: '乙侧原句', left_sketch: '甲侧骨架', right_sketch: '乙侧骨架' };
  const messages = {
    incomplete: [`请补上${missing.map((k) => names[k]).join('、')}。本次尚未比较。`,
      `Fill in ${missing.map((k) => names[k]).join(', ')} before comparing.`],
    review: ['原句已改，骨架仍是旧版。请逐项核对上方两者的对应，修改骨架或确认对应后再比较。',
      'The text changed. Its old skeleton is still above. Edit that skeleton or confirm the correspondence before comparing.'],
    edited: ['草稿已改。核对两边原句和骨架后，可重新比较。',
      'Draft changed. Review the text and skeletons, then compare again.'],
    pending: ['正在比较本次的两份骨架…', 'Comparing these two skeletons…'],
    unavailable: ['本地比较器或所需模块不可用，本次未得出结论。请检查离线资源后重试。',
      'A local comparison module is unavailable. Check the offline bundle and try again.'],
    invalid: ['本次没有得到可核对的图和比较结果。请检查骨架或重试。',
      'Could not obtain graphs and a result for these inputs. Check the skeletons or try again.'],
    empty: ['未找到可对应的算子。请核对两边骨架里写明了哪些操作。',
      'No operators could be paired. Check the operations in each skeleton.'],
    witness: ['未得到能使两边答案不同的完整赋值。请核对反例是否给出了两边条件和守卫所需的值。',
      'No complete assignment separated these graphs on replay. Check the values needed by each condition and guard.'],
  };
  const message = (messages[result.status] || messages.invalid)[isEn ? 1 : 0];
  container.replaceChildren(el('div', { class: 'lw-epistemic-band is-s2', 'data-comparison-state': result.status || 'invalid' },
    el('p', { class: 'lw-band-note' }, message)));
}

export function renderCompareVerdict(container, result, callbacks = {}, lang = 'zh') {
  container.replaceChildren();
  if (!result || typeof result !== 'object') return;
  const isEn = lang === 'en';
  if (result.status !== 'compared' || !result.ok || !result.graphs) {
    renderComparisonStatus(container, result, isEn);
    return;
  }
  const wrap = el('div', { class: 'lw-verdict-wrap', 'data-panel': 'living-compare-verdict' });
  const vKey = String(result.verdict || 'OPEN_LOCUS');
  const vMeta = VERDICT_META[vKey] || VERDICT_META.OPEN_LOCUS;
  const signed = hasComparisonSeal(result);
  const checked = result.reviewed === true;
  const evaluated = result.counterexample_witness && result.skeleton_trust_badge === 'COUNTEREXAMPLE_EVAL_VERIFIED';
  const effectiveBadge = signed ? 'VERIFIED_S1_DUAL_KERNEL'
    : evaluated && result.trust_badge === 'COUNTEREXAMPLE_EVAL_VERIFIED' ? 'COUNTEREXAMPLE_EVAL_VERIFIED' : 'S2_UNTRUSTED_SKETCH';
  const badgeMeta = TRUST_BADGE_META[effectiveBadge];

  const mapBand = el('div', {
    class: `lw-epistemic-band ${checked ? 'is-l1' : 'is-s2'}`,
    'data-band': 'mapping-layer',
  });
  mapBand.append(el('div', { class: 'lw-band-hdr' },
    el('span', { class: 'lw-band-kicker' }, isEn ? 'Layer 1 · Text and skeleton' : '第一层 · 原句与骨架的对应'),
    el('span', { class: `lw-pill ${checked ? 'is-ok' : 'is-s2'}` },
      checked
        ? (isEn ? 'Reviewed by the reader' : '读者已核对本版')
        : (isEn ? 'Prose Mapping (Human Check Required / 验⊭)' : '自然语言映射（需人核对 / 验⊭）'))));
  const fromExample = result.graphs.origin === 'example';
  const toggled = Object.values(result.graphs.toggles || {}).some((t) => Object.keys(t).length);
  const sourceNote = toggled
    ? (isEn ? 'The example graphs were updated with the selected assumptions. Check how the controls changed the constraints in the audit drawer.'
      : '本次按拨片改写样例图。请在审计抽屉中核对拨片引入的假设和约束。')
    : fromExample
      ? (isEn ? 'Both skeletons match the example. This run uses the graphs supplied by its author.'
        : '两边骨架与样例逐字相同，本次采用作者给出的两张图。')
      : (isEn ? 'This run parses both skeletons afresh. An edited skeleton may yield a different graph from the author’s example.'
        : '本次重新解析两边骨架。解析所得的图可能与作者给的样例图不同。');
  mapBand.append(el('p', { class: 'lw-band-note' }, sourceNote,
    isEn ? ' The comparator reads graphs. It cannot confirm what the text means.'
      : '比较器只读图，原句是否表达了这些条件仍需人判断。'));
  const dropReasons = isEn ? DROP_REASON_EN : DROP_REASON_ZH;
  const formatDroppedItem = (d, side = '') => {
    if (typeof d === 'string') return side ? `${side}: ${d}` : d;
    if (d && typeof d === 'object') {
      const label = d.term || JSON.stringify(d);
      const reasonRaw = d.reason ? String(d.reason) : '';
      const reasonLoc = reasonRaw ? (dropReasons[reasonRaw] || reasonRaw) : '';
      const reason = reasonLoc ? (isEn ? ` (${reasonLoc})` : `（${reasonLoc}）`) : '';
      return `${side ? `${side}${isEn ? ': ' : '：'}` : ''}${label}${reason}`;
    }
    return String(d);
  };
  let dropped = [];
  if (Array.isArray(result.dropped_terms)) {
    dropped = result.dropped_terms.map((d) => formatDroppedItem(d));
  } else if (result.dropped_terms && typeof result.dropped_terms === 'object') {
    for (const d of (result.dropped_terms.left || [])) dropped.push(formatDroppedItem(d, isEn ? 'A' : '甲'));
    for (const d of (result.dropped_terms.right || [])) dropped.push(formatDroppedItem(d, isEn ? 'B' : '乙'));
  }
  if (dropped.length) {
    const dropRow = el('div', { class: 'lw-drop-row' },
      el('span', { class: 'lw-drop-label' }, isEn
        ? 'Omissions recorded in the graph'
        : '图中记录的省略项'),
      ...dropped.map((d) => el('span', { class: 'lw-chip is-muted' }, String(d))),
    );
    mapBand.append(dropRow);
  }
  wrap.append(mapBand);

  // Reader review, structural comparison and proof replay answer different questions.
  const tone = signed || evaluated ? vMeta.tone : 'warn';
  const structBand = el('div', {
    class: `lw-epistemic-band lw-verdict-card is-${tone}`,
    'data-band': 'skeleton-verdict',
  });
  const band2Kicker = isEn ? 'Layer 2 · Comparing the two graphs' : '第二层 · 比较这两张图';
  const proofLabel = signed
    ? (isEn ? 'Structural mapping · Dual-Kernel Signed' : '结构映射已由两套独立内核复算签收')
    : checked
      ? (isEn ? 'No dual-kernel proof for this comparison' : '本次没有双核复算通过的证明')
      : (isEn ? 'Prose Draft Mode · Not Dual-Kernel Signed' : '自然语言草案模式 · 未双核签收');
  const isMapping = vKey === 'OPERATOR_ISOMORPHIC';
  const heading = isMapping
    ? (signed ? (isEn ? 'One-to-one operator mapping' : '算子结构一一对应')
              : (isEn ? 'Candidate operator mapping' : '候选算子对应'))
    : vKey === 'CO_INSTANTIATES_LAW'
      ? (isEn ? 'Possible shared law' : '候选共同母律')
      : vKey === 'STRICT_REFINEMENT'
        ? (isEn ? 'Possible strict refinement' : '候选严格精化')
        : (isEn ? vMeta.en : vMeta.zh);
  const verdictTop = el('div', { class: 'lw-verdict-top' },
    el('div', { class: 'lw-verdict-title-row' },
      el('span', { class: `lw-glyph-seal is-${tone}` }, signed || evaluated || vKey === 'OPEN_LOCUS' ? vMeta.glyph : '拟'),
      el('div', {},
        el('div', { class: 'lw-band-kicker' }, band2Kicker),
        el('h3', { class: 'lw-verdict-heading' }, heading),
      ),
    ),
    el('div', { class: 'lw-badge-stack' },
      el('span', { class: `lw-pill is-${badgeMeta.tone}`, 'data-trust-badge': effectiveBadge },
        signed ? (isEn ? 'Dual-Kernel Verified · mapping only' : '两套独立内核已验结构映射')
          : evaluated ? (isEn ? 'Counterexample replayed' : '已代入反例复算')
            : (isEn ? 'Comparator output' : '比较器输出')),
      el('span', { class: `lw-pill ${signed ? 'is-ok' : 'is-s2'}` }, proofLabel),
    ),
  );
  structBand.append(verdictTop);
  if (isMapping) {
    const inhabited = Boolean(result.positive_witness?.sigma_a && result.positive_witness?.sigma_b);
    structBand.append(el('div', {
      class: 'lw-band-hdr', 'data-inhabitance': inhabited ? 'evaluated' : 'unverified',
    },
    el('span', { class: inhabited ? 'lw-pill is-ok' : 'lw-pill is-s2' },
      inhabited ? (isEn ? 'Both sides have evaluated examples' : '两侧各有可成立的赋值')
        : (isEn ? 'Satisfiability unverified' : '两侧可成立性未核')),
    el('span', { class: 'lw-band-note' }, isEn
      ? 'Matching operators alone cannot establish that the texts mean the same thing.'
      : '只凭算子对应，不能认定两句同义。')));
  }
  if (signed) {
    structBand.append(el('p', { class: 'lw-trust-explain' },
      isEn ? 'The proof covers the listed type, role, operator, polarity and edge matches. Check numerical assumptions and strictness separately.'
        : '证明只覆盖所列类型、角色、算子、极性和边的对应。数值假设和精化是否严格需另核。'));
  }

  const openSubcode = result.open_subcode || result.subcode || null;
  const subcodeTable = isEn ? OPEN_SUBCODE_META_EN : OPEN_SUBCODE_META;
  if (openSubcode && subcodeTable[openSubcode]) {
    structBand.append(el('div', { class: 'lw-subcode-banner' },
      isEn ? `Open reason (${openSubcode}): ${subcodeTable[openSubcode]}` : `未定子因（${openSubcode}）：${subcodeTable[openSubcode]}`));
  }
  if (result.vacuity_rejected) {
    structBand.append(el('div', { class: 'lw-subcode-banner' }, isEn
      ? 'Non-vacuity guard triggered: empty contradictions detected — refused to declare them isomorphic.'
      : '非空性护栏已触发：检测到空壳矛盾，已拒绝把两个自相矛盾误判为同构。'));
  }
  // Structural evidence details
  const detailGrid = el('div', { class: 'lw-detail-grid' });
  const bio = (isEn && result.bijection_en) ? result.bijection_en : result.bijection;
  if (bio && (bio.carriers?.length || bio.ops?.length)) {
    const bioCard = el('div', { class: signed ? 'lw-mini-card is-ok' : 'lw-mini-card' },
      el('div', { class: 'lw-mini-title' }, isEn
        ? 'Role mapping'
        : '角色对应表'),
    );
    const chips = el('div', { class: 'lw-chip-grid' });
    for (const pair of (bio.carriers || [])) {
      if (Array.isArray(pair) && pair.length >= 2) chips.append(el('span', { class: 'lw-chip' }, `${pair[0]} ⇄ ${pair[1]}`));
    }
    for (const pair of (bio.ops || [])) {
      if (Array.isArray(pair) && pair.length >= 2) chips.append(el('span', { class: 'lw-chip' }, `${pair[0]} ≅ ${pair[1]}`));
    }
    bioCard.append(chips);
    detailGrid.append(bioCard);
  }

  if (result.positive_witness && (result.positive_witness.sigma_a || result.positive_witness.sigma_b)) {
    const posCard = el('div', { class: 'lw-mini-card is-ok' },
      el('div', { class: 'lw-mini-title' }, isEn
        ? 'Satisfiable Non-Empty Witnesses (Refuses Vacuous Contradictions)'
        : '可成立实例见证（拒绝把两个空壳矛盾误判为同构）'),
    );
    if (result.positive_witness.sigma_a) {
      posCard.append(
        el('div', { class: 'lw-mini-sub' }, isEn ? 'Witness σ_A (Expression A holds):' : '见证 σ_A（甲侧成立）：'),
        renderAssignmentChips(result.positive_witness.sigma_a, isEn),
      );
    }
    if (result.positive_witness.sigma_b) {
      posCard.append(
        el('div', { class: 'lw-mini-sub' }, isEn ? 'Witness σ_B (Expression B holds):' : '见证 σ_B（乙侧成立）：'),
        renderAssignmentChips(result.positive_witness.sigma_b, isEn),
      );
    }
    detailGrid.append(posCard);
  }

  if (evaluated && result.counterexample_witness?.sigma_star) {
    const ceCard = el('div', { class: 'lw-mini-card is-bad' },
      el('div', { class: 'lw-mini-title' }, isEn
        ? `Separating Counterexample Witness σ* (${result.counterexample_witness.direction || 'SPLIT'})`
        : `分离 / 反例见证 σ*（${result.counterexample_witness.direction || 'SPLIT'}）`),
      renderAssignmentChips(result.counterexample_witness.sigma_star, isEn),
      el('p', { class: 'lw-mini-text' }, isEn
        ? `A returns ${result.counterexample_witness.left_val}. B returns ${result.counterexample_witness.right_val}.`
        : `甲为${result.counterexample_witness.left_val ? '真' : '假'}，乙为${result.counterexample_witness.right_val ? '真' : '假'}。`),
    );
    detailGrid.append(ceCard);
  }

  if (result.horizon_delta) {
    let hdText = '';
    if (typeof result.horizon_delta === 'string') {
      hdText = result.horizon_delta;
    } else if (typeof result.horizon_delta === 'object') {
      const parts = [];
      if (Array.isArray(result.horizon_delta.left_only_guards) && result.horizon_delta.left_only_guards.length) {
        parts.push(`${isEn ? 'Left-only guards: ' : '甲侧独有守卫：'}${result.horizon_delta.left_only_guards.map((g) => g.horizon || g.id || JSON.stringify(g)).join(isEn ? ', ' : '、')}`);
      }
      if (Array.isArray(result.horizon_delta.right_only_guards) && result.horizon_delta.right_only_guards.length) {
        parts.push(`${isEn ? 'Right-only guards: ' : '乙侧独有守卫：'}${result.horizon_delta.right_only_guards.map((g) => g.horizon || g.id || JSON.stringify(g)).join(isEn ? ', ' : '、')}`);
      }
      if (Array.isArray(result.horizon_delta.shifted_predicates) && result.horizon_delta.shifted_predicates.length) {
        parts.push(`${isEn ? 'Shifted predicates: ' : '偏移谓词数：'}${result.horizon_delta.shifted_predicates.length}`);
      }
      hdText = parts.join(' · ') || JSON.stringify(result.horizon_delta);
    }
    detailGrid.append(el('div', { class: 'lw-mini-card is-warn' },
      el('div', { class: 'lw-mini-title' }, isEn
        ? 'Horizon Guard Shift ΔH (Crossing Reopens Omission)'
        : '局境守卫偏移 ΔH（移境自动重开）'),
      el('p', { class: 'lw-mini-text' }, hdText),
    ));
  }

  if (Array.isArray(result.matched_laws) && result.matched_laws.length) {
    const lawEnFallback = {
      L1: 'Observer Blindness (Lossy Summary)',
      L2: 'Reserve Drain (Net Deficit Breaches Floor)',
      L3: 'Compositional Obstruction',
      L4: 'Open Unfolding (Viability Core)',
      L5: 'Horizon & Lag Seam',
      L6: 'Finite-Prefix & Normative Walls',
      guan_mang: 'Observer Blindness',
      cun_hao: 'Reserve Drain',
      he_zu: 'Compositional Obstruction',
      zhan_kai: 'Open Unfolding',
      feng_huan: 'Horizon & Lag Seam',
      yan_jie: 'Finite-Prefix & Normative Walls',
      观盲: 'Observer Blindness',
      存耗: 'Reserve Drain',
      合阻: 'Compositional Obstruction',
      展开: 'Open Unfolding',
      缝环: 'Horizon & Lag Seam',
      验界: 'Finite-Prefix & Normative Walls',
    };
    const resolveLawLabelEn = (l) => {
      if (typeof l === 'string') return lawEnFallback[l] || l;
      if (l.law_name_en) return l.law_name_en;
      const id = String(l.law_id || '');
      if (lawEnFallback[id]) return lawEnFallback[id];
      const zh = String(l.law_name_zh || '');
      if (zh.includes('观盲') || id.includes('BLIND')) return lawEnFallback.L1;
      if (zh.includes('存耗') || id.includes('DRAIN') || id.includes('RESERVE')) return lawEnFallback.L2;
      if (zh.includes('合阻') || id.includes('OBSTRUCT') || id.includes('COMP')) return lawEnFallback.L3;
      if (zh.includes('展开') || id.includes('UNFOLD')) return lawEnFallback.L4;
      if (zh.includes('缝环') || id.includes('HORIZON') || id.includes('LAG')) return lawEnFallback.L5;
      if (zh.includes('验界') || id.includes('WALL') || id.includes('PREFIX')) return lawEnFallback.L6;
      return zh || id;
    };
    const lawCard = el('div', { class: 'lw-mini-card' },
      el('div', { class: 'lw-mini-title' }, isEn
        ? 'Candidate laws reported by the comparator'
        : '比较器列出的候选母律'),
      el('div', { class: 'lw-chip-grid' }, ...result.matched_laws.map((l) => {
        if (typeof l === 'string') return el('span', { class: 'lw-chip is-accent' }, isEn ? resolveLawLabelEn(l) : l);
        const name = isEn ? resolveLawLabelEn(l) : (l.law_name_zh || l.law_id);
        const suffix = l.status === 'CANDIDATE_UNPROVED_S2' ? (isEn ? ' [candidate]' : ' [待证候选]') : '';
        return el('span', { class: 'lw-chip is-accent' }, `${name}${suffix}`);
      })),
    );
    detailGrid.append(lawCard);
  }

  if (detailGrid.childElementCount) structBand.append(detailGrid);

  // Four questions. Derive scope from the evidence available in this run.
  const q1Val = heading;
  const q2Val = isEn ? 'Check the assumptions on each graph against the two original texts.'
    : '请逐项核对原句中的条件是否进入两张图。';
  const gaps = result.consensus_4q?.q3_missing_or_unvoiced;
  const q3Val = Array.isArray(gaps) && gaps.length ? gaps.join(isEn ? ', ' : '、')
    : isEn ? 'No further gaps were reported. Conditions outside these graphs remain open.'
      : '比较器未另列缺口。图外还有哪些条件，仍待查。';
  const q4Val = signed
    ? (isEn ? 'Inspect the structural goal and its proof below. Test the assumptions separately.'
      : '可在下方查验结构目标和证明。所借假设仍需另行检验。')
    : evaluated
      ? (isEn ? 'Substitute the witness into the two graphs and compare their answers.'
        : '将上方见证代入两张图，核对各自答案。')
      : (isEn ? 'Inspect the input graphs below. No proof was replayed successfully for this comparison.'
        : '可在下方核对两张输入图，本次没有复算通过的证明。');
  const qItems = isEn
    ? [
        ['1 · Same or Split?', q1Val],
        ['2 · Situation Complete?', q2Val],
        ['3 · What Is Missing?', q3Val],
        ['4 · Verification Path', q4Val],
      ]
    : [
        ['一 · 判同异', q1Val],
        ['二 · 查境全', q2Val],
        ['三 · 指缺口', q3Val],
        ['四 · 给验路', q4Val],
      ];
  const qGrid = el('div', { class: 'lw-4q-grid', 'data-section': 'consensus-4q' },
    ...qItems.map(([title, body]) => el('div', { class: 'lw-4q-card' },
      el('div', { class: 'lw-4q-title' }, title),
      el('p', { class: 'lw-4q-body' }, String(body)),
    )),
  );
  structBand.append(el('div', { class: 'lw-band-kicker lw-mt' }, isEn ? 'Four Questions of Shared Rationality' : '共同理性四问'), qGrid);

  // Action Bar: Audit Drawer & 1-Bit Tamper Test
  const auditOpenLabel = isEn ? 'Inspect inputs and evidence' : '查看本次输入和依据';
  const auditCloseLabel = isEn ? 'Close audit drawer' : '收起审计抽屉';
  const actionRow = el('div', { class: 'lw-action-row' });
  const auditBtn = el('button', { type: 'button', class: 'quiet', id: 'lw-audit-drawer-btn' }, auditOpenLabel);
  const tamperBtn = el('button', { type: 'button', class: 'quiet lw-tamper-btn', id: 'lw-compare-tamper-btn' },
    isEn ? 'Flip 1 Bit of Proof Certificate' : '一键翻转证明证书 1 比特试毒');
  actionRow.append(auditBtn);
  if (signed) actionRow.append(tamperBtn);
  structBand.append(actionRow);

  const tamperSlot = el('div', { class: 'lw-tamper-slot', id: 'lw-compare-tamper-slot', hidden: true });
  const auditDrawer = el('div', { class: 'lw-audit-drawer', id: 'lw-compare-audit-drawer', hidden: true });

  auditBtn.addEventListener('click', () => {
    const open = auditDrawer.hidden;
    auditDrawer.hidden = !open;
    auditBtn.textContent = open ? auditCloseLabel : auditOpenLabel;
    if (open && typeof callbacks.onOpenAudit === 'function') {
      callbacks.onOpenAudit(auditDrawer, result);
    }
  });
  tamperBtn.addEventListener('click', async () => {
    tamperSlot.hidden = false;
    tamperBtn.disabled = true;
    try {
      await callbacks.onRunTamper?.(tamperSlot, result);
    } finally {
      tamperBtn.disabled = false;
    }
  });

  structBand.append(tamperSlot, auditDrawer);

  // Permanent honesty footer inside verdict card
  structBand.append(el('div', { class: 'lw-firewall-bar' },
    el('span', {}, isEn
      ? '验 ⊭ Finite checks never certify eternal safety (NEVER_CERTIFIED_BY_FINITE_LOGS)'
      : '验 ⊭ 有限校验永不签发永恒安全证书（NEVER_CERTIFIED_BY_FINITE_LOGS）'),
    el('span', {}, isEn
      ? '独 ⊭ Pure dynamics & structural laws never entail what we ought to choose'
      : '独 ⊭（律不推愿） 纯动力学与结构规律永不推出“应当如何选择”'),
  ));

  wrap.append(structBand);
  container.append(wrap);
}

export function renderAuditDrawerContents(drawer, payload, lang = 'zh') {
  drawer.replaceChildren();
  const isEn = lang === 'en';
  const box = el('div', { class: 'lw-drawer-inner' });
  box.append(el('div', { class: 'lw-mini-title' }, isEn
    ? 'Input graphs and evidence for this comparison' : '本次比较的输入图与依据'));

  const badges = el('div', { class: 'lw-chip-grid' });
  if (payload.dcert_sha256) badges.append(el('span', { class: 'lw-chip is-accent' }, `Certificate SHA-256: ${payload.dcert_sha256.slice(0, 16)}…`));
  if (payload.dcert_bytes) badges.append(el('span', { class: 'lw-chip' }, `${isEn ? 'Size' : '体积'}: ${payload.dcert_bytes} B`));
  if (payload.dual_kernel_agree !== undefined) {
    badges.append(el('span', { class: `lw-chip ${payload.dual_kernel_agree ? 'is-accent' : 'is-bad'}` },
      isEn
        ? `Dual Kernels: ${payload.dual_kernel_agree ? 'Frozen Rust × Self-Hosted Wen Agreed' : 'Not Agreed'}`
        : `双核合议: ${payload.dual_kernel_agree ? '冻结 Rust 核 × 自举文核 一致' : '未合议'}`));
  }
  if (payload.core7_origin) badges.append(el('span', { class: 'lw-chip' }, `${isEn ? '7-Atom Source' : '底码来源'}: ${payload.core7_origin}`));
  box.append(badges);

  if (payload.core7_asm) {
    box.append(
      el('div', { class: 'lw-mini-sub' }, isEn
        ? 'Minimal 7-Atom Kernel Assembly ({Sort, BVar, Const, Pi, Lam, App, Let}):'
        : '七字极简底码视图（体 / 此 / 典 / 凡 / 函 / 施 / 令）：'),
      el('pre', { class: 'lw-code-pre' }, String(payload.core7_asm)),
    );
  }
  if (payload.trace_json) {
    box.append(
      el('div', { class: 'lw-mini-sub' }, isEn
        ? 'Comparison record (JSON)'
        : '本次比较记录（JSON）'),
      el('pre', { class: 'lw-code-pre' }, JSON.stringify(payload.trace_json, null, 2)),
    );
  }
  drawer.append(box);
}

export function renderTamperResultCard(slot, tamperRes, lang = 'zh') {
  slot.replaceChildren();
  const isEn = lang === 'en';
  const rejected = tamperRes?.rejected === true && tamperRes.agree === true;
  const card = el('div', { class: `lw-tamper-card ${rejected ? 'is-rejected-ok' : 'is-bad'}` },
    el('div', { class: 'lw-band-hdr' },
      el('span', { class: 'lw-mini-title' }, rejected
        ? (isEn ? '1-Bit Tamper Test Passed: Both Independent Kernels Rejected It on the Spot' : '1 比特篡改试毒通过：双核 / 文核已当场拒收')
        : (isEn ? 'Joint rejection unconfirmed' : '未能确认两套内核一致拒收')),
      el('span', { class: `lw-pill ${rejected ? 'is-ok' : 'is-bad'}` }, tamperRes?.code || (rejected ? 'REJECTED' : 'UNEXPECTED_PASS')),
    ),
    el('p', { class: 'lw-band-note' }, (isEn ? tamperRes?.detail_en : tamperRes?.detail)
      || tamperRes?.detail
      || (isEn ? 'No matching replay result.' : '没有对应的复算结果。')),
  );
  if (tamperRes?.rust_code || tamperRes?.wen_code) {
    card.append(el('div', { class: 'lw-chip-grid' },
      el('span', { class: 'lw-chip' }, `${isEn ? 'Frozen Rust Kernel' : '冻结 Rust 核'}: ${tamperRes.rust_code || '-'}`),
      el('span', { class: 'lw-chip' }, `${isEn ? 'Self-Hosted Wen Kernel' : '自举文核'}: ${tamperRes.wen_code || '-'}`),
      el('span', { class: 'lw-chip is-accent' }, `${isEn ? 'Dual-Kernel Joint Rejection' : '双核一致拒收'}: ${rejected}`),
    ));
  }
  slot.append(card);
}

export function renderSingleAbduceCard(container, result, lang = 'zh') {
  container.replaceChildren();
  if (!result || typeof result !== 'object') return;
  const isEn = lang === 'en';
  const verdict = result.verdict || {};
  const vBadge = String(verdict.badge || '缺');
  const vKind = String(verdict.kind || 'QueV');
  const tone = vKind === 'DingV' ? 'ok' : (vKind === 'FalseV' || vKind === 'EmptyV') ? 'bad' : 'warn';

  const headingText = isEn
    ? (vKind === 'DingV'
        ? 'Premises discharged — current skeleton settled'
        : vKind === 'FalseV'
          ? 'Situational conflict — premises contradict'
          : vKind === 'StepRetired'
            ? 'Prior witness retired by new event'
            : 'Open premise debts or boundary remaining')
    : (result.verdict_label_zh || (vKind === 'DingV'
        ? '前提齐备，当前骨架可定'
        : vKind === 'FalseV'
          ? '情境冲突，前提相悖'
          : vKind === 'StepRetired'
            ? '旧见证已随新事件收回（退）'
            : '存在未收窄前提或边界（缺）'));

  const card = el('div', { class: `lw-epistemic-band lw-verdict-card is-${tone}`, 'data-panel': 'living-single-abduce' });
  card.append(
    el('div', { class: 'lw-verdict-top' },
      el('div', { class: 'lw-verdict-title-row' },
        el('span', { class: `lw-glyph-seal is-${tone}` }, vBadge),
        el('div', {},
          el('div', { class: 'lw-band-kicker' }, isEn ? 'Situation Abduction · Single Expression' : '问境得理 · 单表达情境反推'),
          el('h3', { class: 'lw-verdict-heading' }, `${vBadge} · ${headingText}`),
        ),
      ),
      el('div', { class: 'lw-badge-stack' },
        el('span', { class: 'lw-pill is-s2' }, isEn ? 'Prose Mapping (Human Check Required / 验⊭)' : '自然语言映射（需人核对 / 验⊭）'),
        el('span', { class: `lw-pill ${result.information_preserved ? 'is-ok' : 'is-warn'}` },
          isEn
            ? `Cross-Clause Premises Preserved: ${result.information_preserved ? 'Yes' : 'No'}`
            : `保留跨句前提：${result.information_preserved ? '是' : '否'}`),
      ),
    ),
  );
  if (verdict.reason) card.append(el('p', { class: 'lw-verdict-summary' }, String(verdict.reason)));

  const grid = el('div', { class: 'lw-detail-grid' });
  const discharged = Array.isArray(result.discharged_witnesses) ? result.discharged_witnesses : [];
  if (discharged.length) {
    grid.append(el('div', { class: 'lw-mini-card is-ok' },
      el('div', { class: 'lw-mini-title' }, isEn ? `Discharged from Prior Context (${discharged.length})` : `已从上文核销的前提（${discharged.length}）`),
      el('div', { class: 'lw-chip-grid' },
        ...discharged.map((d) => el('span', { class: 'lw-chip is-accent' }, `${d.slot} ← ${d.value}`))),
    ));
  }
  const debts = Array.isArray(result.open_debts) ? result.open_debts : [];
  if (debts.length) {
    grid.append(el('div', { class: 'lw-mini-card is-warn' },
      el('div', { class: 'lw-mini-title' }, isEn ? `Missing Premise Debts (${debts.length})` : `尚缺的前提缺口（${debts.length}）`),
      ...debts.map((d) => el('p', { class: 'lw-mini-text' }, `${d.slot}: ${d.prompt || d.kind}`)),
    ));
  }
  const conflicts = Array.isArray(result.conflicts) ? result.conflicts : [];
  if (conflicts.length) {
    grid.append(el('div', { class: 'lw-mini-card is-bad' },
      el('div', { class: 'lw-mini-title' }, isEn ? `Detected Conflicts (${conflicts.length})` : `检测到的情境冲突（${conflicts.length}）`),
      ...conflicts.map((c) => el('p', { class: 'lw-mini-text' }, `${c.entity}: ${c.detail || c.law}`)),
    ));
  }
  const retired = Array.isArray(result.retired_steps) ? result.retired_steps : [];
  if (retired.length) {
    grid.append(el('div', { class: 'lw-mini-card is-warn' },
      el('div', { class: 'lw-mini-title' }, isEn ? `Retired Prior Witnesses (${retired.length})` : `已收回的旧见证「退」（${retired.length}）`),
      ...retired.map((r) => el('p', { class: 'lw-mini-text' }, `${r.entity}.${r.retired_prop} (${r.trigger})`)),
    ));
  }
  const unmapped = Array.isArray(result.unmapped_yet) ? result.unmapped_yet : [];
  if (unmapped.length) {
    grid.append(el('div', { class: 'lw-mini-card is-warn' },
      el('div', { class: 'lw-mini-title' }, isEn ? 'Still Unknown (Retained Honestly, Never Guessed)' : '依然未知（保留不删禁）'),
      el('div', { class: 'lw-chip-grid' }, ...unmapped.map((u) => el('span', { class: 'lw-chip' }, String(u)))),
    ));
  }
  if (grid.childElementCount) card.append(grid);

  const ms = result.mode_split || {};
  const splitRow = el('div', { class: 'lw-4q-grid' },
    el('div', { class: 'lw-4q-card' }, el('div', { class: 'lw-4q-title' }, isEn ? 'Structure (Machine-Checkable)' : '理 · 结构层（可机检）'), el('p', { class: 'lw-4q-body' }, (ms.li_s1 || []).join(' · ') || '∅')),
    el('div', { class: 'lw-4q-card' }, el('div', { class: 'lw-4q-title' }, isEn ? 'Empirical (Test in World)' : '验 · 经验层（需实证）'), el('p', { class: 'lw-4q-body' }, (ms.yan_s2 || []).join(' · ') || '∅')),
    el('div', { class: 'lw-4q-card' }, el('div', { class: 'lw-4q-title' }, isEn ? 'Normative (独⊭ · Laws ≠ Ought)' : '愿 · 价值立向（独⊭ · 律不推愿）'), el('p', { class: 'lw-4q-body' }, (ms.yuan_s3 || []).join(' · ') || '∅')),
    el('div', { class: 'lw-4q-card' }, el('div', { class: 'lw-4q-title' }, isEn ? 'External Gloss (Isolated)' : '读 · 外部俗解（隔离防污）'), el('p', { class: 'lw-4q-body' }, (ms.du_u || []).join(' · ') || '∅')),
  );
  card.append(el('div', { class: 'lw-band-kicker lw-mt' }, isEn
    ? 'Four-Wall Separation (Never Conflate Structure, Observation & Value)'
    : '四壁分流（绝不混淆结构、经验与价值）'), splitRow);
  card.append(el('div', { class: 'lw-firewall-bar' },
    el('span', {}, isEn ? '验 ⊭ Finite checks never certify eternity (NEVER_CERTIFIED_BY_FINITE_LOGS)' : '验 ⊭ 有限校验永不签发永恒安全证书（NEVER_CERTIFIED_BY_FINITE_LOGS）'),
    el('span', {}, isEn ? '独 ⊭ Pure dynamics never entail “ought”' : '独 ⊭（律不推愿） 纯动力学永不推出“应当如何选择”'),
  ));
  container.append(card);
}

export function renderSelfProofTimeline(container, result, lang = 'zh') {
  container.replaceChildren();
  if (!result || typeof result !== 'object') return;
  const isEn = lang === 'en';
  const steps = Array.isArray(result.steps) ? result.steps : [];
  const allPass = result.ok === true && steps.length > 0;
  const fallbackCount = Number.isInteger(result.fallback_count)
    ? result.fallback_count
    : steps.filter((s) => s.fallback || s.status_label === 'FALLBACK PASS').length;
  const nativeWasmCount = Number.isInteger(result.wasm_native_count)
    ? result.wasm_native_count
    : steps.filter((s) => s.ok && !s.fallback && s.status_label !== 'FALLBACK PASS').length;
  const allNativeWasm = allPass && fallbackCount === 0 && nativeWasmCount === steps.length;

  const bannerTitle = allNativeWasm
    ? (isEn
        ? 'Full Local Offline Self-Proof Passed (All Steps Executed in Zero-Import WASM Sandboxes)'
        : '全链本地离线自证通过（全部零外部导入 WASM 沙箱实跑）')
    : allPass
      ? (isEn
          ? `Local Offline Self-Proof Completed: ${nativeWasmCount}/${steps.length} Zero-Import WASM + ${fallbackCount}/${steps.length} Reference Fallback`
          : `本地离线自证完成：${nativeWasmCount}/${steps.length} 步零导入 WASM 沙箱通过 + ${fallbackCount}/${steps.length} 步参考核回退`)
      : (isEn ? 'Self-Proof Completed (Contains Failed or Pending Steps)' : '自证完成（含失败或未就绪项）');
  const bannerPill = allNativeWasm
    ? (isEn
        ? `Total ${result.total_ms ?? 0} ms · ${steps.length}/${steps.length} All-WASM Passed`
        : `总耗时 ${result.total_ms ?? 0} ms · ${steps.length}/${steps.length} 步全 WASM 通过`)
    : (isEn
        ? `Total ${result.total_ms ?? 0} ms · ${nativeWasmCount}/${steps.length} WASM + ${fallbackCount}/${steps.length} Fallback`
        : `总耗时 ${result.total_ms ?? 0} ms · ${nativeWasmCount}/${steps.length} WASM + ${fallbackCount}/${steps.length} 参考回退`);
  const bannerNote = allNativeWasm
    ? (isEn
        ? 'All 5 steps ran locally inside zero-import WebAssembly sandboxes in your browser with zero network calls; per 验 ⊭, passing local self-proof verifies this proof chain right now and never certifies eternal real-world safety.'
        : '全部 5 步计算均在您本机浏览器的零外部导入 WebAssembly 沙箱内完成，零联网、零上传；遵循「验 ⊭」：通过本地自证仅代表当前验证链条无误，永不替现实签发永恒安全证书。')
    : !allPass
      ? (isEn
          ? 'The chain is not verified: a step failed, did not run or returned nothing. See each step.'
          : '本链未核成：有步骤失败、未运行或没有返回结果，详见各步。')
    : (isEn
        ? '4 core steps ran in zero-import WebAssembly sandboxes; Step 2 honestly fell back to the reference evaluator because wen-sitop.wasm is not bundled in this preview (never impersonating full self-hosted WASM); finite checks never certify eternity (验 ⊭).'
        : '其中 4 步核心验证均在您本机零外部导入 WebAssembly 沙箱内实跑完成；步骤 2 因当前预览包尚未放入 wen-sitop.wasm，诚实降级为同源参考核回退（绝不冒充全量自举 WASM）；且遵循「验 ⊭」，有限测试永不替现实签发永恒安全证书。');

  const banner = el('div', {
    class: `lw-selfproof-banner ${allNativeWasm ? 'is-ok' : 'is-warn'}`,
    'data-panel': 'self-proof-result',
    'data-all-native-wasm': String(allNativeWasm),
  },
    el('div', { class: 'lw-band-hdr' },
      el('strong', {}, bannerTitle),
      el('span', { class: `lw-pill ${allNativeWasm ? 'is-ok' : 'is-warn'}` }, bannerPill),
    ),
    el('p', { class: 'lw-band-note' }, bannerNote),
  );
  const list = el('div', { class: 'lw-step-list' });
  for (const st of steps) {
    const cls = st.ok && !st.fallback && st.status_label !== 'FALLBACK PASS' ? 'is-ok' : (st.ok || st.skipped) ? 'is-warn' : 'is-bad';
    const title = isEn ? (st.title_en || st.title) : st.title;
    const detail = isEn ? (st.detail_en || st.detail || '') : (st.detail || '');
    const digest = isEn ? (st.digest_en || st.digest || '') : (st.digest || '');
    const row = el('div', { class: `lw-step-card ${cls}`, 'data-step-id': st.id || '' },
      el('div', { class: 'lw-band-hdr' },
        el('span', { class: 'lw-mini-title' }, `${st.ok ? '✓' : st.skipped ? '○' : '✗'} ${title}`),
        el('span', { class: `lw-pill ${cls}` }, `${st.status_label || (st.ok ? 'PASS' : 'FAIL')} · ${st.ms ?? 0} ms`),
      ),
      el('p', { class: 'lw-mini-text' }, detail),
      digest ? el('div', { class: 'lw-digest' }, digest) : null,
    );
    list.append(row);
  }
  container.append(banner, list);
}

/** The 7-atom text only from a successful run; otherwise a line saying that there is none. */
export function core7DisplayText(reply, isEn = false) {
  if (reply?.ok === true && typeof reply.core7_asm === 'string' && reply.core7_asm !== '') return reply.core7_asm;
  const code = reply?.error ?? 'E-CORE7-UNAVAILABLE';
  return isEn
    ? `Not available: this book was not checked, so there is no 7-atom text or certificate summary. (${code})`
    : `未 · 本卷未得核验结果，没有七字底码或证书摘要可示。（${code}）`;
}

export function renderScriptureChapter(container, chapter, surfaceMode, opts = {}, lang = 'zh') {
  container.replaceChildren();
  const isEn = lang === 'en';
  const box = el('div', { class: 'lw-scripture-reader', 'data-chapter-id': chapter.id });
  box.append(
    el('div', { class: 'lw-band-hdr' },
      el('div', {},
        el('h3', { class: 'lw-verdict-heading' }, isEn ? chapter.title_en : chapter.title_zh),
        el('p', { class: 'lw-band-note' }, (isEn || surfaceMode === 'en') ? chapter.summary_en : chapter.summary_zh),
      ),
      el('div', { class: 'lw-action-row' },
        el('button', { type: 'button', class: 'primary', id: 'lw-verify-chapter-btn' },
          isEn ? 'Verify Live on Both Kernels' : '用两套独立内核当场重验本卷'),
        el('button', { type: 'button', class: 'quiet', id: 'lw-chapter-core7-btn' },
          opts.showCore7
            ? (isEn ? 'Hide Minimal 7-Atom View' : '隐藏七字极简底码')
            : (isEn ? 'Show Minimal 7-Atom View' : '展开七字极简底码')),
      ),
    ),
  );
  const textBody = surfaceMode === 'zh'
    ? chapter.zh_skeleton
    : surfaceMode === 'en'
      ? chapter.en_readable
      : chapter.wen;
  box.append(el('pre', { class: 'lw-scripture-pre', id: 'lw-scripture-text' }, textBody));

  if (opts.showCore7) {
    box.append(
      el('div', { class: 'lw-audit-drawer' },
        el('div', { class: 'lw-mini-title' }, isEn
          ? 'Minimal 7-Atom Kernel Assembly ({Sort, BVar, Const, Pi, Lam, App, Let})'
          : '七字极简底码视图（仅用 7 个基础操作字：体 / 此 / 典 / 凡 / 函 / 施 / 令）'),
        el('pre', { class: 'lw-code-pre' }, opts.core7Text || (isEn
          ? 'Click “Verify Live on Both Kernels” to generate this book’s 7-atom assembly and dual-kernel certificate digest.'
          : '点击「用两套独立内核当场重验本卷」以生成本卷的七字极简底码与双核证明证书摘要。')),
      ),
    );
  }
  if (opts.verifyResult) {
    const vr = opts.verifyResult;
    const ok = Boolean(vr.ok && vr.agree);
    box.append(el('div', { class: `lw-tamper-card ${ok ? 'is-rejected-ok' : 'is-bad'}` },
      el('div', { class: 'lw-band-hdr' },
        el('span', { class: 'lw-mini-title' }, ok
          ? (isEn ? 'Book Verified Live on Both Independent Kernels (Frozen Rust × Self-Hosted Wen)' : '本卷两套独立内核现场验真通过（冻结 Rust 核 × 自举文核）')
          : (isEn ? 'Book Verification Failed' : '本卷验真未通过')),
        el('span', { class: `lw-pill ${ok ? 'is-ok' : 'is-bad'}` },
          `Rust=${vr.rust_verdict?.code ?? '?'} · Wen=${vr.wen_verdict?.code ?? '?'}`),
      ),
      el('div', { class: 'lw-chip-grid' },
        el('span', { class: 'lw-chip' }, ok && vr.goal_origin === 'daoli-goal'
          ? (isEn ? 'Independent goal check: passed' : '独立目标校验：通过')
          : (isEn ? 'Independent goal check: not established' : '独立目标校验：未得结果')),
        el('span', { class: 'lw-chip' }, `${isEn ? 'Certificate size' : '证书体积'}: ${vr.dcert_bytes ?? 0} B`),
        vr.dcert_sha256 ? el('span', { class: 'lw-chip is-accent' }, `SHA-256: ${vr.dcert_sha256.slice(0, 16)}…`) : null,
      ),
    ));
  }

  box.querySelector('#lw-verify-chapter-btn')?.addEventListener('click', () => {
    if (typeof opts.onVerifyChapter === 'function') opts.onVerifyChapter(chapter);
  });
  box.querySelector('#lw-chapter-core7-btn')?.addEventListener('click', () => {
    if (typeof opts.onToggleCore7 === 'function') opts.onToggleCore7(chapter);
  });
  container.append(box);
}

export function renderSeedScreen(container, lang = 'zh', onToggleLang = null) {
  container.replaceChildren();
  const isEn = lang === 'en';
  const seed = LIVING_SEED_DISTILLED[isEn ? 'en' : 'zh'];
  const walls = isEn ? EMPIRICAL_WALLS_EN : EMPIRICAL_WALLS;
  const snippets = getOpenMirrorSnippets(isEn ? 'en' : 'zh');
  const wrap = el('div', { class: 'lw-seed-wrap', 'data-panel': 'living-seed-screen' });

  // Section 1: Distilled Living Seed
  const seedSec = el('section', { class: 'lw-card' });
  const langToggle = el('button', { type: 'button', class: 'quiet', id: 'lw-seed-lang-toggle' },
    isEn ? '切换中文' : 'Switch to English');
  langToggle.addEventListener('click', () => {
    if (typeof onToggleLang === 'function') onToggleLang(isEn ? 'zh' : 'en');
  });
  seedSec.append(
    el('div', { class: 'lw-band-hdr' },
      el('div', {},
        el('div', { class: 'lw-band-kicker' }, isEn ? '1 · Living Seed · Distilled Essay' : '一 · 立言 · 一体之言精粹'),
        el('h2', { class: 'lw-sec-title' }, seed.title),
      ),
      langToggle,
    ),
    el('p', { class: 'lw-lead-p' }, seed.lead),
    el('div', { class: 'lw-4q-grid' },
      ...seed.pillars.map((p) => el('div', { class: 'lw-4q-card' },
        el('div', { class: 'lw-4q-title' }, p.head),
        el('p', { class: 'lw-4q-body' }, p.body),
      )),
    ),
    el('blockquote', { class: 'lw-quote' }, seed.stance),
    el('div', { class: 'lw-verse' }, ...seed.verse.map((line) => el('div', {}, line))),
  );
  wrap.append(seedSec);

  // Section 2: Four Hard Walls (3 Real-Model Empirical + 1 Synthetic) & Honest Defeats
  const wallSec = el('section', { class: 'lw-card' },
    el('div', { class: 'lw-band-kicker' }, isEn
      ? '2 · Empirical Evidence · Four Hard Walls (3 Real-Model Empirical + 1 Synthetic Simulation) & All Defeats'
      : '二 · 实证 · 四堵硬墙（三项真机实测 + 一项合成模拟）与全部公开败绩'),
    el('h2', { class: 'lw-sec-title' }, isEn
      ? 'A theory that never collides with reality is just another closed loop'
      : '不经真实碰撞的理论，本身就是封闭闭环'),
    el('p', { class: 'lw-band-note' }, isEn
      ? 'Every pre-registered DEFEATED verdict and honest blind spot stays verbatim in plain sight — never tuned away or hidden in an appendix.'
      : '全部预注册 DEFEATED 败绩与诚实边界原样留存，不事后调参、不藏进附录。'),
    el('div', { class: 'lw-walls-grid' },
      ...walls.map((w) => el('div', { class: `lw-wall-card is-${w.tone}` },
        el('div', { class: 'lw-band-hdr' },
          el('span', { class: 'lw-band-kicker' }, w.wall),
          el('span', { class: `lw-pill is-${w.tone}` }, w.status),
        ),
        el('h3', { class: 'lw-mini-heading' }, w.title),
        el('ul', { class: 'lw-wall-list' }, ...w.highlights.map((h) => el('li', {}, h))),
      )),
    ),
  );
  wrap.append(wallSec);

  // Section 3: 5-Second Open Mirror MCP Setup
  const mcpSec = el('section', { class: 'lw-card' },
    el('div', { class: 'lw-band-kicker' }, isEn ? '3 · Open Mirror · 5-Second Daily Setup' : '三 · 敞镜 · 5 秒接入日常人机协作'),
    el('h2', { class: 'lw-sec-title' }, isEn
      ? 'Bring shared rationality and anti-atrophy mirroring into daily chats and tool calls'
      : '把共同理性与反退化护镜放进每天的对话与工具调用'),
    el('p', { class: 'lw-band-note' }, isEn
      ? 'Pure Python stdlib, zero external dependencies, zero network calls, quiet 1-line clear mode by default — governed by a 7-day usability stop-loss (>= 70% kept on, <= 50% verbose).'
      : '纯 Python 标准库零依赖、零外联、默认安静一行「澄明模式」；设七日可用性止损判据（留存 >= 70%、啰嗦率 <= 50%，不达标即自动触发停用重设）。'),
  );
  const snipGrid = el('div', { class: 'lw-detail-grid' });
  const copyIdle = isEn ? 'Copy' : '一键复制';
  const copyDone = isEn ? 'Copied' : '已复制';
  const copyManual = isEn ? 'Copy manually' : '请手动复制';
  for (const sn of snippets) {
    const copyBtn = el('button', { type: 'button', class: 'quiet', 'data-copy-snippet': sn.id }, copyIdle);
    copyBtn.addEventListener('click', async () => {
      try {
        if (navigator?.clipboard?.writeText) await navigator.clipboard.writeText(sn.code);
        copyBtn.textContent = copyDone;
        setTimeout(() => { copyBtn.textContent = copyIdle; }, 1600);
      } catch {
        copyBtn.textContent = copyManual;
      }
    });
    snipGrid.append(el('div', { class: 'lw-mini-card' },
      el('div', { class: 'lw-band-hdr' },
        el('div', { class: 'lw-mini-title' }, sn.title),
        copyBtn,
      ),
      el('pre', { class: 'lw-code-pre' }, sn.code),
    ));
  }
  mcpSec.append(snipGrid);
  wrap.append(mcpSec);
  container.append(wrap);
}

export function initLivingWorkbench({ runWorker, onToggleAuditMode, getAuditMode }) {
  const livingShell = document.querySelector('#living-workbench');
  const auditShell = document.querySelector('#audit-workbench-shell');
  const modeToggleBtn = document.querySelector('#mode-toggle-audit');
  const langToggleBtn = document.querySelector('#lw-lang-toggle');
  if (!livingShell) return null;

  let currentLang = resolveInitialLang(
    typeof window !== 'undefined' ? window.location?.search : '',
    typeof window !== 'undefined' ? window.localStorage : null,
  );
  let activeScreen = 'screen-mirror';
  let screen1Mode = 'compare'; // 'compare' | 'single'
  let comparePresets = [...FALLBACK_COMPARE_PRESETS];
  let parentLaws = [...FALLBACK_PARENT_LAWS];
  let currentPreset = comparePresets[0];
  let initialDraft = null;
  let reviewedDraft = null;
  let previousComparison = null;
  let submittedDraft = null;
  let comparisonRevision = 0;
  let draftState = 'edited';
  let interacted = false;
  let currentChapter = MOTHER_SCRIPTURE_CHAPTERS[0];
  let scriptureSurface = currentLang === 'en' ? 'en' : 'wen';
  let scriptureShowCore7 = false;
  let scriptureCore7Text = '';
  let scriptureVerifyResult = null;
  let lastCompareResult = null;
  let lastSingleResult = null;
  let lastSelfProofResult = null;
  let lastScreen2TamperResult = null;
  let auditVisible = false;

  // Hydrate golden vectors and parent laws from dist/ if present (non-blocking)
  Promise.all([
    fetch('./dist/wenli_sitop_golden_v1.json').then((r) => (r.ok ? r.json() : null)).catch(() => null),
    fetch('./dist/parent_laws_v1.json').then((r) => (r.ok ? r.json() : null)).catch(() => null),
  ]).then(([golden, laws]) => {
    const rawList = Array.isArray(golden?.vectors)
      ? golden.vectors.filter((v) => v.category === 'curated_compare' || v.id === 'GV09_vacuity_bot_iso_bot_trap')
      : (Array.isArray(golden?.pairs) ? golden.pairs : []);
    if (rawList.length) {
      comparePresets = rawList;
      if (!interacted) {
        loadComparePreset(comparePresets[0]);
      } else {
        // A late fetch must never replace a reader's active draft.
        if (!comparePresets.some((p) => p.id === currentPreset.id)) comparePresets.unshift(currentPreset);
        renderComparePresets();
      }
    }
    if (laws && Array.isArray(laws.laws) && laws.laws.length) {
      parentLaws = laws.laws;
      renderParentLawStrip();
    }
  });

  function setAuditVisibility(showAudit) {
    auditVisible = Boolean(showAudit);
    const dict = UI_I18N[currentLang] || UI_I18N.zh;
    if (livingShell) livingShell.hidden = auditVisible;
    if (auditShell) auditShell.hidden = !auditVisible;
    if (modeToggleBtn) {
      modeToggleBtn.setAttribute('aria-pressed', String(auditVisible));
      modeToggleBtn.textContent = auditVisible ? dict.audit_exit : dict.audit_enter;
    }
    if (typeof onToggleAuditMode === 'function') onToggleAuditMode(auditVisible);
  }

  modeToggleBtn?.addEventListener('click', () => {
    const isAudit = typeof getAuditMode === 'function' ? getAuditMode() : !auditShell.hidden;
    setAuditVisibility(!isAudit);
  });

  // Top 3-Screen Navigation
  const screenBtns = [...document.querySelectorAll('[data-living-screen]')];
  const screenPanels = ['screen-mirror', 'screen-scripture', 'screen-seed'];
  function selectScreen(screenId) {
    activeScreen = screenId;
    if (auditShell && !auditShell.hidden) setAuditVisibility(false);
    for (const btn of screenBtns) {
      const sel = btn.dataset.livingScreen === screenId;
      btn.setAttribute('aria-selected', String(sel));
    }
    for (const pid of screenPanels) {
      const panel = document.querySelector(`#${pid}`);
      if (panel) panel.hidden = pid !== screenId;
    }
  }
  for (const btn of screenBtns) {
    btn.addEventListener('click', () => selectScreen(btn.dataset.livingScreen));
  }

  // Screen 1 Mode Switcher
  const modeCompareBtn = document.querySelector('#lw-mode-compare');
  const modeSingleBtn = document.querySelector('#lw-mode-single');
  const comparePane = document.querySelector('#lw-compare-pane');
  const singlePane = document.querySelector('#lw-single-pane');
  function selectScreen1Mode(mode) {
    screen1Mode = mode;
    if (comparePane) comparePane.hidden = mode !== 'compare';
    if (singlePane) singlePane.hidden = mode !== 'single';
    modeCompareBtn?.setAttribute('aria-pressed', String(mode === 'compare'));
    modeSingleBtn?.setAttribute('aria-pressed', String(mode === 'single'));
  }
  modeCompareBtn?.addEventListener('click', () => selectScreen1Mode('compare'));
  modeSingleBtn?.addEventListener('click', () => selectScreen1Mode('single'));

  // Screen 1 Elements
  const presetStrip = document.querySelector('#lw-compare-presets');
  const presetExtraStrip = document.querySelector('#lw-compare-presets-extra');
  const lawStrip = document.querySelector('#lw-parent-laws');
  const lawsDrawer = document.querySelector('#lw-parent-laws-drawer');
  const jumpTamperBtn = document.querySelector('#lw-jump-tamper-proof');
  const leftProseEl = document.querySelector('#lw-left-prose');
  const rightProseEl = document.querySelector('#lw-right-prose');
  const leftSketchEl = document.querySelector('#lw-left-sketch');
  const rightSketchEl = document.querySelector('#lw-right-sketch');
  const toggleBar = document.querySelector('#lw-hidden-toggles');
  const originToggleEl = document.querySelector('#lw-origin-l1');
  const compareRunBtn = document.querySelector('#lw-run-compare');
  const compareOutEl = document.querySelector('#lw-compare-result');
  let showExtraPresets = false;
  let showLawsDrawer = false;

  jumpTamperBtn?.addEventListener('click', () => {
    selectScreen('screen-scripture');
    runLiveSelfProof();
  });

  function renderParentLawStrip() {
    if (!lawStrip) return;
    const isEn = currentLang === 'en';
    lawStrip.replaceChildren();
    const toggleBtn = el('button', {
      type: 'button',
      class: 'quiet lw-laws-toggle',
      id: 'lw-laws-toggle',
      'aria-expanded': String(showLawsDrawer),
    }, showLawsDrawer
      ? (isEn ? 'Hide 6 Proven Parent Laws' : '收起六条已证母律')
      : (isEn ? 'View 6 Proven Parent Laws (Blindness · Reserve Drain …)' : '查看六条已证母律（只看摘要致盲 · 净耗掏空 …）'));
    toggleBtn.addEventListener('click', () => {
      showLawsDrawer = !showLawsDrawer;
      if (lawsDrawer) lawsDrawer.hidden = !showLawsDrawer;
      renderParentLawStrip();
    });
    lawStrip.append(toggleBtn);
    if (lawsDrawer) {
      lawsDrawer.replaceChildren();
      const grid = el('div', { class: 'lw-laws-grid' });
      for (const law of parentLaws) {
        const shortLabel = law.short_zh || String(law.name_zh || law.id).split('·')[0].trim();
        const title = isEn ? (law.name_en || shortLabel) : `${shortLabel} · ${law.name_en || ''}`;
        const summary = isEn
          ? (law.summary_en || law.summary_zh || '')
          : (law.summary_zh || law.summary_en || '');
        grid.append(el('div', { class: 'lw-mini-card' },
          el('div', { class: 'lw-mini-title' }, title),
          el('p', { class: 'lw-mini-text' }, summary),
        ));
      }
      lawsDrawer.append(grid);
      lawsDrawer.hidden = !showLawsDrawer;
    }
  }

  function renderHiddenToggles() {
    if (!toggleBar) return;
    const isEn = currentLang === 'en';
    toggleBar.replaceChildren();
    const toggles = (currentPreset?.toggles || []).filter((tg) => {
      const field = fields[`${tg.target}_sketch`];
      return field && matchingToggle(currentPreset, tg.target, field.value);
    });
    if (!toggles.length) {
      toggleBar.hidden = true;
      return;
    }
    toggleBar.hidden = false;
    toggleBar.append(el('span', { class: 'lw-toggle-kicker' }, isEn
      ? 'Change an example assumption' : '改动样例条件'));
    for (const tg of toggles) {
      const key = `${tg.target}_sketch`;
      const field = fields[key];
      const actual = matchingToggle(currentPreset, tg.target, field.value);
      const curVal = Object.keys(actual).length ? actual[tg.key] : tg.default_value;
      const group = el('div', { class: 'lw-toggle-group', 'data-toggle-key': tg.key },
        el('span', { class: 'lw-toggle-label' }, isEn ? (tg.label_en || tg.label_zh) : tg.label_zh),
      );
      for (const val of tg.values) {
        const isActive = curVal === val;
        const displayVal = isEn
          ? val
          : (val === 'true' ? '然 (true)' : val === 'false' ? '否 (false)' : val);
        const btn = el('button', {
          type: 'button',
          class: `lw-toggle-chip ${isActive ? 'is-active' : ''}`,
          'aria-pressed': String(isActive),
          'data-toggle-val': val,
        }, displayVal);
        btn.addEventListener('click', () => {
          const changed = applyToggleToSketch(currentPreset[key], tg, val);
          if (changed === field.value) return;
          field.value = changed;
          edited();
          executeCompare();
        });
        group.append(btn);
      }
      toggleBar.append(group);
    }
  }

  const fields = {
    left_prose: leftProseEl, right_prose: rightProseEl,
    left_sketch: leftSketchEl, right_sketch: rightSketchEl,
  };

  function readDraft() {
    const values = Object.fromEntries(Object.entries(fields).map(([key, node]) => [key, node?.value || '']));
    return comparisonDraft({ ...values, preset_id: currentPreset?.id });
  }

  function loadComparePreset(preset) {
    currentPreset = preset;
    initialDraft = presetDraft(preset, currentLang);
    for (const [key, node] of Object.entries(fields)) {
      if (node) node.value = initialDraft[key];
    }
    previousComparison = null;
    submittedDraft = null;
    resetReview();
    renderComparePresets();
    renderHiddenToggles();
    executeCompare();
  }

  function renderComparePresets() {
    if (!presetStrip) return;
    const isEn = currentLang === 'en';
    presetStrip.replaceChildren();
    if (presetExtraStrip) presetExtraStrip.replaceChildren();
    const primaryList = comparePresets.slice(0, 4);
    const extraList = comparePresets.slice(4);
    const titleMap = isEn ? PLAIN_PRESET_TITLES_EN : PLAIN_PRESET_TITLES;
    const makeBtn = (p) => {
      const isSel = currentPreset && currentPreset.id === p.id;
      const label = titleMap[p.id] || (isEn ? (p.title_en || p.title_zh || p.id) : (p.title_zh || p.id));
      const btn = el('button', {
        type: 'button',
        class: `lw-preset-btn ${isSel ? 'is-selected' : ''}`,
        'data-preset-id': p.id,
      }, label);
      btn.addEventListener('click', () => {
        interacted = true;
        loadComparePreset(p);
      });
      return btn;
    };
    for (const p of primaryList) presetStrip.append(makeBtn(p));
    if (extraList.length && presetExtraStrip) {
      const moreBtn = el('button', {
        type: 'button',
        class: 'quiet lw-preset-more',
        id: 'lw-more-presets-toggle',
        'aria-expanded': String(showExtraPresets),
      }, showExtraPresets
        ? (isEn ? 'Hide Extra Scenarios' : '收起更多样例')
        : (isEn ? `More Scenarios (+${extraList.length})` : `更多场景（+${extraList.length}）`));
      moreBtn.addEventListener('click', () => {
        showExtraPresets = !showExtraPresets;
        presetExtraStrip.hidden = !showExtraPresets;
        renderComparePresets();
      });
      presetStrip.append(moreBtn);
      for (const p of extraList) presetExtraStrip.append(makeBtn(p));
      presetExtraStrip.hidden = !showExtraPresets;
    }
  }

  function mountCompareVerdict(res) {
    if (!compareOutEl || !res) return;
    const revision = comparisonRevision;
    renderCompareVerdict(compareOutEl, res, {
      onOpenAudit(drawer, r) {
        const signed = hasComparisonSeal(r);
        renderAuditDrawerContents(drawer, {
          ...(signed ? {
            dcert_sha256: r.dcert_sha256, dcert_bytes: r.dcert_bytes, dual_kernel_agree: true,
            core7_asm: r.core7_asm, core7_origin: r.core7_origin,
          } : {}),
          trace_json: {
            schema: r.schema, input: r.input_snapshot, reviewed: r.reviewed,
            graphs: r.graphs, verdict: r.verdict, open_subcode: r.open_subcode,
            sketch_origin: r.sketch_origin, trust_badge: r.trust_badge,
            bijection: r.bijection_raw, positive_witness: r.positive_witness,
            counterexample_witness: r.counterexample_witness, horizon_delta: r.horizon_delta,
            matched_laws: r.matched_laws, dropped_terms: r.dropped_terms,
            s1_obligation_spec: r.s1_obligation_spec,
            proof: signed ? { origin: r.proof.origin, canonical_s1_wen: r.proof.canonical_s1_wen, dcert_sha256: r.dcert_sha256 } : null,
          },
        }, currentLang);
      },
      async onRunTamper(slot, r) {
        if (revision !== comparisonRevision || !hasComparisonSeal(r)) return;
        slot.replaceChildren(el('p', { class: 'lw-band-note' }, currentLang === 'en'
          ? 'Replaying the mapping, then changing one bit…' : '正在重验本次映射，再翻转证书中的一位…'));
        let reply;
        try {
          reply = await runWorker({ tab: 'sitop_tamper', input: { compare_result: r } });
        } catch (err) {
          reply = { rejected: false, code: 'E-REPLAY', detail: String(err?.message || err) };
        }
        if (revision === comparisonRevision) renderTamperResultCard(slot, reply, currentLang);
      },
    }, currentLang);
  }

  function resetReview() {
    reviewedDraft = null;
    if (originToggleEl) originToggleEl.checked = false;
  }

  function draftStatus(draft) {
    if (missingComparisonFields(draft).length) return 'incomplete';
    if (reviewedDraft) return null;
    const proseChanged = (old) => old && ['left', 'right'].some((side) =>
      draft[`${side}_sketch`] === old[`${side}_sketch`] && draft[`${side}_prose`] !== old[`${side}_prose`]);
    if (proseChanged(initialDraft) || (JSON.stringify(draft) !== JSON.stringify(initialDraft)
        && proseChanged(submittedDraft))) return 'review';
    return null;
  }

  function showDraft(state) {
    if (!compareOutEl) return;
    const draft = readDraft();
    const status = state || draftStatus(draft) || 'edited';
    draftState = status;
    const isEn = currentLang === 'en';
    renderComparisonStatus(compareOutEl, { status, input_snapshot: draft }, isEn);
    // Keep a reviewed version available for inspection, outside the current judgment.
    if (status === 'review' && previousComparison) {
      const earlier = previousComparison.input_snapshot;
      const history = el('details', { class: 'lw-mini-card', 'data-previous-comparison': 'true' },
        el('summary', {}, isEn ? 'Previous inputs · applies only to that version' : '查看上次输入 · 只适用于旧版'),
        el('pre', { class: 'lw-code-pre' }, [earlier.left_prose, earlier.left_sketch, earlier.right_prose, earlier.right_sketch].join('\n')));
      if (hasComparisonSeal(previousComparison)) {
        history.append(el('p', { class: 'lw-band-note' }, isEn
          ? `Previous mapping only · certificate ${previousComparison.dcert_sha256}`
          : `只对应旧版映射的证书 ${previousComparison.dcert_sha256}`));
      }
      compareOutEl.append(history);
    }
  }

  function edited() {
    interacted = true;
    ++comparisonRevision;
    lastCompareResult = null;
    resetReview();
    renderHiddenToggles();
    showDraft();
  }

  async function executeCompare() {
    if (!compareOutEl) return;
    const revision = ++comparisonRevision;
    const draft = readDraft();
    const snapshot = JSON.stringify(draft);
    if (JSON.stringify(reviewedDraft) !== snapshot || !originToggleEl?.checked) resetReview();
    lastCompareResult = null;
    const status = draftStatus(draft);
    if (status) {
      showDraft(status);
      return;
    }
    submittedDraft = draft;
    showDraft('pending');
    const payload = {
      ...draft, reviewed_input: reviewedDraft,
      sketch_origin: reviewedDraft ? 'L1_NATIVE_WEN' : 'S2_UNTRUSTED_SKETCH',
    };
    let res;
    try {
      res = await runWorker({ tab: 'sitop_compare', input: payload });
    } catch {
      res = { status: 'unavailable', input_snapshot: draft };
    }
    if (revision !== comparisonRevision || snapshot !== JSON.stringify(readDraft())) return;
    if (JSON.stringify(res?.input_snapshot) !== snapshot || (res.status === 'compared' && res.reviewed !== !!reviewedDraft)) {
      showDraft('invalid');
      return;
    }
    if (res.status !== 'compared') {
      showDraft(res.status);
      return;
    }
    if (res.reviewed || !previousComparison?.reviewed) previousComparison = res;
    lastCompareResult = res;
    mountCompareVerdict(res);
  }

  for (const field of Object.values(fields)) field?.addEventListener('input', edited);
  compareRunBtn?.addEventListener('click', () => {
    interacted = true;
    executeCompare();
  });
  originToggleEl?.addEventListener('change', () => {
    interacted = true;
    const draft = readDraft();
    reviewedDraft = originToggleEl.checked && !missingComparisonFields(draft).length ? draft : null;
    executeCompare();
  });

  // Screen 1 Single-Expression Mode
  const singlePresetSel = document.querySelector('#lw-single-preset');
  const singleTextEl = document.querySelector('#lw-single-text');
  const singleCtxEl = document.querySelector('#lw-single-context');
  const singleRunBtn = document.querySelector('#lw-run-single');
  const singleOutEl = document.querySelector('#lw-single-result');

  function renderSinglePresetOptions() {
    if (!singlePresetSel) return;
    const prevIdx = Math.max(0, singlePresetSel.selectedIndex);
    const isEn = currentLang === 'en';
    singlePresetSel.replaceChildren();
    FALLBACK_SINGLE_PRESETS.forEach((sp, i) => {
      singlePresetSel.append(el('option', { value: String(i) }, isEn ? (sp.label_en || sp.label) : sp.label));
    });
    singlePresetSel.selectedIndex = Math.min(prevIdx, FALLBACK_SINGLE_PRESETS.length - 1);
  }

  if (singlePresetSel) {
    renderSinglePresetOptions();
    singlePresetSel.addEventListener('change', () => {
      const idx = Number(singlePresetSel.value);
      const hit = FALLBACK_SINGLE_PRESETS[idx];
      if (!hit) return;
      if (singleTextEl) singleTextEl.value = hit.text;
      if (singleCtxEl) singleCtxEl.value = hit.context;
      executeSingle();
    });
    if (singleTextEl) singleTextEl.value = FALLBACK_SINGLE_PRESETS[0].text;
    if (singleCtxEl) singleCtxEl.value = FALLBACK_SINGLE_PRESETS[0].context;
  }

  async function executeSingle() {
    if (!singleOutEl) return;
    singleOutEl.replaceChildren(el('p', { class: 'lw-band-note' }, currentLang === 'en'
      ? 'Abducing hidden premises locally…'
      : '正在本地反推隐含前提…'));
    try {
      const res = await runWorker({
        tab: 'abduce',
        input: singleTextEl?.value || '',
        context: singleCtxEl?.value || '',
      });
      lastSingleResult = res;
      renderSingleAbduceCard(singleOutEl, res, currentLang);
    } catch (err) {
      singleOutEl.replaceChildren(el('p', { class: 'lw-band-note' }, `${currentLang === 'en' ? 'Abduction failed: ' : '反推失败：'}${err?.message || err}`));
    }
  }
  singleRunBtn?.addEventListener('click', executeSingle);

  // Screen 2: Self-Proof & Readable Core Scripture
  const selfProofBtn = document.querySelector('#lw-run-selfproof');
  const screen2TamperBtn = document.querySelector('#lw-screen2-tamper-btn');
  const screen2TamperSlot = document.querySelector('#lw-screen2-tamper-slot');
  const selfProofOut = document.querySelector('#lw-selfproof-output');
  const chapterListEl = document.querySelector('#lw-chapter-tabs');
  const surfaceBtns = [...document.querySelectorAll('[data-scripture-surface]')];
  const scriptureHost = document.querySelector('#lw-scripture-host');

  screen2TamperBtn?.addEventListener('click', async () => {
    if (!screen2TamperSlot) return;
    screen2TamperSlot.hidden = false;
    screen2TamperSlot.replaceChildren(el('p', { class: 'lw-band-note' }, currentLang === 'en'
      ? 'Flipping 1 bit in the live certificate and replaying on both Frozen Rust and Self-Hosted Wen kernels…'
      : '正在亲手翻转现场证书中的 1 个比特并送交冻结 Rust 核与自举文核复算…'));
    try {
      const tRes = await runWorker({ tab: 'sitop_tamper', input: { scripture: true } });
      lastScreen2TamperResult = tRes;
      renderTamperResultCard(screen2TamperSlot, tRes, currentLang);
    } catch (err) {
      const errRes = { rejected: false, code: 'E-REPLAY', detail: String(err?.message || err) };
      lastScreen2TamperResult = errRes;
      renderTamperResultCard(screen2TamperSlot, errRes, currentLang);
    }
  });

  async function runLiveSelfProof() {
    if (!selfProofOut || !selfProofBtn) return;
    selfProofBtn.disabled = true;
    selfProofOut.replaceChildren(el('p', { class: 'lw-band-note' }, currentLang === 'en'
      ? 'Running all 5 offline self-proof steps inside zero-import WebAssembly sandboxes…'
      : '正在浏览器沙箱内依次运行 5 步全链离线自证（自编译不动点 · 情境算子核 · 两套独立内核 · 层间不自封元证 · 1 比特篡改试毒）…'));
    try {
      const res = await runWorker({
        tab: 'self_proof_chain',
        input: {
          modal_source: MOTHER_SCRIPTURE_CHAPTERS[0].wen,
          wall4_diagonal_source: MOTHER_SCRIPTURE_CHAPTERS[2].wen,
        },
      });
      lastSelfProofResult = res;
      renderSelfProofTimeline(selfProofOut, res, currentLang);
    } catch (err) {
      selfProofOut.replaceChildren(el('p', { class: 'lw-band-note' }, `${currentLang === 'en' ? 'Self-proof error: ' : '自证过程出错：'}${err?.message || err}`));
    } finally {
      selfProofBtn.disabled = false;
    }
  }
  selfProofBtn?.addEventListener('click', runLiveSelfProof);

  function renderScriptureView() {
    if (!scriptureHost) return;
    const isEn = currentLang === 'en';
    for (const btn of surfaceBtns) {
      btn.setAttribute('aria-pressed', String(btn.dataset.scriptureSurface === scriptureSurface));
    }
    if (chapterListEl) {
      chapterListEl.replaceChildren();
      for (const ch of MOTHER_SCRIPTURE_CHAPTERS) {
        const isSel = ch.id === currentChapter.id;
        const b = el('button', {
          type: 'button',
          class: `lw-preset-btn ${isSel ? 'is-selected' : ''}`,
          'data-chapter-btn': ch.id,
        }, isEn ? ch.title_en : ch.title_zh);
        b.addEventListener('click', () => {
          currentChapter = ch;
          scriptureVerifyResult = null;
          scriptureCore7Text = '';
          renderScriptureView();
        });
        chapterListEl.append(b);
      }
    }
    renderScriptureChapter(scriptureHost, currentChapter, scriptureSurface, {
      showCore7: scriptureShowCore7,
      core7Text: scriptureCore7Text,
      verifyResult: scriptureVerifyResult,
      onVerifyChapter: async (ch) => {
        scriptureVerifyResult = await runWorker({ tab: 'elab', input: ch.wen });
        try {
          const c7 = await runWorker({ tab: 'core7_print', input: { source: ch.wen } });
          scriptureCore7Text = core7DisplayText(c7, isEn);
        } catch {
          scriptureCore7Text = core7DisplayText(null, isEn);
        }
        renderScriptureView();
      },
      onToggleCore7: async (ch) => {
        scriptureShowCore7 = !scriptureShowCore7;
        if (scriptureShowCore7 && !scriptureCore7Text) {
          try {
            const c7 = await runWorker({ tab: 'core7_print', input: { source: ch.wen } });
            scriptureCore7Text = core7DisplayText(c7, isEn);
          } catch {
            scriptureCore7Text = isEn
              ? '(Click “Verify Live on Both Kernels” to generate this book’s 7-atom assembly and dual-kernel certificate digest.)'
              : '（待加载七字极简底码导出算子，可点击「用两套独立内核当场重验本卷」查看双核证明证书）';
          }
        }
        renderScriptureView();
      },
    }, currentLang);
  }
  for (const btn of surfaceBtns) {
    btn.addEventListener('click', () => {
      scriptureSurface = btn.dataset.scriptureSurface;
      renderScriptureView();
    });
  }

  // Screen 3: Distilled Living Seed + Empirical Walls + Open Mirror MCP
  const seedHost = document.querySelector('#lw-seed-host');
  function renderSeedView() {
    if (!seedHost) return;
    renderSeedScreen(seedHost, currentLang, (nextLang) => {
      applyLanguage(nextLang, { persist: true });
    });
  }

  // Corner Pure-Local Feedback Card (Zero Telemetry, Open Mirror feedback.jsonl Schema)
  const fbToggle = document.querySelector('#lw-feedback-toggle');
  const fbPanel = document.querySelector('#lw-feedback-panel');
  const fbClose = document.querySelector('#lw-feedback-close');
  const fbComp = document.querySelector('#lw-fb-comprehension');
  const fbFriction = document.querySelector('#lw-fb-friction');
  const fbUnmapped = document.querySelector('#lw-fb-unmapped');
  const fbNoise = document.querySelector('#lw-fb-noise');
  const fbPreview = document.querySelector('#lw-fb-preview');
  const fbCopyBtn = document.querySelector('#lw-fb-copy');
  const fbExportBtn = document.querySelector('#lw-fb-export');
  const fbStatus = document.querySelector('#lw-fb-status');

  function currentFeedbackLine() {
    const entry = buildFeedbackEntry({
      comprehension60s: fbComp?.value || 'clear',
      frictionWord: fbFriction?.value || '',
      unmappedEdge: fbUnmapped?.value || '',
      noiseLevel: fbNoise?.value || 'calm',
      screen: activeScreen,
      lang: currentLang,
      openLocusCount: lastCompareResult?.verdict === 'OPEN_LOCUS' ? 1 : 0,
      obstructedCount: lastCompareResult?.verdict === 'FIBER_SPLIT_HOMONYM' ? 1 : 0,
    });
    return JSON.stringify(entry);
  }
  function refreshFeedbackPreview() {
    if (fbPreview) fbPreview.textContent = currentFeedbackLine();
  }
  fbToggle?.addEventListener('click', () => {
    if (!fbPanel) return;
    const open = fbPanel.hidden;
    fbPanel.hidden = !open;
    fbToggle.setAttribute('aria-expanded', String(open));
    if (open) refreshFeedbackPreview();
  });
  fbClose?.addEventListener('click', () => {
    if (fbPanel) fbPanel.hidden = true;
    fbToggle?.setAttribute('aria-expanded', 'false');
  });
  for (const inp of [fbComp, fbFriction, fbUnmapped, fbNoise]) {
    inp?.addEventListener('input', refreshFeedbackPreview);
    inp?.addEventListener('change', refreshFeedbackPreview);
  }
  fbCopyBtn?.addEventListener('click', async () => {
    const line = currentFeedbackLine();
    const isEn = currentLang === 'en';
    try {
      if (navigator?.clipboard?.writeText) await navigator.clipboard.writeText(line);
      if (fbStatus) fbStatus.textContent = isEn ? 'Copied 1 feedback.jsonl line (strictly local, zero upload)' : '已复制一行 feedback.jsonl（纯本地，零上传）';
    } catch {
      if (fbStatus) fbStatus.textContent = isEn ? 'Copy manually from the preview box below' : '请从下方预览框手动复制';
    }
  });
  fbExportBtn?.addEventListener('click', () => {
    const line = `${currentFeedbackLine()}\n`;
    const url = URL.createObjectURL(new Blob([line], { type: 'application/x-ndjson' }));
    const a = document.createElement('a');
    a.href = url;
    a.download = 'feedback.jsonl';
    a.click();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
    if (fbStatus) fbStatus.textContent = currentLang === 'en' ? 'Exported local feedback.jsonl (zero telemetry)' : '已导出本地 feedback.jsonl（零遥测）';
  });

  // Global EN/ZH Language Switcher across all 3 screens, Feedback Card & Audit Workbench toggle
  function applyLanguage(nextLang, { persist = false, syncSurface = true } = {}) {
    currentLang = nextLang === 'en' ? 'en' : 'zh';
    const dict = UI_I18N[currentLang] || UI_I18N.zh;
    if (persist) {
      try { window?.localStorage?.setItem(LANG_STORAGE_KEY, currentLang); } catch {}
    }
    if (typeof document !== 'undefined') {
      if (document.documentElement) document.documentElement.lang = currentLang === 'en' ? 'en' : 'zh-Hans';
      document.title = dict.page_title;
      for (const node of document.querySelectorAll('[data-i18n]')) {
        const key = node.getAttribute('data-i18n');
        if (key && key in dict) node.textContent = dict[key];
      }
      for (const node of document.querySelectorAll('[data-i18n-placeholder]')) {
        const key = node.getAttribute('data-i18n-placeholder');
        if (key && key in dict) node.setAttribute('placeholder', dict[key]);
      }
      for (const node of document.querySelectorAll('[data-i18n-aria]')) {
        const key = node.getAttribute('data-i18n-aria');
        if (key && key in dict) node.setAttribute('aria-label', dict[key]);
      }
    }
    if (langToggleBtn) {
      langToggleBtn.textContent = dict.lang_toggle_text;
      langToggleBtn.setAttribute('aria-label', dict.lang_toggle_aria);
    }
    if (modeToggleBtn) {
      modeToggleBtn.textContent = auditVisible ? dict.audit_exit : dict.audit_enter;
    }
    if (syncSurface) {
      scriptureSurface = currentLang === 'en' ? 'en' : 'wen';
    }
    // Translating the interface must not rewrite edits or reuse a confirmation.
    if (initialDraft && !interacted) loadComparePreset(currentPreset);
    renderParentLawStrip();
    renderComparePresets();
    renderHiddenToggles();
    renderSinglePresetOptions();
    if (lastCompareResult) mountCompareVerdict(lastCompareResult);
    else if (initialDraft) showDraft(draftState);
    if (lastSingleResult && singleOutEl) renderSingleAbduceCard(singleOutEl, lastSingleResult, currentLang);
    if (lastSelfProofResult && selfProofOut) renderSelfProofTimeline(selfProofOut, lastSelfProofResult, currentLang);
    if (lastScreen2TamperResult && screen2TamperSlot && !screen2TamperSlot.hidden) {
      renderTamperResultCard(screen2TamperSlot, lastScreen2TamperResult, currentLang);
    }
    renderScriptureView();
    renderSeedView();
    refreshFeedbackPreview();
  }

  langToggleBtn?.addEventListener('click', () => {
    applyLanguage(currentLang === 'en' ? 'zh' : 'en', { persist: true, syncSurface: true });
  });

  // Initial mount: apply resolved language (?lang=en|zh > localStorage > zh), pre-load Screen 1
  selectScreen('screen-mirror');
  selectScreen1Mode('compare');
  setAuditVisibility(false);
  applyLanguage(currentLang, { persist: false, syncSurface: true });
  loadComparePreset(currentPreset);

  return {
    selectScreen,
    selectScreen1Mode,
    setAuditVisibility,
    applyLanguage,
    getLanguage: () => currentLang,
    executeCompare,
    executeSingle,
    runLiveSelfProof,
    currentFeedbackLine,
  };
}
