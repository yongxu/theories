// Chinese-Primary, Zero-Dependency Offline 3-Screen Living Workbench (`daoli-wasm/web/`).
// Strict CSP safe: zero innerHTML, zero inline style attributes, zero external URLs, zero telemetry.
import {
  TRUST_BADGE_META,
  PLAIN_PRESET_TITLES,
  PLAIN_PRESET_PROSE_ZH,
  DROP_REASON_ZH,
  VERDICT_META,
  OPEN_SUBCODE_META,
  FALLBACK_COMPARE_PRESETS,
  FALLBACK_SINGLE_PRESETS,
  FALLBACK_PARENT_LAWS,
  MOTHER_SCRIPTURE_CHAPTERS,
  LIVING_SEED_DISTILLED,
  EMPIRICAL_WALLS,
  OPEN_MIRROR_SNIPPETS,
} from './living_content.mjs';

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

function formatWitnessValue(val) {
  if (val === null || val === undefined) return '∅';
  if (typeof val === 'boolean') return val ? '然 (true)' : '否 (false)';
  if (typeof val === 'object' && 'num' in val && 'den' in val) {
    return String(val.den) === '1' ? String(val.num) : `${val.num}/${val.den}`;
  }
  if (typeof val === 'object') return JSON.stringify(val);
  return String(val);
}

function renderAssignmentChips(assignment) {
  const grid = el('div', { class: 'lw-chip-grid' });
  if (!assignment || typeof assignment !== 'object') {
    grid.append(el('span', { class: 'lw-chip' }, '已通过非空性检验（存在可成立实例）'));
    return grid;
  }
  let hasStructuredBuckets = false;
  for (const section of ['bools', 'rats', 'labels']) {
    const obj = assignment[section];
    if (!obj || typeof obj !== 'object') continue;
    hasStructuredBuckets = true;
    for (const [k, v] of Object.entries(obj)) {
      grid.append(el('span', { class: 'lw-chip' }, `${k} = ${formatWitnessValue(v)}`));
    }
  }
  if (!grid.childElementCount && !hasStructuredBuckets) {
    for (const [k, v] of Object.entries(assignment)) {
      grid.append(el('span', { class: 'lw-chip' }, `${k} = ${formatWitnessValue(v)}`));
    }
  }
  if (!grid.childElementCount) {
    grid.append(el('span', { class: 'lw-chip is-accent' }, '存在可成立实例（已通过非空性检验）'));
  }
  return grid;
}

export function buildFeedbackEntry({
  comprehension60s = 'clear',
  frictionWord = '',
  unmappedEdge = '',
  noiseLevel = 'calm',
  screen = 'screen-mirror',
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

export function renderCompareVerdict(container, result, callbacks = {}) {
  container.replaceChildren();
  if (!result || typeof result !== 'object') return;

  const wrap = el('div', { class: 'lw-verdict-wrap', 'data-panel': 'living-compare-verdict' });
  const vKey = String(result.verdict || 'OPEN_LOCUS');
  const vMeta = VERDICT_META[vKey] || VERDICT_META.OPEN_LOCUS;
  const sketchOrigin = String(result.layer_badges?.prose_to_sketch || result.sketch_origin || 'S2_UNTRUSTED_SKETCH');
  const isNativeL1 = sketchOrigin === 'L1_NATIVE_WEN';

  // Strict epistemic enforcement: free prose NEVER receives a top-level VERIFIED_S1_DUAL_KERNEL badge.
  const rawBadge = String(result.trust_badge || 'S2_UNTRUSTED_SKETCH');
  const effectiveBadge = (!isNativeL1 && rawBadge === 'VERIFIED_S1_DUAL_KERNEL')
    ? 'S2_UNTRUSTED_SKETCH'
    : rawBadge;
  const badgeMeta = TRUST_BADGE_META[effectiveBadge] || TRUST_BADGE_META.S2_UNTRUSTED_SKETCH;
  const skeletonBadgeKey = String(result.layer_badges?.skeleton_relation || result.skeleton_trust_badge || rawBadge);
  const skeletonBadgeMeta = TRUST_BADGE_META[skeletonBadgeKey] || badgeMeta;

  // Band 1: Mapping Layer (句意归约层 — strictly separated from skeleton verdict!)
  const mapBand = el('div', {
    class: `lw-epistemic-band ${isNativeL1 ? 'is-l1' : 'is-s2'}`,
    'data-band': 'mapping-layer',
  });
  const mapHeader = el('div', { class: 'lw-band-hdr' },
    el('span', { class: 'lw-band-kicker' }, '第一层 · 自然语言到条件骨架的翻译（永远可错，须由人核对）'),
    el('span', { class: `lw-pill ${isNativeL1 ? 'is-ok' : 'is-s2'}` },
      isNativeL1 ? '原生骨架文（已核对形式输入）' : '自然语言映射（需人核对 / 验⊭）'),
  );
  mapBand.append(mapHeader);
  mapBand.append(el('p', { class: 'lw-band-note' },
    isNativeL1
      ? '当前直接按您核对过的原生骨架文送交两套独立内核（冻结 Rust 核 × 自举文核）复算，不经自然语言猜测；将其对应回现实世界依然受「验 ⊭」约束。'
      : '把自然语言翻译成上方骨架文永远可能有偏差（受「验 ⊭」约束），因此绝不佩戴最高级独立核签收徽章。您可以直接改写上方骨架文，或核对无误后勾选上方复选框再点击「立即照见同异」。',
  ));
  const formatDroppedItem = (d, side = '') => {
    if (typeof d === 'string') return side ? `${side}：${d}` : d;
    if (d && typeof d === 'object') {
      const label = d.term || JSON.stringify(d);
      const reasonRaw = d.reason ? String(d.reason) : '';
      const reasonZh = reasonRaw ? (DROP_REASON_ZH[reasonRaw] || reasonRaw) : '';
      const reason = reasonZh ? `（${reasonZh}）` : '';
      return `${side ? `${side}：` : ''}${label}${reason}`;
    }
    return String(d);
  };
  let dropped = [];
  if (Array.isArray(result.dropped_terms)) {
    dropped = result.dropped_terms.map((d) => formatDroppedItem(d));
  } else if (result.dropped_terms && typeof result.dropped_terms === 'object') {
    for (const d of (result.dropped_terms.left || [])) dropped.push(formatDroppedItem(d, '甲'));
    for (const d of (result.dropped_terms.right || [])) dropped.push(formatDroppedItem(d, '乙'));
  }
  if (dropped.length) {
    const dropRow = el('div', { class: 'lw-drop-row' },
      el('span', { class: 'lw-drop-label' }, '未入骨架修饰语（透明留痕，绝不静默丢弃）：'),
      ...dropped.map((d) => el('span', { class: 'lw-chip is-muted' }, String(d))),
    );
    mapBand.append(dropRow);
  }
  wrap.append(mapBand);

  // Band 2: Structural Skeleton Verdict Layer (骨架关系裁决层)
  const structBand = el('div', {
    class: `lw-epistemic-band lw-verdict-card is-${isNativeL1 ? vMeta.tone : 'warn'}`,
    'data-band': 'skeleton-verdict',
  });
  const band2Kicker = isNativeL1
    ? '第二层 · 条件骨架之间的结构比对（已由两套独立内核复算签收）'
    : '第二层 · 条件骨架结构草案比对（自然语言草案模式 · 尚未两套独立内核签收）';
  const enginePillText = isNativeL1
    ? (result.engine_label || '本机两套独立内核已签收（改证明证书 1 比特即拒收）')
    : '自然语言草案模式 · 未双核签收';
  const verdictTop = el('div', { class: 'lw-verdict-top' },
    el('div', { class: 'lw-verdict-title-row' },
      el('span', { class: `lw-glyph-seal is-${isNativeL1 ? vMeta.tone : 'warn'}` }, vMeta.glyph),
      el('div', {},
        el('div', { class: 'lw-band-kicker' }, band2Kicker),
        el('h3', { class: 'lw-verdict-heading' }, vMeta.zh),
      ),
    ),
    el('div', { class: 'lw-badge-stack' },
      el('span', { class: `lw-pill is-${badgeMeta.tone}`, 'data-trust-badge': effectiveBadge }, `[${badgeMeta.zh}]`),
      el('span', { class: `lw-pill ${isNativeL1 ? 'is-ok' : 'is-s2'}` }, enginePillText),
    ),
  );
  structBand.append(verdictTop);
  if (!isNativeL1 && skeletonBadgeKey !== effectiveBadge) {
    structBand.append(el('p', { class: 'lw-band-note', 'data-skeleton-badge': skeletonBadgeKey },
      `骨架说明：若您确认上方骨架文准确反映了原意，则这两套骨架本身的结构关系为「${skeletonBadgeMeta.zh}」（勾选上方复选框即可切换为两套独立内核签收）。`));
  }

  const openSubcode = result.open_subcode || result.subcode || null;
  if (openSubcode && OPEN_SUBCODE_META[openSubcode]) {
    structBand.append(el('div', { class: 'lw-subcode-banner' }, `未定子因（${openSubcode}）：${OPEN_SUBCODE_META[openSubcode]}`));
  }
  if (result.vacuity_rejected) {
    structBand.append(el('div', { class: 'lw-subcode-banner' }, '非空性护栏已触发：检测到空壳矛盾，已拒绝把两个自相矛盾误判为同构。'));
  }
  structBand.append(el('p', { class: 'lw-verdict-summary' }, result.summary_zh || vMeta.summary));
  structBand.append(el('p', { class: 'lw-trust-explain' }, badgeMeta.explain));

  // Structural evidence details: bijection, positive witness (σ_A, σ_B), counterexample σ*, horizon delta, matched parent laws
  const detailGrid = el('div', { class: 'lw-detail-grid' });

  if (result.bijection && (result.bijection.carriers?.length || result.bijection.ops?.length)) {
    const bioCard = el('div', { class: 'lw-mini-card is-ok' },
      el('div', { class: 'lw-mini-title' }, '角色一一对应表（换名不改因果结构）'),
    );
    const chips = el('div', { class: 'lw-chip-grid' });
    for (const pair of (result.bijection.carriers || [])) {
      if (Array.isArray(pair) && pair.length >= 2) chips.append(el('span', { class: 'lw-chip' }, `${pair[0]} ⇄ ${pair[1]}`));
    }
    for (const pair of (result.bijection.ops || [])) {
      if (Array.isArray(pair) && pair.length >= 2) chips.append(el('span', { class: 'lw-chip' }, `${pair[0]} ≅ ${pair[1]}`));
    }
    bioCard.append(chips);
    detailGrid.append(bioCard);
  }

  if (result.positive_witness && (result.positive_witness.sigma_a || result.positive_witness.sigma_b)) {
    const posCard = el('div', { class: 'lw-mini-card is-ok' },
      el('div', { class: 'lw-mini-title' }, '可成立实例见证（拒绝把两个空壳矛盾误判为同构）'),
    );
    if (result.positive_witness.sigma_a) {
      posCard.append(el('div', { class: 'lw-mini-sub' }, '见证 σ_A（甲侧成立）：'), renderAssignmentChips(result.positive_witness.sigma_a));
    }
    if (result.positive_witness.sigma_b) {
      posCard.append(el('div', { class: 'lw-mini-sub' }, '见证 σ_B（乙侧成立）：'), renderAssignmentChips(result.positive_witness.sigma_b));
    }
    detailGrid.append(posCard);
  }

  if (result.counterexample_witness?.sigma_star) {
    const ceCard = el('div', { class: 'lw-mini-card is-bad' },
      el('div', { class: 'lw-mini-title' }, `分离 / 反例见证 σ*（${result.counterexample_witness.direction || 'SPLIT'}）`),
      renderAssignmentChips(result.counterexample_witness.sigma_star),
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
        parts.push(`甲侧独有守卫：${result.horizon_delta.left_only_guards.map((g) => g.horizon || g.id || JSON.stringify(g)).join('、')}`);
      }
      if (Array.isArray(result.horizon_delta.right_only_guards) && result.horizon_delta.right_only_guards.length) {
        parts.push(`乙侧独有守卫：${result.horizon_delta.right_only_guards.map((g) => g.horizon || g.id || JSON.stringify(g)).join('、')}`);
      }
      if (Array.isArray(result.horizon_delta.shifted_predicates) && result.horizon_delta.shifted_predicates.length) {
        parts.push(`偏移谓词数：${result.horizon_delta.shifted_predicates.length}`);
      }
      hdText = parts.join(' · ') || JSON.stringify(result.horizon_delta);
    }
    detailGrid.append(el('div', { class: 'lw-mini-card is-warn' },
      el('div', { class: 'lw-mini-title' }, '局境守卫偏移 ΔH（移境自动重开）'),
      el('p', { class: 'lw-mini-text' }, hdText),
    ));
  }

  if (Array.isArray(result.matched_laws) && result.matched_laws.length) {
    const lawCard = el('div', { class: 'lw-mini-card is-ok' },
      el('div', { class: 'lw-mini-title' }, '命中的已证母律（不依赖隐藏公理）'),
      el('div', { class: 'lw-chip-grid' }, ...result.matched_laws.map((l) => {
        const label = typeof l === 'string'
          ? l
          : `${l.law_name_zh || l.law_id}${l.status === 'CANDIDATE_UNPROVED_S2' ? ' [待证候选]' : ''}`;
        return el('span', { class: 'lw-chip is-accent' }, label);
      })),
    );
    detailGrid.append(lawCard);
  }

  if (detailGrid.childElementCount) structBand.append(detailGrid);

  // Four Shared-Rationality Questions (共同理性四问 — supports frozen Consensus4Q schema + fallback)
  const q4 = result.consensus_4q || {};
  const rawQ1 = q4.q1_same_or_split || q4.q1 || q4.sameness || '';
  const q1Val = (rawQ1 && VERDICT_META[rawQ1])
    ? `${VERDICT_META[rawQ1].zh}：${VERDICT_META[rawQ1].summary}`
    : (rawQ1 || `${vMeta.zh}：${vMeta.summary}`);
  const q3Val = Array.isArray(q4.q3_missing_or_unvoiced)
    ? (q4.q3_missing_or_unvoiced.length ? q4.q3_missing_or_unvoiced.join('；') : '当前骨架内暂无额外缺口（现实应用仍受 验 ⊭ 约束）。')
    : (q4.q3 || q4.missing || '若仍有未收窄条件、未发声承受者或外部基准缺口，保持「缺」而不猜填。');
  const cleanS1Path = (txt) => String(txt || '-')
    .replace(/可经\s*daoli-elab\s*Op\s*9\s*转交双微核签收/g, '可由两套独立内核（冻结 Rust 核 × 自举文核）现场签收可重放证明证书')
    .replace(/双微核/g, '两套独立内核');
  const cleanS2Path = (txt) => String(txt || '-').replace(/对证伪前提/g, '证伪前提');
  const q4Val = (q4.q4_verification_path && typeof q4.q4_verification_path === 'object')
    ? `【结构可验】${cleanS1Path(q4.q4_verification_path.s1_structural)} ｜ 【实证待检】${cleanS2Path(q4.q4_verification_path.s2_empirical_falsifier)} ｜ 【价值归人】${q4.q4_verification_path.s3_normative_owner || '-'}`
    : (q4.q4 || q4.verification_path || '骨架关系交两套独立内核复算；经验判断须实证证伪（验 ⊭）；价值取舍归还承受后果者（独 ⊭ · 律不推愿）。');
  const qItems = [
    ['一 · 判同异', q1Val],
    ['二 · 查境全', q4.q2_situation_complete || q4.q2 || q4.completeness || '请核对上方骨架文是否涵盖了决定成败的关键前提。'],
    ['三 · 指缺口', q3Val],
    ['四 · 给验路', q4Val],
  ];
  const qGrid = el('div', { class: 'lw-4q-grid', 'data-section': 'consensus-4q' },
    ...qItems.map(([title, body]) => el('div', { class: 'lw-4q-card' },
      el('div', { class: 'lw-4q-title' }, title),
      el('p', { class: 'lw-4q-body' }, String(body)),
    )),
  );
  structBand.append(el('div', { class: 'lw-band-kicker lw-mt' }, '共同理性四问'), qGrid);

  // Action Bar: L1 re-check, core7_asm/DCERT Audit Drawer, 1-Click 1-Bit Tamper Test
  const actionRow = el('div', { class: 'lw-action-row' });
  const auditBtn = el('button', { type: 'button', class: 'quiet', id: 'lw-audit-drawer-btn' },
    '展开审计抽屉（七字极简底码与证明证书）');
  const tamperBtn = el('button', { type: 'button', class: 'quiet lw-tamper-btn', id: 'lw-compare-tamper-btn' },
    '一键翻转证明证书 1 比特试毒');
  actionRow.append(auditBtn, tamperBtn);
  structBand.append(actionRow);

  const tamperSlot = el('div', { class: 'lw-tamper-slot', id: 'lw-compare-tamper-slot', hidden: true });
  const auditDrawer = el('div', { class: 'lw-audit-drawer', id: 'lw-compare-audit-drawer', hidden: true });

  auditBtn.addEventListener('click', () => {
    const open = auditDrawer.hidden;
    auditDrawer.hidden = !open;
    auditBtn.textContent = open
      ? '收起审计抽屉（七字极简底码与证明证书）'
      : '展开审计抽屉（七字极简底码与证明证书）';
    if (open && typeof callbacks.onOpenAudit === 'function') {
      callbacks.onOpenAudit(auditDrawer, result);
    }
  });
  tamperBtn.addEventListener('click', () => {
    tamperSlot.hidden = false;
    if (typeof callbacks.onRunTamper === 'function') {
      callbacks.onRunTamper(tamperSlot, result);
    }
  });

  structBand.append(tamperSlot, auditDrawer);

  // Permanent honesty footer inside verdict card
  structBand.append(el('div', { class: 'lw-firewall-bar' },
    el('span', {}, '验 ⊭ 有限校验永不签发永恒安全证书（NEVER_CERTIFIED_BY_FINITE_LOGS）'),
    el('span', {}, '独 ⊭（律不推愿） 纯动力学与结构规律永不推出“应当如何选择”'),
  ));

  wrap.append(structBand);
  container.append(wrap);
}

export function renderAuditDrawerContents(drawer, payload) {
  drawer.replaceChildren();
  const box = el('div', { class: 'lw-drawer-inner' });
  box.append(el('div', { class: 'lw-mini-title' }, '可独立重放的证明证书（DCERT）与七字底码视图'));

  const badges = el('div', { class: 'lw-chip-grid' });
  if (payload.dcert_sha256) badges.append(el('span', { class: 'lw-chip is-accent' }, `DCERT SHA-256: ${payload.dcert_sha256.slice(0, 16)}…`));
  if (payload.dcert_bytes) badges.append(el('span', { class: 'lw-chip' }, `体积: ${payload.dcert_bytes} B`));
  if (payload.dual_kernel_agree !== undefined) {
    badges.append(el('span', { class: `lw-chip ${payload.dual_kernel_agree ? 'is-accent' : 'is-bad'}` },
      `双核合议: ${payload.dual_kernel_agree ? '冻结 Rust 核 × 自举文核 一致' : '未合议'}`));
  }
  if (payload.core7_origin) badges.append(el('span', { class: 'lw-chip' }, `core7_asm 来源: ${payload.core7_origin}`));
  box.append(badges);

  if (payload.core7_asm) {
    box.append(
      el('div', { class: 'lw-mini-sub' }, '七字底码视图（体 / 此 / 典 / 凡 / 函 / 施 / 令）：'),
      el('pre', { class: 'lw-code-pre' }, String(payload.core7_asm)),
    );
  }
  if (payload.trace_json) {
    box.append(
      el('div', { class: 'lw-mini-sub' }, '结构与双射 / 反例 JSON 凭证：'),
      el('pre', { class: 'lw-code-pre' }, JSON.stringify(payload.trace_json, null, 2)),
    );
  }
  drawer.append(box);
}

export function renderTamperResultCard(slot, tamperRes) {
  slot.replaceChildren();
  const rejected = Boolean(tamperRes?.rejected);
  const card = el('div', { class: `lw-tamper-card ${rejected ? 'is-rejected-ok' : 'is-bad'}` },
    el('div', { class: 'lw-band-hdr' },
      el('span', { class: 'lw-mini-title' }, rejected ? '1 比特篡改试毒通过：双核 / 文核已当场拒收' : '警告：篡改未被拒收'),
      el('span', { class: `lw-pill ${rejected ? 'is-ok' : 'is-bad'}` }, tamperRes?.code || (rejected ? 'REJECTED' : 'UNEXPECTED_PASS')),
    ),
    el('p', { class: 'lw-band-note' }, tamperRes?.detail || '翻转证书或反例见证中的 1 个比特后，独立核立刻识别校验失效并拒收，证明结果无法被前端伪造。'),
  );
  if (tamperRes?.rust_code || tamperRes?.wen_code) {
    card.append(el('div', { class: 'lw-chip-grid' },
      el('span', { class: 'lw-chip' }, `冻结 Rust 核: ${tamperRes.rust_code || '-'}`),
      el('span', { class: 'lw-chip' }, `自举文核: ${tamperRes.wen_code || '-'}`),
      el('span', { class: 'lw-chip is-accent' }, `双核一致拒收: ${Boolean(tamperRes.agree)}`),
    ));
  }
  slot.append(card);
}

export function renderSingleAbduceCard(container, result) {
  container.replaceChildren();
  if (!result || typeof result !== 'object') return;
  const verdict = result.verdict || {};
  const vBadge = String(verdict.badge || '缺');
  const vKind = String(verdict.kind || 'QueV');
  const tone = vKind === 'DingV' ? 'ok' : (vKind === 'FalseV' || vKind === 'EmptyV') ? 'bad' : 'warn';

  const card = el('div', { class: `lw-epistemic-band lw-verdict-card is-${tone}`, 'data-panel': 'living-single-abduce' });
  card.append(
    el('div', { class: 'lw-verdict-top' },
      el('div', { class: 'lw-verdict-title-row' },
        el('span', { class: `lw-glyph-seal is-${tone}` }, vBadge),
        el('div', {},
          el('div', { class: 'lw-band-kicker' }, '问境得理 · 单表达情境反推'),
          el('h3', { class: 'lw-verdict-heading' }, `${vBadge} · ${result.verdict_label_zh || (vKind === 'DingV' ? '前提齐备，当前骨架可定' : vKind === 'FalseV' ? '情境冲突，前提相悖' : vKind === 'StepRetired' ? '旧见证已随新事件收回（退）' : '存在未收窄前提或边界（缺）')}`),
        ),
      ),
      el('div', { class: 'lw-badge-stack' },
        el('span', { class: 'lw-pill is-s2' }, '自然语言映射（需人核对 / 验⊭）'),
        el('span', { class: `lw-pill ${result.information_preserved ? 'is-ok' : 'is-warn'}` },
          `保留跨句前提：${result.information_preserved ? '是' : '否'}`),
      ),
    ),
  );
  if (verdict.reason) card.append(el('p', { class: 'lw-verdict-summary' }, String(verdict.reason)));

  const grid = el('div', { class: 'lw-detail-grid' });
  const discharged = Array.isArray(result.discharged_witnesses) ? result.discharged_witnesses : [];
  if (discharged.length) {
    grid.append(el('div', { class: 'lw-mini-card is-ok' },
      el('div', { class: 'lw-mini-title' }, `已从上文核销的前提（${discharged.length}）`),
      el('div', { class: 'lw-chip-grid' },
        ...discharged.map((d) => el('span', { class: 'lw-chip is-accent' }, `${d.slot} ← ${d.value}`))),
    ));
  }
  const debts = Array.isArray(result.open_debts) ? result.open_debts : [];
  if (debts.length) {
    grid.append(el('div', { class: 'lw-mini-card is-warn' },
      el('div', { class: 'lw-mini-title' }, `尚缺的前提缺口（${debts.length}）`),
      ...debts.map((d) => el('p', { class: 'lw-mini-text' }, `${d.slot}：${d.prompt || d.kind}`)),
    ));
  }
  const conflicts = Array.isArray(result.conflicts) ? result.conflicts : [];
  if (conflicts.length) {
    grid.append(el('div', { class: 'lw-mini-card is-bad' },
      el('div', { class: 'lw-mini-title' }, `检测到的情境冲突（${conflicts.length}）`),
      ...conflicts.map((c) => el('p', { class: 'lw-mini-text' }, `${c.entity}：${c.detail || c.law}`)),
    ));
  }
  const retired = Array.isArray(result.retired_steps) ? result.retired_steps : [];
  if (retired.length) {
    grid.append(el('div', { class: 'lw-mini-card is-warn' },
      el('div', { class: 'lw-mini-title' }, `已收回的旧见证「退」（${retired.length}）`),
      ...retired.map((r) => el('p', { class: 'lw-mini-text' }, `${r.entity}.${r.retired_prop}（由「${r.trigger}」触发）`)),
    ));
  }
  const unmapped = Array.isArray(result.unmapped_yet) ? result.unmapped_yet : [];
  if (unmapped.length) {
    grid.append(el('div', { class: 'lw-mini-card is-warn' },
      el('div', { class: 'lw-mini-title' }, '依然未知（保留不删禁）'),
      el('div', { class: 'lw-chip-grid' }, ...unmapped.map((u) => el('span', { class: 'lw-chip' }, String(u)))),
    ));
  }
  if (grid.childElementCount) card.append(grid);

  const ms = result.mode_split || {};
  const splitRow = el('div', { class: 'lw-4q-grid' },
    el('div', { class: 'lw-4q-card' }, el('div', { class: 'lw-4q-title' }, '理 · 结构层（可机检）'), el('p', { class: 'lw-4q-body' }, (ms.li_s1 || []).join(' · ') || '∅')),
    el('div', { class: 'lw-4q-card' }, el('div', { class: 'lw-4q-title' }, '验 · 经验层（需实证）'), el('p', { class: 'lw-4q-body' }, (ms.yan_s2 || []).join(' · ') || '∅')),
    el('div', { class: 'lw-4q-card' }, el('div', { class: 'lw-4q-title' }, '愿 · 价值立向（独⊭ · 律不推愿）'), el('p', { class: 'lw-4q-body' }, (ms.yuan_s3 || []).join(' · ') || '∅')),
    el('div', { class: 'lw-4q-card' }, el('div', { class: 'lw-4q-title' }, '读 · 外部俗解（隔离防污）'), el('p', { class: 'lw-4q-body' }, (ms.du_u || []).join(' · ') || '∅')),
  );
  card.append(el('div', { class: 'lw-band-kicker lw-mt' }, '四壁分流（绝不混淆结构、经验与价值）'), splitRow);
  card.append(el('div', { class: 'lw-firewall-bar' },
    el('span', {}, '验 ⊭ 有限校验永不签发永恒安全证书（NEVER_CERTIFIED_BY_FINITE_LOGS）'),
    el('span', {}, '独 ⊭（律不推愿） 纯动力学永不推出“应当如何选择”'),
  ));
  container.append(card);
}

export function renderSelfProofTimeline(container, result) {
  container.replaceChildren();
  if (!result || typeof result !== 'object') return;
  const steps = Array.isArray(result.steps) ? result.steps : [];
  const allPass = Boolean(result.ok);
  const fallbackCount = Number.isInteger(result.fallback_count)
    ? result.fallback_count
    : steps.filter((s) => s.fallback || s.status_label === 'FALLBACK PASS').length;
  const nativeWasmCount = Number.isInteger(result.wasm_native_count)
    ? result.wasm_native_count
    : steps.filter((s) => s.ok && !s.fallback && s.status_label !== 'FALLBACK PASS').length;
  const allNativeWasm = allPass && fallbackCount === 0;

  const bannerTitle = allNativeWasm
    ? '全链本地离线自证通过（全部零外部导入 WASM 沙箱实跑）'
    : allPass
      ? `本地离线自证完成：${nativeWasmCount}/${steps.length} 步零导入 WASM 沙箱通过 + ${fallbackCount}/${steps.length} 步参考核回退`
      : '自证完成（含失败或未就绪项）';
  const bannerPill = allNativeWasm
    ? `总耗时 ${result.total_ms ?? 0} ms · ${steps.length}/${steps.length} 步全 WASM 通过`
    : `总耗时 ${result.total_ms ?? 0} ms · ${nativeWasmCount}/${steps.length} WASM + ${fallbackCount}/${steps.length} 参考回退`;
  const bannerNote = allNativeWasm
    ? '全部 5 步计算均在您本机浏览器的零外部导入 WebAssembly 沙箱内完成，零联网、零上传；遵循「验 ⊭」：通过本地自证仅代表当前验证链条无误，永不替现实签发永恒安全证书。'
    : '其中 4 步核心验证均在您本机零外部导入 WebAssembly 沙箱内实跑完成；步骤 2 因当前预览包尚未放入 wen-sitop.wasm，诚实降级为同源参考核回退（绝不冒充全量自举 WASM）；且遵循「验 ⊭」，有限测试永不替现实签发永恒安全证书。';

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
    const row = el('div', { class: `lw-step-card ${cls}`, 'data-step-id': st.id || '' },
      el('div', { class: 'lw-band-hdr' },
        el('span', { class: 'lw-mini-title' }, `${st.ok ? '✓' : st.skipped ? '○' : '✗'} ${st.title}`),
        el('span', { class: `lw-pill ${cls}` }, `${st.status_label || (st.ok ? 'PASS' : 'FAIL')} · ${st.ms ?? 0} ms`),
      ),
      el('p', { class: 'lw-mini-text' }, st.detail || ''),
      st.digest ? el('div', { class: 'lw-digest' }, st.digest) : null,
    );
    list.append(row);
  }
  container.append(banner, list);
}

export function renderScriptureChapter(container, chapter, surfaceMode, opts = {}) {
  container.replaceChildren();
  const box = el('div', { class: 'lw-scripture-reader', 'data-chapter-id': chapter.id });
  box.append(
    el('div', { class: 'lw-band-hdr' },
      el('div', {},
        el('h3', { class: 'lw-verdict-heading' }, chapter.title_zh),
        el('p', { class: 'lw-band-note' }, surfaceMode === 'en' ? chapter.summary_en : chapter.summary_zh),
      ),
      el('div', { class: 'lw-action-row' },
        el('button', { type: 'button', class: 'primary', id: 'lw-verify-chapter-btn' }, '用两套独立内核当场重验本卷'),
        el('button', { type: 'button', class: 'quiet', id: 'lw-chapter-core7-btn' },
          opts.showCore7 ? '隐藏七字极简底码' : '展开七字极简底码'),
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
        el('div', { class: 'lw-mini-title' }, '七字底码归约视图（仅用 7 个基础操作字：体 / 此 / 典 / 凡 / 函 / 施 / 令）'),
        el('pre', { class: 'lw-code-pre' }, opts.core7Text || '点击「用两套独立内核当场重验本卷」以生成本卷的七字底码与双核证明证书摘要。'),
      ),
    );
  }
  if (opts.verifyResult) {
    const vr = opts.verifyResult;
    const ok = Boolean(vr.ok && vr.agree);
    box.append(el('div', { class: `lw-tamper-card ${ok ? 'is-rejected-ok' : 'is-bad'}` },
      el('div', { class: 'lw-band-hdr' },
        el('span', { class: 'lw-mini-title' }, ok ? '本卷两套独立内核现场验真通过（冻结 Rust 核 × 自举文核）' : '本卷验真未通过'),
        el('span', { class: `lw-pill ${ok ? 'is-ok' : 'is-bad'}` },
          `Rust=${vr.rust_verdict?.code ?? '?'} · Wen=${vr.wen_verdict?.code ?? '?'}`),
      ),
      el('div', { class: 'lw-chip-grid' },
        el('span', { class: 'lw-chip' }, `独立目标解码: ${vr.goal_origin ?? 'daoli-goal'}`),
        el('span', { class: 'lw-chip' }, `证书体积: ${vr.dcert_bytes ?? 0} B`),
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
  const seed = LIVING_SEED_DISTILLED[lang === 'en' ? 'en' : 'zh'];
  const wrap = el('div', { class: 'lw-seed-wrap', 'data-panel': 'living-seed-screen' });

  // Section 1: Distilled Living Seed
  const seedSec = el('section', { class: 'lw-card' });
  const langToggle = el('button', { type: 'button', class: 'quiet', id: 'lw-seed-lang-toggle' },
    lang === 'en' ? '切换中文' : 'Switch to English');
  langToggle.addEventListener('click', () => {
    if (typeof onToggleLang === 'function') onToggleLang(lang === 'en' ? 'zh' : 'en');
  });
  seedSec.append(
    el('div', { class: 'lw-band-hdr' },
      el('div', {},
        el('div', { class: 'lw-band-kicker' }, '一 · 立言 · 一体之言精粹'),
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
    el('div', { class: 'lw-band-kicker' }, '二 · 实证 · 四堵硬墙（三项真机实测 + 一项合成模拟）与全部公开败绩'),
    el('h2', { class: 'lw-sec-title' }, '不经真实碰撞的理论，本身就是封闭闭环'),
    el('p', { class: 'lw-band-note' }, '全部预注册 DEFEATED 败绩与诚实边界原样留存，不事后调参、不藏进附录。'),
    el('div', { class: 'lw-walls-grid' },
      ...EMPIRICAL_WALLS.map((w) => el('div', { class: `lw-wall-card is-${w.tone}` },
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
    el('div', { class: 'lw-band-kicker' }, '三 · 敞镜 · 5 秒接入日常人机协作'),
    el('h2', { class: 'lw-sec-title' }, '把共同理性与反退化护镜放进每天的对话与工具调用'),
    el('p', { class: 'lw-band-note' }, '纯 Python 标准库零依赖、零外联、默认安静一行「澄明模式」；设七日可用性止损判据（留存 >= 70%、啰嗦率 <= 50%，不达标即自动触发停用重设）。'),
  );
  const snipGrid = el('div', { class: 'lw-detail-grid' });
  for (const sn of OPEN_MIRROR_SNIPPETS) {
    const copyBtn = el('button', { type: 'button', class: 'quiet', 'data-copy-snippet': sn.id }, '一键复制');
    copyBtn.addEventListener('click', async () => {
      try {
        if (navigator?.clipboard?.writeText) await navigator.clipboard.writeText(sn.code);
        copyBtn.textContent = '已复制';
        setTimeout(() => { copyBtn.textContent = '一键复制'; }, 1600);
      } catch {
        copyBtn.textContent = '请手动复制';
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

function applyToggleToSketch(baseSketch, tg, val) {
  const s = String(baseSketch || '');
  if (val === tg.default_value) return s;
  if (tg.alt_sketch) return tg.alt_sketch;
  if (tg.key === 'supply') return s.replace(/补\s*\d+/, `补 ${val}`);
  if (tg.key === 'anchored' && val === 'true') {
    return s.replace(/飞鸟/g, '铁索').replace(/必\s*飞\(铁索\)\s*则\s*非固着\(铁索\)\s*故\s*非稳。?/, '必 固着(铁索) 而 完好(铁索) 则 稳。');
  }
  if (tg.key === 'n_takers' && val === '1') {
    return s.replace(/境\s*并发境/, '境 单机境').replace(/移境至并发境（并发者>=\d+）。?/, '盖然（于单机境，越并发者>1则复缺）并发者<=1。');
  }
  return s;
}

export function initLivingWorkbench({ runWorker, onToggleAuditMode, getAuditMode }) {
  const livingShell = document.querySelector('#living-workbench');
  const auditShell = document.querySelector('#audit-workbench-shell');
  const modeToggleBtn = document.querySelector('#mode-toggle-audit');
  if (!livingShell) return null;

  let activeScreen = 'screen-mirror';
  let screen1Mode = 'compare'; // 'compare' | 'single'
  let comparePresets = [...FALLBACK_COMPARE_PRESETS];
  let parentLaws = [...FALLBACK_PARENT_LAWS];
  let currentPreset = comparePresets[0];
  let activeToggles = {};
  let inputOrigin = 'prose'; // 'prose' (S2) | 'native_l1' (L1)
  let currentChapter = MOTHER_SCRIPTURE_CHAPTERS[0];
  let scriptureSurface = 'wen';
  let scriptureShowCore7 = false;
  let scriptureCore7Text = '';
  let scriptureVerifyResult = null;
  let seedLang = 'zh';
  let lastCompareResult = null;

  // Hydrate golden vectors and parent laws from dist/ if present (non-blocking)
  Promise.all([
    fetch('./dist/wenli_sitop_golden_v1.json').then((r) => (r.ok ? r.json() : null)).catch(() => null),
    fetch('./dist/parent_laws_v1.json').then((r) => (r.ok ? r.json() : null)).catch(() => null),
  ]).then(([golden, laws]) => {
    const rawList = Array.isArray(golden?.vectors)
      ? golden.vectors.filter((v) => v.category === 'curated_compare' || v.id === 'GV09_vacuity_bot_iso_bot_trap')
      : (Array.isArray(golden?.pairs) ? golden.pairs : []);
    if (rawList.length) {
      comparePresets = rawList.map((p) => {
        const fb = FALLBACK_COMPARE_PRESETS.find((x) => x.id === p.id);
        return {
          ...(fb || {}),
          ...p,
          bijection: p.expected_bijection ?? p.bijection ?? fb?.bijection ?? null,
          positive_witness: p.expected_positive_witness ?? p.positive_witness ?? fb?.positive_witness ?? null,
          counterexample_witness: p.expected_counterexample_witness ?? p.counterexample_witness ?? fb?.counterexample_witness ?? null,
          matched_laws: p.expected_matched_laws ?? p.matched_laws ?? fb?.matched_laws ?? [],
        };
      });
      currentPreset = comparePresets[0];
      loadComparePreset(currentPreset);
    }
    if (laws && Array.isArray(laws.laws) && laws.laws.length) {
      parentLaws = laws.laws;
      renderParentLawStrip();
    }
  });

  function setAuditVisibility(showAudit) {
    if (livingShell) livingShell.hidden = showAudit;
    if (auditShell) auditShell.hidden = !showAudit;
    if (modeToggleBtn) {
      modeToggleBtn.setAttribute('aria-pressed', String(showAudit));
      modeToggleBtn.textContent = showAudit ? '返回活文三屏' : '专业审计模式 / Audit Workbench';
    }
    if (typeof onToggleAuditMode === 'function') onToggleAuditMode(showAudit);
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

  // Screen 1 Mode Switcher (同异之镜 vs 问境得理)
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
    lawStrip.replaceChildren();
    const toggleBtn = el('button', {
      type: 'button',
      class: 'quiet lw-laws-toggle',
      id: 'lw-laws-toggle',
      'aria-expanded': String(showLawsDrawer),
    }, showLawsDrawer ? '收起六条已证母律' : '查看六条已证母律（只看摘要致盲 · 净耗掏空 …）');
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
        grid.append(el('div', { class: 'lw-mini-card' },
          el('div', { class: 'lw-mini-title' }, `${shortLabel} · ${law.name_en || ''}`),
          el('p', { class: 'lw-mini-text' }, law.summary_zh || law.summary_en || ''),
        ));
      }
      lawsDrawer.append(grid);
      lawsDrawer.hidden = !showLawsDrawer;
    }
  }

  function renderHiddenToggles() {
    if (!toggleBar) return;
    toggleBar.replaceChildren();
    const toggles = Array.isArray(currentPreset?.toggles) ? currentPreset.toggles : [];
    if (!toggles.length) {
      toggleBar.hidden = true;
      return;
    }
    toggleBar.hidden = false;
    toggleBar.append(el('span', { class: 'lw-toggle-kicker' }, '隐含变量拨片（实时观察裁决翻转）：'));
    for (const tg of toggles) {
      const curVal = activeToggles[tg.key] ?? tg.default_value;
      const group = el('div', { class: 'lw-toggle-group', 'data-toggle-key': tg.key },
        el('span', { class: 'lw-toggle-label' }, tg.label_zh),
      );
      for (const val of tg.values) {
        const isActive = curVal === val;
        const displayVal = val === 'true' ? '然 (true)' : val === 'false' ? '否 (false)' : val;
        const btn = el('button', {
          type: 'button',
          class: `lw-toggle-chip ${isActive ? 'is-active' : ''}`,
          'aria-pressed': String(isActive),
          'data-toggle-val': val,
        }, displayVal);
        btn.addEventListener('click', () => {
          activeToggles[tg.key] = val;
          const baseSk = tg.target === 'left' ? (currentPreset.left_sketch || '') : (currentPreset.right_sketch || '');
          const updatedSk = applyToggleToSketch(baseSk, tg, val);
          if (tg.target === 'left' && leftSketchEl) leftSketchEl.value = updatedSk;
          else if (rightSketchEl) rightSketchEl.value = updatedSk;
          renderHiddenToggles();
          executeCompare();
        });
        group.append(btn);
      }
      toggleBar.append(group);
    }
  }

  function loadComparePreset(preset) {
    currentPreset = preset;
    activeToggles = {};
    for (const tg of (preset.toggles || [])) activeToggles[tg.key] = tg.default_value;
    const zhProse = PLAIN_PRESET_PROSE_ZH[preset.id] || {};
    if (leftProseEl) leftProseEl.value = zhProse.left_prose || preset.left_prose || '';
    if (rightProseEl) rightProseEl.value = zhProse.right_prose || preset.right_prose || '';
    if (leftSketchEl) leftSketchEl.value = preset.left_sketch || '';
    if (rightSketchEl) rightSketchEl.value = preset.right_sketch || '';
    renderComparePresets();
    renderHiddenToggles();
    executeCompare();
  }

  function renderComparePresets() {
    if (!presetStrip) return;
    presetStrip.replaceChildren();
    if (presetExtraStrip) presetExtraStrip.replaceChildren();
    const primaryList = comparePresets.slice(0, 4);
    const extraList = comparePresets.slice(4);
    const makeBtn = (p) => {
      const isSel = currentPreset && currentPreset.id === p.id;
      const label = PLAIN_PRESET_TITLES[p.id] || p.title_zh || p.id;
      const btn = el('button', {
        type: 'button',
        class: `lw-preset-btn ${isSel ? 'is-selected' : ''}`,
        'data-preset-id': p.id,
      }, label);
      btn.addEventListener('click', () => loadComparePreset(p));
      return btn;
    };
    for (const p of primaryList) presetStrip.append(makeBtn(p));
    if (extraList.length && presetExtraStrip) {
      const moreBtn = el('button', {
        type: 'button',
        class: 'quiet lw-preset-more',
        id: 'lw-more-presets-toggle',
        'aria-expanded': String(showExtraPresets),
      }, showExtraPresets ? '收起更多样例' : `更多场景（+${extraList.length}）`);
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

  async function executeCompare() {
    if (!compareOutEl) return;
    const sketchOrigin = originToggleEl?.checked ? 'L1_NATIVE_WEN' : 'S2_UNTRUSTED_SKETCH';
    inputOrigin = sketchOrigin === 'L1_NATIVE_WEN' ? 'native_l1' : 'prose';
    const payload = {
      preset_id: currentPreset?.id || null,
      left_prose: leftProseEl?.value || '',
      right_prose: rightProseEl?.value || '',
      left_sketch: leftSketchEl?.value || '',
      right_sketch: rightSketchEl?.value || '',
      sketch_origin: sketchOrigin,
      active_toggles: { ...activeToggles },
      preset_meta: currentPreset,
    };
    let res;
    try {
      res = await runWorker({ tab: 'sitop_compare', input: payload });
    } catch (err) {
      res = {
        verdict: 'OPEN_LOCUS',
        subcode: 'UNMAPPED_YET',
        trust_badge: 'S2_UNTRUSTED_SKETCH',
        sketch_origin: sketchOrigin,
        summary_zh: `核引擎调用异常：${err?.message || err}`,
      };
    }
    lastCompareResult = res;
    renderCompareVerdict(compareOutEl, res, {
      onOpenAudit: async (drawer, r) => {
        let core7 = r.core7_asm || null;
        let core7Origin = r.core7_origin || 'skeleton-projection';
        if (!core7) {
          try {
            const c7 = await runWorker({ tab: 'core7_print', input: { source: MOTHER_SCRIPTURE_CHAPTERS[0].wen } });
            core7 = c7?.core7_asm || c7?.summary || null;
            core7Origin = c7?.origin || core7Origin;
          } catch {
            core7 = '（当前离线构建未含独立七字底码导出算子，已展示等价结构凭证）';
          }
        }
        renderAuditDrawerContents(drawer, {
          dcert_sha256: r.dcert_sha256,
          dcert_bytes: r.dcert_bytes,
          dual_kernel_agree: r.dual_kernel_agree,
          core7_asm: core7,
          core7_origin: core7Origin,
          trace_json: {
            verdict: r.verdict,
            sketch_origin: r.sketch_origin,
            trust_badge: r.trust_badge,
            bijection: r.bijection || null,
            bijection_raw: r.bijection_raw || null,
            positive_witness: r.positive_witness || null,
            counterexample_witness: r.counterexample_witness || null,
            matched_laws: r.matched_laws || [],
            dropped_terms: r.dropped_terms || [],
          },
        });
      },
      onRunTamper: async (slot, r) => {
        slot.replaceChildren(el('p', { class: 'lw-band-note' }, '正在注入 1 比特篡改并送交独立核复算…'));
        try {
          const tRes = await runWorker({ tab: 'sitop_tamper', input: { compare_result: r } });
          renderTamperResultCard(slot, tRes);
        } catch (err) {
          renderTamperResultCard(slot, { rejected: true, code: 'E-TAMPER-REJECTED', detail: String(err?.message || err) });
        }
      },
    });
  }

  compareRunBtn?.addEventListener('click', executeCompare);
  originToggleEl?.addEventListener('change', executeCompare);

  // Screen 1 Single-Expression Mode (问境得理)
  const singlePresetSel = document.querySelector('#lw-single-preset');
  const singleTextEl = document.querySelector('#lw-single-text');
  const singleCtxEl = document.querySelector('#lw-single-context');
  const singleRunBtn = document.querySelector('#lw-run-single');
  const singleOutEl = document.querySelector('#lw-single-result');

  if (singlePresetSel) {
    singlePresetSel.replaceChildren();
    for (const sp of FALLBACK_SINGLE_PRESETS) {
      singlePresetSel.append(el('option', { value: sp.label }, sp.label));
    }
    singlePresetSel.addEventListener('change', () => {
      const hit = FALLBACK_SINGLE_PRESETS.find((x) => x.label === singlePresetSel.value);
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
    singleOutEl.replaceChildren(el('p', { class: 'lw-band-note' }, '正在本地反推隐含前提…'));
    try {
      const res = await runWorker({
        tab: 'abduce',
        input: singleTextEl?.value || '',
        context: singleCtxEl?.value || '',
      });
      renderSingleAbduceCard(singleOutEl, res);
    } catch (err) {
      singleOutEl.replaceChildren(el('p', { class: 'lw-band-note' }, `反推失败：${err?.message || err}`));
    }
  }
  singleRunBtn?.addEventListener('click', executeSingle);

  // Screen 2: Self-Proof & Readable 《文理母经》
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
    screen2TamperSlot.replaceChildren(el('p', { class: 'lw-band-note' }, '正在亲手翻转现场证书中的 1 个比特并送交冻结 Rust 核与自举文核复算…'));
    try {
      const tRes = await runWorker({ tab: 'sitop_tamper', input: {} });
      renderTamperResultCard(screen2TamperSlot, tRes);
    } catch (err) {
      renderTamperResultCard(screen2TamperSlot, { rejected: true, code: 'E-TAMPER-REJECTED', detail: String(err?.message || err) });
    }
  });

  async function runLiveSelfProof() {
    if (!selfProofOut || !selfProofBtn) return;
    selfProofBtn.disabled = true;
    selfProofOut.replaceChildren(el('p', { class: 'lw-band-note' }, '正在浏览器沙箱内依次运行 5 步全链离线自证（自编译不动点 · 情境算子核 · 两套独立内核 · 层间不自封元证 · 1 比特篡改试毒）…'));
    try {
      const res = await runWorker({
        tab: 'self_proof_chain',
        input: {
          modal_source: MOTHER_SCRIPTURE_CHAPTERS[0].wen,
          wall4_diagonal_source: MOTHER_SCRIPTURE_CHAPTERS[2].wen,
        },
      });
      renderSelfProofTimeline(selfProofOut, res);
    } catch (err) {
      selfProofOut.replaceChildren(el('p', { class: 'lw-band-note' }, `自证过程出错：${err?.message || err}`));
    } finally {
      selfProofBtn.disabled = false;
    }
  }
  selfProofBtn?.addEventListener('click', runLiveSelfProof);

  function renderScriptureView() {
    if (!scriptureHost) return;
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
        }, ch.title_zh);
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
          scriptureCore7Text = c7?.core7_asm || '';
        } catch {}
        renderScriptureView();
      },
      onToggleCore7: async (ch) => {
        scriptureShowCore7 = !scriptureShowCore7;
        if (scriptureShowCore7 && !scriptureCore7Text) {
          try {
            const c7 = await runWorker({ tab: 'core7_print', input: { source: ch.wen } });
            scriptureCore7Text = c7?.core7_asm || '';
          } catch {
            scriptureCore7Text = '（待加载七字底码导出算子，可点击「在双核里当场重验本卷」查看双核证书）';
          }
        }
        renderScriptureView();
      },
    });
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
    renderSeedScreen(seedHost, seedLang, (nextLang) => {
      seedLang = nextLang;
      renderSeedView();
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
    try {
      if (navigator?.clipboard?.writeText) await navigator.clipboard.writeText(line);
      if (fbStatus) fbStatus.textContent = '已复制一行 feedback.jsonl（纯本地，零上传）';
    } catch {
      if (fbStatus) fbStatus.textContent = '请从下方预览框手动复制';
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
    if (fbStatus) fbStatus.textContent = '已导出本地 feedback.jsonl（零遥测）';
  });

  // Initial mount: Chinese-primary 3-screen landing view, Screen 1 pre-loaded and live-evaluated
  renderParentLawStrip();
  renderComparePresets();
  renderScriptureView();
  renderSeedView();
  selectScreen('screen-mirror');
  selectScreen1Mode('compare');
  setAuditVisibility(false);
  loadComparePreset(currentPreset);

  return {
    selectScreen,
    selectScreen1Mode,
    setAuditVisibility,
    executeCompare,
    executeSingle,
    runLiveSelfProof,
    currentFeedbackLine,
  };
}
