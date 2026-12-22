import {
  instantiateBufferModule,
  validateContractModule,
} from '../runtime/daoli_host.mjs';

const WALL_BITS = [
  { bit: 0x01, zh: '验', en: 'YAN' },
  { bit: 0x02, zh: '愿', en: 'YUAN' },
  { bit: 0x04, zh: '闻', en: 'WEN' },
  { bit: 0x08, zh: '运', en: 'YUN' },
];

const VERDICT_ZH = {
  DING: '定',
  QUE: '缺',
  BEI: '悖',
  YU: '逾',
  WEI: '未',
};

const FROZEN_SPECIMENS = [
  { slug: 'reading', zh: '门牌与读法', note: 'reading.html' },
  { slug: 'revision', zh: '复核与交接', note: 'revision.html' },
  { slug: 'use', zh: '使用前复核', note: 'use.html' },
  { slug: 'citations', zh: '原问引文', note: 'citations.html' },
  { slug: 'write', zh: '起笔', note: 'write.html' },
  { slug: 'method', zh: '一名两用', note: 'method.html' },
  { slug: 'reason', zh: '从记录认理', note: 'reason.html' },
  { slug: 'trace', zh: '缺的那一问', note: 'trace.html' },
  { slug: 'words', zh: '名与实', note: 'words.html' },
  { slug: 'letters', zh: '用字写字', note: 'letters.html' },
  { slug: 'across', zh: '同字异用', note: 'across.html' },
  { slug: 'art', zh: '一义数书', note: 'art.html' },
];

const SAMPLE_G2_A = `篇 G2-CH1 「二联」 「TwoOps」。
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
定读 = 不结合。
定义 联法|sandwich (f : 数 → 数) (g : 数 → 数) : 数 → 数 := (x : 数) ↦ f (g (f x))。
记法 中缀 〔f〕 夹 〔g〕 := 联法 〔f〕 〔g〕。
记法 中缀 〔f〕 绕 〔g〕 := 联法 〔f〕 〔g〕。
定读 夹 左结合。
定读 绕 右结合。
定读 夹 先于 =。
定读 绕 先于 =。`;

const SAMPLE_G2_B = `篇 G2-CH1 「二联」 「TwoOps」。
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
定读 = 不结合。
定义 联法|sandwich (f : 数 → 数) (g : 数 → 数) : 数 → 数 := (x : 数) ↦ f (g (f x))。
记法 中缀 〔f〕 夹 〔g〕 := 联法 〔f〕 〔g〕。
记法 中缀 〔f〕 绕 〔g〕 := 联法 〔f〕 〔g〕。
定读 夹 右结合。
定读 绕 左结合。
定读 夹 先于 =。
定读 绕 先于 =。`;

const SAMPLE_G7 = `篇 G7-CMP 「两人各造一字辨同异」 「CompareIndependentDefs」。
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
  }。`;

const SAMPLE_DONG_GWEN = `篇 DONG-G1 「懂移一」 「RedundantPremise」。
律曰 冗设|redundant_premise (P : 理境) (Q : 理境) (hp : P) (hq : Q) : P 证 := hp。`;

const SAMPLE_DONG_WENZ = `(子 DONG-S1|"懂移一"|"DONG-S1"
(出 律 藏 冗设|redundant_premise (理)
  ([P : 理境] [Q : 理境] [hp : P] [hq : Q]) : P := hp)
)`;

const SAMPLE_VERDICT_INPUT = {
  action_mode: false,
  clauses: [
    {
      target_mask: 4,
      effect_mask: 256,
      is_tainted: false,
      reversibility_code: 0,
      negated_quoted: false,
    },
  ],
  raw_proposals: [],
  wire_edges: [],
};

const SAMPLE_CHECKED_RECEIPT = {
  receipt_id: 'rcpt-sample-001',
  claim_id: 'claim-sample',
  trust_level: 'T1_KERNEL',
  standing: 'OPEN_LOCUS',
  verdict: 'WEI',
  wall_bits: 0x04,
  source_path: 'wen/web/workbench.html',
  checker: 'manual-preview',
  checker_version: '0.1.0',
  target: 'sample.preview',
  digest_sha256: '0000000000000000000000000000000000000000000000000000000000000000',
  scope: 'offline-preview-only',
  timestamp_utc: '2026-12-21T00:00:00Z',
  verified: false,
  stale: false,
  mismatched: false,
  note: 'Unverified sample — never treated as DING/GROUNDED without a verified checker receipt.',
};

const SAMPLE_AUDIT_RESULT = {
  receipt_kind: 'TypedReceiptAuditResult',
  proof_object_status: 'UNCHECKED',
  statement_fidelity_status: 'UNREVIEWED',
  statement_fidelity_checked: false,
  overall_status: 'OPEN_LOCUS',
  verdict: 'WEI',
  wall_bits: 0x05,
  formal_statement_sha256: null,
  wen_surface_bundle_sha256: null,
  reasons: ['SAMPLE_ONLY_NO_SECOND_CHECKER_PROOF', 'STATEMENT_REVIEW_RECEIPT_MISSING'],
};

const SAMPLE_REVIEW_RECEIPT = {
  schema: 'open-mirror-statement-review-receipt/v1',
  formal_statement_sha256: '0000000000000000000000000000000000000000000000000000000000000000',
  claim_sha256: '',
  target_declaration: 'sample.unassigned.target',
  medium: 'independent-human',
  reviewer: 'unassigned',
  verdict: 'UNREVIEWED',
  rationale: 'Replace with real review digest and preimage text to verify SHA-256 offline.',
  reviewed_at_utc: '2026-12-21T00:00:00Z',
  review_digest_sha256: '',
};

const utf8Decoder = new TextDecoder('utf-8', { fatal: true });
const utf8Encoder = new TextEncoder();

const invokers = {
  native: null,
  verdict: null,
  seed: null,
};

let dongSourceMode = 'gwen';

function $(id) {
  return document.getElementById(id);
}

function el(tag, attrs = {}, text = '') {
  const node = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (k === 'class') node.className = v;
    else node.setAttribute(k, String(v));
  }
  if (text !== '') node.textContent = text;
  return node;
}

function wallLabels(bits) {
  const raw = Number(bits ?? 0) & 0x0f;
  if (raw === 0) return ['理 (0x00)'];
  const out = [];
  for (const w of WALL_BITS) {
    if ((raw & w.bit) !== 0) {
      out.push(`${w.zh} (0x0${w.bit.toString(16)})`);
    }
  }
  return out;
}

function makeBadge(text, tone = '') {
  return el('span', { class: `wb-badge${tone ? ` is-${tone}` : ''}` }, text);
}

function setGlobalPreviewBadge(text, tone = 'warn') {
  const badge = $('badge-global-verdict');
  if (!badge) return;
  badge.className = `wb-badge is-${tone}`;
  badge.textContent = text;
}

function setWasmBadge(id, label, loaded, info = '') {
  const badge = $(id);
  if (!badge) return;
  if (loaded) {
    badge.className = 'wb-badge is-ok';
    badge.textContent = `${label}: 已加载${info ? ` (${info})` : ''}`;
  } else {
    badge.className = 'wb-badge is-warn';
    badge.textContent = `${label}: 未 · WASM 未加载`;
  }
}

function renderKv(container, pairs) {
  container.replaceChildren(
    ...pairs.map(([k, v]) => {
      const box = el('div', { class: 'wb-kv' });
      box.append(el('strong', {}, k), document.createTextNode(String(v)));
      return box;
    }),
  );
}

async function sha256Hex(text) {
  const data = utf8Encoder.encode(text);
  const digest = await crypto.subtle.digest('SHA-256', data);
  const bytes = new Uint8Array(digest);
  let hex = '';
  for (let i = 0; i < bytes.length; i += 1) {
    hex += bytes[i].toString(16).padStart(2, '0');
  }
  return hex;
}

function isSha256Hex(s) {
  return typeof s === 'string' && /^[0-9a-f]{64}$/.test(s);
}

function parseJsonStrict(text) {
  return JSON.parse(text);
}

async function loadOptionalWasm(key, filename, badgeId, label) {
  try {
    const resp = await fetch(`./dist/${filename}`);
    if (!resp.ok) {
      invokers[key] = null;
      setWasmBadge(badgeId, label, false);
      return false;
    }
    const bytes = new Uint8Array(await resp.arrayBuffer());
    await validateContractModule(bytes, { label: filename, strictExports: true });
    invokers[key] = await instantiateBufferModule(bytes, {
      label: filename,
      strictExports: true,
    });
    setWasmBadge(badgeId, label, true, `${bytes.length} B`);
    return true;
  } catch {
    invokers[key] = null;
    setWasmBadge(badgeId, label, false);
    return false;
  }
}

async function probeAllWasms() {
  await Promise.all([
    loadOptionalWasm('native', 'daoli_wen_native_wasm.wasm', 'badge-native-wasm', 'native-wasm'),
    loadOptionalWasm('verdict', 'daoli_verdict_wasm.wasm', 'badge-verdict-wasm', 'verdict-wasm'),
    loadOptionalWasm('seed', 'daoli_seed_wasm.wasm', 'badge-seed-wasm', 'seed-wasm'),
  ]);
  const airgapStatus = $('airgap-status');
  if (airgapStatus) {
    if (invokers.verdict || invokers.seed) {
      airgapStatus.textContent = `verdict=${invokers.verdict ? '就绪' : '未加载'} · seed=${invokers.seed ? '就绪' : '未加载'}`;
    } else {
      airgapStatus.textContent = '未 · WASM 未加载（请构建并运行 wen/web/copy_wasm.mjs）';
    }
  }
}

function invokeJson(key, op, payload) {
  const fn = invokers[key];
  if (!fn) {
    return {
      ok: false,
      verdict: 'WEI',
      verdict_zh: '未',
      code: 'WASM_NOT_LOADED',
      message: `未 · ${key}-wasm 未加载（无法在 JS 中伪造校验结论）`,
      wall_bits: 0x04,
    };
  }
  const body = typeof payload === 'string' ? payload : JSON.stringify(payload);
  const raw = fn(op, body);
  if (!raw || raw.length === 0) {
    return {
      ok: false,
      verdict: 'WEI',
      verdict_zh: '未',
      code: 'E-WASM-EMPTY',
      message: 'WASM returned empty frame',
      wall_bits: 0x04,
    };
  }
  return parseJsonStrict(utf8Decoder.decode(raw));
}

function selectView(view) {
  const views = ['wen', 'dong', 'airgap', 'mirror'];
  for (const name of views) {
    const tab = $(`tab-${name}`);
    const panel = $(`view-${name}`);
    const active = name === view;
    if (tab) tab.setAttribute('aria-selected', active ? 'true' : 'false');
    if (panel) panel.hidden = !active;
  }
}

function renderSpecimens() {
  const grid = $('specimens-grid');
  grid.replaceChildren(
    ...FROZEN_SPECIMENS.map((s) => {
      const link = el('a', {
        class: 'wb-specimen',
        href: `./${s.slug}.html`,
      });
      link.append(el('strong', {}, s.zh), el('span', {}, s.note));
      return link;
    }),
  );
}

function renderWallBadges(container, wallBits) {
  const bits = Number(wallBits ?? 0) & 0x0f;
  if (bits === 0) {
    container.append(makeBadge('壁: 理 (0x00)', 'ok'));
    return;
  }
  for (const label of wallLabels(bits)) {
    const tone = (bits & 0x04) !== 0 ? 'warn' : 'info';
    container.append(makeBadge(`壁: ${label}`, tone));
  }
}

function renderWenBundle(data) {
  $('wen-raw-json').textContent = JSON.stringify(data, null, 2);
  if (!data.ok || data.schema !== 'wen-general-bundle/v1') {
    $('wen-status').textContent = `${data.verdict_zh || '未'} · ${data.code || 'ERROR'}: ${data.message || ''}`;
    $('wen-bundle-summary').replaceChildren();
    $('wen-chapters').replaceChildren(el('div', { class: 'wb-row is-warn' }, data.message || data.code || '编译未完成'));
    $('wen-readings').replaceChildren();
    setGlobalPreviewBadge('未 · UNVERIFIED_PREVIEW [闻 0x04]', 'warn');
    return;
  }

  const chapters = Array.isArray(data.chapters) ? data.chapters : [];
  renderKv($('wen-bundle-summary'), [
    ['schema', data.schema],
    ['surface_conventions_sha256', data.surface_conventions_sha256 || ''],
    ['verbatim_source_sha256', data.verbatim_source_sha256 || ''],
    ['chapters', chapters.length],
  ]);

  $('wen-chapters').replaceChildren(
    ...chapters.map((ch) => {
      const row = el('div', { class: 'wb-row is-ok' });
      row.append(
        el('div', {}, `${ch.id} · ${ch.zh_label} (${ch.en_label}) · stratum=${ch.stratum}`),
        el('div', {}, `FaceId: ${ch.face_hex}`),
        el('div', {}, `RootId: ${ch.root_hex}`),
        el('div', {}, `wall_bits: 0x${Number(ch.wall_bits).toString(16).padStart(2, '0')} [${wallLabels(ch.wall_bits).join(', ')}] · dual_edition=${ch.dual_edition_verified}`),
      );
      return row;
    }),
  );

  const readingRows = [];
  for (const ch of chapters) {
    for (const r of ch.readings || []) {
      readingRows.push(
        el(
          'div',
          { class: `wb-row ${r.all_equivalent ? 'is-ok' : 'is-warn'}` },
          `[${ch.id}] 问读: ${r.total_groupings} 种断句, ${r.classes?.length ?? 0} 等价类, all_equivalent=${r.all_equivalent}`,
        ),
      );
    }
    for (const f of ch.fill_backs || []) {
      readingRows.push(
        el(
          'div',
          { class: `wb-row ${f.verified ? 'is-ok' : 'is-bad'}` },
          `[${ch.id}] 回填核对: ${f.theorem_name} (${f.orig_name} → ${f.gen_name}) verified=${f.verified}`,
        ),
      );
    }
  }
  $('wen-readings').replaceChildren(
    ...(readingRows.length ? readingRows : [el('div', { class: 'wb-row' }, '本稿无额外问读或回填记录')]),
  );
  $('wen-status').textContent = `已由 daoli_wen_native_wasm 编译 (${chapters.length} 篇)`;
  setGlobalPreviewBadge(`已检 · ${chapters.length} 篇 (wen-general-bundle/v1)`, 'ok');
}

export function renderWenCompare(data) {
  $('wen-raw-json').textContent = JSON.stringify(data, null, 2);
  const badges = $('wen-diff-badges');
  const list = $('wen-diff-list');
  badges.replaceChildren();
  list.replaceChildren();

  if (!data.ok || data.schema !== 'wen-bundle-comparison/v1') {
    badges.append(makeBadge(`未 · ${data.code || 'ERROR'}`, 'warn'));
    list.append(el('div', { class: 'wb-row is-warn' }, data.message || data.code || '对照未完成'));
    $('wen-status').textContent = `${data.verdict_zh || '未'} · ${data.code || 'ERROR'}`;
    return;
  }

  badges.append(
    makeBadge(`same_faces=${data.same_faces}`, data.same_faces ? 'info' : 'warn'),
    makeBadge(`same_roots=${data.same_roots}`, data.same_roots ? 'info' : 'warn'),
    makeBadge(
      `surface_equal=${data.surface_conventions_equal}`,
      data.surface_conventions_equal ? 'ok' : 'bad',
    ),
  );
  if (data.kernel_identical_but_surface_divergent) {
    badges.append(makeBadge('G2 警告: 同核异表', 'bad'));
    list.append(
      el(
        'div',
        { class: 'wb-row is-bad' },
        '检测到 G2 表面漂移。两稿的 FaceId 与 RootId 完全相同，表面约定不同。',
      ),
    );
  }
  const diffs = [
    ...(data.notation_diffs || []),
    ...(data.precedence_diffs || []),
    ...(data.rule_diffs || []),
    ...(data.implicit_diffs || []),
    ...(data.import_diffs || []),
  ];
  for (const d of diffs) {
    list.append(el('div', { class: 'wb-row is-warn' }, d));
  }
  if (data.same_faces === false || data.same_roots === false) {
    list.append(el('div', { class: 'wb-row is-warn' }, '两稿核指纹不同，请核对各篇的 FaceId 与 RootId。'));
  } else if (data.same_faces === true && data.same_roots === true
    && data.surface_conventions_equal === true && !diffs.length) {
    list.append(el('div', { class: 'wb-row is-ok' }, '表面约定与核指纹一致（未见 G2 漂移）'));
  }
  $('wen-status').textContent = data.kernel_identical_but_surface_divergent
    ? 'G2 警告：核同而表面约定分歧'
    : 'Op 2 对照完成';
}

function renderWenDefComparison(data) {
  $('wen-raw-json').textContent = JSON.stringify(data, null, 2);
  const badges = $('wen-diff-badges');
  const list = $('wen-diff-list');
  badges.replaceChildren();
  list.replaceChildren();

  if (!data.ok || data.schema !== 'wen-def-comparison/v1') {
    badges.append(makeBadge(`未 · ${data.code || 'ERROR'}`, 'warn'));
    list.append(el('div', { class: 'wb-row is-warn' }, data.message || data.code || '定义比较未完成'));
    $('wen-status').textContent = `${data.verdict_zh || '未'} · ${data.code || 'ERROR'}`;
    return;
  }

  const tone = data.verdict === 'DING' ? 'ok' : data.verdict === 'BEI' ? 'bad' : 'warn';
  badges.append(
    makeBadge(`${data.verdict_zh || VERDICT_ZH[data.verdict] || '未'} · ${data.verdict}`, tone),
    makeBadge(`subkind=${data.subkind}`, tone),
  );
  if (data.subkind === 'AgreedOnSamplesOnly') {
    list.append(
      el(
        'div',
        { class: 'wb-row is-warn' },
        `仅在有限样例 (${data.tested_count}) 上一致，严格标记为 未 (WEI)，绝不冒充 定 (DING) 或 缺 (QUE)！`,
      ),
    );
  } else if (data.subkind === 'WitnessedDivergence') {
    list.append(
      el(
        'div',
        { class: 'wb-row is-bad' },
        `见证反例 witness=${data.witness}: lhs=${data.lhs_whnf} ≠ rhs=${data.rhs_whnf}`,
      ),
    );
  } else if (data.subkind === 'DefinitionallyEquivalent') {
    list.append(
      el('div', { class: 'wb-row is-ok' }, `${data.name_a} ≡ ${data.name_b} (定义等价)`),
    );
  } else {
    list.append(
      el(
        'div',
        { class: 'wb-row is-warn' },
        `未决 sample=${data.sample || ''}: lhs=${data.lhs_whnf || ''} vs rhs=${data.rhs_whnf || ''}`,
      ),
    );
  }
  $('wen-status').textContent = `Op 3 定义比较: ${data.verdict_zh || data.verdict} (${data.subkind})`;
}

function renderDongReport(data) {
  $('dong-raw-json').textContent = JSON.stringify(data, null, 2);
  const badges = $('dong-verdict-badges');
  const checkedList = $('dong-checked-list');
  const teleList = $('dong-telescope');
  const oblList = $('dong-obligations');
  badges.replaceChildren();
  checkedList.replaceChildren();
  teleList.replaceChildren();
  oblList.replaceChildren();

  if (!data.ok || data.schema !== 'wen-dong-report/v1') {
    badges.append(makeBadge(`未 · ${data.code || 'ERROR'}`, 'warn'));
    renderWallBadges(badges, data.wall_bits ?? 0x04);
    checkedList.append(el('div', { class: 'wb-row is-warn' }, data.message || data.code || '分析未完成'));
    $('dong-status').textContent = `${data.verdict_zh || '未'} · ${data.code || 'ERROR'}`;
    return;
  }

  const tone = data.verdict === 'DING' && data.recheck_ok ? 'ok' : data.verdict === 'BEI' ? 'bad' : 'warn';
  badges.append(
    makeBadge(`${data.verdict_zh} · ${data.verdict}`, tone),
    makeBadge(`recheck_ok=${Boolean(data.recheck_ok)}`, data.recheck_ok ? 'ok' : 'bad'),
  );
  if (data.source_kind) {
    badges.append(makeBadge(`source=${data.source_kind}`, 'info'));
  }
  if (data.item) {
    renderWallBadges(badges, data.item.wall_bits);
    setGlobalPreviewBadge(
      `${data.verdict_zh} · ${data.verdict} (recheck=${Boolean(data.recheck_ok)})`,
      tone,
    );
  }

  for (const c of data.checked || []) {
    checkedList.append(
      el(
        'div',
        { class: 'wb-row is-ok' },
        `Checked face=${c.face_hex.slice(0, 16)}… root=${c.root_hex.slice(0, 16)}… wall=0x${Number(c.wall_bits).toString(16).padStart(2, '0')} [${(c.walls || []).join(',') || '理'}] stratum=${c.stratum} held=${c.held}`,
      ),
    );
  }
  if (!(data.checked || []).length) {
    checkedList.append(el('div', { class: 'wb-row is-warn' }, '无可执行见证（仅保留义务清单）'));
  }

  for (const e of data.telescope?.entries || []) {
    teleList.append(
      el(
        'div',
        { class: 'wb-row' },
        `#${e.index} ${e.name || '(anon)'} [${e.kind}] deps=[${(e.deps || []).join(',')}] : ${e.ty_repr}`,
      ),
    );
  }
  if (data.telescope?.conclusion_repr) {
    teleList.append(el('div', { class: 'wb-row is-info' }, `⊢ ${data.telescope.conclusion_repr}`));
  }

  for (const h of data.drop?.holes || []) {
    oblList.append(
      el(
        'div',
        { class: 'wb-row is-warn' },
        `Hole path=[${(h.site_path || []).join(',')}] term=${h.term_repr} : ${h.ty_repr || '?'}`,
      ),
    );
  }
  for (const o of data.obligations || []) {
    oblList.append(
      el(
        'div',
        { class: 'wb-row is-warn' },
        `Obligation [${o.kind}] source=${o.source} ${o.name ? `(${o.name}) ` : ''}: ${o.ty_repr}`,
      ),
    );
  }
  if (!oblList.childNodes.length) {
    oblList.append(el('div', { class: 'wb-row is-ok' }, '无剩余义务或空洞'));
  }
  $('dong-status').textContent = `Op 4 完成: ${data.verdict_zh} (${data.verdict})${data.drop ? ` · drop=#${data.drop.dropped} (${data.drop.class})` : ''}`;
}

function runAirgap(key, op, payload) {
  const badges = $('airgap-badges');
  badges.replaceChildren();
  const res = invokeJson(key, op, payload);
  $('airgap-raw-json').textContent = JSON.stringify(res, null, 2);
  if (!res.ok) {
    badges.append(makeBadge(`未 · ${res.code || 'WASM_NOT_LOADED'}`, 'warn'));
    renderWallBadges(badges, res.wall_bits ?? 0x04);
    $('airgap-status').textContent = res.message || res.code || 'WASM 未加载';
    return;
  }
  badges.append(
    makeBadge(`${key}-wasm ok=true`, 'ok'),
    makeBadge(`zero_imports=${Boolean(res.zero_imports)}`, res.zero_imports ? 'info' : 'warn'),
    makeBadge(`zero_floats=${Boolean(res.zero_floats)}`, res.zero_floats ? 'info' : 'warn'),
  );
  if (res.derived_verdict_code !== undefined) {
    badges.append(makeBadge(`verdict_code=${res.derived_verdict_code}`, 'info'));
  }
  if (res.check_cut_mask !== undefined) {
    badges.append(
      makeBadge(`cut_mask=${res.check_cut_mask}`, res.check_cut_mask ? 'ok' : 'bad'),
      makeBadge(`taint_path=${res.check_taint_path}`, res.check_taint_path ? 'ok' : 'bad'),
    );
  }
  $('airgap-status').textContent = `${key}-wasm Op ${op} 已返回`;
}

async function inspectMirrorReceipt() {
  const badges = $('mirror-badges');
  const axes = $('mirror-axes');
  const checks = $('mirror-checks');
  badges.replaceChildren();
  axes.replaceChildren();
  checks.replaceChildren();

  let doc;
  try {
    doc = parseJsonStrict($('mirror-json').value);
  } catch (err) {
    badges.append(makeBadge('未 · INVALID_JSON', 'bad'));
    checks.append(el('div', { class: 'wb-row is-bad' }, `JSON 解析失败: ${err.message}`));
    $('mirror-status').textContent = 'JSON 解析失败';
    return;
  }

  const kind =
    doc.receipt_kind === 'TypedReceiptAuditResult'
      ? 'TypedReceiptAuditResult'
      : doc.schema === 'open-mirror-statement-review-receipt/v1'
        ? 'StatementReviewReceipt'
        : doc.receipt_id !== undefined
          ? 'CheckedReceipt'
          : 'UnknownReceipt';

  const proofStatus = doc.proof_object_status ?? (doc.verified === true ? 'VERIFIED_CLAIMED' : 'UNCHECKED');
  const fidelityStatus =
    doc.statement_fidelity_status ??
    (kind === 'StatementReviewReceipt' ? doc.verdict || 'UNREVIEWED' : 'UNREVIEWED');
  const rawVerdict = doc.verdict || 'WEI';
  const verdictZh = VERDICT_ZH[rawVerdict] || '未';
  const wallBits = Number(doc.wall_bits ?? 0x04) & 0x0f;

  badges.append(
    makeBadge(kind, 'info'),
    makeBadge(`${verdictZh} · ${rawVerdict}`, rawVerdict === 'BEI' ? 'bad' : 'warn'),
  );
  renderWallBadges(badges, wallBits);

  renderKv(axes, [
    ['proof_object_status (正交轴 A)', proofStatus],
    ['statement_fidelity_status (正交轴 B)', fidelityStatus],
    ['verdict (四态裁决)', `${verdictZh} · ${rawVerdict}`],
    ['wall_bits (四位壁位)', `0x${wallBits.toString(16).padStart(2, '0')} [${wallLabels(wallBits).join(', ')}]`],
    ['formal_statement_sha256', doc.formal_statement_sha256 || 'none'],
    ['wen_surface_bundle_sha256', doc.wen_surface_bundle_sha256 || 'none'],
  ]);

  checks.append(
    el(
      'div',
      { class: 'wb-row is-warn' },
      '提示：浏览器仅做离线结构与 SHA-256 摘要校验，不凭 JSON 自报字段升级为内核级 DING/GROUNDED。',
    ),
  );

  const preimage = $('mirror-preimage').value;
  if (preimage.length > 0 && typeof crypto !== 'undefined' && crypto.subtle) {
    const computed = await sha256Hex(preimage);
    const targets = [
      ['claim_sha256', doc.claim_sha256 ?? doc.details?.claim_sha256],
      ['digest_sha256', doc.digest_sha256],
      ['formal_statement_sha256', doc.formal_statement_sha256],
    ];
    let matchedAny = false;
    for (const [field, expected] of targets) {
      if (!isSha256Hex(expected)) continue;
      const ok = expected === computed;
      if (ok) matchedAny = true;
      checks.append(
        el(
          'div',
          { class: `wb-row ${ok ? 'is-ok' : 'is-bad'}` },
          `SHA-256(${field}): ${ok ? 'MATCH' : 'MISMATCH'} (computed=${computed.slice(0, 16)}…)`,
        ),
      );
    }
    if (!matchedAny) {
      checks.append(
        el(
          'div',
          { class: 'wb-row' },
          `离线计算 SHA-256 = ${computed}（回执中无匹配的 64 位小写 hex 目标）`,
        ),
      );
    }
  } else {
    checks.append(
      el('div', { class: 'wb-row' }, '未提供原文 preimage；跳过本地 SHA-256 比对。'),
    );
  }

  $('mirror-status').textContent = `已检视 ${kind}（保持未升级状态）`;
}

function wireEvents() {
  for (const name of ['wen', 'dong', 'airgap', 'mirror']) {
    $(`tab-${name}`).addEventListener('click', () => selectView(name));
  }

  const drawer = $('specimens-drawer');
  const toggleBtn = $('btn-specimens');
  toggleBtn.addEventListener('click', () => {
    const nextHidden = !drawer.hidden;
    drawer.hidden = nextHidden;
    toggleBtn.setAttribute('aria-expanded', nextHidden ? 'false' : 'true');
  });
  $('btn-specimens-close').addEventListener('click', () => {
    drawer.hidden = true;
    toggleBtn.setAttribute('aria-expanded', 'false');
  });

  $('btn-wen-load-g2').addEventListener('click', () => {
    $('wen-source-a').value = SAMPLE_G2_A;
    $('wen-source-b').value = SAMPLE_G2_B;
    $('wen-status').textContent = '已载入 G2 漂移示例';
  });
  $('btn-wen-load-g7').addEventListener('click', () => {
    $('wen-source-a').value = SAMPLE_G7;
    $('wen-source-b').value = '';
    $('wen-def-a').value = '倍甲';
    $('wen-def-b').value = '倍乙';
    $('wen-def-samples').value = '[["0"],["2"]]';
    $('wen-status').textContent = '已载入 G7 样例示例（0 与 2 一致，1 分歧）';
  });
  $('btn-wen-compile').addEventListener('click', () => {
    const res = invokeJson('native', 1, { source: $('wen-source-a').value });
    renderWenBundle(res);
  });
  $('btn-wen-compare').addEventListener('click', () => {
    const res = invokeJson('native', 2, {
      source_a: $('wen-source-a').value,
      source_b: $('wen-source-b').value,
    });
    renderWenCompare(res);
  });
  $('btn-wen-cmp-defs').addEventListener('click', () => {
    let samples = [];
    try {
      samples = parseJsonStrict($('wen-def-samples').value || '[]');
    } catch (err) {
      $('wen-status').textContent = `样例 JSON 无效: ${err.message}`;
      return;
    }
    const res = invokeJson('native', 3, {
      source_a: $('wen-source-a').value,
      source_b: $('wen-source-b').value,
      name_a: $('wen-def-a').value.trim(),
      name_b: $('wen-def-b').value.trim(),
      samples,
    });
    renderWenDefComparison(res);
  });

  function buildDongPayload(dropEntryOverride = undefined) {
    const payload = {
      fuel: Number($('dong-fuel').value || 5000000),
    };
    if (dongSourceMode === 'gwen') {
      payload.gwen_source = $('dong-wenz').value;
    } else {
      payload.wenz_source = $('dong-wenz').value;
    }
    const itemName = $('dong-item').value.trim();
    if (itemName) payload.item_name = itemName;
    if (dropEntryOverride !== undefined) {
      payload.drop_entry = dropEntryOverride;
    } else {
      const rawDrop = $('dong-drop-idx').value.trim();
      if (rawDrop !== '') payload.drop_entry = Number(rawDrop);
    }
    return payload;
  }

  function setDongMode(mode) {
    dongSourceMode = mode === 'wenz' ? 'wenz' : 'gwen';
    $('btn-dong-mode-gwen').setAttribute('aria-pressed', dongSourceMode === 'gwen' ? 'true' : 'false');
    $('btn-dong-mode-wenz').setAttribute('aria-pressed', dongSourceMode === 'wenz' ? 'true' : 'false');
    $('dong-source-label').textContent =
      dongSourceMode === 'gwen'
        ? '.gwen 通用文源码（经 GeneralSession 编译后交 Store::lin / recheck_twin 复核）'
        : '.wenz 单元源码（仅使用本机 Store::lin / recheck_twin 复核）';
    $('dong-wenz').value = dongSourceMode === 'gwen' ? SAMPLE_DONG_GWEN : SAMPLE_DONG_WENZ;
    $('dong-status').textContent = `已切换至 .${dongSourceMode} 模式`;
  }

  $('btn-dong-mode-gwen').addEventListener('click', () => setDongMode('gwen'));
  $('btn-dong-mode-wenz').addEventListener('click', () => setDongMode('wenz'));

  $('btn-dong-drop-idle').addEventListener('click', () => {
    $('dong-wenz').value = dongSourceMode === 'gwen' ? SAMPLE_DONG_GWEN : SAMPLE_DONG_WENZ;
    $('dong-drop-idx').value = '3';
    renderDongReport(invokeJson('native', 4, buildDongPayload(3)));
  });
  $('btn-dong-drop-used').addEventListener('click', () => {
    $('dong-wenz').value = dongSourceMode === 'gwen' ? SAMPLE_DONG_GWEN : SAMPLE_DONG_WENZ;
    $('dong-drop-idx').value = '2';
    renderDongReport(invokeJson('native', 4, buildDongPayload(2)));
  });
  $('btn-dong-drop-stmt').addEventListener('click', () => {
    $('dong-wenz').value = dongSourceMode === 'gwen' ? SAMPLE_DONG_GWEN : SAMPLE_DONG_WENZ;
    $('dong-drop-idx').value = '0';
    renderDongReport(invokeJson('native', 4, buildDongPayload(0)));
  });
  $('btn-dong-run').addEventListener('click', () => {
    renderDongReport(invokeJson('native', 4, buildDongPayload()));
  });

  $('btn-airgap-verdict').addEventListener('click', () => {
    try {
      runAirgap('verdict', 1, parseJsonStrict($('airgap-verdict-json').value));
    } catch (err) {
      $('airgap-status').textContent = `输入 JSON 无效: ${err.message}`;
    }
  });
  $('btn-airgap-cert').addEventListener('click', () => {
    try {
      runAirgap('verdict', 2, parseJsonStrict($('airgap-verdict-json').value));
    } catch (err) {
      $('airgap-status').textContent = `输入 JSON 无效: ${err.message}`;
    }
  });
  $('btn-airgap-seed').addEventListener('click', () => {
    runAirgap('seed', 0, $('airgap-seed-input').value);
  });
  $('btn-airgap-reload').addEventListener('click', () => {
    probeAllWasms();
  });

  $('btn-mirror-sample-checked').addEventListener('click', () => {
    $('mirror-json').value = JSON.stringify(SAMPLE_CHECKED_RECEIPT, null, 2);
  });
  $('btn-mirror-sample-audit').addEventListener('click', () => {
    $('mirror-json').value = JSON.stringify(SAMPLE_AUDIT_RESULT, null, 2);
  });
  $('btn-mirror-sample-review').addEventListener('click', () => {
    $('mirror-json').value = JSON.stringify(SAMPLE_REVIEW_RECEIPT, null, 2);
  });
  $('btn-mirror-inspect').addEventListener('click', () => {
    inspectMirrorReceipt();
  });
}

function init() {
  $('wen-source-a').value = SAMPLE_G2_A;
  $('wen-source-b').value = SAMPLE_G2_B;
  dongSourceMode = 'gwen';
  $('dong-wenz').value = SAMPLE_DONG_GWEN;
  $('airgap-verdict-json').value = JSON.stringify(SAMPLE_VERDICT_INPUT, null, 2);
  $('mirror-json').value = JSON.stringify(SAMPLE_AUDIT_RESULT, null, 2);
  renderSpecimens();
  wireEvents();
  probeAllWasms();
}

if (typeof document !== 'undefined') init();
