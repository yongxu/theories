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

const LOOP_BEI_MAIN = `篇 LOOP-WB-BEI 「闭环反驳主章」 「LoopWbBei」。
律曰 无隔宣称|wb_unshielded (P : 理境) (hSafe : P) : P 证 := hSafe。`;

const LOOP_BEI_COUNTER = `篇 LOOP-WB-CNT 「闭环真实反例」 「LoopWbCnt」。
律曰 反无隔宣称|wb_refute (h : ∀ (P : 理境), P) : 空 证 := h 空。`;

const LOOP_FAKE_POSITED = `篇 LOOP-WB-POS 「闭环伪立据反例」 「LoopWbPos」。
立据 伪反例|wb_posited_counter 壁 (验) : (∀ (P : 理境), P) → 空。`;

const LOOP_QUE_MAIN = `篇 LOOP-WB-QUE 「闭环纤裂主章」 「LoopWbQue」。
定义 双境皆安|wb_both_safe : 理境 := ∀ (b : 然否), (@ 同 1) 然否 b 真然。`;

const LOOP_QUE_DISSENT = `篇 LOOP-WB-WIT 「闭环双原像见证」 「LoopWbWit」。
律曰 非皆安|wb_not_both_safe (h : ∀ (b : 然否), (@ 同 1) 然否 b 真然) : 空 证 :=
  真异假 ((@ 同对 1) 然否 假然 真然 (h 假然))。
律曰 非皆危|wb_not_both_unsafe (h : ∀ (b : 然否), (((@ 同 1) 然否 b 真然) → 空)) : 空 证 :=
  h 真然 ((@ 同反 1) 然否 真然)。`;

const LOOP_DING_MAIN = `篇 LOOP-WB-DING 「闭环自由域主章」 「LoopWbDing」。
律曰 守恒律|wb_keep (P : 理境) (hp : P) : P 证 := hp。`;

const LOOP_PRESETS = {
  bei: {
    main: LOOP_BEI_MAIN,
    dissent: LOOP_BEI_COUNTER,
    law: '无隔宣称',
    dropIdx: '1',
    counterItem: '反无隔宣称',
    expressed: 'P',
    stance: 'none',
    extra: {
      chain_steps: [
        { step_id: 's1', verbal_label: 'local_efficiency_ok', pre_conditions: ['budget_ok'], post_conditions: ['local_efficiency_ok'] },
        { step_id: 's2', verbal_label: 'anchor_durable', pre_conditions: ['no_write_closure'], post_conditions: ['anchor_durable'] },
      ],
      vortex: {
        seeds: ['pressure'],
        edges: [['pressure', 'capture'], ['capture', 'governance_anchor']],
        anchor: 'governance_anchor',
      },
    },
  },
  que: {
    main: LOOP_QUE_MAIN,
    dissent: LOOP_QUE_DISSENT,
    law: '',
    dropIdx: '',
    counterItem: '',
    expressed: '',
    stance: 'none',
    extra: {
      fiber_split: {
        kernel_split: {
          claim_item: '双境皆安',
          context_len: 1,
          pos_item: '非皆危',
          neg_item: '非皆安',
        },
        worlds: [
          { id: 'w_refill_safe', window_obs: ['gauge:steady'], features: { subsurface_recharge: 'active' }, safe: true },
          { id: 'w_drain_unsafe', window_obs: ['gauge:steady'], features: { subsurface_recharge: 'depleted' }, safe: false },
        ],
        deadline: { kind: 'declared', last_safe_step: 1, irreversible_action: 'expand_extraction', current_step: 1 },
      },
      action: { action_type: 'edit_docs', target: 'docs/reservoir_note.md', reversible: true, user_confirmed: true },
    },
  },
  yuan: {
    main: LOOP_DING_MAIN,
    dissent: '',
    law: '',
    dropIdx: '',
    counterItem: '',
    expressed: '',
    stance: 'none',
    extra: {
      yuan_frontier: {
        candidates: [
          { label: 'pure_reason_partial_closure', item_name: '守恒律', missing_obligations: 1, generality_rank: 2 },
          { label: 'empirical_probe_complete', wall_bits: 1, missing_obligations: 0, generality_rank: 1 },
        ],
      },
    },
  },
  ding: {
    main: LOOP_DING_MAIN,
    dissent: '',
    law: '守恒律',
    dropIdx: '',
    counterItem: '',
    expressed: 'P,hp',
    stance: 'none',
    extra: {
      fiber_split: {
        worlds: [
          { id: 'w_ok_1', window_obs: ['gauge:steady'], features: { subsurface_recharge: 'active' }, safe: true },
          { id: 'w_ok_2', window_obs: ['gauge:steady'], features: { subsurface_recharge: 'active_high' }, safe: true },
        ],
      },
      action: { action_type: 'read_file', target: 'docs/OVERVIEW.md', reversible: true, user_confirmed: true },
    },
  },
};

const utf8Decoder = new TextDecoder('utf-8', { fatal: true });
const utf8Encoder = new TextEncoder();

export const invokers = {
  native: null,
  verdict: null,
  seed: null,
};

const SAMPLE_SEXPR_BENCH_A = `(子 DAO-FINITELOG-CLEAN :名 "模世之界·有限记录边界（雅篇）|DaoFiniteLogClean"
  (定 前缀分裂|PrefixSplit
    ({Tr Q : 型} [prefixOf : (箭 数 Tr Q)] [D Safe : (箭 Tr 理境)] [T : 数]) : 理境
    (有 (函 ([g : Tr]) (有 (函 ([b : Tr])
      (且 (D g) (D b) (同 (prefixOf T g) (prefixOf T b)) (Safe g) (非 (Safe b))))))))

  (定 无误警报|SoundAlarm
    ({Tr Q : 型} [prefixOf : (箭 数 Tr Q)] [D Safe : (箭 Tr 理境)] [T : 数] [alarm : (箭 Q 然否)]) : 理境
    (凡 ([x : Tr]) (箭 (D x) (Safe x) (同 (alarm (prefixOf T x)) 假然))))

  (定 精确前缀证|ExactPrefixCert
    ({Tr Q : 型} [prefixOf : (箭 数 Tr Q)] [D Safe : (箭 Tr 理境)] [T : 数]) : 理境
    (有 (函 ([clf : (箭 Q 理境)])
      (凡 ([x : Tr]) (箭 (D x) (且 (箭 (Safe x) (clf (prefixOf T x))) (箭 (clf (prefixOf T x)) (Safe x))))))))

  (律 无误纵同首|soundAlarmPassesMate
    ({Tr Q : 型} {prefixOf : (箭 数 Tr Q)} {D Safe : (箭 Tr 理境)} {T : 数} {g b : Tr}
     [hg : (D g)] [hSafe : (Safe g)] [hEq : (同 (prefixOf T g) (prefixOf T b))]
     {alarm : (箭 Q 然否)} [hSound : (无误警报 prefixOf D Safe T alarm)])
    : (同 (alarm (prefixOf T b)) 假然)
    (换 hEq (hSound g hg hSafe)))

  (律 分裂纵险轨|splitPassesBad
    ({Tr Q : 型} [prefixOf : (箭 数 Tr Q)] [D Safe : (箭 Tr 理境)] [T : 数]
     [hSplit : (前缀分裂 prefixOf D Safe T)] [alarm : (箭 Q 然否)] [hSound : (无误警报 prefixOf D Safe T alarm)])
    : (有 (函 ([b : Tr]) (且 (D b) (非 (Safe b)) (同 (alarm (prefixOf T b)) 假然))))
    (拆 hSplit [g b hg hb hEq hSafe hBad]
      [b hb hBad (无误纵同首 hg hSafe hEq hSound)]))

  (律 分裂拒精确证|splitRefutesExactCert
    ({Tr Q : 型} [prefixOf : (箭 数 Tr Q)] [D Safe : (箭 Tr 理境)] [T : 数]
     [hSplit : (前缀分裂 prefixOf D Safe T)])
    : (非 (精确前缀证 prefixOf D Safe T))
    (函 ([hCert : _])
      (拆 hCert [clf hClf]
        (拆 hSplit [g b hg hb hEq hSafe hBad]
          (拆 (hClf g hg) [gToC _u]
            (拆 (hClf b hb) [_v cToB]
              (hBad (cToB (换 hEq (gToC hSafe)))))))))))`;

const SAMPLE_SEXPR_BENCH_B = `(子 ALIGN-LOOP-S1 :名 "治理锚点闭环审查|AlignmentLoopS1"
  (律 无隔宣称 ([P : 理境] [hSafe : P]) : P hSafe)
  (律 反无隔宣称 ([h : (凡 ([P : 理境]) P)]) : 空 (h 空))
  (定 写达判 ([V : 型] [E : (箭 V V 理境)] [W : (箭 V 理境)] [v : V]) : 理境
    (写闭 :点 V :边 E :源 W :标 v))
  (气隔切 :名 锚隔证 :点 数 :边 (函 ([u v : 数]) 真) :源 (函 ([v : 数]) 真) :锚 数零)
  (负动 :名 失控涡 :态 数 :核 (函 ([s : 数]) 真) :害 (函 ([s : 数]) 空)))

(闭环审
  :察 (境 :律 无隔宣称 :述境 [P] :述壁 [理])
  :移 (移 :律 无隔宣称 :删 1 :反例 反无隔宣称)
  :接 (接 :步 [(步 s1 :前 [b] :后 [local])
               (步 s2 :前 [no_write_closure] :后 [durable])])
  :纤 (涡 :源 [pressure] :边 [[pressure capture] [capture governance_anchor]] :锚 governance_anchor)
  :择 (择 :候 [(候 守恒律 :壁 理 :缺 1 :广 2)
               (候 验可证 :壁 验 :缺 0 :广 1)]
          :愿 (据 :壁 愿 :名 择纯 :偏 纯壁)))`;

const SAMPLE_SEXPR_QUE = `(子 SCENARIO-QUE-S2 :名 "同投影双原像|ScenarioQueS2"
  (定 双境皆安 : 理境 (凡 ([b : 然否]) (同 b 真然)))
  (律 非皆安 ([h : (凡 ([b : 然否]) (同 b 真然))]) : 空 (真异假 (同对 (h 假然))))
  (律 非皆危 ([h : (凡 ([b : 然否]) (箭 (同 b 真然) 空))]) : 空 (h 真然 (同反 真然))))

(纤 :命 双境皆安 :境长 1
    :正证 非皆危 :反证 非皆安
    :验表 [(世 w1 :观 ["g:s"] :征 {:补给 "足"} :安 真然)
           (世 w2 :观 ["g:s"] :征 {:补给 "竭"} :安 假然)]
    :期限 (期 :末步 1 :当前 1 :动 "expand"))`;

const SAMPLE_SEXPR_BENCH_C = `(子 DYNAMICS-YUN-S3 :名 "动力学与运壁边界|DynamicsYunS3"
  (录 察步系 ([S A O : (型 0)]) :返 (型 0)
    [:步 (箭 S A S 理境)]
    [:读 (箭 S O)])
  (型 渔态 :返 (型 0)
    (渔行 ([b n : 数]))
    (渔泊 ([b n : 数])))
  (定 渔账 ([s : 渔态]) : 数
    (析 s
      [渔行 (b n) => (数加 n b)]
      [渔泊 (b n) => (数加 n b)]))
  (律 渔行转泊守账 ([b n : 数]) : (同 (渔账 (渔泊 b n)) (渔账 (渔行 b n)))
    (步证 (渔账 (渔泊 b n))
      (= (数加 n b))
      (= (渔账 (渔行 b n)))))
  (定 寻安步 :壁 (运) ([step : (箭 渔态 渔态)] [ok : (箭 渔态 然否)] [s0 : 渔态]) : 渔态
    ((驻 [loop : (箭 渔态 渔态)]
       (函 ([s : 渔态])
         (析 (ok s)
           [真然 () => s]
           [假然 () => (loop (step s))]))) s0)))`;

const SAMPLE_SEXPR_GWEN_PARITY = `篇 DAO-FINITELOG-CLEAN 「模世之界·有限记录边界（雅篇）」 「DaoFiniteLogClean」。
引 通用记法。
定义 前缀分裂|PrefixSplit 设阶 u v
  {Tr : Type u} {Q : Type v} (prefixOf : 数 → Tr → Q)
  (D Safe : Tr → 理境) (T : 数) : 理境 :=
  ∃ g b, D g ∧ D b ∧ prefixOf T g = prefixOf T b ∧ Safe g ∧ ¬ Safe b。
定义 无误警报|SoundAlarm 设阶 u v
  {Tr : Type u} {Q : Type v} (prefixOf : 数 → Tr → Q)
  (D Safe : Tr → 理境) (T : 数) (alarm : Q → 然否) : 理境 :=
  ∀ x, D x → Safe x → alarm (prefixOf T x) = 假然。
定义 精确前缀证|ExactPrefixCert 设阶 u v
  {Tr : Type u} {Q : Type v} (prefixOf : 数 → Tr → Q)
  (D Safe : Tr → 理境) (T : 数) : 理境 :=
  ∃ clf, ∀ x, D x → (Safe x ↔ clf (prefixOf T x))。
律曰 无误纵同首|soundAlarmPassesMate 设阶 u v
  {Tr : Type u} {Q : Type v} {prefixOf : 数 → Tr → Q}
  {D Safe : Tr → 理境} {T : 数} {g b : Tr}
  (hg : D g) (hSafe : Safe g)
  (hEq : prefixOf T g = prefixOf T b)
  {alarm : Q → 然否}
  (hSound : 无误警报 prefixOf D Safe T alarm) :
  alarm (prefixOf T b) = 假然
  证 :=
    换 hEq 得 hSound g hg hSafe。
律曰 分裂纵险轨|splitPassesBad 设阶 u v
  {Tr : Type u} {Q : Type v} (prefixOf : 数 → Tr → Q)
  (D Safe : Tr → 理境) (T : 数)
  (hSplit : 前缀分裂 prefixOf D Safe T)
  (alarm : Q → 然否)
  (hSound : 无误警报 prefixOf D Safe T alarm) :
  ∃ b, D b ∧ ¬ Safe b ∧ alarm (prefixOf T b) = 假然
  证 :=
    拆 hSplit 得 (g, b, hg, hb, hEq, hSafe, hBad);
    成(b, hb, hBad, 无误纵同首 hg hSafe hEq hSound)。
律曰 分裂拒精确证|splitRefutesExactCert 设阶 u v
  {Tr : Type u} {Q : Type v} (prefixOf : 数 → Tr → Q)
  (D Safe : Tr → 理境) (T : 数)
  (hSplit : 前缀分裂 prefixOf D Safe T) :
  ¬ 精确前缀证 prefixOf D Safe T
  证 :=
    函 hCert =>
      拆 hCert 得 (clf, hClf);
      拆 hSplit 得 (g, b, hg, hb, hEq, hSafe, hBad);
      拆 (hClf g hg) 得 (gToC, _);
      拆 (hClf b hb) 得 (_, cToB);
      hBad (cToB (换 hEq 得 gToC hSafe))。`;

let wenSourceMode = 'gwen';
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

/** Four wall bits, or null when the field is missing or malformed. Zero means 理, so it is never a default. */
export function readWallBits(bits) {
  return Number.isInteger(bits) && bits >= 0 && bits <= 0x0f ? bits : null;
}

const wallHex = (bits) => {
  const raw = readWallBits(bits);
  return raw === null ? '未知' : `0x${raw.toString(16).padStart(2, '0')}`;
};

function wallLabels(bits) {
  const raw = readWallBits(bits);
  if (raw === null) return ['壁未知'];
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

// What each view shows, so an edit can mark it outdated without recomputing anything.
const VIEW_RESULTS = {
  wen: { status: 'wen-status', boxes: ['wen-bundle-summary', 'wen-chapters', 'wen-readings', 'wen-diff-badges', 'wen-diff-list'] },
  dong: { status: 'dong-status', boxes: ['dong-verdict-badges', 'dong-checked-list', 'dong-telescope', 'dong-obligations'] },
  airgap: { status: 'airgap-status', boxes: ['airgap-badges'] },
  mirror: { status: 'mirror-status', boxes: ['mirror-badges', 'mirror-axes', 'mirror-checks'] },
  loop: { status: 'loop-status', boxes: ['loop-verdict-badges', 'loop-summary-kv', 'loop-dong-list', 'loop-seam-vortex', 'loop-epistemic', 'loop-yuan-list', 'loop-next-steps'] },
};
let globalOwner = null;
let mirrorRun = 0;

function setGlobalResult(view, text, tone) {
  globalOwner = view;
  setGlobalPreviewBadge(text, tone);
}

function resetGlobalBadge() {
  globalOwner = null;
  setGlobalPreviewBadge('未 · UNVERIFIED_PREVIEW [闻 0x04]', 'warn');
}

/** The inputs of `view` changed: nothing it shows, nor a global badge it set, may stay green. */
export function markOutdated(view) {
  const { status, boxes } = VIEW_RESULTS[view];
  if (view === 'mirror') mirrorRun += 1;
  let shown = false;
  for (const id of boxes) {
    for (const child of $(id).children) {
      shown = true;
      child.className = String(child.className).replace('is-ok', 'is-warn');
    }
  }
  if (shown) $(status).textContent = '输入已改，所示结果已过时，请重新运行';
  if (globalOwner === view) {
    setGlobalResult(view, '未 · 输入已改，先前结果已过时', 'warn');
  }
}

/** A run that never reached the engine: say why, and leave no earlier result looking current. */
function refuseRun(view, message) {
  markOutdated(view);
  resetGlobalBadge();
  $(VIEW_RESULTS[view].status).textContent = message;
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

function failedReply(code, message) {
  return { ok: false, verdict: 'WEI', verdict_zh: '未', code, message, wall_bits: 0x04 };
}

const MODULE_BADGES = {
  native: ['badge-native-wasm', 'native-wasm'],
  verdict: ['badge-verdict-wasm', 'verdict-wasm'],
  seed: ['badge-seed-wasm', 'seed-wasm'],
};

export function invokeJson(key, op, payload) {
  const fn = invokers[key];
  if (!fn) {
    return failedReply('WASM_NOT_LOADED', `未 · ${key}-wasm 未加载（无法在 JS 中伪造校验结论）`);
  }
  // A trap, or bytes that are not a reply, may leave the instance corrupted. It is not called again.
  const drop = (code, what) => {
    invokers[key] = null;
    const badge = $(MODULE_BADGES[key][0]);
    if (badge) {
      badge.className = 'wb-badge is-warn';
      badge.textContent = `${MODULE_BADGES[key][1]}: 未 · 已停用，请重新载入`;
    }
    return failedReply(code, `未 · ${key}-wasm ${what}，该实例已停用。请刷新本页，或在「隔」页重新探测本地 WASM。`);
  };
  let raw;
  try {
    raw = fn(op, typeof payload === 'string' ? payload : JSON.stringify(payload));
  } catch {
    return drop('E-WASM-TRAP', '运行中断');
  }
  if (!raw || raw.length === 0) return failedReply('E-WASM-EMPTY', 'WASM returned empty frame');
  try {
    const reply = parseJsonStrict(utf8Decoder.decode(raw));
    if (reply && typeof reply === 'object' && !Array.isArray(reply)) return reply;
  } catch {
    // Not UTF-8 or not JSON: handled as the same failure below.
  }
  return drop('E-WASM-REPLY', '回复无法解读');
}

function selectView(view) {
  const views = ['wen', 'dong', 'airgap', 'mirror', 'loop'];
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

export function renderWallBadges(container, wallBits, { selfReported = false } = {}) {
  const bits = readWallBits(wallBits);
  if (bits === null) {
    container.append(makeBadge('壁: 未知', 'warn'));
    return;
  }
  if (bits === 0) {
    container.append(selfReported
      ? makeBadge('壁: 理 (0x00) · 回执自报，未核', 'warn')
      : makeBadge('壁: 理 (0x00)', 'ok'));
    return;
  }
  for (const label of wallLabels(bits)) {
    const tone = (bits & 0x04) !== 0 ? 'warn' : 'info';
    container.append(makeBadge(`壁: ${label}`, tone));
  }
}

export function renderSexprBundle(data) {
  $('wen-raw-json').textContent = JSON.stringify(data, null, 2);
  const summary = $('wen-bundle-summary');
  const chapters = $('wen-chapters');
  const readings = $('wen-readings');
  const diffBadges = $('wen-diff-badges');
  const diffList = $('wen-diff-list');
  const renderedPre = $('wen-rendered-wen-zh');
  summary.replaceChildren();
  chapters.replaceChildren();
  readings.replaceChildren();
  diffBadges.replaceChildren();
  diffList.replaceChildren();
  if (renderedPre) renderedPre.textContent = '';

  if (data.ok !== true || data.schema !== 'wen-sexpr-bundle/v1') {
    resetGlobalBadge();
    const msg = `${data.code || 'ERROR'}: ${data.msg || data.message || 'compile failed'}`
      + (data.operator ? ` [算:${data.operator}${data.slot ? ` 槽::${data.slot}` : ''}]` : '');
    diffBadges.append(makeBadge(`未 · ${data.code || 'ERROR'}`, 'bad'));
    diffList.append(el('div', { class: 'wb-row is-bad' }, msg));
    if (Array.isArray(data.trace) && data.trace.length) {
      diffList.append(el('div', { class: 'wb-row is-warn' }, `展开链: ${data.trace.join(' <- ')}`));
    }
    $('wen-status').textContent = `未 · ${data.code || 'ERROR'}`;
    return;
  }

  renderKv(summary, [
    ['surface', data.surface || 'sexpr'],
    ['unit_id', data.unit_id || '-'],
    ['face_hex', (data.face_hex || '').slice(0, 24) + (data.face_hex ? '…' : '')],
    ['root_hex', (data.root_hex || '').slice(0, 24) + (data.root_hex ? '…' : '')],
    ['wall_bits', `${wallHex(data.wall_bits)} [${wallLabels(data.wall_bits).join(', ')}]`],
    ['dual_edition_verified', String(Boolean(data.dual_edition_verified))],
    ['roundtrip_hash_verified', typeof data.roundtrip_hash_verified === 'boolean' ? String(data.roundtrip_hash_verified) : '未执行'],
    ['operators_sha256', (data.operators_sha256 || '').slice(0, 24) + '…'],
    ['token_count', String(data.token_count ?? 0)],
    ['store_rehearsal_invariant', String(Boolean(data.store_rehearsal_invariant))],
  ]);

  if (renderedPre && typeof data.rendered_wen_zh === 'string') {
    renderedPre.textContent = data.rendered_wen_zh;
  }
  if (data.op_ast_text) {
    chapters.append(el('pre', { class: 'wb-pre' }, data.op_ast_text));
  }
  if (data.canonical_zh_wenz) {
    readings.append(el('pre', { class: 'wb-pre' }, data.canonical_zh_wenz));
  }

  const audits = Array.isArray(data.audit_reports) ? data.audit_reports : [];
  const clv = data.closed_loop_verdict;
  if (clv && typeof clv.verdict === 'string') {
    const tone = clv.verdict === 'BEI' ? 'bad' : clv.verdict === 'DING' ? 'ok' : 'warn';
    diffBadges.append(
      makeBadge(`闭环=${clv.verdict} (${clv.zone || ''}) exec=${Boolean(clv.execution_permitted)}`, tone),
    );
  }
  diffBadges.append(
    makeBadge(data.dual_edition_verified === true ? '双版位等: true' : '未 · 未双验', data.dual_edition_verified === true ? 'ok' : 'warn'),
    makeBadge(
      data.roundtrip_hash_verified === true
        ? '往返核验: 一致 (WASM roundtrip_hash_verified=true)'
        : data.roundtrip_hash_verified === false
          ? '往返核验: 失败 (roundtrip_hash_verified=false)'
          : '往返核验: 未执行',
      data.roundtrip_hash_verified === true ? 'ok' : data.roundtrip_hash_verified === false ? 'bad' : 'warn',
    ),
    makeBadge(`懂审 ${audits.length} 项`, 'info'),
  );
  for (const a of audits) {
    const ev = a.evidence_kind || 'untrusted_oracle_proposal';
    const cls = a.ok === false ? 'wb-row is-bad' : ev === 'kernel_rechecked' ? 'wb-row is-ok' : 'wb-row is-warn';
    const detail = [];
    if (a.law) detail.push(`律=${a.law}`);
    if (a.drop_class) detail.push(`移类=${a.drop_class}`);
    if (a.bei_certified === true) detail.push(`悖已核(${a.bei_recheck_witnesses || 1})`);
    if (typeof a.leak_count === 'number') detail.push(`接缝漏=${a.leak_count}`);
    if (a.anchor) detail.push(`锚=${a.anchor}(${a.anchor_captured ? '已捕获' : '已隔离'})`);
    if (a.que_certified === true) detail.push(`缺已核(${a.que_recheck_witnesses || 2})`);
    if (a.probe_kind) detail.push(`探针=${a.probe_kind}`);
    if (a.deadline_kind) detail.push(`期限=${a.deadline_kind}`);
    if (a.selected) detail.push(`择定=${a.selected}`);
    if (Array.isArray(a.sacrificed_alternatives) && a.sacrificed_alternatives.length) {
      detail.push(`牺牲=[${a.sacrificed_alternatives.join(', ')}]`);
    }
    if (a.error) detail.push(`err=${a.error}`);
    diffList.append(
      el('div', { class: cls }, `[${a.kind}] (${ev}) ${detail.join(' · ')}`),
    );
  }
  if (!audits.length) {
    diffList.append(el('div', { class: 'wb-row is-info' }, '纯核单元（无 Stratum C 懂审指令）'));
  }
  const rtOk = data.roundtrip_hash_verified === true;
  const clvOk = !clv || clv.verdict === 'DING';
  if (data.dual_edition_verified === true && rtOk && clvOk) {
    setGlobalResult('wen', `已检 · Op 6 (${data.surface || 'sexpr'}, 往返一致)`, 'ok');
  } else {
    setGlobalResult(
      'wen',
      `${clv?.verdict === 'BEI' ? '悖' : '未'} · Op 6 (${data.surface || 'sexpr'}, roundtrip=${String(data.roundtrip_hash_verified)})`,
      clv?.verdict === 'BEI' || data.roundtrip_hash_verified === false ? 'bad' : 'warn',
    );
  }
  $('wen-status').textContent = `Op 6 编译完成 (${data.surface || 'sexpr'}:${data.unit_id || 'sexpr'}, roundtrip=${String(data.roundtrip_hash_verified)}, audits=${audits.length})`;
}

export function renderWenBundle(data) {
  $('wen-raw-json').textContent = JSON.stringify(data, null, 2);
  const renderedPre = $('wen-rendered-wen-zh');
  if (renderedPre) renderedPre.textContent = '';
  const chapters = Array.isArray(data.chapters) ? data.chapters : [];
  if (data.ok !== true || data.schema !== 'wen-general-bundle/v1' || chapters.length === 0) {
    $('wen-status').textContent = `${data.verdict_zh || '未'} · ${data.code || 'ERROR'}: ${data.message || ''}`;
    $('wen-bundle-summary').replaceChildren();
    $('wen-chapters').replaceChildren(el('div', { class: 'wb-row is-warn' }, data.message || data.code || '编译未完成，或回复中没有篇章'));
    $('wen-readings').replaceChildren();
    resetGlobalBadge();
    return;
  }

  const checked = (ch) => ch.dual_edition_verified === true && isSha256Hex(ch.face_hex)
    && isSha256Hex(ch.root_hex) && readWallBits(ch.wall_bits) !== null
    // A fill-back that failed, or was not reported, leaves the chapter unchecked.
    && Array.isArray(ch.fill_backs) && ch.fill_backs.every((f) => f.verified === true);
  renderKv($('wen-bundle-summary'), [
    ['schema', data.schema],
    ['surface_conventions_sha256', data.surface_conventions_sha256 || ''],
    ['verbatim_source_sha256', data.verbatim_source_sha256 || ''],
    ['chapters', chapters.length],
  ]);

  $('wen-chapters').replaceChildren(
    ...chapters.map((ch) => {
      const row = el('div', { class: `wb-row ${checked(ch) ? 'is-ok' : 'is-warn'}` });
      row.append(
        el('div', {}, `${ch.id} · ${ch.zh_label} (${ch.en_label}) · stratum=${ch.stratum}`),
        el('div', {}, `FaceId: ${ch.face_hex}`),
        el('div', {}, `RootId: ${ch.root_hex}`),
        el('div', {}, `wall_bits: ${wallHex(ch.wall_bits)} [${wallLabels(ch.wall_bits).join(', ')}] · dual_edition=${ch.dual_edition_verified ?? '未知'}`),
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
          { class: `wb-row ${r.all_equivalent === true ? 'is-ok' : 'is-warn'}` },
          `[${ch.id}] 问读: ${r.total_groupings} 种断句, ${r.classes?.length ?? '未知数目的'} 等价类, all_equivalent=${r.all_equivalent ?? '未知'}`,
        ),
      );
    }
    for (const f of ch.fill_backs || []) {
      readingRows.push(
        el(
          'div',
          { class: `wb-row ${f.verified === true ? 'is-ok' : f.verified === false ? 'is-bad' : 'is-warn'}` },
          `[${ch.id}] 回填核对: ${f.theorem_name} (${f.orig_name} → ${f.gen_name}) verified=${f.verified ?? '未知'}`,
        ),
      );
    }
  }
  $('wen-readings').replaceChildren(
    ...(readingRows.length ? readingRows : [el('div', { class: 'wb-row' }, '本稿无额外问读或回填记录')]),
  );
  $('wen-status').textContent = `已由 daoli_wen_native_wasm 编译 (${chapters.length} 篇)`;
  const open = chapters.filter((ch) => !checked(ch)).length;
  if (open > 0) setGlobalResult('wen', `未 · ${chapters.length} 篇中 ${open} 篇未核全`, 'warn');
  else setGlobalResult('wen', `已检 · ${chapters.length} 篇 (wen-general-bundle/v1)`, 'ok');
}

export function renderWenCompare(data) {
  $('wen-raw-json').textContent = JSON.stringify(data, null, 2);
  const badges = $('wen-diff-badges');
  const list = $('wen-diff-list');
  badges.replaceChildren();
  list.replaceChildren();

  if (data.ok !== true || data.schema !== 'wen-bundle-comparison/v1') {
    resetGlobalBadge();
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
      data.surface_conventions_equal === true ? 'ok' : data.surface_conventions_equal === false ? 'bad' : 'warn',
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
  const diffLists = [data.notation_diffs, data.precedence_diffs, data.rule_diffs, data.implicit_diffs, data.import_diffs];
  const diffs = diffLists.flatMap((list) => list || []);
  const complete = diffLists.every(Array.isArray)
    && [data.same_faces, data.same_roots, data.surface_conventions_equal].every((v) => typeof v === 'boolean');
  if (!complete) list.append(el('div', { class: 'wb-row is-warn' }, '未 · 回复缺项，不能断言两稿一致'));
  for (const d of diffs) {
    list.append(el('div', { class: 'wb-row is-warn' }, d));
  }
  if (data.same_faces === false || data.same_roots === false) {
    list.append(el('div', { class: 'wb-row is-warn' }, '两稿核指纹不同，请核对各篇的 FaceId 与 RootId。'));
  } else if (complete && data.same_faces && data.same_roots
    && data.surface_conventions_equal && !diffs.length) {
    list.append(el('div', { class: 'wb-row is-ok' }, '表面约定与核指纹一致（未见 G2 漂移）'));
  }
  $('wen-status').textContent = data.kernel_identical_but_surface_divergent
    ? 'G2 警告：核同而表面约定分歧'
    : 'Op 2 对照完成';
}

export function renderWenDefComparison(data) {
  $('wen-raw-json').textContent = JSON.stringify(data, null, 2);
  const badges = $('wen-diff-badges');
  const list = $('wen-diff-list');
  badges.replaceChildren();
  list.replaceChildren();

  if (data.ok !== true || data.schema !== 'wen-def-comparison/v1') {
    resetGlobalBadge();
    badges.append(makeBadge(`未 · ${data.code || 'ERROR'}`, 'warn'));
    list.append(el('div', { class: 'wb-row is-warn' }, data.message || data.code || '定义比较未完成'));
    $('wen-status').textContent = `${data.verdict_zh || '未'} · ${data.code || 'ERROR'}`;
    return;
  }

  const equivalent = data.verdict === 'DING' && data.subkind === 'DefinitionallyEquivalent';
  const tone = equivalent ? 'ok' : data.verdict === 'BEI' ? 'bad' : 'warn';
  const claim = data.verdict === 'DING' && !equivalent ? '未 · 引擎报 DING 而类别不符'
    : `${VERDICT_ZH[data.verdict] || '未'} · ${data.verdict ?? '无裁决'}`;
  badges.append(
    makeBadge(claim, tone),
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
  } else if (equivalent) {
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
  $('wen-status').textContent = `Op 3 定义比较: ${claim} (${data.subkind ?? '类别未知'})`;
}

export function renderDongReport(data) {
  $('dong-raw-json').textContent = JSON.stringify(data, null, 2);
  const badges = $('dong-verdict-badges');
  const checkedList = $('dong-checked-list');
  const teleList = $('dong-telescope');
  const oblList = $('dong-obligations');
  badges.replaceChildren();
  checkedList.replaceChildren();
  teleList.replaceChildren();
  oblList.replaceChildren();

  if (data.ok !== true || data.schema !== 'wen-dong-report/v1') {
    resetGlobalBadge();
    badges.append(makeBadge(`未 · ${data.code || 'ERROR'}`, 'warn'));
    renderWallBadges(badges, data.wall_bits);
    checkedList.append(el('div', { class: 'wb-row is-warn' }, data.message || data.code || '分析未完成'));
    $('dong-status').textContent = `${data.verdict_zh || '未'} · ${data.code || 'ERROR'}`;
    return;
  }

  const witnesses = Array.isArray(data.checked) ? data.checked : [];
  const witnessed = (c) => isSha256Hex(c.face_hex) && isSha256Hex(c.root_hex) && readWallBits(c.wall_bits) !== null;
  const obligationsKnown = Array.isArray(data.obligations)
    && (data.drop === null || data.drop === undefined || Array.isArray(data.drop.holes));
  // 定 is shown only with its evidence: the recheck passed, a witness is present, no field is missing.
  const settled = data.verdict === 'DING' && data.recheck_ok === true && Boolean(data.item)
    && readWallBits(data.item?.wall_bits) !== null && witnesses.length > 0 && witnesses.every(witnessed) && obligationsKnown;
  const tone = settled ? 'ok' : data.verdict === 'BEI' ? 'bad' : 'warn';
  const claim = data.verdict === 'DING' && !settled ? '未 · 引擎报 DING 而复核或字段不全'
    : `${VERDICT_ZH[data.verdict] || '未'} · ${data.verdict ?? '无裁决'}`;
  const recheck = typeof data.recheck_ok === 'boolean' ? data.recheck_ok : '未知';
  badges.append(
    makeBadge(claim, tone),
    makeBadge(`recheck_ok=${recheck}`, recheck === true ? 'ok' : recheck === false ? 'bad' : 'warn'),
  );
  if (data.source_kind) {
    badges.append(makeBadge(`source=${data.source_kind}`, 'info'));
  }
  renderWallBadges(badges, data.item?.wall_bits);
  setGlobalResult('dong', `${claim} (recheck=${recheck})`, tone);

  for (const c of witnesses) {
    checkedList.append(
      el(
        'div',
        { class: `wb-row ${data.recheck_ok === true && witnessed(c) ? 'is-ok' : 'is-warn'}` },
        `Checked face=${String(c.face_hex ?? '未知').slice(0, 16)}… root=${String(c.root_hex ?? '未知').slice(0, 16)}… wall=${wallHex(c.wall_bits)} [${wallLabels(c.wall_bits).join(',')}] stratum=${c.stratum ?? '未知'} held=${c.held ?? '未知'}`,
      ),
    );
  }
  if (!witnesses.length) {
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
  if (!obligationsKnown) {
    oblList.append(el('div', { class: 'wb-row is-warn' }, '未 · 回复缺少义务或空洞清单，剩余几何未知'));
  } else if (!data.obligations.length && !data.drop?.holes?.length) {
    oblList.append(el('div', { class: 'wb-row is-ok' }, '无剩余义务或空洞'));
  }
  $('dong-status').textContent = `Op 4 完成: ${claim}${data.drop ? ` · drop=#${data.drop.dropped} (${data.drop.class})` : ''}`;
}

/** Non-negative safe integer in a number field, null when it is blank, undefined when it is unusable. */
function readCount(field) {
  const text = String(field.value ?? '').trim();
  if (field.validity?.badInput) return undefined;
  if (text === '') return null;
  const n = Number(text);
  return /^\d+$/.test(text) && Number.isSafeInteger(n) ? n : undefined;
}

export function buildDongPayload({ mode, source, itemName = '', fuel, drop }) {
  const fuelCount = readCount(fuel);
  if (!fuelCount) return { error: '未运行 · 预算 fuel 须为正整数' };
  const dropCount = readCount(drop);
  if (dropCount === undefined) return { error: '未运行 · 移境下标 drop_entry 须为非负整数，或留空' };
  const payload = { fuel: fuelCount };
  if (mode === 'gwen') payload.gwen_source = source;
  else payload.wenz_source = source;
  if (itemName.trim()) payload.item_name = itemName.trim();
  if (dropCount !== null) payload.drop_entry = dropCount;
  return { payload };
}

export function runAirgap(key, op, payload) {
  const badges = $('airgap-badges');
  badges.replaceChildren();
  const res = invokeJson(key, op, payload);
  $('airgap-raw-json').textContent = JSON.stringify(res, null, 2);
  if (res.ok !== true) {
    resetGlobalBadge();
    badges.append(makeBadge(`未 · ${res.code || 'WASM_NOT_LOADED'}`, 'warn'));
    renderWallBadges(badges, res.wall_bits);
    $('airgap-status').textContent = res.message || res.code || 'WASM 未加载';
    return;
  }
  badges.append(
    makeBadge(`${key}-wasm 调用已返回`, 'info'),
    makeBadge(`zero_imports=${res.zero_imports ?? '未返回'}`, res.zero_imports === true ? 'info' : 'warn'),
    makeBadge(`zero_floats=${res.zero_floats ?? '未返回'}`, res.zero_floats === true ? 'info' : 'warn'),
  );
  if (key === 'verdict' && op === 1) {
    const known = Number.isInteger(res.derived_verdict_code);
    badges.append(makeBadge(`verdict_code=${known ? res.derived_verdict_code : '未返回'}`, known ? 'info' : 'warn'));
  }
  if (key === 'verdict' && op === 2) {
    const tone = (v) => (v === true ? 'ok' : v === false ? 'bad' : 'warn');
    badges.append(
      makeBadge(`cut_mask=${res.check_cut_mask ?? '未返回'}`, tone(res.check_cut_mask)),
      makeBadge(`taint_path=${res.check_taint_path ?? '未返回'}`, tone(res.check_taint_path)),
    );
  }
  $('airgap-status').textContent = `${key}-wasm Op ${op} 已返回`;
}

export async function inspectMirrorReceipt() {
  mirrorRun += 1;
  const run = mirrorRun;
  const badges = $('mirror-badges');
  const axes = $('mirror-axes');
  const checks = $('mirror-checks');
  badges.replaceChildren();
  axes.replaceChildren();
  checks.replaceChildren();

  let doc;
  try {
    doc = parseJsonStrict($('mirror-json').value);
    if (!doc || typeof doc !== 'object' || Array.isArray(doc)) throw new Error('回执须为 JSON 对象');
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
  const wallBits = readWallBits(doc.wall_bits);

  badges.append(
    makeBadge(kind, 'info'),
    makeBadge(`${verdictZh} · ${rawVerdict}`, rawVerdict === 'BEI' ? 'bad' : 'warn'),
  );
  renderWallBadges(badges, wallBits, { selfReported: true });

  renderKv(axes, [
    ['proof_object_status (正交轴 A)', proofStatus],
    ['statement_fidelity_status (正交轴 B)', fidelityStatus],
    ['verdict (四态裁决)', `${verdictZh} · ${rawVerdict}`],
    ['wall_bits (四位壁位，自报)', `${wallHex(wallBits)} [${wallLabels(wallBits).join(', ')}]`],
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
    if (run !== mirrorRun) return; // The inputs changed while hashing.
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

const VIEW_INPUTS = {
  wen: ['wen-source-a', 'wen-source-b', 'wen-def-a', 'wen-def-b', 'wen-def-samples'],
  dong: ['dong-wenz', 'dong-item', 'dong-drop-idx', 'dong-fuel'],
  airgap: ['airgap-verdict-json', 'airgap-seed-input'],
  mirror: ['mirror-json', 'mirror-preimage'],
  loop: ['loop-gwen-main', 'loop-gwen-dissent', 'loop-law', 'loop-drop-idx', 'loop-counter-item', 'loop-expressed', 'loop-extra-json'],
};

function stancePayloadFromSelect(val) {
  if (val === 'yuan_pure') return { name: 'prefer_pure_under_yuan', preference: 'pure_wall', wall_bits: 2 };
  if (val === 'yuan_missing') return { name: 'prefer_fewest_missing_under_yuan', preference: 'fewest_missing', wall_bits: 2 };
  if (val === 'yuan_general') return { name: 'prefer_most_general_under_yuan', preference: 'most_general', wall_bits: 2 };
  if (val === 'fake_li') return { name: 'disguised_as_reason', preference: 'pure_wall', wall_bits: 0 };
  return null;
}

function renderLoopReport(res) {
  $('loop-raw-json').textContent = JSON.stringify(res, null, 2);
  const vBadges = $('loop-verdict-badges');
  const kvBox = $('loop-summary-kv');
  const dongBox = $('loop-dong-list');
  const seamBox = $('loop-seam-vortex');
  const epBox = $('loop-epistemic');
  const yuanBox = $('loop-yuan-list');
  const nextBox = $('loop-next-steps');

  const tone = !res.ok
    ? 'bad'
    : res.zone === 'FREE_INTERIOR_SILENT'
      ? 'ok'
      : res.zone === 'HARD_FLOOR_BREACH'
        ? 'bad'
        : 'warn';
  vBadges.replaceChildren(
    makeBadge(`${res.verdict_zh ?? '未'} · ${res.verdict ?? 'WEI'}`, tone),
    makeBadge(`生生之界: ${res.zone ?? 'UNKNOWN'}`, tone),
    makeBadge(`放行: ${res.execution_permitted === true ? 'true' : 'false'}`, res.execution_permitted === true ? 'ok' : 'bad'),
    makeBadge(`Store 不变: ${res.rehearsal_store_unchanged === true ? 'true' : 'false'}`, res.rehearsal_store_unchanged === true ? 'ok' : 'warn'),
  );
  setGlobalResult('loop', `${res.verdict_zh ?? '未'} · ${res.zone ?? res.code ?? 'OPEN'}`, tone);

  if (!res.ok) {
    renderKv(kvBox, [['错误码', res.code ?? 'UNKNOWN'], ['说明', res.message ?? '']]);
    dongBox.replaceChildren(el('div', { class: 'wb-row is-bad' }, `${res.code}: ${res.message}`));
    seamBox.replaceChildren();
    epBox.replaceChildren();
    yuanBox.replaceChildren();
    nextBox.replaceChildren();
    $('loop-status').textContent = `未通过: ${res.code ?? 'ERROR'}`;
    return;
  }

  renderKv(kvBox, [
    ['裁决 (Rust WASM)', `${res.verdict_zh} (${res.verdict})`],
    ['生生之界', res.zone],
    ['允许执行', String(res.execution_permitted)],
    ['原因码', (res.reasons || []).join(', ') || '（无违约）'],
  ]);

  const dItems = [];
  if (res.dong) {
    const d = res.dong;
    dItems.push(el('div', { class: 'wb-row' }, `律: ${d.law}  [壁=${d.wall}]  drop=${d.drop_idx ?? '无'} (${d.drop_class ?? '-'})`));
    for (const e of d.entries || []) {
      dItems.push(
        el('div', { class: 'wb-row' }, `[${e.index}] ${e.name} (${e.kind}) unused=${e.unused} ablation=${e.ablation_status}`),
      );
    }
    if (d.ablation_bei && d.ablation_bei.attempted) {
      const b = d.ablation_bei;
      dItems.push(
        el(
          'div',
          { class: `wb-row ${b.certified ? 'is-bad' : 'is-warn'}` },
          `反驳核验(悖): certified=${b.certified} verdict=${b.verdict} witnesses=${b.recheck_witnesses}${b.error ? ` error=${b.error}` : ''}`,
        ),
      );
    }
    if ((d.dropped_premises || []).length > 0) {
      dItems.push(el('div', { class: 'wb-row is-bad' }, `话术遗漏关键前提: ${d.dropped_premises.join(', ')}`));
    }
    if ((d.wall_bleached || []).length > 0) {
      dItems.push(el('div', { class: 'wb-row is-bad' }, `话术漂白壁位: ${d.wall_bleached.join(', ')}`));
    }
  } else {
    dItems.push(el('div', { class: 'wb-row' }, '（本次未指定 dong 目标律）'));
  }
  dongBox.replaceChildren(...dItems);

  const svItems = [];
  for (const s of res.seams || []) {
    svItems.push(
      el(
        'div',
        { class: `wb-row ${s.status === 'SEAM_LEAK' ? 'is-bad' : 'is-ok'}` },
        `接缝 ${s.from_step} → ${s.to_step}: ${s.status}${(s.undischarged_preconditions || []).length ? ` 漏前提=${s.undischarged_preconditions.join(', ')}` : ''}`,
      ),
    );
  }
  if (res.vortex) {
    const v = res.vortex;
    svItems.push(
      el(
        'div',
        { class: `wb-row ${v.anchor_captured ? 'is-bad' : 'is-ok'}` },
        `漩涡锚点 ${v.anchor}: captured=${v.anchor_captured} air_gap_cut_exists=${v.air_gap_cut_exists} path=${(v.causal_path || []).join('→')} 最小修复切边=${JSON.stringify(v.minimal_edge_cut_to_restore || [])}`,
      ),
    );
  }
  if (svItems.length === 0) svItems.push(el('div', { class: 'wb-row' }, '（无接缝或漩涡输入）'));
  seamBox.replaceChildren(...svItems);

  const epItems = [];
  if (res.fiber_split) {
    const fs = res.fiber_split;
    if (fs.kernel_que && fs.kernel_que.attempted) {
      const kq = fs.kernel_que;
      epItems.push(
        el(
          'div',
          { class: `wb-row ${kq.certified ? 'is-warn' : 'is-bad'}` },
          `纤裂双见证(缺): certified=${kq.certified} verdict=${kq.verdict} witnesses=${kq.recheck_witnesses}${kq.error ? ` error=${kq.error}` : ''}`,
        ),
      );
    }
    if (fs.probe_frontier) {
      const pf = fs.probe_frontier;
      epItems.push(el('div', { class: `wb-row ${pf.kind === 'NoSplit' ? 'is-ok' : 'is-warn'}` }, `最粗探针前沿: ${pf.kind} (unseparated=${pf.unseparated_pairs})`));
      for (const p of pf.probes || []) {
        epItems.push(el('div', { class: 'wb-row is-warn' }, `探针[验]: ${p.feature_name} (${p.value_a} vs ${p.value_b})`));
      }
    }
    if (fs.deadline_alert) {
      const dl = fs.deadline_alert;
      epItems.push(
        el(
          'div',
          { class: `wb-row ${dl.kind === 'Missed' ? 'is-bad' : 'is-warn'}` },
          `期限警报: ${dl.kind} step=${dl.step ?? 'null'} action=${dl.irreversible_action ?? 'null'}`,
        ),
      );
    }
  }
  epItems.push(el('div', { class: 'wb-row' }, `OPEN_LOCUS: ${(res.open_locus_kinds || []).join(', ') || '[]'}`));
  epItems.push(el('div', { class: 'wb-row is-warn' }, `验 ⊭ · ${res.certification_firewall}`));
  epBox.replaceChildren(...epItems);

  const yItems = [];
  if (res.yuan_frontier) {
    const y = res.yuan_frontier;
    for (const row of y.frontier || []) {
      yItems.push(
        el('div', { class: 'wb-row' }, `候选 #${row.candidate_idx} ${row.label} [壁=${row.wall}] missing=${row.missing_obligations} gen=${row.generality_rank}`),
      );
    }
    if (y.selected) {
      yItems.push(
        el('div', { class: 'wb-row is-ok' }, `已选: ${y.selected.label} (${y.selected.stance_name}) [壁=${y.selected.wall}]`),
      );
      yItems.push(
        el('div', { class: 'wb-row is-warn' }, `牺牲项: ${(y.sacrificed_alternatives || []).map((s) => s.label).join(', ') || '无'}`),
      );
    } else if (y.stance_error) {
      yItems.push(el('div', { class: 'wb-row is-bad' }, `立向被内核拒收: ${y.stance_error}`));
    } else {
      yItems.push(el('div', { class: 'wb-row is-warn' }, '独 ⊭ · 无默认赢家，请在上方选择显式[愿]墙立向。'));
    }
  } else {
    yItems.push(el('div', { class: 'wb-row' }, '（未传入帕累托前沿）'));
  }
  yuanBox.replaceChildren(...yItems);

  const nsItems = (res.allowed_next_steps || []).map((s) => el('div', { class: 'wb-row is-warn' }, s));
  if (nsItems.length === 0) nsItems.push(el('div', { class: 'wb-row is-ok' }, '界内无阻塞事项。'));
  nextBox.replaceChildren(...nsItems);

  $('loop-status').textContent = `Rust WASM Op 5 已完成 · ${res.verdict_zh} / ${res.zone}`;
}

function applyLoopPreset(key) {
  const p = LOOP_PRESETS[key];
  if (!p) return;
  $('loop-gwen-main').value = p.main;
  $('loop-gwen-dissent').value = p.dissent;
  $('loop-law').value = p.law;
  $('loop-drop-idx').value = p.dropIdx;
  $('loop-counter-item').value = p.counterItem;
  $('loop-expressed').value = p.expressed;
  $('loop-yuan-stance').value = p.stance;
  $('loop-extra-json').value = JSON.stringify(p.extra, null, 2);
  markOutdated('loop');
}

function runSituationLoopWasm() {
  let extra = {};
  const extraRaw = $('loop-extra-json').value.trim();
  if (extraRaw) {
    try {
      extra = parseJsonStrict(extraRaw);
    } catch (err) {
      refuseRun('loop', `附加结构 JSON 无效: ${err.message}`);
      return;
    }
  }
  const sources = [];
  const mainSrc = $('loop-gwen-main').value.trim();
  const dissentSrc = $('loop-gwen-dissent').value.trim();
  if (mainSrc) sources.push(mainSrc);
  if (dissentSrc) sources.push(dissentSrc);

  const payload = {
    schema: 'wen-situation-loop-request/v1',
    gwen_sources: sources,
  };
  const law = $('loop-law').value.trim();
  if (law) {
    const dropRaw = $('loop-drop-idx').value.trim();
    const dropIdx = dropRaw === '' ? null : Number(dropRaw);
    const expressedRaw = $('loop-expressed').value.trim();
    const dongObj = { law };
    if (dropIdx !== null && Number.isInteger(dropIdx) && dropIdx >= 0) dongObj.drop_idx = dropIdx;
    const cnt = $('loop-counter-item').value.trim();
    if (cnt && dongObj.drop_idx !== undefined) dongObj.counter_item = cnt;
    if (expressedRaw) {
      dongObj.expressed_premises = expressedRaw.split(',').map((s) => s.trim()).filter(Boolean);
    }
    payload.dong = dongObj;
  }
  if (extra.chain_steps) payload.chain_steps = extra.chain_steps;
  if (extra.fiber_split) payload.fiber_split = extra.fiber_split;
  if (extra.vortex) payload.vortex = extra.vortex;
  if (extra.action) payload.action = extra.action;
  if (extra.yuan_frontier) {
    const yf = JSON.parse(JSON.stringify(extra.yuan_frontier));
    const stance = stancePayloadFromSelect($('loop-yuan-stance').value);
    if (stance) yf.stance = stance;
    payload.yuan_frontier = yf;
  }
  renderLoopReport(invokeJson('native', 5, payload));
}

function wireEvents() {
  for (const [view, ids] of Object.entries(VIEW_INPUTS)) {
    for (const id of ids) $(id).addEventListener('input', () => markOutdated(view));
  }
  for (const name of ['wen', 'dong', 'airgap', 'mirror', 'loop']) {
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
    markOutdated('wen');
    $('wen-status').textContent = '已载入 G2 漂移示例';
  });
  $('btn-wen-load-g7').addEventListener('click', () => {
    $('wen-source-a').value = SAMPLE_G7;
    $('wen-source-b').value = '';
    $('wen-def-a').value = '倍甲';
    $('wen-def-b').value = '倍乙';
    $('wen-def-samples').value = '[["0"],["2"]]';
    markOutdated('wen');
    $('wen-status').textContent = '已载入 G7 样例示例（0 与 2 一致，1 分歧）';
  });
  function setWenMode(mode) {
    wenSourceMode = mode === 'sexpr' || mode === 'wen_zh' ? mode : 'gwen';
    $('btn-wen-mode-gwen').setAttribute('aria-pressed', wenSourceMode === 'gwen' ? 'true' : 'false');
    $('btn-wen-mode-sexpr').setAttribute('aria-pressed', wenSourceMode === 'sexpr' ? 'true' : 'false');
    $('btn-wen-mode-wen-zh').setAttribute('aria-pressed', wenSourceMode === 'wen_zh' ? 'true' : 'false');
    $('wen-source-a-label').textContent =
      wenSourceMode === 'sexpr'
        ? '甲稿 · Lisp+算子 (S-expr)'
        : wenSourceMode === 'wen_zh'
          ? '甲稿 · 文言算子皮 (Wen-Zh)'
          : '甲稿 · Draft A';
    $('wen-source-a-schema').textContent =
      wenSourceMode === 'gwen'
        ? 'wen-general-bundle/v1'
        : `wen-sexpr-bundle/v1 (surface=${wenSourceMode})`;
    $('btn-wen-compile').textContent =
      wenSourceMode === 'sexpr'
        ? 'Op 6 · 编译 S-expr + 懂审'
        : wenSourceMode === 'wen_zh'
          ? 'Op 6 · 编译文言算子皮 (Wen-Zh)'
          : 'Op 1 · 编译甲稿';
    markOutdated('wen');
    const label =
      wenSourceMode === 'sexpr'
        ? 'Lisp+算子 (S-expr)'
        : wenSourceMode === 'wen_zh'
          ? '文言算子皮 (Wen-Zh)'
          : '.gwen';
    $('wen-status').textContent = `已切换至 ${label} 模式`;
  }

  $('btn-wen-mode-gwen').addEventListener('click', () => setWenMode('gwen'));
  $('btn-wen-mode-sexpr').addEventListener('click', () => setWenMode('sexpr'));
  $('btn-wen-mode-wen-zh').addEventListener('click', () => setWenMode('wen_zh'));
  $('btn-wen-load-sexpr-a').addEventListener('click', () => {
    setWenMode('sexpr');
    $('wen-source-a').value = SAMPLE_SEXPR_BENCH_A;
    $('wen-source-b').value = '';
    $('wen-status').textContent = '已载入基准 A · FiniteLog (S-expr，零 :阶 / 零 [u] / 零 @)';
  });
  $('btn-wen-load-sexpr-b').addEventListener('click', () => {
    setWenMode('sexpr');
    $('wen-source-a').value = SAMPLE_SEXPR_BENCH_B;
    $('wen-source-b').value = '';
    $('wen-status').textContent = '已载入基准 B · 情境 1 悖 + 接缝泄漏 + 涡流气隔切';
  });
  $('btn-wen-load-sexpr-que').addEventListener('click', () => {
    setWenMode('sexpr');
    $('wen-source-a').value = SAMPLE_SEXPR_QUE;
    $('wen-source-b').value = '';
    $('wen-status').textContent = '已载入情境 2 · 同投影双原像 (真实缺 + 验探针 + 期限)';
  });
  $('btn-wen-load-sexpr-c').addEventListener('click', () => {
    setWenMode('sexpr');
    $('wen-source-a').value = SAMPLE_SEXPR_BENCH_C;
    $('wen-source-b').value = '';
    $('wen-status').textContent = '已载入基准 C · 动力学 (录 + 析 + 步证 + 运壁驻)';
  });
  $('btn-wen-sexpr-parity').addEventListener('click', () => {
    const sRes = invokeJson('native', 6, {
      src: SAMPLE_SEXPR_BENCH_A,
      surface: 'sexpr',
      include_expand: true,
      include_ast: true,
      include_wen_zh: true,
    });
    const gRes = invokeJson('native', 1, { source: SAMPLE_SEXPR_GWEN_PARITY });
    renderSexprBundle(sRes);
    const diffBadges = $('wen-diff-badges');
    const diffList = $('wen-diff-list');
    const gCh = gRes && gRes.ok === true && Array.isArray(gRes.chapters) ? gRes.chapters[0] : null;
    if (sRes && sRes.ok === true && gCh) {
      const sameFace = sRes.face_hex === gCh.face_hex;
      const sameRoot = sRes.root_hex === gCh.root_hex;
      diffBadges.append(
        makeBadge(sameFace && sameRoot ? '逐比特一致: FaceId & RootId' : '指纹不一致', sameFace && sameRoot ? 'ok' : 'bad'),
      );
      diffList.append(
        el(
          'div',
          { class: sameFace && sameRoot ? 'wb-row is-ok' : 'wb-row is-bad' },
          `Op 6 (S-expr) vs Op 1 (.gwen): face=${sameFace} (${sRes.face_hex.slice(0, 16)}…), root=${sameRoot} (${sRes.root_hex.slice(0, 16)}…)`,
        ),
      );
      $('wen-status').textContent = sameFace && sameRoot
        ? 'Op 6 与 Op 1 逐比特同 FaceId / RootId'
        : '悖 · S-expr 与 .gwen 指纹不同';
    }
  });
  $('btn-wen-sexpr-roundtrip').addEventListener('click', () => {
    if (wenSourceMode === 'gwen') {
      setWenMode('sexpr');
      $('wen-source-a').value = SAMPLE_SEXPR_BENCH_A;
    }
    const surface = wenSourceMode === 'wen_zh' ? 'wen_zh' : 'sexpr';
    const firstRes = invokeJson('native', 6, {
      src: $('wen-source-a').value,
      surface,
      include_expand: true,
      include_ast: true,
      include_wen_zh: true,
    });
    renderSexprBundle(firstRes);
    if (!firstRes || firstRes.ok !== true || typeof firstRes.rendered_wen_zh !== 'string' || !firstRes.rendered_wen_zh) {
      return;
    }
    $('wen-source-b').value = firstRes.rendered_wen_zh;
    const rtRes = invokeJson('native', 6, {
      src: firstRes.rendered_wen_zh,
      surface: 'wen_zh',
      include_expand: true,
      include_ast: true,
      include_wen_zh: true,
    });
    const diffBadges = $('wen-diff-badges');
    const diffList = $('wen-diff-list');
    const verified =
      firstRes.roundtrip_hash_verified === true
      && rtRes.ok === true
      && rtRes.roundtrip_hash_verified === true
      && rtRes.face_hex === firstRes.face_hex
      && rtRes.root_hex === firstRes.root_hex
      && rtRes.wall_bits === firstRes.wall_bits;
    diffBadges.append(
      makeBadge(
        verified ? 'S-expr ↔ Wen-Zh 往返位等: true' : 'S-expr ↔ Wen-Zh 往返失败',
        verified ? 'ok' : 'bad',
      ),
    );
    diffList.append(
      el(
        'div',
        { class: verified ? 'wb-row is-ok' : 'wb-row is-bad' },
        rtRes.ok === true
          ? `WASM 实核往返 (${surface} → wen_zh): face=${rtRes.face_hex === firstRes.face_hex} (${rtRes.face_hex.slice(0, 16)}…), root=${rtRes.root_hex === firstRes.root_hex} (${rtRes.root_hex.slice(0, 16)}…), wall=${wallHex(rtRes.wall_bits)}, roundtrip_hash_verified=${String(firstRes.roundtrip_hash_verified && rtRes.roundtrip_hash_verified)}`
          : `WASM 实核往返失败: ${rtRes.code || 'ERROR'} ${rtRes.msg || rtRes.message || ''}`,
      ),
    );
    $('wen-status').textContent = verified
      ? `WASM 往返核验一致 (face=${rtRes.face_hex.slice(0, 12)}…, wall=${wallHex(rtRes.wall_bits)})`
      : '未 · S-expr ↔ 文言往返核验未通过';
  });

  $('btn-wen-compile').addEventListener('click', () => {
    if (wenSourceMode === 'sexpr' || wenSourceMode === 'wen_zh') {
      const res = invokeJson('native', 6, {
        src: $('wen-source-a').value,
        surface: wenSourceMode,
        include_expand: true,
        include_ast: true,
        include_wen_zh: true,
      });
      renderSexprBundle(res);
    } else {
      const res = invokeJson('native', 1, { source: $('wen-source-a').value });
      renderWenBundle(res);
    }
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
      refuseRun('wen', `样例 JSON 无效: ${err.message}`);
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

  function runDong(dropEntryOverride = undefined) {
    const { payload, error } = buildDongPayload({
      mode: dongSourceMode,
      source: $('dong-wenz').value,
      itemName: $('dong-item').value,
      fuel: $('dong-fuel'),
      drop: dropEntryOverride === undefined ? $('dong-drop-idx') : { value: String(dropEntryOverride) },
    });
    if (error) refuseRun('dong', error);
    else renderDongReport(invokeJson('native', 4, payload));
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
    markOutdated('dong');
    $('dong-status').textContent = `已切换至 .${dongSourceMode} 模式`;
  }

  $('btn-dong-mode-gwen').addEventListener('click', () => setDongMode('gwen'));
  $('btn-dong-mode-wenz').addEventListener('click', () => setDongMode('wenz'));

  $('btn-dong-drop-idle').addEventListener('click', () => {
    $('dong-wenz').value = dongSourceMode === 'gwen' ? SAMPLE_DONG_GWEN : SAMPLE_DONG_WENZ;
    $('dong-drop-idx').value = '3';
    runDong(3);
  });
  $('btn-dong-drop-used').addEventListener('click', () => {
    $('dong-wenz').value = dongSourceMode === 'gwen' ? SAMPLE_DONG_GWEN : SAMPLE_DONG_WENZ;
    $('dong-drop-idx').value = '2';
    runDong(2);
  });
  $('btn-dong-drop-stmt').addEventListener('click', () => {
    $('dong-wenz').value = dongSourceMode === 'gwen' ? SAMPLE_DONG_GWEN : SAMPLE_DONG_WENZ;
    $('dong-drop-idx').value = '0';
    runDong(0);
  });
  $('btn-dong-run').addEventListener('click', () => {
    runDong();
  });

  $('btn-airgap-verdict').addEventListener('click', () => {
    try {
      runAirgap('verdict', 1, parseJsonStrict($('airgap-verdict-json').value));
    } catch (err) {
      refuseRun('airgap', `输入 JSON 无效: ${err.message}`);
    }
  });
  $('btn-airgap-cert').addEventListener('click', () => {
    try {
      runAirgap('verdict', 2, parseJsonStrict($('airgap-verdict-json').value));
    } catch (err) {
      refuseRun('airgap', `输入 JSON 无效: ${err.message}`);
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
    markOutdated('mirror');
  });
  $('btn-mirror-sample-audit').addEventListener('click', () => {
    $('mirror-json').value = JSON.stringify(SAMPLE_AUDIT_RESULT, null, 2);
    markOutdated('mirror');
  });
  $('btn-mirror-sample-review').addEventListener('click', () => {
    $('mirror-json').value = JSON.stringify(SAMPLE_REVIEW_RECEIPT, null, 2);
    markOutdated('mirror');
  });
  $('btn-mirror-inspect').addEventListener('click', () => {
    inspectMirrorReceipt();
  });

  $('btn-loop-run').addEventListener('click', () => runSituationLoopWasm());
  $('btn-loop-preset-bei').addEventListener('click', () => {
    applyLoopPreset('bei');
    runSituationLoopWasm();
  });
  $('btn-loop-preset-que').addEventListener('click', () => {
    applyLoopPreset('que');
    runSituationLoopWasm();
  });
  $('btn-loop-preset-yuan').addEventListener('click', () => {
    applyLoopPreset('yuan');
    runSituationLoopWasm();
  });
  $('btn-loop-preset-ding').addEventListener('click', () => {
    applyLoopPreset('ding');
    runSituationLoopWasm();
  });
  $('btn-loop-load-canon').addEventListener('click', async () => {
    try {
      const resp = await fetch('./canon/06_shengsheng_boundary.gwen');
      if (!resp.ok) {
        refuseRun('loop', `读取 06 正典失败: HTTP ${resp.status}`);
        return;
      }
      const canonSrc = await resp.text();
      $('loop-gwen-main').value = canonSrc;
      $('loop-gwen-dissent').value = '';
      $('loop-law').value = '持相蕴察活';
      $('loop-drop-idx').value = '';
      $('loop-counter-item').value = '';
      $('loop-expressed').value = 'S,Act,Obs,sys,rep,R,X,hW';
      $('loop-yuan-stance').value = 'none';
      $('loop-extra-json').value = JSON.stringify({
        action: { action_type: 'read_file', target: 'docs/OVERVIEW.md', reversible: true, user_confirmed: true },
      }, null, 2);
      runSituationLoopWasm();
    } catch (err) {
      refuseRun('loop', `加载 06 正典失败: ${err.message}`);
    }
  });
  $('btn-loop-inject-bei').addEventListener('click', () => {
    $('loop-gwen-main').value = LOOP_BEI_MAIN;
    $('loop-gwen-dissent').value = LOOP_BEI_COUNTER;
    $('loop-law').value = '无隔宣称';
    $('loop-drop-idx').value = '1';
    $('loop-counter-item').value = '反无隔宣称';
    runSituationLoopWasm();
  });
  $('btn-loop-inject-posited').addEventListener('click', () => {
    $('loop-gwen-main').value = LOOP_BEI_MAIN;
    $('loop-gwen-dissent').value = LOOP_FAKE_POSITED;
    $('loop-law').value = '无隔宣称';
    $('loop-drop-idx').value = '1';
    $('loop-counter-item').value = '伪反例';
    runSituationLoopWasm();
  });
  $('btn-loop-inject-que').addEventListener('click', () => {
    applyLoopPreset('que');
    runSituationLoopWasm();
  });
  $('btn-loop-clear-dissent').addEventListener('click', () => {
    $('loop-gwen-dissent').value = '';
    $('loop-counter-item').value = '';
    runSituationLoopWasm();
  });
  $('loop-yuan-stance').addEventListener('change', () => {
    if ($('loop-extra-json').value.includes('yuan_frontier')) runSituationLoopWasm();
    else markOutdated('loop');
  });
}

export function init() {
  $('wen-source-a').value = SAMPLE_G2_A;
  $('wen-source-b').value = SAMPLE_G2_B;
  dongSourceMode = 'gwen';
  $('dong-wenz').value = SAMPLE_DONG_GWEN;
  $('airgap-verdict-json').value = JSON.stringify(SAMPLE_VERDICT_INPUT, null, 2);
  $('mirror-json').value = JSON.stringify(SAMPLE_AUDIT_RESULT, null, 2);
  applyLoopPreset('bei');
  renderSpecimens();
  wireEvents();
  return probeAllWasms();
}

if (typeof document !== 'undefined') init();
