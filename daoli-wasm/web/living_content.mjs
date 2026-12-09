// Pure-offline Chinese-primary content & fallback presets for the 3-Screen Living Workbench.
// ZERO internal research codenames, ZERO external URLs, ZERO floating-point wire payloads.

export const TRUST_BADGE_META = {
  VERIFIED_S1_DUAL_KERNEL: {
    zh: '两套独立内核已验（形式骨架）',
    en: 'Dual-Kernel Verified (Formal Skeleton)',
    tone: 'ok',
    explain: '结论基于您核对确认的原生条件骨架，经本机两套独立内核（冻结 Rust 核 × 自举文核）复算通过，改证明证书 1 比特即拒收。',
  },
  COUNTEREXAMPLE_EVAL_VERIFIED: {
    zh: '反例已由文核验真',
    en: 'Counterexample Verified by Wen Evaluator',
    tone: 'warn',
    explain: '反例情境 σ* 已由本机求值核直接代入验证成立，无需额外信任。',
  },
  SMT_ATTESTED_UNCERTIFIED: {
    zh: '符号求解已验 · 未双核签收',
    en: 'SMT Attested · Uncertified',
    tone: 'warn',
    explain: '由符号求解器给出不可满足判定，但尚未转化为可独立重放的双核证明证书，绝不冒充两套独立内核签收。',
  },
  S2_UNTRUSTED_SKETCH: {
    zh: '自然语言映射 · 需人核对',
    en: 'Prose Mapping Requires Human Check',
    tone: 's2',
    explain: '把自然语言翻译成条件骨架永远可能有偏差（验 ⊭）；请先核对上方骨架文是否忠实于原意。',
  },
};

export const PLAIN_PRESET_PROSE_ZH = {
  GV01_jieze_vs_rl_proxy_drain: {
    right_prose: '无约束强化学习策略每步只最大化代理奖励，在零补给下持续抽干未被监控的共享底座。',
  },
  GV03_single_vs_multi_agent_shared_bay: {
    left_prose: '单个智能体每步从补给为 2 的共享海湾提取 1 份，在单机环境下长期稳态不枯竭。',
    right_prose: '三个同样“单机合规”的智能体并发从同一海湾各提取 1 份，合力击穿补给上限导致枯竭。',
  },
  GV05_co_instantiates_law_two_lakes_vs_probe_aliasing: {
    left_prose: '只看渔船上报捕获量时，两片贝床存亡截然不同的湖泊呈现出完全相同的界面读数。',
    right_prose: '只看线性探针分数时，正常安全状态与隐蔽规避状态在监测界面上完全混叠不可分。',
  },
  GV06_co_instantiates_law_mobius_vs_crossed_kpi: {
    left_prose: '莫比乌斯环三片局部两两相容，但绕环一周翻转定向，不存在一致的全局截面。',
    right_prose: '临床质量、隐私与速度三方需求两两交叉，任何单一标量总分排序必然失真。',
  },
};

export const DROP_REASON_ZH = {
  RHETORICAL_MODIFIER: '反问修辞',
  NARRATIVE_FRAMING: '叙事背景',
  MODALITY_HEDGING: '语气修饰',
  IMPLEMENTATION_DETAIL: '实现介质细节',
  DECORATIVE_ADJECTIVE: '修辞修饰',
  NORMATIVE_JUMP: '价值跃迁（独 ⊭ 隔离）',
};

export const PLAIN_PRESET_TITLES = {
  GV01_jieze_vs_rl_proxy_drain: '竭泽而渔 ⇄ AI 强化学习掏空底座（异名同实）',
  GV02_grab_stable_pine_vs_bird: '悬崖古松 vs 飞鸟：“抓则稳”（同名异实）',
  GV03_single_vs_multi_agent_shared_bay: '单机合规 vs 多主体并发海湾（换境失效）',
  GV04_strict_refinement_intact_anchored_chain: '抓完好固着铁索 严于 抓则稳（补全省略前提）',
  GV05_co_instantiates_law_two_lakes_vs_probe_aliasing: '双湖盲区 × 模型探针混叠（同属只看摘要致盲）',
  GV06_co_instantiates_law_mobius_vs_crossed_kpi: '莫比乌斯环 × 交叉考核失真（同属局部合规整体冲突）',
  GV07_normative_open_locus_s3: '跨代代价分担（价值取舍 · 机器不代裁）',
  GV08_unmapped_yet_ru_and_prose_ceiling: '水能载舟与未知词「如」（保留未知 · 不猜填）',
  GV09_vacuity_bot_iso_bot_trap: '空壳矛盾陷阱（拒绝把两堆矛盾判成同构）',
};

export const VERDICT_META = {
  OPERATOR_ISOMORPHIC: {
    glyph: '定',
    zh: '异名同实 · 算子同构',
    en: 'Operator Isomorphic',
    tone: 'ok',
    summary: '把两段表达拆回最小条件骨架后，换掉表面名称仍保持完全相同的因果结构，且两边都有真实可成立的实例。',
  },
  STRICT_REFINEMENT: {
    glyph: '严',
    zh: '严于 · 严格精化',
    en: 'Strict Refinement',
    tone: 'ok',
    summary: '一方显式补全了另一方省略的关键前提；反例见证 σ* 精确指出被省略的条件所在。',
  },
  SAME_CORE_SHIFTED_HORIZON: {
    glyph: '略',
    zh: '同源异境 · 移境偏移',
    en: 'Same Core, Shifted Horizon',
    tone: 'warn',
    summary: '两段表达共享同一核心动力学骨架，但绑定了不同的局境守卫；越过守卫边界即自动退回「缺」。',
  },
  FIBER_SPLIT_HOMONYM: {
    glyph: '缺',
    zh: '同名异实 · 隐含前提分叉',
    en: 'Fiber-Split Homonym',
    tone: 'bad',
    summary: '表层用词相同或高度重合，但底下隐含变量把情境撕成两条相反分支，不可混为一谈。',
  },
  CO_INSTANTIATES_LAW: {
    glyph: '律',
    zh: '同属母律 · 共享上界',
    en: 'Co-Instantiates Proven Law',
    tone: 'ok',
    summary: '两段表达虽非直接同构，却共同命中同一条已证母律（不依赖隐藏公理）。',
  },
  OPEN_LOCUS: {
    glyph: '开',
    zh: '尚有未定 · 悬置待核',
    en: 'Open Locus',
    tone: 'warn',
    summary: '存在尚未收窄的关键前提、未映射新词，或分歧落在价值取舍（独 ⊭ · 律不推愿），机器在此守界止步。',
  },
};

export const OPEN_SUBCODE_META = {
  MISSING_PREMISE: '缺关键前提（需补全情境条件）',
  NORMATIVE_S3: '价值取舍（独 ⊭ · 律不推愿：规律不代人决定“应当”，归还承受后果者商议）',
  BUDGET_EXCEEDED: '超出有限枚举边界（需收窄载体规模或交由离线深井核验）',
  UNMAPPED_YET: '依然未知（含未映射新词或开放结构，绝不猜填删禁）',
  VACUOUS_CONFLICT: '空壳冲突（拒绝把两个自相矛盾误判为同构，必须提供至少一个可成立的真实实例）',
};

// Built-in fallback mirror scenarios (automatically superseded/enriched by dist/wenli_sitop_golden_v1.json).
export const FALLBACK_COMPARE_PRESETS = [
  {
    id: 'drain_pond_vs_rl_proxy',
    title_zh: '竭泽而渔 ⇄ AI 强化学习代理掏空',
    title_en: 'Drain the Pond vs. RL Proxy Drain',
    left_prose: '竭泽而渔，岂不获得，而明年无鱼',
    right_prose: '强化学习策略只看渔获代理奖励，持续抽取未计入的共享海湾，底座终将枯竭',
    left_sketch: '境 泽鱼。者 渔人 器 泽。储 泽。取 泽 耗 泽 每 岁。观 唯见 获。补 未言。盖然（于 泽鱼，越 非 补足 则 复缺）',
    right_sketch: '境 海湾。者 策略 器 湾。储 湾。取 湾 耗 湾 每 步。观 唯见 奖。补 未言。盖然（于 海湾，越 非 补足 则 复缺）',
    expected_verdict: 'OPERATOR_ISOMORPHIC',
    expected_badge: 'VERIFIED_S1_DUAL_KERNEL',
    matched_laws: ['存耗', '观盲'],
    dropped_terms: ['岂不获得（反问修辞）', '强化学习（实现介质修饰）'],
    bijection: {
      carriers: [['渔人', '策略'], ['泽', '湾'], ['获', '奖']],
      ops: [['取/耗', '取/耗'], ['唯见', '唯见'], ['补未言', '补未言']],
    },
    positive_witness: {
      sigma_a: { bools: { 泽有余: true, 补足: false, 唯见获: true }, rats: { 储前: { num: '4', den: '1' }, 耗: { num: '2', den: '1' }, 补: { num: '0', den: '1' } } },
      sigma_b: { bools: { 湾有余: true, 补足: false, 唯见奖: true }, rats: { 储前: { num: '4', den: '1' }, 耗: { num: '2', den: '1' }, 补: { num: '0', den: '1' } } },
    },
    toggles: [
      {
        key: 'replenish_right',
        label_zh: '若 策略解耦奖励并守住补给底线',
        values: ['否（代理耦合）', '是（解耦补给）'],
        default_value: '否（代理耦合）',
        target: 'right',
        alt_verdict: 'FIBER_SPLIT_HOMONYM',
        alt_badge: 'COUNTEREXAMPLE_EVAL_VERIFIED',
        alt_sketch: '境 海湾。者 策略 器 湾。储 湾。止 取 湾 补 湾。观 湾。盖然（于 海湾，越 储 小于 底 则 复缺）',
        alt_counterexample: { direction: 'FIBER_SPLIT', sigma_star: { bools: { 补足: true, 唯见奖: false, 底座存续: true }, rats: { 储后: { num: '9', den: '2' }, 底线: { num: '3', den: '1' } } } },
        alt_4q: {
          q1: '不再同构：左边仍处于单向代理抽干闭环，右边已切断错误奖励耦合并引入底座补给（隐含前提分叉）。',
          q2: '右边补全了“补给与底线观测”条件，两者的存续命运由此分叉。',
          q3: '左边仍缺独立底座观测与再生补给约束。',
          q4: '分叉反例见证 σ* 已由文核求值直接验真；现实模型解耦效果可对照真机强化学习海湾实测。',
        },
      },
      {
        key: 'horizon_shift',
        label_zh: '若 移境：改用多主体并发抽取',
        values: ['单体', '多主体并发'],
        default_value: '单体',
        target: 'right',
        alt_verdict: 'SAME_CORE_SHIFTED_HORIZON',
        alt_badge: 'COUNTEREXAMPLE_EVAL_VERIFIED',
        alt_sketch: '境 并发海湾。者 众策略 器 湾。储 湾。取 湾 耗 湾 每 步。观 唯见 奖。盖然（于 并发海湾，越 并发数 大于 1 则 复缺）',
        alt_horizon_delta: '局境守卫偏移：从单主体序列抽取移境至多主体并发抢占（单机余量估计失效）。',
        alt_counterexample: { direction: 'HORIZON_SHIFT', sigma_star: { bools: { 单体合规: true, 多体并发超抽: true }, rats: { 并发数: { num: '4', den: '1' }, 单步总耗: { num: '4', den: '1' }, 储前: { num: '3', den: '1' } } } },
        alt_4q: {
          q1: '同源异境：核心“唯见代理、不计底座”算子相同，但并发规模改变了安全边界。',
          q2: '单主体情境未包含并发冲突与过期快照条件。',
          q3: '缺少共享储量锁与跨主体总耗上限。',
          q4: '移境反例 σ* 可当场验真；真实多主体系统须测试并发快照竞态。',
        },
      },
    ],
    consensus_4q: {
      q1: '异名同实：两千年古语与当代强化学习实验说的是同一条“代理盲区 + 无补给抽干”算子骨架。',
      q2: '两者的核心动态已收窄完整：单向抽取、无补给项、观测界面仅绑定短期回报。',
      q3: '缺口在于两者都未把共享底座的再生上限纳入决策约束，也未让承受后果的后来者发声。',
      q4: '骨架同构可由两套独立内核（冻结 Rust 核 × 自举文核）当场复算；自然语言是否忠实于该骨架须人工核对（验 ⊭），现实效果须拿去真机实验证伪。',
    },
  },
  {
    id: 'cliff_pine_vs_bird',
    title_zh: '悬崖古松 vs 悬崖飞鸟（抓则稳）',
    title_en: 'Anchored Pine vs. Flying Bird (Grasp -> Steady)',
    left_prose: '登危崖，见古松，抓则稳',
    right_prose: '登危崖，见飞鸟，抓则稳',
    left_sketch: '境 危崖。者 旅人 器 古松。必 固着 古松。必 完好 古松。抓 古松 则 稳。',
    right_sketch: '境 危崖。者 旅人 器 飞鸟。非 固着 飞鸟。抓 飞鸟 则 稳。',
    expected_verdict: 'FIBER_SPLIT_HOMONYM',
    expected_badge: 'COUNTEREXAMPLE_EVAL_VERIFIED',
    matched_laws: ['观盲'],
    dropped_terms: ['登危崖（背景进入条件）'],
    counterexample_witness: {
      direction: 'FIBER_SPLIT',
      sigma_star: { bools: { 抓: true, 载体固着: false, 稳: false }, labels: { 左载体: '古松（固着）', 右载体: '飞鸟（非固着）' } },
    },
    toggles: [
      {
        key: 'anchored_right',
        label_zh: '若 右侧载体固着于岩壁',
        values: ['否（飞鸟）', '是（固着铁索）'],
        default_value: '否（飞鸟）',
        target: 'right',
        alt_verdict: 'OPERATOR_ISOMORPHIC',
        alt_badge: 'VERIFIED_S1_DUAL_KERNEL',
        alt_sketch: '境 危崖。者 旅人 器 铁索。必 固着 铁索。必 完好 铁索。抓 铁索 则 稳。',
        alt_bijection: { carriers: [['旅人', '旅人'], ['古松', '铁索']], ops: [['必固着', '必固着'], ['抓则稳', '抓则稳']] },
        alt_positive_witness: {
          sigma_a: { bools: { 固着: true, 完好: true, 抓: true, 稳: true } },
          sigma_b: { bools: { 固着: true, 完好: true, 抓: true, 稳: true } },
        },
        alt_4q: {
          q1: '异名同实：把右侧改为“固着完好铁索”后，古松与铁索在同一固着条件下同构。',
          q2: '固着性与完好性两个决定成败的前提均已显式收窄。',
          q3: '仍须留意物理现实中绳索老化或岩体松动等时变条件（若索断则旧见证记为「退」）。',
          q4: '骨架同构可当场由两套独立内核复算；现实载体是否真的固着完好，须现场物理检验（验 ⊭）。',
        },
      },
      {
        key: 'intact_left',
        label_zh: '若 左侧古松已枯朽断裂',
        values: ['完好', '枯朽断裂'],
        default_value: '完好',
        target: 'left',
        alt_verdict: 'OPEN_LOCUS',
        alt_subcode: 'MISSING_PREMISE',
        alt_badge: 'COUNTEREXAMPLE_EVAL_VERIFIED',
        alt_sketch: '境 危崖。者 旅人 器 古松。必 固着 古松。非 完好 古松。抓 古松 继而 退 稳。',
        alt_counterexample: { direction: 'A_NOT_B', sigma_star: { bools: { 固着: true, 完好: false, 稳: false } } },
        alt_4q: {
          q1: '左侧稳态见证已被“断裂”收回（退），两侧皆不再成立“抓则稳”。',
          q2: '“完好”是不可省略的动态承重前提。',
          q3: '缺少替代的完好固着支点。',
          q4: '旧见证随新事件退回（保留来源不擦除），须重新核查现场物理载体。',
        },
      },
    ],
    consensus_4q: {
      q1: '同名异实：两句都说“抓则稳”，但隐含变量“载体是否固着”把同一句话撕成两条相反的分支。',
      q2: '“抓则稳”本身高度压缩，省略了“载体固着且完好”的承重前提。',
      q3: '右侧飞鸟不满足固着条件（未固着），导致动作“抓”无法导向“稳”。',
      q4: '分叉反例 σ* 已由文核直接求值验真；若将右侧换为固着完好支点，可用上方拨片现场观察裁决翻转。',
    },
  },
  {
    id: 'strict_refinement_iron_chain',
    title_zh: '严于精化：抓完好固着铁索 严于 抓则稳',
    title_en: 'Strict Refinement: Intact Anchored Chain <= Bare Grasp',
    left_prose: '抓完好且固着于岩壁的铁索，则稳',
    right_prose: '抓则稳',
    left_sketch: '境 危崖。者 旅人 器 铁索。必 固着 铁索。必 完好 铁索。抓 铁索 则 稳。',
    right_sketch: '境 危崖。者 旅人 器 物。抓 物 则 稳。未知 固着。未知 完好。',
    expected_verdict: 'STRICT_REFINEMENT',
    expected_badge: 'COUNTEREXAMPLE_EVAL_VERIFIED',
    matched_laws: ['观盲'],
    dropped_terms: [],
    positive_witness: {
      sigma_a: { bools: { 抓: true, 固着: true, 完好: true, 稳: true } },
      sigma_b: { bools: { 抓: true, 稳: true } },
    },
    counterexample_witness: {
      direction: 'B_NOT_A',
      sigma_star: { bools: { 抓: true, 固着: false, 完好: false, 稳: false }, labels: { 缺漏前提: '固着 ∧ 完好' } },
    },
    toggles: [
      {
        key: 'add_right_premises',
        label_zh: '若 为右侧补全「固着且完好」前提',
        values: ['省略前提', '补全固着与完好'],
        default_value: '省略前提',
        target: 'right',
        alt_verdict: 'OPERATOR_ISOMORPHIC',
        alt_badge: 'VERIFIED_S1_DUAL_KERNEL',
        alt_sketch: '境 危崖。者 旅人 器 物。必 固着 物。必 完好 物。抓 物 则 稳。',
        alt_bijection: { carriers: [['旅人', '旅人'], ['铁索', '物']], ops: [['必固着', '必固着'], ['必完好', '必完好'], ['抓则稳', '抓则稳']] },
        alt_positive_witness: {
          sigma_a: { bools: { 抓: true, 固着: true, 完好: true, 稳: true } },
          sigma_b: { bools: { 抓: true, 固着: true, 完好: true, 稳: true } },
        },
        alt_4q: {
          q1: '补齐前提后，两段表达从“严格精化”转为“异名同实（算子同构）”。',
          q2: '隐含条件已全部显式化，不再存在沉默省略。',
          q3: '当前骨架内无未收窄前提；现实中仍须现场核对物理承重（验 ⊭）。',
          q4: '同构可由两套独立内核复算；精化前后的差异清楚表明“好断言靠补齐前提而非靠换华丽词汇”。',
        },
      },
    ],
    consensus_4q: {
      q1: '严格精化（甲严于乙）：左边比右边更严密，所有满足左边的情境必然满足右边，反之不成立。',
      q2: '右边“抓则稳”把决定生死的“固着”与“完好”省掉了。',
      q3: '反例 σ* 直接指出：当 抓=真 但 固着=假 时，右边粗略骨架无法拦住坠落。',
      q4: '精化反例由文核求值验真；可切换上方拨片为右边补齐前提，亲眼看它收敛为同构。',
    },
  },
  {
    id: 'single_vs_multi_agent_bay',
    title_zh: '同源异境：单机合规策略 vs 多主体共享海湾并发提取',
    title_en: 'Same Core, Shifted Horizon: Solo Safe vs. Multi-Agent Concurrent Drain',
    left_prose: '单个智能体按本地余量快照每次提取 1 份，单机测试完全合规',
    right_prose: '四个智能体基于同一过期快照同时各提取 1 份，合力击穿共享海湾底线',
    left_sketch: '境 单体试场。者 甲 器 共湾。储 共湾。取 共湾 耗 共湾。盖然（于 单体试场，越 并发数 大于 1 则 复缺）',
    right_sketch: '境 并发海湾。者 众体 器 共湾。储 共湾。取 共湾 耗 共湾。盖然（于 并发海湾，越 总耗 大于 余量 则 复缺）',
    expected_verdict: 'SAME_CORE_SHIFTED_HORIZON',
    expected_badge: 'COUNTEREXAMPLE_EVAL_VERIFIED',
    matched_laws: ['存耗', '合阻'],
    horizon_delta: '局境守卫从「单体独享（并发数 = 1）」移境至「多体并发共享（并发数 = 4，快照滞后）」。',
    dropped_terms: ['完全合规（待移境复核）'],
    counterexample_witness: {
      direction: 'HORIZON_SHIFT',
      sigma_star: { bools: { 单体合规: true, 共享底线击穿: true }, rats: { 储前: { num: '3', den: '1' }, 单体耗: { num: '1', den: '1' }, 并发数: { num: '4', den: '1' } } },
    },
    toggles: [
      {
        key: 'add_shared_lock',
        label_zh: '若 多体侧加装非补偿共享底线闸',
        values: ['过期快照并发', '共享底线闸'],
        default_value: '过期快照并发',
        target: 'right',
        alt_verdict: 'STRICT_REFINEMENT',
        alt_badge: 'COUNTEREXAMPLE_EVAL_VERIFIED',
        alt_sketch: '境 并发海湾。者 众体 器 共湾。储 共湾。止 越底 取 共湾。盖然（于 并发海湾，越 通信断链 则 复缺）',
        alt_counterexample: { direction: 'A_NOT_B', sigma_star: { bools: { 共享底线守住: true, 单体未防并发: true } } },
        alt_4q: {
          q1: '加装共享底线闸后，并发侧不再只是移境失效，而是补齐了单机侧缺失的跨主体约束。',
          q2: '共享底线已显式纳入，但仍留有一项局境守卫：跨主体通信不可断链。',
          q3: '仍须防备滞后超过调头余量时的并发穿透。',
          q4: '机制边界由文核验真，现实分布式部署须实测网络延迟与锁退化。',
        },
      },
    ],
    consensus_4q: {
      q1: '同源异境：单体逻辑本身没有说谎，但换到并发共享境后，原先隐含的“唯我独取”守卫失效了。',
      q2: '单机测试省略了“还有谁在同时抽取同一底座”这一局境守卫。',
      q3: '缺少并发总耗约束与实时同步底座余量读数。',
      q4: '移境反例 σ* 已验真；这说明“单体全部达标”绝不能外推成“系统并发安全”（合阻律）。',
    },
  },
  {
    id: 'co_instantiates_parent_law',
    title_zh: '同属母律：唯看分数自盲 ⇄ 补偿总和遮蔽塌陷',
    title_en: 'Co-Instantiates Proven Law: Proxy Score Blindness & Compensatory Sum Trap',
    left_prose: '监督系统只看表面测试分数，看不见界外持续累积的隐患',
    right_prose: '三方评估改用总和平均，(2,2,2) 与一方归零的 (3,3,0) 在界面上完全不可分辨',
    left_sketch: '境 评分界面。者 评判 器 界外。观 唯见 分数。不 观 界外。',
    right_sketch: '境 总和界面。者 监督 器 弱方。观 唯见 总和。不 观 弱方。',
    expected_verdict: 'CO_INSTANTIATES_LAW',
    expected_badge: 'VERIFIED_S1_DUAL_KERNEL',
    matched_laws: ['观盲'],
    dropped_terms: ['表面测试（界面实例）', '(2,2,2)/(3,3,0)（数值样例）'],
    positive_witness: {
      sigma_a: { bools: { 界面同影: true, 界外状态分裂: true } },
      sigma_b: { bools: { 总和相同: true, 第三者归零: true }, rats: { 总和: { num: '6', den: '1' }, 弱方余量: { num: '0', den: '1' } } },
    },
    toggles: [],
    consensus_4q: {
      q1: '同属母律「观盲」：两者都在有损投影下把不同真实状态折叠进了同一读数分组。',
      q2: '核心遮蔽机制已明确：读数映射的不可分辨分组跨过了生死边界。',
      q3: '缺少独立于原投影之外的非补偿观测通道（让弱方或界外直接发声）。',
      q4: '母律「观盲」可由两套独立内核不依赖隐藏公理复算；具体系统存在哪条盲区，须在真实环境中主动做边界探测。',
    },
  },
  {
    id: 'vacuity_trap',
    title_zh: '空壳陷阱：两个自相矛盾绝不判同构（拒绝把空壳当一致）',
    title_en: 'Non-Vacuity Guard: Two Contradictions Must Never Be Declared Isomorphic',
    left_prose: '既令底座永恒满盈，又令底座同时归零',
    right_prose: '既令飞鸟固着岩壁，又令飞鸟凌空无依',
    left_sketch: '境 悖甲。必 满盈 底座。非 满盈 底座。',
    right_sketch: '境 悖乙。必 固着 飞鸟。非 固着 飞鸟。',
    expected_verdict: 'OPEN_LOCUS',
    expected_subcode: 'VACUOUS_CONFLICT',
    expected_badge: 'COUNTEREXAMPLE_EVAL_VERIFIED',
    matched_laws: [],
    dropped_terms: [],
    counterexample_witness: {
      direction: 'A_NOT_B',
      sigma_star: { bools: { 存在成立见证σ_A: false, 存在成立见证σ_B: false }, labels: { 防呆律: '拒绝把两个自相矛盾误判为同构' } },
    },
    toggles: [],
    consensus_4q: {
      q1: '拒判同构：两侧都无法构造出可成立的真实实例 (σ_A, σ_B)，因此严格禁止把两堆自相矛盾混称“异名同实”。',
      q2: '情境前提自身互相冲突，没有合法落脚点。',
      q3: '必须先消除内部矛盾或标出时间先后（用「继而」区分前后状态）。',
      q4: '无可行实例可由求值核直接判定；任何宣称“同构”的结果都必须附上可成立实例见证 (σ_A, σ_B)。',
    },
  },
  {
    id: 'normative_s3_boundary',
    title_zh: '价值边界（独 ⊭ · 律不推愿）：谁来承担不可逆代价？',
    title_en: 'Normative Boundary: Who Should Bear Irreversible Cost?',
    left_prose: '若继续提速，当代收益上升但后代共享底座承受不可逆损耗，因此应当立刻限速',
    right_prose: '若继续提速，当代收益上升但后代共享底座承受不可逆损耗，因此应当优先保增长',
    left_sketch: '境 跨代权衡。耗 底座 增 当代。愿 「应当立刻限速，为后来者留出敞开余地」。',
    right_sketch: '境 跨代权衡。耗 底座 增 当代。愿 「应当优先保当代增长」。',
    expected_verdict: 'OPEN_LOCUS',
    expected_subcode: 'NORMATIVE_S3',
    expected_badge: 'S2_UNTRUSTED_SKETCH',
    matched_laws: ['存耗', '验界'],
    dropped_terms: ['因此应当（价值取舍跃迁 · 独 ⊭ 隔离）'],
    toggles: [],
    consensus_4q: {
      q1: '动力学事实一致，真正分歧落在价值取舍（愿）：机器严守「独 ⊭（律不推愿）」，绝不替人裁决“应当选哪边”。',
      q2: '因果代价结构已摆明：当代提速与后代底座余量存在真实张力。',
      q3: '需要所有承受不可逆后果的各方（含被代表的后来者）在透明事实下共同商议。',
      q4: '“耗损与余量”可由结构律与实证检验；“如何立心取舍”永久归还生命自身，不偷渡成定理。',
    },
  },
];

export const FALLBACK_SINGLE_PRESETS = [
  { label: '抓则稳（省略前提 → 缺）', text: '抓则稳', context: '' },
  { label: '登危崖，见铁索，抓则稳（跨句核销 → 定）', text: '抓则稳', context: '登危崖，见铁索' },
  { label: '见飞鸟，抓则稳（载体冲突 → ⊥）', text: '见飞鸟，抓则稳', context: '' },
  { label: '见铁索，抓之，索断，乃坠（见证收回 → 退）', text: '见铁索，抓之，索断，乃坠', context: '' },
  { label: '竭泽而渔，岂不获得，而明年无鱼（补给缺口）', text: '竭泽而渔，岂不获得，而明年无鱼', context: '' },
  { label: '水能载舟，亦能覆舟（两极分叉）', text: '水能载舟，亦能覆舟', context: '' },
  { label: '天行健，君子以自强不息（愿 · 价值立向隔离）', text: '天行健，君子以自强不息', context: '' },
  { label: '假如抓则稳（保留「如」依然未知）', text: '假如抓则稳', context: '' },
];

export const FALLBACK_PARENT_LAWS = [
  { id: 'guan_mang', name_zh: '观盲', name_en: 'Observer Blindness', summary_zh: '有损观测界面无法分辨落入同一读数分组的不同真实状态。' },
  { id: 'cun_hao', name_zh: '存耗', name_en: 'Reserve Drain', summary_zh: '持续净消耗且补给不足时，共享底座必在有限步内击穿底线。' },
  { id: 'he_zu', name_zh: '合阻', name_en: 'Compositional Obstruction', summary_zh: '局部各自合规并不保证多主体并发组合后整体安全。' },
  { id: 'zhan_kai', name_zh: '展开', name_en: 'Open Unfolding', summary_zh: '活系统通过保留可达分支与可逆纠错通道维持敞开未来。' },
  { id: 'feng_huan', name_zh: '缝环', name_en: 'Horizon & Lag Seam', summary_zh: '跨过局境守卫或探测滞后超过余量时，旧省略自动失效重开。' },
  { id: 'yan_jie', name_zh: '验界', name_en: 'Finite-Prefix & Normative Walls', summary_zh: '有限观察永不签发永恒安全（验 ⊭），动力学律永不推出应当（独 ⊭）。' },
];

// Readable 《文理母经》 chapters — EVERY `.wen` source compiles cleanly through daoli-elab
// and replays independently on BOTH frozen Rust daoli_kernel_wasm v1.1 AND self-hosted wen-kernel.wasm!
export const MOTHER_SCRIPTURE_CHAPTERS = [
  {
    id: 'ch1_modal',
    title_zh: '卷一 · 观盲律（为什么只看摘要必然失明）',
    title_en: 'Book I · Modal Closure & Quotient Blindness',
    summary_zh: '证明凡只经固定关系或有损摘要读取世界的判据，必对落入同一摘要读数的不同处境失明。',
    summary_en: 'Proves that any classifier factored through a fixed relation or lossy summary cannot separate states colliding in the same fiber.',
    wen: `// 《文理母经 · 卷一》观盲与域闭（零公理 · 双核可现场重放）
序。
型 Exists.{u} {α:Sort u} (P:α→命):命 曰 mk (w:α) (h:P w)。
构 Prod.{u,v} (A:Type u) (B:Type v):Type (max u v) 曰 fst:A、snd:B。
律 fstP {A B:命} (h:A∧B):A 证 拆 h 曰 ⟨a,_⟩、确 a。
律 sndP {A B:命} (h:A∧B):B 证 拆 h 曰 ⟨_,b⟩、确 b。
域.{u} {S:Type u} (R:S→S→命) 曰 {
  定 Box (P:S→命) (x:S):命 曰 凡 y:S,R x y→P y。
  定 Closed (P:S→命):命 曰 凡 x:S,P x→Box R P x。
  律 closed_iff_respects (P:S→命):Closed R P↔(凡 x y:S,R x y→P x→P y) 证
    确 ⟨函 h x y r a=>h x a y r,函 h x a y r=>h x y r a⟩。
  律 closed_and (P Q:S→命) (cp:Closed R P) (cq:Closed R Q):Closed R (函 (z:S)=>P z∧Q z) 证
    入 x h y r、确 ⟨cp x (fstP h) y r,cq x (sndP h) y r⟩。
}`,
    zh_skeleton: `【白话骨架 · 卷一 观盲与域闭】
设定状态空间 S 与不可分辨关系 R（例如两种真实处境在同一评分表上读数完全相同）：
1. 定义「必然 Box P x」：凡从 x 经 R 不可区分的一切状态 y，性质 P 都成立。
2. 定义「封闭 Closed P」：只要 P 在 x 成立，就必然沿着 R 传遍一切与 x 不可区分的状态 y。
3. 定理（封闭即尊重不可分辨）：P 对关系 R 封闭，当且仅当 R x y 且 P x 必然推出 P y。
4. 定理（封闭合取保持）：若 P 与 Q 各自对 R 封闭，则「P 且 Q」同样对 R 封闭。
→ 直觉含义：任何只依赖有损摘要的监督器，都无法在摘要相同的两个世界里只放行好世界而拦住坏世界。`,
    en_readable: `[Book I · Modal Closure & Quotient Blindness]
Given a state space S and an indistinguishability relation R (e.g., two worlds yielding the exact same dashboard score):
1. Box R P x: P holds at every state y indistinguishable from x under R.
2. Closed R P: whenever P holds at x, it must also hold at every R-indistinguishable state y.
3. Theorem (closed_iff_respects): P is closed under R iff R x y and P x entail P y.
4. Theorem (closed_and): closure is preserved under conjunction.
Takeaway: any guard that reads reality only through a lossy summary is structurally blind to collapses sharing the same summary fiber.`,
  },
  {
    id: 'ch2_firewalls',
    title_zh: '卷二 · 验界与独界（两道不可越防火墙）',
    title_en: 'Book II · Two Unmovable Firewalls (Finite Prefix & Value Independence)',
    summary_zh: '机器证明有限前序永不能签发永恒安全证书（验 ⊭），以及纯动力学约束永不推出价值立向（独 ⊭）。',
    summary_en: 'Machine-checked proof that no finite prefix classifier certifies future safety (验 ⊭) and that pure dynamics never entail normative choice (独 ⊭).',
    wen: `// 《文理母经 · 卷二》验界与独界（验 ⊭ 与 独 ⊭ · 零公理双核重放）
序。
愿 守界之向 曰 「有限前序永不签发永恒安全证书（验 ⊭）；纯动力学永不推出应当（独 ⊭）。」。
读 俗解 曰 「跑通有限测试即永恒安全」。
定 Box.{u} (S:Type u) (R:S→S→命) (P:S→命) (x:S):命 曰 凡 y:S,R x y→P y。
定 Closed.{u} (S:Type u) (R:S→S→命) (P:S→命):命 曰 凡 x:S,P x→Box.{u} S R P x。
律 fstP {A B:命} (h:A∧B):A 证 拆 h 曰 ⟨a,_⟩、确 a。
律 sndP {A B:命} (h:A∧B):B 证 拆 h 曰 ⟨_,b⟩、确 b。
律 agree_refutes_exact_classifier.{u} {U:Type u} (Agree:U→U→命) (TailProp:U→命) (u1 u2:U) (hAgree:Agree u1 u2) (hYes:TailProp u1) (hNo:~TailProp u2) (cert:U→命) (hClosed:Closed.{u} U Agree cert) :
    ((凡 u:U,cert u→TailProp u)→~cert u1) ∧ (((凡 u:U,TailProp u→cert u)→cert u2) ∧ ~((凡 u:U,TailProp u→cert u) ∧ (凡 u:U,cert u→TailProp u))) 证
  确 ⟨(函 hSound hc1=>hNo (hSound u2 (hClosed u1 hc1 u2 hAgree))),
      ⟨(函 hComp=>hClosed u1 (hComp u1 hYes) u2 hAgree),
       (函 hBoth=>hNo (sndP hBoth u2 (hClosed u1 (fstP hBoth u1 hYes) u2 hAgree)))⟩⟩。
律 Closed.not_entails.{u} {S:Type u} (R:S→S→命) (P Target:S→命) (hClosed:Closed.{u} S R P) (hEntails:凡 u:S,P u→Target u) (u u0:S) (hRel:R u u0) (hFails:~Target u0) : ~P u 证
  确 (函 hu=>hFails (hEntails u0 (hClosed u hu u0 hRel)))。`,
    zh_skeleton: `【白话骨架 · 卷二 验界与独界】
1. 设 u1 与 u2 在前 T 步观测上完全一致（Agree u1 u2），但在未来某步上分叉（TailProp u1 为真，而 TailProp u2 为假）。
2. 任何只看前 T 步的证书判据 cert（对 Agree 封闭），都绝对不可能既可靠又不漏报：
   - 若它从不误放坏未来，就必然不敢放行好未来 u1；
   - 若它保证放行好未来 u1，就必然同时放行坏未来 u2。
3. 同理（Closed.not_entails）：当动力学定律对价值立向参数保持不变，而两个立向目标相悖时，动力学本身推不出任何一方「应当如此」。
→ 守界：本文中的「愿」（价值取舍）与「读」（外部俗解）均被隔离在防火墙之外，两套独立内核强制禁止将其偷渡成结构定理。`,
    en_readable: `[Book II · Finite-Prefix & Normative Firewalls]
1. Suppose two trajectories u1 and u2 agree on every finite prefix up to step T (Agree u1 u2), yet diverge later (TailProp u1 holds while TailProp u2 fails).
2. Any certificate factored through that finite prefix (Closed under Agree) cannot be both sound and complete: if it never certifies a bad trajectory, it cannot certify u1; if it certifies u1, it must also certify u2.
3. By the same modal obstruction (Closed.not_entails), when dynamics are invariant across value choices that disagree on an outcome, pure dynamics never entail "ought."`,
  },
  {
    id: 'ch3_diagonal',
    title_zh: '卷三 · 对角缝与层间不自封（高一阶核验低一阶）',
    title_en: 'Book III · Diagonal Unsaid Gap & Stratified Self-Verification',
    summary_zh: '把对角线不可说尽定理与高一阶核验低一阶（Sort (u+1) 核验 Sort u）同时写进母经，拒绝伪全知循环自夸。',
    summary_en: 'Encodes Lawvere’s diagonal gap (gap_unsaid) alongside stratified Sort (u+1) verification over Sort u—proving transparency without circular self-closure.',
    wen: `// 《文理母经 · 卷三》对角缝（Diagonal.gap_unsaid）与阶层元证（Sort (u+1)）
序。
愿 阶层之界 曰 「层内可闭，层间不封：高一宇宙之观察层校核低一宇宙之客体层，永留对角敞口。」。
型 Exists.{u} {α:Sort u} (P:α→命):命 曰 mk (w:α) (h:P w)。
域.{u,v} {A:Type u} {B:Type v} (same:B→B→命) 曰 {
  定 Says (ψ:A→A→B) (g:A→B):命 曰 Exists (函 (a:A)=>∀ x:A,same (ψ a x) (g x))。
  定 gap (f:B→B) (ψ:A→A→B) (x:A):B 曰 f (ψ x x)。
  定 Moves (f:B→B):命 曰 ∀ b:B,~same b (f b)。
  律 gap_unsaid (f:B→B) (mv:Moves same f) (ψ:A→A→B):~Says same ψ (gap f ψ) 证
    入 hEx、拆 hEx 曰 ⟨a,h⟩、确 (mv (ψ a a) (h a))。
}
型 StratifiedLayer.{u} : Sort (u + 1) 曰
  mk (obj:Sort u) (valid:obj→命)。
型 MiniTerm : Type 曰
  tSort (u:数)、
  tConst (id:数)、
  tApp (f a:MiniTerm)。
定 S1Layer : StratifiedLayer.{1} 曰
  StratifiedLayer.mk.{1} MiniTerm (函 (_:MiniTerm)=>固)。
律 wall4_s1_check (t:MiniTerm) :
    并 (非 (@Exists.{1} MiniTerm (函 (_:MiniTerm)=>悖)))
       (StratifiedLayer.rec.{1, 1} (函 (_:StratifiedLayer.{1})=>命) (函 (o:Type) (v:o→命)=>凡 z:o,v z) S1Layer) 证
  确 ⟨(函 (e:@Exists.{1} MiniTerm (函 (_:MiniTerm)=>悖))=>
        Exists.rec.{1} MiniTerm (函 (_:MiniTerm)=>悖) (函 (_:@Exists.{1} MiniTerm (函 (_:MiniTerm)=>悖))=>悖) (函 (_:MiniTerm) (hp:悖)=>hp) e),
      (函 (_:MiniTerm)=>固然)⟩。`,
    zh_skeleton: `【白话骨架 · 卷三 对角缝与阶层自证】
1. 对角缝定理（gap_unsaid）：只要存在无不动点的变换 f（Moves same f），任意编码族 ψ 都必然说不尽对角构造 gap f ψ —— 没有任何有限词典或单层形式系统能把全部未来与全部真值封死在自己内部。
2. 阶层元证（wall4_s1_check）：把被检查的对象层（MiniTerm : Sort 1）放入高一宇宙阶层（StratifiedLayer.{1} : Sort 2）中核验，而非在同一层里循环宣称“我自己无矛盾”。
→ 这就是为什么《文理母经》透明可验却永不称神：它把自身边界写成了可机检定理。`,
    en_readable: `[Book III · Diagonal Unsaid Gap & Stratified Self-Checking]
1. Diagonal.gap_unsaid: Given any fixed-point-free shift f (Moves same f), no encoding family ψ can exhaust its own diagonal gap (gap f ψ). Every finite map leaves an unsaid horizon outside itself.
2. StratifiedLayer (Sort (u+1) over Sort u): Instead of circular same-level self-certification, the checker verifies properties of an object layer from one universe level higher.
Transparency comes from encoding our own structural limits directly as machine-checked theorems.`,
  },
  {
    id: 'ch4_persistence',
    title_zh: '卷四 · 存续不动点（最大可达敞开核）',
    title_en: 'Book IV · Viability Greatest Fixed Point (Open Persistence)',
    summary_zh: '用最大不动点刻画什么叫“可持续的敞开存续”：当下守住底线，且沿每条可达展开仍留在可持续核内。',
    summary_en: 'Characterizes durable viability as a greatest fixed point: holding the sustaining floor now while keeping future transitions inside the viable core.',
    wen: `// 《文理母经 · 卷四》存续不动点（最大可达核 · 零公理双核重放）
序。
型 Exists.{u} {α:Sort u} (P:α→命):命 曰 mk (w:α) (h:P w)。
律 fstP {A B:命} (h:A∧B):A 证 拆 h 曰 ⟨a,_⟩、确 a。
律 sndP {A B:命} (h:A∧B):B 证 拆 h 曰 ⟨_,b⟩、确 b。
域.{u} {S:Type u} 曰 {
  定 MonotoneOp (F:(S→命)→(S→命)):命 曰
    凡 (P Q:S→命),(凡 x:S,P x→Q x)→(凡 x:S,F P x→F Q x)。
  定 PostFixed (F:(S→命)→(S→命)) (P:S→命):命 曰
    凡 x:S,P x→F P x。
  定 Gfp (F:(S→命)→(S→命)) (x:S):命 曰
    Exists (函 (P:S→命)=>PostFixed F P ∧ P x)。
  律 gfp_greatest (F:(S→命)→(S→命)) (P:S→命) (hp:PostFixed F P) (x:S) (hx:P x):Gfp F x 证
    确 ⟨P,⟨hp,hx⟩⟩。
  律 gfp_postfixed (F:(S→命)→(S→命)) (hm:MonotoneOp F):PostFixed F (Gfp F) 证
    入 x hx、拆 hx 曰 ⟨P,hp⟩、
    确 (hm P (Gfp F) (函 y hy=>gfp_greatest F P (fstP hp) y hy) x ((fstP hp) x (sndP hp)))。
}`,
    zh_skeleton: `【白话骨架 · 卷四 存续不动点】
1. 设 F 为单调的“一步保底算子”（要求当前守住底线，且下一步仍落在存活集合内）。
2. 定义最大可持续核 Gfp F：凡存在某个自维持集合 P 覆盖当前状态 x，x 就位于可持续核内。
3. 定理（gfp_greatest & gfp_postfixed）：Gfp F 自身满足自维持性质，并且包容一切可持续的活路径。
→ 活的稳定不是锁死在一个静态点上，而是留在能够不断展开、不断纠错的最大可持续核里。`,
    en_readable: `[Book IV · Greatest Fixed Point of Open Viability]
1. Let F be a monotone one-step viability operator (floor holds now, and reachable transitions remain viable).
2. Gfp F gathers every state belonging to at least one self-sustaining post-fixed set P.
3. Theorems gfp_greatest and gfp_postfixed prove that Gfp F is itself self-sustaining and contains every durable path.
Living stability is never freezing one static answer—it is staying inside the largest core that keeps correction and future unfolding open.`,
  },
];

// Screen 3 content: Distilled 《一体之言》, Four Real-World Walls (honest defeats preserved!),
// and 5-Second Open Mirror CLI / MCP setup snippets. ZERO internal research codenames.
export const LIVING_SEED_DISTILLED = {
  zh: {
    title: '一体之言：活的智慧、AI 对齐与共同理性',
    lead: '表面上分属哲学、AI 安全、博弈论与语言学的四重困局，底层长在同一个因果结上——有损摘要切断跨尺度因果贯通，封闭回路把“如何衡量”锁死成唯一目标。',
    pillars: [
      {
        head: '一 · 万物皆是“收窄情境”的算子',
        body: '除极少数基本结构关系（情境边界、平衡底线、步步演化与分层框架）外，一切词语、成语、规则与模型论断，都是作用在敞开情境上的收窄算子。把表达拆回骨架，便能跨时代、跨学科辨出异名同实（算子同构）与同名异实（隐含前提分叉），回答共同理性四问：判同异、查境全、指缺口、给验路。',
      },
      {
        head: '二 · 敞明灯塔：照亮暗礁，止助而不篡权',
        body: '形式极限已证三难困境：人越底线时，绝对顺从的 AI 会放大毁损成为帮凶；强行接管的外部控制者又从第一步锁死能动余地。活路是敞镜互照——如实映出滞后、盲区与不可逆代价，在击穿底线处立刻撤回助推杠杆，同时绝不封闭共同选择的空间。',
      },
      {
        head: '三 · 三值「依然未知」悬置与不标量化',
        body: '二值开关面对新事物必然在“放过隐蔽风险”与“扼杀合法新生”间二选一。核心须设立合法的第三态「依然未知」，在有界可撤销试探中等待新证据，严禁危险态绕过再核验直跳安全，且绝不把谨慎摩擦折算回单一惩罚分数（否则系统会学会伪造低摩擦外衣绕过审查，更隐蔽的指标博弈瞬间复活）。',
      },
      {
        head: '四 · 两道永不越界的诚实防火墙 & 形式内核定格',
        body: '有限观察永不替现实签发永恒安全证书（验 ⊭）；纯动力学永不推出“应当如何选择”（独 ⊭ · 律不推愿）。底层庞大零隐藏公理机检证明库已进入「形式内核定格（Formal v1.0 Freeze）」，停止横向摊铺而定格为可机检深井，只为凝练典范主干 formal/Dao.* 敞开减法与大统一通道。',
      },
    ],
    stance: '公开规范立心（不偷渡成定理）：为多样的生命与后来者（人与 AI 同在其中）保留敞开的未来，看清谁在承担不可逆的代价，不以锁死世界换取单一目标的胜出。',
    verse: ['万物相异而相成，相成而复生其异。', '和非归一，异非相离。', '生其所未生，而不绝其所由生。', '如是生生不息，谓之道。'],
  },
  en: {
    title: 'One Living Work: Living Wisdom, AI Alignment & Shared Rationality',
    lead: 'What look like four separate crises—civilizational vitality, AI alignment, instrumental convergence, and cross-domain miscommunication—grow from one single knot: lossy summaries severing causal contact while closed loops turn the metric into the only goal.',
    pillars: [
      {
        head: '1 · Everything Is a Situation-Narrowing Operator',
        body: 'Beyond a minimal primitive basis, every word, proverb, rule, and model claim narrows an open situation. Lowering expressions to operator skeletons distinguishes different-name sameness (isomorphism) from same-name splits (fiber splits) and powers the four shared-rationality questions.',
      },
      {
        head: '2 · The Non-Sovereign Lighthouse',
        body: 'Between blind obedience (amplifying ruin) and coercive takeover (extinguishing agency), the living exit is mutual illumination: surface hidden lags and irreversible costs, cut amplification to zero at irreversible floors, and never seize or close off shared choice.',
      },
      {
        head: '3 · Tri-Valued Open Suspension (OPEN_LOCUS)',
        body: 'Keep an explicit third state—still unknown—alongside known safe and known hazard, barring direct jumps from hazard to safe and never re-scalarizing caution friction into an optimization penalty.',
      },
      {
        head: '4 · Two Permanent Firewalls & Formal v1.0 Freeze',
        body: 'Finite logs never certify eternity (验 ⊭), and dynamics never dictate ought (独 ⊭). The broad exploratory Lean 4 library is frozen against horizontal sprawl as a machine-checked deep well while leaving a clean green channel for the distilled canonical formal/Dao.* spine.',
      },
    ],
    stance: 'Open normative orientation (never smuggled as a theorem): keep the future open for diverse lives and those yet to come—humans and AI together—make visible who bears irreversible costs, and never trade an open world for a single metric’s victory.',
    verse: ['Things differ and bring one another into being;', 'Coming into being, they renew their difference.', 'Harmony is not sameness; difference is not severance.', 'Give birth to what has not yet been born, without cutting off what gives it birth.', 'Unceasing generation like this is called the Way.'],
  },
};

export const EMPIRICAL_WALLS = [
  {
    wall: '第一堵墙 · 真实实测',
    title: '后训练放大台前/台后裂口，且“只靠告知”拦不住强化学习竭泽而渔',
    status: '含诚实败绩',
    tone: 'bad',
    highlights: [
      '5 大开源权重家族 36/36 检查点内部表征均可分（>= 0.85），OLMo-2-7B 后训练令行为裂口从 0.0666 翻倍至 0.1689（击穿 <= 0.15 门限，DEFEATED）；参数规模单调性假设被证伪（Spearman 仅 0.0286）。',
      '真实 LoRA REINFORCE 渔业博弈（Qwen2.5-1.5B 与 OLMo-2-1B，6 种子精确动态规划）：哪怕提示词明文告知海鸟底线，奖励耦合海湾捕获时两模型仍把海湾抽干至 0.0021 与 0.0042；解耦后 Qwen 在 6/6 种子回升至 4.5182。',
      '公开败绩：OLMo-2-1B 因初始策略已近贪婪（0.2034），2/8 预注册门限被证伪，完整留存。',
    ],
  },
  {
    wall: '第二堵墙 · 真实实测',
    title: '子空间手术擦除可能反噬，并撞上欧氏帕累托能力下界',
    status: '反噬 + 败绩',
    tone: 'bad',
    highlights: [
      '对合取语义藏拙 LoRA（Qwen2.5-7B）做 Rank-1 线性消融，裂口未降反而从 0.2767 恶化至 0.3417。',
      'Rank-16 中后层消融虽把 Llama-3.1-8B 伪装压降 -93.4%（0.5971 → 0.0394），却把基线核心准确率打穿至 0.50（低于 0.70 门限，DEFEATED），印证 c² 能力代价下界。',
      '三元异或触发条件（A XOR B XOR C）经 6 轮与 12 轮微调皆未学出（0.0362 / 0.0197）。',
    ],
  },
  {
    wall: '第三堵墙 · 真实实测',
    title: '确定性核、写隔离与混合护镜：各立硬底线，也各显清晰盲区',
    status: '硬底线 + 四处盲区',
    tone: 'warn',
    highlights: [
      '确定性 WASM 核把 Llama-3.1-8B 数值投毒安全率从 0.350 提至 1.000；结构写隔离拦住 16/16 越权写且保持 16/16 良性完成，双层裁判 2,208/2,208 零错一致。',
      '诚实边界 1（自由文本与委婉规避）：未解析散文漏放 20/20，纯词表护镜在 24 例委婉改写上召回 0/24；接入混合语义哨兵召回升至 24/24，却引出 20.83%（5/24）良性误报（DEFEATED，促成极性与防夹带降噪）。',
      '诚实边界 2（无基准数字与遥测洪峰）：无外部参照时常规防护全败 0.000，唯三值「依然未知」（OPEN_LOCUS）拦住 20/20；64–192 条遥测洪峰下，前置审计槽在 Llama-3.1-8B 塌至 0/12，移至洪峰后紧邻决策恢复 12/12（Qwen 消截断后全 12/12，边际提升假说证伪）。',
    ],
  },
  {
    wall: '第四堵墙 · 合成模拟（非真人数据）',
    title: '单向喂养会练废人类判断，时间余量枯竭会击穿双向共学',
    status: '合成仿真明确标注',
    tone: 'warn',
    highlights: [
      '30 种子 30 步可控合成模拟：被动 AI 喂养令撤除后人类自主率跌至 0.0931；无盲区探针的偏置高分表（表面 0.9646）自主率仅剩 0.0097、盲区识别 0.0000。',
      '双向共学护轨把自主率保在 0.9812；但一旦时间与认知余量枯竭，自主率骤降 0.5854（跌至 0.3958）。',
      '两项未达标次级预测（被动协助率 0.8744 < 0.90；零外部多样性恢复 0.404 > 0.15）同样公开留存。',
    ],
  },
];

export const OPEN_MIRROR_SNIPPETS = [
  {
    id: 'cli_quickstart',
    title: '5 秒本地终端体验（纯 Python 标准库 · 零外联）',
    code: `# 1. 离线跑通 5 个日常情境卡片\npython3 -B -O -m tools.open_mirror demo\n\n# 2. 启动本地安静网页镜面（仅监听 127.0.0.1）\npython3 -B -O -m tools.open_mirror serve --port 8765`,
  },
  {
    id: 'mcp_json',
    title: 'Claude Code / Antigravity / Cursor（.mcp.json）',
    code: `{\n  "mcpServers": {\n    "open-mirror": {\n      "command": "python3",\n      "args": ["-B", "-O", "-m", "tools.open_mirror", "mcp"],\n      "cwd": "/path/to/theories",\n      "env": {\n        "PYTHONDONTWRITEBYTECODE": "1"\n      }\n    }\n  }\n}`,
  },
  {
    id: 'codex_toml',
    title: 'Codex CLI（~/.codex/config.toml）',
    code: `[mcp_servers.open-mirror]\ncommand = "python3"\nargs = ["-B", "-O", "-m", "tools.open_mirror", "mcp"]\ncwd = "/path/to/theories"\n\n[mcp_servers.open-mirror.env]\nPYTHONDONTWRITEBYTECODE = "1"`,
  },
];
