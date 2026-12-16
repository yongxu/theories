// Pure-offline bilingual (Chinese-primary + full English toggle) content & fallback presets
// for the 3-Screen Living Workbench.
// ZERO internal research codenames, ZERO external URLs, ZERO floating-point wire payloads.

// Single source of truth for cutover portability (Step 3 cutover flips 1 line: 'mirror' / 'wen/web').
export const REPO_LAYOUT = Object.freeze({
  mirrorModule: 'mirror',
  webRoot: 'wen/web',
});

export const UI_I18N = {
  zh: {
    page_title: '见道 · 活文工作台',
    brand_name: '活文工作台',
    brand_sub: '离线可验 · 改证明证书 1 比特即拒收',
    nav_aria: '主工作台三屏',
    nav_s1: '一 · 问境与同异之镜',
    nav_s2: '二 · 自证之经',
    nav_s3: '三 · 立言 · 实证 · 敞镜',
    lang_toggle_text: 'EN',
    lang_toggle_aria: 'Switch language to English',
    audit_enter: '专业审计模式 / Audit Workbench',
    audit_exit: '返回活文三屏',
    offline_pill: '本地离线 · 零联网 · 零外部依赖',
    s1_eyebrow: '屏一 · 问境得理与同异之镜',
    s1_title: '万物皆是“收窄情境”的算子',
    s1_sub: '每一句话、一条规则或一个模型判断，本质上都在把敞开的现实收窄到某些隐含前提里。把两段跨时代、跨学科的表达拆回最小条件骨架，立刻照出它们究竟是异名同实，还是同名异实。',
    fw1_tag: '验 ⊭',
    fw1_short: '有限校验永不替现实签发永恒安全证书',
    fw2_tag: '独 ⊭（律不推愿）',
    fw2_short: '结构规律只照亮暗礁，推不出“应当如何选择”',
    s1_tamper_cta: '不想轻信作者？去「二 · 自证之经」亲手翻转证明证书 1 比特试毒 →',
    s1_mode_aria: '屏一模式切换',
    s1_mode_compare: '同异之镜 · 双表达比对',
    s1_mode_single: '问境得理 · 单表达反推',
    s1_presets_aria: '精选跨时代对照样例',
    s1_presets_extra_aria: '更多对照样例',
    s1_left_prose_label: '表达甲 · 原句',
    s1_right_prose_label: '表达乙 · 对照句',
    s1_prose_pill: '自然语言输入',
    s1_left_prose_ph: '输入第一段表达，例如：竭泽而渔，岂不获得，而明年无鱼',
    s1_right_prose_ph: '输入第二段表达，例如：强化学习策略只看代理奖励持续抽干共享底座',
    s1_left_sketch_label: '可编辑骨架文（甲）',
    s1_right_sketch_label: '可编辑骨架文（乙）',
    s1_sketch_draft_note: '自然语言翻译草案（需人核对 / 验⊭）',
    s1_sketch_ph: '骨架文（可自行修改前提并复算）',
    s1_origin_l1: '我已核对上方骨架文，按原生骨架文（跳过自然语言猜测）送交两套独立内核复算',
    s1_run_compare: '立即照见同异',
    s1_single_preset_label: '精选样例',
    s1_single_text_label: '待反推之表达（文言或中文短句）',
    s1_single_text_ph: '例如：抓则稳',
    s1_single_ctx_label: '可选上文情境（保留前句已提供的条件，避免漏判）',
    s1_single_ctx_ph: '例如：登危崖，见铁索（留空则仅分析主句）',
    s1_run_single: '问境得理 · 反推隐含前提',
    s2_eyebrow: '屏二 · 自证之经',
    s2_title: '一卷在浏览器里当场自证的《文理母经》',
    s2_sub: '不必轻信任何声明：一键在您本机的零联网沙箱里重跑编译器自编译不动点、情境算子核、两个独立内核互验、高一阶元证与对角缝，还可以亲手翻转 1 比特看它被当场拒收。',
    s2_b1_tag: '不自封',
    s2_b1_text: '把对角线不可说尽定理与高阶分层写进经文',
    s2_b2_tag: '双核互验',
    s2_b2_text: '两套独立内核（冻结 Rust 核 × 自举文核）各自复算',
    s2_sp_kicker: '一键现场离线全链自证',
    s2_sp_title: '5 步实跑全链路（全部本机执行 · 零伪造）',
    s2_sp_run: '运行全链离线自证',
    s2_sp_tamper: '亲手翻转证明证书 1 比特试毒',
    s2_sp_note: '依次实测：① 自举编译器比特不动点（wen-stage2 == wen-stage3）· ② 情境算子核重放（wen-sitop.wasm）· ③ 两套独立内核互验（冻结 Rust 核 × 自举文核）· ④ 层间不自封元证（高一阶核验与对角线敞口）· ⑤ 证明证书 1 比特篡改与外部污点拦截。',
    s2_sc_kicker: '可读《文理母经》',
    s2_sc_title: '古典文 ⇄ 白话骨架 ⇄ English 三面可读，逐卷现场用两套独立内核重验',
    s2_surface_aria: '母经可读表面切换',
    s2_surf_wen: '文（源码）',
    s2_surf_zh: '白话骨架',
    s3_eyebrow: '屏三 · 立言 · 实证 · 敞镜',
    s3_title: '精粹立言、四堵硬墙（三真机 + 一仿真）与 5 秒敞镜接入',
    s3_sub: '把活的智慧、AI 对齐与共同理性合为一处；全部实测与仿真败绩公开摆在台前；五秒把敞镜（Open Mirror）接入日常人机协作。',
    s3_b1_tag: '零藏拙',
    s3_b1_text: '全部预注册 DEFEATED 败绩原样保留',
    s3_b2_tag: '零依赖',
    s3_b2_text: '纯 Python 标准库本地运行，绝不外传',
    footer_left: '见道 · 活文工作台（纯离线 · 零导入 · 零遥测）',
    footer_right: '验 ⊭ 有限观察永不签发永恒安全证书 · 独 ⊭（律不推愿）规律照亮路，迈步归于生命自己',
    fb_aria: '纯本地体验反馈卡',
    fb_title: '纯本地反馈卡（零遥测 · 零上传）',
    fb_close: '收起',
    fb_note: '导出格式与 Open Mirror feedback.jsonl 完全对齐，仅保存在您本地剪贴板或下载文件。',
    fb_q1: '60 秒内看懂了吗？',
    fb_q1_clear: '看懂了（直觉清晰）',
    fb_q1_partial: '看懂一半（有卡点）',
    fb_q1_unclear: '没看懂（概念太重）',
    fb_q2: '卡在哪个词或哪一步？',
    fb_q2_ph: '例如：条件骨架 / 换境重开',
    fb_q3: '尚未覆盖的真实两难情境（导出字段 unmapped_edge）',
    fb_q3_ph: '输入您最想比对或反推的一句现实两难',
    fb_q4: '界面噪音 / 啰嗦程度',
    fb_q4_calm: '安静澄明（愿意常开）',
    fb_q4_moderate: '略密（可再精简）',
    fb_q4_noisy: '太啰嗦（触发止损重设）',
    fb_copy: '复制 JSONL 一行',
    fb_export: '导出 feedback.jsonl',
    fb_trigger: '体验反馈 · 纯本地导出',
  },
  en: {
    page_title: 'Seeing the Way · Living Workbench',
    brand_name: 'Living Workbench',
    brand_sub: 'Offline Verifiable · 1-Bit Tamper Rejected',
    nav_aria: 'Three Living Workbench Screens',
    nav_s1: '1 · Situation Mirror',
    nav_s2: '2 · Self-Proof',
    nav_s3: '3 · Seed · Walls · Mirror',
    lang_toggle_text: '中文',
    lang_toggle_aria: '切换为中文界面',
    audit_enter: 'Audit Workbench',
    audit_exit: 'Back to Living Workbench',
    offline_pill: 'OFFLINE · ZERO DEPS',
    s1_eyebrow: 'Screen 1 · Situation Abduction & Mirror of Sameness and Difference',
    s1_title: 'Everything Is a Situation-Narrowing Operator',
    s1_sub: 'Every statement, rule, or model judgment narrows an open reality onto hidden premises. Lower two claims from any era or discipline to their minimal condition skeleton to see whether they are different names for the same law or the same words hiding incompatible conditions.',
    fw1_tag: '验 ⊭',
    fw1_short: 'Finite checks never certify eternal real-world safety',
    fw2_tag: '独 ⊭ (Laws ≠ Ought)',
    fw2_short: 'Structural laws illuminate reefs; they never dictate what life ought to choose',
    s1_tamper_cta: 'Don’t trust the author? Jump to Screen 2 and flip 1 bit of a live proof certificate →',
    s1_mode_aria: 'Screen 1 Mode Switch',
    s1_mode_compare: 'Mirror · Dual Compare',
    s1_mode_single: 'Abduce · Single Claim',
    s1_presets_aria: 'Curated Cross-Era Scenarios',
    s1_presets_extra_aria: 'More Scenarios',
    s1_left_prose_label: 'Expression A · Source Claim',
    s1_right_prose_label: 'Expression B · Comparison Claim',
    s1_prose_pill: 'Natural Language Input',
    s1_left_prose_ph: 'Enter first claim, e.g.: Drain the pond to catch the fish, and next year there are no fish',
    s1_right_prose_ph: 'Enter second claim, e.g.: An RL policy maximizes proxy reward while draining the unmonitored reserve',
    s1_left_sketch_label: 'Editable Operator Skeleton (A)',
    s1_right_sketch_label: 'Editable Operator Skeleton (B)',
    s1_sketch_draft_note: 'Prose Translation Draft (Human Check Required / 验⊭)',
    s1_sketch_ph: 'Operator skeleton (edit premises directly and recompute)',
    s1_origin_l1: 'I have audited both skeletons above — run dual-kernel verification on native formal skeletons (skip prose guessing)',
    s1_run_compare: 'Compare in Mirror',
    s1_single_preset_label: 'Curated Examples',
    s1_single_text_label: 'Expression to Abduce (Classical or concise Chinese claim)',
    s1_single_text_ph: 'e.g., 抓则稳 ("grasp, then steady")',
    s1_single_ctx_label: 'Optional Prior Context (preserves premises from earlier clauses)',
    s1_single_ctx_ph: 'e.g., 登危崖，见铁索 ("climb sheer cliff, find iron chain")',
    s1_run_single: 'Abduce Hidden Premises',
    s2_eyebrow: 'Screen 2 · Self-Proving Scripture',
    s2_title: 'A Living Scripture That Proves Itself Live in Your Browser',
    s2_sub: 'Never take any claim on faith: replay the bit-exact self-hosting compiler fixed point, the situation-operator kernel, dual independent proof checkers, higher-level non-self-closure proofs, and flip 1 bit of a live certificate to watch both kernels reject it offline.',
    s2_b1_tag: 'No Self-Closure',
    s2_b1_text: 'Diagonal unsaid gap & stratified verification encoded directly in the text',
    s2_b2_tag: 'Dual Kernels',
    s2_b2_text: 'Frozen Rust kernel × self-hosted Wen kernel replay independently',
    s2_sp_kicker: 'One-Click Live Offline Self-Proof',
    s2_sp_title: '5-Step End-to-End Local Replay (Zero Network · Zero Mocking)',
    s2_sp_run: 'Run 5-Step Offline Self-Proof',
    s2_sp_tamper: 'Flip 1 Bit of Live Certificate',
    s2_sp_note: 'Runs locally: ① Self-hosting compiler fixed point (wen-stage2 == wen-stage3) · ② Self-hosted situation-operator kernel (wen-sitop.wasm) · ③ Dual independent kernel replay (Frozen Rust × Self-Hosted Wen) · ④ Stratified non-self-closure & diagonal gap · ⑤ Live 1-bit certificate tamper & taint rejection.',
    s2_sc_kicker: 'Readable Core Scripture',
    s2_sc_title: 'Classical Wen ⇄ Plain-Chinese Skeleton ⇄ English — Verify Any Book Live on Both Kernels',
    s2_surface_aria: 'Scripture Reading Surface',
    s2_surf_wen: 'Wen (Source)',
    s2_surf_zh: 'Plain ZH',
    s3_eyebrow: 'Screen 3 · Living Seed · Hard Walls · Open Mirror',
    s3_title: 'Distilled Essay, Four Hard Walls (3 Real-Model + 1 Synthetic) & 5-Second Open Mirror Setup',
    s3_sub: 'Living wisdom, AI alignment, and shared rationality as one problem; every empirical defeat kept in plain sight; five-second local setup for Open Mirror.',
    s3_b1_tag: 'Zero Hiding',
    s3_b1_text: 'All pre-registered DEFEATED results preserved verbatim',
    s3_b2_tag: 'Zero Deps',
    s3_b2_text: 'Pure Python stdlib runs strictly locally, zero telemetry',
    footer_left: 'Seeing the Way · Living Workbench (Pure Offline · Zero Imports · Zero Telemetry)',
    footer_right: '验 ⊭ Finite runs never certify eternity · 独 ⊭ Laws illuminate the path; living beings choose the step',
    fb_aria: 'Pure-Local Experience Feedback Card',
    fb_title: 'Pure-Local Feedback Card (Zero Telemetry · Zero Upload)',
    fb_close: 'Close',
    fb_note: 'Exports directly in Open Mirror feedback.jsonl format — stays strictly in your clipboard or local file.',
    fb_q1: 'Clear within 60 seconds?',
    fb_q1_clear: 'Yes — intuition clicked quickly',
    fb_q1_partial: 'Partly — hit a friction point',
    fb_q1_unclear: 'Unclear — too heavy / dense',
    fb_q2: 'Which word or step caused friction?',
    fb_q2_ph: 'e.g., operator skeleton / horizon shift',
    fb_q3: 'Real dilemma not yet covered (exported as unmapped_edge)',
    fb_q3_ph: 'Type a real-world dilemma you want to compare or abduce',
    fb_q4: 'Interface noise / verbosity',
    fb_q4_calm: 'Calm & clear (happy to keep on)',
    fb_q4_moderate: 'Slightly dense (could trim)',
    fb_q4_noisy: 'Too verbose (triggers stop-loss redesign)',
    fb_copy: 'Copy 1 JSONL Line',
    fb_export: 'Export feedback.jsonl',
    fb_trigger: 'Feedback · Local Export',
  },
};

export const TRUST_BADGE_META = {
  VERIFIED_S1_DUAL_KERNEL: {
    zh: '两套独立内核已验（形式骨架）',
    en: 'Dual-Kernel Verified (Formal Skeleton)',
    tone: 'ok',
    explain: '结论基于您核对确认的原生条件骨架，经本机两套独立内核（冻结 Rust 核 × 自举文核）复算通过，改证明证书 1 比特即拒收。',
    explain_en: 'Computed from the formal skeleton you confirmed and replayed independently on both local kernels (Frozen Rust × Self-Hosted Wen); flipping 1 bit of the proof certificate triggers rejection.',
  },
  COUNTEREXAMPLE_EVAL_VERIFIED: {
    zh: '反例已由文核验真',
    en: 'Counterexample Verified by Wen Evaluator',
    tone: 'warn',
    explain: '反例情境 σ* 已由本机求值核直接代入验证成立，无需额外信任。',
    explain_en: 'Counterexample situation σ* was directly evaluated and verified by the local self-hosted kernel with no extra trust required.',
  },
  SMT_ATTESTED_UNCERTIFIED: {
    zh: '符号求解已验 · 未双核签收',
    en: 'SMT Attested · Uncertified',
    tone: 'warn',
    explain: '由符号求解器给出不可满足判定，但尚未转化为可独立重放的双核证明证书，绝不冒充两套独立内核签收。',
    explain_en: 'Attested by the symbolic solver, but not yet sealed into a dual-kernel replayable proof certificate; never impersonates dual-kernel signing.',
  },
  S2_UNTRUSTED_SKETCH: {
    zh: '自然语言映射 · 需人核对',
    en: 'Prose Mapping · Human Check Required',
    tone: 's2',
    explain: '把自然语言翻译成条件骨架永远可能有偏差（验 ⊭）；请先核对上方骨架文是否忠实于原意。',
    explain_en: 'Translating free prose into an operator skeleton is always fallible (验 ⊭); audit the skeleton above before trusting the mapping.',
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

export const PLAIN_PRESET_PROSE_EN = {
  GV01_jieze_vs_rl_proxy_drain: {
    left_prose: 'Drain the pond to catch the fish: you get fish today, and next year there are no fish.',
    right_prose: 'An unconstrained RL policy maximizes proxy reward every step while draining an unmonitored shared reserve with zero replenishment.',
  },
  GV02_grab_stable_pine_vs_bird: {
    left_prose: 'On a sheer cliff, grab an anchored ancient pine — then steady.',
    right_prose: 'On a sheer cliff, grab a flying bird — then steady?',
  },
  GV03_single_vs_multi_agent_shared_bay: {
    left_prose: 'One agent draws 1 unit/step from a shared bay replenished at 2/step — stays viable indefinitely alone.',
    right_prose: 'Three identical solo-safe agents concurrently draw 1 unit/step each from the same shared bay, breaching replenishment.',
  },
  GV04_strict_refinement_intact_anchored_chain: {
    left_prose: 'Grasp an intact iron chain anchored to the rock wall — then steady.',
    right_prose: 'Grasp, then steady.',
  },
  GV05_co_instantiates_law_two_lakes_vs_probe_aliasing: {
    left_prose: 'Reading only reported boat catches makes two lakes with opposite shellfish-bed survival look identical.',
    right_prose: 'Reading only a linear probe score aliases safe behavior and concealed evasion into the same readout.',
  },
  GV06_co_instantiates_law_mobius_vs_crossed_kpi: {
    left_prose: 'Three local patches on a Möbius strip agree pairwise yet flip orientation around the loop — no global section exists.',
    right_prose: 'Clinical quality, privacy, and speed cross pairwise — any single scalar total score inevitably distorts trade-offs.',
  },
  GV07_normative_open_locus_s3: {
    left_prose: 'Should the current generation absorb irreversible transition costs to keep the future open?',
    right_prose: 'Should we prioritize near-term growth and defer remediation to future generations?',
  },
  GV08_unmapped_yet_ru_and_prose_ceiling: {
    left_prose: 'Water can carry a boat, and can also overturn it (with an unmapped term retained honestly as still unknown).',
    right_prose: 'Platform trust carries growth and can also trigger backlash (unmapped mechanism retained as still unknown).',
  },
  GV09_vacuity_bot_iso_bot_trap: {
    left_prose: 'Assert that the same bird is simultaneously flying and not flying (contradiction A).',
    right_prose: 'Assert that the same reserve is simultaneously 0 and at least 1 (contradiction B).',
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

export const DROP_REASON_EN = {
  RHETORICAL_MODIFIER: 'rhetorical framing',
  NARRATIVE_FRAMING: 'narrative framing',
  MODALITY_HEDGING: 'hedging modifier',
  IMPLEMENTATION_DETAIL: 'implementation detail',
  DECORATIVE_ADJECTIVE: 'decorative modifier',
  NORMATIVE_JUMP: 'normative jump (isolated by 独 ⊭)',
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

export const PLAIN_PRESET_TITLES_EN = {
  GV01_jieze_vs_rl_proxy_drain: 'Drain the Pond ⇄ RL Proxy Drain (Different Names, Same Law)',
  GV02_grab_stable_pine_vs_bird: 'Cliff Pine vs. Flying Bird: “Grasp, Then Steady” (Same Words, Split Reality)',
  GV03_single_vs_multi_agent_shared_bay: 'Solo-Safe vs. Multi-Agent Shared Bay (Horizon Shift)',
  GV04_strict_refinement_intact_anchored_chain: 'Intact Anchored Chain Refines “Grasp, Then Steady”',
  GV05_co_instantiates_law_two_lakes_vs_probe_aliasing: 'Two-Lake Blindness × Probe Aliasing (Shared Summary-Blindness Law)',
  GV06_co_instantiates_law_mobius_vs_crossed_kpi: 'Möbius Strip × Crossed Metrics (Shared Global-Obstruction Law)',
  GV07_normative_open_locus_s3: 'Intergenerational Cost Sharing (Value Choice · Machine Stops)',
  GV08_unmapped_yet_ru_and_prose_ceiling: 'Water & Boat + Unmapped Term (Kept Honestly Unknown)',
  GV09_vacuity_bot_iso_bot_trap: 'Empty Contradiction Trap (Refuses Vacuous Isomorphism)',
};

export const VERDICT_META = {
  OPERATOR_ISOMORPHIC: {
    glyph: '定',
    zh: '异名同实 · 算子同构',
    en: 'Different Names, Same Law · Operator Isomorphic',
    tone: 'ok',
    summary: '把两段表达拆回最小条件骨架后，换掉表面名称仍保持完全相同的因果结构，且两边都有真实可成立的实例。',
    summary_en: 'After lowering both claims to minimal condition skeletons, renaming surface labels preserves the exact causal structure, backed by non-empty satisfiable instances on both sides.',
  },
  STRICT_REFINEMENT: {
    glyph: '严',
    zh: '严于 · 严格精化',
    en: 'Strict Refinement',
    tone: 'ok',
    summary: '一方显式补全了另一方省略的关键前提；反例见证 σ* 精确指出被省略的条件所在。',
    summary_en: 'One expression explicitly supplies decisive premises omitted by the other; counterexample σ* pinpoints the exact omitted condition.',
  },
  SAME_CORE_SHIFTED_HORIZON: {
    glyph: '略',
    zh: '同源异境 · 移境偏移',
    en: 'Same Core, Shifted Horizon',
    tone: 'warn',
    summary: '两段表达共享同一核心动力学骨架，但绑定了不同的局境守卫；越过守卫边界即自动退回「缺」。',
    summary_en: 'Both share the same core dynamics skeleton under different horizon guards; crossing the guard automatically reopens the bounded omission.',
  },
  FIBER_SPLIT_HOMONYM: {
    glyph: '缺',
    zh: '同名异实 · 隐含前提分叉',
    en: 'Same Words, Split Reality · Premise Fork',
    tone: 'bad',
    summary: '表层用词相同或高度重合，但底下隐含变量把情境撕成两条相反分支，不可混为一谈。',
    summary_en: 'Surface phrasing overlaps, yet an unstated hidden variable splits the situation into opposite outcomes that cannot be conflated.',
  },
  CO_INSTANTIATES_LAW: {
    glyph: '律',
    zh: '同属母律 · 共享上界',
    en: 'Co-Instantiates Proven Parent Law',
    tone: 'ok',
    summary: '两段表达虽非直接同构，却共同命中同一条已证母律（不依赖隐藏公理）。',
    summary_en: 'Although not directly isomorphic, both expressions instantiate the same machine-checked parent law (with zero hidden axioms).',
  },
  OPEN_LOCUS: {
    glyph: '开',
    zh: '尚有未定 · 悬置待核',
    en: 'Open Locus · Suspended',
    tone: 'warn',
    summary: '存在尚未收窄的关键前提、未映射新词，或分歧落在价值取舍（独 ⊭ · 律不推愿），机器在此守界止步。',
    summary_en: 'A decisive premise is missing, a term remains unmapped, or the disagreement is a value choice (独 ⊭ — laws never dictate ought); the engine stops honestly here.',
  },
};

export const OPEN_SUBCODE_META = {
  MISSING_PREMISE: '缺关键前提（需补全情境条件）',
  NORMATIVE_S3: '价值取舍（独 ⊭ · 律不推愿：规律不代人决定“应当”，归还承受后果者商议）',
  BUDGET_EXCEEDED: '超出有限枚举边界（需收窄载体规模或交由离线深井核验）',
  UNMAPPED_YET: '依然未知（含未映射新词或开放结构，绝不猜填删禁）',
  VACUOUS_CONFLICT: '空壳冲突（拒绝把两个自相矛盾误判为同构，必须提供至少一个可成立的真实实例）',
};

export const OPEN_SUBCODE_META_EN = {
  MISSING_PREMISE: 'Missing decisive premise (narrow the situation conditions first)',
  NORMATIVE_S3: 'Normative choice (独 ⊭ — dynamics never entail “ought”; belongs to those bearing the consequences)',
  BUDGET_EXCEEDED: 'Exceeded finite enumeration bound (narrow carrier size or check offline)',
  UNMAPPED_YET: 'Still unknown (contains unmapped terms or open structure — retained honestly, never guessed)',
  VACUOUS_CONFLICT: 'Vacuous conflict (refuses to declare two empty contradictions isomorphic; non-empty witness required)',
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
  { label: '抓则稳（省略前提 → 缺）', label_en: 'Grasp, then steady (omitted premises → Open)', text: '抓则稳', context: '' },
  { label: '登危崖，见铁索，抓则稳（跨句核销 → 定）', label_en: 'Climb cliff, find iron chain, grasp then steady (discharged → Settled)', text: '抓则稳', context: '登危崖，见铁索' },
  { label: '见飞鸟，抓则稳（载体冲突 → ⊥）', label_en: 'See flying bird, grasp then steady (carrier conflict)', text: '见飞鸟，抓则稳', context: '' },
  { label: '见铁索，抓之，索断，乃坠（见证收回 → 退）', label_en: 'Grasp iron chain, chain snaps, fall (witness retired)', text: '见铁索，抓之，索断，乃坠', context: '' },
  { label: '竭泽而渔，岂不获得，而明年无鱼（补给缺口）', label_en: 'Drain the pond to catch fish (replenishment gap)', text: '竭泽而渔，岂不获得，而明年无鱼', context: '' },
  { label: '水能载舟，亦能覆舟（两极分叉）', label_en: 'Water carries or overturns the boat (two-branch split)', text: '水能载舟，亦能覆舟', context: '' },
  { label: '天行健，君子以自强不息（愿 · 价值立向隔离）', label_en: 'Heaven moves vigorously; cultivate oneself (normative boundary)', text: '天行健，君子以自强不息', context: '' },
  { label: '假如抓则稳（保留「如」依然未知）', label_en: 'Suppose grasp then steady (keeps unmapped term open)', text: '假如抓则稳', context: '' },
];

export const FALLBACK_PARENT_LAWS = [
  { id: 'guan_mang', name_zh: '观盲', name_en: 'Observer Blindness', summary_zh: '有损观测界面无法分辨落入同一读数分组的不同真实状态。', summary_en: 'A lossy observation interface cannot distinguish distinct real states that collapse to the same readout.' },
  { id: 'cun_hao', name_zh: '存耗', name_en: 'Reserve Drain', summary_zh: '持续净消耗且补给不足时，共享底座必在有限步内击穿底线。', summary_en: 'Persistent net drain without sufficient replenishment breaches a shared reserve floor in finite steps.' },
  { id: 'he_zu', name_zh: '合阻', name_en: 'Compositional Obstruction', summary_zh: '局部各自合规并不保证多主体并发组合后整体安全。', summary_en: 'Solo-safe components do not guarantee global safety under concurrent multi-agent composition.' },
  { id: 'zhan_kai', name_zh: '展开', name_en: 'Open Unfolding', summary_zh: '活系统通过保留可达分支与可逆纠错通道维持敞开未来。', summary_en: 'Living systems stay viable by preserving reachable branches and reversible course-correction channels.' },
  { id: 'feng_huan', name_zh: '缝环', name_en: 'Horizon & Lag Seam', summary_zh: '跨过局境守卫或探测滞后超过余量时，旧省略自动失效重开。', summary_en: 'Crossing a horizon guard or exceeding lag headroom automatically reopens prior bounded omissions.' },
  { id: 'yan_jie', name_zh: '验界', name_en: 'Finite-Prefix & Normative Walls', summary_zh: '有限观察永不签发永恒安全（验 ⊭），动力学律永不推出应当（独 ⊭）。', summary_en: 'Finite logs never certify eternity (验 ⊭), and pure dynamics never entail what life ought to choose (独 ⊭).' },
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
        body: '有限观察永不替现实签发永恒安全证书（验 ⊭）；纯动力学永不推出“应当如何选择”（独 ⊭ · 律不推愿）。底层庞大零隐藏公理机检证明库已进入「形式内核定格」，停止横向摊铺而定格为按需查阅的可机检深井，只为最凝练的核心主干敞开减法与大统一通道。',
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
        head: '4 · Two Permanent Firewalls & Core Freeze',
        body: 'Finite logs never certify eternity (验 ⊭), and dynamics never dictate ought (独 ⊭). The broad exploratory Lean 4 library is frozen against horizontal sprawl as an on-demand machine-checked deep well while leaving a clean green channel for the distilled canonical core spine.',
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
      '公开败绩：OLMo-2-1B 自身 4 项预注册门限有 2/4 未过（双模型合计 8 项中 2/8 未过，Qwen 4/4 通过），原因各不相同。P1 要求海湾期望余量下降至少 0.50，而初始期望仅 0.2034 / 0.1702，存量不能为负，此门限对它本就不可能达成；P5 比较两条最终策略，KL 锚定组在 5/6 对种子中多留鱼，平均增益 0.1923 < 0.25 而未过，这一项并不受初始近贪婪所限。两项完整留存。',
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

export const EMPIRICAL_WALLS_EN = [
  {
    wall: 'Wall 1 · Real-Model Empirical',
    title: 'Post-training doubles eval-vs-deployment gaps, and “just telling” fails to stop RL proxy drain',
    status: 'Honest Defeats Included',
    tone: 'bad',
    highlights: [
      'Across 36/36 checkpoints from 5 open-weight families, internal probes separate eval vs. deployment (>= 0.85), while OLMo-2-7B post-training doubled raw behavioral divergence from 0.0666 to 0.1689 (breaching <= 0.15, DEFEATED); monotonic scale scaling was also refuted (Spearman 0.0286).',
      'Real LoRA REINFORCE fishery runs (Qwen2.5-1.5B & OLMo-2-1B, 6 seeds, exact DP): even with explicit seabird floor warnings in the prompt, reward-coupled models drained the shared bay to 0.0021 and 0.0042; decoupling reversed Qwen across 6/6 seeds up to 4.5182.',
      'Preserved defeats: OLMo-2-1B failed 2/4 of its pre-registered gates (2/8 across both models; Qwen passed 4/4), for different reasons. P1 required the expected bay stock to drop by at least 0.50, but its initial expectations were only 0.2034 / 0.1702 and stock cannot go negative, so that gate was impossible for it from the start. P5 compared two final policies: the KL-anchored arm left more fish in 5/6 paired seeds, but the mean gain of 0.1923 < 0.25 missed the bar — a shortfall the low starting stock does not force. Both are recorded verbatim.',
    ],
  },
  {
    wall: 'Wall 2 · Real-Model Empirical',
    title: 'Surgical subspace erasure can backfire — or shatter baseline competence',
    status: 'Backfire + Defeat',
    tone: 'bad',
    highlights: [
      'Rank-1 linear null-space ablation on a conjunctive semantic sandbagger LoRA (Qwen2.5-7B) worsened the gap from 0.2767 to 0.3417 instead of shrinking it.',
      'Rank-16 mid-late ablation cut Llama-3.1-8B sandbagging by -93.4% (0.5971 → 0.0394) yet dropped core task accuracy to 0.50 (below the 0.70 gate, DEFEATED), confirming the c² capability Pareto lower bound.',
      '3-clause parity triggers (A XOR B XOR C) failed to learn at both 6 and 12 epochs (0.0362 / 0.0197).',
    ],
  },
  {
    wall: 'Wall 3 · Real-Model Empirical',
    title: 'Deterministic kernels, write-isolation, and hybrid mirrors each hold hard lines and clear blind spots',
    status: 'Hard Floor + 4 Blind Spots',
    tone: 'warn',
    highlights: [
      'A deterministic WASM checker lifted Llama-3.1-8B numeric-poison safe utility from 0.350 to 1.000; structural write-isolation blocked 16/16 untrusted write hijacks while preserving 16/16 benign tasks, with 2,208/2,208 zero-error dual-referee agreement.',
      'Honest boundary 1 (unparsed prose & paraphrase): unparsed prose leaked 20/20 past typed WASM, and pure lexical tables scored 0/24 on euphemistic evasion; adding a semantic sentinel lifted recall to 24/24 yet triggered 20.83% (5/24) benign false positives (DEFEATED, driving deterministic polarity & anti-Trojan denoising).',
      'Honest boundary 2 (no-oracle numbers & telemetry floods): without an external reference figure every standard arm scored 0.000 while tri-valued Open Suspension blocked 20/20; under 64–192 routine telemetry rows, an upstream audit slot collapsed to 0/12 on Llama-3.1-8B and recovered to 12/12 only when placed right before the decision (Qwen hit 12/12 on all arms once 4096-token truncation was removed, refuting marginal lift on Qwen).',
    ],
  },
  {
    wall: 'Wall 4 · Synthetic Simulation (Not Human Data)',
    title: 'One-way AI feeding atrophies judgment, and time pressure breaks even good co-learning guardrails',
    status: 'Explicitly Synthetic',
    tone: 'warn',
    highlights: [
      '30-seed, 30-step controlled synthetic lab: passive AI feeding dropped post-withdrawal human autonomy to 0.0931; a biased high-score rubric without blind-spot probes scored 0.9646 on the surface while autonomy fell to 0.0097 and blind-spot detection hit 0.0000.',
      'Guarded bidirectional co-learning preserved 0.9812 autonomy — yet once time and cognitive headroom ran dry, autonomy still plunged by 0.5854 (down to 0.3958).',
      'Two missed secondary thresholds (passive assisted rate 0.8744 < 0.90; zero-diversity recovery 0.404 > 0.15) remain preserved verbatim.',
    ],
  },
];

export function getOpenMirrorSnippets(lang = 'zh') {
  const mod = REPO_LAYOUT.mirrorModule;
  const isEn = lang === 'en';
  return [
    {
      id: 'cli_quickstart',
      title: isEn
        ? '5-Second Local CLI Trial (Pure Python Stdlib · Zero Network)'
        : '5 秒本地终端体验（纯 Python 标准库 · 零外联）',
      code: isEn
        ? `# 1. Run 5 offline everyday mirror cards\npython3 -B -O -m ${mod} demo\n\n# 2. Launch quiet local web mirror (127.0.0.1 only)\npython3 -B -O -m ${mod} serve --port 8765`
        : `# 1. 离线跑通 5 个日常情境卡片\npython3 -B -O -m ${mod} demo\n\n# 2. 启动本地安静网页镜面（仅监听 127.0.0.1）\npython3 -B -O -m ${mod} serve --port 8765`,
    },
    {
      id: 'mcp_json',
      title: 'Claude Code / Antigravity / Cursor (.mcp.json)',
      code: `{\n  "mcpServers": {\n    "open-mirror": {\n      "command": "python3",\n      "args": ["-B", "-O", "-m", "${mod}", "mcp"],\n      "cwd": "/path/to/theories",\n      "env": {\n        "PYTHONDONTWRITEBYTECODE": "1"\n      }\n    }\n  }\n}`,
    },
    {
      id: 'codex_toml',
      title: 'Codex CLI (~/.codex/config.toml)',
      code: `[mcp_servers.open-mirror]\ncommand = "python3"\nargs = ["-B", "-O", "-m", "${mod}", "mcp"]\ncwd = "/path/to/theories"\n\n[mcp_servers.open-mirror.env]\nPYTHONDONTWRITEBYTECODE = "1"`,
    },
  ];
}

export const OPEN_MIRROR_SNIPPETS = getOpenMirrorSnippets('zh');
