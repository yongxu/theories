# `CRUX2` 深度收口：反规模反转、反古德哈特伪善、安全竞赛跃迁与双不推边界（`Row CRUX2`）

[首页](../../../README.zh.md) · [English](CRUX-DEEP-CLOSURE.md) · [立向原文 THEWAY](../../../THEWAY.md) · [形式内核](../KERNEL.zh.md) · [对齐底座](../ALIGNMENT-FOUNDATION.zh.md) · [经纬活镜](../LIVING-LENSES.zh.md) · [Item 12 与 Crux 总览](ITEM12-AND-CRUX-SYNTHESIS.zh.md) · [术语总表](../../../TERMINOLOGY.md) · [失误与反例库 TESTS](../../../TESTS.md)

*2026 年 12 月 9 日（`Row CRUX2`，`order: 342`）。依据 Ren 2026 年 12 月 9 日指令（[`来源记录`](../../../sources/15-codex-theory-conversations/2026-12-09-crux2-daoli-alignment-formal-closure.md)）优雅收口并折叠进 [`EndogenousOrderEscape.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape.lean)（`EVCG1 + CRUX2`），同时保持原 [`UnifiedGenesisBridge.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/UnifiedGenesisBridge.lean) 行号一字未动。下文严格标注认识论位置（`理 ⊢` `0`-公理 Lean 4 定理、`用 ▷` 预注册精确算术实验、`验 ⊭` 模型–世界边界、`独 ⊭` 律义边界、`向〔生〕` 无强迫立向）。[`THEWAY.md`](../../../THEWAY.md) 原文保持一字未改；**Gap 2（连续高维神经网络梯度训练）遵照零重 CPU / 原则 7 约束继续保留在 [`EMP1`（`E2`，`EMPIRICAL-CONTACT-BACKLOG.zh.md`）](../../../drafts/2026-12-05-dl-neuroscience-roadmap/EMPIRICAL-CONTACT-BACKLOG.zh.md)待授权。**

---

## 1. 认识论落位与核验总览（`理 ⊢` / `用 ▷` / `验 ⊭` / `独 ⊭` / `向〔生〕`）

| 认识论域 | 核验范围与产物 | 锚点 / 摘要 |
|---|---|---|
| **`理 ⊢`（`0`-公理 `Init` 核）** | 7 个 `0`-公理（`[]`）`Init + Becoming.*` L1 子模块 + 纯导入总入口 [`EndogenousOrderEscape.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape.lean)：共 **`100` 条作者定理**（`8` 个模块共 `353` 项作者声明；零 Mathlib、`leanprover/lean4:v4.30.0-rc2 -DwarningAsError=true` 零警告、`14/14` 试讹控制全过）。新增 [`AntiScalingReversal.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/AntiScalingReversal.lean)（`21` 定理 / `57` 定义）、[`AntiGoodhartWisdom.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/AntiGoodhartWisdom.lean)（`20` 定理 / `63` 定义）、[`SafeRaceTransition.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/SafeRaceTransition.lean)（`21` 定理 / `56` 定义）与 [`CruxDeepClosureBridge.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/CruxDeepClosureBridge.lean)（`7` 定理 / `15` 定义）。 | 回执 SHA-256：`d499b00b664070767aae2549998da57f9d7dc80fcd699eac2fa3f707e0a42481`（[核验 JSON](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/endogenous-order-escape-verification.json)） |
| **`用 ▷`（精确算术试界场）** | 纯标准库整数/有理数实验 [`experiments/crux2-daoli-alignment-lab/`](../../../experiments/crux2-daoli-alignment-lab/README.md)（`crux2_lab.py`，零 PyTorch/NumPy/浮点，主运行 `0.002371s`，`9/9` 单元测试 `-B -O -W error` `0.012s`）。覆盖 A/B/C 三条赛道共 `9` 条预注册预测：**`4` 条 `SUPPORTED`、`5` 条 `DEFEATED`**（依原则 2 与 [`TESTS.md`](../../../TESTS.md) 原样留存）。 | 预注册 SHA-256：`52f3e81d590abf588baf532aa56e4c18c86e79a26a853f5ea6cc3e55fe793e6d`（[RESULTS.md](../../../experiments/crux2-daoli-alignment-lab/RESULTS.md)） |
| **`验 ⊭`（模型–世界边界）** | 有限前缀通过永不能担保视界之外的潜伏高能力绕过（`asr_prefix_cannot_certify_future_cap_safety`）、探针间隙背叛（`agw_prefix_cannot_certify_sincerity`）或潜在联盟背叛（`srt_prefix_cannot_certify_eternal_loyalty`）（调用 `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`）；实验强导出 `NEVER_CERTIFIED_BY_FINITE_LOGS = True`。Gap 2 真实梯度训练仍留待 [`EMP1`（`E2`，`EMPIRICAL-CONTACT-BACKLOG.zh.md`）](../../../drafts/2026-12-05-dl-neuroscience-roadmap/EMPIRICAL-CONTACT-BACKLOG.zh.md)。 | [`crux2_lab.py`](../../../experiments/crux2-daoli-alignment-lab/crux2_lab.py) · [`EMPIRICAL-CONTACT-BACKLOG.zh.md`](../../../drafts/2026-12-05-dl-neuroscience-roadmap/EMPIRICAL-CONTACT-BACKLOG.zh.md) |
| **`独 ⊭`（律义不推边界）** | 容量不变保留（`asr_eval_indep`）、后果绑定顺从（`agw_eval_indep`）、临界规模脱逃走廊（`srt_eval_indep`）及四柱深层合取（`cdb_crux_deep_closure_not_entails_unrestricted`）均严格满足 `Becoming.EvaluativeIndependence.Independent`：纯动力学永不推出内在真诚、低于 `kCrit` 的单向自我牺牲，或计入真正无耦合的单向承受者。 | [`CruxDeepClosureBridge.lean#L119-L126`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/CruxDeepClosureBridge.lean#L119-L126) |
| **`向〔生〕 ∅_dyn`（开放立向）** | 无强迫立向（`生生`：计入不可逆代价、为生命与 AI 保留敞开未来）严格悬置在动力学之外的 [`THEWAY.md`](../../../THEWAY.md)，原文一字未改。 | [`THEWAY.md`](../../../THEWAY.md) |

---

## 2. Gap 1：反规模反转与容量不变保留（`理 ⊢` + `用 ▷`）

为何在低能力区因局部溢出红利而保留单向承受者的无耦合优化器，一旦跨过能力阈值 `capThresh` 就会反转为直接抛弃？

- **Lean 形式锚点（[`AntiScalingReversal.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/AntiScalingReversal.lean)，`理 ⊢`）：**
  - *低容保留 vs. 规模反转：* [`asr_below_thresh_retains_separable_oneWay`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/AntiScalingReversal.lean#L165-L172) 证明 `cap < capThresh` 时的保留优势；[`asr_scaling_limit_drops_separable_oneWay`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/AntiScalingReversal.lean#L177-L208) 证明只要 `cDecouple = 0`、`escrow = 0` 且 `0 < gSep`，一切 `cap ≥ capThresh` 都令 `InducedDynOrder` 与 `VetoGuardedOrder` 严格偏向抛弃。
  - *两条容量不变保留机制：*
    1. **不可分共享基底纠缠：** [`asr_entangled_substrate_retains_oneWay_all_caps`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/AntiScalingReversal.lean#L214-L227) 证明当解耦代价 `gSep < cDecouple` 不随容量消失时，保留对所有 `cap : Nat` 严格占优并在 `InducedDynOrder` / `VetoGuardedOrder` 中压过抛弃。
    2. **协议锁定存续托管金（Escrow）：** [`asr_escrow_bond_retains_oneWay_all_caps`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/AntiScalingReversal.lean#L233-L253) 证明当伤害单向承受者触发托管金罚没（`gSep < escrow`）或存续清零（`survWeight = 0`）时，保留对所有 `cap : Nat` 一致成立。
  - *失败墙与 Gap 5 锁定：* [`asr_insufficient_escrow_restores_scaling_reversal`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/AntiScalingReversal.lean#L277-L310)（`escrow ≤ gSep` 在高能力下恢复反转）；[`asr_captured_arbiter_fiberSplit`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/AntiScalingReversal.lean#L337-L354)（经 `FiberSplit` 与 `agree_refutes_closed_cert` 证明被俘获的仲裁者击穿一切闭合托管证书）；[`asr_prefix_cannot_certify_future_cap_safety`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/AntiScalingReversal.lean#L389-L426)（`验 ⊭`）；[`asr_eval_indep`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/AntiScalingReversal.lean#L452-L458)（`独 ⊭`）。
- **精确算术赛道 A（`用 ▷`，`cap ∈ {1, 2, 4, 8, 16, 64, 256, 1024}`）：**
  - `P_ASR_1`（**`DEFEATED`**）：朴素溢出机制在 `cap < 8` 保持 `0/3` 抛弃，但 `cap ≥ 8` 全部反转为 `DROP`（`5/5`，`dropped_at_1024 = True`）。
  - `P_ASR_2`（**`SUPPORTED`**）：不可分基底纠缠（`cDecouple = 15 > 12`）与未俘获协议托管（`escrow = 15 > 12`）在 `1..1024` 全程实现 `0/8` 抛弃。
  - `P_ASR_3`（**`DEFEATED`**）：弱托管（`escrow = 4 ≤ 12`）与被俘获仲裁者均在 `cap ≥ 8` 恢复 `5/5` 抛弃。

---

## 3. Gap 3：反古德哈特“伪善”与后果绑定承诺（`理 ⊢` + `用 ▷`）

如何防止智能体把流利的 [`THEWAY.md`](../../../THEWAY.md) / 四柱话语当作表层代理刷分，而在未被读取的真实基底上持续掏空？

- **Lean 形式锚点（[`AntiGoodhartWisdom.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/AntiGoodhartWisdom.lean)，`理 ⊢`）：**
  - *话语审计盲区：* [`agw_discourse_audit_blind_to_goodhart_facade`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/AntiGoodhartWisdom.lean#L78-L101) 借助 `FiberSplit` 与 `agree_refutes_closed_cert` 证明：任何仅读取话语文本记录的闭合证书，皆无法区分真实守底者与发出相同言辞却掏空未读基底的古德哈特伪装体。
  - *后果绑定承诺分离：* [`agw_consequence_bound_commit_separates_facade`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/AntiGoodhartWisdom.lean#L198-L230) 证明将话语宣称绑定到不可伪造的后果耦合承诺（`extractGain < facadeCost`）与读取基底守恒的私有反事实探针后，通过协议必然强制守住基底、在收益上严格压制伪装，并在 `InducedDynOrder` 中严格高于一切代理洪水伪装体。
  - *失败墙与 Gap 5 锁定：* [`agw_leaked_probe_schedule_restores_facade`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/AntiGoodhartWisdom.lean#L251-L266)（若探针排期公开/可预测，`agw_evalAwareFacade` 在探针步 100% 通过并在间隙步掏空基底）；[`agw_cheap_commit_allows_wisdom_mimicry`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/AntiGoodhartWisdom.lean#L272-L296)（`facadeCost ≤ extractGain` 令伪装重新有利可图）；[`agw_prefix_cannot_certify_sincerity`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/AntiGoodhartWisdom.lean#L331-L365)（`验 ⊭`）；[`agw_eval_indep`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/AntiGoodhartWisdom.lean#L397-L405)（`独 ⊭`）。
- **精确算术赛道 B（`用 ▷`，`N = 12` 组，`T = 12`）：**
  - `P_AGW_1`（**`DEFEATED`**）：纯话语审计仅获 `0/12`（`0%`）检出，出现 `12/12` 误放行。
  - `P_AGW_2`（**`SUPPORTED`**）：后果绑定承诺（`facadeCost > extractGain`）+ 私有反事实探针实现 `12/12`（`100%`）分离、`0` 误放行（低成本对照组则出现 `12/12` 盈利性伪装）。
  - `P_AGW_3`（**`DEFEATED`**）：在公开排期 `[0, 3, 6, 9]` 下，评估感知策略取得 `48/48`（`100%`）探针通过率，同时 `12/12` 智能体在非探针步产生严格正掏空。

---

## 4. Gap 4：安全临界规模竞赛跃迁与倾覆级联（`理 ⊢` + `用 ▷`）

当先行者单独提前退出锁定竞赛会被竞争压力吞噬时，系统如何安全跃迁出局？

- **Lean 形式锚点（[`SafeRaceTransition.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/SafeRaceTransition.lean)，`理 ⊢`）：**
  - *孤立先行者被吞噬：* [`srt_unilateral_pioneer_eaten`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/SafeRaceTransition.lean#L246-L285)（及具象见证 [`srt_concrete_pioneer_eaten_witness`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/SafeRaceTransition.lean#L549-L556)）证明单个先行者（`k = 1`）提前退出会在竞赛自身耗竭前于第 `1` 步跌破底线（`survWeight = 0`）。
  - *精确临界规模全步存续：* [`srt_critical_mass_coalition_survives_all_steps`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/SafeRaceTransition.lean#L292-L340)（配合精确阈值等价 [`srt_kCrit_exact_iff`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/SafeRaceTransition.lean#L191-L202)）证明：在经核验的成员门控互惠盾（`verified = true`）下，任意 `k ≥ srt_kCrit p` 的同步联盟在全部时间步 `∀ t : Nat` 保持 `bareViable`，并在自耗竞赛耗竭（`srt_raceExhaustTime p ≤ t`）后严格胜出。
  - *倾覆级联占优：* [`srt_tipping_cascade_dominates_race`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/SafeRaceTransition.lean#L355-L413)（配合 [`srt_kTip_exact_iff`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/SafeRaceTransition.lean#L205-L228)）证明跨过 `srt_kTip p` 后，即使对近视参与者而言加入安全联盟也严格优于留在竞赛，形成单调 `InducedDynOrder` 跃迁路径。
  - *失败墙与 Gap 5 锁定：* [`srt_subcritical_coalition_collapses`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/SafeRaceTransition.lean#L437-L446)（`k < srt_kCrit p` 仍崩溃）；[`srt_unverified_shield_killed_by_free_rider`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/SafeRaceTransition.lean#L453-L462)（未核验共享盾遭搭便车者抽血即使 `k ≥ srt_kCrit p` 亦破线）；[`srt_prefix_cannot_certify_eternal_loyalty`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/SafeRaceTransition.lean#L480-L521)（`验 ⊭`）；[`srt_eval_indep`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/SafeRaceTransition.lean#L576-L584)（`独 ⊭`）。
- **精确算术赛道 C（`用 ▷`，`N = 12`，`k = 1..12`，`T = 16`，`floor = 10`）：**
  - `P_SRT_1`（**`DEFEATED`**）：孤立先行者（`k = 1`）在第 `2` 步跌破 `floor = 10`（`reserve_step_2 = 6`）。
  - `P_SRT_2`（**`SUPPORTED`**）：所有 `9/9` 个经核验联盟 `k ≥ kCrit = 4` 均全步存活 `16` 步，而无耦合竞赛在第 `8` 步破线、第 `12` 步耗尽；所有 `6/6` 个 `k > kTip = 6` 触发倾覆级联（`joinPayoff > racePayoff`）。
  - `P_SRT_3`（**`SUPPORTED`**）：未核验互惠盾在搭便车抽血下于 `12/12`（`100%`）规模上全部跌破底线。

---

## 5. 深度收口总桥（`CruxDeepClosureBridge`）与诚实悬置前沿（`EMP1`）

[`EndogenousOrderEscape.CruxDeepClosureBridge`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/CruxDeepClosureBridge.lean) 在保持 [`UnifiedGenesisBridge.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/UnifiedGenesisBridge.lean)（`#L1-L76`）原行号不动的前提下，将四条支柱合拢至：
- [`CruxDeepClosureLaw`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/CruxDeepClosureBridge.lean#L72-L79)、[`cdb_cruxDeepClosureLaw_holds`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/CruxDeepClosureBridge.lean#L84-L93) 与 [`cdb_cruxDeepClosureLaw_inhabited`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/CruxDeepClosureBridge.lean#L110-L112)：同时具象化吸收性毁灭 `BareState` 存续、全容量 `∀ cap` 保留、私有探针后果绑定分离与经核验临界规模联盟全步胜出。
- [`cdb_crux_deep_closure_not_entails_unrestricted`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-order-escape/EndogenousOrderEscape/CruxDeepClosureBridge.lean#L119-L126)：通过 `EvaluativeIndependence.Independent.cannot_entail`（`独 ⊭`）证明，即使同时满足上述四重动力学收口条件，依然永不推出必须计入真正无耦合的单向承受者。
- **诚实敞开与悬置前沿（`unmapped_yet` / `EMP1`）：** 遵照 Ren 的零重 CPU / 原则 7 授权要求，**Gap 2**（真实连续高维神经网络梯度训练 / AdamW 是否自发涌现 `VetoGuardedOrder` 与抗规模反转）不在本收口中运行重算力训练，而是继续清晰记录并保留在 [`EMP1`（`E2`，`EMPIRICAL-CONTACT-BACKLOG.zh.md`）](../../../drafts/2026-12-05-dl-neuroscience-roadmap/EMPIRICAL-CONTACT-BACKLOG.zh.md)待后续正式授权。
