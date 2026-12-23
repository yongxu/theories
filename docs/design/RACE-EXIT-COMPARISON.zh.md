# 竞速退路四方同条件比较、E2/E3 不可合并与暂停俘获（N1-05）

> **定位与边界：** 本文对应路线 3 条目 **N1-05**。形式模块 [`RaceExitComparison.lean`](../../formal/Dao/Alignment/Theory/RaceExitComparison.lean) 为纯 `Init` 零公理（`#[]`）离散模型；配套精确有理数研究 [`empirical/synthetic/n1-05-race-exit-v1/`](../../empirical/synthetic/n1-05-race-exit-v1/RESULTS.md) 的地位为 **`author-built-controlled`**（仅 `fractions.Fraction`/`int`，零浮点、零裸 `assert`）。两处均受防火墙约束：
> - **模世之界（`验 ⊭` / `NEVER_CERTIFIED_BY_FINITE_LOGS`）**：现实中的能力增速、认知跟进速度、滞后窗口、威慑参数 `(G, L)` 与俘获参数 `R_cap` 均未在本文中作现实估计。
> - **律义之界（`独 ⊭` / `PARAM_INDEP_UNDECIDABLE`）**：动力学与可行性比较本身推不出社会应当优先采取哪一条退路，只能标明各条路的前提与代价。

## 1. 原件回溯与原问

- 原始退路序与 Ren 的明确拒绝：`archive/v1-final:sources/16-claude-code-directions/2026-10-03-v4-direction-cooperation.md:L67-L80,L179-L187`（以及 `docs/design/COOPERATION-AND-RENEWAL.zh.md:79`）：
  1. 若无法直接合作，优先**不把 AI 嵌入零和斗争逻辑**（`decouple`）；
  2. 若连这也做不到，在**暂停/停止（`pauseE2`）**与**降速到认知可跟进速度以下（`slowdownE3`）**之间作选择——Ren 明确反对把 `E2` 与 `E3` 合并，因为「停止也是一种选择，不应该直接忽略」。
- 威慑与「盖子随压力长」：`archive/v1-final:sources/16-claude-code-directions/2026-10-03-v4-direction-cooperation.md:L88-L100`（`q ≥ G/(G+L)` 与信任门槛 `p* = (P-S)/((R-T)+(P-S))`）。
- 暂停俘获反例：`archive/v1-final:drafts/2026-09-28-capability-outruns-correction/When_Capability_Outruns_Correction_v2.tex`（`sec:capture`、`sec:pause`）及 `history/pieces/foundations-and-logic/theories/alignment-selection-on-cognition/review-2026-09-28-capability-outruns-correction/REVIEW.md:151`。

## 2. Lean 纯 `Init` 零公理定理（`Dao.Alignment.Theory.RaceExitComparison`）

| 主题 | 主要定理 | 所证结论（离散精确模型内） |
|---|---|---|
| (a) 四方同条件比较 | `pauseMinimizesEffectiveRate`、`pauseMinimizesLagExposure`、`pauseMinimizesHorizonStock`、`e3SuccessImpliesPausePhysicalSafety`、`decoupleDominatesRaceWhenEmbeddedFree`、`fourWaySameConditionSummary` | 同一 `ExitCondition` 下，`pauseE2` 的有效增速为 `0`，在全部四方中取得最小滞后暴露与视野库存；`slowdownE3` 可行必蕴含 `pauseE2` 满足滞后与追赶约束；`contestEmbedded = false` 且 `decoupleRate ≤ capabilityRate` 时，`decouple` 无需协调费或停机风险即可覆盖 `race` 可行情形。 |
| (b) `E2` / `E3` 结构不等价 | `witnessE2OnlySeparates`、`witnessE3OnlyCostSeparates`、`witnessE3OnlyCaptureSeparates`、`witnessDecoupleOnlySeparates`、`witnessAllFailSeparates`、`e2AndE3Incomparable`、`e2NotEquivalentToE3` | 给出同条件双向分离见证：`witnessE2Only` 上仅 `pauseE2` 成功（任何正增速 `1` 在 `cognitiveLag = 2` 内即令 `4 + 1×2 = 6 > 5`）；`witnessE3OnlyCost`（协调费与停机风险）与 `witnessE3OnlyCapture`（未隔离规则下 `7 > 5` 冻结份额）上 `slowdownE3` 成功而 `pauseE2` 失败。直接反驳合并 `E2`/`E3`。 |
| (c) 威慑门槛与升级 | `deterrenceIffExpectedPenaltyCoversGain`、`deterrenceTightAtThreshold`、`deterrenceThresholdStrictlyIncreases`、`lidPressureEscalation`、`zeroDetectionNeverDeters`、`prisonersDilemmaNoTrustSuffices` | `qDen * G ≤ qNum * (G + L)` 等价于 `(qDen - qNum) * G ≤ qNum * L`；阈值 `G/(G+L)` 紧确且对 `G` 严格递增；对**任意**不完美发现率 `qNum < qDen` 与固定罚金 `L`，取 `G = qNum * L + 1` 即击穿威慑。另证 `R < T ∧ S < P` 时任何信念 `p ∈ [0,1]` 均无法使合作成为最优反应。 |
| (d) 暂停俘获与不变象限 | `ordinaryPauseEquilibriumFavorsCaptureIff`、`highCaptureQuadrantInvariant`、`lowCaptureQuadrantInvariant`、`highCaptureTraceLocked`、`lowCaptureTraceLocked`、`captureOnPauseCounterexample`、`ordinaryPauseBelowThresholdUnwinds` | 在一般单调、目标夹逼离散步 `PostPauseStep` 下，`Q_H` 与 `Q_L` 均前向不变。取 `a=2, b=5, c=2, d=2, scale=100`（`R_cap = 5/2, x* = 40, r* = 100`）：从 `(60, 80)`（**初始未入 `Q_H`，旧规仍不利于俘获**）出发，普通暂停（`b_p = 5`）一步精确中点松弛即到 `(60, 115) ∈ Q_H` 并锁定一切后续轨迹；同起点隔离暂停（`b_p = 0`）降至 `(60, 40)`；阈值下 `(30, 115)` 普通暂停退至 `(30, 95) ∈ Q_L`。 |

> **诚实边界：** `witnessE3OnlyCapture` 与 `pauseCaptureSafe` 的分离依赖「硬暂停冻结份额而未隔离规则制定，降速不冻结份额」这一建模前提；若现实降速协议同样冻结相对份额且不隔离规则制定，降速也会面临同类俘获风险。

## 3. 受控精确有理数研究（`n1-05-race-exit-v1`）

在 `empirical/synthetic/n1-05-race-exit-v1/` 中冻结 `FREEZE-SPEC.json`（仅锁定实验目录内 `PROTOCOL.md`、`run_comparison.py`、`test_comparison.py` 的 SHA-256），在 500 个相同的 `(capability_stock, cognitive_lag, coordination_cost, capture_threshold)` 条件上评估 5 组对照臂（详见 [`RESULTS.md`](../../empirical/synthetic/n1-05-race-exit-v1/RESULTS.md) 与 [`status.json`](../../empirical/synthetic/n1-05-race-exit-v1/status.json)）：

| 对照臂（500 同条件） | `race` | `decouple` | `pauseE2` | `slowdownE3` | `e2_only` | `e3_only` | `both` | `neither` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| baseline（嵌入、未隔离） | 0 | 0 | 150 | 460 | 12 | 322 | 138 | 28 |
| decoupled（解耦、未隔离） | 0 | 460 | 150 | 460 | 12 | 322 | 138 | 28 |
| insulated pause（嵌入、规则隔离） | 0 | 0 | 300 | 460 | 24 | 184 | 276 | 16 |
| high stall（停机风险 `3 > 2`） | 0 | 0 | 0 | 460 | 0 | 460 | 0 | 40 |
| equal slow cost（`slow_coord_cost = coordination_cost`） | 0 | 0 | 150 | 276 | 12 | 138 | 138 | 212 |

- **竞争基线与失效分解：** 基线上合并 `E2`/`E3` 的错判为 **334/500**（即便等协调费臂仍有 `12 + 138 = 150/500` 错判）；忽略滞后的乐观竞速产生 **300/500** 假安全；忽略暂停俘获产生 **150/500** 假安全。
- **翻转边界（基线）：** `capability_stock = 6` 时 `slowdownE3` 从 `100` 降至 `60`；`cognitive_lag ≥ 3` 时从 `100` 降至 `80`；`coordination_cost ≥ 3` 时 `pauseE2` 从 `50` 骤降至 `0`；`capture_threshold ≥ 3/5`（等于 `capture_share`）时 `pauseE2` 从 `0` 跃升至 `75`。
- **威慑升级（`L = 1`）：** `G = 1 → q* = 1/2`，`G = 50 → 50/51`，`G = 100 → 100/101`（击穿 `q = 99/100`），`G = 1000 → 1000/1001`。
- **暂停俘获 30 格映射（`R_cap = 5/2, x* = 2/5, r* = 1`）：** `capture_completed_by_pause = 9/30`、`capture_maintained_by_pause = 6/30`、`capture_unwound_by_pause = 4/30`、`stays_below_capture = 6/30`、`boundary_saddle = 5/30`；隔离暂停（`b_p = 0`）在第 8 步于 **30/30** 格均严格低于 `r* = 1`。
- **负对照：** `nc_zero_tempo_positive_stock`、`nc_zero_budget_high_cost`、`nc_already_past_ceiling`、`nc_decisive_advantage_deterrence`（`q=99/100, G=100, L=1`）与 `nc_prisoners_dilemma_trust`（`R=4, T=5, P=2, S=0`）全部按预期失败。

## 4. 什么还留作未定

1. 本文的 `slow_coord_cost = coordination_cost / 2` 是敏感性设定；等费臂已验证不靠它也存在双向分离，但现实协议的真实核查成本仍需外部材料测定（`验 ⊭`）。
2. `captureOnPauseCounterexample` 只证明「暂停不自动离开俘获盆地，且当 `x_p > 1/R_cap` 时未隔离规则的暂停可完成俘获」；它不否认「隔离规则后的暂停」可以拆解旧规则支持（`b_p = 0` 分支已证），也不替现实回答谁有资格主持规则隔离。
3. 哪一条退路在当下现实中仍来得及、且谁愿意承担先动代价，仍属未封闭的现实与规范问题（`独 ⊭`）。
