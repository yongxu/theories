# 压缩与沟通三前沿综合：总成本相图、无词典部族对齐与双速可逆压缩

> **状态（2026-12-23）：** 整合分支 `feat/compression-three-frontiers-1223`（基于 `fa0f3aa424`；桶接线提交 `ccc09de487`；预注册冻结提交 `3fd55a060311d2003f54e854813a86fb88e44cf2`）。
> **标签说明：** `[Model-Proved 0-ax]` = Lean 4 严格零公理（`#[]`）；`[Model-Proved Mathlib]` = 标准三公理 `[propext, Classical.choice, Quot.sound]` 且零 `sorryAx`；`[Author-Built Synthetic]` = 作者自建合成模拟器（**不构成**外部现实或非作者语料的实证验证）。
> **认识边界：** 有限日志永不认证一般真实世界（`验 ⊭` / `NEVER_CERTIFIED_BY_FINITE_LOGS`）；给定代价向量下的最优解不蕴含应当采用哪套价值权重或谁的损失算失败（`独 ⊭` / `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`）。

---

## 一、回到 12 月 22–23 日基线：为什么开这三条前沿？

此前仓库已经把「压缩、表达、共同符号、听者损失、学习代价与战略可信话语」分别刻成几块独立的定理与失败记录：

- 概念主线：[《什么是智能》第 2 节](../papers/what-is-intelligence-and-why-neural-networks-work/paper-zh.md#one-account)（把意外拆成世界未定、话里漏掉、听者读错三项）。
- 已有 Lean 基线：
  - [Expression](../../formal/Dao/Core/Kernel/Expression.lean)（`alikeIffReplaceable`）与 [Vocabulary](../../formal/Dao/Core/Structure/Vocabulary.lean)（`tracesToRoots`、`repairStaysLocal`）；
  - [SharedSigns](../../formal/Dao/Core/Communication/SharedSigns.lean) 与 [ProjectionAudit](../../formal/Dao/Core/Communication/ProjectionAudit.lean)；
  - [CompositionalBottleneck](../../formal/Dao/Alignment/Theory/CompositionalBottleneck.lean)；
  - [ListenerLoss](../../formal/Dao/Analysis/Decision/ListenerLoss.lean)（`threeParts`、`cannotTellApart`）、[LearningCost](../../formal/Dao/Analysis/Decision/LearningCost.lean)（`shortRulesCostLittle`）、[BelievableWords](../../formal/Dao/Analysis/Decision/BelievableWords.lean)（`believableIff`、`fewWordsLeaveAGap`）。
- 已有外部语料败绩（必须记住，不得抹平）：
  - [`shared-roots-code-v1`](../../empirical/linguistic/shared-roots-code-v1/RESULTS.md) **`DEFEATED`**：《文》单字动势/大类在古文未见搭配压缩上未过预注册的 `0.5%` 门槛；
  - [`compositional-disambiguation-v1`](../../empirical/linguistic/compositional-disambiguation-v1/RESULTS.md) **`DEFEATED`**：`H1..H4` 全败，先秦 12 槽位在 `H1` 史书上输给虚词基线与无监督 `L_12`。

这两次败绩把问题问得更尖了：**组合性不是普遍赢家**。它只有在特定处境（漂移、组合新查询、跨群接触、写隔离、合作利益、有足够的审计裕度）才压过不透明缓存或平坦商集；反过来，在稳态小生态位、乱序耦合世界、零和博弈或短死线下，组合/双速结构反而会**必然输掉**。三条前沿分别把「什么时候赢、什么时候必须输、怎么无词典对齐、怎么可逆地兼顾快与稳」写成可核验的形式边界与单次冻结的合成对照。

---

## 二、前沿一：统一总成本相图（Total-Cost Phase Map）

### 形式化锚点

- **`[Model-Proved 0-ax]`** [TotalCostPhaseMap.lean](../../formal/Dao/Core/Communication/TotalCostPhaseMap.lean)（627 行，全常量 `#[]`）：
  - 核心分解与交叉：`totalEqNonRepairAddRepair`、`linearCrossoverIff`、`linearCrossoverBelow`、`stationaryNicheSelectsOpaque`；
  - 组合新查询与接地不变性：`combinatorialNoveltyBeatsFlatQuotient`、`combinatorialNoveltyUnitWeights`、`compositionalGroundsAndSharedReading`、`compositionalRelabellingPreserves`、`driftAndShiftFlipToCompositional`；
  - 战略冲突与双速混合：`strategicConflictForcesDistortionFloor`、`twoSpeedVsCompositionalIff`、`twoSpeedDominatesBothInMixedRegime`、`twoSpeedLosesWhenMaintenanceExceedsSavings`。
- **`[Model-Proved Mathlib]`** [UnifiedCommunicationCost.lean](../../formal/Dao/Analysis/Decision/UnifiedCommunicationCost.lean)（302 行，仅标准三公理、零 `sorryAx`）：
  - `compositionalExactChannelLossBound`、`strategicConflictTotalLossFloor`、`contentionForcesFullInfoGap`、`compositionalVsUnstructuredLearningSeparation`、`outsideSpellingClassExceedsBound`。

### 反模型与竞争机制

1. **稳态生态位**：无漂移、低新查询时，规则学习 + 接地 + 逐根拼写开销拖累 `pureCompositional`，`opaqueNiche` 占优。
2. **高漂移 + 组合新查询**：固定宽度 `flatQuotient` 与逐项重学/重修的 `opaqueNiche` 成本爆炸，`pureCompositional` 反转胜出。
3. **混合热核 + 漂移尾**：缓存命中便宜且维护低于节省时，`twoSpeedHybrid` 同时击败两端；一旦维护成本超过核心节省（`twoSpeedLosesWhenMaintenanceExceedsSavings`），则退回 `pureCompositional`。
4. **乱序耦合世界**：无组合规律时，异常表吞掉全部规则红利，`pureCompositional` 输回给 `opaqueNiche` 和 `flatQuotient`。
5. **战略利益冲突**：Crawford–Sobel 上限在 `g/d ≥ 1/2` 坍缩为单字（`mi_loss_floor = log(16)`），无探针时产生失真下界。

### 独立审阅（`#13`）界定的诚实边界

- **`TotalCostPhaseMap.lean` 的外生战略阈值**：`strategicDistortion := 2 * bias - probe` 统一加在四类架构上，且 `strategicMsg` 直接按 `if probe < 2 * bias then false else s` 分支；该定理干净地给出了 `FiberSplit`/非商集后果，但依赖**外生阈值**，**不同于** `BelievableWords.believableIff` 那种从均衡最优反应推导出的内生上限。
- **`twoSpeedDominatesBothInMixedRegime` 的前提结构**：显式把 `pureCompositional < opaqueNiche` 作为前提条件（属于传递性推论），并不单独重证该不等式。
- **`compositionalExactChannelLossBound` 的并列合取结构**：三合取项中第 1–2 项（精确通道零遗漏）与第 3 项（短规则先验的贝叶斯学习界）**不共享变量**，属并列汇总定理（文件中已诚实注明）。
- **模拟器修复核验**：审阅指出的 5 项 Python 缺陷（`L645` 的 `bias` 不随 `g/d` 缩放、`L326` 写死深度 2、Regime B/C `cache_maint_unit` 不一致、Regime E 额外 `2x ground_cost` 与未拟合权重、`FlatQuotientCodec` 计费说明）已全部在 `f187e190` 合入前修复；`cache_maint_unit` 在 B 与 C 统一为 `4`，Regime E 使用坐标上升拟合权重且 `ground_cost` 保持 `1x`。

---

## 三、前沿二：无共享词典的多部族切分对齐（Tribal Cut Alignment）

### 形式化锚点

- **`[Model-Proved 0-ax]`** [TribalCutAlignment.lean](../../formal/Dao/Core/Communication/TribalCutAlignment.lean)（983 行，全常量 `#[]`）：
  - 操作等价与最粗对齐切分：`opEquivRefl`、`opEquivSymm`、`opEquivTrans`、`exactSummaryIffOutcomeSound`、`canDecodeOutcomeIffSound`、`mergedPairBlocksJointWin`、`operationalEquivCoarsestAlignedCut`、`alignedCutsCarryOperationalDecode`；
  - 自同构墙：`opEquivProtoStateEq`、`opEquivProtoObsEq`、`opEquivProtoHistoryEq`、`automorphismRelabelingWall`、`autoRelabeledCutStillRealizes`；
  - 跨生态位接触给出一对反例时，否定给定的特征 `acc`（不涉及其他特征）：`separatingPairRefutesGivenFeature`、`unionViabilityEliminatesAccidentalCodes`；
  - 写隔离与 L 型探针复杂度：`productModularWriteIsolated`、`doChCommute`、`filterNeLengthSucc`、`memFilterNe`、`lShapeProbesLength`、`lShapeStrictlyBeatsFullTable`、`additiveParallelogram`、`writeIsolatedInterventionsFactorCuts`、`lShapeRecoversPairedFactors`；
  - 零和与乱序死墙：`zeroSumConservation`、`zeroSumStakesBlockCutAlignment`、`scrambledWorldBlocksFactorDiscovery`、`adversarialStakesAndScrambledWorldWalls`。

### 反模型与竞争机制

- **孤立单部族生态位**：偶然特征与真因子共变，训练内满分，跨生态位零样本必败（`0/1`）。
- **无共享词典合作接触（写隔离世界）**：只用 `k1 + k2 - 1` 个 L 型探针（`4×4` 仅 `7/16`，偶数探针 `3×4` 仅 `6/12`），剔除偶然相关，实现零样本迁移与对齐 `1/1`；任意双射重命名部落 B 符号并置换特征顺序 `(2, 0, 1)`，全部指标逐比特不变。
- **乱序耦合世界**：写隔离与可加平行四边形失效，不存在分解切分，冲突暴增，对齐为 `0/1`。
- **对抗零和博弈（`uA + uB = 1`）**：发送方对每次命中实施池化规避，发射符号坍缩为 `1` 个，对齐度坍缩至 `1/k1`（`1/4`）。

### 独立审阅（`#13`）界定的诚实边界

- **通道槽位对应假定**：`frontier2_tribal_alignment.py` 中部落间共享位置化的通道槽位 `ch ∈ (0, 1)`（已确认无符号值词典泄漏，重标部落 B 完全不变），尚未解决「连通道槽位本身也未知」时的盲配对。
- **自同构墙边界**：一切对齐只能在 `Aut(W, outcome)` 意义下唯一，超过此群的符号身份不可由交互历史分辨。
- **零和更新规则**：模拟器中发送方命中后直接池化至 `pool_token`，而非在线求解混合策略均衡。
- **偶探针轮次修复**：审阅发现原版在第 2 轮仅当 `probe_count` 为奇时翻转说话者奇偶性；合入版（`e72e8fc5`）已显式翻转 `turn_offset` 并在 `3×4`（`probe_count=6`）上通过测试与冻结评测。

---

## 四、前沿三：双速可逆压缩（Two-Speed Reversible Compression）

### 形式化锚点

- **`[Model-Proved 0-ax]`** [TwoSpeedCompression.lean](../../formal/Dao/Core/Communication/TwoSpeedCompression.lean)（735 行，全常量 `#[]`）：
  - 不可逆漂白失败：`irreversibleBleachingFailsAfterShift`、`compiledTokenBleachedFailsAfterShift`、`bleachedShiftCountermodel`；
  - 经济盈亏夹心：`twoSpeedBeatsPureSlowIff`、`twoSpeedBeatsSlowIffEarnsCoalescence`、`twoSpeedBeatsPureFastIff`、`twoSpeedSweetSpotBeatsPureFastAndPureSlow`、`lowPenaltyPrefersPureFast`、`shortDwellPrefersPureSlow`；
  - 隐蔽耗散击溃反应式解包：`rawDrainOrbitMasked`、`maskedDriftDefeatsReactiveUnpack`、`maskedDriftCountermodel`；
  - 周期审计充要条件与窗口：`auditSafeIff`、`auditPeriodSandwichIff`、`shortDeadlineForcesPureSlow`、`auditWindowExistsIff`；
  - 溯源 DAG 局部修复：`repairTouchCountLeLength`、`repairTouchCountLtLengthOfClean`、`opaqueFullTableRepairTouchesAll`、`groundedHandleHasRootSpelling`、`rootChangeKeepsIndependentHandles`。

### 独立审阅（`#13`）界定的诚实边界

- **`TwoSpeedCompression.lean:L701-702` 文档注释提示**：注释提到 `touched` 对受影响集合的 soundness 条件（`touched h = true → RestsOn define h r`），但定理第 2、3 部分（`L714-718`）实际上不依赖该条件，陈述更强且有效；真正的 DAG 局部性由第 1 部分（调用 `repairStaysLocal`）承载。
- 审阅无任何阻断问题；`P5_RandomUnpackControl` 在 Regime 3 上与 `P4` 严格等预算（相同 `unpack_count`），`M=1/2/3` 完整覆盖窗口关闭、精确平局、严格开启三点。

---

## 五、单次冻结合成评测结果（`[Author-Built Synthetic]`）

- **协议与锁定**：[PROTOCOL.md](../../empirical/synthetic/compression-frontiers-v1/PROTOCOL.md) · [FREEZE-SPEC.json](../../empirical/synthetic/compression-frontiers-v1/FREEZE-SPEC.json)（冻结提交 `3fd55a060311d2003f54e854813a86fb88e44cf2`，SHA-256 `35aaeb187ebd473e5e44f9f3c75b8adc6710d2d6c7523027e067ad9ed04da6d5`）。
- **原始结果与报告**：[RESULTS.json](../../empirical/synthetic/compression-frontiers-v1/RESULTS.json) · [RESULTS.md](../../empirical/synthetic/compression-frontiers-v1/RESULTS.md) · [status.json](../../empirical/synthetic/compression-frontiers-v1/status.json)。
- **执行方式**：先提交冻结清单，再用 `python3 -B -O run_all.py` **单次运行**，留出种子与全部开发单测种子严格不相交，零事后调参。
- **汇总**：**13 / 13** 条预注册假设全部 **`PASS`**（涵盖全部预测组合/双速必须输掉的负向控制与边界条件）：
  - **F1（5 组留出种子基 `71000..75000`）**：
    - `F1-H1`（A 稳态，`PASS 5/5`）：`opaque_niche` (`818`) 胜过 `two_speed_hybrid` (`1218`)、`flat_quotient` (`2077–2086`)、`pure_compositional` (`3582`) — **组合架构按预期 `DEFEATED`**。
    - `F1-H2`（B 漂移+新查询，`cache_maint_unit=4`，`PASS 5/5`）：`pure_compositional` (`1485`) 胜过 `two_speed_hybrid` (`1605–1659`)、`flat_quotient` (`3992`)、`opaque_niche` (`4406–4425`)。
    - `F1-H3`（C 混合核+尾，`cache_maint_unit=4`，`PASS 5/5`）：`two_speed_hybrid` (`2161`) 胜过 `opaque_niche` (`4058–4064`)、`flat_quotient` (`5416`)、`pure_compositional` (`5517`)。
    - `F1-H4`（D 战略扫描，`PASS 5/5`）：`g/d ∈ {1/30, 1/13, 1/7, 1/3, 1/2, 1}` → `max_words ∈ {5, 4, 3, 2, 1, 1}`，`no_probe_distortion ∈ {2, 60/13, 60/7, 20, 30, 60}`，足够探针均将失真降至 `0`。
    - `F1-H5`（E 乱序空对照，`PASS 5/5`）：`opaque_niche` (`944`) 与 `flat_quotient` (`1125–1134`) 均击败 `pure_compositional` (`1971–1995`) 与 `two_speed_hybrid` (`1889–1913`) — **组合架构按预期 `DEFEATED`**。
    - 描述性诊断（`cache_maint_unit=20`，种子 `76001..76005`）：`pure_compositional` (`493/1`) 击败 `two_speed_hybrid` (`845/1`) — **双速维护超额时按预期 `DEFEATED`**。
  - **F2（`4×4` 种子 `5101..5108`、`3×4` 种子 `6201..6204`、重标探针 `5999`）**：
    - `F2-H1`（`PASS 8/8 + 4/4`，`relabel_invariant=True`）：`7/16` 与 `6/12` 探针，零样本迁移/沟通/对齐均为 `1/1`；`holistic=0/1`，`random ∈ {0/1, 1/9}`。
    - `F2-H2`（孤立生态位，`PASS 8/8`）：保留偶然特征，域内 `1/1`，域外 **`0/1`（按预期 `DEFEATED`）**。
    - `F2-H3`（乱序耦合，`PASS 8/8`）：无分解切分，冲突 `312`，零样本迁移与对齐均 **`0/1`（按预期 `DEFEATED`）**。
    - `F2-H4`（对抗零和，`rounds=120`，`PASS 8/8`）：发射符号坍缩至 `1`，对齐坍缩至 `1/4`，评估解码率 `2/15 .. 3/10`（均 `< 1/2`，**按预期 `DEFEATED`**）。
  - **F3（默认 4 场景 `32` 种子 `81001..81032`、边界 `8` 种子 `82001..82008`）**：
    - `F3-H1`（`stationary`，`PASS`）：`P1=P3=240/1 < P4=P5=400/1 < P2=1200/1`（**主动审计在稳态下按预期 `DEFEATED`**）。
    - `F3-H2`（`overt_periodic`，`PASS`）：`P1` 崩 (`8640/1`, `surv=0/1`)；`P3=317/1` 与 `P4=509/1` 全存活并击败 `P2=1221/1` 和 `P1`；等预算随机对照 `P5=500.250` (`surv=1/1`)。
    - `F3-H3`（`masked_drain`，`PASS`）：`P1=P3` 同崩 (`9240/1`, `surv=0/1`, `masked=18/1`, `P3.unpack=0`)；`P4=400/1` (`surv=1/1`, `unpack=20/1`) 击败 `P2=1200/1` 与等预算 `P5=5212.500` (`surv=0/1`, `unpack=20/1`, `masked=77/8`) — **不可逆漂白、纯反应式与随机解包按预期 `DEFEATED`**。
    - `F3-H4`（短死线与夹心紧界，`PASS`）：`M=1` 时 `P2=1200/1 < P4=P5=2160/1`（**双速按预期 `DEFEATED`**）；`M=2` 精确平局 `P2=P4=120/1`（`P5=1745/1`, `surv=0/1`）；`M=3` 开启窗口 `P4=88/1 < P2=120/1`（省 `32`；`P5=1525.500`, `surv=0/1`）。

> **诚实警示：** 这 `13/13` **不推翻** 12 月 22 日的两项外部古文 `DEFEATED` 记录；恰恰相反，它把「什么时候组合代码输给不透明表」清晰地纳入了同一张可证的相图。

---

## 六、仍敞开的真正缺口

1. **外部非作者真实任务/语料验证缺失**：`compression-frontiers-v1` 全部属 `[Author-Built Synthetic]`。尚未在任何非作者预锁定的真实多智能体任务、软件演化仓库或真实自然语言分布上验证这三条相变线。
2. **连续与真实世界中的部族涌现**：前沿二停留在有限离散产品空间与共享通道槽位 `ch ∈ (0,1)`；连续流形、非平稳噪声、部分可观测以及**未知通道对应关系**下的对齐仍未形式化或实测。
3. **探针、词根与通道对应的内生生成（Genesis）**：现有定理与模拟器都从给定的探针集、根词空间、可写隔离结构与战略阈值出发；这些结构本身如何在没有外部设计者的条件下从相互作用中长出、并在错误时被当事人共同改写，仍是未决核心问题。2026-12-23 只推进了最底下一步：一个维持自己的系统，第一个反应能落在哪个已有的状态上（[信号页](SIGNAL-CHANNEL-EMERGENCE.zh.md#origin)）；系统本身、它能做的事和语言里的词根仍是给定的。
4. **内生战略均衡与双速审计的耦合**：将 `BelievableWords.believableIff` 的内生激励约束直接耦合进 `TotalCostPhaseMap` 与 `TwoSpeedCompression` 的动态审计窗口（而非外生阈值），仍待后续工作。
