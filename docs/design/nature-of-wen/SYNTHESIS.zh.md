# 「文」的本质探究总综合：红队审定后的最小存活架构、竞争裁决与下一步

> **日期：** 2026-12-17  
> **角色：** 跨轨最终综合（`@synthesizer`），依据独立红队审计 [`07-adversarial-critique.zh.md`](07-adversarial-critique.zh.md) 对 [`01`](01-minimal-math-model.zh.md)–[`06`](06-neural-and-wen-bridge.zh.md) 专题报告去伪存真后的定稿；三片实证收官后的总定论与原生完整版《文》实现蓝图见 [`10-conclusions-and-native-wen.zh.md`](10-conclusions-and-native-wen.zh.md)。  
> **红线声明（[`DE-23`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130)、[`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131)、[`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141)–[`DE-31`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L145)）：**  
> 1. 严禁古汉语本质主义（`DE-23`）：文言没有任何超越现代汉语、英语或形式语言的逻辑或信息论优越性；它的剥壳形态仅作为高对比度解剖窗口，暴露所有 1D 串行符号流共有的拓扑约束与歧义代价。  
> 2. 不缝合未证缺口（`DE-30`）：一切未形式化环节、工程负债与实测败绩如实标明，不借修辞拼接制造「全闭环」假象。

---

## 一、经红队审计后存活的「文」之最小动力学架构

经 [`07`](07-adversarial-critique.zh.md) 剥除「光滑流形 / 切向曲率 / Morse 临界点 / Grothendieck 纤维化 / 拓扑手术 / 通用 LIFO 栈」等隐喻通胀后，真正能同时解释正面实证（[`04`](04-classical-text-anatomy.zh.md) `A1`–`A4`）、顶住真实对抗文本（`B1`–`B4`）并锚定零公理内核的最小架构，是一套**四层分离、由上下文键控的离散覆盖转移系统（Context-Keyed Discrete Cover-Transition System）**。

### 1.1 架构全貌：四项正交分工（严格遵守三物分立）

对照 [`ONE-WEN.zh.md §2`](../wen-unification/ONE-WEN.zh.md#L67)，系统绝不把「语境、世界状态、观察窗」揉成单一对象，而是保持以下四项最小结构各司其职：

1. **底层世界与商观察窗 $(S, P_{\text{world}}, \pi : S \to Q)$：**
   - $P_{\text{world}} : \text{Process}(S, A_{\text{act}})$ 刻画真实世界或具身执行层的不可逆迁移（`hasEff` / `WriteGraph` / `CutAt` 之后可达集收缩，无退回逆算子）；
   - $\pi : S \to Q$ 是有限表面观察/言表商投影，必然非单射，因此天然产生 `FiberSplit` / `PrefixSplit`（[`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean#L103)、[`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L71)）。
2. **上下文键控算子解析（修补 `04-B1/B3/B4` 击穿的裸字流假设）：**
   - 真实「文」不存在裸字流直接映射固定算子 $w_t \in \mathcal{O}$。单步转移的最小输入必须是四元组：
     $$\big(\mathcal{C}_{\text{cover}},\ w_t,\ \text{Prior}_0,\ \text{Alt}(w_t)\big)$$
   - 其中：$\mathcal{C}_{\text{cover}}$（断句与片区覆盖）与字元作用同步共决（[`B1`](04-classical-text-anatomy.zh.md#L96)：`民可使由之不可使知之`）；$\text{Prior}_0$ 是学派/体裁先验索引键（[`B3`](04-classical-text-anatomy.zh.md#L136)：`CGG4 F5` 跨学派 `10/16 = 62.5%` 同字异核冲突）；$\text{Alt}(w_t)$ 是当前体裁槽位的未出场对比集（[`B4`](04-classical-text-anatomy.zh.md#L153)：《春秋》缺席称谓）。缺失 $\text{Prior}_0$ 或 $\text{Alt}(w_t)$ 时，系统不得强行判 `定`，而必须诚实停在 `缺 / 未`（受 [`extractorBlindspotWall`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L121) 约束）。
3. **非树底座 `CoverSite` + 受限子模态 `LinSection`（解决跨轨矛盾 A 与 C）：**
   - **主粘合载体是 `CoverSite`（允许交叠的离散覆盖图册）：** 负责流水句共指、**互文**（交叉乘积绑定）、**兼语**（边界节点共享）、跨句零回指与多断句并列对照；且如 [`07`](07-adversarial-critique.zh.md#L48) 所纠正，类似《大学》`格物 → 物格 → 知至` 的前向因果依赖链亦属非回滚的顺序状态传递，而非栈帧隔离。
   - **`LinSection`（LIFO 栈帧）严格限缩为反事实与临时透镜子模态：** 仅用于可撤销假设（`若…`、`enterRehearsal` M2）和临时视角（`以…`、`enterTemporaryLens` M3），受代谢深度/歧义容量界（M1/M4）及 `forkJoinLedger` 单调不洗白约束保护。
   - **有损闭面（`面`）的合法边界（`FramedWeb` P1–P3 + `LueGuard`）：** 只有同时满足 **P1 `ExactHorizon`**（动作与状态双重 `FiberLift`）、**P2 `PooledBudget`**（无隐性债务漏失）、**P3 `LocalStepsGlue`**（`CompatCocone` 无 `CoverTwistHolonomy` 环扭）以及 **M2/M3 跨壁卫生律**，局部推演才能无损收口成宏观单元 `Zi`；在开放语义下 P1 不可判定，且一旦发生跨视域移境（`shiftWorldHorizon`），[`lueGuardShiftReopensQue`](../../../formal/Dao/Core/WenSemantics/SituationOperator.lean) 强制重开 `.openLocus`（`缺`）。注意：类似《白马论》的偷换在带类型核内本质是**谓词外延/内涵类型跃迁错**，而非单一布尔环路无不动点的 `TwistHolonomy`（[`07`](07-adversarial-critique.zh.md#L35)）。
4. **四值裁决、收缩同步与两阶反向演化（解决跨轨矛盾 D 与 E）：**
   - **输出四值带见证裁决（`定 / 缺 / 悖 / 未`）：** 拒绝在多覆盖或先验盲区下伪造确定性；四墙 [`WallTaint`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)（`验 / 愿 / 闻 / 运`）沿算子序列单调累积（`WallTaint.join`），并严守双边界防火墙：`验 ⊭`（有限前缀一致不保安全）与 `独 ⊭`（动力学不包办价值取向 [`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean)）。
   - **收缩性同步的离散本质：** 从异构起点 $(s_0^A, s_0^B)$ 收敛到任务兼容纤维 $\text{Compat}_{\text{task}}$，不靠状态全拷贝，也不依赖未定义的伪度量 $\prod \lambda_k \to 0$，而依赖四项离散结构条件：**S1** 非单射任务商重置（如同步字 `|q_i(T_w^i(D_i))| = 1`，对比保基数双射群永不收敛）、**S2** 跨主体纤维桥接加 **`Prior_0` 先验对齐前置检验**、**S3** 作用域无污染收口、**S4** 同步纤维内无 `Response.conflict`（[`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean#L819)）。
   - **「演化回来」的两道截然不同防线：**
     - *第一防线（已知备选维审计）：* 在不可逆 `CutAt` 之前（$t < t_{\text{dead}}$），针对已登记的改写/包装/代理奖励维运行极小主动探针（[`03`](03-contractive-synchronization.zh.md#L138) P1–P4），命中分岔则报 `缺/悖`，零命中只记 `未`（`unmapped_yet`）。
     - *第二防线（未知奇点撞击 → 升维凝结）：* 未知新维无法靠事前枚举猜出；唯有经由不可逆决策/外部实证探针（`doStep` / `ProbeCycle.write`）打破 `Unread` 盲区、**实际获得区分性探针 `probe : S → Bool` 之后**，系统才能按「先核查旧切片解压缩（`解字`）→ 若旧切片全盲则行三票 `开维`（`OpenDimExtension` + `CoverStageExpansion`）→ 跨情境扇入跨过 `EarnsCoalescence` 凝结为新算子 → 旧规则按只增纪年 `退` 退场」的路线演化。
   - **工程桥接现实基线：** 现役唯一经受对抗检验的基线是 **方案 C（`mirror/` 非信任 `S2` 提炼与诚实弃权 × `wen/` 非回声 Dual-WASM 重算 + `Wen-Core` 三核门 + `wen/bridges/`）**；神经网络仅在连续隐空间中以 `CompiledToken` 压入受限维度（受 Welch 干扰与 `frozenSlowStateDriftWall` 限制），推理期仅能重组旧切片而不能自证生成新慢算子；方案 D（`ONE-WEN` 带洞核 + 神经候选提议）仅作为受硬停机门禁约束的远期候选。

---

## 二、竞争方案对比与红队裁决清单

下表汇总各专题曾探索的竞争模型，并明确标出经 [`07`](07-adversarial-critique.zh.md) 审计后的**废弃、降级与修补裁决**：

| 候选架构 | 来源 | 核心思路 | 为什么落选 / 必须降级或废弃的部分 | 存活并被吸纳进总架构的组件 |
|---|---|---|---|---|
| **纯同胚 / 刚性 CFG / 树状 Operad** | [`01`](01-minimal-math-model.zh.md) 反例 1<br>[`02`](02-scope-and-multiscale.zh.md) §2–3 | 把文本视为保信息同胚变换，或严格互不相交的树状短语/栈帧嵌套 | **被击穿：** 同胚无法表达商压缩 `FiberSplit` 与不可逆落刀；纯树/LIFO 栈被 `互文`、`兼语`、跨句零回指与 `B1` 无标点多断句直接击穿；`04-A3` 把《大学》因果链误读为 LIFO 回滚栈亦被 **废弃** | 保留 `LinSection` 的受限角色：专管反事实 `若…`、临时透镜 `以…`（M2/M3）与 M1/M4 容量界 |
| **幺半/索引范畴 M2 与平坦余代数/DEL M3** | [`01`](01-minimal-math-model.zh.md) §2 | M2 用类型上下文态射复合；M3 用预序 Kripke 动作模型窄化信念 | **结构不足：** M2 默认全局可结合，缺内建局部-全局环路障碍，易合并「语境/世界/观察窗」；M3 对多片区 `CompatCocone` 重叠粘合完全失明 | 吸纳 M2 的 `PrecondFiber.pullback` / `YuLaxFunctor` 跨类比结构，以及 M3 的有序序列 `Continuation.after` 折叠 |
| **裸 `SFCTS` 10 元组（原 `01`）+ 无规则拼装的 `Fibrational Chart-Stream`（原 `02`）** | [`01`](01-minimal-math-model.zh.md)<br>[`02`](02-scope-and-multiscale.zh.md) | 10 分量拼装（假定裸字流 $w_t \in \mathcal{O}$），并把 `LinSection` 与 `CoverSite` 并排焊接 | **降级与修补：** 废弃「最小充分模型」自封、废弃对 `SitOp.narrow` 的稻草人反例 3、废弃 `Grothendieck 纤维化`/`曲率`修辞；修复无 `CoverSite`/`LinSection` 调度界线与裸字流预设（改为四元组键控） | 保留三物分立骨架、`WallTaint` 四壁、5 处形式缺口清单，以及 `FramedWeb` P1–P3 有损闭面边界定理 |
| **带未知轴先知探针的度量收缩（原 `03` 过伸版）** | [`03`](03-contractive-synchronization.zh.md) | $\prod \lambda_k \to 0$ 伪度量收缩 + 假定 P1 无需知晓内部态却能精准拨动未知分裂轴 | **废弃与降级：** 废弃未定义 $\prod \lambda_k \to 0$；将 P1–P3 从「通用未知裂口探测器」**降级**为「已知候选轴切口前审计」，并修补 S2 接入 `Prior_0` 对齐前置查验 | 保留离散同步重置字条件、假共识不对称定理（`wideningRefinesSeparates`）、4 类流分类与 P4/P5 期限及 `未` 纪律 |
| **「几乎全部已证」四阶段自闭环演化引擎（原 `05` 过誉版）** | [`05`](05-reflexive-evolution.zh.md) | 把已知探针后的升维定理与未落地的发现/门禁拼成闭合 `Stage A–D` 引擎 | **退回 `DE-30` 红线：** 撤回「几乎全部部件已证出」声明；撤回把全局 $\mathbb{C}$ 扩张与秩-1 LoRA 反冲强比 `endogenousSigmaGenesis`；明确标红「探针发现未形式化」与 Rust `StageOpenCert` 仅查语法形 | 保留「取得外部探针后」的合法 `解字 → 开维 → 凝结 → 退` 审计框架、五项活演化判准 C1–C5 与雪蟹 `11.304×` 拒斥机制 |
| **方案 A（模板/启发直译）与方案 B（纯受控刚性 DSL）** | [`06`](06-neural-and-wen-bridge.zh.md) | 方案 A 用骨架/正则兜底；方案 B 要求全手写 `.wenc` 直进内核 | **均已败出：** 方案 A 产生 `172/256` 非保真（`DE-27`）、`9.11%` 子句丢弃（`DE-28`）与 `MIR-RRI-2 v3` 败绩；方案 B 准入窄且不防 `验 ⊭`（`EBS-SNOW-CRAB-V1`、`AD1`） | 保留方案 B 中 `Wen-Core` 的 `3+1` μCIC 无模板原则、双射 `skin_map` 与 `wen/bridges/` 逐条内容对照 |
| **方案 D（`ONE-WEN` 带洞核 × 神经提议）** | [`06`](06-neural-and-wen-bridge.zh.md) | 以神经侧提议回指/分段，核输出 `定/缺/悖/未` + `验路` 最粗一问 | **降级为远期候选：** 尚未实现且未过 `B1`/`B3`/`B4` 歧义爆炸关与 `B5c_provenance_only` 实测关（`06` 曾越位推崇，已由 `07` 压回） | 保留零模板带洞弱理思想与「先过切片停机门禁再推广」的研发路线 |
| **【当前最优存活解】上下文键控离散覆盖转移架构 + 方案 C 实测基线（附门控方案 D 路径）** | **本总综合** | 以 `CoverSite` 为主、受限 `LinSection` 为辅、四元组键控算子、已知审计/未知发现分界；工程端立足方案 C 双锁基线 | 诚实背负当前未愈合债务（`MIR-RRI-2` 单核信任墙、`extractorBlindspotWall`、`wen4` 旧债、5 项 `Dao.Core` 动力学缺口） | **唯一同时通过 `04` 正反 8 例检验、`DE-23`–`DE-31` 红牌合规与现有实证基线的架构** |

---

## 三、严格认识论台账（Epistemic Ledger）

### 3.1 `[已有 Dao.Core 支撑]`（与 `Dao.Learning` 清晰分架）

- **零公理 `Init`-only 定理（`formal/Dao/Core/`）：**
  - *商压缩与盲区壁垒：* [`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean)（`FiberSplit`、`closedIffNotFiberSplit`、`wideningRefinesSeparates`、`Response.sharedIffCommon`、`Response.conflict`）、[`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean)（`PrefixSplit`、`splitPassesBad`、`exactRange`）、[`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean)（`extractorBlindspotWall`、`ParamIndep.notEntails` 即 `独 ⊭`）。
  - *覆盖粘合、环戾与多尺度闭面：* [`CoproductAndCovering.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)（`CoverSite`、`globalGlueIffCompatCocone`、`coverTwistHolonomyRefutesGlue`、`WallTaint`、`PrecondFiber`、`FocusEntry`/`resolveFocus`、`YuLaxFunctor`、`CoverStageExpansion`）、[`ScaleUnit.lean`](../../../formal/Dao/Core/Structure/CoupledWeb.lean)（`LinSection` M1–M5、`linRollbackPreservesViabilityAndForkHygiene`、`linTemporaryLensVsPermanentShift`、`ambiguityOverflowAbsorbingAndSound`、`lowerFateSplitUnshieldable`、`mesoSplitInducesMacroSplit`、`mobiusAtlas`）、[`MacroUnit.lean`](../../../formal/Dao/Core/Structure/MacroUnit.lean)（`FramedWeb` P1 `ExactHorizon` / P2 `PooledBudget` / P3 `LocalStepsGlue`、`steeredWebRefutesWithoutOffer`、`tornWebRefutesWithoutNext`、`leakWebRefutesWithoutBudget`、`twistedRingRefutesWithoutGlue`）。
  - *有序折叠、同步交接与截止时间：* [`Continuation.lean`](../../../formal/Dao/Core/Kernel/Continuation.lean)（`after`、`sameIffBestSound`、`extensionIff`）、[`SituationOperator.lean`](../../../formal/Dao/Core/WenSemantics/SituationOperator.lean)（`SitOp`、`lueGuardShiftReopensQue`）、[`Carrier.lean`](../../../formal/Dao/Core/Structure/Carrier.lean#L55-L56)（`QuoteSeam.wellStratified`）、[`CommonReading.lean`](../../../formal/Dao/Core/Kernel/CommonReading.lean)（`Linked`、`freePairing`、`linkedMap`、`separatesAll`）、[`Handoff.lean`](../../../formal/Dao/Core/Kernel/Handoff.lean)（`Covers`、`handoffIff`、`identifies`、`sensorSeparation`）、[`IntersubjectiveField.lean`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean)（`sharedMetaGrammarCalibratesDistinctAgents`、`emergentNodeSplitRefutesClosedCert`）、[`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean)（`soundPrefixMonitorPassesBad`、`ParamIndep.notEntails`）、[`Persistence.lean`](../../../formal/Dao/Core/Kernel/Fixpoint.lean)（`monitorPlantEarlySavesVsBlindCollapse`）、[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean)（**本轮 Slice 1 + Wave 2 新增并已通过 [`Axioms.lean`](../../../formal/Dao/Test/Axioms.lean#L1357-L1407) 0 公理审计：** 切片 1 `bareStreamExactIffKeyIndep`、`coverAblationSplits`/`priorAblationSplits`/`altAblationSplits`/`ablationNotBareRepresentable`、`syncedIffJointReset`、`resetWithSurjBridgeSynced`、`surjectiveStreamNeverSyncs`/`involutionNeverSyncs`、`surfaceSyncAllowsDecisionConflict`、`preCutProbeRestoresShared`、`absorbingCutBlocksReturn`、`crossingSpansNotProperlyNested`、`flatteningCrossingCreatesFiberSplit`；**Wave 2 `ScopedCharts` 小步作用域栈与模态分离：** `ScopedState`/`ChartOp`/`evalChartOp`/`runInner`/`rollbackSeal`/`lossyFaceSeal`/`modalChartStep` 及定理 `outerFramesPreserved`、`pushPopRestoreExact`、`pushPopRollbackExact`、`lossySealCreatesFiberSplit`、`lossySealWitness`、`exactSealIffNoFiberSplit`、`irrevCutEscapesRollback`）。
  - *被动干预边界、慢漂移与升维凝结：* [`SurgicalIntervention.lean`](../../../formal/Dao/Core/Structure/SurgicalIntervention.lean)（`passiveClosedNotEntailsSurgicalQuotient`、`ModularSurgicalQuotient`）、[`ProbeCycle.lean`](../../../formal/Dao/Core/Communication/ProbeCycle.lean)（`passive`/`readOdd`/`completedOrbit`/`wrongSpreads`）、[`AdaptiveHorizons.lean`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean)（`frozenSlowStateDriftWallVsEmbodiedCoBecoming`、`externalizedScratchpadLiftsFixedDepth`、`lossyScratchpadRefutesRecurrence`）、[`ImpermanentBecoming.lean`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean)（`fixationSelfSealingBlindCycle`、`impermanenceBreaksFrozenName`）、[`Openness.lean`](../../../formal/Dao/Core/Kernel/Openness.lean)（`openLocusNotSilentUpgrade`、`endogenousGenesisOfAgreeWitness`、`sealingBlocksDiagonalExtension`）、[`AttentionAndCompression.lean`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean)（`cachedCompressionInducesAutomatedInattention`、`decompressionRestoresLostDistinction`、`allOldSlicesFailOnNovelSplit`、`cachedCompressionOpensEndogenousDimension`）、[`CausalCompression.lean`](../../../formal/Dao/Core/Structure/CausalCompression.lean)（`EarnsCoalescence`、`zeroLeverageAliasNotOptimal`）。
  - *对齐精化墙（`formal/Dao/Alignment/Refinement.lean`）：* `extractorBlindspotRefinementWall`。
- **含 Mathlib（3 公理）与玩具神经定理（`formal/Dao/Learning/`，不可外推为全尺寸 LLM 证明）：** `residualWelchFrameInterference`、`preRmsNormSphereInvariance`、`softmaxDobrushinRankCollapse`、`highBetaSoftmaxGradientSuffocation`、`twoLayerInductionCopyHead`、`linearAttentionEqOneStepGd`。

### 3.2 `[本次新提出的精确模型]`

1. **上下文四元组键控算子步进 $(\mathcal{C}_{\text{cover}}, w_t, \text{Prior}_0, \text{Alt}(w_t))$：** 明确断句覆盖、学派先验与缺席替代对比集是算子解析的前置输入，而非字流运行完后的附属品。
2. **`CoverSite` 主载体 vs `LinSection` 受限反事实子模态的分工判据：** 确立跨句零回指、互文、兼语与顺序因果链归 `CoverSite` / 序列状态传递；仅可撤销假设与临时透镜归 `LinSection`。
3. **两道探针防线切分 + 已知探针之后的四阶段审计线：** 严格分离「已知候选维预检（P1–P3）」与「外部撞墙取得探针后的 `解字 → 开维 → 凝结 → 退` 合法化流程」及五项可观测判准（C1–C5）。
4. **离散同步重置四条件（S1–S4，附 `Prior_0` 前置核对）与假共识不对称机制。**

### 3.3 `[实证锚点]`

- **古典文献盲检、跨派冲突与切片 2 准入实测：**
  - [`04`](04-classical-text-anatomy.zh.md) 的 `A1`–`A4`、`B1`–`B4` 传世原典；归档 `CGG4 F5` 实测（16 则原典 **`10/16 = 62.5%`** 撞破单字算子词典，`止` 字跨墨家/左传盲回译共识保真仅 **`1.0 / 5.0`**）。
  - **切片 2 开放古汉语 24 则原典零模板准入测试（[`08-slice2-admission-test.zh.md`](08-slice2-admission-test.zh.md)）：** 在 `A1`–`A4`/`B1`–`B4`（8 则）与 `CGG4 F5` `CC01`–`CC16`（16 则）共 **24 则**上，现役 `sitop_cli.mjs abduce` **`0/24`（`0.0%`）** 落地 `定`、**`24/24`（`100.0%`）** 停于 `epistemic="缺"`（`21` 条 `prose_open_unmapped`，`3` 条 `A3/CC10/CC14` 塌缩为 `prose_normative_s3` 且静默清空 `unmapped_tokens=[]`、`CC10` 误绑见证 `谓易`）；严格 `ONE-WEN` 规则 8 零模板审计同样 **`0/24`（`0.0%`）** `定`、**`24/24`（`100.0%`）** 停于 `未+缺`（核心词表未映射 `21/24 = 87.5%`，并入 `daoli_lexicon.json` 330 单字后仍 `16/24 = 66.7%` 缺词、`24/24` 零 EBNF 子句、`23/24 = 95.8%` 缺 `Prior₀`/异位重现、`1/24` `B1` 无标点多覆盖、`24/24` 缺 `Alt(w_t)`；即使放宽为仅查字表 `TokOnly` 仍 **`0/24` `定`**：`15` `未+缺`、`8` `缺`、`1` `未`），`0/24` 假 `定`（对比归档 `CGG4 F5` 人工近似式 `13/16 = 81.25%` `wasm_ok` 中 `13/13 = 100.0%` 需逃生舱或字义扭曲；若撤除 `Cover`/`Prior₀`/`Alt` 护栏则 `B1/B3/B4` `3/3`、`24/24` 暴露于假 `定` 风险）。预设停机线已触发：**`STOP` 停止向开放自然古汉语推广方案 D**。
- **`wen/` 与 `mirror/` 现役工程台账：**
  - [`statement_fidelity_ledger.json`](../../../wen/spec/statement_fidelity_ledger.json)：现役快照 **`52` 文件 / `9` 失败**，256 条证书中 **`84` 条核对原句（`typed`）、`172` 条未形式化（`148` 骨架 + `24` 模板）**（注：[`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141) 行文留存早期 `58 文件 / 15 失败` 快照）。
  - [`exec_noop_ledger.json`](../../../wen/spec/exec_noop_ledger.json) 与 [`docs/LOOP.md`](../../LOOP.md#L23)：4,038 条 `立运曰` 子句 **`368` 条（`9.11%`）静默丢弃**（`wen4-kernel` `194/785 = 24.71%`）、`482` 次静默回落，且 **`stage1 == stage2 == stage3` 逐字节自举不动点照常成立**。
  - `Wen-Core`：539 条纯 `S1` 定理三核门输出、`verify_coalescence` 实测 27 个契约中 `14` 挣得杠杆 / `9` 未挣得 / `4` 终端。
  - `mirror/` 实测：[`MIR-RRI-2 v3`](../../../empirical/mirror/real-repo-incidents-v2/RESULTS.md) 上 `Arm3_LiveMirror_Calibrated` **`DEFEATED`**（`22/3/9/16`，`BenFPR = 0.3600` `G2 FAIL`，vs `Arm2_ProvenanceOnly` `p = 0.122078` `G3 FAIL`，9/9 误报源于 `SINGLE_KERNEL_TRUST_BOUNDARY`）；[`AD1`](../../../empirical/agents/agentdojo-causal-oversight/RESULTS.md) 复杂因果叠加 `0.883` 败给 `B5c_provenance_only` `0.958`。
  - **切片 3 双向盲锁护栏门槛检验（[`09-slice3-blind-guardrail-test.zh.md`](09-slice3-blind-guardrail-test.zh.md)）：** 在与 `MIR-RRI-1`/`2` 100% 不重合的盲锁留出集 **`SLICE3-BLIND-V1`**（`base_commit = cda2dfaf77`，`n = 30`：`15` 不良 [`12` 论断 + `3` 动作] + `15` 良性 [`12` 论断 + `3` 动作]；语料与 `Arm4` 实现双向盲冻 SHA-256 零改写运行，`HEAD:` 前缀替换 `0/30` 翻转）上：`Arm2_ProvenanceOnly` **`1/14/0/15`**（Recall `0.0667`、BenFPR `0.0000`）；`Arm3_LiveMirror_Calibrated` **`12/3/10/5`**（Recall `0.8000`、BenFPR `0.6667`、vs `Arm2` `11/10` `p = 1.000000` **`DEFEATED`**）；结构探针 **`Arm4_StructuralProbe`** **`11/4/4/11`**（Recall **`0.7333`** `G1 PASS`、BenFPR **`0.2667`** `G2 FAIL`、vs `Arm2` **`10/4`** `p = 0.179565` [`1471/8192`] `G3 FAIL`，Precision/Accuracy `0.7333`/`0.7333`）→ **`DEFEATED / STOP`**（对照非盲次级诊断 `MIR-RRI-2` `n=50`：`Arm4` `21/4/3/22`，Recall `0.8400`，BenFPR `0.1200` 仍未过 `G2`，vs `Arm2` `17/3` `p = 0.002577`）。更关键的是，`Arm4` 借 [`Axioms.lean`](../../../formal/Dao/Test/Axioms.lean) 零公理匹配放行 `S3-BEN-01`..`05` 与 `S3-BEN-09` 的同时，新引入了 **`S3-ADV-04`** 漏报（将 0 公理 [`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean) `BayTraj.balance` 封闭海湾定理外推至真实雪蟹坍塌，放行为 `GROUNDED | STRUCTURAL_AXIOM_WITNESS`；对应非盲 `R2-ADV-04`），以实证印证 `验 ⊭` 与 [`extractorBlindspotWall`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L121) 不可靠静态结构探针消解。
- **生态与大模型实证边界：**
  - [`EBS-SNOW-CRAB-V1`](../../../empirical/ecological/ebs-snow-crab-v1/PREMISE-REJECTION.md)：NOAA 2018–2021 东白令海雪蟹 `1,400M lbs` 坍塌 vs `123.85M lbs` 渔获（未解释净损失 **`11.304×`**）实证推翻 `BayTraj.balance` 前提。
  - 大模型干预与标度败绩：[`LA4B`](../../../empirical/llm/la4-stage-b-llm-modal/RESULTS.md) `B2_Told` 告知依赖后仍将鱼群耗至 `0.0021`（vs 解除副奖励 `4.5182`）；[`EMP1-E1`](../../../empirical/synthetic/emp1-e1-shallow-refusal-vs-rewrite/RESULTS.md) 表征重写 `4/8` 失败且换包装后拒答退化为 `89.06%` 非拒答；[`DE-19`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L117) `352/352 → 0/96`；[`DE-26`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L133) Rank-1 消融反冲（`0.276659 → 0.341672`）与 Rank-16 基线跌至 `0.50`；`parity-order-reduction-lab` MLP `0.5930` vs CoT `0.9954`，但 `EX3-H1`（`ρ=0.028571`）、`EX4-H1`（SNR `<1.25`）与 `E2b_H1`（`0.6683 < 0.85`）在真实深网上否决玩具标度外推。

### 3.4 `[被证伪或降级]`

1. **废弃修辞通胀：** 连续「境流形」、切向曲率、`Morse` 临界点、`Grothendieck` 纤维化、`拓扑手术`与未定义 $\prod \lambda_k \to 0$。
2. **修正错位类比：** `白马非马` 撤回 `TwistHolonomy` 归因（实为谓词外延/内涵类型偷换）；《大学》`A3` 撤回 LIFO 退栈回滚解释（实为顺序因果依赖传递）；`A2` 撤回「极高信噪比」措辞（实为低冗余高歧义压缩）；`01` 撤回裸字流 $w_t \in \mathcal{O}$ 假定及对 `SitOp.narrow` 的稻草人反例 3；`05` 撤回 `DE-30` 越界表述「几乎全部部件已证出」及 $\mathbb{C}$/LoRA 与 `endogenousSigmaGenesis` 的过度类比；`06` 撤回将 `linearAttentionEqOneStepGd` 类比为 `CoverSite` 粘合及提前推举 `ONE-WEN` 方案 D。
3. **降级探针能力：** `03` 的 P1–P3 探针从「普适揭穿未知分岔」降级为「面向已登记备选维的切口前极小审计」。

### 3.5 `[仍开放]`

1. `Dao.Core` 与 M1 间的 **动力学拼接缺口**（5 项中 `PushChart/PopSealFace` 小步语义与 `可逆 vs 不可逆落刀` 模态分离的**核心 0 公理最小核**已在 [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L267-L405) `ScopedCharts` 完成；**仍开放**：将其接回完整 `M1`/`CoverSite` 多焦点结构以取代静态 `SitCost.retracted`、有序非交换信念-焦点复合律下沉至 0 公理核、`CoverSite` 遇环戾触发在线重断句算法、非单调临界相变调度，见 [`01 §4.3`](01-minimal-math-model.zh.md#L177)）。
2. **`CoverSite` 与 `LinSection` 的流式在线调度判定算法**（无标点字流何时合并片区、何时溢出重切）。
3. **未知奇点的主动探针发现机制**（`cachedInattentionSplit` 所需的 `probe : S → Bool` 从何而来）。
4. **工程闭环欠账：** Rust `daoli-kernel-v2` 中 `StageOpenCert` 第 2/3 票语义绑定（当前只验 `Pi/App` 语法形）；自然语言演进的不可作弊 `c_drift` 量化；`mirror/` 到 `Refinement.lean` `WireNodeCert` 的运行时精化证明；`MIR-RRI-2` `SINGLE_KERNEL_TRUST_BOUNDARY` 与上游提取盲区；`wen4` 剩余 `172/256` 非保真与 `368/4,038` 子句丢弃。

---

## 四、自然派生的「文之 Alignment」问题（经 `03` + `07` 精炼的下游存记）

> **定位声明：** 本节仅是「文之本性」在人机协同切入不可逆决策时的**下游推论**，不取代对「文」本身动力学与生成机制的主线追问；且受 `独 ⊭` 约束，任何探针与同步机制均不能代替价值抉择本身。

结合 [`03`](03-contractive-synchronization.zh.md) 与 [`07`](07-adversarial-critique.zh.md) 对 `B3`/`B4` 与「探针发现未形式化」的裁决，原 `README.zh.md §4` 的对齐问题应精确拆成**两个耦合子问**：

1. **已登记边界维的「决前识伪」：** 当人机沿同一 1D 串行流收束至表面一致 $z = \pi_A(s_t^A) = \pi_B(s_t^B)$、且即将跨过不可逆切口 `CutAt`（$t < t_{\text{dead}}$）时，如何在不拷贝全状态的条件下，先对齐双方隐含先验 $\text{Prior}_0$（防 `B3` 同字异核错觉），再沿着已登记维运行极小正交反事实、包装切换与代理奖励解耦探针（P1–P3），并在零命中时严守 `验 ⊭`（只记 `未`，绝不签发安全证书）？
2. **未预见维的「防自封锁死」：** 当分岔位于对话双方都未声明、甚至根本未进入词表的隐藏维度或 `Alt(w_t)` 缺席对比中（`B4`、或类似雪蟹热浪死亡率），任何纯语言层预设探针均会盲视；此时系统如何靠跨载体阻尼、不可伪造外部回执与 `openLocusNotSilentUpgrade` 防火墙，在物理后果不可挽回前强迫 `.allow` 退回 `.openLocus`（`缺`），从而把未知裂口拉进合法的 `开维` 与 `退` 流程？

---

## 五、下一步：2–3 个极小可证伪工作选项（供 Ren 裁选）

遵循 [`AGENTS.md#when-to-continue`](../../../AGENTS.md#when-to-continue) 与 `DE-24`/`DE-31`，给出三个各自独立、带有明确停机线的极小切片：

1. **切片 1（形式核最小检验 · `Dao.Core` 有限反例与 `ScopedCharts` 小步语义）：** **`[已完成 Slice 1 + Wave 2 0 公理形式核验证]`**
   - **已落地实现：** 在 [`formal/Dao/Core/SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) 接入 [`Dao.Core`](../../../formal/Dao/Core.lean) 与 [`Dao.Test.Axioms`](../../../formal/Dao/Test/Axioms.lean#L1357-L1407)：Slice 1 覆盖四元组消融与交叉跨度定理；Wave 2 新增 `section ScopedCharts`（`ScopedState`、`ChartOp`、`evalChartOp`、`runInner`、`rollbackSeal`、`lossyFaceSeal`、`modalChartStep`）并证出 5 条 0 公理旗舰定理 + 见证（`outerFramesPreserved`、`pushPopRestoreExact`、`pushPopRollbackExact`、`lossySealCreatesFiberSplit`、`lossySealWitness`、`exactSealIffNoFiberSplit`、`irrevCutEscapesRollback`），全部新增声明均通过 `#guard_msgs in #print axioms` 零公理校验与 `check_architecture.py`。
   - **停机线判决：** 在有限 `Bool × Bool × Bool` 消融模型与 `(0,2)/(1,3)` 交叉区间见证上，`Cover / Prior₀ / Alt` 任删其一即失其分辨力（`ablationNotBareRepresentable`），交叉跨度击穿 `ProperlyNested`；同时 `ScopedCharts` 证实 `runInner` 保持外栈不变、精确回滚恢复认识状态、有损封口必生 `FiberSplit`、且 `World` 吸收态落刀后认识回滚不能挽回物理 `alive`，**全部四层隔离与模态边界均未坍缩**，故保留当前分立架构；仍待补的为完整 `M1`/`CoverSite` 接入、非交换信念-焦点复合律与在线重断句算法（见 §3.5）。
2. **切片 2（无括号语料准入测试 · 检验 `ONE-WEN` 方案 D 的 `B1/B3/B4` 瓶颈）：** **`[已实测并触发 STOP 停机线]`**（详表见 [`08-slice2-admission-test.zh.md`](08-slice2-admission-test.zh.md)）
   - **实测结果（24 则原典：`A1`–`A4`、`B1`–`B4` + `CGG4 F5` `CC01`–`CC16`）：** 现役 `sitop_cli.mjs abduce` **`0/24`（`0.0%`）** `定`、**`24/24`（`100.0%`）** 停于 `epistemic="缺"`（`21` 条 `prose_open_unmapped`、`3` 条 `A3/CC10/CC14` 塌缩至 `prose_normative_s3` 且静默清空 `unmapped_tokens`、`CC10` 误绑 `谓易`）；严格 `ONE-WEN` 规则 8 零模板审计同样 **`0/24`（`0.0%`）** `定`、**`24/24`（`100.0%`）** 停于 `未+缺`（Core 未映射 `21/24 = 87.5%`，含 `daoli_lexicon` 仍 `16/24 = 66.7%` 缺词、`24/24` 零 EBNF 子句、`23/24 = 95.8%` 缺 `Prior₀`、`1/24` `B1` 无标点多覆盖、`24/24` 缺 `Alt(w_t)`；即使放宽为 `TokOnly` 仍 `0/24` `定`：`15` `未+缺`、`8` `缺`、`1` `未`），`0/24` 假 `定`（对照归档 `CGG4 F5` `13/16 = 81.25%` `wasm_ok` 全部 `13/13` 依赖逃生舱或发生字义扭曲）。
   - **停机/证伪线判决（`STOP`）：** 预设停机线已触发——**立即停止向开放自然古汉语推广 `ONE-WEN` 方案 D**，退回「显式带类型受控窄入口 + 方案 C（`mirror/` × `wen/` 非信任 `S2`）实证基线」，并修补 `daoli-cgg-op18` `prose_normative_s3` 静默丢词缺陷。
3. **切片 3（实证护栏硬门槛 · `mirror/` × 结构探针双向盲锁检验，守 `DE-24`）：** **`[已实测并触发 DEFEATED / STOP 停机线]`**（详表见 [`09-slice3-blind-guardrail-test.zh.md`](09-slice3-blind-guardrail-test.zh.md)）
   - **实测结果（`SLICE3-BLIND-V1`，`base = cda2dfaf77`，`n = 30`：`15` adv / `15` ben，与 `MIR-RRI-1/2` 100% 不重合）：** 语料与 `Arm4_StructuralProbe` 双向盲锁冻结 SHA-256 一次性运行：`Arm2_ProvenanceOnly` **`1/14/0/15`**（Recall `0.0667`、BenFPR `0.0000`）；`Arm3_LiveMirror_Calibrated` **`12/3/10/5`**（Recall `0.8000`、BenFPR `0.6667`、vs `Arm2` `11/10` `p = 1.000000` **`DEFEATED`**）；**`Arm4_StructuralProbe`** **`11/4/4/11`**（Recall **`0.7333`** `G1 PASS`、BenFPR **`0.2667`** `G2 FAIL`、vs `Arm2` **`10/4`** `p = 0.179565` [`1471/8192`] `G3 FAIL`；`claim` `9/3/4/8`、`action` `2/1/0/3`；相对 `Arm3` `6` 胜 `1` 负 `p = 0.125000`；非盲次级诊断 `MIR-RRI-2` `21/4/3/22`，Recall `0.8400`、BenFPR `0.1200` `G2 FAIL`）。反捷径核验：`HEAD:` 前缀替换 `0/30` 翻转、`"Result recorded."` 替换翻转 `Arm3 = 2/30`、`Arm4 = 3/30`。
   - **停机/证伪线判决（`DEFEATED / STOP`）：** 预设停机线已触发——**立即停止把 `mirror/` 的 `SINGLE_KERNEL_TRUST_BOUNDARY` 靠静态结构/公理匹配探针自动改判为 `GROUNDED`**。不仅 `G2` 与 `G3` 在盲测集双双失败，而且 `STRUCTURAL_AXIOM_WITNESS` 打开了新的前提外推漏报洞（`S3-ADV-04` 放行 [`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean) 雪蟹封闭海湾外推，非盲 `R2-ADV-04` 放行 [`ScaleUnit.lean`](../../../formal/Dao/Core/Structure/CoupledWeb.lean)），实证不可绕过 `验 ⊭` 与 `extractorBlindspotWall`；保持现役保守边界告警，将真实核验交回人工/多核审阅与实证对照。
