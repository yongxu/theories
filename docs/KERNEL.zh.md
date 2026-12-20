# 形式数学核

<a id="形式数学最小核最小双核与建设性综合层"></a>
<a id="1-最小双核架构"></a>

[English](KERNEL.md) · [首页](../README.md) · [全景总览](README.md) · **形式数学核** · [形式主干总图](../formal/README.md) · [自动模块总表](../formal/INDEX.md) · [对齐总账](LOOP.md) · [历史组件](../history/README.md) · [检验](../empirical/TESTS.zh.md)

> **本篇职责：** 用一条连贯的数学叙事，从单个观测单元出发走完 `formal/Dao/` 的核心定理链。完整的模块清单、公理分层与构建命令见自动生成的 [`formal/INDEX.md`](../formal/INDEX.md) 与 [`formal/README.md`](../formal/README.md)；本篇不手写文件数、模块数或行号锚点。  
> **文档边界说明（`DE-30`）：** 机械检查脚本（`check_architecture.py`、`sync_formal_docs.py`、`cutover_verify.py`）消除的是计数、路径、断链与符号漂移；自然语言转述与形式定理前提/量词之间的语义保真，仍须经独立只读审阅核对，不能由机械绿灯代证。

---

<a id="ch1-one-unit"></a>
## 1. 从一个单元开始（过程、观察窗、守卫）

一切从三件极朴素的东西开始：一个演化**过程** `P : Process S A`（状态 `S`、动作 `A` 与转移关系，见 [`Unfolding`](../formal/Dao/Core/Kernel/Unfolding.lean)）、一扇**观察窗** `q : S → O`（把状态映成读者看见的读数，见 [`Observation`](../formal/Dao/Core/Kernel/Observation.lean)），以及一条**守卫** `G : S → Prop`（标注哪些状态仍处于存续之内）。

在 [`Unit`](../formal/Dao/Core/Kernel/Unit.lean) 中，这三者合为一个观测单元 `Triple S A O`；当它再配上一个真实落脚的初始点时，即成为带有见证的 [`ZiCore`](../formal/Dao/Core/Kernel/Unit.lean)（中文脉络里称作「子」）。我们关心的第一个问题极其具体：

- 读者只看见 `q s`，却面对沿着 `P` 展开的轨迹 `Trace`（[`Unfolding`](../formal/Dao/Core/Kernel/Unfolding.lean)）。
- 什么时候，把微观过程压缩到观察窗上的宏观过程 `outer`，既不漏掉真实可达的演变，也不凭空造出微观做不到的伪轨迹？[`projectionExactIff`](../formal/Dao/Core/Kernel/Unfolding.lean) 给出充要条件：每一步微观步都能投影，且每一步宏观步都能从等价类的**每一个**代表元提升。
- 沿着双载体上的相关演化，[`runsRelated`](../formal/Dao/Core/Kernel/Unfolding.lean) 刻画两条轨迹如何步步保持对应。

一旦选定了 `(P, q, G)`，后续所有关于「盲区、存续、死线、接力、粘合与敞开」的问题，都在同一个单元骨架上展开。

---

<a id="ch2-closure-principle"></a>
<a id="quotient-blindness"></a>
## 2. 同一条闭性原理（`Closed`、`FiberSplit` 与 `验 ⊭` / `独 ⊭`）

只看观察窗 `q` 的读者，天然受到一条几何约束：凡被关系 `R`（例如 `q x = q y`）合并的两个状态，经该读数所能作的任何判别都必须一致——这种谓词称为 `R`-**封闭**（[`Closed`](../formal/Dao/Core/Kernel/Observation.lean)，以及 [`respectingReadsAlike`](../formal/Dao/Core/Kernel/Observation.lean) 与 [`mergedReadsAlike`](../formal/Dao/Core/Kernel/Observation.lean)）。

由此立刻产生**纤维分裂**（[`FiberSplit`](../formal/Dao/Core/Kernel/Observation.lean)）：只要存在一对在关系 `R` 下不可分辨、但性质 `P` 真假相反的状态 `x ∼ y`（`P x ∧ ¬ P y`），就没有任何 `R`-封闭证书能够同时做到可靠与完备（[`agreeRefutesClosedCert`](../formal/Dao/Core/Kernel/Observation.lean)）。

同一条闭性原理直接推出四组核心后果：

1. **商律存在性：** 给定 `q` 的截面，约化律 `Q → A → Q` 存在当且仅当转移保持 `q`-纤维一致（[`realizedQuotientExistsIff`](../formal/Dao/Core/Kernel/Observation.lean)）。
2. **代理挤压与自锁：** 当存在权衡余地（`Room`）时，仅随耦合分量递增的最优解会把未耦合条件压到可选结果的最低处（[`leastOfRoom`](../formal/Dao/Core/Kernel/Observation.lean)）；在单调读取与自重设规则下，一旦跨过门槛便步步维持闭锁（[`turnLocked`](../formal/Dao/Core/Kernel/Observation.lean)、[`lockedStays`](../formal/Dao/Core/Kernel/Observation.lean)），而规则若不读未耦合分量，其轨迹便对该分量的变迁完全无感（[`unreadCourse`](../formal/Dao/Core/Kernel/Observation.lean)）。
3. **模世之界（`验 ⊭`）：** 把 `R` 取作「有限时间前缀相同」。只要容许轨迹类中存在一对前缀相同而安全性相反的轨迹（[`PrefixSplit`](../formal/Dao/Core/Kernel/FiniteLog.lean)），任何不误报的前缀警报都必然放过其中的坏轨（[`splitPassesBad`](../formal/Dao/Core/Kernel/FiniteLog.lean)、[`soundPrefixMonitorPassesBad`](../formal/Dao/Core/Kernel/Boundaries.lean)、[`prefixMonitorRefutesClosedCert`](../formal/Dao/Core/Kernel/Boundaries.lean)）；在安全性对双重否定稳定的条件下，精确前缀判据存在当且仅当不存在此类分裂（[`exactRange`](../formal/Dao/Core/Kernel/FiniteLog.lean)）。
4. **律义之界（`独 ⊭`）：** 把 `R` 取作「变换评价参数而动力学不变」（[`ParamIndep`](../formal/Dao/Core/Kernel/Boundaries.lean)，经 [`paramIndepIffClosed`](../formal/Dao/Core/Kernel/Boundaries.lean) 归约到 `Closed`）。任何在某处成立且不随评价参数变化的动力学律，只要存在使目标失败的对抗参数，就永不蕴涵该目标（[`ParamIndep.notEntails`](../formal/Dao/Core/Kernel/Boundaries.lean)、[`ParamIndep.cannotEntail`](../formal/Dao/Core/Kernel/Boundaries.lean)）。

<a id="param-indep-not-entails"></a>
*(两道 `⊭` 边界在数学上共出 `Closed` 几何，在仓库结构上则作为最高护栏：现实容许哪些轨迹由现场经验辨认，价值立向由 [`THEWAY.md`](../THEWAY.md) 独立给出。)*

---

<a id="ch3-genesis-persistence"></a>
<a id="dissipative-open"></a>
## 3. 生成与存续（`Lfp`、`Gfp`、构造性零公理与无 `.injEq` 豁免）

把目光从单步转向无限展开，[`Fixpoint`](../formal/Dao/Core/Kernel/Fixpoint.lean) 不依赖有限状态假设，直接给出单调算子的两个对偶不动点：

$$\mathrm{Box}_R(P)(x) \equiv \forall y,\, R(x,y) \to P(y), \qquad \mathrm{Gfp}(F)(x) \equiv \exists K,\, K \subseteq F(K) \wedge K(x), \qquad \mathrm{Lfp}(F)(x) \equiv \forall K,\, F(K) \subseteq K \to K(x).$$

- **最大不动点 `Gfp` 刻画存续：** `guardBoxOp R guard K` 的后不动点恰是落在守卫内且在 `R` 下封闭的区域（[`postFixedGuardBoxOpIff`](../formal/Dao/Core/Kernel/Fixpoint.lean)）。其最大不动点 [`gfpFixed`](../formal/Dao/Core/Kernel/Fixpoint.lean) 刻画无尽可达仍不越线的最大安全域——即存续核 [`ViabilityKernel`](../formal/Dao/Core/Kernel/Fixpoint.lean)（[`kernelIffGfp`](../formal/Dao/Core/Kernel/Fixpoint.lean)、[`gfpStepViability`](../formal/Dao/Core/Kernel/Fixpoint.lean)）。
- **最小不动点 `Lfp` 刻画必止与不再现：** 对偶地，`Lfp (Box R)` 排除无尽重返（[`lfpBoxNonrecurrent`](../formal/Dao/Core/Kernel/Fixpoint.lean)），用来证明有限储备在严格净耗下必然触底、以及不可逆的终止见证（[`natLtLfpNonrecurrentWitness`](../formal/Dao/Core/Kernel/Fixpoint.lean)）。
- **构造性零公理底盘：** 整个 `Dao.Core.*`（除元编程工具 [`Dao.Core.Meta`](../formal/Dao/Core/Meta.lean)）、[`Dao.Learning.Discrete.RelationalGenesis`](../formal/Dao/Learning/Discrete/RelationalGenesis.lean) 以及 `Dao.Alignment.{Theory,Governance,Runtime,Evidence}` 全部建立在纯 Lean `Init` 之上，不引入 `Mathlib`、`Classical.choice`、`propext` 或 `Quot.sound`，且已完成**零 `.injEq` 豁免**收口（由 [`Dao.Test.Axioms`](../formal/Dao/Test/Axioms.lean) 自动全量扫描并经 `formal/core-isolated` 与独立 `nanoda_bin` 内核双重核验）。

---

<a id="ch4-one-operator"></a>
## 4. 一个算子的多种实例（`BestSound` 的统一视角）

这一整条核之所以紧凑，是因为看似分散的几个概念，其实都是同一个算子 **`BestSound Agree T`**（[`Fixpoint`](../formal/Dao/Core/Kernel/Fixpoint.lean) 中「落于 `T` 之内且在关系 `Agree` 下封闭的最大区域」，即 `Gfp (guardBoxOp Agree T)`）在不同关系 `Agree` 下的具体实例：

| 取什么关系 `Agree` | 目标 `T` | `BestSound Agree T` 实例化为 | 所在模块 |
|---|---|---|---|
| 单步转移 `step` | 守卫 `G` | 存续核 [`ViabilityKernel`](../formal/Dao/Core/Kernel/Fixpoint.lean) | `Dao.Core.Kernel.Fixpoint` |
| 读数等价 `Ker q` | 守卫 `G`（或存续核） | 当前可确知始终安全的区域 [`KnowsAlways`](../formal/Dao/Core/Kernel/JointKernel.lean) | `Dao.Core.Kernel.JointKernel` |
| 转移与读数跳变的联合 `step ∪ Ker q` | 守卫 `G` | 联合存续与可读核 [`JointKernel`](../formal/Dao/Core/Kernel/JointKernel.lean)（[`jointKernelIffBestSound`](../formal/Dao/Core/Kernel/JointKernel.lean)） | `Dao.Core.Kernel.JointKernel` |
| 观测单元内的活性守卫 `liveGuard` | 单元存续 | 单元本体 [`Triple.body`](../formal/Dao/Core/Kernel/Unit.lean)（[`Triple.bodyLargest`](../formal/Dao/Core/Kernel/Unit.lean)） | `Dao.Core.Kernel.Unit` |
| 有限实验与扩展操作下的同答 | 既有区分 | 后续同答 [`Continuation.Same`](../formal/Dao/Core/Kernel/Continuation.lean)（[`extensionIff`](../formal/Dao/Core/Kernel/Continuation.lean)） | `Dao.Core.Kernel.Continuation` |
| 评价参数变换纤维 | 规范目标 | 律义不可推 [`ParamIndep`](../formal/Dao/Core/Kernel/Boundaries.lean)（[`paramIndepIffClosed`](../formal/Dao/Core/Kernel/Boundaries.lean)） | `Dao.Core.Kernel.Boundaries` |

因此，`P1`（观与盲）与 `P2`（存与耗）在核内并非两套无关理论，而是同一个保序闭算子沿着不同等价/转移关系的展开。

---

<a id="ch5-knowing-keeping-acting"></a>
## 5. 知道、保持与行动（四层分离、动作选择与干预期限）

「此刻还安全」「从此永远安全」「读者此刻知道它永远安全」「读者在每一步演化后仍一直知道它安全」——这四件事在直觉上常被混为一谈，在 [`JointKernel`](../formal/Dao/Core/Kernel/JointKernel.lean) 中却构成严格递减的四层（[`fourLevels`](../formal/Dao/Core/Kernel/JointKernel.lean)），且由有限反例严格分开（[`fourSeparates`](../formal/Dao/Core/Kernel/JointKernel.lean)、[`sixSeparates`](../formal/Dao/Core/Kernel/JointKernel.lean)）：

1. **四层分离：** `JointKernel ⊆ KnowsAlways ⊆ ViabilityKernel ⊆ Guard`。只有当观察窗满足可达提升（`ReachLift`）时，读数核才不落后于动力学存续核；而在实际接力时，[`Handoff`](../formal/Dao/Core/Kernel/Handoff.lean) 与 [`CommonReading`](../formal/Dao/Core/Kernel/CommonReading.lean) 进一步刻画只有真实落地的报告可用时谁能读出什么。
2. **动作选择与跨系统迁移：** 仅能观察还不够，还得选得对动作。[`Guarantee`](../formal/Dao/Core/Kernel/Guarantee.lean) 定义递归可达保证 `Can`，并用 [`transfersIff`](../formal/Dao/Core/Kernel/Guarantee.lean) 给出正性保证在两个系统之间迁移的充要条件。
3. **小湖渔场与干预期限：** [`LandedCatch`](../formal/Dao/Core/Models/LandedCatch.lean) 把「小湖亲鱼」形式化为具体模型：收船本身也耗鱼，若想保住一对亲鱼，最晚得在第一网之后停手（[`fisheryDeadline`](../formal/Dao/Core/Models/LandedCatch.lean)、[`catchHistoryDeadline`](../formal/Dao/Core/Models/LandedCatch.lean)）。在一般耗散层面，[`Deadlines`](../formal/Dao/Core/Dissipation/Deadlines.lean) 用 [`CutAt`](../formal/Dao/Core/Dissipation/Deadlines.lean)、[`NoReturnAt`](../formal/Dao/Core/Dissipation/Deadlines.lean)、[`reserveMarginViableIff`](../formal/Dao/Core/Dissipation/Deadlines.lean) 与 [`lateMarginBreach`](../formal/Dao/Core/Dissipation/Deadlines.lean) 精确刻画何时转向尚来得及；[`monitorPlantEarlySavesVsBlindCollapse`](../formal/Dao/Core/Dissipation/Deadlines.lean) 与 [`sixUnitSeamLoopPlant`](../formal/Dao/Core/Models/Witnesses.lean) 给出双钟赛跑见证（读储备者第 1 步切换保活，仅观表象者到第 3 步仍未定而崩塌）。另外，[`twoLakeFishery`](../formal/Dao/Core/Models/Witnesses.lean) 与 [`ungatedRebound`](../formal/Dao/Core/Models/Witnesses.lean) 分别展示未监测分量被抽干与份额越阈后闭锁的锐利反例。

---

<a id="ch6-larger-units"></a>
## 6. 怎样形成更大的单元（商、模拟、粘合与预算条件）

单个单元如何拼成更大的单元，又在哪里会卡住？核心结论分布在 `Dao.Core.Structure`、`Dao.Core.Dissipation` 与 `Dao.Core.Communication`：

- **商与手术干预：** [`CoveringAndGluing`](../formal/Dao/Core/Structure/CoveringAndGluing.lean) 将商存在性统一到 `DynamicXiang` 与 `GlobalActionQuotient`（[`quotientExistsIffAll`](../formal/Dao/Core/Structure/CoveringAndGluing.lean)），并保留带构造性选择的 `CoverSite`；[`SurgicalIntervention`](../formal/Dao/Core/Structure/SurgicalIntervention.lean) 给出干预后保持商结构的充要条件（[`surgicalQuotientExistsIff`](../formal/Dao/Core/Structure/SurgicalIntervention.lean)）；[`CausalCompression`](../formal/Dao/Core/Structure/CausalCompression.lean) 刻画最小因果商的泛性质（[`minimalCausalQuotientUniversal`](../formal/Dao/Core/Structure/CausalCompression.lean)）与静态编码本的局限（[`noUltimateStaticCodebook`](../formal/Dao/Core/Structure/CausalCompression.lean)）。
- **模拟、耦合与涌现大单元：** [`QuasiMetric`](../formal/Dao/Core/Dissipation/QuasiMetric.lean) 定义有向拟度量 `QuasiDist`、非扩张 `IsScaleDPI` 与松弛模拟 `VSimulation`：模拟可串联（[`VSimulation.compAdd`](../formal/Dao/Core/Dissipation/QuasiMetric.lean)），当增益吸收半径且守卫在半径内可传时，抽象存续核传到具体过程（[`VSimulation.absorbingRadiusTransfer`](../formal/Dao/Core/Dissipation/QuasiMetric.lean)）。[`ZiOperator`](../formal/Dao/Core/Structure/ZiOperator.lean) 与 [`CoupledWeb`](../formal/Dao/Core/Structure/CoupledWeb.lean) 证明满足相干与无分裂条件（[`ziCoherenceIffYunNoSplit`](../formal/Dao/Core/Structure/ZiOperator.lean)）的耦合子网如何涌现出宏观单元（[`ziComposeEmergesMacroZi`](../formal/Dao/Core/Structure/CoupledWeb.lean)），延伸至 [`MacroUnit`](../formal/Dao/Core/Structure/MacroUnit.lean)。
- **为什么局部皆安却无法粘合：** [`OrderAndCycles`](../formal/Dao/Core/Structure/OrderAndCycles.lean) 的反排序母定理 [`totalRefutesCrossedRelations`](../formal/Dao/Core/Structure/OrderAndCycles.lean)（以及充要刻画 [`totalSafeIffNested`](../formal/Dao/Core/Structure/OrderAndCycles.lean)）证明：语境交叉时，任何全序关系都无法无损压平所有语境（`和而不流`）。[`HorizonAtlas`](../formal/Dao/Core/Structure/HorizonAtlas.lean) 证明局部两两一致在存在非平凡和乐扭曲时仍无全局截面（[`twistHolonomyRefutesGlobalSection`](../formal/Dao/Core/Structure/HorizonAtlas.lean)）。
- **预序预算与额外条件：** [`OrderedScale`](../formal/Dao/Core/Dissipation/OrderedScale.lean) 在无需减法与负数的加法预序上给出耗散不变（[`neutralPairInvariant`](../formal/Dao/Core/Dissipation/OrderedScale.lean)，需右消去 `RightCancellative`）与有限预算必竭（[`orderedScaleTimesLfp`](../formal/Dao/Core/Dissipation/OrderedScale.lean)）；[`ReservePool`](../formal/Dao/Core/Dissipation/ReservePool.lean) 刻画并发共耗击穿底线（[`concurrentDrainBreachesFloor`](../formal/Dao/Core/Dissipation/ReservePool.lean)）。
- **词表永远需要敞开：** [`Openness`](../formal/Dao/Core/Kernel/Openness.lean) 通过 Lawvere 对角化证明任何无不动点自映射都留有说不出的对角之缝（[`gapUnsaid`](../formal/Dao/Core/Kernel/Openness.lean)、[`claimsIncomplete`](../formal/Dao/Core/Kernel/Openness.lean)），逐级展开序列永不倒回旧范围（[`Unfolds.neverReturns`](../formal/Dao/Core/Kernel/Openness.lean)），且与反例态合并的 `OPEN_LOCUS` 不能静默升级为 `allow`（[`openLocusNotSilentUpgrade`](../formal/Dao/Core/Kernel/Openness.lean)）。

---

<a id="ch7-independent-inputs"></a>
<a id="2-dual-core-module-reference"></a>
## 7. 什么仍须独立给出（两道 `⊭` 与向上三层）

核心零公理骨架只说出「给定前提后的结构必然性」。走进真实系统时，有五类东西**绝不能**由纯逻辑凭空推出，必须独立给出或显式接桥：

1. **价值与取舍（`独 ⊭`）：** 谁有权否决、谁承担代价、什么值得保留，来自 [`THEWAY.md`](../THEWAY.md)，而非动力学本身。
2. **现实容许的轨迹类（`验 ⊭`）：** 哪些故障、对抗与分布漂移在真实环境中可能发生，必须回到预注册经验检验 [`empirical/TESTS.zh.md`](../empirical/TESTS.zh.md)（包括全部 `DEFEATED` 败绩与 `EX2` 撤回记录）。
3. **连续定量分析（Rank 1 · [`Dao.Analysis`](../formal/Dao/Analysis.lean)，Mathlib 标准 3 公理，严格领域无关）：**
   - 基范空间收缩 [`baseSeminormDpi`](../formal/Dao/Analysis/Geometry/BaseNorm.lean) 与单形总变差统一 [`tvDistEqSimplexBaseDist`](../formal/Dao/Analysis/Probability/Divergences.lean)（推得 [`tvDistDpi`](../formal/Dao/Analysis/Probability/Divergences.lean)、[`klDivDpi`](../formal/Dao/Analysis/Probability/Divergences.lean)、[`donskerVaradhanBound`](../formal/Dao/Analysis/Probability/Divergences.lean)）；
   - 收缩跟踪与通量-活性界（[`dobrushinContraction`](../formal/Dao/Analysis/Dynamics/ContractionAndTracking.lean)、[`rmsTrackingBallInvariant`](../formal/Dao/Analysis/Dynamics/ContractionAndTracking.lean)、[`turPositiveEntropyRateFloor`](../formal/Dao/Analysis/Dynamics/MetastabilityAndFlux.lean)、[`threeRazorDissipativeSeparation`](../formal/Dao/Analysis/Dynamics/MetastabilityAndFlux.lean)）；
   - 决策与随时检测：[`Blackwell`](../formal/Dao/Analysis/Decision/Blackwell.lean)、部分观测信念综合接回核心 `JointKernel`（[`winningBeliefIffSafePolicy`](../formal/Dao/Analysis/Decision/BeliefSynthesis.lean)、[`winningBeliefJointKernelBridge`](../formal/Dao/Analysis/Decision/BeliefSynthesis.lean)），以及 Ville、Wald–Chernoff 与混合观测放大界（[`anytimeVilleInequality`](../formal/Dao/Analysis/Decision/SequentialDetection.lean)、[`waldChernoffLowerBound`](../formal/Dao/Analysis/Decision/SequentialDetection.lean)、[`expSlotMixtureWald`](../formal/Dao/Analysis/Decision/SequentialDetection.lean)）。
4. **神经学习动力学（Rank 2 · [`Dao.Learning`](../formal/Dao/Learning.lean)）：** 零公理关系发生（[`RelationalGenesis`](../formal/Dao/Learning/Discrete/RelationalGenesis.lean)）加上 Mathlib 神经表征阻碍（如 [`kXorZeroLinearGradientWall`](../formal/Dao/Learning/Neural/CompressionAndGrokking.lean)、[`EoSHypocoerciveTube`](../formal/Dao/Learning/Neural/EoSHypocoerciveTube.lean)）。只有唯一单向桥 [`Mechanistic`](../formal/Dao/Alignment/Bridges/Mechanistic.lean) 允许从对齐层引入学习层结论。
5. **对齐治理与零公理可执行精化（Rank 3 · [`Dao.Alignment`](../formal/Dao/Alignment.lean)）：**
   - 结构理论：日落刹车 [`constitutionalBrakePreservation`](../formal/Dao/Alignment/Theory/CoAlignment.lean) 与精确边界审计 [`constitutionalBrakeBoundarySummary`](../formal/Dao/Alignment/Theory/BrakeReview.lean)、非标量否决 [`nonScalarOpenLocusVeto`](../formal/Dao/Alignment/Theory/CoAlignment.lean)、无主镜像 [`openMirrorNonSovereignty`](../formal/Dao/Alignment/Theory/CoAlignment.lean)；
   - 运行时与零导入 WASM32：[`AuditGuard`](../formal/Dao/Alignment/Runtime/AuditGuard.lean)（[`runtimePassRefinesKernelViability`](../formal/Dao/Alignment/Runtime/AuditGuard.lean)）、[`VerdictWasmModule`](../formal/Dao/Alignment/Runtime/VerdictWasmModule.lean)（[`verifiedVerdictWasm_zero_imports`](../formal/Dao/Alignment/Runtime/VerdictWasmModule.lean)），与 [`mirror/`](../mirror/README.md)、[`wen/`](../wen/web/README.md) 对齐；
   - 隔离证据边界：[`OssCommitSplitBridge`](../formal/Dao/Alignment/OssCommitSplitBridge.lean) 按 Tier 3 隔离在 `DaoQuarantined` 中，不混入默认理论主干。

---

<a id="appendix-pillars"></a>
## 附录：四柱检索索引与术语对照

四柱（`P1`–`P4`）仅作为**检索视角**保留，不声称一切动力学必正交分解为四柱（详见 [`SPINE-REVIEW.zh.md`](design/formal-spine-review/SPINE-REVIEW.zh.md)）：

| 检索柱 | 关注问题 | 核心入口 |
|---|---|---|
| **`P1` 观与盲** | 摘要合并何时致盲、有限日志与参数纤维边界 | [`Observation`](../formal/Dao/Core/Kernel/Observation.lean) · [`FiniteLog`](../formal/Dao/Core/Kernel/FiniteLog.lean) · [`Boundaries`](../formal/Dao/Core/Kernel/Boundaries.lean) · [`SurgicalIntervention`](../formal/Dao/Core/Structure/SurgicalIntervention.lean) |
| **`P2` 存与耗** | 存续核 `Gfp`、耗散预算与干预死线 | [`Fixpoint`](../formal/Dao/Core/Kernel/Fixpoint.lean) · [`JointKernel`](../formal/Dao/Core/Kernel/JointKernel.lean) · [`OrderedScale`](../formal/Dao/Core/Dissipation/OrderedScale.lean) · [`Deadlines`](../formal/Dao/Core/Dissipation/Deadlines.lean) |
| **`P3` 合与阻** | 跨语境反排序、局部一致与全局粘合阻障 | [`OrderAndCycles`](../formal/Dao/Core/Structure/OrderAndCycles.lean) · [`HorizonAtlas`](../formal/Dao/Core/Structure/HorizonAtlas.lean) · [`CoupledWeb`](../formal/Dao/Core/Structure/CoupledWeb.lean) · [`ReservePool`](../formal/Dao/Core/Dissipation/ReservePool.lean) |
| **`P4` 展与开** | 对角化不可尽言、开放位点不静默升级 | [`Openness`](../formal/Dao/Core/Kernel/Openness.lean) · [`CausalCompression`](../formal/Dao/Core/Structure/CausalCompression.lean) · [`CoAlignment`](../formal/Dao/Alignment/Theory/CoAlignment.lean) |

**术语对照：** `Triple` / `ZiCore`（观测单元 / 「子」）· `Closed`（关系封闭）· `FiberSplit`（纤维分裂）· `BestSound`（最大可靠封闭核）· `ViabilityKernel`（存续核）· `KnowsAlways`（当前确知始终安全）· `JointKernel`（联合存续可读核）· `验 ⊭`（有限日志不可证永恒安全）· `独 ⊭`（动力学不蕴涵规范取向）。
