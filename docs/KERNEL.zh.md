# 形式数学核

<a id="形式数学最小核最小双核与建设性综合层"></a>

[English](KERNEL.md) · [首页](../README.md) · [全景总览](README.md) · **形式数学核** · [形式主干总图](../formal/README.md) · [对齐总账](LOOP.md) · [历史组件](../history/README.md) · [检验](../empirical/TESTS.zh.md)

*四柱沿用作定理索引。现行全景导航与对齐核验见 [`docs/README.md`](README.md) 与 [`docs/LOOP.md`](LOOP.md)；`2026-12-12–16` 冻结探索档案见 [`history/explorations/direction-review-20261216/README.md`](../history/explorations/direction-review-20261216/README.md)（可从[原来可做的事是否还做得到](../history/explorations/direction-review-20261216/continuation/README.zh.md#core)或[同一段相遇](../history/explorations/direction-review-20261216/continuation/README.zh.md#encounter)读起）。*

*一动四柱版（2026 年 12 月 7 日，约 15–20 分钟读完），于 2026 年 12 月 11 日 v1.0 切仓后对齐 Lean 4 主干 `formal/Dao`。现行定理总图、分层图与确切前提见 [`formal/README.md`](../formal/README.md) §2–§4；切仓前的模块总索引与 12 月 7 日历史原文归档于 KERNEL-INDEX.md (`archive/v1-final:theories/becoming/results/KERNEL-INDEX.md`) 与 KERNEL-2026-12-07.zh.md (`archive/v1-final:theories/becoming/history/KERNEL-2026-12-07.zh.md`)。*

> **什么经得起连续组合与尺度切换？摘要抹平差异时哪里会失明？警报必须多快到达才来得及转向？**

把两步过程接在一起，只要每步都不放大两个输入的间距，合起来同样不会放大——这条规律只需要 `≤` 的传递性（[`dpiScaleComp`](../formal/Dao/Core/Composition.lean#L76)）。在任意基范空间上，保正保单位的线性映射使基距离不增（[`baseSeminormDpi`](../formal/Dao/Analysis/Operational.lean#L450)）；在有限单形上基半范即 ℓ¹ 范数（[`simplexBaseSeminormEqL1`](../formal/Dao/Analysis/Operational.lean#L617)），而马尔可夫核下总变差（½ℓ¹）不增另有独立证明（[`tvDistDpi`](../formal/Dao/Analysis/Probability.lean#L339)）。换用宏观商空间时，只要微观步皆可投影且宏观步可从每个代表元提升，有限轨迹——连同可达性——就在双尺度上严格一致（[`projectionExactIff`](../formal/Dao/Core/Unfolding.lean#L242)）。

| 数学分层 | Lean 入口 / 包 | 公理配置 | 核心职能（现行总图见 [`formal/README.md`](../formal/README.md) §2–§3） |
|---|---|---|---|
| **关系素核**（`⊢₀`） | [`Dao.Core`](../formal/Dao/Core.lean) | **`0` 公理**（仅 `Init`；`Dao.Core.Meta` 工具层除外） | 模态闭包与 `Gfp`、耗散平衡、纤维分裂、`ParamIndep.notEntails`、对角化、有限计数 |
| **操作算核**（`⊢_op`） | [`Dao.Analysis`](../formal/Dao/Analysis.lean) | 标准 `3` 公理（`Mathlib`） | 基范收缩、单形（ℓ¹）实例、总变差 DPI、Hahn–Banach 序单位对偶、Willems 小增益、KL / Donsker–Varadhan、Dobrushin 收缩 |
| **构造法层**（`构`） | [`Dao.Analysis.Synthesis`](../formal/Dao/Analysis/Synthesis.lean) 加 [`Dao.Core.Persistence`](../formal/Dao/Core/Persistence.lean) 中的 `AG EF` 赛跑 | `AG EF` 赛跑 **`0` 公理**；其余标准 `3` 公理 | 横贯 `P1`–`P4` 的正交构策面：部分观测综合、无主 APS 均衡、`AG EF` 反射时钟、Ville 与 Wald–Chernoff 界 |
| **学习层与对齐层** | [`Dao.Learning`](../formal/Dao/Learning.lean)、[`Dao.Alignment`](../formal/Dao/Alignment.lean) | `RelationalGenesis`、`CoAlignment`、`BrakeReview`、`Refinement`、`GatedRuntime` **`0` 公理**；其余标准 `3` 公理 | 神经学习动力学失灵墙、日落刹车与 [`BrakeReview`](../formal/Dao/Alignment/BrakeReview.lean) 范围边界、运行时精化，按柱分列于 [`formal/README.md`](../formal/README.md) §3–§4 |

---

<a id="核是带着跨区域案例的诸定律"></a>
<a id="1-最小双核架构"></a>
## 1. 四组定理与构策方法

四柱只作**定理索引**，并不断言任何动力学都必然恰好分成这四个正交部分。对这一分组最强的支持是归档的零公理 [`RelationalNecessity.lean`](../history/pieces/alignment-and-governance/lean/unification-frontiers/UnificationFrontiers/RelationalNecessity.lean#L49-L81)（在其明示前提下*证得*）：在接口 `(step, obs, viable, stock, stance)` 上，*若*系统出现观测相同而存亡相反的分裂、严格亏损 `sup < dr`、不可逆的存续丧失、前缀相同而结局分岔的孪生轨迹，或不随立场变化的动力学，*则*相应结构随之成立；五个 `Type 0` 反模型见证（`C32`–`C36`）说明，去掉对应前提后各自构造的模型里该阻碍不再成立（注意 `C32` 与 `C35` 复用了同一个驻定常存量 `Bool` 模型 `faithfulObsDynamics`，因此这些见证说明的是单条前提对其对应定理不可省，而非五条前提彼此相互独立）。这既不是对一切动力学的完备性或正交性，且合与阻（`P3`）也不在这五条之内。现实系统是否满足某条前提，需要另行查验。

下面按问题查找定理。每条各有前提。给定过程、读数和守线后如何分析存续与盲区，见 [JointKernel](../formal/Dao/Core/JointKernel.lean)。加入操作后旧区分是否够用，见 [Continuation](../formal/Dao/Core/Continuation.lean)。形式主干的完整索引见 [formal](../formal/README.md)。

<a id="11-core-kernel-i--十原子-0-公理关系与组合基底becomingkernel"></a>
<a id="quotient-blindness"></a>
1. **柱一（`P1`）· 观与盲（`Dao.Core.Observation`、`Dao.Core.Boundaries`）：**
   凡摘要所合并的两个状态，经此摘要所作的任何判别都相同（[`mergedReadsAlike`](../formal/Dao/Core/Observation.lean#L211) 统一收束至 [`respectingReadsAlike`](../formal/Dao/Core/Observation.lean#L71)）；商转移函数性等价于步进保持商等价（[`quotRelFunctionalIff`](../formal/Dao/Core/Observation.lean#L376)），而给定 `q` 的截面，约化律 `Q → A → Q` 存在**当且仅当**一步转移保持 `q`-纤维一致（[`realizedQuotientExistsIff`](../formal/Dao/Core/Observation.lean#L385)）。只要存在关系不可分辨却性质相异的一对见证，即证伪一切封闭证书的“兼顾可靠与完备”（[`agreeRefutesClosedCert`](../formal/Dao/Core/Observation.lean#L258)）；而在存在权衡余地（`Room`）时，随所耦合者递增之序的每个最优解，都让每个未耦合条件处在任一可选结果所留的最低处（[`leastOfRoom`](../formal/Dao/Core/Observation.lean#L454)、[`optimumEndsBeyond`](../formal/Dao/Core/Observation.lean#L544)）。第二节的两道不可推边界都立在这套 `Closed` 几何上：`独 ⊭` 落在“评价参数纤维”上，经 [`Closed.notEntails`](../formal/Dao/Core/Observation.lean#L81) 与 [`paramIndepIffClosed`](../formal/Dao/Core/Boundaries.lean#L152)；`验 ⊭` 落在“时间前缀纤维”上，经 [`prefixFactoredClosed`](../formal/Dao/Core/Boundaries.lean#L59) 与 `agreeRefutesClosedCert`（[`prefixMonitorRefutesClosedCert`](../formal/Dao/Core/Boundaries.lean#L79)）。进一步，在 `M` 为预序且满足三条清晰前提时——选择不压低既得份额（`Raises`）、规则读数随份额与规则单调（`ReadsShare`）、更高规则仍偏好同一份额——一轮转移保持自重设规则的闭锁态 `Locked`（[`turnLocked`](../formal/Dao/Core/Observation.lean#L655)），一旦锁入，在任何读取节奏下都步步维持（[`lockedStays`](../formal/Dao/Core/Observation.lean#L670)）；而份额与规则若不读未耦合分量，其轨迹与该分量如何变化全然无关（[`unreadCourse`](../formal/Dao/Core/Observation.lean#L610)）。

<a id="dissipative-open"></a>
<a id="12-core-kernel-ii--操作基范空间与统一周期表operationalspace"></a>
2. **柱二（`P2`）· 存与耗（`Dao.Core.Persistence`、`Dao.Core.Composition`、`Dao.Analysis.Operational`、`Dao.Analysis.Probability`）：**
   $$\mathrm{Box}_R(P)(x) \equiv \forall y,\, R(x,y) \to P(y), \qquad \mathrm{Gfp}(F)(x) \equiv \exists K,\, K \subseteq F(K) \wedge K(x).$$
   一个谓词是守卫模态算子的后不动点，当且仅当它落在守卫之内且在 `R` 下封闭（[`postFixedGuardBoxOpIff`](../formal/Dao/Core/Persistence.lean#L135)）。Knaster–Tarski `Gfp` 不需假设有限状态，直接刻画守卫内最大安全域——每个轨迹可达状态都满足守卫（[`gfpStepViability`](../formal/Dao/Core/Persistence.lean#L174)），等价于存在含于守卫的不变证书（[`gfpStepViabilityIffCert`](../formal/Dao/Core/Persistence.lean#L185)）——由此刻画存续核（[`kernelIffGfp`](../formal/Dao/Core/Persistence.lean#L279)）；部分观测下的受控安全（[`winningBeliefIffSafePolicy`](../formal/Dao/Analysis/Synthesis.lean#L2154)，经 Mathlib 的 `OrderHom.gfp`，标准 `3` 公理）与之平行并加以精化；对偶最小不动点 `Lfp (Box R)` 直接确立全局不再现（[`lfpBoxNonrecurrent`](../formal/Dao/Core/Persistence.lean#L244)、[`lfpBoxClosureNonrecurrent`](../formal/Dao/Core/Persistence.lean#L258)），双载体上相关的两条运行逐步保持相关（[`runsRelated`](../formal/Dao/Core/Unfolding.lean#L360)）。在无需减法与负数的预序加法标度（`OrderedScale`）上，满足 `storage x' + outRate ≤ storage x + inRate` 的开放组件在 `inRate ≤ outRate` 且右消去（`RightCancellative`）时维持子水平不变（[`neutralPairInvariant`](../formal/Dao/Core/Persistence.lean#L592)）、在四项交换律（`Interchange`）下跨区间望远镜求和（[`DiscreteDissipative.stretchPairedLe`](../formal/Dao/Core/Persistence.lean#L823)，`Nat` 上为 [`natStretchBalance`](../formal/Dao/Core/Persistence.lean#L859)，配 [`OrderedScale.sumLe`](../formal/Dao/Core/Persistence.lean#L442)）、刻画有限预算耗竭——设 `zero` 为最小元（`zero ≤ x`），存量 `a` 满足 `¬ (m·ε ≤ a)` 时不可能无尽地每步跌落 `ε`（[`orderedScaleTimesLfp`](../formal/Dao/Core/Persistence.lean#L424)）——并仅在 `Nat` 上、于联合流入不超过联合流出时，在环路耦合的一对组件上保持不变量（[`cyclicPairDissipativeInvariant`](../formal/Dao/Core/Persistence.lean#L744)）。*（多方共取、整体净亏损时依赖门槛 `m` 的取用者必在 `T + n` 步内停止，即 `Flow.family_deficit_while_met_ends`，仅在 v1.0 前旧树中证明：`archive/v1-final`。）* 有向拟度量（`QuasiDist`）、非扩张收缩（`IsScaleDPI`）与松弛模拟 `VSimulation` 可以复合：增益非负的模拟串成一条（[`VSimulation.compAdd`](../formal/Dao/Core/Composition.lean#L304)）；另一方面，当增益吸收某半径（`hAbsorb`）且守卫在半径内可传（`hGuardTransfer`）时，`Gfp` 存续由抽象过程传到具体过程（[`VSimulation.absorbingRadiusTransfer`](../formal/Dao/Core/Composition.lean#L237)）；并行与嵌套封装的树归纳增益界 `SealTree.gain_le` 仅存于 v1.0 前旧树（`archive/v1-final`）。`Dao.Analysis.Operational` 证明保正保单位线性映射使基范距离不增（[`baseSeminormDpi`](../formal/Dao/Analysis/Operational.lean#L450)；在概率单形上即 ℓ¹），由此得到一个以基距离为存储的零供给成对耗散系统（[`dpiIsZeroSupplyDissipativity`](../formal/Dao/Analysis/Operational.lean#L1238)），并接通 KL / Donsker–Varadhan（[`klDivDpi`](../formal/Dao/Analysis/Probability.lean#L1142)、[`donskerVaradhanBound`](../formal/Dao/Analysis/Probability.lean#L778)）与 Willems 小增益（[`quadraticSmallGain`](../formal/Dao/Analysis/Operational.lean#L1076)）；而 `Dao.Core.Persistence` 中的转折死线结构（[`CutAt`](../formal/Dao/Core/Persistence.lean#L904)、[`NoReturnAt`](../formal/Dao/Core/Persistence.lean#L970)、[`reserveMarginViableIff`](../formal/Dao/Core/Persistence.lean#L936)、[`lateMarginBreach`](../formal/Dao/Core/Persistence.lean#L946)）全程 `[]` 公理刻画何时转向尚来得及。*（注：无死锁进展性由 [`AdmissibleAct`](../formal/Dao/Analysis/Synthesis.lean#L1917) 另行约束。）*

<a id="13-跨尺度的组合"></a>
3. **柱三（`P3`）· 合与阻（`Dao.Core.Composition`）：**
   四行反排序母定理 [`totalRefutesCrossedRelations`](../formal/Dao/Core/Composition.lean#L345) 证明：语境交叉时，任何全关系都无法在所有语境下一致保持存活（奠定 **`和而不流`** 之数学底；全序安全当且仅当各语境存活轮廓彼此嵌套，[`totalSafeIffNested`](../formal/Dao/Core/Composition.lean#L355)），并由 [`BoundedRankChain.stabilizesWithinSlack`](../formal/Dao/Core/Composition.lean#L449) 界定有界秩稳定步数。构造性鸽笼（[`stockUnheld`](../formal/Dao/Core/Composition.lean#L504)）、限燃料 Euclid/Bézout（[`bezoutEuclidGcd`](../formal/Dao/Core/Composition.lean#L837)）、`(2, 3)` 风车阻障与相位碰撞（[`noTwoThreeCollision`](../formal/Dao/Core/Composition.lean#L1096)、[`coprimePhaseHitsOverlapFrom`](../formal/Dao/Core/Composition.lean#L1154)）、环路闭合（[`hasPredecessorsIffReachedFromCycle`](../formal/Dao/Core/Composition.lean#L664)）、线性粘合阻障（[`contradictsNoGlobal`](../formal/Dao/Core/Composition.lean#L1421)）与并发/串行储备耗竭二分（[`concurrentDrainBreachesFloor`](../formal/Dao/Core/Composition.lean#L1571)），刻画局域皆安之组分何以在全局互相阻挫、甚至并发共毁。*（多观察者 No-Go `MultiObserverNoGo` 与跨尺度窗序提升 `CrossScaleUnification` 仅存于 v1.0 前旧树：`archive/v1-final`。）*

4. **柱四（`P4`）· 展与开（`Dao.Core.Openness`）：**
   Lawvere（笛卡尔）对角化（[`gapUnsaid`](../formal/Dao/Core/Openness.lean#L60)）证明：只要 `f` 在 `same` 意义下无不动点（`Moves same f`），任一内部读数族 `ψ` 都说不出自己的对角之缝；[`claimsIncomplete`](../formal/Dao/Core/Openness.lean#L86) 是其 `Prop` 实例，那里 `Moves Iff Not` 自动成立。在同一 `Moves` 前提下，其构造性展开序列（[`Unfolds`](../formal/Dao/Core/Openness.lean#L122)）逐级补入该级之缝，且永不回到更早一级的表达范围（[`Unfolds.neverReturns`](../formal/Dao/Core/Openness.lean#L156)）。对三值 `OPEN_LOCUS` 判定（[`openLocusNotSilentUpgrade`](../formal/Dao/Core/Openness.lean#L242)）：若 `Agree` 把一个开放态与一个违反 `Safe` 的反例态合并，则任何 `allow` 集在 `Agree` 下封闭的可靠升级规则都不能把它升为 `allow`；可靠升级须有一个把这两态分开的严格更细关系。*解读：*有限词表与静态地图须对外部残差与尺度/维度提升保持敞开。

5. **正交构策面（`Dao.Analysis.Synthesis`，连同 `Dao.Core.Persistence` 与 `Dao.Analysis.Dynamics` — 横贯 `P1`–`P4` 的七支柱构造性综合）：**
   构策面不是并列于四柱之外的独立规律，而是把四柱边界转化为可执行策略的工具总纲：（1）部分观测信念综合（[`winningBeliefIffSafePolicy`](../formal/Dao/Analysis/Synthesis.lean#L2154)，含 `AdmissibleAct`）；（2）无执宰 APS 自生成均衡（[`memSelfGenIffPpe`](../formal/Dao/Analysis/Synthesis.lean#L1875)）；（3）零公理 `AG EF` 反射时钟切换（[`monitorPlantEarlySavesVsBlindCollapse`](../formal/Dao/Core/Persistence.lean#L1290)）；（4）Ville 随时上鞅界（[`anytimeVilleInequality`](../formal/Dao/Analysis/Synthesis.lean#L321)）；（5）Donsker–Varadhan 指数越障界（[`crossingLeExpOfDv`](../formal/Dao/Analysis/Synthesis.lean#L527)）；（6）Wald–Chernoff 主动探针下界（[`waldChernoffLowerBound`](../formal/Dao/Analysis/Synthesis.lean#L1267)）；（7）收缩跟踪球存续，含非平稳 SGD 漂移跟踪稳定界（[`rmsTrackingBallInvariant`](../formal/Dao/Analysis/Dynamics.lean#L1218)）。*（Hoeffding–Azuma 尾界仅存于 v1.0 前旧树；SGD 方面，main 上只保留漂移跟踪稳定界，遗忘-窗口权衡仅存于 v1.0 前旧树：`archive/v1-final`。）*

---

## 2. 两道已证不可推边界（`⊭`）

<a id="param-indep-not-entails"></a>
在数学证明上，以下两界都立在 **柱一 `P1` 的 `Closed` 几何** 上：`独 ⊭` 经 [`Closed.notEntails`](../formal/Dao/Core/Observation.lean#L81) 与 [`paramIndepIffClosed`](../formal/Dao/Core/Boundaries.lean#L152) 落在评价参数纤维上，`验 ⊭` 经 [`prefixFactoredClosed`](../formal/Dao/Core/Boundaries.lean#L59) 与 `agreeRefutesClosedCert`（[`prefixMonitorRefutesClosedCert`](../formal/Dao/Core/Boundaries.lean#L79)）落在时间前缀纤维上；而在认识论与伦理护栏上，二者居全仓最高置顶位置：

1. **有限记录的适用范围（验 ⊭）**　给定容许的轨迹类，若有两条轨迹前缀相同而安全性相反，任何不误报的前缀警报都会放过其中的坏轨。若没有这种分裂，且安全性对双重否定稳定，则存在精确的命题判据。见 [FiniteLog.exactRange](../formal/Dao/Core/FiniteLog.lean#L143)。现实是否满足这些条件，需要另行查验。
2. **律义之界（`独 ⊭`，[`ParamIndep.cannotEntail`](../formal/Dao/Core/Boundaries.lean#L197)）：** 不随评价参数变化的动力学律，只要在某处成立且存在使目标失败的反参数，就永不蕴涵该目标；若真蕴涵，该律便处处不成立（[`ParamIndep.notEntails`](../formal/Dao/Core/Boundaries.lean#L174)）。规范立向（**生生**，[`THEWAY.md`](../THEWAY.md)）与动力学公开并列、硬锁零 `lean_anchors`。

---

## 3. 四条直击人心的反例与真实失败墙

1. **只看报表分不出死活（两湖渔场，[`twoLakeFishery`](../formal/Dao/Core/Witnesses.lean#L134)）：** 在 `source + store = 3` 的定总额渔场上，只计 `store` 的代理最优化把无人监测的 `source` 抽到所需水平 2 之下；而当读者不知总额（全体配置 `FisheryPlace → Nat`）时，`fisheryKept = (2,1)` 与 `fisheryBad = (0,1)` 同 `store` 而一存一亡，故此处任何只读 `store` 的封闭证书都不可能精确——若总额固定为 3，`store ≤ 1` 恰与存续等价，报表本身即可判死活。60 吨叙事版（渔获报表相同，乙湖贻贝床在 `< 70` 吨处死去）由 v1.0 前命令行工具实跑（`archive/v1-final:tools/daoli.py`）。
2. **份额过阈后的捕获闭锁（[`ungatedRebound`](../formal/Dao/Core/Witnesses.lean#L202)）：** 取份额阈值 3（`CutAt (· < 3) 3`），从 `(1, false)` 出发的轨迹起初未锁，且在从不读取的节奏下永远低于 `3`；从 `(3, true)` 出发则规则已 `Locked`，在任何读取节奏下此后每一步都保持闭锁、份额 `≥ 3`。*（证明 `DrawGate` 门控前提严格紧致的旧流量回弹见证 `WhatLasts.renewed_without_gating` 仅存于 v1.0 前旧树：`archive/v1-final`。）*
3. **双钟赛跑 6 单位见证（[`sixUnitSeamLoopPlant`](../formal/Dao/Core/Witnesses.lean#L257)）：** 在初值 6、每步耗 2、底线 1 的系统上，读储备监视器第 1 步证伪并切换、此后永远安全，所有仅观表象的可靠监视器直到第 3 步都只能判“未定”、来不及切换，并在第 3 步归零崩塌。
4. **真实神经网络与开源权重 LLM 失灵边界（`WE1-PNG` & `EX2–EX9`）：** `WE1-PNG` 中护轨组防住了捕获（`0/30` 对 `30/30` 崩塌）。`EX2` 中自奖 LoRA 组把留出集的据实率从 `0.4583` 拉到 `0.0833`，`AirGapCut` 组与 Ville 回滚组得分 `1.0`；这些测量照旧保留，但我们**撤回**“`AirGapCut` + Ville 能防住自奖捕获”这一普遍说法。审查[生成脚本](../empirical/llm/real-llm-gpu-battery/ex2_self_rewarding_capture.py)发现三处混杂：据实答案总在选项 1，只按位置作答也能得 `1.0`；留出题沿用训练题的主题；回滚组在回滚时还对哨兵题的标准答案多做一步纠正梯度，侦测与纠正混在一起。这一说法须待去混杂的 v2 再判。另一方面， `10` 步动作滞后和 `96%` 探针混叠各自 `30/30` 击穿护轨，且 `EX3`/`EX5` 实测撞上**非线性语义墙**（`EX5` 线性 gap 0.1292 无法隔离权重级 sandbagging）。全部败绩留存于 [`TESTS.zh.md`](../empirical/TESTS.zh.md)。

---

## 4. 走向可运行护轨与完整索引

- **可执行介质、刹车边界审验与中文语义接口**：现行可自证的《文》语言与零导入 WASM 微核见 [`wen/`](../wen/web/README.md)；零依赖日常敞镜、双 WASM 非复述《文4》桥接、声明核查与智能体动作护栏见 [`mirror/`](../mirror/README.md)。在 `Dao.Alignment` 内，[`CoAlignment.lean`](../formal/Dao/Alignment/CoAlignment.lean#L602) 证成带日落期的紧急刹车到期恢复，而零公理 [`BrakeReview.lean`](../formal/Dao/Alignment/BrakeReview.lean#L225) 机检界定了该模型的确切范围（正门槛下启用刹车后 `.quorumRevoke` 永不可达，仅靠 `.tick` 到期解除，且 `OpenFuture` 可能性与无限重复 `.invokeBrake` 并存）。v1.0 前的 `tools/daoli.py` 与 ALIGNMENT-FOUNDATION.zh.md 仍归档于 `archive/v1-final`（`archive/v1-final:tools/daoli.py`、`archive/v1-final:theories/becoming/ALIGNMENT-FOUNDATION.zh.md`）。
- **形式核检验**：每次改动跑 `python3 -B formal/scripts/check_architecture.py` 与所改模块的 `cd formal && ./lakew build Dao.<Rank>.<Module>`；大阶段末再跑 `cd formal/core-isolated && lake build`（含 `BrakeReview` 的零公理核）与全量 `cd formal && ./lakew build && ./lakew test`（[`formal/README.md`](../formal/README.md) §1）。
- **完整索引与历史归档（洁净 8 入口根目录，新增只读 `history/`）**：
  - 现行四层分层图（`formal/Dao/` 共 `84` 份 `.lean`）与按柱定理总图：**[`formal/README.md`](../formal/README.md)** · 全景八行地图与对齐核验账本：**[`docs/README.md`](README.md)** · **[`docs/LOOP.md`](LOOP.md)**
  - **已解包可直接查阅的切仓前 Lean 库与原章（`history/pieces/`）**：精选只读组件（`Becoming/Kernel`、`OperationalSpace`、`DaoliUCIC`、`KRWComposition`、`ConstructiveSynthesis`、`AlignmentDeepFrontiers`、`StatisticalLearningBounds`、`UmegakiDPI`、`PowersTypeIIIFactors`、`PalatiniVariation`、`FreeEnergy`，以及《生成论》诸章与 `LINEAGE.md`）已直接落盘于 **[`history/pieces/`](../history/pieces/MANIFEST.json)**（导览见 **[`history/README.md`](../history/README.md)**；严禁 `formal/` 直接导入）。
  - 其余切仓前总目与深层原始归档（详见 **[`history/RAW-ARCHIVE.md`](../history/RAW-ARCHIVE.md)**）：**LIVING-LENSES.zh.md (`archive/v1-final:theories/becoming/LIVING-LENSES.zh.md`)**、**KERNEL-INDEX.md (`archive/v1-final:theories/becoming/results/KERNEL-INDEX.md`)**、**RESULTS.md (`archive/v1-final:RESULTS.md`)**、**THEORY-GRAPH.zh.md (`archive/v1-final:theories/becoming/results/THEORY-GRAPH.zh.md`)** 与 2026 年 12 月 7 日全文归档 **KERNEL-2026-12-07.zh.md (`archive/v1-final:theories/becoming/history/KERNEL-2026-12-07.zh.md`)**。
