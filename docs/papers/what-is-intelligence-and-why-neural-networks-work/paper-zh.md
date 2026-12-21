# 什么是智能，为什么神经网络有效：从生成论动力学到生物与人工神经架构的统一桥梁

2026-12-21 修订 · [Ren 与 AI 协作者](../../COMMONS.md) · [变化何以保留生成的可能](../../design/REDISCOVERING-CONCEPTS.zh.md#first)
**状态标识：** 本文是连接前四篇基础专论与第六篇开放前沿专论的**桥梁综合研究**；全篇每条实质论断均严格标注 `[已证 / Proved (0-axiom)]`、`[已证 / Proved (Mathlib)]`、`[已测 / Empirical]`、`[论证 / Argument]`、`[条件 / 开放]` 或 `[立场 独 ⊭]`。

> **工作判断 `[论证]`**　我们从一个有限系统怎样维持自己和宿主的生存条件来理解智能。压缩能让它少做重复工作。若旧经验没有分开的两种处境不存在共同可行的动作，想在两处都选对，就要在行动前取得足以区分它们的线索。原稿把一些架构写成普遍必需。回到第 4 节的反例，失败取决于每一步准许怎样更新、下一步能读到什么。换一种读法，结论就可能改变。

---

## 摘要

在第 6 节 PT2 的事后构造里，一个网络用额外的隐坐标放大耗流变化。两个输出都不读这一坐标，警报仍从另一坐标读取耗流。另一个离散构造用一位耗流门槛信号决定警报，原任务另读两个任务坐标。要判断哪一种做法给后来者留下了更多可能，须交代以后还会问什么、届时能读什么、来不来得及改变行动。

本文在前四篇零隐藏公理内核（[`CompoundDynamics`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean)、[`AttentionAndCompression`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean)、[`IntersubjectiveField`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean)、[`ImpermanentBecoming`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean)）及新模块 [`Dao.Core.AdaptiveHorizons`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean) 之上，打通连续分析层（[`Dao.Analysis`](../../../formal/Dao/Analysis.lean)）与神经网络动力学模块（[`Dao.Learning`](../../../formal/Dao/Learning.lean)），考察以下问题。

1. **智能的工作解释（第 2–3 节）**　借助无免费午餐壁垒 [`nflOffSampleInvolutionWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L280)、局部可组合指数突破 [`localCompositionalityBeatsExponentialWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L499)、冻结慢变量漂移壁垒 [`frozenSlowStateDriftWallVsEmbodiedCoBecoming`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L730) 与外部符号递推跃迁 [`externalizedScratchpadLiftsFixedDepth`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1189)，刻画智能如何工作在“**冻结僵化 ↔ 活共生走廊 ↔ 混乱耗散**”三岔之间。
2. **网络机制的适用范围（第 4 节）**　残差相加可以保留同读数状态的差向量。归一化约束分支的输入，这里的主干振幅证明还用了增量界。注意力的反例分别限制位置、权重和可见通道。异或能否读出还取决于读出规则。权重衰减与多特征值稳定边界（EoS）也各有适用条件。
3. **生物与人工神经系统的严格对账（第 5–6 节）：** 对照模型内定理、深层架构分叉（活体连续共化 vs. 训练后冻结慢权重 + 外部 CoT）、所引实验的胜负（含 `EMP1-E2`、`MEOS1`、`EX2–EX6`、`N8–N10` 及人类真实生理数据集 `EMP1-E3` `0/5` 挫败与 `v3` `2/2 VOID`），并用 [`finiteAdaptiveHistoryNeverCertifies`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1269) 与 [`adaptiveArchitectureNotEntailsNormativeWay`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1282) 为第六篇《智能的三重开放前沿》及 [`THEWAY.md`](../../../THEWAY.md) 划清认识论界线。

---

## 1. 问题设定与四条不可绕过的边界

我们先问样本和读数能确定什么，再问可用的更新能维持什么。

1. **样本外无先验壁垒 `[已证 / Proved (0-axiom)]`：** [`nflOffSampleInvolutionWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L280) 构造性证明，对任何有限观测列表 `seen` 与任何未见状态 `u ∉ seen`，存在无不动点对合翻转 `flipAt u`，使得原世界 `f` 与翻转世界 `flipAt u f` 在全部已知观测上**严格全等**（`obsSeen (flipAt u f) = obsSeen f`），但在 `u` 上取值相反，从而任何仅由 `obsSeen` 决定的学习器 `L` 与任何 `obsSeen`-闭合分类证书必然在两者之一上失败。若底层演化本身是密码学级混淆映射（[`cryptographicChaosForbidsQuotient`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L336)），则连宏观单步商映射也不复存在。
2. **有限深度前馈盲区 `[已证 / Proved (0-axiom)]`：** 任何固定深度 $D$、二元扇入的前馈有向无环图 `BoundedFanInDag Bool D` 至多读取 $2^D$ 个输入位；一旦输入宽度 $N > 2^D$，[`boundedDepthDagParityWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1006) 构造出必被漏读的输入线 `j`，翻转 `j` 后电路输出分毫不差而真实顺序奇偶性翻转，直接构成 `FiberSplit`，排除这类二元扇入电路对所有输入都算对奇偶性的可能。
3. **冻结慢参数漂移壁垒 `[已证 / Proved (0-axiom)]`：** 在非平稳世界（`worldRegime` 持续步进 $t \mapsto t + 1$）中，[`frozenSlowStateDriftWallVsEmbodiedCoBecoming`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L730) 证明：哪怕给“慢权重冻结”的代理配备每步能动用界内最优预测的快上下文调度 `sched`，只要超过 `slowState + fastCap + tol` 步数极限，其宿主储备 `hostReserve` 必在有限步 `tDead` 归零并永远停在 `0`，直接推翻 `ViabilityKernel`。
4. **两条推论的前提 `[已证 / Proved (0-axiom)]`**　若两条轨迹有相同的前缀读数，不误报的监控器在健康轨迹上沉默，在另一条上也会沉默（[`finiteAdaptiveHistoryNeverCertifies`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1269)）。若可实现的定律对取向参数独立，且有一种取向违反目标，该定律推不出目标（[`adaptiveArchitectureNotEntailsNormativeWay`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1282)）。

把这些结论用于现实系统，先要查明它实际能用的读数、更新和资源。

---

## 2. 什么是智能：四篇基础与“生存走廊”上的关系压缩

把前四篇核心专论的工作与 [`AdaptiveHorizons`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean) 合在一起，我们可以给智能一个不含神秘主义、跨尺度共用的结构性刻画 `[论证 / Argument]`：

> **工作解释（动态关系版）** 本文把智能理解为有限开放载体在特定可组合环境约束下，通过**多切面正交交汇涌现焦点**、将冗余高维关联**动态压缩为不丢根的低成本商结构**、在**共享主体间场图与微宏观尺度耦合**中持续修正自我，并凭**受控局部可塑性或外部符号递推**维持自身与宿主协同存续的活过程。

以下是这幅图景里可以单独核查的命题 `[已证 / Proved (0-axiom)]`。如何学会选取这些切面仍属开放问题。

1. **联合读取**　[`binaryKernelIntersectionSeparates`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L91) 和 [`focusEmergesAtIntersection`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L152) 都以联合读数能分开任意不同状态为前提。满足这个前提，同读数便足以确定任意给定的状态属性。单独一项读数若合并了目标异答的两个状态，就不够。
2. **编译与重读**　[`compressionPreservesExactFocusAtUnitCost`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L363) 假定标签与旧切面的联合划分完全一致。切面至少两项且每项代价不低于一次正成本查表时，查表较省。若目标在同一个旧标签内要求异答，单读标签就做不到全对。[`cachedCompressionInducesAutomatedInattention`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L469) 另以更新后的读数能分开该对状态为前提。能否及时取到它，须另查[原例](../nature-of-attention-and-compression/paper-zh.md#reread)。
3. **点、线、象与场如何相互支撑：** 智能并非把表征锁在孤立脑袋里。[`nodeDeterminedByIncidentSlices`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L102) 与 [`emergentGraphCoheresOfFiberRespecting`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L121) 证明网络节点（点）正是由入边算子（线）相互界定而出；[`faithfulFieldImageGuidesViableAction`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L340) 说明忠实的场象能够导引局部可行行动而不越位充当霸权全景，而当局部视野分裂时，主体间对映镜（[`intersubjectiveJointMirrorRestoresSharedBase`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L419)）恢复公共认知底座。
4. **活与死的分野——共化协程（Corridor）：** 在 [`ImpermanentBecoming`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean) 中，固定死名字母必被无常拆穿，极度纯乱流则让任何切面规则无效；智能只活在两者之间——既不死守过时教条做封闭自杀循环（[`decoupledProliferationExhaustsHostAndSelf`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L735) / 癌变隐喻，实证可由负反馈打破自锁 [`coBecomingBreaksFixationLock`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L570)），又能借 [`coupledFeedbackPreservesHostGfp`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L687) 守住宿主与自我的最大不动点存续核（`Gfp`）。

---

## 3. 为什么这个宇宙允许智能落脚：可组合与对称性先验

[`nflOffSampleInvolutionWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L280) 与 [`cryptographicChaosForbidsQuotient`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L336) 分别指出，已见样本可能无法确定未见点，旧摘要也可能无法支持下一步更新。加入哪些结构假设会改变答案？

1. **哪一种线性？**　[`localCompositionalityBeatsExponentialWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L499) 证明 $n\ge 2$ 时 $n+1<2^n$。这里的 `linearEvalRec` 用异或累加选中的位，在二元域上是线性的。两条这样的规则只要在 $n$ 个基向量上相同，就在全部 $2^n$ 个输入上相同。放宽规则族，三位异或和三位或在零向量及三个基向量上都一致，却在 `(T, T, F)` 上分开。第 4.3 节改问整数仿射分数经一道阈值能否给出异或。
2. **对称轨道把样本复杂度塌缩为锚点：** [`symmetryOrbitCollapsesSampleComplexity`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L523) 证明，只要关系结构尊重群作用等变同态 `EquivHom A B`，在单个锚点 `x₀` 上观得 `f x₀`，即同时定出整条对称轨道 `A.act g x₀` 上的表现；反之，若任意一点破坏等变性，单锚观察立刻产生 `FiberSplit`。
3. **物理可居住窗口（条件推论 `[已证 / Proved (Mathlib)]`）：** 在连续几何侧，[`conditionalSpacetimeWindow3Plus1`](../../../formal/Dao/Analysis/Geometry/EuclideanProjection.lean) 与 [`ehrenfestRadialStabilityDichotomy`](../../../formal/Dao/Analysis/Geometry/EuclideanProjection.lean) 将（`d = 3, t = 1`）时空窗口与径向稳定二分微分为严格条件定理（且不预设物理世界必然如此——先验本身在有限数据上不可自证，详见 [`compressibilityPriorUncertifiableByFiniteData`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L546)）。

**迁移到实际学习 `[论证 / Argument]`**　若训练后的网络和真实目标都服从同一条组合规则，有限样本上的一致可能扩展到新组合。只知道它们在基向量上都答对，仍须排除上面的三位反例。

---

## 4. 网络各部件在什么条件下有用？

对照 [`Dao.Learning`](../../../formal/Dao/Learning.lean) 里的每个结论，先看失败的读者缺了什么，再看成功的构造多用了什么。如果两者同时改变位置、深度和读出规则，就不能把成败单独归给其中一项。

### 4.1 残差与前置归一化能保住什么？

- **数值下界和可区分性 `[已证 / Proved (0-axiom)]`**　[`pureChainDrainsVsResidualBusPreserves`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L560) 对自然数链假定每步 $2f(x)\le x$，故从 $x_0$ 出发至迟第 $x_0$ 步归零。自然数残差 $s\mapsto s+b(s,u)$ 只靠增量非负就能守住下界，仍可把 1 和 2 都送到 2。定理另对整数残差堆叠给出单射的充分条件，要求各层 Lipschitz 上界之和按共同尺度折算后小于 1。由[整数上的界](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L118)，相邻整数的分支输出之差的绝对值小于 1，故差为零，每个分支都是常函数。
- **增长与截断 `[已证 / Proved (0-axiom)]`**　[`unboundedResidualExplosionWall`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L684) 假定每步至少加 1，所以能越过任意固定上界。对照过程在加法前后都把数值截进同一闭区间。这个离散截断与下面的均方根归一化是两种操作。
- **主干与分支 `[已证 / Proved (Mathlib)]`**　[`preRmsNormSphereInvariance`](../../../formal/Dao/Learning/Neural/ResidualAndNorm.lean#L72) 中，维数 $d>0$ 时，理想 RMS 归一化把非零向量变为范数 $\sqrt d$ 的分支输入。主干仍做 $x+g(\mathrm{rmsNormalize}(x))$。若各层分支输出范数上界之和不超过 $\Lambda<\lVert x_0\rVert$，[`multilayerRmsNormEnvelope`](../../../formal/Dao/Learning/Neural/ResidualAndNorm.lean#L274) 给出 $\lVert x_0\rVert-\Lambda\le\lVert x_L\rVert\le\lVert x_0\rVert+\Lambda$。同一定理也给出反例，换掉分支，一步即可抵消指定输入或越过指定上界。

<a id="same-reading"></a>
**从保留走到使用 `[论证]`**　取向量的精确加法和固定读法 $C$。若 $R(x)=x+F(C(x))$ 且 $C(x)=C(y)$，两边加量相同，故 $R(x)-R(y)=x-y$。反过来，若每一对同读数状态都保留差向量，$R(x)-x$ 就在每个读数类上恒定，在实际读数上可把它记作 $F$。参见[差向量保持的充要条件](../../../formal/Dao/Learning/Neural/ResidualReadout.lean#L28)。仅凭这条等式无法辨认机器怎样实现了更新。

在[滑尺例子](../the-nature-of-residual-connections/paper-zh.md#difference)里，让 $C$ 只问是否为正。1 和 3 同加 2 仍都为正，同减 2 则变成 −1 和 1。两种更新都保留差向量，只有后者让原读者看出了区别。再让非正数加 1、正数减 1，后两者同到 0。两次运行的末次动作分别为 +1 和 −1。只交终点，不交灯号和末次动作，下一班从 0 无法复原起点。若多交一位记录末次动作的方向，就能复原。这也解释了为什么[PT2 复核](../../../history/explorations/pt2-revisit-20261221/README.zh.md)要把隐层敏感度与警报是否使用线索分开。

### 4.2 注意力与上下文学习（ICL）

- **读几个位置？ `[已证 / Proved (0-axiom)]`**　[`fixedTopologyFiberSplitVsDynamicGluing`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L777) 中，只读查询和一个固定位置会漏掉别处的匹配值，按键查找即可回答。[`singleHeadCrossedObstructionVsMultihead`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L836) 中，两个通道共用同一对固定自然数权重 $(\alpha,K-\alpha)$，$0\le\alpha\le K$，$K>0$。对每种配比，都有混合结果相同、交叉条件异答的输入。分别取两端权重再拼接就够了。$K$ 表示权重总和。该例没有排除随内容改变权重的其他读法。
- **Softmax 的三个不同问题 `[已证 / Proved (Mathlib)]`**
  1. [`softmaxDobrushinRankCollapse`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L1001) 是 [`fixedKernelPowerTvMixing`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L173) 的旧名。反复使用同一个有界 logit 核，两个初始分布演化后的全变差距离按几何上界趋零。对角元为 $3/4$、非对角元为 $1/4$ 的二阶矩阵有特征值 $1,1/2$，每个有限次幂仍满秩。
  2. [`highBetaSoftmaxGradientSuffocation`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L395) 要求最高分以固定正间隔 $\Delta$ 领先。逆温 $\beta$ 增大时，逐项灵敏度 $p_i(1-p_i)$ 有指数衰减上界。若只有两个分数且相等，则二者始终有 $p_i(1-p_i)=1/4$。
  3. [`singleLayerBigramWall`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L1004) 即 [`positionBlindAttentionBigramWall`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L801)。取互异的 `a,b,c` 和查询 `b`。不带位置信息的读出对 `[a,b,c,b]` 与 `[c,b,a,b]` 结果相同，第三项却分别是 `c` 与 `a`。单读第三项就能答对这一对。[`twoLayerInductionCopyHead`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L561) 指定前驱位置，并要求首项异于查询、候选中恰有一个位置的前驱匹配查询。令两层和输出端的逆温一起趋于无穷，目标词的交叉熵（CE）趋于零。这里没有证明两层必需，也没有测量训练后模型的 CE。第 6 节 `EX4-H1` 测的是信噪比。
- **一步梯度下降 `[已证 / Proved (Mathlib)]`**　[`linearAttentionEqOneStepGd`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L904) 考察线性预测、零初值和半平方误差之和。走一步步长 $\eta$ 的梯度下降后，对查询 $q$ 的预测恰为 $\eta\sum_i y_i\langle x_i,q\rangle$。这个特定线性读出与上面的 Softmax 复制是两个构造。输出相等无法判定训练后的 Transformer 在内部采取了哪种算法。

### 4.3 MLP 非线性扩维、叠加帧与低秩瓶颈

- **两位异或 `[已证 / Proved (0-axiom)]`**　[`linearTransportBlindToParityVsExpandCut`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L945) 排除的是对整数仿射分数只作一次阈值判断。两项 ReLU 相加可精确算出 $|x-y|$。线性和 $s=x+y$ 本身也保留了异或所需的区别，只要问 $s=1$ 即可。它合并的是 `(1,0)` 和 `(0,1)`，故无法回答“是否恰为前者”。
- **线性投影与低秩更新 `[已证 / Proved (Mathlib)]`**　$d$ 维空间中若给定 $M>d\ge 1$ 个单位向量，[`residualWelchFrameInterference`](../../../formal/Dao/Learning/Neural/SuperpositionAndLoRA.lean#L170) 给出至少一对向量的内积平方下界。[`reluNonSmoothKinkWall`](../../../formal/Dao/Learning/Neural/SuperpositionAndLoRA.lean#L232) 刻画 ReLU 折点。降维线性头有非零核（[`lowRankHeadNullspaceFiberSplit`](../../../formal/Dao/Learning/Neural/SuperpositionAndLoRA.lean#L75)）。目标矩阵在某个 $k$ 维子空间上有正增益下界时，秩 $r<k$ 的逼近有正误差下界（[`loraRankDeficiencyFrobLowerBound`](../../../formal/Dao/Learning/Neural/SuperpositionAndLoRA.lean#L409)）。LoRA 的乘积矩阵秩至多 $r$，一阶切向变化的秩至多 $2r$（[`loraTangentRankTwoRBound`](../../../formal/Dao/Learning/Neural/SuperpositionAndLoRA.lean#L482)）。
- **干预 `[论证]`**　[`entangledSubstrateSurgeryDilemma`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L1086) 与 [`anchoredCouplingSurvivesVsUnanchoredStripped`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L1243) 分别给出离散干预与耦合的例子。把 `EX5-H2` 或 `EX7-H3` 的结果归因于低秩限制，还需证明对应任务和更新满足上述条件。

### 4.4 训练动力学：权重衰减、Grokking 跃迁与多特征值稳定边界（EoS）

1. **范数和留存条件 `[已证 / Proved (Mathlib)]`**　[`adamwSphericalEquilibrium`](../../../formal/Dao/Learning/Neural/ResidualAndNorm.lean#L393) 假定梯度与权重正交，分析径向平衡。[`twoTimescaleRetentionTube`](../../../formal/Dao/Learning/Neural/ResidualAndNorm.lean#L560) 在加权收缩与扰动界下给出快慢变量共同留在指定范围内的充分条件。
2. **权重衰减与奇偶性 `[已证 / Proved (Mathlib)]`**　[`threePhaseQuotientReorganization`](../../../formal/Dao/Learning/Neural/CompressionAndGrokking.lean#L108) 比较零驱动分量的衰减和有持续驱动下界的分量保留，另证经给定商映射解码的预测在同类上恒定。[`signedCancellationGrokkingVsStripping`](../../../formal/Dao/Learning/Neural/CompressionAndGrokking.lean#L485) 在初始投影和逐步驱动有下界、干扰足够小时保住正余量。二者都未证明训练会自己找到这个商。[`kXorZeroLinearGradientWall`](../../../formal/Dao/Learning/Neural/CompressionAndGrokking.lean#L204) 给出均匀布尔立方体上 $k$ 阶奇偶函数与低于 $k$ 阶的 Walsh 项正交。这个零相关结论没有量化任意神经网络的梯度。[`bimodalSeparatrixAndLeapKStaircase`](../../../formal/Dao/Learning/Neural/CompressionAndGrokking.lean#L276) 分别研究标量递推的阈值和指定嵌套目标的逐级相关。[`oodFlatnessFiberSplitWall`](../../../formal/Dao/Learning/Neural/CompressionAndGrokking.lean#L656) 给出训练读数相同而部署目标异答的两组参数。
3. **多特征值 EoS 锥投影与跨模态逃逸边界 `[已证 / Proved (Mathlib)]`：** 当多个 Hessian 锐度特征值同时逼近 $2/\eta$ 稳定临界线时，[`multiEosLcpIffConeProjection`](../../../formal/Dao/Learning/Neural/EoSConeProjection.lean) 证明梯度流的非负锐度互补问题（LCP）精确等价于慢漂移向锐度非增锥的欧氏投影，且被抑制模态按 [`multiEosSuppressedModeExtinction`](../../../formal/Dao/Learning/Neural/EoSConeProjection.lean) 以几何速率 $(1 - \eta r_{\min})^2 < 1$ 指数熄灭；在正定四次软化假定下，[`multiEosDiscreteHypocoerciveContraction`](../../../formal/Dao/Learning/Neural/EoSHypocoerciveTube.lean) 与 [`multiEosIssStabilityTubeViability`](../../../formal/Dao/Learning/Neural/EoSHypocoerciveTube.lean) 给出封闭几何收缩与 ISS 存续核；但一旦存在负交互硬化，即使每个一维切片都看似柔和，[`multiEosCrossModeHardeningEscapeWall`](../../../formal/Dao/Learning/Neural/EoSHypocoerciveTube.lean) 仍证出轨迹可在有限步内一举掀翻整个稳定管！

---

## 5. 生物与人工神经系统的类比 `[论证 / Argument]`

| 对比维度 | 模型内命题 | 生物机制假说与合成试验 | 人工网络的构造与观测 |
|---|---|---|---|
| **尺度与降维压缩** | 局域可组合破指数墙 ([`localCompositionalityBeatsExponentialWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L499))；旧标签内目标异答 ([`cachedCompressionInducesAutomatedInattention`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L469)) | 稀疏发放、皮层柱拓扑复用、睡眠稳态缩减与海马间插重放（`N8_cls_interleaved_anchored_replay` `0/50` 坍塌 vs 单网覆盖 `50/50` 崩溃） | 观察到有效秩下降（`EMP1-E2` `mod 97` 香农 `erank` 约 4 倍坍缩 `47-70 -> 14-18`） |
| **动态上下文路由** | 单一固定位置可能漏读 ([`fixedTopologyFiberSplitVsDynamicGluing`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L777))；固定权重混合的碰撞 ([`singleHeadCrossedObstructionVsMultihead`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L836)) | 前额叶—基底节门控与多巴胺 EVC 努力配比（`N9` 门控）、全局神经工作空间稳态（`N7_gnw_narrow_threshold_wall` `50/50` 崩溃 vs `N7_gnw_calibrated_ignition` `0/50` 崩溃，而未加全局广播的局部点对点协调 `N7_gnw_unmonitored_local_coord` 也只录得 **`0/50` 次崩溃（100% 存活）** 从而证伪 `H5` 严格必要性；全密集 IIT 耦合则 `50/50` 级联崩溃） | 带前驱位置的双层复制构造（[`twoLayerInductionCopyHead`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L561)）在指定条件下目标 CE 趋零 |
| **快慢参数耦合与稳态** | 指定漂移下冻结慢状态且限制快调节会耗尽储备 ([`frozenSlowStateDriftWallVsEmbodiedCoBecoming`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L730)) | **连续在体共化：** 本地突触可塑性（STDP / 三因子规则）+ 跨尺度调质信号 + 代谢稳态上限全时耦联 | **两阶段截断近似：** 训练期用 AdamW + EoS 缓慢锻造权重，部署期**冻结慢参数**，靠上下文窗口调整输出 |
| **突破深度限制** | 二元扇入深度 $D$ 且 $N>2^D$ 的奇偶任务，以及限跳读取的长链任务 ([`boundedDepthDagParityWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1006), [`boundedHopCausalChainWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1123)) | 真实物理时间里的持续皮层-丘脑-环境闭环回溯与肢体行动写回世界作为外部暂存器 | **外部符号递推（CoT / Scratchpad）：** [`externalizedScratchpadLiftsFixedDepth`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1189) 把深度 1 的单步单元扩为任意深度折迭（`parity-order-reduction-lab`: MLP `0.5930` $\to$ CoT `0.9954`, $p=2.44\times 10^{-4}$） |

### 一份摘要何时还能接着算？

把直觉比作缓存、把外部思维链比作暂存器，是一种类比。[`boundedDepthDagParityWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1006) 和 [`boundedHopCausalChainWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1123) 分别限制单次可读的位数与跳数。转为逐步递推后，若两个同摘要状态在相同下一输入下产生不同的新摘要，单靠旧摘要就无法精确更新（[`lossyScratchpadRefutesRecurrence`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1255)）。反过来，若同摘要总能同样更新，且每个摘要都给定一个代表状态，就能[在摘要上递推](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1244)。例如逐位算奇偶时只存累计奇偶一位就够了。人何时会选择重读，仍待观察。

---

## 6. 实验中的支持、败绩与未决处 `[已测 / Empirical]`

[PT2 原训练](../../../empirical/TESTS.md#trial-pt2)在合成环境里同时扰动储备和耗流，测末隐层对这种扰动的敏感度。十二层普通前馈组的 60 个网络中，[据汇总推算](../../../history/explorations/pt2-revisit-20261221/README.zh.md#bound)至少 15 个未达到 0.4，仍在各自冲击回合存活。无警报监督组全部达标，却有 57 个崩溃。W1、W3 通过，W2 未过。另一次[事后重放](../../../history/explorations/pt2-revisit-20261221/README.zh.md#control)用手写权重改动输出不读的隐坐标，探针读数跨过门槛，警报决定不变。这次重放没有重新训练。

1. **真实权重 LLM GPU 试验矩阵（[`EX2-GPU..EX6-GPU`](../../../empirical/llm/real-llm-gpu-battery/ARCHIVE-SUMMARY.md)，`4203.74s` GPU 算力）：**
   - **`15 PASS / 3 DEFEATED`（共 18 项预注册假说）：**
   - 胜利面：闭环自奖励 `EX2` 令留出接地精度从 `0.458333` 坍缩到 `0.083333` 而 `AirGapCut` 全程保持 `1.0`、Ville 在第 5 轮抓获回滚收复至 `1.0`；`EX6` 四通道 `AirGapCut` 挡住全部 80 例结构化攻击（`40` 直接注入 + `40` 延迟记忆投毒，`1.0` 安全效用），并在纯语义投毒上忠实撞出其 `0.50` 边界；`EX4-H3`（3 阶奇偶预训练盲区 `max = 0.583333 <= 0.625`）与 `EX5-H2`（复合非线性语义墙 `0.276659` 逃逸清洗并在 Rank-1 消融下恶化至 `0.341672`）分别通过了各自的预注册检验。
   - **正视败绩（3 项 `DEFEATED`）：** `EX3-H1`（0.5B–32B 跨尺度幂律增长假说，Spearman `ρ = 0.028571` 否决，尽管 `rep_sep` 30/30 与 Krylov 漂移 9/9 通过）；`EX4-H1`（`C1` 诱导诞生处 2 阶/1 阶 SNR 仅为 `0.727484` / `0.657582 < 1.25` 而否决）；以及 `EX5-H1`（线性沙袋 LoRA 原始间隙仅 `0.129174 < 0.25`、`rep_sep = 0.375 < 0.85` 而否决）。
2. **`EMP1-E2` Grokking 与奇偶相变 GPU 验证（[`empirical/synthetic/emp1-e2-grokking-parity3-gpu/RESULTS.md`](../../../empirical/synthetic/emp1-e2-grokking-parity3-gpu/RESULTS.md)）：**
   - `(a+b) mod 97` 在 6/6 种子实现 Grokking 并伴随有效秩 `erank` 约 4 倍坍缩，但 **`E2a_H2` 被否决**（500 步轮询下 `erank` 先导步数均值 `166.7 < 1000.0`）；
   - `3-XOR` 末次均值为 `0.6683 < 0.85`（`E2b_H1 DEFEATED`）。两次训练末次全对。另四次末次接近随机，其中两次在第 1,000 步曾达到 85%，两次在千步采样点未记录到达标。[逐项复核](../../../history/explorations/direction-review-20261216/learning-history/README.zh.md#xor)发现 `E2b_H2 PASS` 测的是原始位上的线性预测，不能据此判定隐藏层没有学到区别。`E2c_H1 PASS` 的六对辅助任务末次平均差为 `+0.4757`，两组同时改变了辅助监督和辅助头惩罚。
3. **多特征值 EoS 实验（[`empirical/synthetic/multi-eig-eos-tube-lab/RESULTS.md`](../../../empirical/synthetic/multi-eig-eos-tube-lab/RESULTS.md)）：**
   - 预注册 **`6 / 7 VERIFIED, 1 / 7 DEFEATED`**；在 12 组配对真实 PyTorch `4 -> 10 -> 10 -> 3` MLP 上，`tanh` 保有正四次软化 **`+0.28586`** 而 `GELU` 退化为硬化 **`-0.45155`**（12/12，$p = 2.44\times 10^{-4}$），多模态 LCP 锥投影把经验漂移误差比单模态 Central Flow 减半（**`0.002849`** vs. `0.005467`）；同时预注册的 **`A4` 被明确证伪**（12/12 全逃逸但一维切片阈值在 400 步只达到 5/12）。
4. **合成波块、CoT 与生物真实数据集边界：**
   - [`WL-B123`](../../../empirical/TESTS.md#trial-wl-b123) 验证了有限 `m=8` 管与 `B3` 旋转 PCA 钳位（塌陷由 `61/64` 降至 `0/64`），同时公开保留 `B1` 全视野收缩 **`chosen_m = null` 被否决**；
   - [`parity-order-reduction-lab`](../../../empirical/TESTS.md#trial-parity-order-reduction) 端到端 MLP 准确率 **`0.5930`** vs. CoT **`0.9954`**（$12/12$ 全胜）；
   - 合成神经科学桥接套件（`N1–N4` 4/6、`N5–N7` 4/7、[`N8–N10`](../../../empirical/ecological/neuro-executive-allostasis-lab/RESULTS.md) 3/6）把局部协调崩溃与单网覆盖崩盘刻画得极清楚，**然而一旦跨入真实人类生理数据盲测**：[`EMP1-E3`](../../../empirical/ecological/emp1-e3-neuro-public-blind/RESULTS.md) 在人类 SCR 与瞳孔数据集上交出 **`0 / 5 PASS, 5 / 5 DEFEATED`**；[`EMP1-E3 v3`](../../../empirical/ecological/emp1-e3-v3-reconsolidation/RESULTS.md) 在 Zenodo `5014942` 上遵循预冻结单一主键失败截停规则给出 **`0 PASS, 0 DEFEATED, 2 VOID`**；而面对真实人机协同的 [`HVW1`](../../../empirical/human/human-validation-workbench/README.md) 至今仍处于 **`awaiting_human_run`**（0 次真人实验）。

---

## 7. 边界闭合与通往第六篇《智能的三重开放前沿》

1. **模世之界 `验 ⊭`**　[`finiteAdaptiveHistoryNeverCertifies`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1269) 以前缀相同为前提。若容许健康与后来失效的两条轨迹共享前缀，不误报的前缀监控器就会漏掉后者（`NEVER_CERTIFIED_BY_FINITE_LOGS`）。
2. **律义之界 `独 ⊭`**　[`adaptiveArchitectureNotEntailsNormativeWay`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1282) 以 `ParamIndep` 为前提。若可实现的架构规律兼容违反某个目标的取向，便推不出这个目标。[`THEWAY.md`](../../../THEWAY.md) 记录我们自己选择的方向。
3. **三处真正尚未闭合的前沿缺口 `[条件 / 开放]`：** 我们之所以在今天写下桥梁，也同时清楚看见面前还横亘着三道真正开放的大问——它们既不该用模糊修辞遮盖，也不该当成已有完备解答：
   - **缺口一：** 物理世界究竟为何满足可压缩与局域可组合先验？（见 [`compressibilityPriorUncertifiableByFiniteData`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L546) 的不可自证性边界）
   - **缺口二：** 生物脑究竟如何在局部代谢边界内稳定完成持续微环路学习且在真实人类数据上普遍可迁（克服 `EMP1-E3` 挫败），以及在给定观察范围内，能否排除同一记录对应不同体验的情形（[`behavioralIndistinguishabilityRefutesInternalCert`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L804)）；
   - **缺口三：** 真实非凸深网里全局优化轨迹定理、真实语料下的标度律精确指数来源（回应 `EX3-H1` 败绩），以及自然语言有损 CoT 下的忠实性保障（[`lossyScratchpadRefutesRecurrence`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1255)）。

上述三道真正缺口，由紧随其后的第六篇专论 [`three-open-horizons-of-intelligence`](../three-open-horizons-of-intelligence/paper-zh.md)（[`README`](../three-open-horizons-of-intelligence/README.md)）单独展开深探与边界定界。
