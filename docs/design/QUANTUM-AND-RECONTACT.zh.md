# 双缝的条纹消失以后，世界还记得什么？

2026-12-21 · [Ren 与 AI 协作者](../COMMONS.md) · [现役证明](#lean) · [原问](#roots) · [双缝](#slits) · [再次接触](#echo) · [控制代价](#control) · [玻恩律与复数](#why) · [波函数的实在性](#pbr) · [论文线索](#papers) · [原件](#sources)

**一次落点很局部，许多这样的落点恰好可以排成干涉条纹。** 真正与完整条纹不相容的，是能把两条路径完全分开的记录。更奇妙的是，条纹完全消失，手边那台仪器却可能根本没记下路径。它记得的是这一次该把亮条纹放在哪里。

我们曾经把仪器、环境、记忆和读数的人都放进所研究的世界。这样做已经能解释一部分经典记录怎样出现，还能算出在谁手里、经过哪次相遇，原本看不见的区别又会显现。**一张分布怎样形成、为什么一次只经历一个确定结果、为什么自然采用这套概率律，仍是三个不同的问题。** 前一问有了相当具体的回答，后两问没有因此解决。

<a id="lean"></a>
### 从原问到现役证明

12 月 21 日，Ren 把几个旧问题放回一起。一次点击和一整幅条纹怎样同时成立？把观察者也放进世界以后，究竟比教科书多解释了什么？这次把能在同一套定义里逐步核对的部分接回 [`Dao.Analysis`](../../formal/Dao/Analysis.lean)，保留旧稿和改判的缘由，供以后分篇写作。

| 沿原问往下走 | 现役 Lean 中可复用的一步 | 还要给什么根据 |
|---|---|---|
| 什么实验能定出方向的维数？ | [`ReturnDimension.Test.dimension`](../../formal/Dao/Analysis/Geometry/ReturnDimension.lean#L110) 与 [`possible`](../../formal/Dao/Analysis/Geometry/ReturnDimension.lean#L187) 给出限制和三维见证。 | 有限维实内积空间、可做的翻转与旋转、等权混合的稳定性和严格反差。 |
| 只从计数能走到哪里？ | [`CarrierReadout.bornOfReturn`](../../formal/Dao/Analysis/Geometry/CarrierReadout.lean#L368) 先选一套共同坐标，再给每种合格的计数唯一效应。[`densityBijective`](../../formal/Dao/Analysis/Geometry/CarrierReadout.lean#L295) 把归一标签与现役量子比特态一一对应。 | 标签可取整个锥，计数对合并可加，介于零和总量之间。 |
| 条纹究竟排斥什么记录？ | [`PathDuality.interference`](../../formal/Dao/Analysis/Geometry/PathDuality.lean#L40)、[`duality` 与 `countDuality`](../../formal/Dao/Analysis/Geometry/PathDuality.lean#L132) 从振幅、混态和条件作用算到每个二元读数。[`recordSplit`](../../formal/Dao/Analysis/Geometry/PathDuality.lean#L245) 让整张屏幕同答，猜路能力却不同。 | 两条路径和仪器怎样组合、传播振幅和条件作用仍要给定。 |
| 同一个世界，换一次接触能问出什么？ | [`ContactEcho.recovered` 与 `erased`](../../formal/Dao/Analysis/Geometry/ContactEcho.lean#L120) 比较保留原配对和更换仪器。[`ContactControl.blind`](../../formal/Dao/Analysis/Geometry/ContactControl.lean#L295)、[`best`、`recoverTest` 与 `phaseEcho`](../../formal/Dao/Analysis/Geometry/ContactControl.lean#L337) 区分恢复原相位与辨认仪器。 | 能控制哪一侧、预排哪些门、如何计算转角和读数。 |
| 去相干后是否已有一个结果？ | [`RecordedOutcome.recorded`](../../formal/Dao/Analysis/Geometry/RecordedOutcome.lean#L87) 给可读记录的取等条件。[`ludersGap` 与 `resetCounterexample`](../../formal/Dao/Analysis/Geometry/RecordedOutcome.lean#L159) 对照保留与复位。 | 结果标签、仪器和正概率条件。没有从未读态选出这一个结果。 |
| 独立制备究竟花在哪里？ | [`PreparationOverlap.nCopyBound`](../../formal/Dao/Analysis/Probability/PreparationOverlap.lean#L96) 给有限模型任意份数的界。[`CorrelatedPreparation.tableBorn`](../../formal/Dao/Analysis/Probability/CorrelatedPreparation.lean#L63) 从旧射线算回整张表。[`sharp`](../../formal/Dao/Analysis/Probability/CorrelatedPreparation.lean#L256) 和 [`binarySharp`](../../formal/Dao/Analysis/Probability/CorrelatedPreparation.lean#L308) 比较两种最小代价。 | 排除表、对所有输入相同的随机响应、允许改变哪些单份分布。取等只针对指定的两份联合测量。 |
| 单个实量子系统与单源 Bell 能走多远，何时局域层析与乘积测量失灵？ | [`RealComplexTomography.singleSystemRealReproducesComplex`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L269) 与 [`singleSourceChshRealAttainsTsirelson`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L387) 给出实模拟与 Tsirelson 可达的负面基线；[`finrank_realSymMat`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L466)、[`finrank_complexHermMat`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L507) 与 [`finrank_quatHermMat`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L615)（配 [`QuatHermMat`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L524) / [`quatHermCoordinates`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L529)）均为真正的 `Module.finrank ℝ` 定理，配合 [`complexUniqueLocalTomographyDim`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L663) 与 [`complexLocalTomographyHolds`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L703) / [`complexLocalTomographyHoldsEffects`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L810) 刻画局域层析维度；[`realBlindStatesProductBlind`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L922) 与 [`realBlindStatesPovmAndBaseDistOne`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L1030) 证明双 rebit 态在一切实乘积测量下盲目、却被全局 POVM 以 `baseDist = 1` 分开。 | 有限维矩阵模型、标准张量积复合律。属 `Horizon` 层，不作对齐证据或新物理宣称。 |
| 两独立源网络下，复量子是否严格超出一切有限维实模型？ | [`RenouNetwork.NetworkModel`](../../formal/Dao/Analysis/Geometry/RenouNetwork.lean#L124) 统一 `[RCLike K]` 参数化，经 [`postBobState_sum`](../../formal/Dao/Analysis/Geometry/RenouNetwork.lean#L169) 给出边缘因子化、[`renouNetworkLeSixSqrtTwo`](../../formal/Dao/Analysis/Geometry/RenouNetwork.lean#L450) 给出通用 SOS 上界 `6√2`、[`renouRealNetworkLtSixSqrtTwo`](../../formal/Dao/Analysis/Geometry/RenouNetwork.lean#L489) 证全部有限维实模型严格低于 `6√2`，[`renouComplexNetworkAttainsSixSqrtTwo`](../../formal/Dao/Analysis/Geometry/RenouNetwork.lean#L825) 与 [`renouComplexStrictlyBeatsEveryRealNetwork`](../../formal/Dao/Analysis/Geometry/RenouNetwork.lean#L901) 完成严格分离。 | 有限维独立源标准张量积复合律；若更换复合规则（如 Barrios Hita 等 2025 的实数表述），结论会变。属 `Horizon` 层，不作对齐证据或新物理宣称。 |
| 两个局域复结构 `J_A ⊗ J_B` 如何从 Rank 0 `α = -1` 跳变到双曲零因子代数 `α = +1` 并直连盲 POVM？ | [`QuadraticToRebitBridge.realRotGenRealizesComplexUniversalProperty`](../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean#L165) 实例化 Rank 0 `complexUniversalProperty`；[`tensorOfTwoComplexStructuresIsSplitInvolution`](../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean#L323) 与 [`relativeChiralityRealizesSplitUniversalProperty`](../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean#L418) 证 `J_A * J_B = realSigmaYTensorSigmaY` 满足 `(J_A * J_B)² = +1` 并实例化 `splitUniversalProperty`；[`splitZeroDivisorsMapToRealBlindPOVM`](../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean#L495) 将 Rank 0 光锥零因子映射为 `realBlindPOVMPlus`/`Minus`；[`complexSharedICollapsesRelativeChirality`](../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean#L590) 证共享全局 `i` 使相对手性坍缩；[`quadraticAndNetworkFactsTogether`](../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean#L604) 汇合全链。 | 有限维标准 Kronecker 张量积复合律，受 Barrios Hita 等 (2025) 边界约束；属 `Horizon` 层，不作对齐证据或新物理宣称。 |
| 双体手性符号如何精准对应，三体及 `N` rebit 会出现什么阻挫与超选择扇区，MMG 共享辅助位如何构成双路出口？ | [`MultiBodyChirality.sharedChiralityVecIffNegOne`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L110) / [`oppositeChiralityVecIffPosOne`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L146) 精确澄清 **同手性 = `-1`**（`realBlindStateMinus`）、**反手性 = `+1`**（`realBlindStatePlus`）；[`threeRebitChiralityProductNegOne`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L566) 证 **`w12 * w23 * w13 = -1`**，[`threeRebitFrustratedTripleForcesZero`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L586) 与 [`threeRebitConsistentTriplesAdmitStates`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L975) 完成 8 组符号分类；[`sectorProj`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L661) / [`nRebitSectorCount`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L900) 构造任意 `N = n + 1` 的 `2^{N-1}` 个正交迹 1 PSD 全乘积盲态；[`sharedIAncillaAndSourceFacts`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L1165) 综合共享 `i` 与 MMG 共享 rebit 辅助位双路出口，并经 [`oneSidedTransposeHiddenFromSymmetricParts`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L1219)（非空洞对称读出）与 [`contactEchoFlipFacts`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L1310)（异步翻转与 `bath` 不动点非空洞，但 `symmetrizedBoolDist ≡ 1/2` 读出等式空洞）接入 Rank 0 [`SymmetryComposition`](../../formal/Dao/Core/Structure/SymmetryComposition.lean)。 | 有限维矩阵模型与标准张量积复合律（受 Barrios Hita 等 2025 边界约束）；属 `Horizon` 层，不作对齐实证证据或新物理宣称（`L5`/`L10`/`L11`/`Q14` 维持开放）。 |

这些证明共用 [`BaseNorm.State`](../../formal/Dao/Analysis/Geometry/BaseNorm.lean)、[`DensityState` 和 `KrausChannel`](../../formal/Dao/Analysis/Geometry/QuantumRelativeEntropy.lean)、[`FinDist`](../../formal/Dao/Analysis/Probability/Divergences.lean) 与 [`FinKernel`](../../formal/Dao/Analysis/Probability/Divergences.lean#L123)。制备独立性是另一条论证。它从测量表出发，检验哪些底层解释容得下这张表。其余量子动力学并不随表一起推出。

<a id="roots"></a>
## 一　找回原问，也找回改口的地方

按[对话原件](#sources)的说话人来读，最初是 Ren 在 10 月 6 日提出一个直觉，怀疑「我」和世界的划分是否根本。12 月 1 日问经典能否从量子内部产生，12 月 2 日把「不二」说成同一条相连的因果过程。到 12 月 3 日，问题变成波粒互补和信息损失为何必然。12 月 4 日又分出两问，一问是否已经超出哥本哈根，另一问能否反过来从因果组合说明为什么偏偏是量子力学。

早期《量子物理语言 · 从虚到测》第 225–226 行把粒子一侧写成局部点击、离散计数，代价是失去干涉。这句话经不起[逐个电子的真双缝实验](https://arxiv.org/abs/1210.6243)。当电子一个个留下位置记录时，累计分布正显示干涉。要把那一栏改成**能够区分电子经过哪条路的记录**，并说明谁能接触它。屏幕记下落点和缝旁仪器记下路径，是两种记录。

旧论文也纠正过自己。[两轮审阅的第七条意见](../../history/pieces/physics-and-quantum/papers/beyond-copenhagen-ontic-foundations/companion/REFEREE-AUDIT-LOG.md#L32)要求收窄标题里的「超越」。[修订稿首节](../../history/pieces/physics-and-quantum/papers/beyond-copenhagen-ontic-foundations/paper-en.md#L13)讲得很清楚，工作做到了把教科书常常留给外部观察者的几件事逐件建模，没有证明哥本哈根内部矛盾。[哥本哈根这一名称本来就涵盖多种立场](https://plato.stanford.edu/entries/qm-copenhagen/)，不能把它们统统解释成意识创造现实。

<a id="slits"></a>
## 二　一个电子，第二条路怎么会让它更少到达某处？

对一个忽略自旋的纯态粒子，波函数 $\psi(x,t)$ 是量子态在位置表象中的复振幅。共同乘一个恒定相位不改任何概率。让一路相对另一路多走半个波长，就可能把相长改成相消。取两缝同时开放时到达同一位置的两个振幅 $a,b$，把缝宽、传播和入射权重都计入。若路径还分别留下归一化的纯标记 $e_0,e_1$，屏上概率密度按[振幅相加与玻恩规则](https://www.feynmanlectures.caltech.edu/III_01.html)给出

$$
\|a e_0+b e_1\|^2
=|a|^2+|b|^2+2\operatorname{Re}\!\left(a^*b\,\langle e_0|e_1\rangle\right).
$$

取 $a=-b\ne0$。标记相同，这个位置是暗的。标记正交，交叉项为零，这里反而亮了。无人读取标记也一样。把两条路当成两堆各有非负概率的小球，单纯相加就做不到相消。这个计算用了线性叠加、态的复内积、系统与标记的组合律和玻恩规则。它不会自己说明自然为什么采用这些前提，也没有给每一发指认一条经典轨道。

旧档 [CFP3 的两路径证明](../../history/pieces/physics-and-quantum/papers/inevitable-laws-and-information-loss/paper-en.md#L50)用的是等幅相干输入、独立制备的有限维仪器和两路分别施加的幺正 $U_0,U_1$。它处理干涉的核心，真实缝宽、距离和波长决定的衍射包络还要另算。记仪器初态为 $\omega$，两路条件态为 $\omega_j=U_j\omega U_j^\dagger$。扫描相位 $\phi$ 时，一个输出端的概率、条纹可见度和仪器可辨度分别是

$$
c=\operatorname{tr}(U_0\omega U_1^\dagger),\quad
p_+(\phi)=\frac{1+\operatorname{Re}(e^{i\phi}c)}2,\quad
V=|c|,\quad D=\tfrac12\|\omega_0-\omega_1\|_1 .
$$

[Englert 不等式](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.77.2154)给出 $V^2+D^2\le1$。纯初态时等号来自两个纯态的迹距离公式。混合初态可以添一个参考系统做纯化，再舍掉参考，区分能力只会下降。两路等先验，最优猜路成功率是 $(1+D)/2$。现役 Lean 从混态和每个二元效应 $M$ 的正性出发，证明 $V^2+|\operatorname{tr}(M\omega_0)-\operatorname{tr}(M\omega_1)|^2\le1$。在[实 XZ 圆盘](../../formal/Dao/Analysis/Geometry/PathDuality.lean#L227)上还证明了最大值与取等测量。一般维数的最优测量可达性可对照 [Holevo–Helstrom 定理](https://cs.uwaterloo.ca/~watrous/TQI/TQI.double.3.pdf)。

<a id="echo"></a>
## 三　让两种解释走到第二次相遇

把路叫作 $S$，把一枚能当记录仪的量子比特叫作 $E$。令 $S$ 从 $|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$ 出发。两路分别对 $E$ 做恒等和翻相 $Z$，合起来就是受控 $Z$ 门，记为 CZ。下面只改变仪器的准备方式。

| 初态 | 若只走左路，仪器会怎样 | 若只走右路，仪器会怎样 | 不分组的条纹 | 只凭这枚仪器最优猜路 |
|---|---|---|---|---|
| $E$ 为 $\lvert+\rangle$ | $\lvert+\rangle$ | $\lvert-\rangle$ | 消失 | 必对 |
| $E$ 为完全混合态 $I/2$ | $I/2$ | $I/2$ | 消失 | 一半 |

两种情形连作用在路上的单次信道都一样。第二种情形的[完整联合态](../../history/pieces/physics-and-quantum/papers/inevitable-laws-and-information-loss/paper-en.md#L65)是一半「路为正相、仪器为 0」，一半「路为负相、仪器为 1」。按仪器读数分组会见到相差半个周期的两套条纹，合起来正好平。[Schwindt、Kwiat 与 Englert 的实验](https://arxiv.org/pdf/quant-ph/9908072#page=3)已经演示了没有可用路径信息时仍能按标记找回条纹。分组只改变条件统计，不会改写先前的落点。若另有可用的纯化参照，联合能辨到的还可能更多。

**同一个例子已进入现役。** 在第二种情形分别制备正相和负相。[第一次相遇](../../formal/Dao/Analysis/Geometry/ContactEcho.lean#L91)之后，两边各自的完整局部态都为 $I/2$，互信息与所算的熵产生都为 $\ln2$。原来是正相还是负相，藏在两边如何配对里面。

- 保留原来这一对，在落屏前再做一次 CZ。因为 $\mathrm{CZ}^2=I$，原来的正负相复原。读 $X$ 的正端口，概率分别为 1 和 0。
- 换成局部态完全相同、却与路无关的独立仪器，再做一次 CZ。两种输入都只剩 $1/2$。

[恢复、替换与同一份报告对应不同后果的证明](../../formal/Dao/Analysis/Geometry/ContactEcho.lean#L120)对这两种制备在同一乘积基下用经典相关表就够了。它说明互信息的数值没有告诉我们关联的内容。它没有证明这件事需要纠缠。若把两种制备先等权混在一起，第一次相遇的互信息也会变成零，不能混用两个账目。另见[更早的连续相位版本](../../history/explorations/direction-review-20261216/contact-readout/ContactEcho.lean#L112)与[现役说明](INFORMATION-AND-TIME.zh.md#integrated-physics)。

<a id="control"></a>
## 四　我们今天能多问一步什么？

这次把问题换成**仅凭路这一侧，能不能查明第一次相遇时仪器究竟有没有能力记路？** 上节的反做 CZ 能找回输入相位，对两种仪器却都成功，因而答不了这一次。最初的纸笔推导已接入[后续同答](../../formal/Dao/Core/Kernel/Continuation.lean#L64)和[仪器控制](../../formal/Dao/Analysis/Geometry/ContactControl.lean)。先看物理操作，再列出 Lean 覆盖的范围。

令路的初态仍为 $|+\rangle$，初始仪器态为 $\omega(v,d)=(I+vZ+dX)/2$，$v,d\ge0$，$v^2+d^2\le1$。$X,Y,Z$ 是泡利矩阵。条件态之差为 $dX$，因而 $D=d$，而 $c=v$。固定 $v$，从 $d=0$ 到 $\sqrt{1-v^2}$，整条干涉曲线都相同。等幅输入后仪器边缘也是同一个 $(I+vZ)/2$。即使分别把两边的局部态都测全，也不能选定 $d$。

**如果只能操作路，重复多少次都无效。** 允许任意有限次路侧操作、辅助、记录和根据记录改选路侧操作，并允许与原仪器重复做 CZ。按仪器的 $Z$ 基把联合态分成四块。给定 $v$，两个对角块起初逐块相同。每个路侧操作的每一结果分支和 CZ 都只在块内作用。读路时只用两个对角块之和。因此每条完整记录的概率都一样。这里拿未归一化的分支态作为状态，拿记录概率是否超过任一有理数作为问句，正合 `sameOfClosed` 的两个前提。

**如果可以转动仪器，转多少才够？** 在第一次 CZ 之后，允许自行预排有限个 CZ 和仪器的 $R_y(\theta)=e^{-i\theta Y/2}$，旋转角绝对值总和至多 $B$ 弧度。两种候选共用同一个 $v$。路侧辅助的初态相同，独立于仪器，不能取得仪器的纯化参照。路侧可反馈，CZ 时序与仪器转角预先选定。只供一份联合态，末端只读路侧，所有结果都入账。在这些时序与操作上取最优，两种 $d_0,d_1$ 的记录分布可达到的最大总变差为

$$
\boxed{\mathrm{TV}_{\max}=\tfrac12|d_1-d_0|\,\sin\big(\min\{B,\pi/2\}\big).}
$$

总变差是两分布对同一事件给出的最大概率差。上表两台仪器等先验，$B=0$ 只能猜，$30^\circ$ 时最佳成功率为 $62.5\%$，$90^\circ$ 时达 $75\%$。这里猜的是**用了哪种仪器**。上表的「必对」指已知仪器时猜路。

**上界。** 将路侧操作连同辅助和记录一起做等距扩张，把最后不读的部分留到最后再丢。首遇后的两个正交分量 $|+0\rangle,|-1\rangle$ 演化成 $a,b$，两种情形的态差是 $(d_1-d_0)(|a\rangle\langle b|+|b\rangle\langle a|)/2$。把 $a,b$ 沿仪器基分为 $a_0,a_1,b_0,b_1$。设 $\|a_1\|=\sin\alpha,\ \|b_0\|=\sin\beta$，角在第一象限。起初均为零。路侧操作和 CZ 保持各块范数。一次旋转后 $\|a'_1\|\le\cos(|\theta|/2)\sin\alpha+\sin(|\theta|/2)\cos\alpha$，另一分量同理。当 $B\le\pi/2$ 时归纳得 $\alpha,\beta\le B/2$。丢掉仪器后，

$$
\left\|\operatorname{tr}_E |a\rangle\langle b|\right\|_1
\le \sum_{k=0}^1\|a_k\|\|b_k\|=\sin(\alpha+\beta)\le\sin B.
$$

加共轭项，乘态差系数，再取一半迹范数即得上界。更大的预算用原联合态的迹距离封顶。

**取等。** 令 $\theta=\min\{B,\pi/2\}$。路上做 Hadamard 门，仪器转 $-\theta$，随后再做 CZ，读路的 $X$。将这个读数倒推到首遇后，测的是 $Z_S\otimes(Z_E\cos\theta+X_E\sin\theta)$，均值为 $d\sin\theta$。两种正端口的概率差恰好取等。若规定只能在最后一次 CZ 之后转仪器，读路便仍然无效。若允许直接读仪器或只报筛选后的子样本，问题也变了。

**哪些步骤已由 Lean 连起来？** `phaseEcho` 先固定一套零成本实验，然后对两种路的输入和所有盘内仪器态都得到旧 `ContactEcho` 的正端口概率。`blind` 使用 `sameOfClosed`，在不混合仪器两扇区时，每串分扇区等距操作之后，任意读数阈值都不能区别 $d$。在后一问里，固定 $v$ 和同一对初始路向量。每个扇区可以各做等距操作，仪器可转动，门串有限且预定，末端只取一个路侧二元事件。

[`pullbackEffect` 与 `portBorn`](../../formal/Dao/Analysis/Geometry/ContactControl.lean#L235) 把如此获得的读数拉回首遇前，证明它是合法效应，作用于第三节同一枚仪器的 `PathDuality.detector`。`separationLe` 适用于任意实内积空间，包括以实坐标表示的路及辅助。`best` 在两个实坐标上达到上界。恢复原相位时沿用正负基，CZ 在仪器为 1 的扇区交换两轴。辨认仪器时先做 Hadamard，CZ 在该扇区给第二轴翻相。`recoverTest` 证明转到 $\pi/2$ 时，路侧正端口重现的是未翻相那一路的仪器 $X$ 正端概率。由一般反馈过程到上述等距表示的扩张、由多结果记录到最优事件的归并仍是纸笔步骤。

这个区别在带符号的参数下看得更清楚。取 $v=0$ 和 $d=1,-1$，两台仪器猜路都必对，只是答案的正负标签相反。转够 $\pi/2$，又能把两种制备分得一清二楚。前者由 $|d|$ 决定，后者由 $|d_1-d_0|$ 决定。取 $d\ge0$ 才能把这一段上的制备差直接读成猜路能力之差。

这条界限刻画了一套特定控制条件。与[量子可观测性](https://arxiv.org/abs/quant-ph/0307127)、[固定环境基与经典记忆](https://arxiv.org/abs/2412.01998)、[有限环境访问下的量子擦除](https://arxiv.org/abs/1410.2313)有近邻。不能据此宣称新物理。即使首遇后额外对路做一次不读结果的 $Z$ 投影，上述 $Z_S\otimes X_E$ 仍能保留。这个诊断单独也不能判定坍缩。

<a id="why"></a>
## 五　离「为什么偏偏是量子」还差在哪里？

**从退相干到一个结果。** [CFP2 的五个步骤](../../history/pieces/physics-and-quantum/papers/complex-spaces-situations-and-projections/paper11-complex-spaces-situations-and-projections.md#L197)把换坐标、只看子系统、压去非对角项、给定结果后更新、写成宏观报告分开。对完备正交投影采用 Lüders 更新，且结果 $k$ 的概率 $p_k>0$ 时，不读结果的状态与已知 $k$ 的条件态相距 $1-p_k$（迹距离）。原因是其他分量都在正交子空间，未读态还给它们合计 $1-p_k$ 的权重。即便已去尽相干，等概率两结果时这段距离仍有 $1/2$。条件更新用到了「已知 $k$」。把它当作唯一结果的来历，就把所问的事提前借走了。参阅[退相干和测量问题综述](https://arxiv.org/abs/quant-ph/0312059)。

[现役仪器证明](../../formal/Dao/Analysis/Geometry/RecordedOutcome.lean#L72)只要求有限个结果，每个结果由一个 Kraus 算子给出。任何输出二元效应所见的差都至多是 $1-p_k$。只要输出还留有能把第 $k$ 支与其余各支分开的标志，就能达到这个差。若先记下 0 或 1 再把输出一律复位为 0，结果仍可各占一半，未读输出和给定任一结果的输出却相同。可拿来问下一问的记录留在了哪里，决定了这次论证能走多远。

**从一个观察者到几个观察者。** 旧代码 `ProjectionTaxonomy.lean` 第 362–378 行把三种诠释做成三个标签，操作律没有读取标签。它只能说明同一组预测选不出额外的名字。[CFP4](../../history/pieces/physics-and-quantum/papers/multi-observer-local-friendliness/paper-en.md#L65)较强的一步是让朋友的记忆也参与后续干涉，算出一组固定测量下，记录的可辨度怎样限制联合相关。其阈值只管指定测量。[局域友好性定理](https://arxiv.org/abs/1907.05607)约束在观察者尺度上仍可控制量子演化时，哪些关于事件绝对性、局域性和选择的前提能一起留住。它并未替我们选出唯一应放弃的那条。

**从原因到可分的效应。** 旧档 `ObjectiveCollapseBounds.lean` 第 319–325 行证明每个固定 $\Gamma,t$ 的那条退相位信道，都能由 CZ 和随 $\Gamma,t$ 选择的环境复现。测互补方向能把理想无噪声演化与退相位分开，仍分不开两种完全匹配的局部信道。若另有根据保证 $0<v_{\rm obs}\le e^{-\Gamma t}$ 且 $t>0$，可得 $\Gamma\le-\log(v_{\rm obs})/t$。这没有证明 $\Gamma=0$，也没构造一个固定环境在一切干预和时刻都与坍缩模型相同。旧 CFP8 的干涉数据是模拟，外部基准是参数化对照。没有查到这条线测出了偏离标准量子力学的效应。

**从计数到玻恩规则。** 更早的《Born rule推导候选 · Markov桥S18》第 24–27 行把振幅概率等于归一化质量当作前提。后来有两条真正不同的条件推导。

1. [CFP6 有限维证明](../../history/pieces/physics-and-quantum/papers/beyond-copenhagen-ontic-foundations/paper-en.md#L133)从复矩阵的全体效应 $0\le E\le I$ 出发。每个效应有单一的概率，非负、归一，和仍是效应时可加。于是有唯一密度矩阵 $\rho$ 给出 $\Pr(E)=\operatorname{tr}(\rho E)$。仅给二维锐投影和补余可加时，旧包有非玻恩反例。对照 [Busch 的结果](https://arxiv.org/abs/quant-ph/9909073)。这一路固定了效应，求态。
2. 切仓后的[返回实验](../../history/explorations/direction-review-20261216/propagation/carriers/README.zh.md#return)把一件东西送出去再收回来，与旧伙伴联合检验。方向空间、足够的旋转、让每个输入平均方向清零的随机操作与替换在回访时相差至多 $\epsilon$，以及直通和替换接受率满足 $3p>8(q+\epsilon)$，合起来才选出三维方向球。再给[整个锥上的可加有界计数](../../history/explorations/direction-review-20261216/propagation/carriers/README.zh.md#effect)，可用二阶复厄米矩阵表示并得到唯一效应。这一路固定标签表示，求效应。方向的三维不能直接当成物理空间的三维。计数形式也没有指定复合系统如何组成。

**为什么要有旧伙伴？** 若直通和替换的接受率单靠同一个本地计数给出，便有 $p=f(1,u), q=f(1,0)$。可加性给 $p+f(1,-u)=2q$，因而 $p\le2q$，与上面的严格反差冲突。[`excludesLocalCount`](../../formal/Dao/Analysis/Geometry/CarrierReadout.lean#L354) 排掉的是这套本地解释，还不能断言一定用到了纠缠。若想从返回检验继续推出收发维数，[`signalCapacity`](../../formal/Dao/Analysis/Geometry/ReturnDimension.lean#L142) 还要求平直传播律用的是同一个方向空间。

严格不等号也有来历。作为纸笔反例，取五维，程序只有直通、替换和保一根单位轴而反转其正交补的旋转。局部作用为 $F$，令接受率为 $(3+\operatorname{tr}F)/8$，三类值依次为 $1,3/8,0$。迹的线性保证平均局部作用清零时与替换同答，却恰好有 $3p=8q$。在 `Test.Steering` 的这组控制下，若允许等号就会把五维也放进来。

<a id="complex-from-composition"></a>
**从复合规则到复数。** [CFP5](../../history/pieces/physics-and-quantum/papers/causal-flux-and-quantum-uniqueness/paper-en.md#L155)在另一组局域层析、特定态与效应的自对偶配对及归一化条件下选出三维。排除某些超量子关联也没有把所有其他理论排尽。[Renou 等的网络](https://www.nature.com/articles/s41586-021-04160-4)与 [Barrios Hita 等的实数表述](https://arxiv.org/abs/2503.17307)值得一起读，给复合系统用什么规则会改变结论。问题由此收紧到「什么独立制备和重逢操作迫使我们采用这种复合规则」。[已有信息论重构](https://arxiv.org/abs/1011.6451)也明确加入纯化等条件。

> **现役 Lean 接回（Route 3 + Route 2↔3 统一桥，`Dao.Analysis.Geometry`，标准公理 `[propext, Classical.choice, Quot.sound]`，`Horizon` 层 / `DE-30` 诚实边界）：**
> 1. [`RealComplexTomography.lean`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean)（1,107 行，114 非内部声明）：复用现役 [`BaseNorm`](../../formal/Dao/Analysis/Geometry/BaseNorm.lean) 与 [`QuantumRelativeEntropy`](../../formal/Dao/Analysis/Geometry/QuantumRelativeEntropy.lean)。先给两项**负面基线**：[`realRotGen_sq`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L54) / [`realRotGen_no_real_eigenvalue`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L58) / [`complexGeneratorObservableBijection`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L88) 与倍维实化 [`singleSystemRealReproducesComplex`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L269)（任意有限维复单系统实验可由倍维实系统精确复现），以及单源 Bell [`singleSourceChshRealAttainsTsirelson`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L387)（实振幅与实对称对合达 `2√2`）。再证**局域层析维度三分法** [`complexUniqueLocalTomographyDim`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L663)——三种实/复/四元数维数现已全部升级为真正的 `Module.finrank ℝ` 定理：[`finrank_realSymMat`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L466)、[`finrank_complexHermMat`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L507) 与 [`finrank_quatHermMat`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L615)（基于 `Mathlib.Algebra.Quaternion`、[`quatHermSubmodule`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L513)、[`QuatHermMat`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L524)、显式线性等价 [`quatHermCoordinates`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L529) 与 [`cardStrictUpperFin`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L589)，含 `d = 0` 边界）——以及复局域层析 [`complexLocalTomographyHolds`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L703) / [`complexLocalTomographyHoldsEffects`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L810)，双 rebit 态在一切实乘积测量下完全不可分（[`realBlindStatesProductBlind`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L922)）却被全局实 POVM 以精确 `baseDist = 1` 分离（[`realBlindStatesGlobalSeparation`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L907)、[`realBlindStatesPovmAndBaseDistOne`](../../formal/Dao/Analysis/Geometry/RealComplexTomography.lean#L1030)）。
> 2. [`RenouNetwork.lean`](../../formal/Dao/Analysis/Geometry/RenouNetwork.lean)（907 行，203 声明）：在同一 `[RCLike K]` 模型 [`NetworkModel`](../../formal/Dao/Analysis/Geometry/RenouNetwork.lean#L124)（特例 `RealNetworkModel` L143 / `ComplexNetworkModel` L147）上证独立双源边缘因子化 [`postBobState_sum`](../../formal/Dao/Analysis/Geometry/RenouNetwork.lean#L169) 与正半定性 [`postBobState_posSemidef`](../../formal/Dao/Analysis/Geometry/RenouNetwork.lean#L181)；由 SOS 恒等式 [`renouChshSosLeft`](../../formal/Dao/Analysis/Geometry/RenouNetwork.lean#L255) / [`renouChshSosRight`](../../formal/Dao/Analysis/Geometry/RenouNetwork.lean#L268) 与 [`ChshFrame`](../../formal/Dao/Analysis/Geometry/RenouNetwork.lean#L323) 得通用上界 [`renouNetworkLeSixSqrtTwo`](../../formal/Dao/Analysis/Geometry/RenouNetwork.lean#L450)（`≤ 6√2`）；进而证**全部任意有限维**实独立源模型严格达不到上界 [`renouRealNetworkLtSixSqrtTwo`](../../formal/Dao/Analysis/Geometry/RenouNetwork.lean#L489)（无隐藏维数限制），而 4 量子比特复见证 [`renouComplexWitness`](../../formal/Dao/Analysis/Geometry/RenouNetwork.lean#L775) 精确取等 [`renouComplexNetworkAttainsSixSqrtTwo`](../../formal/Dao/Analysis/Geometry/RenouNetwork.lean#L825)（`= 6√2`），得 [`renouComplexStrictlyBeatsEveryRealNetwork`](../../formal/Dao/Analysis/Geometry/RenouNetwork.lean#L901)。
> 3. [`QuadraticToRebitBridge.lean`](../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean)（692 行，44 非内部声明）：以证明项直接桥接 Rank 0 `Dao.Core.Number.ComplexAlgebra` 与 Rank 1 `RealComplexTomography` / `RenouNetwork`——① **单系统复化（`α = -1`）**：实二维旋转子代数 [`RealRotSubalg`](../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean#L94) 上的 [`realRotGenRealizesComplexUniversalProperty`](../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean#L165) 实例化 Rank 0 `complexUniversalProperty`（配 [`realRotLiftBijective`](../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean#L226)、与 `realifyMat` 一致的 [`realRotLiftMatchesRealifyMat`](../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean#L240) 及 [`noCompatibleOrderOnRealRotSubalg`](../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean#L248)）；② **双 rebit 相对手性张量跃迁（`α = -1 ⊗ -1 → +1`）**：[`localChiralityA`](../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean#L288) 与 [`localChiralityB`](../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean#L292) 各自平方为 `-1` 且对易，乘积 [`localChiralityProdEq`](../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean#L315) 等于 `realSigmaYTensorSigmaY`，满足 [`tensorOfTwoComplexStructuresIsSplitInvolution`](../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean#L323)（`(J_A * J_B)² = +1`），在 [`RealSplitSubalg`](../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean#L347) 上实例化 Rank 0 `splitUniversalProperty`（[`relativeChiralityRealizesSplitUniversalProperty`](../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean#L418)、[`realSplitLiftBijective`](../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean#L477)）；③ **光锥零因子即盲 POVM**：[`splitZeroDivisorsMapToRealBlindPOVM`](../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean#L495) 将 Rank 0 `splitHasNullConeZeroDivisors` 的 `(1, 1)` 与 `(1, -1)`（缩放 `1/2`）精确映射为正交幂等投影 `realBlindPOVMPlus`/`realBlindPOVMMinus`（和为 `1`），[`blindStatesAreRelativeChiralitySectors`](../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean#L566) 证对应双 rebit 态正是相对手性本征扇区（`±1`）；④ **共享全局 `i` 坍缩相对手性**：[`complexSharedICollapsesRelativeChirality`](../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean#L590) 证 `(i·I) ⊗ (i·I) = -I`，并由 [`quadraticAndNetworkFactsTogether`](../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean#L604) 一并收拢 `complexUniqueDomainAmongThreeSigns`、单系统复模拟、双 rebit 分裂与盲 POVM、局域层析及 `renouComplexStrictlyBeatsEveryRealNetwork`。
> 4. [`MultiBodyChirality.lean`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean)（`Dao.Analysis.Geometry`，标准公理 `[propext, Classical.choice, Quot.sound]`，领域无关）：① **双体手性符号澄清**：[`sharedChiralityVecIffNegOne`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L110) 证同手性（`J_A v = J_B v`）对应 `-1` 扇区（`realBlindPOVMMinus` / `realBlindStateMinus`，[`sharedChiralityStateIsMinusSector`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L180)），[`oppositeChiralityVecIffPosOne`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L146) 证反手性（`J_A v = -J_B v`）对应 `+1` 扇区（`realBlindPOVMPlus` / `realBlindStatePlus`），且 [`realifyBipartiteLivesInSharedChiralitySector`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L263) 证提升态保持 `RealIsPosSemidef rhoLift` 并落在同手性 `-1` 扇区；② **三 rebit 奇圈阻挫**：[`threeRebitChiralityProductNegOne`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L566) 证 `w12 * w23 * w13 = -1`，全部 4 组奇校验阻挫三元组（含 `(-1,-1,+1)` 与 `(+1,+1,+1)`）由 [`threeRebitFrustratedTripleForcesZero`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L586) 强迫 `M = 0`，全部 4 组偶校验一致三元组由 [`threeRebitConsistentTriplesAdmitStates`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L975) 构造两两正交、迹 1、PSD 的全乘积盲态，并由 [`threeRebitFrustrationInstantiatesHolonomy`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L1070) 接入 [`SymmetryComposition.nontrivialGroupHolonomyRefutesGlobalGauge`](../../formal/Dao/Core/Structure/SymmetryComposition.lean#L677)；③ **一般 `N` rebit 与 MMG 双路出口**：对任意 `N = n + 1`，[`sectorProj`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L661) / [`sectorState`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L666) / [`nRebitSectorsProductBlind`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L875) / [`nRebitSectorsGloballySeparated`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L889) / [`nRebitSectorCount`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L900) 构造 `2^{N-1}` 个正交超选择扇区；[`sharedAncillaReproducesBipartiteComplex`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L1103) 与 [`sharedAncillaCouplesBothSubsystems`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L1116) 刻画共享 `Fin 2` 辅助位（MMG）耦合两侧并复现双体复实验，合于 [`sharedIAncillaAndSourceFacts`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L1165)（对照 `RenouNetwork.renouComplexStrictlyBeatsEveryRealNetwork`）；④ **Track 1 特化与 Track 2 记注**：[`oneSidedTransposeHiddenFromSymmetricParts`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L1219) 以非常量对称读出接入 Rank 0 [`SymmetryComposition.lean`](../../formal/Dao/Core/Structure/SymmetryComposition.lean)；[`contactEchoFlipFacts`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L1310) 给出异步翻转与 `bath` 不动点并重导出 `ContactEcho` 的 `recovered`/`erased`/`echoSplit` 与 `accounting` 的四个边缘等式（不含互信息与熵产生两项），但其 `symmetrizedBoolDist` 读出恒等于 `1/2`（`LocalObsInv` 与末项等式空洞）。
> 5. **边界与交叉链接**：以上模块均限于有限维矩阵模型与标准张量积复合律（不排除 Barrios Hita 等 2025 的替代实数复合规则），不宣称新物理发现，不作为对齐实证证据（`docs/LOOP.md` 的 `L5`/`L10`/`L11`/`Q14` 仍开放）。与 Rank 0 零公理「从理生复数」（无坐标 `QuadStock` 操作商、广义 `quadUniversalProperty` 三分支、高斯有理数与复结构代价）以及跨线对称复合对照 / 对齐三分叉的收窄说明见 [数之所由生 · 第三阶（Route 2）](number-from-li/README.zh.md#phase3-modules) 与 [§3.7 对称复合对照与对齐三分叉](number-from-li/README.zh.md#unification-round)。

<a id="pbr"></a>
## 六　波函数只是我们不知道的一张表吗？

设两种纯态制备有时会产生完全相同的底层状态，测量只能依这份状态和测量装置决定统计。若独立制备两份时，底层也独立，偶尔两份都会落在重叠区。此时四种制备组合对同一底层状态都可能。可是可以安排一种联合测量，让四种结果各被一种制备严格禁止。四个结果都得以零概率发生，与总概率为一冲突。这是 [Pusey、Barrett、Rudolph](https://arxiv.org/abs/1111.3328) 在这对态上的论证。它限制怎样把波函数解释为未知状态的概率分布，没有证明波函数就是在三维空间中流动的物质，更没有选定一次结局。

[旧 CFP6](../../history/pieces/physics-and-quantum/papers/beyond-copenhagen-ontic-foundations/paper-en.md#L66)处理离散权重。CFP7 的 `MeasurePBR.lean` 第 500–507 行把结论推进到一般可测空间上的制备测度互奇异，仍需独立乘积及相应概率表。CFP8 则问，放松独立多少就能躲开这个反证？[Mansfield 的表 I、II 和第六节](https://arxiv.org/pdf/1412.0669#page=5)已有相关制备的例子，并强调怎样记入共同原因会改变结论。下面追问达到旧下界是否要牺牲单边分布。

### 旧下界与旧例子之间的距离

单份制备标签 $0,1$ 分别代表 $|0\rangle,|+\rangle$。两份输入 $x=(b_1,b_2)$，联合测量结果 $k$ 也写成二位。按旧 `PBRTheorem.lean` 第 257–265 行的四个基向量取内积再平方，目标概率 $T_x(k)$ 是两串二进制位不同的个数除以 4。第一行按 $00,01,10,11$ 排列是 $(0,1/4,1/4,1/2)$，其余行把列号与 $x$ 逐位异或。

用 $\mu_0,\mu_1$ 表示两种单份底层分布，$w$ 是两者重叠的质量，有限情形为 $\sum_\lambda\min(\mu_0(\lambda),\mu_1(\lambda))$。记 $J_x$ 为两份实际联合分布，$Q_x=\mu_{b_1}\otimes\mu_{b_2}$ 为独立参考。取 $\delta=\max_x\mathrm{TV}(J_x,Q_x)$，有限分布的总变差为差的绝对值之和的一半。四行都用同一随机响应 $K$，它只看收到的两份底层状态。规定每行输出与 $T_x$ 的总变差至多 $\varepsilon$。

旧 `RelaxedPBR.lean` 第 1553–1563 行给精确表的下界 $w^2\le4\delta$。第 2171–2185 行名为「Sharp Converse」的见证在 $w=1/2$ 时给出 $\delta\le1/4$。核对第 1485–1495、1786–1789、1820–1822 行，模型没有要求保边缘，旧例的 $11$ 行把两边各自取公共值的概率从 $1/2$ 变成 $1/4$。旧实验脚本另有保边缘的整表例子和 $1/16$ 的算术阈值，后者只计算搬移量和对角错误和。还要看整个响应能否同时做到。

<a id="sharp"></a>
### 保留两边各自分布也能取等

固定 $w\in[0,1]$，允许选择有限底层状态空间和分布。只要求上述两种制备、两份、这一张联合测量表，同时要求 $J_x$ 有指定的两个边缘。对任意误差上限 $\varepsilon\ge0$，

$$
\boxed{\delta_{\min}(w,\varepsilon)=\max(0,w^2/4-\varepsilon).}
$$

**为什么不能更少？** 四个独立参考都含有同一个质量为 $w^2$ 的子分布，即单份重叠部分与自身的乘积。响应的四项相加为一，所以四个 $Q_x$ 各自输出本行禁格 $x$ 的概率之和至少是 $w^2$。换成 $J_x$，每个概率至多变动 $\delta$，禁格概率又至多是 $\varepsilon$。于是 $w^2\le4(\delta+\varepsilon)$。

**为什么能做到？** 让两边各自独立决定发哪类牌。以概率 $1-w$ 发一张私牌 $P_b$，上面记着自己的制备位。其余时候发一张公共牌，上面是四个等可能的两位数之一。每边共六种可能的牌，重叠恰为 $w$。公共牌的数字允许相关。取 $t\in[0,1]$。

- 两张都是公共牌时，先均匀取 $A$，再独立取 $L$，分布为 $tT_x+(1-t)U$，其中 $U$ 为四项均匀分布。两张牌为 $A$ 和 $A\oplus L$。每边仍均匀。仪器答两牌异或。
- 仅一张私牌时，翻转已知的那一位，另一位公平抽取。左右哪边拿私牌等可能，合起来恰为 $T_x$。
- 两张私牌时，输入可由牌读出，按相应的 $T_x$ 作答。后两类发牌均保持独立。

给定第一张公共牌，异或是置换。只有双公共块偏离独立，质量为 $w^2$，且 $\mathrm{TV}(T_x,U)=1/4$。所以 $\delta=tw^2/4$，每行实际误差为 $(1-t)w^2/4$。选满足误差上限的最小 $t$ 即可，$w=0$ 直接独立。特别是 $w=1/2$ 且要精确复现全部十六格时，最小偏离为 **$1/16$**。

[`tradeoff`](../../formal/Dao/Analysis/Probability/CorrelatedPreparation.lean#L216) 逐行证明两个代价，[`budgets` 与 `sharp`](../../formal/Dao/Analysis/Probability/CorrelatedPreparation.lean#L235) 在同一组前提下给出最小值及其可达性。更一般地，若有 $n$ 份和 $m$ 个输出，每个输出至少被一种输入禁止，[`nCopyBound`](../../formal/Dao/Analysis/Probability/PreparationOverlap.lean#L96) 给出 $w^n\le m(\delta+\varepsilon)$。这条下界并不需要保边缘。[`independentExclusion`](../../formal/Dao/Analysis/Probability/PreparationOverlap.lean#L143) 另从两边缘已知、每行底层互信息为零和四个禁格推出 $w=0$。

**局部实施的纸笔构造。** 这也能由两个各自只知道本地输入的制备端实现。共同随机源预给均匀两位 $R$ 和独立的 $N\sim tT_{00}+(1-t)U$。两边若发公共牌，分别写 $R\oplus(b_1,0)$ 和 $R\oplus(0,b_2)\oplus N$。不需通信。代价是制备端共享了随机源。这里的 $w$ 衡量发出来的牌。若把共同原因也写入完整底层状态，重叠需要重算。$\delta$ 属于模型内部，不能靠统计这十六格直接读出。

<a id="fixed"></a>
### 重叠量一样，能否照搬同一个最小值？

先定 $w$，再挑状态空间和两种单份分布，最后要求联合律严格保留所挑的边缘。若提前固定单份分布，下界仍在，达到下界的自由可能已经失去。以下三行都取 $w=1/2,\ \varepsilon=0$，都要精确复现十六格。

| 单份分布的选择 | 最小 $\delta$ | 根据 |
|---|---:|---|
| 沿用 CFP6，一张公共牌 $C$ 和各自一张私牌 $P_b$，两种牌各半 | $1/2$ | 下段纸笔证明 |
| 只有两种牌，单份分布固定为 $(3/4,1/4)$ 和 $(1/4,3/4)$ | $1/8$ | [`binaryOverlap` 与 `binarySharp`](../../formal/Dao/Analysis/Probability/CorrelatedPreparation.lean#L283) |
| 允许重选有限分布，上面的六种牌已足够 | $1/16$ | [`halfOverlapExact`](../../formal/Dao/Analysis/Probability/CorrelatedPreparation.lean#L270) |

**旧牌为什么要付八倍？** 旧 `PBRTheorem.lean` 第 809–811 行的两种分布都把一半放在同一个 $C$ 上。若沿用三种牌，只把公共概率放宽为 $w$，保边缘使第 $x$ 行按双公、公私、私公、双私的四格只能是

$$
(s_x,\ w-s_x,\ w-s_x,\ 1-2w+s_x),\qquad
\max(0,2w-1)\le s_x\le w .
$$

它与独立积的总变差为 $2|s_x-w^2|$。共同响应在 $(C,C)$ 处总有一个输出 $x$ 的概率至少为 $1/4$。这个输出恰是第 $x$ 行禁格，故 $s_x/4\le\varepsilon$。因此可行必须有 $4\varepsilon\ge\max(0,2w-1)$。满足时，每行同取 $s=\min(w^2,4\varepsilon)$，双公均匀答，单私照旧翻已知位，双私按目标行答。输出为 $(1-s)T_x+sU$，误差 $s/4$。所以条件也充分，最小代价为 $2\max(0,w^2-4\varepsilon)$。在旧例 $w=1/2$ 且精确时，至少一行根本不能发双公。把公共牌细分后，联合数字可以避开禁格，仍允许发双公。差别就发生在这里。

**二元反例。** 固定两种牌的分布时，保行和列的改变量只能是两正两负、绝对值均为 $a$ 的棋盘格。每个独立积的每格至少为 $1/16$。选定同一角，共同响应在该角总要给某个 $x$ 正概率，故第 $x$ 行必须把这一角清零。于是 $\delta\ge2a\ge1/8$。给第 $x$ 行发牌时采用双翻输入的目标行，响应将收到的两位同时翻转，正好取等。这个反例连同取等均已机检。

<a id="more"></a>
### 加什么问题会改变结论？

**只添一种单体测量就能推翻 $w=1/2$ 的例子。** 两单份底层分布的总变差是 $1-w$，任何同一读出都不能提高它。但 $|0\rangle,|+\rangle$ 的最优区分测量给 $1/\sqrt2$，可直接对两密度矩阵的差取正谱投影。因此要精确复现所有有限结局单体测量，必须 $w\le1-1/\sqrt2$。

反过来，在此范围内，对任一这样的测量，设两种量子预测为 $p_0,p_1$。令 $r$ 为两者逐项较小值归一化后的分布，其归一化前总质量至少为 $1-1/\sqrt2$。所有公共牌一律按 $r$ 作答，私牌 $P_b$ 按 $(p_b-wr)/(1-w)$ 作答。两边公私标志独立，公共数字不参与这些回答，所以任意一对分别做的局部测量也给出精确乘积统计。这里允许回答依赖整项测量。这个限制与第五节给同一效应单一赋值的条件不同。

**还可以覆盖哪些联合测量？** 固定这四种输入，当 $0<w\le1/10$ 时，取 $t=1$ 的同一组发牌分布，甚至能为每一项有限结局的双体 POVM 配上精确的随机响应。以下给出充分范围，尚未求最大范围。

设一项测量的四行预测为 $q_x$。输入只相差一位的两行，其共同质量至少为 $h=1-1/\sqrt2$，因为固定相同的那一份以后等效于单体测量。任删第 $k$ 行，余下三行的共同质量 $m_k=\sum_z\min_{x\ne k}q_x(z)$ 至少为 $c=(\sqrt2-1)^2/6$。为看清后一个界，对每一结果 $z$ 将三行概率的平方根排成 $a\ge b\ge r$。任两行平方根内积至少为输入态内积的绝对值，这由逐效应的柯西不等式和效应之和为单位阵得出。三对输入中两对相差一位，一对相差两位。故

$$
\sqrt2+\tfrac12\le\sum_z(ab+ar+br)
\le\tfrac32+\sqrt{6m_k}.
$$

末步用了 $2ab\le a^2+b^2$ 和 $\sum_z(a+b)^2\le6$。双公共牌若异或为 $k$，第 $k$ 行不可能，按剩下三行归一化的共同部分作答。仅一张私牌时按相容两行归一化的共同部分作答，这两行只相差一位。对输入 $x$，第 $k$ 类双公共牌的总权重为 $w^2 T_x(k)$，加遍所有 $k$ 只算一次 $w^2$。这样每行每格所用的质量至多是该格预测乘

$$
w^2/c+2w(1-w)/h\le0.965<1.
$$

双私牌知道两位，按该行未分配的余量归一化作答，余量总和恰为 $(1-w)^2$。原 PBR 测量可以沿用异或回答，乘积测量沿用上段回答。这里仅模拟四个输入到各次单项测量的概率，未提供连续测量的状态更新。

**同一构造不能无限复制。** 取 $w>0$，让 $n$ 个来源都输入 0，要求任意两张都按同一 $t=1$ 的联合律发牌。公共牌 00 记 $f=1$，公共牌 11 记 $-1$，其余记零。则 $\mathbb Ef=0$、$\mathbb Ef^2=w/2$、$\mathbb Ef_i f_j=-w^2/4$。求和的方差非负强迫 $n\le1+2/w$。这只排除了这一套发牌法的任意扩展。在有限个来源中后来才决定配哪一对，若允许更换底层分布和响应，最优代价仍待另求。

**换发牌法也有一道限制，以下为纸笔证明。** 至多 $M$ 种牌，$w>0$，输入任意 $n$ 位串后先联合发牌，每张边缘是本地相应的 $\mu_b$，再选任意 $i<j$，按此顺序交给同一个响应。若每一对都精确复现目标且到独立积的总变差至多 $w^2/4$，则 $\lfloor n/2\rfloor\le M^2/w^2$。

固定一对和其余输入。每个牌对 $u$ 必有某个输出 $x$ 概率为正，故 $J_x(u)=0$。于是 $\sum_x[Q_x(u)-J_x(u)]_+\ge\min_x Q_x(u)$。对 $u$ 求和，左边最多 $w^2$，右边恰为 $w^2$，所以逐点相等。挑一张牌 $\lambda$，使 $p=\mu_0(\lambda), q=\mu_1(\lambda)$ 都至少为 $w/M$。在 $(\lambda,\lambda)$ 恰有一行被禁，其余三行的质量都至少为各自独立积。禁行只由共同响应决定。

若禁 $00$ 或 $11$，全输入该位时最多出现一张 $\lambda$，故 $np\le1$ 或 $nq\le1$。若禁 $01$，把前 $2m$ 位排成 $m=\lfloor n/2\rfloor$ 个 $10$ 块。每块双 $\lambda$ 概率至少 $pq$，两块却不能同时如此，否则先块的 0 与后块的 1 构成禁对。故 $mpq\le1$。禁 $10$ 时反排即可。若先挑配对、允许响应读取来源编号或让牌组随 $n$ 增长，这个证明不再排除扩展。

<a id="sources"></a>
## 七　停在什么地方，怎样接手

先保留两种相互制约的认识。**让观察者回到同一个世界里**，能把「看不见了」追问到哪种关联、哪个操作、哪一次相遇。**只说万物彼此关联**，不能代替独立性、混合律、读数规则和能做哪些控制的物理根据。过早把两者合成一个世界观，反而会抹掉这次最有用的两个区别。

若只继续一件事，我会保留第四节两种会给出相同条纹的装置，给两者同一套校准误差和可用控制。先问实际可达的读数区间还分不分开。再去实测，需要在读数前确定装置、误差和失败条件。若在这组控制下，普通随机翻相模型就能逐项重现全部记录，就停下用这些记录证明量子特有机制的尝试。已知[有限访问与恢复的研究](https://arxiv.org/abs/2611.26368)及[相关制备研究](https://arxiv.org/abs/1412.0669)已经走过一段。这里不以文献检索未遇到相同式子来主张首创。

<a id="papers"></a>
### 留给以后分篇写作的三个问题

1. **一张相同的屏幕，下一次接触能问出多少？** 从 CFP3 的反例进入第三、四节。把 `ContactEcho` 找回的相位、`PathDuality` 所能读的路径、`ContactControl` 所辨认的仪器分开，按同一预算写出上界和达到它的实验。一个反驳应放进正文。只看取等端口，预抽均值为 $d$ 的随机符号 $R$，再以 $(1+R\sin\theta)/2$ 报正，逐个角度都能给出同样的边缘概率。再多扫几个角也排除不了它。要区分机制，得先明确这个替代解释对多次干预和联合记录的预测。
2. **制备的重叠有多大，和重叠部分怎样组成，是同一个问题吗？** 从 CFP6 的原例与 CFP8 的下界之间的空档进入第六节。主结果是整表的误差曲线，紧接三种分布的反例，再问配对能否推迟。要谈更广泛的实在性解释，须重新计入共同随机源、单体读数和连续测量。先核查已有相关制备和可扩展性文献中的等价结果。
3. **带着伙伴的返回检验，离玻恩规则还有几步？** 从第五节的本地计数矛盾开始，再看方向数、全锥计数和二阶矩阵表示。五维临界例应当与三维见证并列。下一项真正会改变结论的工作，是解释哪些可实现的制备和合并操作保证全锥可用，以及同一套标签为什么足以预测所有这些计数。若同标签的两种制备在某个允许的测试上分开，就得先修正标签。

目前接回来的是上表所列论证。多观察者的指定测量、由全体效应求态的另一条玻恩证明、一般可测空间上的 PBR 和坍缩率的物理标定，仍沿各自旧稿和原件核对。每篇的优先权、实验可行性和解释范围分开判断。[共同署名与来源](../COMMONS.md)随文保留。

### 怎样读回没有解包的原件

[物理存档说明](../../history/pieces/physics-and-quantum/PIECE.md)记录了不同版本。下面的路径相对于只读标签 `archive/v1-final` 所指的提交 `51a1415c67`。本地摘录的论文多来自另一修订 `add3cf5703`，历史标题、审阅和证明要分别读。可从仓库根直接运行

```sh
git show archive/v1-final:sources/15-codex-theory-conversations/2026-12-04-beyond-copenhagen-ontic-foundations.md
git show archive/v1-final:drafts/2026-12-06-cfp7-deep-quantum-foundations/POST-COPENHAGEN-UNIFIED-SYNTHESIS.zh.md
L=experiments/integrated-correction/general-framework/generative-basis/lean
git show "archive/v1-final:$L/inevitable-laws/InevitableLaws/WaveParticleComplementarity.lean" | cat -n
git show "archive/v1-final:$L/quantum-frontier-foundations/QuantumFrontierFoundations/RelaxedPBR.lean" | cat -n
```

| 线索 | 旧路径与行号 |
|---|---|
| 更早的两个判断 | `sources/07-shengsheng-buxi/ssbx-repo/义理/` 下的 `量子物理语言 · 从虚到测.md` 209–228 和 `Born rule推导候选 · Markov桥S18.md` 21–29 |
| Ren 的原问 | `sources/15-codex-theory-conversations/` 下的 `2026-10-06-nondual-me-world-intuition.md` 3–14、`2026-12-01-classical-from-quantum-no-hard-cut.md` 7、`2026-12-02-immanent-causal-flow-and-pass-through.md` 7、`2026-12-03-inevitable-laws-complementarity-planck-gravity-primes.md` 9、`2026-12-04-beyond-copenhagen-ontic-foundations.md` 9、`2026-12-04-causal-flux-quantum-uniqueness-cfp5.md` 13–19 |
| CFP1–3 | `theories/becoming/topics/CAUSAL-FLOW-PHYSICS.zh.md` 44、`$L/causal-space-projection/CausalSpaceProjection/ProjectionTaxonomy.lean` 230–236、362–400、上面波粒证明 23–64、344–410、478–588 |
| CFP4–6 | [多观察者](../../history/pieces/physics-and-quantum/papers/multi-observer-local-friendliness/paper-en.md#L103)、[自对偶前提](../../history/pieces/physics-and-quantum/papers/causal-flux-and-quantum-uniqueness/paper-en.md#L155)、[语境性与六条约束](../../history/pieces/physics-and-quantum/papers/beyond-copenhagen-ontic-foundations/paper-en.md#L119)。`$L/quantum-ontic-foundations/QuantumOnticFoundations/` 下的 `PBRTheorem.lean`、`BornRuleUniqueness.lean` 41–53、624–626、917–922、`ObjectiveCollapseBounds.lean` 319–325、588–604 |
| CFP7–9 | `$L/quantum-deep-foundations/QuantumDeepFoundations/MeasurePBR.lean` 500–507、上面放松独立的证明 1412–1414、1485–1563、1786–1822、2171–2185。`drafts/2026-12-07-cfp9-quantum-frontiers/CFP9-UNIFIED-FRONTIERS-SYNTHESIS.zh.md` 21 回顾前一轮，随后的场论工作另问 |
| 实验范围 | `experiments/quantum-frontier-foundations-lab/` 下的 `relaxed_pbr_lab.py` 171–226、300–334 与 `quantitative_firewall_csl_lab.py` 1–13 |

**本次核对。** 对 CFP1–8 的八份历史校验记录逐项比过，所列 40 个 Lean 模块的源码摘要均与标签内文件一致。旧记录标为通过，未重编。第四节从四阶矩阵直接算了六组 $(v,d)$ 在 0 至 90 度各整数角度的取等方案，共 546 项。第六节从原基向量另算目标表，对 $w,t$ 各取 $0,1/8,\ldots,1$ 和四种输入，以有理数核对 324 行的归一化、边缘、制备总变差与整行预测误差。这些模型内复算的数值没有用来代替证明。

**迁回后的核对。** 在同一版现役定义上聚焦构建七个新模块及其量子相对熵依赖。对这些模块的公开定理和新增 `KrausChannel.readBounds` 共 77 项逐项执行 `#print axioms`，所见仅 `propext`、`Classical.choice`、`Quot.sound`。现役模块不从历史目录导入。复算入口如下，先在 `formal/` 下执行。

```sh
./lakew build Dao.Analysis.Geometry.ReturnDimension Dao.Analysis.Geometry.CarrierReadout \
  Dao.Analysis.Geometry.RecordedOutcome Dao.Analysis.Geometry.PathDuality \
  Dao.Analysis.Geometry.ContactControl Dao.Analysis.Probability.PreparationOverlap \
  Dao.Analysis.Probability.CorrelatedPreparation
```

反馈扩张、五维临界例、三标签的误差曲线、局部发牌、额外测量的充分范围和有限牌组的扩展限制仍属纸笔论证。以上均未作新的物理实验。
