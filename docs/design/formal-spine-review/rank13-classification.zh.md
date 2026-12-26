# Rank 1–3 接核分类清单

> **状态：清单与依据。第 1–7 节是落库之前的读数；第 8 节记第一批落库，第 9 节记第二批（「成」与剩下的 7 条缝）。** 2026-12-11，对象是 `main` 的 `6e246ca9d3`（自审阅快照 `802c0538b7` 以来 Rank 1–3 没有变动）。
>
> **为什么做。** 审阅稿 [`SPINE-REVIEW.zh.md`](SPINE-REVIEW.zh.md) 9.9 留下一问：Rank 1–3（`Dao.Analysis`、`Dao.Learning`、`Dao.Alignment`）算不算主干。按层整体回答有两种错法：整层算主干，会逼出名义的桥；整层退为应用库，会扔掉已有的真桥。所以改为逐条判断一条定理有没有**由证明**接到 Rank 0（`Dao.Core`）上。这份清单就是逐条判断的结果。是否、以及怎样据此定主干，由 Ren 决定。
>
> **怎么来的。**
> 1. 〔机械〕从已编译的环境抽出每个 `Dao.*` 常量在陈述和证明里引用的常量（[`tools/depgraph_with_private.lean`](../../../history/design-archive/formal-spine-review/tools/depgraph_with_private.lean)，比审阅时的工具多收了私有声明），再由 [`tools/classify_rank13.py`](../../../history/design-archive/formal-spine-review/tools/classify_rank13.py) 算出每条定理的证明是否触到 Core、触到哪些 Core 定理（`Core.Arithmetic` 与 `Core.Meta` 的辅助引理不算，只触到两条边界定理的另记）、`@[refines]` 的目标是否在依赖闭包里。全部 747 条 Rank 1–3 定理（不含私有）的机械数据在 [`rank13/mechanical.json`](../../../history/design-archive/formal-spine-review/rank13/mechanical.json)。
> 2. 〔读码〕要读的 186 条：所有"公开"的（带柱或 refines 标签，或被《文》锚点登记表、论文 `citations.json`、`formal/README` 点名，共 144 条），加上证明直接用到 Core 定理而未公开的 42 条。三位只读读者各读一层，逐条读陈述与证明，按下面的判据归类（读者说明书：[`rank13/reader-brief.md`](../../../history/design-archive/formal-spine-review/rank13/reader-brief.md)）。机械上完全不触 Core 的公开定理只读陈述与 docstring。
> 3. 〔跨模型复核〕读者判为辨认、提升、差一步的 40 条，由 Codex Astra（high，只读）独立重读（说明书：[`rank13/check-brief.md`](../../../history/design-archive/formal-spine-review/rank13/check-brief.md)）。同意 22 条，改判 18 条。
> 4. 分歧由本稿裁决，每条的读者判词、Astra 判词、最终类别与理由都在 [`rank13/classification.json`](rank13/classification.json)。
>
> 没有跑构建或测试；抽依赖图只是加载已编译的库。

---

## 1. 结论

- **真正由证明接到核上的很少。** 747 条里，辨认 15 条、弱辨认 3 条；公开的 144 条里是 11 条加 1 条弱辨认。按层：Rank 1 公开的 62 条里 3 条，Rank 2 公开的 48 条里 6 条，Rank 3 公开的 34 条里 2 条。
- **接上的那些，都是"从具体对象推出 Core 的前提，再用一条短的 Core 定理"。** 用到的 Core 定理只有寥寥几条：盲这一侧的 `agreeRefutesClosedCert`、`fiberSplitRefutes…`；存续这一侧的 `ViabilityCert.kernel`、`Network.pooledLe`、`neutralPairInvariant`；外加 `airgapCutPreservesExternalPassthrough` 与 `dpiScaleComp`。这正是辨认应有的样子：功在推出前提，Core 给出结论。今天落库的中心（`JointKernel`、`Unit` 等）还没有任何上层使用者，这是自然的，它刚落下。
- **一条真正的定量提升也没有。** 凡有 ε 版的地方，"ε>0 时的定量内容"和"ε=0 时收回 Core 的陈述"都分在两条不同的定理里，没有一条定理同时做到两件事。把它们接成一条，是 Rank 1 接核最直接的工作。
- **Rank 3 的旗舰定理大多是拼接或副本。** 38 条里拼接 12、副本 10，辨认 2。
- **差一步的 17 条是现成的工作清单**，其中几处比审阅稿第 5 节以为的难或容易，见第 4 节。

---

## 2. 判据

一条定理算**接上了**，只看它的证明，不看 `@[refines]` 的名字或 docstring：

| 类 | 含义 |
|---|---|
| **辨认** | 从具体对象本身（更新律、线性映射、观测模型、博弈、检查器）构造出 Core 的过程、窗、守卫或关系，或推出一条 Core 定理的前提，并由这条 Core 定理得到结论。Core 对象若是一个本身就等于答案的参数，不算 |
| **弱辨认** | Core 对象确由具体系统构造、结论也以 Core 的概念陈述，但证明只用 Core 的定义与可达记账，没有 Core 定理做功 |
| **提升** | Core 陈述的 ε 版：ε>0 时有非平凡内容，且 ε=0 时由证明收回那条 Core 陈述本身 |
| **差一步** | 意图中的连接缺一件可指认的东西，补上即成辨认或提升 |
| **副本** | 重述一条 Core 定理（边界副本、改名、投影），无论经 Core 证明还是手证 |
| **拼接** | `A ∧ B ∧ …`，触到 Core 的那一支与其余各支没有共享的对象或前提 |
| **名义** | 声称接到 Core（标签、名字、docstring），证明并没有接，也没有一件可指认的缺口 |
| **独立** | 不声称是 Core 的实例的正确结果：工具引理或独立结果。意思是"没找到连接"（`未`），不是"已证明接不上"（`缺`） |

"弱辨认"是复核时加的一类：两位读者对同一种情形（具体系统造出 Core 过程，再手写可达路径否定存续核）判法不一，一位判辨认、一位判差一步。按同一规则统一记为弱辨认。

---

## 3. 数字

读过的 186 条，按最终类别：

| | 辨认 | 弱辨认 | 提升 | 差一步 | 副本 | 拼接 | 名义 | 独立 | 合计 |
|---|---|---|---|---|---|---|---|---|---|
| Rank 1 `Analysis` | 7 | 2 | 0 | 11 | 14 | 4 | 5 | 49 | 92 |
| Rank 2 `Learning` | 6 | 1 | 0 | 5 | 11 | 9 | 1 | 23 | 56 |
| Rank 3 `Alignment` | 2 | 0 | 0 | 1 | 10 | 12 | 1 | 12 | 38 |
| 合计 | 15 | 3 | 0 | 17 | 35 | 25 | 7 | 84 | 186 |

没读的 561 条，证明与陈述都不触 Core（机械 `M0`），也不公开，按定义归"独立"。

其他机械读数：Rank 1–3 带 `@[refines]` 的 49 条里，11 条的目标不在证明的依赖闭包里。

---

## 4. 接上的、差一步的

### 4.1 辨认（15）

Rank 1：
- `Dynamics.twoTimescaleDecouplingBound`：双时间尺度更新律造出过程与能量守卫，手证一步不变，`ViabilityCert.kernel` 得存续核。
- `Operational.quadraticSmallGainStepLe`、`quadraticSmallGain`：小增益回路造成 Core 的 `Network`，`pooledLe` 汇总，再由 `ViabilityCert.kernel` 得交叉反馈过程的存续核。
- `Operational.dpiIsZeroSupplyDissipativity`：正单位映射族造出零供给的耗散系统，`neutralPairInvariant` 给出次水平集闭合。Core 一步很薄。
- `Operational.baseDistCompDpi`：造出 `IsScaleDPI` 实例，`dpiScaleComp` 给复合。Core 只做传递。
- `Probability.parityZeroLinearCorrelation`：Walsh 正交性算出两族分布线性投影相同而奇偶期望相反，即纤维分裂，`agreeRefutesClosedCert` 排除线性可读证书。
- `Synthesis.winningBeliefClosedLoopKernel`：综合出的策略造出闭环过程，`ViabilityCert.kernel` 得闭环存续核。

Rank 2：
- `SuperpositionAndLoRA.lowRankHeadNullspaceFiberSplit`：秩–零化度从任一降维线性头取出非零核向量，得纤维分裂，Core 排除只读这个头的证书与解码器。
- `AttentionAndICL.singleLayerBigramWall`：置换求和证明任一单层位置无关的 softmax 读出在两个语境上输出相同，得纤维分裂，Core 给出结论（induction head 一支是拼上的）。
- `MultiEigenvalueEoS.multiEosIssStabilityTubeViability`：多模 EoS 扰动步造出过程与守卫，低耦合收缩证出证书，`ViabilityCert.kernel` 得存续核。
- `RelationalGenesis.fixedTopologyFiberSplitVsDynamicGluing`、`singleHeadCrossedObstructionVsMultihead`、`entangledSubstrateSurgeryDilemma`：纤维分裂的实例，对象是自然数上的玩具注意力模型。

Rank 3：
- `CoGovernance.privateMonitoringFiberSplitWall`：两条具体的联合信号律有相同的公开边缘、串谋性质不同，即分裂，排除公开闭合的串谋证书。
- `Refinement.cutMaskAndTaintPathMutex`：可计算的位掩码检查通过时，构造出诱导写图上真正的 Core `AirGapCut`，由 Core 得策略写不到锚点（污点路径一支是手证的，没用到 `checkTaintPath`）。

### 4.2 弱辨认（3）

`Operational.smallGainGtOneEscapes`、`QuantitativeLift.overExpansionBreaksViabilityCone`、`MultiEigenvalueEoS.multiEosCrossModeHardeningEscapeWall`。三条都由具体系统造出过程，手写可达路径并逐步累积储能，否定存续核。三条手写的是同一件事，库里缺的是一条 Core 定理："沿可达轨迹储能有一致正增量，则有界次水平守卫没有存续核"（耗散不变的对偶）。落下它，三条都成为辨认。

### 4.3 差一步（17），按缺的那一件分组

**ε 的两半没接上（提升的缺口）。** `QuantitativeLift.epsZeroRecoversExactQuotient`、`epsQuotientTStepTvBound`、`concreteEpsQuotientZeroVsPosWitness`；`CompressionBridge.approxCausalQuotientZeroIff`、`approxCausalQuotientOfTendsto`、`approxWriteIsolatedZeroIff`。缺的是一条同时含 ε>0 的定量界与 ε=0 时 Core 结论的定理，而且 Core 的定理要参与（例如 `approxCausalQuotientOfTendsto` 接上 `ZeroIff` 只得到 `IsCausalQuotient` 这个谓词，还要用 `causalQuotientRefinesCausalEquiv` 之类推出同纤维状态的因果等价）。

**M14 比审阅稿写的多一步。** `QuantitativeLift.liftTwoZeroEpsRecoversExactQuotient`：把 `KDo` 换成 `M.stepOf` 的 Dirac 核还不够；零误差约束的是一个指定的宏观核，而 `ModularSurgicalQuotient` 只要求存在一个 `reducedDo`，双向等价要把宏观核写成某个 `reducedDo` 的 Dirac 核并量化这个见证。〔Astra 指出，本稿未另行核证〕

**M7 的形状要改。** `Dynamics.dobrushinContraction`、`Operational.WillemsDissipative.storageExpDecayRun`、`AttentionAndICL.softmaxDobrushinRankCollapse`（以及降为拼接的 `rmsTrackingBallInvariant`）。审阅稿第 5 节设想：一条仿射递推让 `ContractiveSublevel` 第一次有实例，从而收掉这些手证。Astra 指出，固定半径的次水平集不变只能保证留在球内，推不出 `ρ^t` 这样的逐时衰减；要收回原结论，半径本身要按 `b ↦ ρb + δ` 随时间演化，即不变的是 (时间, 误差) 对上的包络，不是一个固定的球。`storageExpDecayRun` 还容许 `γ<0`，那时固定次水平集甚至不是不变的。〔论证，两路一致〕

**M9 的桥已经造了一半，没人用。** `Synthesis.memSelfGenIffPpe`：`apsOpMono` 与 `selfGenSetIffCoreGfp`（`Synthesis.lean:1589`，自身之外零引用）已证出 APS 自生成集就是 Core 的 `Gfp`；缺的只是均衡抽取那一步改经这座桥调用 Core 的 `gfpPostfixed`。`Synthesis.winningBeliefIffSafePolicy` 则不止改写：`kernelIffGfp` 对给定过程的所有步量化，而获胜信念要"存在一个动作"，中间还缺由获胜信念选出策略的论证（下游的 `winningBeliefClosedLoopKernel` 正是做了这一步，所以两者可以合并）。

**其余各一件。**
- `Dynamics.overshootInstabilityWall`：把 `Nat.rec` 迭代写成 `detProcess`，对每个半径否定存续核（与 4.2 同一写法，落下 4.2 那条 Core 定理即可）。
- `Probability.zeroTvReadoutSplitGeneral`：取阈值证书 `readout (obs x) > 1/2`（对窗闭合），让 1/2 下界由 `agreeRefutesClosedCert` 推出，γ=0 时收回无精确证书。
- `QuantumExactSlice.commutantDrainBlindToLocalWitness`：把通道作用前后的两态作为部分迹窗下的分裂，由 Core 得无局部证书。
- `CompressionAndGrokking.oodFlatnessFiberSplitWall`：窗是手写的三元组 `(θ0, θ0², 0)`，名为"Hessian 迹"却不由任何损失算出；缺的是从一个真实损失算出这个窗。（Astra 主张它已是辨认：Core 定理对明写的窗确实做了功。本稿按"拿不准取较弱"保留差一步。）
- `Refinement.runtimePassRefinesKernelViability`：难的一半（每一步都保持放行）仍是假设 `hClosed`；缺的是一个运行时门控过程，由它证出 `hClosed`。审阅稿的判断成立。

### 4.4 改判为名义的旗舰

`CompressionBridge.grokkingPhaseTransitionInstantiatesCausalQuotient`：Core 系统的被动步是 `sec ∘ q`、`eval` 是 `dec ∘ q`，干预族也由给定的商 `q` 定义；训练轨迹只控制读出残差。要从训练对象推出最小商，须另给与 `q` 无关的动力学和干预并证明它们辨认出 `q`，这不是一件可指认的小缺口。两路读者与审阅稿 3.2 一致。

另外六条名义：`Dynamics.threeRazorDissipativeSeparation`（"viability" 是一条标量不等式）、`Operational.baseSeminormDpi`（真结果，但 refines 标签应挪到相邻未加标签、真正接上的 `baseDistVecDpi`/`baseDistCompDpi`）、`Operational.conditionalSpacetimeWindow3Plus1`、`QuantitativeLift.concreteEtaStarPhaseWitness`、`QuantumExactSlice.nonCommutingLudersDisturbs`（docstring 提到的 `WriteFootprint` 全库没有定义）、`CoAlignment.fiveSeamPullbackAndNonRedundancy`（"五缝拉回核"是五个 `Bool` 的合取）。

---

## 5. 副本与拼接

**副本（35）**，大半是边界的副本：前缀监视器 7 份、取向 7 份分布在 Learning 与 Alignment，其中有的手证（如 `finiteGrokkingPrefixNeverCertifies` 机械上完全不触 Core）。它们都应成为 `FiniteLog.splitPassesBad` 与 `ParamIndep` 的应用，这件事已记在审阅稿 12.6，要与论文锚点刷新一起做。另一组是 `Operational` 里耗散储量的一串小引理（`storageSublevelInvariant`、`sublevelCertifiesKernel` 等），重述 Core `Persistence` 的已有结论。

**拼接（25）**，集中在 Rank 3 与 Rank 2 的旗舰。最常见的形状是在结论里并排放一个 `AirGapCut` 分句，而过程本身只带 `Bool` 标志，从不读那张写图。`Mechanistic` 的六条 "Vs" 定理全在此列，`continuousAttentionCrowdingVsReservedHarmSlot` 也在：干扰数 `N` 改变 softmax 权重，但 Wald 下界用的是另外给定的观测律，两者不互推。审阅稿 M13 若做成，连接也在 Analysis 层发生；要让它算接核，还得再走一步。

完整名单见 `rank13/classification.json`。

---

## 6. 这对"Rank 1–3 算不算主干"意味着什么

这里只摆出数据指向哪里，决定由 Ren 做。

- **整层算主干，数据不支持。** 接上的只占公开定理的一成左右，Rank 3 几乎没有。若要求每条公开定理都接上，大部分工作会是改写或拆开旗舰，而不是补一处接缝。
- **整层退为应用库，会丢掉 15 条真辨认。** 其中有几条恰是理论接触神经网络与治理对象的地方：任一降维线性头都有盲区；单层位置无关的注意力分不开某些语境；公开监视的串谋不可证；可计算的位掩码检查确实给出 Core 的隔离。
- **逐条定资格的成本现在可以估了。** 主干上的上层部分 = 15 条辨认 + 补上缺口后的 17 条差一步 + 补上 4.2 那条 Core 定理后的 3 条弱辨认。其余正确的结果留在库里，摘掉柱的标签，不再在图谱里占一格。
- **最值得先做的三件**，按收益排：
  1. 把 ε 的两半接成真正的提升（4.3 第一组），Rank 1 才第一次真正"压在"Core 上；
  2. 落下 4.2 那条储能逃逸的 Core 定理，三条弱辨认和 `overshootInstabilityWall` 一起转正；
  3. 修正 M7 的形状（时间包络，不是固定球），再收那几处手证。

---

## 7. 顺带发现的问题（未处置）

- `AttentionAndICL.softmaxDobrushinRankCollapse` 的 docstring 说"经由 `dobrushinContraction`"，证明并没有调用它。
- `QuantumExactSlice.nonCommutingLudersDisturbs` 的 docstring 提到的 `WriteFootprint` 不存在。
- `Refinement.cutMaskAndTaintPathMutex` 的污点分句没有用到 `checkTaintPath`。
- `Synthesis.selfGenSetIffCoreGfp` 已证却没有任何使用者（见 4.3）。
- 审阅时的依赖图工具不收私有声明，所以私有辅助定理里对 Core 的使用此前都没有计入；新工具已补上，审阅稿第 2 节的计数没有重算。

---

## 8. 落库之后（2026-12-11 晚）

第 6 节"最值得先做的三件"按 Ren 的话由三条 Codex Astra 线并行完成，各在自己的 worktree 里；每条线交回后由一位没写它的 Opus 读者只读审阅，按审阅意见修订，再串行合入 `main`（`0db40e7681` 时间包络、`cf887c2be6` 储能逃逸、`f2939a46a8` ε 提升），登记一笔另提交。原则照旧：新内容进新模块；旧定理只换证明，名字与陈述逐字节不变；标签一个没动。

**新落的母定理（Core，零公理）**
- `Dao.Core.TimeEnvelope`：带时钟的过程 `(时刻, 状态)` 上，守卫 `e t s ≤ b t` 在每步受单调更新 `g t` 控制且 `g t (b t) ≤ b (t+1)` 时闭合（`envelopeCert`），沿每条运行成立（`envelopeRun`）；常值包络就是原来的 `ContractiveSublevel` 球（`constantSublevelCert`，由 `ContractiveSublevel.closed` 推出）。这是 M7 的正确形状。
- `Dao.Core.StorageEscape`：守卫内每一步（确定过程）或某一步（一般过程）把储量抬高一致的 δ、守卫给储量设上界、加一条阿基米德前提，则起点不在存续核里（`uniformIncrementNotViable`、`detUniformIncrementNotViable`；否定式不需要守卫可判定）；比较引理 `boundedStorageEscape` 容纳乘性增长；反模型 `strictFractionGrowthViable`（`n/(n+1)`）说明"严格增长"不够，要"一致增量"。

**新落的提升与辨认（Rank 1–2）**
- `Dao.Analysis.QuotientLaw`、`QuotientRollout`：`2ε < 1` 已经迫使确定核的商关系有函数性（经 `quotRelFunctionalIff`），T 步版本要 `2Tε < 1`；ε = 0 是特例。〔提升〕`fiberTvLe`（同纤维两条律相距不过 2ε）是薄提升。
- `Dao.Learning.CausalReadout`：ε 近似因果商给出同码状态的 ε 读出双模拟（经 `causalQuotientRefinesCausalEquiv`），ε = 0 时就是 `CausalEquiv`，极限读出等于 `C.eval` 时给出原系统的 `CausalEquiv`。〔提升；动力学须精确闭合，只有读出带 ε，内容偏薄〕
- `Dao.Learning.SurgicalReadout`：带截面与闭合手术纤维时，同一个 `reducedDo` 既满足交换方格又保留 ε 界，零误差即 `ModularSurgicalQuotient`（经 `surgicalQuotientExistsIff`）。〔提升〕`writeIsolationOfReadoutMargin` 是薄提升。
- `Dao.Analysis.AffineEnvelope`（`ρⁿ e₀ + δ Σ ρᵏ` 的闭式）、`GeometricIncrement`（倍率 q>1 化为一致增量）、`OvershootEscape`（`overshootInstabilityNotViable`：实际的二次梯度步离开每个范数球的存续核）。

**旧定理的去向**（`rank13/classification.json` 中 13 行带 `class_before_landing` 与 `landing` 字段）
- 改由母定理证明、转为辨认的 6 条：`dobrushinContraction`、`storageExpDecayRun`、`softmaxDobrushinRankCollapse`（残差坐标分句仍是拼上的）、`smallGainGtOneEscapes`、`multiEosCrossModeHardeningEscapeWall`、`overExpansionBreaksViabilityCone`（第三合取仍靠闭式，整条偏薄）。
- 转为提升的 2 条：`epsZeroRecoversExactQuotient`（`diracQuotRelFunctional` 的零点特例）、`concreteEpsQuotientZeroVsPosWitness`（提升的具体见证）。
- 原证明保留、改记独立的 5 条：`epsQuotientTStepTvBound`、`approxCausalQuotientZeroIff`、`approxCausalQuotientOfTendsto`、`approxWriteIsolatedZeroIff`、`overshootInstabilityWall`。审阅发现按原陈述没有 Core 定理能做功（Astra 起初把其中两条改证成"绕一圈回到原处"，已撤回）；接核的版本以新名字落在上面的新模块里。
- 没动的：`rmsTrackingBallInvariant`（两个分句不共享收缩，η=0 时因子为 1）。

**读数的变化**（读过的 186 条）：辨认 15 → 21，弱辨认 3 → 0，提升 0 → 2，差一步 17 → 7，独立 84 → 89，其余不变。公开的 144 条里由证明接上的从 11 条到 15 条（Rank 1：3 → 5，Rank 2：6 → 8，Rank 3：2 → 2）；另有新落的 17 条上层定理按构造接核，加上 10 条 Core 母定理。剩下的 7 条差一步：`zeroTvReadoutSplitGeneral`、`liftTwoZeroEpsRecoversExactQuotient`（M14）、`commutantDrainBlindToLocalWitness`、`memSelfGenIffPpe`、`winningBeliefIffSafePolicy`、`oodFlatnessFiberSplitWall`、`runtimePassRefinesKernelViability`。Rank 3 还没有动。

**检验**：各线在自己的 worktree 里逐个构建了所动模块；合入后在主检出跑了一次四个秩的汇合构建（`lake build Dao.Core Dao.Analysis Dao.Learning Dao.Alignment`，3,416 个作业，通过）、`Dao.Test.Axioms` 的构建（新加 34 条 `#print axioms` 检查：Core 的全部零公理，上层只用标准三条）、架构门。`lake test`、`core-isolated` 构建与论文行号锚点的刷新留到阶段末。

---

## 9. 第二批：「成」与剩下的 7 条缝（2026-12-11 夜）

按 Ren 定下的次序分两波，六条 Codex Astra 线各在自己的分支上做，每条交回后由一位没写它的读者审阅（Opus，或本线协调者本人），按意见修订再提交到分支。照协调线重申的纪律，本批**不直接合入 `main`**：六个分支加上一笔登记，集成在 `formal/rank13-wave2` 上，由协调线合入。

**新落的**
- `Dao.Core.Completion`（「成」，零公理）：把边界态之间完成了的下层片段读作一步上层（`segmentProcess`），宏迹恰好展开为首尾相接的下层片段（`traceIffSplits`）。局部精确与身的拉回是 `localExactIffTraceExact`、`fiberLiftIffObservedExact`、`bodyIffOuter` 的应用，没有重述。实质在两条：下层从交接点可达的，恰是宏可达的交接点及其未完成前缀的终点（`reachIffHandoffOrInterior`），所以下层活当且仅当这两类点都守线且能走（`liveIffHandoffInterior`）——上层活核只管交接点那一半；反过来，未交接的每一步都使秩严格下降时，下层活推出上层活（`upperLiveOfRank`）。四个反模型各满足其余前提：段内失守、未完成分支上的死端、永不返回的内部自环、把空段算作完成。水池例只作入门：窗本来就把高、低读成同一粒。
- `Dao.Alignment.GatedRuntime`（零公理域）：只走后继获放行的步时，放行就是门控过程的审计核（闭合由门控给出，即旧定理代入门控过程）；有内容的是 `gatedRuntimePassIffLiveKernel`：若每个放行态都有获放行的后继，放行当且仅当门控下可达的每个状态审计安全且还能走——对原过程的全称闭合 `hClosed` 换成了存在性的不阻塞条件；`gatedRuntimeDeadEnd` 说明这个条件去不掉。18 个审计记录的布尔字段仍是记录给的，未被核验。
- `Dao.Analysis.SurgicalQuotient`（M14）：任一随机宏观核在 `2ε < 1` 内贴近确定的微观步时，精确手术商存在（经 `surgicalQuotientExistsIff` 与 `QuotientLaw.diracQuotRelFunctional`），`ε = 1/2` 时有反例，界是紧的；零误差的 ∃ 等价只是定义层的桥；`identityQuotientFailsSpecifiedMacroLaw` 说明旧定理那种"对指定宏观核"的等价为什么不成立。
- `Dao.Learning.QuarticFlatness`：由损失 `((x²−1)² + 2(x−1)²)/12` 经 Mathlib 求导算出训练损失与 Hessian 迹，窗与旧的手写窗纤维相同；权重是为复现旧窗的纤维而选的唯一一组，分裂本身来自损失不依赖 θ₁。
- `Dao.Analysis.CommutantDrain`：环境重置前后的两态在局部偏迹窗下是纤维分裂，任何只看局部偏迹的判据都定不了环境见证（薄：Core 一步作用在已算出的等式上）。
- `Synthesis`、`Probability` 里原地改证：`memSelfGenIffPpe`、`winningBeliefIffSafePolicy` 两向都经 Core（新桥 `winningBeliefIffCoreGfp`，共用证书 `synthPolicyClosedLoopCert`），`zeroTvReadoutSplitGeneral` 经 `agreeRefutesClosedCert`。

**旧定理的去向**（`rank13/classification.json` 中带 `class_before_wave2` 的 7 行）：转为辨认 4 条（`memSelfGenIffPpe`、`winningBeliefIffSafePolicy`、`zeroTvReadoutSplitGeneral`、`oodFlatnessFiberSplitWall`）；原样保留、接核版本以新名字落下的 3 条（`runtimePassRefinesKernelViability`、`commutantDrainBlindToLocalWitness` 记独立，`liftTwoZeroEpsRecoversExactQuotient` 记拼接）。

**读数**（读过的 186 条）：辨认 21 → 25，差一步 7 → 0，独立 89 → 91，拼接 25 → 26，提升 2，副本 35，名义 7。公开的 144 条里由证明接上的 15 → 18（Rank 1：5 → 7，Rank 2：8 → 9，Rank 3：2 → 2；Rank 3 的连接在新模块 `GatedRuntime` 里）。这份分类里已没有"差一步"；Rank 3 的下一件仍是 M13。

**检验**：各线在自己的 worktree 里构建了所动模块；集成分支上跑了一次四个秩的汇合构建、`Dao.Test.Axioms` 的构建（新加的公理检查见该文件）与架构门。`lake test`、`core-isolated` 构建、论文行号锚点刷新留到阶段末；`formal/README.md` 的模块清单两批都还没更新，留给阶段末的全仓改写。
