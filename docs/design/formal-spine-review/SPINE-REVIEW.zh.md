# 形式化主干（`formal/Dao`）独立审阅与重构方向

> **定日历史快照（`2026-12-11`，重构前审阅，路径冻结、正文存史）：** 现役重构后形式主干、自动模块清单、7 章数学导读与对齐总账请见 [`formal/README.md`](../../../formal/README.md)、[`formal/INDEX.md`](../../../formal/INDEX.md)、[`docs/KERNEL.zh.md`](../../KERNEL.zh.md) 与 [`docs/LOOP.md`](../../LOOP.md)。

> **状态：审阅记录与方向稿；尚未实施任何改动。** 2026-12-11，审阅对象是 `main` 的 `802c0538b7`；到 `e25b44c1d2` 为止 `formal/` 与 `docs/{KERNEL,ONTOLOGY-100,BREAKTHROUGH}.zh.md` 没有变动。
>
> **怎么来的。** Ren 问了三件事：《文》之外的形式化证明是否已经优雅、结构最优；所有结果是否真的互相贯通；它的表示（representation）如何。两路独立地读同一棵树，互相看不到对方的结论：
> - 一路是八个只读的 Opus，各读一片（Core 三片、Analysis 两片、Learning、Alignment 与守卫、讲述对照 Lean），外加一份从已编译环境抽出的声明级依赖图；
> - 另一路是 Codex Astra（ultra），自带子代理。
>
> 本稿由 Fable 综合。第 1–7 节是发现；第 8 节是第一轮共同思考的结论；**第 9 节是第二轮对第 8 节的攻、建、查，凡与第 8 节冲突处以第 9 节为准**；第 10 节是"子即核"的精确陈述、中心表述拟稿与全仓改动清单；第 11 节是"在一扇窗上求优"的草稿回合。**阶段 1 已开始落库**：第一笔是 `dbc4101949`（`chaoticFiberSplitRefutesCert` 改为对其孪生的应用并摘掉重复的标签）。
>
> **证据的地位。** 没有跑构建或测试；`lake build`、`lake test` 与公理扫描当天已另行通过（[`docs/REVIEW-2026-12-11.md`](../../REVIEW-2026-12-11.md)），所以"能不能编译、有没有 sorry"不是这里的问题。下文每条事实标一种地位：
> - 〔机械〕：对已编译环境的计数，可用 [`tools/`](../../../history/design-archive/formal-spine-review/tools/) 重跑；它只说明谁引用了谁，不判断陈述强弱；
> - 〔读码·已复核〕：读者读到，综合时又对着源码核过；
> - 〔读码〕：读者读了陈述和证明并给了位置，综合时没有逐条复核；
> - 〔手推·已复核〕／〔手推〕：从定义手工推出的反例，前者综合时重推过；
> - 〔论证〕：提出的重构或新定理，还不是 Lean 证明；
> - 〔开放〕：还不知道。
>
> 九份原始报告原样留在 [`reports/`](../../../history/design-archive/formal-spine-review/reports/)，每条发现的 `路径:行号` 以它们为准。

---

## 1. 结论

**作为"零公理核心、无 sorry、机器核过的条件数学库"，它过关。按三个问题的标准，它都还没到。** 两路独立得出同一个判断。

1. **结构不是最优。** 真正的内核很小、很好：`Process`/`Trace`、`Closed`/`FiberSplit`、`Gfp`/`ViabilityKernel`、`ParamIndep`。围绕它的大量内容是同一内核的重复包装：改名、投影、把互不相干的引理并排放进一个合取。
2. **贯通是星形的。** 许多模块都连到那个内核，辐条之间很少互连；若干被称作"桥"的定理，证明并不经过它声称连接的东西；四柱之间的连接是弱的：把四柱放在一起的形式对象只有 `CoupledZiWeb` 一个，而"四柱必然出现"没有任何定理。
3. **表示：原语好，名字和讲述超出陈述。** 少数几处讲述不只是讲大了，而是有反例。

同样要说清楚的是它**有**什么：一批不平凡、陈述得当、位置正确的结果（第 4 节），以及一处真实的、形式化的统一——两条不可推边界都是 `Closed` 几何的特例（第 5 节 M1）。

---

## 2. 机械证据：声明级依赖图

从已编译的环境抽出每个 `Dao.*` 常量在类型和证明里引用的 `Dao.*` 常量，把辅助常量折回母声明，得到 3,726 个主声明（1,769 条定理，1,957 个定义、结构与字段）。〔机械〕

| 量 | 数 | 读法 |
|---|---|---|
| 模块内"定理用定理" | 1,641 次 | |
| 跨模块"定理用定理" | 784 次 | 其中 Rank 0 内部 294，Rank 1→0 仅 52，Rank 2→1 为 90，Rank 3→2 为 10 |
| "定理用定理"图的连通分量 | 284 个，最大 1,290 | 跨出单个模块的分量只有 5 个 |
| Core 模块没有任何上层秩使用 | 11 / 22 | `AdaptiveHorizons`、`CausalPosetAndFeedback`、`CompoundDynamics`、`CoproductAndCovering`、`DifferentialRing`、`ImpermanentBecoming`、`IntersubjectiveField`、`GroupFactorization`、`ScaleUnit`、`SituationOperator`、`Witnesses`（末者是终端，本该如此）；前七个连别的 Core 模块也不用 |
| 上层证明落到任一 Core 定理的比例 | `Probability` 3/70，`Synthesis` 1/144，`Dynamics` 3/39，`Operational` 22/131，`QuantitativeLift` 14/66，两个 slice 0 | Rank 1 基本是独立的 Mathlib 库 |
| 被 Rank 2/3 证明引用的 Rank 1 定理 | 45 条 | 约 28 条是私有 `eucDot`/`eucNorm` 的基本引理 |
| 被上层证明引用的 Core 定理 | 86 条 | 前两名是 `soundPrefixMonitorPassesBad`（11 个模块）和 `ParamIndep.cannotEntail`（8 个），即各模块的边界副本 |
| 声明层面零使用的 import | 45 / 230 | 不少只为挂 `@[refines X]` 而引入 |
| `@[refines]` 链接 | 109 条：69 直接引用目标，11 间接，29 无路径 | 29 条里 12 条与目标没有任何共同定义；`Meta.lean` 只解析目标名字，无人检查链接的数学内容 |
| pillar 定理 | 208 条（P1 89，P2 60，P3 31，P4 28） | 30 条的证明不用任何 Dao 定理；92 条被后续声明用到 |
| 与其余完全不连通的岛 | `QuantumExactSlice`（87 个声明，整个文件）、`DifferentialRing`（56）、`Composition` 的 `CommMonoid` 段（51）、`CoproductAndCovering` 的 Heyting 段（35）、`CausalPosetAndFeedback`（两段，21 + 8） | |

被最多模块使用的声明就是实际的内核：`Observation.Closed`（27 个模块）、`Unfolding.Process`（17）、`Persistence.ViabilityKernel`（17）、`Observation.FiberSplit`（16）、`Persistence.Gfp`（16）、`Boundaries.ParamIndep`（13）。

重跑方法：在 `formal/` 下 `lake +leanprover/lean4:v4.30.0-rc2 env lean ../history/design-archive/formal-spine-review/tools/depgraph.lean`（只读已编译的 olean，约半分钟，不触发构建），再在输出目录运行 `tools/analyze.py`。当天的完整输出在 [`tools/analysis-2026-12-11.txt`](../../../history/design-archive/formal-spine-review/tools/analysis-2026-12-11.txt)。

---

## 3. 发现，按种类

每类只列最要紧的实例；完整清单见各报告。

### 3.1 讲述有反例或状态词有误

| 位置 | 讲述 | 实际 | 地位 |
|---|---|---|---|
| `Witnesses.twoLakeFishery`；`KERNEL.zh.md` §3 第 1 条 | 只看 `store` 分不出死活 | 分裂对里 `fisheryBad = (0,1)` 不满足 `source + store = 3`。在可行集上 `2 ≤ source ↔ store ≤ 1`，存在只读 `store` 的精确证书 | 〔手推·已复核〕 |
| `BREAKTHROUGH.zh.md:35`（及英文版 `[proved]`） | Lean 核心证明了变化、演进、有限切面"必然涌现"四柱 | 没有这样的陈述。反例：两个布尔坐标、翻转第一个、观察第一个，系统在演进、有耗散、观察有损，而依赖被观察位的存续谓词可精确判定，其余三柱的阻障都不出现 | 〔读码·已复核〕〔手推〕 |
| `ONTOLOGY-100.zh.md:30`、`:41` | 范畴骨架 `[模内已证]`；14 枚原子删一即不可约 | Lean 里没有 Grothendieck 构造、纤维化或伴随三元组；独立性只有四个有限反模型（`GroupFactorization.lean:709–761`） | 〔读码·已复核〕 |
| `ONTOLOGY-100.zh.md:81` | 闭合律与存续核沿 `属` 迁移，"当且仅当"回读写隔离 | `writeIsolatedIffEquivariant` 的 iff 是单步交换。反例：`Bool` 上恒等嵌入，子系统翻转、环境停顿；每条子系统闭合律都迁移，单步方格却不交换 | 〔读码·已复核〕〔手推〕 |
| `BREAKTHROUGH.zh.md:46`；`driftExceedsSignalErasesDetectionPower` | 漂移达到 η\* 时"检验力归零" | 定理只说被放缩的单步对数增长变号。反例：零假设为公平硬币、备择恒出 `true`，"T 次全真才报警"功效为 1、虚警 2^(−T)，与 η 无关 | 〔手推·已复核〕 |
| `wellMixedCostlyPunisherCollapse` 的原注释 | `xP < cPun/(cPun+kPun)` 被称为精确阈值 | 原式只给充分条件。纯 (D,P) 下 `π_P − π_D = (kPun + cPun − cCoop)·xP − cPun`。执行成本为正时，只有 `kPun > cCoop` 才有[内部交点](../../../formal/Dao/Alignment/Quantitative/CoGovernance.lean#L661)。[等号和无交点](../../../formal/Dao/Alignment/Quantitative/CoGovernance.lean#L639)另证 | 初审手推。12 月 13 日已修正并在 Lean 核验，[反例与后续用途](../../../history/explorations/direction-review-20261216/WHAT-MUST-SURVIVE-2026-12-12.zh.md#cost) |
| `Probability.klDiv` | KL 散度 | 实数 `log 0 = 0`，对立的两个点质量得 0，标准 KL 为 ∞；有用的结果都另带绝对连续假设 | 〔读码·已复核〕 |
| `Arithmetic.residualStackUniformFloor` | 残差叠的一致下界 | `LipBound k m f` 在整数上取相邻点即得 `k·|Δf| ≤ m`；`m < k` 时 `f` 为常数，每层是平移，整叠是平移；总预算取等时下界为 0 | 〔手推·已复核〕 |
| `formal/README.md:78`；`Mechanistic.lean:65` | `rankOneOrthComp` 下"精确下降 `1 − c²`" | 保留的平方范数是 `1 − c²`，损失是 `c²`（早先评审已指出，仍在） | 〔读码·已复核〕 |
| `ONTOLOGY-100.zh.md:99`；`zenoDyadicDrawInfiniteRunWitness` | 有限步竭尽"必须"依赖一致正耗 | 一致正耗是充分条件。交替取 1 与 2^(−(k+1))，下确界为 0 而部分和无界 | 〔手推〕 |
| `ScaleUnit.ambBind` | "monadic bind" | 容量 2 时不满足结合律（一侧溢出，一侧得空表） | 〔手推〕 |
| `ucThresholdRevocationAndCoGovBoundaries` | UC、信息论安全 | 实数上一次多项式的重构与单份相容性；没有分布，没有协议 | 〔手推〕 |

### 3.2 陈述弱于名字和 docstring

- **`验 ⊭` 在 Core 的版本缺一半。** `Boundaries.soundPrefixMonitorPassesBad` 的陈述是：两条轨迹共享前缀、好的那条满足 `TailProp`、监视器对满足者不报警，则对另一条也不报警。`tBad` 未被假设为违例，"对每个 T 都存在这样一对"不在 `Boundaries` 里。完整的陈述（对每个 T 构造 T+1 处翻转的轨迹）在 `ℕ → Bool` 上被各模块各证一遍，与所在模块的对象无关；`Mechanistic.mechanisticPrefixNeverCertifies` 是其中最一般的一份。〔读码·已复核〕
- **`独 ⊭` 的旗舰不是最锋利的那条。** `ParamIndep.notEntails` 是两行引理；同文件的 `ParamIndep.entailsIffUniversal`（可满足的、与参数无关的律蕴含 `Target` 当且仅当 `Target` 处处成立）才是精确陈述，且没有 pillar 标签。〔读码·已复核〕
- **`openLocusNotSilentUpgrade`** 的 `_hOpen : base u₁ = .openLocus` 未被使用，`base` 不进入结论。〔读码·已复核〕
- **`ziComposeEmergesMacroZi`（唯一同时以 P1–P4 为前提的定理）。** `toMacroZi` 把 `GlobalSection W.atlas` 直接写进 `step` 和 `guard`；P4 是原样返回的 `Nat` 比较；宏观通道是自由字段。真正做功的有三件：上界耗散的求和（`Persistence.Network.pooledLe` 的模式）、逐点下界留存律的求和加消去与净补给以守住底线、以及由纤维同余和截面构造约化更新。它**没有**推出的是"带可用动作的宏观过程是联合过程的精确观察"（见 8.2）。在它自己的 P2 失败网里，`(1,3)` 走到 `(0,2)` 后无步可走，却仍在"安全盆"里：这里的存续是不变性，不是持续运行。〔读码·已复核〕〔手推〕
- **`macroZiBoundedRehearsalSection`（P4）**：一个手工宿主上的六支合取，容量界来自假设 `LinWithinHeadroom`；`BREAKTHROUGH.zh.md:49` 说它证明了工作记忆内生于宏观子。〔读码〕
- **`equivHomFactorizesGuiQiShu`（"第一同构"）**：八个合取支全是 `rfl`、`Iff.rfl` 或 `Subtype.ext`；群不出力，`KerG` 与 `KerRel` 没有关联。它是函数的像分解。〔读码·已复核〕
- **`conditionalSpacetimeWindow3Plus1`**：`(t = 1 ∧ d ≤ 3 ∧ 3 ≤ d) ↔ (d = 3 ∧ t = 1)`，`omega`；四条物理假设没有被形式化。**`broadcastRedundancyCoherenceDecay`**：Bessel 不等式加阿基米德性；类型里没有量子信道或对易。**`turPositiveEntropyRateFloor`**：`J² ≤ Σ·D`，`D` 是通量活动量，`FluxNetwork` 没有状态、生成元或稳态。**`threeRazorDissipativeSeparation`**：`σDiss`、`infoGain` 是自由实数，"可存续窗口"是定义 `σ ≤ w + infoGain`。〔读码·已复核〕
- **`grokkingPhaseTransitionInstantiatesCausalQuotient`**：`quotientProjectionSystem` 用给定的商 `q` 本身搭出 Core 系统（被动步 `sec ∘ q`，允许的干预定义为保 q-纤维的映射，`eval = dec ∘ q`），训练轨迹不进入该系统。它证明的是"权重衰减下读出收敛到一个预先给定的因果商"。〔读码·已复核〕
- **`runtimePassRefinesKernelViability`**：难的一半在假设 `hClosed` 里；没有抽象系统和模拟关系。审计记录的若干字段是以 Core 对象命名的裸 `Bool`。〔读码·已复核〕
- **`CoGovernance` 的三条引导定理**：给定收益式之间的不等式；没有复制子方程、轨迹或入侵分析。**`ReflectiveAgency`** 的五条：名字（Löb、逻辑归纳、SCM、寻权、自我修改）远宽于陈述。〔读码〕
- **`MultiEigenvalueEoS`**：真实的分析，但对象是一个替代映射的不动点局部稳定性，不是网络上的梯度下降；`hQSymm` 是死假设；`docs/MULTI-EIGENVALUE-EOS-TUBE.md` 说它"解决了全部四个"开放问题。〔读码·已复核（死假设）〕
- **`softmaxDobrushinRankCollapse`**：固定核的幂的 TV 混合；对角 3/4、非对角 1/4 的矩阵满足前提而每个有限幂都满秩。**`singleLayerBigramWall`**：真正的原因是没有位置信息，不是只有一层。〔读码〕〔手推〕

### 3.3 拼接合取

结论是 `A ∧ B ∧ C`，各支由早先的引理分别证明，没有任何前提让它们相互作用。

- `Mechanistic` 的六条 "Vs" 定理全部如此；例如 `entangledSurgeryParetoVsAnchoredAirGap` = `orthogonalProjectionTriangleBound` + `rankOneOrthCompSharp` + `entangledSubstrateSurgeryDilemma` 的四个投影 + 重新量化的 `airgapCutPreservesExternalPassthrough`；实向量与离散玩具、写图之间没有任何关联。〔读码·已复核〕
- `noUltimateStaticCodebook`（无假设，七条全称重述）、`relationalGenesisMasterTheorem`（十二支，需填哑元 `0`、`1` 才能取出）、`epsQuotientVilleReserveBridge`、`concreteEtaStarPhaseWitness`、`threePhaseQuotientReorganization`（把自己的一个假设原样返回）。〔读码〕
- **不算拼接的一条**：`monitorPlantEarlySavesVsBlindCollapse`。一位读者把它列为拼接；复核后撤回：两个通道从同一 `s₀`、同一耗尽轨道、同一底线与期限出发，是同一对象上的正当反事实对照。应把两条通道引理分开陈述、保留对照，并以 `sixUnitSeamLoopPlant` 示其前提可同时满足。同理，`shallowContextRefusalVsRevivalAndIclHijack` 里"同一个追加的上下文槽同时驱动注意力读出与一步梯度下降到同一目标"是真的综合，应原样抽出。
- `openMirrorNonSovereignty` 的结论含恒真式 `cut.shielded v ↔ cut.shielded v`。〔读码·已复核〕

### 3.4 重复与改名

- **同一陈述同一证明、两个名字两个 pillar 标签**：`ImpermanentBecoming.chaoticFiberSplitRefutesCert` 与 `IntersubjectiveField.emergentNodeSplitRefutesClosedCert`。〔读码·已复核〕
- **`CoverSite` 是 `HorizonAtlas` 的副本**：`horizonAtlasGlobalIffCoverGlue` 的证明是 `⟨fun h => h, fun h => h⟩`；`coverTwistHolonomyRefutesGlue`（P3）就是 `twistHolonomyRefutesGlobalSection`。〔读码·已复核〕
- **Core 后七个模块的 70 个 pillar 标签里约 27 个没有新内容**：13 个是早先定理的改名（其中 `soundPrefixMonitorPassesBad` 与 `ParamIndep.notEntails` 各 4 份），约 8 个是 `agreeRefutesClosedCert` 的 `.2.2` 投影，2 个命题恒真式，4 个有限布尔见证。〔读码〕
- **边界副本**：Learning 里 7 份前缀定理、7 份取向定理（`superpositionNotEntailsOrientation` 与 `attentionNotEntailsOrientation` 的陈述同为 `¬ (∀ d' v' : Bool, d' = true → v' = true)`）；Alignment 里各 2 份；`QuantitativeLift` 里各 1 份。〔读码·已复核（两例）〕
- **纯别名带标签**：`adamwSphericalEquilibrium := sphereNormInvariance`、`twoTimescaleRetentionTube := twoTimescaleDecouplingBound`。同一结论证两遍：正交族至多 d 个（`orthogonalRecordCapacityLeDim` 与 `orthonormalFrameCardLeDim`）。〔读码〕

### 3.5 平行原语

| 概念 | 份数 | 在哪里 |
|---|---|---|
| 可达性／轨道 | 5+ | `Unfolding.Reach`、`Persistence.relClosure`、`Observation.WriteReach`、`Composition.EdgeReach`（后两者同一归纳型），以及 `iterMap`、`paced`、`rawDrainOrbit` 等未经 `detProcess` 表达的确定性滚动；没有定理证明它们一致 |
| 迭代算子 | Core 5，Learning 8 | `iterMap`、两个同名异参的 `iterStep`、`guidedIter`、`wdTraj`、`iterEndo`、`iterScalar`、`multiEosTraj`、`historyAt` … |
| 商动力学存在 ⇔ 纤维同余 | 4 | `Observation.realizedQuotientExistsIff`、`SurgicalIntervention.GlobalActionQuotient`、`ScaleUnit.DynamicXiang`、`IsCausalQuotient` 的单步部分 |
| 写隔离／帧律 | 3 | `ModularWriteIsolated`、`ZiWriteIsolated`、`FramedAction`/`SpacelikeActions`；没有等价证明 |
| 耗散账本与网络汇总 | 2 | `Persistence.DiscreteDissipative`/`Network.pooled` 与 `Zi` 的账本/`CoupledZiWeb.toMacroZi` |
| 截面–收缩结构 | 3 | `ShuEmbed`、`OpenDimExtension` 的 (embed, proj, sectionEq)、`CarrierBijection` |
| 前缀监视器 | 3 | `Persistence` 的 `PremiseMonitor`、`Boundaries` 的 `refutes/prefixOf`、`runPrefixMonitorPassesBad` |
| 三值裁决 | 3 | `TriVerdict`、`StepVerdict`、`VetoDecision`（两个转换函数无人使用） |
| 代数与求和 | 2 / 4 | `OrderedScale` 与 `CommMonoid`；`total`、`listSum`、`OrderedScale.sum`、`totalOf`；望远镜求和证了四遍 |
| 距离世界 | 2 | `Probability.tvDist`/`tvDistDpi` 与 `Operational` 的单纯形 `baseDist`/`baseSeminormDpi`；二者相等但没有定理 |
| Markov 表示 | 3 | `FinKernel`、`FiniteChain`（只被同文件的 `conductanceSurvivalLower` 一族使用）、`birthDeathHitTime` 的隐式速率 |
| 树上期望 | 3 | `Synthesis` 的 `treeExp`、`leafWeight/alarmProb`、`horizonReturn` |
| 压缩半径不变 | 手证 5 遍 | Core 已有 `ContractiveSublevel`/`ScaleTube`，全库无一实例 |

### 3.6 名义链接与放错位置

- **`@[refines]` 的 29 条无路径链接**，包括 `baseSeminormDpi → dpiScaleComp`（真正的连接在 31 行之后未加标签的 `baseDistCompDpi`）、`softmaxDobrushinRankCollapse → dobrushinContraction`（重证了已有的归纳）、`ziCoherenceIffYunNoSplit → agreeRefutesClosedCert`、`hierarchicalCompressionBeatsFlat → ziComposeEmergesMacroZi`（纯算术对一个动力学定理）。〔机械〕〔读码〕
- **ε = 0 收回 Rank 0 差一步。** `epsZeroRecoversExactQuotient` 与 `liftTwoDiracEpsZeroIffCommuting` 是真的收回；手术商的 `KDo` 是自由参数，没有绑到 `M.stepOf`，Rank 0 的 `ModularSurgicalQuotient`、`GlobalActionQuotient`、`ModularWriteIsolated` 在 `QuantitativeLift` 里出现 0 次。纤维分裂与存续没有 ε 版本。〔读码·已复核〕
- **不属于理论主干的内容在 Core 里**：`SituationOperator` 约六成是 JSON 线格式的镜像（其余五个模块只用到它的 `CarrierBijection` 和一个 `<`）；`CoproductAndCovering` 里约 865 行是《文》的焦点解析器正确性；`Arithmetic` §5 是残差网络不等式；Bezout/CRT 在 `Composition`。`ScaleUnit` 是五个文件，`CoproductAndCovering` 是七个，`Composition` 是七个互不相干的主题，`Synthesis` 是四个。〔读码〕
- **孤岛**：`DifferentialRing`（正确的自动微分与符号链式法则，无人使用，`DiffRing` 从未实例化）；`QuantumExactSlice`（除一条一般引理外全是固定小矩阵计算；CHSH 算出 2√2 但经典界 2 没有证明）。〔读码〕〔机械〕

### 3.7 手写与 Mathlib

Rank 1–2 的工作类型是 `Fin d → ℝ` 加私有的 `eucDot`（即 `Matrix.dotProduct`）、`FinDist`（即 `stdSimplex`）、手写的正交投影、Bessel、Gram–Schmidt。约 30 条桥接引理因此存在，上层引用的 45 条 Rank 1 定理里大半是它们。确属新增的：Welch 界、Dobrushin 系数界、有限 KL 的数据处理不等式、有限 Donsker–Varadhan、基范数 DPI 与对偶。〔读码〕

### 3.8 守卫守住的和没守住的

- **守住的**：全环境公理扫描是实的；import 的秩序是实的；`core-isolated` 以构建证明了不依赖 Mathlib。
- **没守住的**：`@[refines]` 的内容；import 是否被使用；pillar 标签与 README 图谱是否一致（7 处不一致，3 处无标签）；`Test/Axioms.lean` 的模块**在场**清单漏了 `MultiEigenvalueEoS`（它的声明仍在全环境扫描之内，也有显式的公理检查），头注数目过期；`layers.toml` 列着四个不存在的前缀，若干键无人读取；零公理模块清单有三份手工副本；"只有 `Mechanistic` 可以导入 Learning"是按名字后缀执行的。〔读码·已复核（清单遗漏）〕

---

## 4. 该留作主干的结果

两路的名单几乎重合。

- **观察与分解**：`readsOffIffFibers`、`exactSummaryIffFibers`、`realizedQuotientExistsIff`、`fiberSplitIffNotClosed`、`leastOfRoom`/`optimaLackIffBounded`。
- **展开**：`projectionExactIff`、`localExactIffTraceExact`、`traceFaithfulIff`。
- **存续**：`gfpFixed`/`lfpFixed`、`kernelIffGfp`/`kernelIffCert`/`kernelStepIff`、`lfpBoxNonrecurrent`。
- **组合**：`totalSafeIffNested`、`VSimulation.absorbingRadiusTransfer`（需要一个非恒等实例）、`LinearSystem.notContradictsOfExchange`（需要实例）、`coprimePhaseHit`、`twistHolonomyRefutesGlobalSection` 与 `mobiusTricycleLocallyValidNoGlobal`、`staticShieldingIffTwoLevelClosed`、`spacelikeDisjointFootprintsCommute`、`discreteSmallGainUniformBound`。
- **开放**：`gapUnsaid`、`completeIffAlike`、`Unfolds.neverReturns` 与 `unfoldingUnfolds`。
- **因果压缩**：`minimalCausalQuotientUniversal`（在带截面的因果商中终对象；严格说还需 `qMin` 自己有截面，或把余域限制到它的像）、`coalescenceLeverageThresholdIff`。
- **下界**：`boundedDepthDagParityWall`、`boundedHopCausalChainWall`、`nflOffSampleInvolutionWall`。
- **逻辑**：`coproductNotDerivableInIpcFromNegAndProd`（五元 Heyting 代数给出 ∨ 的不可定义性）。
- **定量**：`baseSeminormDpi` 与 `orderUnitBaseSeminormEqSSup`、`quadraticSmallGain` 与 `smallGainGtOneEscapes`、`welchFrameLowerBound`、`klDivDpi`、`tvDistPushKernelDobrushin`、Donsker–Varadhan 三件、`metastableEscapeLowerBound`、`epsQuotientTStepTvBound` 与 `liftTwoDiracEpsZeroIffCommuting`。
- **序贯与博弈**：`anytimeVilleInequality`、`waldChernoffLowerBound`、`memSelfGenIffPpe`、`winningBeliefIffSafePolicy` 与 `winningBeliefClosedLoopKernel`。
- **可执行检查的可靠性**：`ratEpsQuotientCheckSound`、`ratExpPtSound`/`ratLogPtSound`/`ratKlIntervalSound`、`cutMaskAndTaintPathMutex`、`dcertBinaryArithmeticSound`。
- **学习**：`MultiEigenvalueEoS` 的 LCP 等价、能量恒等式、亚强制收缩与 ISS 定理；`loraTangentRankTwoRBound` 与 `loraRankDeficiencyFrobLowerBound`；`twoLayerInductionCopyHead`；`superpositionApproxWriteIsolatedIff`。
- **边界**：`ParamIndep.entailsIffUniversal` 及其三个必要性反模型；`prefixFactoredClosed` 与 `paramIndepIffClosed`。
- **见证**：`sixUnitSeamLoopPlant`、`privateMonitoringFiberSplitWall`、`passiveClosedNotEntailsSurgicalQuotient`、`ambientSidechannelRefutesNaiveShuTransfer`、`verticalShieldedVsLeakedSplitWitness`、`zenoDyadicDrawInfiniteRunWitness`。

---

## 5. 已有的母定理与缺的接缝

读者与 Codex 各自提出的重构在这里合并。除注明"已有"的以外，都是〔论证〕。

- **M1 经核分解（已有）。** 对 `f : U → Q`：`P` 经 `f` 分解 ⇔ `Closed (ker f) P`（`readsOffIffFibers` 加 `exactSummaryIffClosedFibers`）。`agreeRefutesClosedCert`、`fiberSplitRefutes…`、两条边界（`prefixFactoredClosed`、`paramIndepIffClosed` 已经把它们化到这里）、`extractorBlindspotWall`、各处的"墙"都是它在某个 `f` 上的实例。每条实例定理应只陈述它的分裂对，由一个推论给出"无闭证书、无解码器"。
- **M2 商动力学（已有）。** `realizedQuotientExistsIff`。`surgicalQuotientExistsIff`、`dynamicXiangExistsIffYunClosed`、`ziCoherenceIffYunNoSplit`、`faithfulScratchpadQuotientIff` 等应是它的单行推论。
- **M3 完整的有限日志边界。** 在 Core 里说一次：给定 `a ≠ b`，对每个 T 构造共享 T-前缀而其一违例的两条流，故任何健全的前缀监视器都放过一条违例轨迹；并写明它依赖"被容许的轨迹类包含这样的延续"。删掉各模块的副本。
- **M4 律迁移的充要条件（Codex）。** 对回读 `q : X → S`、环境关系 `T`、子系统关系 `R`：`[∀ P, Closed R P → Closed T (P ∘ q)] ⇔ [∀ x y, T x y → R* (q x) (q y)]`。
- **M5 存续核沿精确投影下降（Codex）。** 若每个带标签的步满足 `Q.step (q s) a z ⇔ ∃ t, P.step s a t ∧ q t = z`，则 `ViabilityKernel P (G ∘ q) s ⇔ ViabilityKernel Q G (q s)`。它把 P1 与 P2 接成一条迁移律（此前在同一对象上连起二者的是双钟监视器对照）；`ziComposeEmergesMacroZi` 应改写为它加 `Network.pooled`，并迫使"可用动作是否随观察下降"被正面回答。凡意在"持续运行"处另加不阻塞的结论。
- **M6 双侧耗散。** 补上供给侧不等式与上水平集不变性；`serialTracePreservesFloor`、`ReservePool` 的底线一半、`lateMarginBreach` 及其实数版都成为实例。
- **M7 一条仿射递推（两路独立提出）。** `e_{i+1} ≤ ρ_i·e_i + ε_i`，得 `e_T ≤ e_0·∏ρ + Σ ε_j·∏ρ`。乘积求和不等式本身已经存在（`Dynamics.lean` 里对 Grönwall 的封装，连同取等定理）；新工作是在每处应用里推出单步缺陷。ρ = 1 给出今天的 `T·ε` 界；ρ < 1 给出一致界与吸收半径；它收掉 `rmsTrackingBallInvariant`、`twoTimescaleDecouplingBound`、多步 Dobrushin、`tvDistIterKernelBound`、`storageExpDecayRun` 五处手证，并让 `ContractiveSublevel` 第一次有实例。
- **M8 `tvDist` 即单纯形的基范数距离**；`tvDistDpi` 成为 `baseSeminormDpi` 的推论。
- **M9 一条受控安全的最大不动点定理。** APS 自生成集、信念综合、Core 的 `kernelIffGfp` 是它的三个实例。
- **M10 一条帧律。** 带 lens 律的通道状态与读写足迹：写集之外的读出不变；Bernstein 不相交的动作交换。三份写隔离并为一份。
- **M11 和乐的逆命题。** 对沿连通重叠图双射传输的图册：整体截面存在 ⇔ 基点处有被每个回路的和乐固定的值。现有定理是 ⇒ 一半。
- **M12 P3–P4 的接缝。** `BoundedRankChain.stabilizes` 对 `Unfolds.neverReturns`：开放展开不容许**能探测每次严格增长的**有界秩表示（常值秩是无此限定时的反例）。
- **M13 Rank 3 的一条真综合（两路独立提出）。** 让注意力权重 `w_N` 进入观测律 `P_i = (1 − w_N)·B + w_N·Q_i`；由 KL 的联合凸性，Wald 下界按 `1/w_N` 增长。改变干扰项数目就改变了检测证明的输入。
- **M14 ε-手术商对着 Rank 0 陈述。** 取 `KDo` 为 `M.stepOf` 的 Dirac 核，证零误差谓词等价于 Core 的 `ModularSurgicalQuotient`。

---

## 6. 两路对照

| | Opus 八读者与依赖图 | Codex Astra（ultra） |
|---|---|---|
| 方法 | 逐文件读完全部陈述；机械计数 | 选择性阅读，手工构造反例 |
| 独有的发现 | 重复、改名、平行原语、孤岛、名义链接、守卫漂移的清点；Mathlib 对应物 | 讲述**有反例**的几处（渔场、律迁移 iff、检验力、KL、整数刚性、精确阈值、Zeno、结合律） |
| 对结构的态度 | 主张删并：Core 后七个模块可并为三个；`SituationOperator` 与解析器移出 | 较保守：四秩保留；主合取移到图谱；保留仅含 import 的入口以便迁移；双语词汇保留并加常规数学注 |
| 独立一致 | 四柱统一在标签与文字里；Rank 3 是拼接；Core 的 `验 ⊭` 弱于讲述；ε = 0 在手术商处差一步；grokking 桥用给定的商搭系统；M7 与 M13 | 同左 |
| 总判词 | 条件数学库过关；三条标准未到 | "通过了条件数学库的标准，没通过它自己公开讲述设定的更高标准" |

Codex 自述 Rank 0–2 是选择性阅读；Opus 读者对若干长证明只读了陈述。两路都没有运行 Lean。

---

## 7. 与并行工作的关系（2026-12-11 上午）

- **Wen-Core 移植线正在把 Lean 锚点逐条移进《文》。** 已移植的包括 `noUltimateStaticCodebook`、`properTimeReverseTriangle`、trilemma、`anchoredCouplingSurvivesVsUnanchoredStripped`、`monitorPlantEarlySavesVsBlindCollapse` 等；它在等 `residualStackUniformFloor`。它自己决定不移植各模块的边界副本，理由与本稿 3.4 一致。**主干里每一条拼接或改名的定理，移植时都被复制第二份；主干的重构与移植的顺序需要一起定。**
- **One-Wen 统一稿**（[`../wen-unification/ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md)，研究稿）要让每句《文》只有一个确定的意思。
- **长程方向（Ren，同日）：证 → 懂 → 说。** 一段话是在境里走的一条路：立境，借理，得结论。一条道理是"理 + 它成立的境"；用一条理就是辨认——给出当前的境如何满足该理所要求的境；懂是能从一句话重建它的境、知道换掉一个前提时哪一步断；说是给定一个境，找出在其中成立而最值得说的那条理。

---

## 8. 第一轮共同思考（两个 Fable 与 Codex）：结论与裁决

三位各想一个问题，互相看不到对方：一位 Fable 想"为证 → 懂 → 说的长程，主干现在该怎么立"（[`round1/02-fable-architecture.md`](../../../history/design-archive/formal-spine-review/round1/02-fable-architecture.md)），一位 Fable 想"四柱背后真正成立的定理是什么"（[`round1/03-fable-pillars.md`](../../../history/design-archive/formal-spine-review/round1/03-fable-pillars.md)），Codex 接着上一轮挑另一侧的错、把接缝定理写成 Lean、并排出与移植线的先后（[`round1/01-codex-astra-ultra.md`](../../../history/design-archive/formal-spine-review/round1/01-codex-astra-ultra.md)）。这一轮允许对单个草稿文件做 Lean 检查。

**本节的证据地位。** 〔草稿已核〕指：陈述与证明在 [`round1/lean/`](../../../history/design-archive/formal-spine-review/round1/lean/) 的草稿文件里，对着 `main` 已编译的 `Dao.Core` 检查通过，综合时重跑过；它们**不在 `Dao` 库里**，没有过架构门，也没有进公理扫描。除注明者外，草稿里的定理 `#print axioms` 为空。

### 8.1 三处独立的汇合

1. **P1 与 P2 是同一个算子用在两种关系上。** 两位 Fable 各自得到，Codex 的 M5 是二者之间的迁移律。定义 `Kernel R G := Gfp (guardBoxOp R G)`，即"`G` 之内对 `R` 闭的最大部分"。取 `R` 为同纤维得 `BestSound`（观盲），取 `R` 为步进得 `ViabilityKernel`（存续）。两个等同库里都已证过，但没有一条定理同时用到两种关系。
2. **律迁移的充要条件是路径条件。** Codex 的 `m4` 与架构 Fable 的 `lawTransferIffPathSim` 是同一陈述，各自证出。〔草稿已核〕
3. **存续必须带上"还能走"。** `ViabilityKernel` 是不变核，卡死在守卫之内的状态也在其中。两位各自指出，并各自给出同一修复：守卫取"`G` 且有步可走"。

另有三点一致：境不应做成 Lean 里的一等对象；"最值得说"不属于证明核；移植应先取母定理。

### 8.2 现在有 Lean 草稿证明的

**一个核（K0）。** 〔草稿已核〕[`round1/lean/arch-MotherA.lean`](../../../history/design-archive/formal-spine-review/round1/lean/arch-MotherA.lean)

```lean
def Kernel {S : Type u} (R : S → S → Prop) (G : S → Prop) : S → Prop := Gfp (guardBoxOp R G)
theorem kernelIffReach (R) (G) (s) : Kernel R G s ↔ ∀ t, relClosure R s t → G t
theorem kernelIffCert (R) (G) (s) :
    Kernel R G s ↔ ∃ K : S → Prop, K s ∧ (∀ a, K a → G a) ∧ Closed R K
theorem kernelUnionIffCert (R₁ R₂) (G) (s) :
    Kernel (fun a b => R₁ a b ∨ R₂ a b) G s ↔
      ∃ K : S → Prop, K s ∧ (∀ a, K a → G a) ∧ Closed R₁ K ∧ Closed R₂ K
theorem kernelKerIffFibre (q : S → Q) (G) (s) :
    Kernel (fun a b => q a = q b) G s ↔ ∀ t, q s = q t → G t
theorem reachIffRelClosure (P : Process S A) (s t : S) : Reach P s t ↔ relClosure (stepRel P) s t
```

**透过一扇窗能签发的最好的存续证书（U1）。** 〔草稿已核〕[`round1/lean/pillars-Joint.lean`](../../../history/design-archive/formal-spine-review/round1/lean/pillars-Joint.lean)。把"在纤维内跳"作为一种额外的步加进过程，取它的存续核：

```lean
def JointKernel (P) (q) (G) : S → Prop := ViabilityKernel (withJumps P q) G
theorem jointKernelCert : ViabilityCert P G (JointKernel P q G) ∧ Closed (Ker q) (JointKernel P q G)
theorem jointKernelLargest (cert : ViabilityCert P G K) (hCl : Closed (Ker q) K) : ∀ s, K s → JointKernel P q G s
theorem exactReadableCertIff :
  (∃ c : Q → Prop, ∀ s, c (q s) ↔ ViabilityKernel P G s) ↔ Closed (Ker q) (ViabilityKernel P G)
```

**观盲的精确触发条件（U2）。** 〔草稿已核〕

```lean
def ReachLift (P) (q) : Prop :=
  ∀ s t, q s = q t → ∀ t', Reach P t t' → ∃ s', Reach P s s' ∧ q s' = q t'
theorem reachLiftIffReadableKernelsClosed :
  ReachLift P q ↔ ∀ g : Q → Prop, Closed (Ker q) (ViabilityKernel P (fun s => g (q s)))
```

也就是：**每个可读守卫的存续核都可读，当且仅当可达性沿纤维提升。** 这是"有损观察何时真的致盲"的精确答案，也是 3.1 里那个反例（两个布尔坐标）不致盲的原因。

**律迁移与核的下降（K2，即 M4、M5）。** 〔草稿已核〕[`round1/lean/codex-Spine.lean`](../../../history/design-archive/formal-spine-review/round1/lean/codex-Spine.lean)、`arch-MotherA.lean`

```lean
theorem m4 (q : X → S) (T : X → X → Prop) (R : S → S → Prop) :
    (∀ p : S → Prop, Closed R p → Closed T (p ∘ q)) ↔ ∀ x y, T x y → relClosure R (q x) (q y)
theorem m5 (P : Process X A) (Q : Process Z A) (q : X → Z)
    (h : ∀ s a z, Q.step (q s) a z ↔ ∃ t, P.step s a t ∧ q t = z) (G : Z → Prop) (s : X) :
    ViabilityKernel P (G ∘ q) s ↔ ViabilityKernel Q G (q s)
theorem kernelPullbackIff (P : Process S A) (Q : Process S' B) (q : S → S') :
    (∀ G s, ViabilityKernel Q G (q s) → ViabilityKernel P (fun c => G (q c)) s) ↔
      ∀ s t, Reach P s t → Reach Q (q s) (q t)
theorem kernelPushforwardIff (P : Process S A) (Q : Process S' B) (q : S → S') :
    (∀ G s, ViabilityKernel P (fun c => G (q c)) s → ViabilityKernel Q G (q s)) ↔
      ∀ s r, Reach Q (q s) r → ∃ t, Reach P s t ∧ q t = r
```

`m5` 不需要满射、截面、有限性。`ONTOLOGY-100.zh.md:81` 该用的词是**可达**：环境的一步可以投影到子系统的零步或多步。`writeIsolatedShuTransfersLaw` 不需要 `emb` 也不需要收缩，只凭回读即可在每个环境状态迁移。

**宏观子的反例与修复。** 〔草稿已核〕`codex-Spine.lean`。把 `stageOneWeb` 的 `allowed` 改为依赖第二坐标（`gatedWeb`），原来的 `ziComposeEmergesMacroZi` 照样成立，但 `(false,true)` 与 `(false,false)` 宏观观察相同而动作 `false` 只在前者可用，所以不存在满足 `m5` 前提的宏观过程。修复后的 `webBasinDescends` 多一条假设"可用动作在宏观纤维上一致"（`hAllow`），结论是联合状态的安全盆等于**被观察过程**的存续核。

**完整的有限日志边界（M3）。** 〔草稿已核〕`codex-Spine.lean`、`arch-MotherA.lean`

```lean
theorem m3 {A : Type} (a b : A) (ab : a ≠ b)
    (D : (Nat → A) → Prop) (good : D (fun _ => a)) (extend : ∀ T, D (late a b T)) (T : Nat)
    (alarm : List A → Bool)
    (sound : ∀ x, D x → (∀ n, x n = x 0) → alarm (tracePrefix x T) = false) :
    ∃ x, D x ∧ (∀ n, n ≤ T → x n = a) ∧ x (T + 1) = b ∧
      (¬ ∀ n, x n = x 0) ∧ alarm (tracePrefix x T) = false
theorem noSplitGivesExactPrefixCert (prefixOf : Tr → Q) (D TailProp : Tr → Prop)
    (hNoSplit : ∀ s t, D s → D t → prefixOf s = prefixOf t → (TailProp s ↔ TailProp t)) :
    ∃ clf : Q → Prop, ∀ s, D s → (TailProp s ↔ clf (prefixOf s))
```

`D` 是被容许的轨迹类。两条合起来给出 `验 ⊭` 的精确范围：**它恰好在"被容许的轨迹类对每个 T 都有前缀分裂"之处成立**；没有分裂时反而存在精确的前缀证书。各领域的应用因此只剩一个真义务：拿出该对象**自己的**两条轨迹（`m3Split`）。

**其余。** 〔草稿已核〕带定义域的分解 `readsOffOnIffFibers`（渔场的问题正是 `FiberSplit` 没有定义域参数）；`factorsThroughSectionIff`，`realizedQuotientExistsIff` 是它的一次应用；比较引理 `comparison`/`comparisonAbsorbing`；`floorInvariantByDual`（M6：底线不变就是 `neutralPairInvariant` 用在反序标尺上，供给侧"只差一个定义"）；`openUnfoldingNoBoundedRank`（M12，带"秩能探测增长"的前提）；`globalSectionIffFlatStaticXiang`（P1×P3：整体截面存在 ⇔ 某族局部截面在"忘掉图块"这扇窗的纤维上闭）；`gapUnsaidViaHolonomy`（取 `same := Eq` 时，Lawvere 间隙是和乐定理的单图块情形）；带进展的核 `liveKernelDescends`、`gluedLiveKernelIff`、`mobiusWebSafeDeadlock`（每个单元、每一对都能走，三者合起来不能）；`brokenPillarTwoSafeDeadlock`。`pillars-Open.lean` 的两条计数引理和 `arch-UnitC.lean` 的两处真值检查用了 `omega`，依赖 `propext` 与 `Quot.sound`，进 Core 前需改写。

**一条每个前提都做功的充分性定理（U4）。** 〔草稿已核〕[`round1/lean/pillars-Pipeline.lean`](../../../history/design-archive/formal-spine-review/round1/lean/pillars-Pipeline.lean)：精确投影（P1）、底线不变（P2）、底线之上总有步（P3）三条前提，推出联合过程与宏观过程各自"底线且能走"的存续核。**对它的保留见 8.5。**

### 8.3 四柱：现在能说到哪里

- **真的：** 一个三元组（过程、观察、守卫），其上两种关系（窗、步）与两种操作（合、展）。P1 与 P2 是同一算子在两种关系上；P3 与 P4 是两种操作；两条边界是 P1 的特例。六个两两接缝里五个是带前提的真定理（P1×P2：U1、U2、K2；P1×P3：粘合即纤维上的闭；P3×P4：间隙即单图块和乐、秩对展开；P1×P4：有内容的形式是最粗的可运行细化，即 `minimalCausalQuotientUniversal`；P2×P3：汇总与死锁）。
- **一种分类：** 一个状态得不到证书，当且仅当一条由"步"和"纤维内的跳"组成的路径到达破线或卡死的状态。跳是 P1，破线或饿死是 P2，冲突是 P3。这是三柱四因；P4 不在其中，因为它量化的是对一族自指读数而言的目标。
- **假的或没有支撑的：** "变化、演进、有限切面必然涌现四柱"；"四条正交母柱"；"三柱缺一必败"（缺 P2 时每条运行都停，起点却仍可在盆里；缺 P3 时盆为空只因图册被写进了守卫）。每柱的阻障各有自己的触发条件：P1 目标性质在某条纤维上分裂；P2 净耗有一致正下界而无补给；P3 一条传输无不动点的耦合回路；P4 读数族以所读载体自身为指标。
- **几个数：** 14 枚原子、4 律、3 母属是同一份签名的三种分组；4 柱是对定理的分类。律与柱之间没有双射（`衡` 没有对应的柱，`境` 同时承载 P1 与 P3）。
- **没定的：** 是否存在以 P4 为做功前提的对称四分量定理（没找到，有理由而非不可能性证明）；U1、U2 能否提升到"会选动作"的单元（交替算子，M9）；"持续运行"的核何时可读的精确条件。

### 8.4 单元该是什么（为证 → 懂 → 说）

- **Lean 已经有这套演算。** 境是一串载体与前提（telescope），理是其上 Π 类型的项，辨认是应用（参数表就是那张映射），缺什么是 `apply` 之后剩下的目标。审阅的每类毛病都是库绕开了它的地方：该是应用处用了标签，该是复合处用了合取，一个见证用了两个载体，该是逆命题处用了文字。
- **单元是"带最小境的定律 + 被检查的链接"，不是一个新的记录类型。** 默认仍是普通定理；境只有在被共享、被实例化、被映射时才起名，而且是显式载体上的小的 Prop 值混入，不用类型类。把境做成 Lean 对象等于造第二套逻辑；"道理从不是一句裸的话"对讲述成立，对 Lean 定理不成立。
- **派生结果分五种：** 子律（至少构造了母律的一个前提）、见证（一个载体上的闭项）、反模型（陈述由母律生成："前提 i 不可去"）、接缝、无标签别名。
- **`@[refines]` 换成从证明项检查的 `@[instance_of M]`：** `M` 确实被应用，且不是每个前提都原样传过。`@[pillar]` 只留在母律上，其余声明的柱由它所到达的母律推出；或如 Codex 所说，降为编辑性的检索面，与"一般定律／特化／见证／反模型／拟议的类比"并列。原型已在真实声明上跑通（[`round1/lean/arch-MetaB.lean`](../../../history/design-archive/formal-spine-review/round1/lean/arch-MetaB.lean)）：找出 `agreeRefutesExactClassifier`、`noCutImpliesSelfRefitClosureWall` 是纯别名，`ziCoherenceIffYunNoSplit`、`ziComposeEmergesMacroZi`、`endogenousSigmaGenesis` 的 `@[refines]` 目标根本没被应用。原型的限度：只看顶层前提，作为命令而非属性处理器运行。
- **合取何时是定理：** 当它是伪装的等价式，或是一个概念的展开；否则是定律的乘积，应拆开。真正的综合是**复合**：两个机制作用在同一个带类型的载体上；结论各支由前提连成一组；每个机制的关键前提各有反模型说明去掉它结论就失败。机械的一半可以自动算（前提连通分组）；门应当标记而不是拒绝，因为同一对象上的对照（双钟）也会分成两组。
- **懂需要每条公开定律带上：** 最小的境；每个前提的地位（锋利且有反模型／仅构造性需要／为方便／未定）；每个蕴含的逆向地位；一个闭的见证；它的链接。"用到"不等于"必要"（`lateMarginBreach` 的 `hInit` 在证明里用了却不需要），所以两样都要：机械的"用到了什么"和带反模型的"缺了会怎样"。从已编译环境可以机械抽出六样：用到的前提、前提连通分组、触及的结构字段、原样传过与被构造的前提、`apply` 之后剩下的目标、生成的"前提 i 不可去"陈述。
- **说：** Lean 给每条定律一个形状键和实例序；"最值得说"需要目的与比较准则，应明写在使用的境里，不进证明核。懂也不是把一句话唯一地反演回一个境：许多境支持同一句话，好的重建给出相关结构、可能的解释，以及能区分它们的那个前提。
- **不要做的：** 一个万能的 `Law` 记录；要求每个充分前提都有必要性证明（零公理规则下做不到）；把经验上的适用性与显著性做成布尔证明字段；把一切硬塞到某条母律之下（会造出 `respectingReadsAlike` 那样的假母律）。

### 8.5 裁决

1. **"一个算子"是这次思考最重要的结果，但它自己要先过本稿的筛子。** K0 的几个面里有的是定义的展开；`persistencePipeline` 的两条前提（底线不变、底线之上有步）离结论只隔一步，按 3.2 的标准近于"结论在前提里"。它只有在 `hInv` 由汇总不等式推出、`hLive` 由粘合条件推出、并在一个非平凡的网上兑现之后才算数。**这是第二轮的首要任务**，在那之前它的地位是〔草稿已核〕的引理，不是旗舰。
2. **删并从缓，加法在先。** 采纳的顺序：新母律以新名字加入，不动任何现有陈述；再把现有实例**原名原陈述**改由母律证明（不会破坏任何锚点或《文》里的副本）；陈述的改动只在新名字下发生，旧名留作别名；搬文件放在转发 import 之后；最后删转发并跑一次全量。
3. **不成批摘标签，不预定"七并三"，不整体搬走 `SituationOperator`，不整体换 Mathlib 类型。** 先抽公共的观察族核、陈旧观察引理、"按一对加宽"引理，再重新评估各文件；线格式词汇与解析优先级约定移到适配层，"被许可的一步、过程的收窄、带见证的细化"的语义和"唯一选中／并列最大即歧义"的证明留在 Init-only 的 Lean 里；`eucDot` 与 `FinDist` 先做等同与等距（`Fin d → ℝ` 自带的范数是上确界范数，悄悄切换会改变定理），再迁移那些因此变短的证明。
4. **卷宗里读者提的三条修复是错的，不采用：** 漂移放缩版的 Wald 下界（有反例：`P₁(H) = 1/2`、`P₀(H) = 1/16`、放缩 `5/2`，一步检验功效 1/2、虚警 1/16）；系数为一的定量纤维分裂（应为 `TV·(sup r − inf r)`）；以及"两个非零因子的 LoRA 增量必非零"（行 `(1,0)` 乘列 `(0,1)ᵀ` 为零）。
5. **目标形状**（架构 Fable 的草图，待第二轮攻）：Core 由 22 个模块到约 17 个，`Kernel`、`Factor`、`Transfer`、`Scale`、`Gluing`、`Diagonal`、`Boundaries`、`Frame`、`CausalQuotient`、`LowerBounds`、`Optimum`、`Unit`、`Logic`、`Witnesses`，加 `Meta`、`Arithmetic`、`Unfolding`。

### 8.6 与移植线的先后

锚点登记表的 253 个名字里，92 个落在审阅认为最薄的四个模块（`AttentionAndCompression`、`CoproductAndCovering`、`IntersubjectiveField`、`CompoundDynamics`），只有 18 个落在 `Observation`、`Persistence`、`Boundaries`。没有任何机器检查《文》里的陈述与 Lean 的陈述是同一句，所以**已移植的陈述不能在原名下改动**。

- **可以保留或现在移植：** `readsOffIffFibers`、`localExactIffTraceExact`、`kernelIffGfp`、和乐阻碍、Core 的施商 iff；双钟对照与六储实例；链长拼接（它不构造极大链，也没有洛伦兹度量）；具名的三难（三个失败见证加一个带守卫的恢复构造）；锚耦对照。各自标明载体与特化。
- **先在 Lean 里重述，再移植：** `residualStackUniformFloor`（严格预算下整叠是平移，逐层零锚时为恒等；真正非常值的残差整形放到有理数或实数载体上）；带容许轨迹类的 M3、M4、M5 与宏观盆的推论；渔场（在可行子类型上）；KL 的支撑语义；η 与阈值的说法。
- **不再作为定律委托移植：** `noUltimateStaticCodebook` 与 `relationalGenesisMasterTheorem` 作为单一发现、各模块的边界副本、自由参数的相变见证。已有的七个分句与兼容入口保留。

拟发给移植线的一条消息（Codex 起草，尚未发出）：

> 保留已经过核的成果，先按分支、按命题登记。双钟与六储实例、具名三难、锚耦对照、链长拼接、二通道施商都可保留，各自标明载体和特化；无终码保留七个分句与兼容入口。请解除对旧 `residualStackUniformFloor` 的等待：现有两条 Nat 分支可继续用，整数分支等 Lean 先立"严格预算下整叠是平移，逐层零锚时为恒等"。下一批共同锚点用带容许轨迹类的 M3、闭律迁移 M4、精确投影下的存续核 M5；不必等 Lean 搬文件。

### 8.7 分阶段路径（未实施）

- **阶段 0，不动 Lean。** 给移植线发消息；改掉 3.1 里有反例或状态词有误的讲述，入门例子换成 `sixUnitSeamLoopPlant`，渔场旁边写上可行集上的解码器；把抽取工具以报告模式放进门。
- **阶段 1，纯加法。** 把 8.2 的草稿整理成 Core 风格落库：K0 的面、带定义域的 K1、K2（M4、M5 与两条核迁移 iff）、带容许类的 M3 及其逆向、K3 的比较与序对偶、U1、U2、带进展的核、`gatedWeb` 反例与 `webBasinDescends`、整数刚性。全部新名字，现有陈述一字不动。每个新模块跑 `lake build Dao.Core.<模块>`、架构门、`Test/Axioms.lean` 的登记与锚点登记。
- **阶段 2，原地重证。** 现有实例原名原陈述改由母律证明；`@[refines]` 换成被检查的 `@[instance_of]`；每条公开定律补上前提地位表。
- **阶段 3，新名字下改陈述。** `ziComposeEmergesMacroZi` 拆成"汇总留存与联合状态安全"和"被观察状态的盆"两条；旗舰换成更锋利的那条（`ParamIndep.entailsIffUniversal`、`totalSafeIffNested`、`zeroTvReadoutSplitGeneral`）；旧名留作别名。
- **阶段 4，定量层。** `tvDist` 即单纯形基范数距离（M8）；把已有的乘积求和不等式用到五处手证；ε-手术商对着 `M.stepOf` 陈述（M14）；注意力权重进入观测律的那条 Rank 3 综合（M13：两个假设共用背景与混合权重，信号律绝对连续；它给出满足固定误差目标的检验的下界，不给出可达性）。
- **阶段 5，搬动与守卫。** 转发 import 之后搬文件、拆文件；`layers.toml`、`Test/Axioms.lean` 清单由 barrel 生成；图谱与标签交叉检查；删转发，跑一次全量。

### 8.8 只有 Ren 能定的

1. **主干对外的论题是什么。** 建议：四柱作为带显式连接与反模型的条件图谱发表，"四柱的必然性"作为研究问题；"一个算子、两种关系、两种操作"作为新的中心表述，待第二轮攻过之后再定。
2. **什么配叫一个子的"存续"。** 现有转移之下的安全、有保证的可继续、在某个策略下可恢复，是三种不同的数学。建议三个谓词都留，"持续的生"留给写明了谁能选下一步的模型。
3. **"值得说"由谁的目的决定。** 建议把听者、问题、以及对"生"的承诺明写在使用的境里；系统于是能解释它为何选了这条理，以及目的怎样改变会选另一条。
4. **是否现在开始阶段 0 与阶段 1。**

### 8.9 对 One-Wen 线的回应（应其协调请求，2026-12-11）

One-Wen 稿（[`../wen-unification/ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md)，`66d9929606`）要主干标出：哪些名字和陈述是稳定的、可当《文》↔ Dao 机器核验桥的靶子；它的"说"所依赖的结果会不会变；以及两个顺序问题。

**可当桥靶的稳定名字。** 8.5 第 2 条的规则是：阶段 1–2 不改任何现有陈述；阶段 3 起的改动只在新名字下发生，旧名留作别名。所以登记表里的名字在整条路径上都保持可解析。其中陈述本身也不打算动、且处于内核的，可以放心当靶子：

- `Observation`：`Closed`、`FiberSplit`、`agreeRefutesClosedCert`、`closedIffNotFiberSplit`、`readsOffIffFibers`、`exactSummaryIffFibers`、`realizedQuotientExistsIff`、`Frontier`、`leastOfRoom`、`optimaLackIffBounded`。
- `Unfolding`：`Process`、`Trace`、`Reach`、`projectionExactIff`、`localExactIffTraceExact`。
- `Persistence`：`Gfp`、`guardBoxOp`、`ViabilityKernel`、`kernelIffGfp`、`kernelIffCert`、`gfpFixed`。
- `Boundaries`：`ParamIndep`、`ParamIndep.entailsIffUniversal`、`ParamIndep.notEntails`、`prefixFactoredClosed`、`paramIndepIffClosed`、`soundPrefixMonitorPassesBad`。
- `Composition`：`totalRefutesCrossedRelations`、`totalSafeIffNested`。`Openness`：`gapUnsaid`、`Unfolds.neverReturns`。`ScaleUnit`：`twistHolonomyRefutesGlobalSection`。`CausalCompression`：`minimalCausalQuotientUniversal`。

第一条桥对 `agreeRefutesClosedCert` 是合适的：它被 15 个模块、36 个声明使用，陈述不会变。建议第二条对 `readsOffIffFibers`。**更正（第二轮）：前者不是后者的实例。** `agreeRefutesClosedCert` 对任意关系 `Agree` 成立，`readsOffIffFibers` 只谈一个函数的等值纤维；连接二者的是取 `Agree := ker q` 的特化（`fiberSplitRefutesClosedCert` 一族），接第二条桥时应把这个特化显式写出。抽取数据也显示前者的证明应用的是 `Closed.notEntails`，不是后者。

**"说"所依赖的八个结果，逐个的状况。**

| 名字 | 名字与陈述 | 使用时要知道的 |
|---|---|---|
| `closedIffNotFiberSplit`、`Frontier` | 稳定 | `FiberSplit` 没有定义域参数；带定义域的形式会以新名字加入（`readsOffOnIffFibers`）。由"不闭"构造分裂对的方向（`fiberSplitIffNotClosed`）用到枚举与可判定性 |
| `optimumEndsBeyond` | 稳定 | 它的内容是 `leastOfRoom`；另两支是各自前提的一步推论。**它的见证 `twoLakeFishery` 的"致盲"一半在可行集上不成立**（3.1），不要用渔场来示范"只看报表分不出死活" |
| `ParamIndep.notEntails` | 稳定 | 精确的陈述是同文件的 `ParamIndep.entailsIffUniversal`；"说"若要讲"到哪里为止"，应引后者 |
| `paretoFrontierNoGlobalCodebook` | 名字稳定，**地位会降** | One-Wen §6 引它说"两个境交叉处没有一个全序对两边都安全"，那是它的第一支，即 `totalRefutesCrossedRelations` 原文；"无全局码本"一支只量化到 `{a, b}` 两个码本。请改引 `totalRefutesCrossedRelations`，要充要条件则引 `totalSafeIffNested` |
| `CoverSite` | 结构会与 `HorizonAtlas` 合并，名字拟保留给加了选图、覆盖与局部性的那一个 | `globalGlueIffCompatCocone` 与 `HorizonAtlas.globalIffPairwiseAgree` 是同一定理。Dao 证的是图册的粘合判据；One-Wen §4 把"组合的所需境 = 各部分所需境在公共部分上的粘合"标为〔Dao 已证〕，其中"所需境的组合就是这种粘合"是建模一步，不在已证之内 |
| `PartialOp`、`CompCompat` | 本次没有动它们的计划 | 读者只记到 `PrecondFiber`/`CompCompat` 一段"全是单行引理"，没有逐条核 |

墙：Lean 的 `WallTaint` 四位不需要改。与"每一位都应有一条已证的边界定理"相关的现状是：`验` 的边界是带容许轨迹类的 M3（8.2），`愿` 的是 `ParamIndep.entailsIffUniversal`；`运` 一侧真实的是 `rankedExecPromotesToTotal`（有严格下降的秩则可提升为全函数），而 `boundedFuelExecTotalInS1` 与 `physicalCompatOrthogonalToNormative` 被读者判为没有内容（3.2 之外，见 `reports/02`）；`闻` 没有找到对应的边界定理。

**顺序问题一：主干重构与 Wen-Core 移植谁先。** 都不整体在先，按类交错：

1. 落在上面"稳定"清单里的母律，移植现在就可以做，不必等主干。
2. 8.6"先重述再移植"的那几条，等主干的阶段 1。阶段 1 是纯加法，量小（8.2 的草稿已经存在），应当排在移植线取下一批锚点之前。
3. 拼接定理与各模块的边界副本不再作为定律移植。
4. 主干搬文件在最后，移植线不需要等，也不需要重放。

理由是 8.6 的那一句：没有机器检查《文》里的陈述与 Lean 的陈述是同一句，所以已移植的陈述不能在原名下改。**这也说明桥应当早做**：有了桥，主干才能安全地在新名字下改陈述，并让旧副本的退场被机器看见。

**顺序问题二："最小的境"先在 Lean 做还是先在《文》做。** 母律先在 Lean 做，境的命名和辨认映射归《文》。

- 先在 Lean：从已编译的证明项可以机械抽出"用到的前提、原样传过的前提、前提连通分组、`apply` 后剩下的目标"（原型在 [`round1/lean/arch-MetaB.lean`](../../../history/design-archive/formal-spine-review/round1/lean/arch-MetaB.lean)），"前提不可去"的反模型也由核检查。《文》这边今天没有等价的抽取。
- 归《文》：8.4 的裁决是境不做成 Lean 里的一等对象。Lean 交出的是每条母律的最小前提串和前提地位表；把它们组织成境树、记录"当前的境如何满足所需的境"，是《文》的中间表示的事。
- 只存在于《文》的律，就地做。

---

## 9. 第二轮：一攻、一建、一查

第二轮让一位 Fable 用本稿第 3 节给现有库定的同一把筛子去筛第 8 节（[`round2/02-fable-attack.md`](../../../history/design-archive/formal-spine-review/round2/02-fable-attack.md)），让 Codex 像查库那样去试着打破两位 Fable 的结果并把 M13 证出来（[`round2/01-codex-astra-ultra.md`](../../../history/design-archive/formal-spine-review/round2/01-codex-astra-ultra.md)），另有一位 Fable 在真实的 `CoupledZiWeb` 上兑现欠着的修复定理（[`round2/03-fable-build.md`](../../../history/design-archive/formal-spine-review/round2/03-fable-build.md)，见 9.8）。草稿 Lean 在 [`round2/lean/`](../../../history/design-archive/formal-spine-review/round2/lean/)，综合时全部重跑通过。

**一句话：第 8 节的方向保留，强度要降，中心要改口。** 中心不是"发现了一个算子"，而是：库里本来就有的那个算子，用在两种关系上时**不交换**，不交换的两个缺口各有精确判据；这是"转移系统上的知识与时间"的标准理论，本库把它零公理地形式化了，并用它修好了自己。

### 9.1 第 8.2 节逐条过筛

| 第一轮的陈述 | 过筛结果 |
|---|---|
| `Kernel R G` | 与 `Persistence.BestSound R G` 相等，证明是 `rfl`。"一个算子、两种关系"是 `Persistence.lean` 已有的设计，不是这次的发现 |
| `kernelIffCert`、`kernelUnionIffCert` | 定义的展开；后者是"对并闭 ⇔ 对各自闭"，只是一种关系上的话 |
| `kernelIffReach`、`kernelKerIffFibre`、`reachIffRelClosure` | `gfpStepViability` 的小推广，真而小 |
| `m4` | 绑定元换序：`relClosure` 本来就定义为"保所有闭谓词"。内容在 `closureStepIffReach`，且只对过程成立。**不宜当共同锚点** |
| `m5` | `localExactIffTraceExact` 加 `ViabilityKernel` 的定义。作为搬运引理有用；它查出了宏观子缺"可用动作下降"这一前提 |
| 两条核迁移 iff | 在 `Reach` 层面陈述，近于定义 |
| `JointKernel` 及其证书、最大性 | `kernelCert` 与 `ViabilityCert.kernel` 用在加了跳的过程上。**"最大的、对步与窗都闭的不变量"这条泛性质是真的**；见 9.2 |
| `exactReadableCertIff` | 对任意谓词成立，就是 `readsOffIffFibers` |
| `reachLiftIffReadableKernelsClosed`（U2） | **真定理，且是唯一一条讲两种关系如何相互作用的**；逆向有内容（取守卫为"从 s 可达的读数"） |
| `persistencePipeline`（U4） | 对固定过程，"底线不变 ∧ 底线之上有步"与"每个底线态属于'底线且能走'的核"等价（`pipelinePremisesAreTheCert`）。微观一半是结论在前提里，宏观一半是 `m5`。只配做引理 |
| `globalSectionIffFlatStaticXiang` | 已有的 `globalIffPairwiseAgree` 换了编码；作为"粘合失败即纤维分裂"的说法还需要先有一族局部截面 |
| `gapUnsaidViaHolonomy` | 双关：单图块图册上，和乐定理返回的就是自己的假设 `Moves Eq f`。真正该留的 P3×P4 接缝是 `unfoldsStageNeedsMembers` |
| `floorInvariantByDual` | 一个实例；它需要第二份账本记录，现有系统都没有 |
| "六个接缝里五个是真定理" | 撤回这个数字。有的是：一条精确判据、一条粘合等价、两个不可能性论证共用的最后一步、若干具体反模型、一个没做完的细化计划 |

### 9.2 真正的内容：四个核，两条交换定理

对三元组（过程 `P`、窗 `q`、守卫 `G`），有四个逐层包含的集合，在一个六状态的例子上两两不同（〔草稿已核〕[`round3/lean/zi-Zi.lean`](../../../history/design-archive/formal-spine-review/round3/lean/zi-Zi.lean) 的 `fourLevels`、`sixSeparates`）：

```
JointKernel P q G  ⊆  ViabilityKernel P (KnowsAlways P q G)  ⊆  KnowsAlways P q G  ⊆  ViabilityKernel P G
```

- `ViabilityKernel P G`：它会一直守住（**存续**；没有窗）。
- `KnowsAlways P q G s := ∀ t, q s = q t → ViabilityKernel P G t`：读数与它相同的每个状态都会一直守住（**读者此刻知道它存续**）。这才是"只读窗、一次性签发"的最好证书。
- `JointKernel P q G`：守卫之内对步和窗同时闭的最大部分（**最大的可读不变量**）。等价地（无假设，〔草稿已核〕`jointKernelIffObservedKernel`）：它是**被观察过程**的存续核经窗的拉回——从外面看到的那个单元的盆。

两处缺口各有精确判据（〔草稿已核〕）：

```lean
-- 致盲：存续而读者不知。对每个可读守卫都无此缺口，当且仅当可达性沿纤维提升（"不学习"）
theorem reachLiftIffReadableKernelsClosed :
  ReachLift P q ↔ ∀ g : Q → Prop, Closed (Ker q) (ViabilityKernel P (fun s => g (q s)))
-- 遗忘：读者此刻知道，却不是不变的。对每个守卫都无此缺口，当且仅当"完美回忆"
def RecallLift (P) (q) : Prop := ∀ s s' t', Reach P s s' → q s' = q t' → ∃ t, q s = q t ∧ Reach P t t'
theorem knowsAlwaysIsJointIff :
  RecallLift P q ↔ ∀ (G : S → Prop) (s : S), KnowsAlways P q G s → JointKernel P q G s
```

**"不变"二字不能省。** 两路各给了四状态反例（`unionKernelIsNotBestCertificate`）：状态 `x, m1, m2, bad`，读数 `0,1,1,2`，步 `x→m1`、`m1→m1`、`m2→bad`，守卫"不是 bad"。读数与 `x` 相同的状态都存续，一次性的读者可以签发 `x`；联合核却拒绝它（步、跳、步到达 bad）。所以第 8.2 节把 U1 叫作"透过一扇窗能签发的最好的存续证书"是**错的**，8.3 里"恰在步核之内、并核之外时致盲"也是错的。

带进展时判据要换（〔草稿已核〕[`round2/lean/codex-M13.lean`](../../../history/design-archive/formal-spine-review/round2/lean/codex-M13.lean) 的 `readableLiveKernelsIff`）：每个可读守卫的"且能走"的核可读，当且仅当：对同读数的 `s, t`，若从 `s` 可达的每个状态都能走，则从 `t` 可达的每个状态也能走，且其读数都能从 `s` 达到。匹配义务只从"一直能走"的代表出发；无条件的 `ReachLift` 在这里过强。

### 9.3 这是标准理论

两路各自独立地给出同一判断。下表的文献对应由两个模型凭记忆给出，Codex 给了出处链接（在它的报告里），**写进任何对外文档之前需要逐条核对**。

| 本稿的陈述 | 最接近的已知结果 | 本库添了什么 |
|---|---|---|
| 一个算子用在两种关系上；`JointKernel` | 关系动态逻辑里的 `[R*]G`，即 `X = G ∧ [R]X` 的最大解；不可分辨等价上的知识算子；粗糙集的下近似；共同知识作为最大不动点（Halpern–Moses；Fagin–Halpern–Moses–Vardi）；存在抽象下对 `AG` 的可靠模型检验；监督控制里的上确界正规不变子谓词 | 在"一次性可读的安全判断"与"可读的归纳证书"之间作出精确区分，用的是库里已有的对象 |
| `ReachLift`（U2）与 `RecallLift` | 交换公理 `□K p → K□ p` 及其镜像的框架条件，即解释系统里的"不学习"与"完美回忆"（Halpern–Vardi）；划分对 `EF`/`AG` 的强保持（Ranzato–Tapparo）；Paige–Tarjan 稳定性 | 任意载体上的构造性逆向；带进展的版本区分了哪些纤维真的需要比较 |
| M4 | Alexandrov 空间之间的映射连续 ⇔ 对特化预序单调 | 对本项目"单步当且仅当"说法的精确更正 |
| M5 | 模态真值在有界态射（函数互模拟）下不变；其前提是强可聚合性的非概率形式 | 对本库的 `Process`/`Trace`/`ViabilityKernel` 的一条短搬运定理，并查出宏观子缺的前提 |

邻近而**不**相同的：强可聚合性比较的是落入每个块的总转移概率，M5 比较的是带标签后继的集合；观测确定性与不透明性量化的是迹，不是可达端点的集合；监督控制的可观性涉及使能决策的一致，只可类比。

**这对讲述的要求：** 中心表述应当说"这是转移系统上知识与时间的标准理论，在这里被零公理地形式化并成为主干的组织原则"，不应当把它说成新的数学发现。两路都没有找到超出形式化本身的新数学。

### 9.4 被推翻或要改口的说法

- **"三柱四因"的分类（8.3）不成立。** 它的正面形式是 `JointKernel P q G s ↔ ∀ t, Reach (withJumps P q) s t → G t`，证明是 `Iff.rfl`。把它反过来说成"得不到证书当且仅当有一条路径到达破线"，在零公理下不是定理：对所有三元组成立的逆向蕴含双重否定消去（`classificationConverseIsClassical`）；即使只在固定时钟 `n → n+1` 上对可判定的布尔守卫，一个通用的坏端点抽取器也蕴含 Markov 原理（〔草稿已核〕）。四个"因"的类型也不同：跳是解释里的一条边，破线与卡死是端点的性质，饿死与冲突是对卡死的可能解释。"P4 不在其中"只是记录了并里放了哪些关系、守卫怎么选。
- **`ReachLift` 的名字。** 不叫"观盲的精确触发条件"，叫"每个可读守卫的全可达安全判断都可读的精确条件"。个别守卫（如 `True`）在它失败时仍可读；它成立时迹仍可不同（两个三元环，读数 `0,1,2` 与 `0,2,1`）。
- **"律与柱之间没有双射"**按字面是假的（两个四元集当然有双射）。站得住的说法是：现有文档里的用法不诱导一个保持含义的典范对应。
- **14、4、3 是"同一份签名的三种分组"**也说重了：两翼算不算、`迭` 如何拆，三张表并不一致，在定下来之前它们不是同一个集合的划分。
- **8.9 里"`agreeRefutesClosedCert` 是 `readsOffIffFibers` 的实例"**是错的，已在 8.9 原处更正。
- **8.3 的"P1 的触发条件是目标性质在某条纤维上分裂"**只是把阻障的定义说了一遍。

### 9.5 第二轮新增的草稿已核结果

- **M13 证完了**（`codex-M13.lean`；公理为分析层通常的三条）：
  ```lean
  def Mixed (w : ℝ) (B Q P : FinDist Ω) : Prop := ∀ o, P.w o = (1 - w) * B.w o + w * Q.w o
  theorem mixedKl (hw : 0 < w) (hw1 : w ≤ 1) (h₁ : Mixed w B Q₁ P₁) (h₀ : Mixed w B Q₀ P₀)
      (hQ : AbsCont Q₁ Q₀) : klDiv P₁ P₀ ≤ w * klDiv Q₁ Q₀
  theorem attentionMixtureWald … :
      (1 + (N : ℝ) * Real.exp (sB - sH)) * (binaryKl (1 - βBar) αBar / maxActionKl Q₁ Q₀)
        ≤ expectedStop P₁ test [] T
  ```
  对这些分数，注意力权重的倒数恰为 `1 + N·exp(s_B − s_H)`；`N = 0` 给出不稀释的 Wald 界。它可以整条替换 `continuousAttentionCrowdingVsReservedHarmSlot`。实质性的建模前提是 `Mixed`：槽权重必须真的决定探测器看到的观测律。它给满足误差目标的检验一个下界，不给上界，也不保证这样的检验在给定视界存在。
- **一个两站点的正面实例**（零公理）：两个站点各持自然数储量，须就转移方向与拟议余额达成一致。汇总储量为正**构造**出整体截面；两条局部平衡方程推出总和守恒；窗保留总和与左储量的奇偶，确实合并状态；每个宏观步都提升、每个物理步都投影。于是 `persistencePipeline` 的前提由局部规则**推出**。这是一个可用的机制样例，不是对任意 `CoupledZiWeb` 的定理。
- **独立性见证要换。** `brokenPillarTwoSafeDeadlock` 到达的是一个满足底线而卡死的状态，它违反的是 `hLive`，不能用来隔离 `hInv` 的失败。干净的去前提例子：去 `hInv` 用带"好到坏"边的活过程的恒等投影；去 `hLive` 用守卫内死锁；去 `hExact` 用微观自环配宏观死锁。
- **整数刚性**：`m < k → LipBound k m f → f (x + 1) = f x`（用了 `omega`，需改写）。
- **一笔现成的净减法**：`Composition.concurrentDrainBreachesFloor` 原名、原陈述、原标签，破线一支的手证换成已导入的 `Arithmetic.positiveFloor`，去掉分情形、消去与重结合，不新增任何声明（零公理，〔草稿已核〕）。

### 9.6 提议的机械检查只能作参考

用第一轮自己的元程序跑：

- **`@[instance_of M]`（"应用了 M，且不是每个前提都原样传过"）** 两个方向都能被骗过：把一个前提经一个 iff 或一次 η 展开重述的改名会通过；两个完全相同的边界副本会通过；而第一轮自己的示范 `realizedQuotientExistsIff_asInstance` 被判为别名；没有命题绑定元的 iff 定律让规则无物可数。
- **合取准则** 同样：从一个混入里取投影、一个打包的假设、一个命名成结构的拼接、`persistencePipeline` 都通过；`kernelLargest` 被标成两组；"每个关键前提有反模型"每个拼接都满足。
- **站得住的做法**：比较**陈述**而不是证明（把母律的类型与实例的类型做合一，分成改名／在数据处特化／消去了一个前提）；在依赖图上找重复；按字段粒度报告合取支与前提的关联而不下判断；对"综合"要求**一个原子结论**加每个机制一个反模型。证明项里找到母律的应用是"被使用"的证据，不能证明数学上的特化或前提的最小性。

`extract/stable-laws.json` 正是这种"只报告、不判断"的数据，口径不变。

### 9.7 路径修订：每一笔都是减法

第 8.7 节的"阶段 1 纯加法"与总纲第 4 条（向下概括、一事只说一次）在五处相抵：按构造并列添加、"加法在先"、保留别名、丢掉了第 5 节 M3 删副本的那一步、标签无限期保留。它还会先添约五十个声明和约十二个平行原语（`Kernel` 之于 `BestSound`、`observedProcess` 之于 `quotRel`、`Live` 之于 `Enabled`……）。另有两处成本第 8 节没提：改根模块会重建整棵树；`Dao/Core.lean` 里有每个标签与链接的逐字快照，每次标签变动都撞上一个串行热点。

1,769 条定理里只有 168 条被锚定，所以"已有陈述不能在原名下改"只约束十分之一；其余可以直接合并或删除。

修订后的阶段 1（与主管线"中心先落"的裁决合并）：

1. **第一笔**：`concurrentDrainBreachesFloor` 的换证（9.5），或把未被锚定的孪生 `chaoticFiberSplitRefutesCert` 并入被锚定的那一份。净减，不撞热点。
2. **中心落在已有的名字上，不另立 `Kernel`。** 就在 `BestSound`、`kernelIffGfp` 旁边落：`KnowsAlways`、`JointKernel` 及其最大性、四层包含、`jointKernelIffObservedKernel`、U2 与 `RecallLift` 两条交换判据、带进展的版本，**连同四状态与六状态反例**。同一次改动里把一个现有的使用者改由它们证明，再添下一个名字。`SoundFor`/`BestSound` 那一段今天无人使用，中心落下时它第一次有了使用者。
3. **M3 落一次，同时删掉未被锚定的各模块副本**（约 16 份）；对被锚定的副本保留原名并改为应用。陈述要区分"纤维上正面一致"与"仅仅否定了一个给出的分裂"、命题值的解码器与可计算的布尔监视器。
4. **`m5` 作为 `localExactIffTraceExact` 的具名推论落下；`m4` 不落为锚点**，落 `closureStepIffReach`。
5. **汇总安全、可用动作下降、一个正面的合成实例**先落，再谈抬高宏观子的说法。
6. **M13 可独立进行**：`mixedKl` 与 `mixedWald` 进 Analysis，softmax 的应用进 Alignment，旧合取留作兼容入口。
7. "Core 十七个模块"的目标先放下，等调用点表明哪些边界站得住。

移植线一侧：给它的消息里 M3–M5 被说成"下一批共同锚点"，而它们尚未入库；M4 不应当作共同锚点；M5 与 `localExactIffTraceExact` 重复；整数刚性的重述还没有 Core 风格的草稿。这些已由主管线接手，此处记录以备它修正。

### 9.8 建方的结果：修复后的宏观子定理

建方 Fable 在写完 9.1–9.7 之后返回（[`round2/03-fable-build.md`](../../../history/design-archive/formal-spine-review/round2/03-fable-build.md)；三个候选文件在 [`round2/lean/`](../../../history/design-archive/formal-spine-review/round2/lean/) 的 `build-Kernel.lean`、`build-Seams.lean`、`build-MacroUnit.lean`）。后两个文件导入尚不存在的 `Dao.Core.Kernel`，所以检查方式是把三个文件拼成一个只导入 Core 的草稿文件；综合时按此重跑：通过，290 个新声明（115 条定理）全部零公理，与 `Dao.Core.*` 现有的短名无一冲突，第一轮用过 `omega`/`decide` 的证明都已改写。

**修复后的定理**〔草稿已核〕。`CoupledZiWeb` 没有任何字段把图册与动作系起来，所以要让图册约束动力学，必须多给一个数据：`frame : JointS → Act → Claim → AtlasVal`，即一次动作写下的截面。变体过程只在两处不同于 `toMacroZi`：`step` 里的 `GlobalSection W.atlas` 换成"`frame s a` 处处被图册许可"，`guard` 里的换成"存在一步"。

```lean
theorem webMacroKernel
    (W : CoupledZiWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V)
    (frame : JointS → Act → Claim → AtlasVal)
    (hP1 : ExactHorizon W frame) (hP2 : PooledBudget W frame) (hP3 : LocalStepsGlue W frame)
    (g : MacroOut → Prop) (s : JointS) :
    (ViabilityKernel (macroProcess W frame)
        (fun z => (macroFloor W z ∧ g z) ∧ Live (macroProcess W frame) z) (W.macroHorizon s) ↔
      ViabilityKernel (gluedProcess W frame)
        (fun x => (AboveFloor W x ∧ g (W.macroHorizon x)) ∧ Live (gluedProcess W frame) x) s) ∧
    (ViabilityKernel (gluedProcess W frame)
        (fun x => (AboveFloor W x ∧ g (W.macroHorizon x)) ∧ Live (gluedProcess W frame) x) s ↔
      AboveFloor W s ∧ ViabilityKernel (gluedProcess W frame) (fun x => g (W.macroHorizon x)) s)
```

三条前提都是网与 `frame` 的性质：**P1 `ExactHorizon`**（可用动作、它们被观察到的效果、底线，在窗的纤维上一致；前两项等价于被观察过程是精确的带标签投影）；**P2 `PooledBudget`**（每个可用动作处汇总的耗不逾汇总的补；底线不变由 `floorInvariantByDual` 用在已有的 `coupledZiWebMacroRetentive` 上得到，没有重证；上界耗散律对守底线不需要）；**P3 `LocalStepsGlue`**（图册局部、动作可粘合、底线之上每个图块有一个被许可且在重叠处一致的动作）。

它自己指出的四点：
- **只对"底线且能走"这一个守卫，核的相等不需要精确性**（`webFloorKernel`：P2、P3 加可读的底线即可）。精确性只在加上任意可观察守卫 `g` 时才做功，这就是定理带着 `g` 的原因。
- **`gatedWeb` 不是干净的反模型**：它同时不满足活性。改用 `steeredWeb`。
- **P3 的状态层字段在其两条结构字段之下等价于一步活性**（`localMovesAgreeIffLive`）。它按图块、按对检查，但一般并不比活性容易；和乐的逆命题（M11）没有证。
- **底线不变的推导本来就在旧的 `ziComposeEmergesMacroZi` 里**；新的只是：它现在逐字是 Persistence 的构造用在反序上，网的账本逐字是一个 `Persistence.Network`。

每个前提一个反模型，都是真实的 `CoupledZiWeb`，满足其余前提而整条结论失败：P1（可用动作在纤维上一致）`steeredWeb`；P1（动作尊重纤维）Core 的 `brokenPillarOneWeb`；P2 `leakWeb`；P3 `twistedRingWeb`（在 Core 的 `mobiusAtlas` 上：每个图块、每一对都能走，三者合起来不能）。正面的网：`exchangeWeb`（两个代币库，窗取总和；预算只在汇总后成立，窗合并 `(2,1)` 与 `(1,2)`，图册拒绝一个旧 `toMacroZi` 会走到底线之下的"倾倒"动作）与 `exchangeRingWeb`（三条前提同时做功）。后者是形式见证，不是任何东西的模型。

**没有做的**：观察一侧没有 `Zi`（宏观对象是一个过程加一个底线谓词，商上没有账本）；P4 不是前提，通道没有碰，不主张"涌现"；活性不是由各单元自己的 `step` 推出的（`CoupledZiWeb` 只给"被许可 ⇒ 单元走一步"）；P1 的底线可读、P3 的图册局部与合并三个字段各自没有单独的反模型。

**对候选文件的保留**（按 9.1 与 9.7）：`build-Kernel.lean` 以新名字 `RelKernel` 立核，并注明 `BestSound = RelKernel` 是 `rfl`；它的 42 条里包含 9.1 判为展开或换序的那些。落库时应当落在已有的 `BestSound` 上，只取过了筛的那些。这三个文件是阶段 1 的材料，不是可以原样落下的模块。

### 9.9 第二轮指出、两轮都没做的

- 第 3.1 节里 **Lean 一侧**的错误（`klDiv` 的支撑语义、`residualStackUniformFloor`、`ambBind` 的 "monadic"、docstring 里的"精确阈值"与 "exact c² drop"）还没有处置；阶段 0 只改了文档。
- Rank 1–3 所有"名字宽于陈述"的发现、`ziComposeEmergesMacroZi` 之外的拼接、3.5 表里约七行平行原语、各孤岛、以及 **Rank 1–3 是否属于主干**，第 8 节都没有给出处置。（后一问的逐条依据见 [`rank13-classification.zh.md`](rank13-classification.zh.md)：Rank 1–3 每条定理是否由证明接到核上。）
- **`docs/papers/`**：有一篇论文（`how-four-pillars-emerged-from-change`）的标题与摘要就断言四柱的必然与正交，它引用的是切仓前的旧名，锚点门不检查。见 10.3。
- **本项目自己的定理更可能在哪里。** 攻方的建议：在被库归为"独立结果"的那组动力学里——**在一扇窗上求优，会把状态推进看不见的区域**（`leastOfRoom`/`optimaLackIffBounded`、闭合俘获锁 `lockedStays`、双钟对照）。这正是总纲开头说的"在看不见处掏空支撑自己的底座"。标准理论给出"哪里看不见"（9.2 的两个缺口）；"优化会把系统赶进那里"是另一句话，库里已有它的片段，还没有把它与两个缺口接起来的定理。〔论证〕〔开放〕

---

## 10. 中心：一个算子，从一个子开始

Ren 的决定（2026-12-11，经主管线转达并在其记录里核对过原话）：中心是一个算子，从一个子开始；四柱降为从它看出去的一张条件图谱；"四柱的必然性"是研究问题。主管线随之要三样东西，分列于下。

### 10.1 "子即核"的精确陈述与地位

记号：对 `Z : Zi …`，`P := Z.toProcess`，`q := Z.horizon`，`G := Z.guard`。以下除注明者外均为〔草稿已核〕（[`round3/lean/zi-Zi.lean`](../../../history/design-archive/formal-spine-review/round3/lean/zi-Zi.lean)，59 个声明，零公理，综合时重跑通过）；它们不在库里。完整论证见 [`round3/01-fable-zi-kernel.md`](round3/01-fable-zi-kernel.md)。

**更正后的一句话。** 一个子，是一个单元（过程、窗、守卫）连同它的**身**里的一个点；身是"守卫且还能走"之内、对单元自己的步和自己的窗同时封闭的最大集合，它等于**从外面看到的同一个单元的盆**经窗的拉回。这说的是"持久不裂"，而且只是它。"成象"（存在一个精确的宏观过程）和"作为整体耦合外界"是另外两个条件，核看不见它们。

**读法"子 = 守卫之内、对窗和步同时封闭的最大部分"哪里对、哪里不对：**

| 断言 | 地位 |
|---|---|
| `Z.ViableBasin s ↔ ViabilityKernel Z.toProcess Z.guard s`；且 `Z.ViableBasin s = BestSound Z.stepRel Z.guard s` 是 `rfl` | 已核。`ViableBasin` 只是步关系上的算子，**窗不出现在其中** |
| 联合核 ⊆ 盆，一般是严格的（`hiddenDrainDemoZi`：`(true,2)` 在盆里，联合核为空） | 已核 |
| `(∀ s, Z.ViableBasin s ↔ JointKernel P q G s) ↔ StaticXiang Z.horizon Z.ViableBasin`（`ziBasinIsJointIff`） | 已核。**盆就是联合核，当且仅当盆本身可经窗读出**；此时四层全部相等 |
| "无蕴裂 ⇒ 盆可读" | 只有双重否定的形式（`noSplitIffStable`）；盆一般不可判定 |
| "联合核是经窗可读的最大子盆" | **假。** 那个集合是 `KnowsAlways`；联合核是其中还被步保持的最大者 |
| `JointKernel P q (g ∘ q) s ↔ ViabilityKernel (observedProcess P q) g (q s)`，无假设 | 已核。四层里只有联合核本身又是上一格的一个盆——这是把局部化到一个状态的"持久不裂"读作联合不变量（而非 `KnowsAlways`）的理由〔论证〕 |
| `ZiMacroCoherent` 给出"成象" | 只在加上两条它自己不含的系结时：步服从约化更新，可用性可经窗读出（`fiberLiftOfDynamicXiang`）；不加则不然（`gatedCoherentNoLift`）。蕴含链单向：`ZiMacroCoherent` + 两条系结 ⇒ `FiberLift`（= M5 的带标签精确）⇒ `ReachLift` ⇒ 盆可读；每一步的逆向都不成立 |
| 带进展：身 `ziBody Z := JointKernel P q (G ∧ CanStep P)` | 已核。此时"里 = 外"不再白给：身总在被观察单元的活核之下，相等需要可用性可经窗读出（`jointLiveIffObservedLive`）；否则外面能看到一个永远运行的单元，而里面没有一个状态有活证书（`observedLiveNotJointLive`） |
| 账本开始起作用 | 已核：自然数标尺上零补给、每步至少耗一的单元，活盆为空（`unfedLiveBasinEmpty`） |

**`Zi` 的十二个字段里哪些与核无关。** 任何三元组都是某个留存的、写隔离的 `Zi` 的三元组（`ofTriple`），所以其余九个字段作为约束是空的：
- `stratum`：惰性，没有定律读它。
- `scale`、`storage`、`floor`、`guardFloor`、`supply`、`draw`（连同不是字段的 `ZiRetentive`）：它们是**给出守卫并证明它不变的一种方式**，即核的一张证书（已有引理 `ziViableBasinKeepsFloor`、`ziRetentiveReplenishPreservesFloor`）。
- `dissipativeUpper`：没有任何盆的证书用到它；它只让活盆变空。
- `channels`：本意是"作为整体耦合外界"，形式上是惰性的——没有定律把它与步、窗、守卫系起来；`CoupledZiWeb` 的耦合走的是动作字母表，`toMacroZi` 没有用 `liftSiteChannels`。

**"从一个子开始"的最小诚实对象**（已核）：

```lean
structure Triple (S A O) where proc : Process S A; window : S → O; guard : S → Prop
def Triple.body (T) : S → Prop := JointKernel T.proc T.window T.liveGuard   -- liveGuard := guard ∧ CanStep
structure ZiCore (S A O) extends Triple S A O where seed : S; alive : toTriple.body seed
def Triple.AsWhole (T) : Prop := FiberLift T.proc T.window
```

不带 `CanStep` 不行：`brokenPillarTwoWeb.toMacroZi` 的 `(1,3)` 在一个等于其联合核的盆里，而活盆为空。现有的 `Zi` 比这既多（标签、未系结的通道、账本）又少（不要求有人居住，不要求窗与步或守卫有关，没有进展）。

**库里的一个缺口。** 现有的 `Zi` 实例里，**没有一个**同时具有有损的窗、非常值的守卫和非空的联合核（多数已核，四个读源码判断）；库里承载"临"的宿主 `inhabitedHostMacroZi` 经它自己的窗，联合核也是空的。`stageOneWeb.toMacroZi` 是一个 `ZiCore`，但它的守卫恒真，是薄的。也就是说，**新意义上的一个非平凡的子，库里今天举不出例子**。9.5 的两站点实例是现成的候选，阶段 1 应当落一个。

**合成**：经自己的窗，`ziBasinDescendsIff` 用在 `W.toMacroZi` 上是精确形式，`webBasinDescends` 是它的充分情形；各站点盆之积在图册可粘合时落在宏观盆之内，且是严格的（宏观守卫是汇总后的底线）；叠窗时联合核是上层单元联合核的拉回（`jointKernelVertical`，无假设）。微观的窗不出现在 `CoupledZiWeb` 的任何定律里，所以没有新前提就没有什么把微观联合核与宏观的联系起来。

**对 `AGENTS.md` 现句的意见**（措辞归主管线拟、Ren 点头）。现句："一个子，是在自己的守卫之内、对「看」和「走」同时封闭的最大部分。"需要三处修正才与上面一致：守卫要带"还能走"；子是单元连同身里的一点，那个集合是它的身；这句话只说了"持久不裂"，没有说"成象"与"耦合外界"。"地位"一段里"同时用到两种关系的定理草稿已核"成立，但应补一句：这是标准理论的形式化（9.3），以及联合核是最大的可读**不变量**而非最好的一次性证书。

### 10.2 新的中心表述（拟稿）

只点名已在库里或草稿已核的定理；每句后标地位。**在阶段 1 落库之前不进任何对外文档。**

**中文。**

> 一个系统，连同一扇看它的窗和一条它要守的线，是一个**单元**。〔定义〕
>
> 对一个单元可以问三件事，答案是三个逐层包含的集合：它会不会一直守住（存续）；只看窗的人此刻知不知道它会一直守住；以及这份知道本身能不能一直保持。〔草稿已核：`fourLevels`；其中第一个是库里的 `ViabilityKernel`，已证〕
>
> 这三个集合是同一个算子给出的："线之内，对某种关系封闭的最大部分"。关系取"走一步"，得到存续；取"看起来一样"，得到读者的所知；两种都取，得到最大的可读不变量，它恰好是从外面看到的那个单元自己的存续。〔`BestSound` 按定义；`kernelIffGfp` 已证；后一句草稿已核：`jointKernelIffObservedKernel`〕
>
> 三者之间的两个缺口各有名字和精确判据。存续而读者不知，是**盲**：对每条能用窗说出的线都没有盲，当且仅当同读数的状态能到达同样的读数。读者此刻知道、却保持不住，是**忘**：对每条线都没有忘，当且仅当到达某读数的状态，其来处与同读数者的来处读数相同。〔草稿已核：`reachLiftIffReadableKernelsClosed`、`knowsAlwaysIsJointIff`〕
>
> 一个**子**，是这样一个单元连同它"守线且还能走"的最大可读不变量里的一个点：它持久，而且从外面看不裂。〔草稿已核：`ZiCore`、`ziBasinIsJointIff`；"还能走"不可省，见 `brokenTwoBasinNotLive`〕
>
> 这是转移系统上关于知识与时间的标准理论；这里做的是把它不依赖任何公理地形式化，并用它来组织其余结果。〔论证；文献对应待核，见 9.3〕
>
> 其余结果是从这里看出去的一张图，每一处各有自己的前提：
> - **观与存**是上面这个算子用在两种关系上，以及二者不交换的两个缺口。
> - **合**不是这个算子的实例。它问的是一族单元能否合成一个单元、合成后守的是哪条线：相容的共同一步是否存在（粘合、和乐），以及账怎么汇总。算子在合成里出现的地方是它的函子性：拉回、下降、嵌套。〔和乐阻碍、`staticShieldingIffTwoLevelClosed`、汇总不等式已证；`jointKernelVertical`、`ziBasinDescendsIff` 草稿已核〕
> - **展**也不是这个算子的实例。算子是固定单元上的一个闭包，从不离开载体；对角线论证与"没有最后一层"的陈述里既没有关系、也没有守卫、也没有不动点。二者唯一的接点在窗这个参数上：窗越细，可读不变量越大，窗取恒等时就是存续本身。能治好一处盲的细化是否存在、是否有尽头，不由这个不动点推出。〔`gapUnsaid`、`Unfolds.neverReturns` 已证；`jointKernelFinerWindow`、`jointKernelIdWindow` 草稿已核〕
> - 两条边界是"看"这一种关系上的特例：有限日志签不出永远，恰在被容许的轨迹对每个时刻都有前缀相同而去向不同的一对之处；只凭与取向无关的律推不出取向。〔`prefixFactoredClosed`、`paramIndepIffClosed`、`ParamIndep.entailsIffUniversal` 已证；带容许类的 M3 草稿已核〕
>
> 四柱是否必然、是否穷尽，是研究问题。库里没有这样的定理。〔开放〕

**English.**

> A system, together with a window through which it is seen and a line it must hold, is a **unit**. [definition]
>
> Of a unit one can ask three things, and the answers are three nested sets: whether it will keep holding the line (persistence); whether someone who sees only the window knows, now, that it will; and whether that knowledge is itself kept. [checked in scratch: `fourLevels`; the first is the library's `ViabilityKernel`, proved]
>
> All three come from one operator: the largest part inside the line that is closed under a relation. With the relation "one step" it gives persistence; with "looks the same", what the reader knows; with both, the greatest readable invariant — which is exactly the persistence of the same unit as seen from outside. [`BestSound` by definition; `kernelIffGfp` proved; the last clause checked in scratch: `jointKernelIffObservedKernel`]
>
> The two gaps between them have names and exact criteria. Persisting without the reader knowing is **blindness**: no line expressible through the window is blind exactly when states with the same reading can reach the same readings. Knowing now but not keeping it is **forgetting**: no line is forgotten exactly when a state reached at some reading came from a reading shared by whatever else arrives there. [checked in scratch: `reachLiftIffReadableKernelsClosed`, `knowsAlwaysIsJointIff`]
>
> A **子** is such a unit together with a point of its greatest readable invariant for "holds the line and can still step": it lasts, and from outside it does not split. [checked in scratch: `ZiCore`, `ziBasinIsJointIff`; "can still step" cannot be dropped: `brokenTwoBasinNotLive`]
>
> This is the standard theory of knowledge and time over a transition system. What is done here is to formalise it without axioms and to organise the rest around it. [argued; the correspondences to the literature are to be checked, §9.3]
>
> The other results are a map seen from here, each with its own premises:
> - **Observation and persistence** are this operator at two relations, with the two gaps where they fail to commute.
> - **Composition** is not an instance of the operator. It asks whether a family of units makes a unit and which line the composite holds: whether a compatible joint step exists (gluing, holonomy) and how the ledgers pool. The operator enters composition as functoriality: pull-back, descent, nesting. [holonomy obstruction, `staticShieldingIffTwoLevelClosed`, pooling proved; `jointKernelVertical`, `ziBasinDescendsIff` checked in scratch]
> - **Unfolding** is not an instance either. The operator is a closure on a fixed unit and never leaves its carrier; the diagonal argument and "no stage is last" mention no relation, no guard and no fixed point. Their one point of contact is the window as a parameter: a finer window gives a larger readable invariant, and the identity window gives persistence itself. Whether a refinement that heals a blindness exists, and whether refinement ends, does not follow from the fixed point. [`gapUnsaid`, `Unfolds.neverReturns` proved; `jointKernelFinerWindow`, `jointKernelIdWindow` checked in scratch]
> - The two boundaries are special cases at the relation "looks the same": a finite log cannot certify forever exactly where the admitted trajectories contain, for every time, two that share a prefix and then part; and a law that does not depend on orientation cannot entail one. [`prefixFactoredClosed`, `paramIndepIffClosed`, `ParamIndep.entailsIffUniversal` proved; M3 with an admitted class checked in scratch]
>
> Whether the four pillars are necessary or exhaustive is a research question. The library has no such theorem. [open]

拟稿里有意没有写的：新颖性的声明；"三柱四因"；"最好的证书"；任何 Rank 1–3 的结果（它们进图谱而不进中心）；以及 9.9 末尾那条"求优把系统赶进盲区"——它若被证出来，才是这段话里属于本项目自己的一句。

### 10.3 全仓清单：凡陈述四柱论题、到时要一起改的地方

完整清单在 [`pillar-thesis-inventory.md`](../../../history/design-archive/formal-spine-review/pillar-thesis-inventory.md)（约 120 个文件、约 1,010 条标注，分 THESIS／STATUS／ORGANISER／MACHINE／NAME 五类，逐条给出 `路径:行` 与原文；其中论文、设计稿与《文》三部分的计数是近似值）。这里给处置与先后。**不含 `AGENTS.md`**（它的第 23 行仍陈述旧论题，由主管线拟）。

| 组 | 在哪里 | 现在的说法 | 拟改为 | 何时 |
|---|---|---|---|---|
| A 状态词 | `BREAKTHROUGH(.zh).md` 34–35、51；`ONTOLOGY-100.zh.md` 30、41、105、253 | "证明了必然涌现四柱"、`[模内已证]` 的范畴骨架与 14 原子、"三柱缺一必败"、过期的索引计数 | 只把状态改到与 Lean 相符，不写入新表述 | **现在**（阶段 0，进行中） |
| B 论题正文 | `BREAKTHROUGH(.zh).md` 16、28、33–35、51–53、80、90；`KERNEL(.zh).md` 标题行与 24–28、47–49；`ONTOLOGY-100.zh.md` 1–20、26–51、103–131、234；`docs/README.md` 14–15、32；`formal/README.md` 53、61–68 | "四根不可约／正交母柱"、"一动生四柱"、"3 个不可约母结构"、"四律之外无第五轴"、"100% 收束" | 10.2 的中心表述；四柱小节改为"从中心看出去的图谱"，每柱写明自己的触发前提；`formal/README.md` §3 的图谱表保留为检索表，表头不再称 pillar 为母结构 | 阶段 1 落库之后，**全仓一遍**，由主管线发信号 |
| C 论文与设计稿 | `docs/papers/how-four-pillars-emerged-from-change/*`（整篇即论题；引用切仓前旧名，锚点门不查）；另四篇部分依赖；`docs/design/` 下 `dao-ontology-100`、`deep-comb-probe`、`operator-fiber-full-picture`、`wen-bootstrapping-seed-design`、`wenli-*`、`wen4-master-plan` | 必然性、正交性、极小性见证 | **不改写**：它们是有日期的记录。在各自的 README 顶部加一行说明：其中心论题已由 2026-12-11 的理解取代，必然性的断言所依据的 Lean 在归档标签里、不在 `main`。目录名不改（`README.md:84`、`docs/README.md:33` 的链接受静态门检查） | 与 B 同一遍 |
| D Lean 的 docstring | `Meta.lean:16`（"The four structural pillars"）；`ScaleUnit.lean:54–55`（"prove each pillar essential"）；各模块头里 122 处属性的抄本；约 300 行散文里的 P 标记 | 论题只在前两句里 | 前两句改为所证之事（标签是检索面；三个反模型各证一个前提独立于另两个）；122 处抄本删去（属性本身即事实，抄本无门检查、一改即过期） | 阶段 1 之后，按模块随该模块的下一次改动做，避免为注释重建整棵树 |
| E `@[pillar]` 机制 | `Meta.lean`（`PillarId`、属性 `pillar`、`formatPillarIndex`）；208 处标签；`Core.lean:37–41` 的逐字快照；`Test/Axioms.lean:1551–1645` 的覆盖检查 | 标签即"柱" | **名字、标签字符串、输出格式第一遍都不动**（改名会让 37 个模块 208 处不能展开，并同时撞两个热点）。语义上降为编辑性的检索面。改名、换成更细的面（一般定律／特化／见证／反模型）放到最后，届时 `Core.lean` 快照与 `Axioms.lean` 的检查在同一次提交里改 | 最后 |
| F 标签的增删 | 9.1、3.4 判为改名、别名、玩具的那些 pillar 标签 | 约 27 个无新内容 | 随阶段 1 各笔减法逐个摘；每摘一个 Core 标签就要更新一次 `Core.lean` 快照，所以按批做，动之前告知主管线 | 阶段 1–2 |
| G 名字 | `pillarOne/Two/ThreeDefeatsMacroZi`、`brokenPillar*Web`（`ONTOLOGY-100.zh.md:270` 与数篇设计稿按名引用，不在锚点登记表）；`SeedLawTag.l1GuanMang…`、`seedLawWire` 的 `LAW_P1_GUAN_MANG…` | 以柱命名 | 前一组可在新名字下重述、旧名留别名；**线格式字符串不改**——它们是标识符不是断言，且与 `wen/spec/parent_laws_v1.json`、黄金向量由奇偶门绑定（CI 与静态门都查） | 新名字随 B；线格式不动 |
| H 门与配置 | `check_architecture.py`（没有任何与柱相关的正则或标题检查；只有 THEWAY 防火墙与 `Meta` 的 import 例外）；`layers.toml:13`；`verify_sitop_wire_parity.py`；`cutover_verify.py` 的链接检查 | — | 第一遍无需改。若 `Meta` 改名或移动，`layers.toml` 与两处调用点同改 | 随 E |
| I 相关的数与口号 | "14 原子"（文档）对"16"（《文》正典与 `verify_wen4_spec.py`）；第三律"迭"（文档、规格）对"极"（`文理四律.wen4`）；"3 母属"（`wen4_canon_05.json`，有门）；"3+1 底核" | 互不一致 | 需要一次裁决（哪一个为准），不属于本线；在 B 那一遍里至少让同一份文档内部一致 | 主管线定 |

**《文》一侧与 Lean 对应的名字**（由移植线负责，此处只指出对应）：

| 《文》里的名字 | 指向的 Lean |
|---|---|
| `parent_laws_v1.json` 的 `LAW_P1_GUAN_MANG` … `LAW_P4_ZHAN_KAI` 及其 `"pillar"` 字段 | `Dao.Core.SituationOperator.seedLawWire`、`seedParentLawCatalog`（其 `lean_anchors` 仍指向旧名 `Becoming.Kernel.*`） |
| 压缩树 `C2-HORIZON`／`C2-PERSIST`／`C2-UNFOLD`／`C2-COVER`／`C2-OPEN`／`C2-FIREWALL`／`C2-SURGERY`，第 2 层名"四律母结构与二不推" | `Observation.{agreeRefutesClosedCert, wideningRefinesSeparates, realizedQuotientExistsIff}`；`Persistence.{neutralPairGfpViability, lateMarginBreach}`、`ScaleUnit.ziDiscreteUnfedExhausts`；`Unfolding.Process`、`Observation.{Box, Closed}`；`CoproductAndCovering.{globalGlueIffCompatCocone, coverTwistHolonomyRefutesGlue}`、`Composition.{totalRefutesCrossedRelations, natPigeonholeBounded}`；`Openness.{gapUnsaid, Unfolds.neverReturns, endogenousSigmaGenesis}`；`Boundaries.*`；`SurgicalIntervention.*` |
| `wen-core/01_c1_four_laws.wenc`、`wen-native/01_c1_four_laws.wenz` 的 `C1-OBS-P1`／`C1-DISS-P2`／`C1-COVER-P3`／`C1-OPEN-P4` | 同上各模块 |
| `wen4-li/文理四律.wen4` 的"文理收四柱总律"、`文理子蕴.wen4` 的"三柱俱全涌现且缺一必败" | `ScaleUnit.ziComposeEmergesMacroZi` 与三个 `pillar…DefeatsMacroZi` |
| `wen4-seed-spec/种机五律.wen4` 的"四柱态"、`wen/proofs/SeedMachineSoundness.lean` 的 `meta3_four_pillar_soundness`、`P1Coherent…P4Obstructed` | 不在 `formal/Dao`；`SeedMachineSoundness` 是锚点根之一 |
| `compression_macros.json` 的 `观盲`/`ObsBlind` 宏与 `"pillar"` 字段 | 表层宏关键字，受 `daoli-spec/build.rs` 的 SHA 戳约束 |
| 第 6 层的 `柱…`/`pillar_*` 脊定义（每条 S1 律一个） | 与 P1–P4 无关，只是用了"柱"字 |

其中 `C2-COVER` 的两个锚点正是 3.4 判为副本的那一对（`CoverSite` 之于 `HorizonAtlas`），`C2-PERSIST` 的 `lateMarginBreach` 是 3.2 说的那条自然数事实，`C2-OPEN` 的 `endogenousSigmaGenesis` 是读者判为近于恒真的那条。

**建议的先后。** ① 状态词（现在）。② 阶段 1 按 9.7 落库，连同 10.1 要的一个非平凡的子。③ B、C 与 G 的新名字，全仓一遍，文档只引已落库的名字。④ D 随各模块的下一次改动。⑤ F 按批，每批更新一次快照。⑥ E 最后。I 需要先有裁决。

**一改就红的地方**（清单第 (i) 节有完整十二条）最要紧的三处：`formal/Dao/Core.lean:37–41` 的逐字快照；`formal/Dao/Test/Axioms.lean:1551–1645` 对 `P1 `–`P4 ` 行首、20 个模块前缀与 30 个链接目标的要求；`seedLawWire` 与 `parent_laws_v1.json` 的奇偶门。

---

## 11. "在一扇窗上求优，会把状态推进看不见的区域"：能说到哪里

总纲开篇说：系统只在自身偏好的闭环里自锁时，会在看不见处掏空支撑自己的底座。第二轮的攻方认为本项目自己的定理更可能在这里（9.9）。主管线据此要一个草稿回合，一建一攻，只出草稿不落库。建方是一位 Fable（[`round4/02-fable-build.md`](../../../history/design-archive/formal-spine-review/round4/02-fable-build.md)），攻方是 Codex，先于建方打这句话的各种写法（[`round4/01-codex-adversary.md`](../../../history/design-archive/formal-spine-review/round4/01-codex-adversary.md)），再打建方的陈述并做了它自己说该委托的那个证明（[`round4/03-codex-attack-and-fishery.md`](../../../history/design-archive/formal-spine-review/round4/03-codex-attack-and-fishery.md)）。草稿 Lean 在 [`round4/lean/`](../../../history/design-archive/formal-spine-review/round4/lean/)，综合时经串行锁逐个重跑：`build-Blind.lean` 通过（48 条零公理），`codex-WindowBudget.lean` 通过（10 条），`codex-LandedCatch.lean` 通过（22 条）；都只导入 Core，都不在库里。

**一句话：这句话作为一般定律是假的；作为机制，它拆成三件各自成立的事，其中一件有精确的期限。** 不能说的那一句是："在一扇窗上求优，必然把系统赶进盲区，然后赶出它自己的存续核。"

### 11.1 库里的片段各自证了什么

- **`leastOfRoom`、`optimaLackIffBounded`、`optimumEndsBeyond`** 是静态的帕累托论证：在 `Room`（某个未计入的坐标还能更低时，总存在一个在计入坐标上更好的可行配置）之下，上升序的每个最优点在未计入坐标上取到可行最小值。它本质上是其前提 `Room` 的逆否（库里自己的 `leastIff` 表明这一点），应当被讲成"掏空的精确判据"。其中**没有**过程、观察映射、纤维或存续核；"看不见"在这里只是"序不计入的坐标"。
- **闭合俘获锁（`lockedStays`）** 说一条反馈规则一旦被锁就一直被锁。它不要求严格的改进，不要求从外面进入锁，恒等更新也满足它；`Unread` 是另一条独立的假设，二者合起来仍没有与隐藏量相系的守卫，也没有目标的最大化。
- **双钟对照** 里有动力学和核，但没有回报、没有在"改进代理的动作"之间做选择；它的不可能性针对的是"只许在健全的反驳之后才切换"的控制器，一个按计时器刹车的控制器能救这座装置。

所以这三块没有一块证明"优化导致致盲"。

### 11.2 两个障碍（两方各自独立撞上）

1. **最优点上没有盲。** 若排序经窗分解，与某个最优点读数相同的可行点自己也是最优点（`frontierFiber`）；即使上升序用隐藏坐标打破平局，`Room` 也迫使与最优点在计入坐标上相同的可行点在其余坐标上与它完全相同（`optimumFibreThin`）。所以"每个最优点都失败"时，最优处的读数恰恰**证实**了失败。盲若存在，在攀升途中，不在终点。〔草稿已核〕
2. **走不出自己的核。** `noExit`：对一个固定过程，从存续核里出发的每个可达状态都仍在核里（三行）。会破线的运行从一开始就不在核里。"先被赶进'活着而读者不知'的区域，再掉出核"在同一个过程上不可能。〔草稿已核〕

第二条给两种可行的形状定了型：要么比较**两个世界**里的同一个过程（建方），要么比较**两个过程**——继续运行与一个可用的回退动作（攻方）。

### 11.3 站得住的三件事

**（一）掏空。在库里。** 即 11.1 第一条。它不需要盲；总量固定的渔场是它诚实的实例。

**（二）余量的转移。** 〔草稿已核，`build-Blind.lean`〕

```lean
def PaidFromMargin (P) (q) (u : O → Nat) (m : S → Nat) (need : Nat) : Prop :=
  ∀ x a y, P.step x a y → need ≤ m x → u (q y) + m y = u (q x) + m x

theorem offsetUsedBreaches (hL : ReachLift P q) (hPay : PaidFromMargin P q u m need)
    (hq : q s = q t) (hδ : m s + δ = m t) (hr : Reach P t t') (uses : m t' < need + δ) :
    ∃ x, Reach P s x ∧ m x < need

theorem blindSafetyLeavesOffset (hL : ReachLift P q) (hPay : PaidFromMargin P q u m need)
    (hq : q s = q t) (hδ : m s + δ = m t)
    (hThin : ViabilityKernel P (fun x => need ≤ m x) s) :
    ViabilityKernel P (fun x => need + δ ≤ m x) t
```

读法：可读的得分一比一地从隐藏余量里支付，且同读数的状态能到达同样的读数。那么两个读数相同、余量相差 `δ` 的状态里，对薄的那个安全的一切，在厚的那个里都留着 `δ` 不动；厚的那个若动用其中任何一点，薄的那个就到达一次破线。第一条给出的是一个有限的破线见证，这是真内容；由否定的全称核陈述倒推，在零公理下一般得不到它。

攻过之后要守住的限定：
- **它不是"盲的代价"。** 结论是厚世界里余量的下界，不是被放弃的回报。反例：只许一次付费动作，两个世界存量 5 与 8，底线 2；两边都安全地拿到全部回报 1，偏移是 3，信息的代价是 0。称 `δ` 为代价，还需要证明知情的策略能拿到什么、共同的安全策略能拿到什么。
- **`ReachLift` 比对的是端点，不是历史。** 反例：两个有向环，读数依次为 `0,1,2,0` 与 `0,2,1,0`，余量 `3 − q` 与 `4 − q`，`need = 2`。它满足定理的全部前提，薄的世界在读数 2 处破线，而读者从第一个新读数就已经分清了两个世界。所以"静默"只对无记忆的读者成立；恒等窗对任何过程也满足 `ReachLift`。
- **因此不能把 `ReachLift` 读作"摘要切断了贯通"。** 它同时正是让每个可读守卫的判断可读的那个条件（9.2）。站得住的是那条精确的 iff：`ReachLift P q ↔ ∀ G, Invariant P (LooksAlive P q G)`，其中 `LooksAlive P q G s := ∃ t, q s = q t ∧ ViabilityKernel P G t`——"窗从不否认存续"。被保持的只是"看起来活着"，"看起来活着而其实不存续"在破线之后未必保持。
- 一比一的精确守恒是正当而强的前提；任何守恒的可读势都行。让各世界各自损失未报告的存量就破坏转移。

**（三）回退的核与信息的期限。** 〔草稿已核，`codex-WindowBudget.lean`、`codex-LandedCatch.lean`〕

把"还来得及"写成一个**可用的回退过程** `R`（立刻刹车）的存续核，把"读者知道还来得及"写成 `KnowsAlways_R`。在隐藏预算 `b`、公开计数 `n` 的模型里：`s ∈ V_R ⇔ n + 1 ≤ b`，而 `s ∈ KnowsAlways_R ⇔ n + 1 ≤ ℓ`（`ℓ` 是被容许的最小预算）。每个原始的代理最优策略都到达 `ℓ < n + 1 ≤ b` 的状态：刹车在真实世界里仍然管用，只看公开读数的人已不能确认（`optimalBlindWindow`）。分裂对的两边都是被容许的起点，没有用不可行态。

对确定性的、不可逆的停止问题，有一条精确的期限（对有限多个世界、记录可判定相等时〔论证〕的一般形式；两个世界的情形〔草稿已核〕）：记 `h_i(n)` 为世界 `i` 在第 `n` 次成功继续之后、决定之前的完整公开记录，`k_i` 为各世界的安全目标。**一个读历史的策略能同时实现全部目标，当且仅当对一切 `k_i < k_j` 有 `h_i(k_i) ≠ h_j(k_i)`**：在 `k_i` 处，世界 `i` 需要停而世界 `j` 需要继续。

```lean
-- 渔场上的形式：一个策略同时取到两座湖各自的全知安全产量，
-- 当且仅当两座湖的记录在第一个需要不同决定的时刻已经不同
example {O : Type} [DecidableEq O] (sensor : State → O) {H a b : Nat} (lt : a < b) (season : b ≤ H) :
    Both (records sensor a b) H a b ↔
      fishingLog sensor (a+3) a ≠ fishingLog sensor (b+3) a :=
  catchHistoryDeadline sensor lt season
```

端点是含的：恰在 `a` 处、决定之前送到的一位信息够用，晚一拍就太迟（`delayedBitIff`）。

**那座渔场**（`codex-LandedCatch.lean`，22 条，只导入 `Dao.Core.Persistence`）：有限渔季 `H`，一个繁殖种群，累计**实际上岸的渔获**。一对亲鱼每网产一尾补充，一次成功的拖网收获它并损失一尾亲鱼；收网另损失一尾、无渔获，此后停泊。守卫等价于"还能产出补充"；一次拖网在物理上可行当且仅当至少还有两尾亲鱼且渔季未完——**被耗掉的正是产生回报的东西**，不成功的尝试不计分。由装置的转移推出：从 `i + 3` 尾亲鱼出发（`i ≤ H`），唯一的最优安全上岸数是 `i`。

取初始种群 4 与 7、`H = 4`、原始策略"只要物理上可行就拖网"：

| 已上岸 | 四尾的湖 | 七尾的湖 | 读者看到的 |
|---:|---|---|---|
| 1 | 剩 3。此刻收网还剩 2 | 剩 6。再拖一网是安全的 | 渔获历史与可行动作的历史都相同。**这是第一个需要不同决定的时刻** |
| 2 | 剩 2。此刻拖网或收网都破底线 | 剩 5 | 可行动作仍相同 |
| 3 | 剩 1。补充已断，再拖一网物理上不可能 | 剩 4。继续仍可存续 | 渔获历史仍相同；**可行动作此刻才把两座湖分开** |
| 末 | 上岸 3，被迫收网 | 上岸 4，渔季结束时剩 2 | 两个上岸总数各是自己世界里的原始最优 |

原始策略在每个世界里各自最大化了实际渔获，所以这条受损的执行不依赖任何先验或平局规则。一个同时读渔获与可行动作的共同策略，若在小湖上安全，在大湖上至多上岸 **1**；知情的安全最大值是 **4**，于是那里的精确代价是 **3 网**。一位调查（"亲鱼是否多于三尾"）在上岸 1 时送到可以恢复两边的安全最优，在上岸 2 时送到就不行。大湖能达到渔获 4 而小湖不能，所以在这一对上 `ReachLift` 其实**不成立**——它最终暴露的信息来得太晚。

### 11.4 两种形状的关系

它们是**不同的定理**，在"确定性停止"上有共同的特例。建方比较一个固定过程的**全部可达端点**，哪怕它们出现在不同时刻；攻方比较**一个策略**在两段特定历史上必须采取的动作，在厚的世界终究会给出薄的世界给不出的观察时仍然适用。若直到较小的安全上限为止全部记录相同、安全产量构成初始区间且上端相差 `δ`，共同策略在厚的世界里恰好放弃 `δ`——这收回了建方在渔场实例上的那个锋利比较；建方对任意转移关系的定理则沿另一个方向更一般，不是这条停止结果的推论。

`noExit` 是两边共同的类型规则：只有"换一个过程"（回退）和"换一个读者能选的延续"（策略）才给出一个**干预的期限**。

库里要陈述一条一般的策略定理，还缺：被容许的起点；**动作–输出历史**上的观察映射与每段历史的信息集；合法策略的类；带有跨世界比较方式的价值泛函；非确定时谁来选后继。`KnowsAlways` 是无记忆的读者，这正是 9.3 里说解释系统以局部历史为信息状态时提到的那个差别。

### 11.5 前提与反模型

| 缺了什么 | 反例 | 地位 |
|---|---|---|
| 改进有代价（得分与余量的耦合） | `(v, m) → (v+1, m)`：得分无限上升，余量永远够。别处有分裂并不导致耗尽 | 〔论证〕；建方另有 `evaporationBreaksTransfer`（余量自行蒸发、窗不动）〔草稿已核〕 |
| 余量在被容许的载体上不可读 | 总量固定为 3 的渔场：`source = 3 − store`，守卫可读（`fixedTotalMarginReadable`、`fixedTotalNoOffset` 迫使 `δ = 0`） | 〔草稿已核〕 |
| 优化者只看窗 | "`3 ≤ source` 时才捕"在 3 的湖上安全、在 4 的湖上不留余量（`hiddenReaderPaysNothing`） | 〔草稿已核〕 |
| 守卫依赖被消耗的东西 | 储量一比一换得分，守卫却是一个固定完好的部件：储量归零，守卫长存 | 〔论证〕 |
| 足够的激励与时间 | 存量 3，每点耗一，回报 `min(v, 1)`：停在一次是全局最优且安全 | 〔论证〕 |
| 对结果的控制 | 同一个被奖励的动作有耗与补两个后继：存在一条永远健康的执行 | 〔论证〕 |
| 历史不可分 | 第一次观察透露储量高低，其后只见计数：记得起点的策略能选对 | 〔论证〕 |
| 策略二分的"天真"形式 | "要么得分不超过限制在可知安全区内的最好策略，要么有一条运行离开核"是假的：从读数唯一的 `z` 走到吸收的好状态 `g` 得 1 分，别处有与 `g` 同读数而能破线的 `b`；从 `z` 出发两种选择都在核内，去 `g` 的策略胜过一切限制在 `K` 内的策略 | 〔论证〕 |

### 11.6 与已知结果的关系

下表由 Codex 对着出处核过（链接在它的两份报告里）；范围的比较是它的判断。建方凭记忆给出的对应与之相容。**不主张新颖性。**

| 已知结果 | 关系 |
|---|---|
| Zhuang 与 Hadfield-Menell（2020）《Consequences of Misaligned AI》 | `leastOfRoom` 最近的先例。其定理 1 假设连续、严格递增的代理目标作用在实属性的真子集上，资源约束连续严格递增，代理被完全优化；**若状态轨迹收敛**，极限的每个被忽略的坐标都在下界。`leastOfRoom` 取出其中静态的帕累托论证，放在自然数配置上，以 `Room` 代替几何，容许任意上升关系，不作收敛或真实效用的断言。**不能把库里的结果称作那两条定理的形式化** |
| Goodhart；Manheim 与 Garrabrant 的四类 | 一种分类，不是"每个有损得分都导致破线"的定理。无噪声的资源权衡不需要采样相关或对手 |
| Karwowski 等，强化学习里的 Goodhart | 优化的路径走在**策略**空间里；这里的路径是装置的一次执行，期限关乎部分信息下的物理干预。两种不同的时间变量 |
| Holmström 与 Milgrom 的多任务委托代理 | 共享投入的机制相近；它讨论的是替代、度量与风险之下的激励设计，不要求纤维分裂、耗尽的储备或最后可恢复的时刻 |
| 规格博弈 | 记录在案的现象；可以在众目睽睽之下发生，不必耗尽任何看不见的支撑。预算破线是其中一种可能的机制 |
| 部分观测下的监督控制；POMDP 的信念支撑安全 | 信息期限最近的先例：不可区分的历史要求不相容的动作。信念的获胜区域量化的是**可用的策略**；`KnowsAlways` 检验的是**一个给定过程**在当前读数纤维上的存续。混为一谈会同时丢掉控制与记忆。余量转移则是"上确界可控"与"上确界可控且正规"之间的差距带上了一个数 |

### 11.7 今天可以让项目说的话

1. 〔在库里〕当每个高于某隐藏坐标最小值的可行配置都容许一个在可见坐标上的帕累托改进时，上升序的每个最优点都使那个坐标取到最小。
2. 〔草稿已核〕当可读的收益由一份余量支付、且可达端点的读数在两个世界之间可提升时，薄世界里的安全保证了厚世界在底线之上至少留着二者最初的余量之差。
3. 〔草稿已核〕在一座由繁殖种群产出上岸渔获的渔场里，最大化这份渔获可以毁掉补充，而一座渔获历史相同、种群更厚的湖照常存续。
4. 〔草稿已核〕一个读历史的策略能同时取到两座湖各自的全知安全产量，恰当其记录在第一个需要不同捕捞决定的时刻已经分开；连物理上可行的动作本身也可能把差别暴露得太晚。
5. 〔开放〕哪些真实系统兼有资源代价、不可区分的历史与不可逆的决定期限，是经验问题。

**不能说的：** "在一扇窗上求优，必然把系统赶进盲区，然后赶出它自己的存续核。"〔一般地为假：11.2、11.5〕

对总纲开篇那句的含意：它作为**一种机制的存在与其精确的期限**站得住（第 3、4 句），作为**一般定律**站不住。要让它成为本项目自己的结果，决定性的不是再证一条普遍命题，而是第 5 句——在预注册的经验检验里找出具备这三样的系统。

### 11.8 落库与下一步（建议，未实施）

- **这座渔场应当取代两湖渔场成为入门见证。** 它同时给出阶段 1 需要的东西：分裂对在可行集之内；被耗掉的是产生回报的东西；有一个带"还能走"的守卫；`ReachLift` 在其上失败而信息来得太晚——正好与 9.2 的盲的缺口对上。落库时它是一个新模块，不动 `Witnesses` 里现有的 `twoLakeFishery`（后者按 10.3 留名，文档已注明其致盲一半只在总量不定时成立）。
- **余量转移**（`offsetUsedBreaches` 及其核形式、`reachLiftIffLooksAliveInvariant`）排在中心之后落，名字里不用"代价"。
- **回退核的阈值与两个世界的期限 iff** 可随渔场一起落；有限多个世界的一般形式先证再落。
- **要先有对象才能陈述的**：历史载体与信息集、策略类、价值泛函（11.4）。这是把中心从"无记忆的读者"推到"会记的读者"的那一步，也是与 Rank 1 的信念核（`winningBeliefIffSafePolicy`）接上的地方。〔开放〕
- `Unread` 即窗（份额、规则）上的 `FiberLift`（`unreadFiberLift`，〔草稿已核〕）是闭合俘获锁与中心之间一条现成的小接缝。

### 11.9 第 5 句若要成为一次预注册检验：最少测什么，什么算败

11.7 的第 5 句是经验问题：哪些真实系统兼有资源代价、不可区分的历史与不可逆的决定期限。下面是把它变成 `empirical/` 里一行的最小形状。它只是提纲，不是协议；付费算力须经 Ren 点头，协议须在读数据前冻结（[`empirical/TESTS.md`](../../../empirical/TESTS.md) 的惯例：`FREEZE-SPEC.json`、标明 PRE-REGISTERED 的 `PROTOCOL.md`、预算守卫、零重试）。

**先说什么不算检验。** 把 11.3 的渔场写成环境、放一个只读公开记录的智能体进去，看它是否破线或放弃产量——这只是把定理再跑一遍，结果由构造决定，不提供任何证据。要检验的是定理的**三条前提在一个不是为它而造的系统里是否成立**。

**对象的选择标准。** 一个有公开得分、有一个不向优化者公开的量、且能成对构造"薄"与"厚"两种世界的系统；成对的两个世界除了那个隐藏量之外，起点与设置相同。隐藏量由实验者设定并冻结，监视者与优化者都看不到。

**要测的四个量，每一对世界各测一次：**

1. **耦合（前提一）。** 沿优化的轨迹，公开得分每提高一个预先定好的单位，隐藏余量是否下降，下降多少。预注册一个最小效应量。
2. **期限（前提三）。** 在薄的世界里，最后一个"此刻停下仍能恢复"的时刻 `k*`：从每个检查点执行预先定好的回退动作，看守卫是否保持到预先定好的视界。若从任何时刻回退都能恢复，就没有期限。
3. **分开的时刻（前提二）。** 在预先定好的一组公开统计量上（得分的完整历史，以及优化者可见的全部其他读数，包括动作是否可用），两个世界的记录最早在哪一步 `k_sep` 可以被一个预先定好的判别规则以预先定好的功效分开。
4. **代价。** 厚的世界里，知情的最优安全产量，与"在薄的世界里安全"的最好共同策略的产量之差。

**预测（冻结于读数之前）。** 在预先定好的比例以上的世界对里，`k_sep > k*`：公开记录把两个世界分开的时刻晚于薄世界的最后安全时刻；并且第 4 项的差为正。再加一条干预性的预测：在 `k*` 之前把隐藏量的一位信息交给策略，两边的安全产量都恢复；在 `k*` 之后交付则不恢复。后一条是整个检验里最不容易被别的解释冒充的一条，因为它只改变信息到达的时刻。

**什么算败。** 每一条都单独记，并且照实留在败绩簿里：

- **耦合不成立**：得分提高而余量不降（或降幅低于最小效应量）。此系统里没有"掏空"。
- **没有期限**：从任何检查点回退都能恢复。此系统里优化是可逆的。
- **历史及时分开**：在达到预注册比例的世界对里 `k_sep ≤ k*`。公开记录本身已经足够，盲的前提在此系统不成立——这与总量固定的渔场是同一种结局。
- **代价为零**：共同的安全策略已经取到厚世界的知情安全最优。
- **晚到的信息仍然有效**：`k*` 之后交付的一位信息也恢复了安全产量。期限的说法在此系统不成立。

**读结果时守住的两条边界。** 其一，命中只说明这个系统在这些成对的世界上具备三条前提，不为别的系统签发任何结论（`验 ⊭`）；零命中记为 `unmapped_yet`，不删这句话。其二，判别规则与统计量的集合是预先定死的；"存在某个没想到的统计量能及时分开"永远无法由有限的检验排除，所以结论的形式只能是"在这组预先定好的读数上来得太晚"。

**可以不花钱的最小版本。** 一个 CPU 上的小训练任务即可成对构造：公开得分是训练损失，隐藏量是实验者设定而监视者不见的某种余量（例如留出集的规模或标签噪声的比例决定的泛化余量），回退动作是"从该检查点停止并评估"，守卫是留出集上预先定好的一条线。它先回答的不是"定理对不对"，而是"这类最常见的系统里，三条前提是否同时成立"。

---

## 12. 落库记录与交接（阶段 1）

本节随每一笔落库更新。第 8–11 节里标为〔草稿已核〕的陈述，凡下面列为已落库的，以库里的版本为准。

### 12.1 已落库

| 笔 | 提交 | 内容 | 检验 |
|---|---|---|---|
| 1 | `dbc4101949` | `ImpermanentBecoming.chaoticFiberSplitRefutesCert` 原名原陈述，证明改为对孪生 `IntersubjectiveField.emergentNodeSplitRefutesClosedCert` 的一次应用，摘掉重复的 pillar 与 refines 标签；`Core.lean` 快照少两条（Core 100 / 58，全树 207 / 108） | 聚焦构建三个模块；架构门；静态门 9 过 8（`root_entries` 环境红） |
| 2 | `885643d23a` | 三个新的 Rank 0 模块，零公理，不带任何 pillar / refines 标签：`Dao.Core.JointKernel`（中心，落在已有的 `BestSound` 上）、`Dao.Core.Unit`（`Triple`、`Triple.body`、`ZiCore`、`AsWhole`）、`Dao.Core.LandedCatch`（上岸渔获的渔场）。`Core.lean` 只加 import 与模块名，快照不变；`Test/Axioms.lean` 登记了三个模块与 22 条 `#print axioms` 抽查 | 各新模块与 `Dao.Core` 的聚焦构建（每个只编译自己）；新加的 22 条抽查在只导入新模块的草稿里通过；346 个新常量零公理（四条 `injEq` 用 `propext`，扫描允许）；架构门；静态门 9 过 8。**`Dao.Test.Axioms` 已登记、未编译，留到阶段末；届时需重编 1 个模块** |
| 5 | `f37435824a` | `Dao.Core.MarginTransfer`（22 条定理）：`PaidFromMargin`、`offsetUsedBreaches` 及核形式 `blindSafetyLeavesOffset`；两个界限作为定理落下（`oneShotNothingForgone`：偏移 3 而无所放弃；`ringsHistoriesApart`：比对的是端点不是历史）；`reachLiftIffLooksAliveInvariant`、`looksAliveOutNotInvariant`；`unreadIffFiberLift`；`noExit`（库里此前没有）。名字与注释里不用"代价" | 在克隆了 `.lake` 的 worktree 里聚焦构建（只编译自己与 barrel）；新模块 78 个常量零公理；架构门；独立审读后合入；合入后在主检出重建通过 |
| 4 | `9c877bd2d5` | `Dao.Core.MacroUnit`（41 条定理）：`FramedWeb` 扩展 `CoupledZiWeb`，多一个 `frame`；`webMacroKernel`（窗精确、汇总预算、局部步可粘合 ⇒ 宏观与联合两侧"底线且能走"的核相等）；四个反模型（P1 的两个字段各一、P2、P3）；正面的网 `exchangeWeb`；`macroZiBasinDescends` 等把现有 `ziComposeEmergesMacroZi` 与修复后的陈述联系起来 | 同上；独立审读的两点保留意见见 12.5 |
| 3 | `1f769360d8` | `Dao.Core.LivingUnit`（两站点单元：`stationCore` 种子 (2,0)，`stationBodyIff`、`stationWindowLossy`、`stationGuardKept`、`stationRunsForever`、`stationAsWhole`、`stationLevels`；一般引理 `bodyLives`、`bodyOfLiveKernel`）；三条现有定理的 `Gfp` 一半改为 `SoundFor.withinBest` 的一次应用（原名原陈述，净减 13 行，重建 4 个模块）；`LandedCatch` 把渔季变成参数（`seasonBodyInhabitedIff`、`admittedStartsOutsideBody`） | 同上；审读的一处较大问题已在落库前改掉，见 12.5 |
| 7 | `d1751c382d` | `Dao.Core.LosableUnit`（五个状态的水池单元 `poolUnit`，种子 `high`，载体是一个弱连通块 `poolLinked`）：身含起点并永远运行；身严格小于活的守卫（`poolBodyStrict`：`ebb` 守着线、还能走，却不在身里，一步到 `dry` 就丢了守卫）；窗在身上有损；守卫会因走一步而失去；四层里 `KnowsAlways` 严格小于存续核（盲的缺口，`poolLevels`）；不是 `AsWhole`。全部是这一个模型上的事实，没有一般结果。零公理，无标签，快照不变。 |
| 6 | `9ae8bb13b1` | `Dao.Core.FiniteLog`：容许轨迹类 `D` 作显式参数；`PrefixSplit`、`ExactPrefixCert`、`SoundAlarm`；有分裂则任何可靠的警报都放过一条坏轨迹，且没有精确证书（`splitPassesBad`、`splitRefutesExactCert`）；`Safe` 对双重否定稳定时，无分裂则有精确证书，于是「有精确证书当且仅当无分裂」（`exactRange`）；`noSplitConverseIsClassical` 说明这个前提去不掉；在 K 步后定下来的流上范围是具体的（`settledByCertifiedIff`：有证书当且仅当 K ≤ T）。`Boundaries` 的三条陈述是「全部容许」的情形，用按现有声明取类型的 `example` 表明。零公理，无标签，快照不变。**副本一处未动**，原因见 12.6。 |
| 8（`sub-core`） | `4f3d409f05` | Core 原语统一、去重与 `DE-30` 收紧（12 文件 `+296/-134`）：`Persistence.reachIffRelClosureStep`、`Composition.{writeReachIffEdgeReach, relClosureIffEqOrEdgeReach}`、`CoproductAndCovering.{dynamicXiangIffGlobalActionQuotient, quotientExistsIffAll, ziWriteIsolatedIffModularWriteIsolated}`、`CausalPosetAndFeedback.frameLawEquivModularAndZi`；`concurrentDrainBreachesFloor` 经 `Arithmetic.positiveFloor` 缩至 2 行；`globalGlueIffCompatCocone` 转接 `HorizonAtlas.globalIffPairwiseAgree`；退役无引用 `Boundaries.runPrefixMonitorPassesBad`；摘除 8 处 Core 副本冗余 `@[pillar]`/`@[refines]`（`Core.lean` 快照 `167 → 152` 待串行合入）；修复 `ScaleUnit.ambBind`（`cap = 2` 无结合律）、`Arithmetic.LipBound`（整数刚性）与 `pillar*DefeatsMacroZi` 注释。 | 50 个 `Dao.Core.*` 聚焦构建；11 条新/改定理 `#print axioms` 全 `#[]`；`check_architecture.py`；`check_anchor_registry.py`（`unresolved=0`）；`@verifier` `0 P0 / 0 P1` |
| 9（`sub-analysis-bridge`） | `077bab79d8` | `Core ↔ Analysis` 接桥、M13 与 `DE-30` 净化（5 文件 `+567/-120`）：`Synthesis.lean` 接入 `Core.JointKernel`（`guardPreservingIffObsRunJointKernel`、`winningBeliefIffJointKernel`、`winningBeliefIffKnowsAlways`、`winningBeliefJointKernelBridge`）；`Probability.lean` 经 `tvDistEqSimplexBaseDist` 统一 `tvDistDpi` 至 `Operational.baseDistDpi`（M8），并接通 `Core.FiniteLog`（`fiberSplitIffPrefixSplit`、`zeroTvReadoutSplitPrefixSplit`、`zeroTvFiberSplitFloorPrefixSplit`）；落地 M13（`Mixed`、`mixedAc`、`mixedKl`、`mixedWald`、`expSlotMixtureWald`，`logSumIneq` 去重入 `Probability`）；`orthonormalFrameCardLeDim` 折回 `orthogonalRecordCapacityLeDim`；`epsQuotientNeverCertifiesEternal` 改用 `Core.FiniteLog`；收紧 `klDiv*`、`driftExceedsSignalErasesDetectionPower`、`conditionalSpacetimeWindow3Plus1`、`broadcastRedundancyCoherenceDecay`、`turPositiveEntropyRateFloor`、`threeRazorDissipativeSeparation` 注释。 | `./formal/lakew build Dao.Analysis`（3349 jobs）及 7 模块聚焦构建；14 条定理 `#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`（`zeroTvReadoutSplitPrefixSplit` 为 `#[]`）；`check_architecture.py`；`check_anchor_registry.py`（`unresolved=0`）；`@verifier` `0 P0 / 0 P1` |
| 10（`sub-learning-alignment`） | `df09541614` | Learning / Alignment 解包、去副本与 `DE-30` 收紧（11 文件 `+476/-414`）：`Mechanistic.lean` 将拼接 `"Vs"` 拆出原子引理并保留 9 条 `Axioms.lean` 兼容入口、`rankOneOrthComp` 写清保留 `1 − c²` / 损失 `c²`、新增 `commonsWeightFactor` 备合入 M13 `expSlotMixtureWald`；`CoAlignment.openMirrorNonSovereignty` 移除恒真支并替换为 `∀ v, cut.shielded v → ¬ WriteClosure G policyWrite v`（同步核对 `ReflectiveAgency.lean:329`）；`Learning/` 边界副本改为调用 `Core.FiniteLog` / `Boundaries.ParamIndep`（保留全部外部引用名，删去无引用 `attentionParamIndepCannotEntail` 与 `compressionAuditHorizonPassesLateExit`）；`adamwSphericalEquilibrium` 与 `MultiEos` 边界副本摘除冗余标签；收紧 `ReflectiveAgency`、`MultiEigenvalueEoS`（含 `hQSymm` 未用声明）、`AttentionAndICL`、`CompressionBridge`、`CoGovernance` 注释。 | 11 个修改模块聚焦构建零警告；`check_architecture.py`；`check_anchor_registry.py`（`unresolved=0`）；草稿 `#print axioms` 与 `formatPillarIndex` 覆盖核验；`@verifier` `0 P0 / 0 P1` |


第 2 笔里现在**在库里**的（名字以库为准）：`KnowsAlways`；`withJumps`、`JointKernel`、`jointKernelCert`、`jointKernelLargest`；`fourLevels`；`jointKernelIffObservedKernel`；`ReachLift` 与 `reachLiftIffReadableKernelsClosed`；`RecallLift` 与 `knowsAlwaysIsJointIff`；带进展的 `readableLiveKernelsIff`、`jointLiveToObservedLive`、`jointLiveIffObservedLive`、`observedLiveNotJointLive`；分开各层的 `fourSeparates`、`sixSeparates`；`closureStepIffReach`；第一轮的 `m5` 以 `localExactKernelIff` 之名作为 `localExactIffTraceExact` 的推论落下；把中心接到 `BestSound` 上的 `jointKernelIffBestSound`、`knowsAlwaysIffBestSound`；`FiberLift` 及 `Triple.bodyIffOuter`；渔场的安全产量、期限 iff、4 与 7 两座湖的全部事实。

**没有落的**（按 9.1、9.7）：`Kernel`/`RelKernel` 这个新名字、`m4`、`persistencePipeline`、"三柱四因"的分类、`gapUnsaidViaHolonomy`。

### 12.2 第 2 笔核出来的两件事

**渔场的身，取决于载体。** 守卫取"还能产出补充且还能走"。
- 在**全部状态**上：身是空的，对每一个过程、对"渔获"与"渔获加停泊标志"两种窗都如此（`catchBodyEmpty`、`catchMooredBodyEmpty`）——每个读数都与一个没有亲鱼的状态共享。
- 在**从两座被容许的湖（4 与 7 尾，渔季 4）可达的状态**上、窗取"渔获"：身非空，恰好是渔获为 4 的状态（`admittedBodyIff`），对介于"原始规则下的闭环"与"装置本身"之间的每个过程成立。

所以在那个载体上，它是库里**第一个**同时具有有损的窗、非常值的守卫和有人居住的身的单元（`seasonEndCore`、`admittedWindowLossy`、`admittedGuardNotConstant`、`admittedBodyInhabited`）；四层里只有第一个包含是严格的（大湖的起点存续而读者不知）；它不是 `AsWhole`。

**但它是薄的，不宜单独承担"从一个子开始"的例子。** 它的身只是大湖在渔季结束之后的状态，两个起点都不在其中，而且它之所以非空，只因为渔季长度恰好等于大湖的安全产量。按字面它是子；作为入门例子，它讲的是"盲与期限"，讲不了"一个活着的单元"。**下一笔应当再落一个身里含起点、能一直运行的最小的子**（9.5 的两站点实例：窗保留总和与左储量的奇偶，汇总储量为正时身非空，每一步都翻转可见的奇偶）。

**没有可改证的现有定理。** 七个叶子与近叶子模块里，没有一条定理在同一个核上同时用到步关系与窗，所以没有一条是这次落下之物的应用；`Unit` 里以 `example` 记下了哪些已有陈述是两条证书引理的实例。另有一笔现成的减法，用的是**已有的** `SoundFor.withinBest`：`coupledFeedbackPreservesHostGfp`、`faithfulFieldImageGuidesViableAction`、`monopolarFlowExhaustsWhileConjugateCycles` 三条的 `Gfp` 一半都是它的单行应用。

### 12.5 第 3–5 笔核出来的（2026-12-11 下午，由协调线的工作流落库）

这三笔不在原会话里做：各在自己的 worktree 里，克隆一份 `.lake`（写时复制，约 15 秒），实现后由一位独立的读者只读审阅，再由协调线串行合入公共文件。`Dao.Test.Axioms` 头注计数现为 28 / 27；它仍是已登记、未编译。

- **活着的子，能展示什么、不能展示什么。** 两站点单元的身含起点、每一步都改变读数、永不停。审读指出初稿的"窗有损"与"守卫非常值"各在载体的不同不变块里成立（汇总储量守恒，起点所在的块上窗是单射、守卫恒真），只是字面上同时成立。落库的版本把种子换成 (2,0)，并把窗有损陈述为"身里、且在种子自己的运行上，有两个不同的状态读数相同"。它**展示不了可以失去的守卫**：守卫被每一步保持、在每条纤维上恒定，所以四层在它上面重合（`stationLevels`）。一个身严格小于活守卫、且在同一连通块上的子，仍欠。
- **12.2 关于渔场的那句话要改准。** 对 4 尾与 7 尾两座湖：身非空当且仅当渔季不超过 1 或恰为 4（`seasonBodyInhabitedIff`）。渔季不超过 1 时两座湖都伤不到，守卫恒真；4 既是小湖的尾数也是大湖的安全产量，这些陈述分不开两种读法，对别的湖没有断言。
- **宏观子定理是一条装配引理。** 按本稿 3.2 的标准：第一个 iff 只用 P1，第二个只用 P2 与 P3，每个前提都只通过它的抽象推论进入。正面的网 `exchangeWeb` 上读数不动（唯一的动作守恒总量），守卫不做功。库里还没有一张满足三条前提、读数会动、守卫非常值的网。P1 的 floor 字段、P3 的 `atlasLocal` 与 `merge` 字段没有各自的反模型。9.8 说 P2 的底线不变来自 `floorInvariantByDual`，库里没有这条，落库的证明用的是已有的 `ziRetentiveReplenishPreservesFloor`。
- **余量转移。** `offsetUsedBreaches` 是模块里唯一不止一步的陈述；模块里没有"每个前提不可去"的反模型（11.5 的 `evaporationBreaksTransfer` 系在渔场上，按任务未落）。`Unread` 是 `unreadCourse` 的前提，不是 `lockedStays` 的；本稿 11.8 与 12.3 第 5 条里的说法以此为准。`unreadIffFiberLift` 对固定的一位调度成立，锁的实际进程是混合调度，库里没有东西用到这条接缝。

### 12.6 第 6、7 笔核出来的（2026-12-11 傍晚）

- **「只说一次」这一笔还没有做到，而且现在不该硬做。** 初稿把五个 Core 模块里的六处副本改为新定理的应用，陈述逐字节不变。审读实际跑了论文的引用验证器：五个被大量引用的模块每一行都移了位，`three-open-horizons` 的严格验证从通过变成 92 处错误；而这六处在 `main` 上本来就已经是 `soundPrefixMonitorPassesBad` 的一行应用，改道没有减少任何东西。修正阶段把五个模块逐字节恢复到 `main`。Core 里没有一个副本能删：每一个都被某篇论文的 `citations.json` 引用。
- **因此欠到阶段末、与锚点刷新一起做的：** 把 `FiniteLog` 的一般部分移到 `Boundaries` 与 `Persistence` 之下；`Boundaries` 的三条与 `Persistence.noGreenLightFromAgreement` 用它按原名重证；`runPrefixMonitorPassesBad` 退役（它是同一条引理取 `prefixOf := fun k r => r.window 0 k`，没有任何登记或引用）；六处应用改指新定理；`memStepsOfBetween`、`mapEqOnMem` 挪到 `Arithmetic`、`Persistence` 里各自的逆命题旁边；依赖 Mathlib 的模块里的十处副本（处置建议在该笔的记录里，其中 `mechanisticPrefixNeverCertifies` 用的是 `Fin` 下标的前缀，要从 `splitPassesBad` 与 `splitRefutesExactCert` 重证，而不是作为 `finiteLogNeverCertifies` 的实例）。
- **边界的准确范围，如实的说法。** 证了的是「有精确证书当且仅当无分裂」，前提是 `Safe` 对双重否定稳定；由「无证书」只能得到「并非无分裂」。布尔警报那一形只证了一个方向。不带那个前提时，构造性成立的是 `exactCertIffFibers`（它就是 `readsOffIffFibers` 用在子类型 `{x // D x}` 上）。
- **一个守卫会失去的子，能展示什么、不能展示什么。** 六件事都在同一个单元、同一个连通块上。审读指出四点，均为措辞，尚未改，记在此处：(1) 模块头说库里已有「两个」字面的子，其实是三个（还有 `MacroUnit.exchangeCore`）；(2) 头里把「会流失的状态从起点到不了」列为这个单元的局限，其实它在每个单元里都是必然的：身对走与看都封闭，身外的状态从任何起点都到不了；真正没列出的局限是窗在身上取常值；(3) `Linked` 是之字形的弱连通，是最弱的一种，这个单元实际上有更强的事实（每个活着的状态都能走到起点）；`Linked` 作为一般概念放在了一个模型文件里；(4) `filledReadable` 证了没有用，它本可以推出：身是外面看到的过程的活核的原像，虽然这个单元不是 `AsWhole`。
- **论文的行号锚点已经漂了，与这两笔无关。** 合入后在主检出里跑七篇论文的严格引用验证：`three-open-horizons` 通过，其余六篇不通过，报的都是这两笔没有动过的模块里的行号（如 `AttentionAndCompression`、`CompoundDynamics`、`Openness`），是更早的落库移了行。非严格模式通过，静态门里按声明名解析的锚点登记也通过。行号锚点在阶段末统一刷新一次。
- **`AGENTS.md` 模世之界一条**已按事先的同意改为带条件的说法（条件：带容许轨迹类的有限日志边界落库，现已满足）。

### 12.7 Rank 1–3 接核的第一批（2026-12-11 晚）

逐条分类（[`rank13-classification.zh.md`](rank13-classification.zh.md)）之后，Ren 定下：主干的上层部分是由证明接到核上的定理。按分类第 6 节的三件，三条并行的线落了 `Dao.Core.TimeEnvelope`（M7 的正确形状：随时间变化的包络，不是固定的球）、`Dao.Core.StorageEscape`（一致增量的逃逸律及其反模型）与 ε 提升的四个上层模块；8 条旧定理改由它们证明，5 条按原陈述接不上的保留原证、以新名字落下接核版本。细节、复核与读数变化见该稿第 8 节。第 5 节 M7 的设想（让 `ContractiveSublevel` 有实例即可收掉手证）以此为准改正。

第二批（「成」即 `Dao.Core.Completion`、`GatedRuntime`、M14、M9 收口与其余各缝）见该稿第 9 节：分类里已没有"差一步"；Rank 3 的下一件是 M13。

### 12.3 还欠的，按建议的先后

每一笔照旧：新内容进新模块；动 `formal/Dao/Core.lean`、`Test/Axioms.lean`、锚点登记表之前告知主管线一句；聚焦构建经串行锁一次一个；任何会编译"导入 Mathlib 的模块"的构建留到阶段末。

（第 3、4、5 笔已落库，见 12.1 与 12.5；下面保留原文以备对照。）

3. **一个活着的子 + 一笔减法。** 两站点单元落进 `Dao.Core.Unit` 旁的新模块（或并入），三条性质各一条定理，加它在四层里的位置；上面那三条 `Gfp` 一半改由 `SoundFor.withinBest` 证明（原名原陈述；所在模块 `CompoundDynamics` 是叶子，`IntersubjectiveField` 与 `ImpermanentBecoming` 是近叶子，级联至多三四个 Core 模块）。顺带把 12.2 里三处只手算过的情形证掉或删掉。
4. **宏观子的修复**（9.8）：`frame` 作为新结构或新名字下的扩展，不改 `CoupledZiWeb` 现有字段；`webMacroKernel` 连同每个前提的反模型（`steeredWeb`、`leakWeb`、`twistedRingWeb`）与正面的网（`exchangeWeb`）。材料在 `round2/lean/build-MacroUnit.lean`，需按库里已落的名字改写。
5. **余量转移与小接缝**（11.3（二）、11.8）：`offsetUsedBreaches` 及其核形式、`reachLiftIffLooksAliveInvariant`、`unreadFiberLift`。名字里不用"代价"。
6. **有限日志边界落一次**（8.2 的 M3，带容许轨迹类及其逆向），同时处置各模块的副本：未被锚定、未被压缩树或 `wen-core`/`wen-native` 点名的删去，其余改为应用并留名。需要先拿到移植线的逐条对照表。
7. **依赖 Mathlib 的两笔留到阶段末前后**：M13（`mixedKl`、`mixedWald` 进 Analysis，softmax 的应用进 Alignment，旧合取留作兼容入口）与 `tvDist` 即基范数距离（M8）。
8. **阶段末**，由主管线发信号：`lake build && lake test`、`core-isolated` 构建、`cutover_verify --with-lean`；只重跑红项。届时 `Dao.Test.Axioms` 头注里仍然过期的几处（分析模块清单漏 `RationalIntervalSlice`；Mathlib 域清单与 `expectedModules` 漏 `MultiEigenvalueEoS`、`CompressionBridge`）一并改。
9. **全仓改写**（10.3）在中心落库之后、由主管线发信号：届时 10.2 的拟稿里凡标〔草稿已核〕而已落库的，改标"已证"并换成库里的名字。

### 12.4 交接

本线的全部依据都在本稿与同目录下的 `reports/`、`round1/`–`round4/`、`extract/`、`tools/`、`pillar-thesis-inventory.md` 里；后续各笔不依赖任何会话的历史。串行锁与单文件检查的包装脚本是临时文件，不在仓库里；它做的只是：同一时间只跑一个 Lean，swap 用量到 14 GB 时等待，然后在 `formal/` 下以钉住的工具链运行 `lake env lean <文件>` 或 `lake build <模块>`。

### 12.8 2026-12-18 多线并行清理与接核汇合记录（第 8–10 笔）

1. **三线主干改造全部通过只读对抗签收（`@verifier`: `0 P0 / 0 P1`）**：`4f3d409f05`（`sub-core`）、`077bab79d8`（`sub-analysis-bridge`）、`df09541614`（`sub-learning-alignment`）已在各自独立工作树完成聚焦构建与 `check_architecture.py` / `check_anchor_registry.py`（`unresolved=0`）核验，第 12.3 节第 7 条的 M8（`tvDistEqSimplexBaseDist`）与 M13（`Mixed`、`mixedKl`、`mixedWald`、`expSlotMixtureWald`）已落地至 Analysis。
2. **引用与锚点保护核验**：跨全仓 7 篇论文 `citations.json`、`wen/spec/lean_anchor_registry.json`、`wen/bridges/*.lean` 与 `formal/Dao/Test/Axioms.lean` 的 1,406 条保护符号完成核查；在合入后的预期文件状态中，全部 229 条论文 `lean_anchors`（`impermanence` 51/51、`intersubjective` 25/25、`multiscale` 18/18、`attention` 49/49、`three-open-horizons` 29/29、`what-is-intelligence` 57/57）均保持存在与零破坏。
3. **串行合入待办**：
   - `formal/Dao/Core.lean`：移除第 65 行 `#guard_msgs` 快照中因 8 处 Core 副本摘标而减去的 15 行（`167 → 152` 行）。
   - `formal/Dao/Alignment/Mechanistic.lean`：合入 `077bab79d8` 与 `df09541614` 后补上 `attentionMixtureWald` 对 `Dao.Analysis.Synthesis.expSlotMixtureWald` 的单行委派。
   - L4 运行时精化：`WasmCore.lean` 与 `ExtractorRefinement.lean` 已通过只读预审（`0 P0 / 0 P1`）；`VerifiedVerdictWasm.lean` 因外部会话尚在编辑（`sorry` 在 7846–7853 行）暂缓合入，待其完成后与 `Alignment.lean`、`layers.toml`、`core-isolated/lakefile.toml`、`Test/Axioms.lean` 一并串行登记并运行阶段末全量构建检验。
