# 形式化主干（`formal/Dao`）独立审阅与重构方向

> **状态：审阅记录与方向稿；尚未实施任何改动。** 2026-12-11，审阅对象是 `main` 的 `802c0538b7`；到 `e25b44c1d2` 为止 `formal/` 与 `docs/{KERNEL,ONTOLOGY-100,BREAKTHROUGH}.zh.md` 没有变动。
>
> **怎么来的。** Ren 问了三件事：《文》之外的形式化证明是否已经优雅、结构最优；所有结果是否真的互相贯通；它的表示（representation）如何。两路独立地读同一棵树，互相看不到对方的结论：
> - 一路是八个只读的 Opus，各读一片（Core 三片、Analysis 两片、Learning、Alignment 与守卫、讲述对照 Lean），外加一份从已编译环境抽出的声明级依赖图；
> - 另一路是 Codex Astra（ultra），自带子代理。
>
> 本稿由 Fable 综合。第 1–7 节是发现，第 8 节起是方向（两轮共同思考之后写入）。
>
> **证据的地位。** 没有跑构建或测试；`lake build`、`lake test` 与公理扫描当天已另行通过（[`docs/REVIEW-2026-12-11.md`](../../REVIEW-2026-12-11.md)），所以"能不能编译、有没有 sorry"不是这里的问题。下文每条事实标一种地位：
> - 〔机械〕：对已编译环境的计数，可用 [`tools/`](tools/) 重跑；它只说明谁引用了谁，不判断陈述强弱；
> - 〔读码·已复核〕：读者读到，综合时又对着源码核过；
> - 〔读码〕：读者读了陈述和证明并给了位置，综合时没有逐条复核；
> - 〔手推·已复核〕／〔手推〕：从定义手工推出的反例，前者综合时重推过；
> - 〔论证〕：提出的重构或新定理，还不是 Lean 证明；
> - 〔开放〕：还不知道。
>
> 九份原始报告原样留在 [`reports/`](reports/)，每条发现的 `路径:行号` 以它们为准。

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

重跑方法：在 `formal/` 下 `lake +leanprover/lean4:v4.30.0-rc2 env lean ../docs/design/formal-spine-review/tools/depgraph.lean`（只读已编译的 olean，约半分钟，不触发构建），再在输出目录运行 `tools/analyze.py`。当天的完整输出在 [`tools/analysis-2026-12-11.txt`](tools/analysis-2026-12-11.txt)。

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
| `wellMixedCostlyPunisherCollapse` 的 docstring | `xP < cPun/(cPun+kPun)` 是"精确阈值" | 按它自己的收益式，纯 (D,P) 下 `π_P − π_D = (kPun + cPun − cCoop)·xP − cPun`，交点是 `cPun/(kPun+cPun−cCoop)`；写出的阈值只是充分条件 | 〔手推·已复核〕 |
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

三位各想一个问题，互相看不到对方：一位 Fable 想"为证 → 懂 → 说的长程，主干现在该怎么立"（[`round1/02-fable-architecture.md`](round1/02-fable-architecture.md)），一位 Fable 想"四柱背后真正成立的定理是什么"（[`round1/03-fable-pillars.md`](round1/03-fable-pillars.md)），Codex 接着上一轮挑另一侧的错、把接缝定理写成 Lean、并排出与移植线的先后（[`round1/01-codex-astra-ultra.md`](round1/01-codex-astra-ultra.md)）。这一轮允许对单个草稿文件做 Lean 检查。

**本节的证据地位。** 〔草稿已核〕指：陈述与证明在 [`round1/lean/`](round1/lean/) 的草稿文件里，对着 `main` 已编译的 `Dao.Core` 检查通过，综合时重跑过；它们**不在 `Dao` 库里**，没有过架构门，也没有进公理扫描。除注明者外，草稿里的定理 `#print axioms` 为空。

### 8.1 三处独立的汇合

1. **P1 与 P2 是同一个算子用在两种关系上。** 两位 Fable 各自得到，Codex 的 M5 是二者之间的迁移律。定义 `Kernel R G := Gfp (guardBoxOp R G)`，即"`G` 之内对 `R` 闭的最大部分"。取 `R` 为同纤维得 `BestSound`（观盲），取 `R` 为步进得 `ViabilityKernel`（存续）。两个等同库里都已证过，但没有一条定理同时用到两种关系。
2. **律迁移的充要条件是路径条件。** Codex 的 `m4` 与架构 Fable 的 `lawTransferIffPathSim` 是同一陈述，各自证出。〔草稿已核〕
3. **存续必须带上"还能走"。** `ViabilityKernel` 是不变核，卡死在守卫之内的状态也在其中。两位各自指出，并各自给出同一修复：守卫取"`G` 且有步可走"。

另有三点一致：境不应做成 Lean 里的一等对象；"最值得说"不属于证明核；移植应先取母定理。

### 8.2 现在有 Lean 草稿证明的

**一个核（K0）。** 〔草稿已核〕[`round1/lean/arch-MotherA.lean`](round1/lean/arch-MotherA.lean)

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

**透过一扇窗能签发的最好的存续证书（U1）。** 〔草稿已核〕[`round1/lean/pillars-Joint.lean`](round1/lean/pillars-Joint.lean)。把"在纤维内跳"作为一种额外的步加进过程，取它的存续核：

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

**律迁移与核的下降（K2，即 M4、M5）。** 〔草稿已核〕[`round1/lean/codex-Spine.lean`](round1/lean/codex-Spine.lean)、`arch-MotherA.lean`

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

**一条每个前提都做功的充分性定理（U4）。** 〔草稿已核〕[`round1/lean/pillars-Pipeline.lean`](round1/lean/pillars-Pipeline.lean)：精确投影（P1）、底线不变（P2）、底线之上总有步（P3）三条前提，推出联合过程与宏观过程各自"底线且能走"的存续核。**对它的保留见 8.5。**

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
- **`@[refines]` 换成从证明项检查的 `@[instance_of M]`：** `M` 确实被应用，且不是每个前提都原样传过。`@[pillar]` 只留在母律上，其余声明的柱由它所到达的母律推出；或如 Codex 所说，降为编辑性的检索面，与"一般定律／特化／见证／反模型／拟议的类比"并列。原型已在真实声明上跑通（[`round1/lean/arch-MetaB.lean`](round1/lean/arch-MetaB.lean)）：找出 `agreeRefutesExactClassifier`、`noCutImpliesSelfRefitClosureWall` 是纯别名，`ziCoherenceIffYunNoSplit`、`ziComposeEmergesMacroZi`、`endogenousSigmaGenesis` 的 `@[refines]` 目标根本没被应用。原型的限度：只看顶层前提，作为命令而非属性处理器运行。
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

第一条桥对 `agreeRefutesClosedCert` 是合适的：它被 15 个模块、36 个声明使用，陈述不会变。建议第二条对 `readsOffIffFibers`，因为前者是后者的实例，桥两端于是能表达"实例即应用"。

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

- 先在 Lean：从已编译的证明项可以机械抽出"用到的前提、原样传过的前提、前提连通分组、`apply` 后剩下的目标"（原型在 [`round1/lean/arch-MetaB.lean`](round1/lean/arch-MetaB.lean)），"前提不可去"的反模型也由核检查。《文》这边今天没有等价的抽取。
- 归《文》：8.4 的裁决是境不做成 Lean 里的一等对象。Lean 交出的是每条母律的最小前提串和前提地位表；把它们组织成境树、记录"当前的境如何满足所需的境"，是《文》的中间表示的事。
- 只存在于《文》的律，就地做。
