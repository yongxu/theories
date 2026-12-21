# 结构与动力学全景图（`STRUCTURES-AND-DYNAMICS-MAP`）

> **定位**：`formal/Dao/` 与 `wen/` 中已形式化结构、动力学族、Wave 2（已合入 `main`）与 Wave 3 并行伴随模块，以及全部 7 篇 General 《文》 `.gwen` 语料的总索引。  
> **诚实契约**：严格区分「`#[]` 零公理（`Init`-only）」「Mathlib 标准三公理」「永久数学边界」与「开放欠账」；**不**虚标未合入模块，**不**把局部模型夸大为完备，**不**借用历史档案或未核验实现充数。  
> **相关入口**：[`formal/layers.toml`](../../../formal/layers.toml) · [`docs/LOOP.md`](../../LOOP.md) · [`WEN-CORE-SPEC-V1.zh.md`](WEN-CORE-SPEC-V1.zh.md) · [`WEN-SOUL-AND-GENERAL-COMPILER.zh.md`](WEN-SOUL-AND-GENERAL-COMPILER.zh.md) · [`ONE-WEN.zh.md`](ONE-WEN.zh.md)

---

## 1. 六大既有动力学族（已合入 `main`）

| # | 动力学族 | 代表模块（已合入 `main`） | 公理层级 | 核心刻画与已证结论 |
|---|---|---|---|---|
| 1 | **离散迁移 · 活核 · 单元 · 不动点** | [`Unfolding.lean`](../../../formal/Dao/Core/Kernel/Unfolding.lean) · [`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean) · [`Fixpoint.lean`](../../../formal/Dao/Core/Kernel/Fixpoint.lean) · [`JointKernel.lean`](../../../formal/Dao/Core/Kernel/JointKernel.lean) · [`Unit.lean`](../../../formal/Dao/Core/Kernel/Unit.lean) · [`Continuation.lean`](../../../formal/Dao/Core/Kernel/Continuation.lean) · [`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean) · [`Guarantee.lean`](../../../formal/Dao/Core/Kernel/Guarantee.lean) · [`Handoff.lean`](../../../formal/Dao/Core/Kernel/Handoff.lean) | `#[]` 零公理（`Init`-only） | 关系型迁移 `Process`、Knaster–Tarski `Gfp`/`Lfp`、`ViabilityKernel`、`Triple` 单元活体、`FiniteLog` 前缀分裂与精确证书充要条件（`splitPassesBad` / `exactRange`）、后续同答与交接语义。 |
| 2 | **群作用 · 对称因子化 · 等变动力学桥** | [`GroupFactorization.lean`](../../../formal/Dao/Core/Structure/GroupFactorization.lean) · [`TransformDynamicsBridge.lean`](../../../formal/Dao/Core/Structure/TransformDynamicsBridge.lean) · [`CrossModelTransfer.lean`](../../../formal/Dao/Core/Communication/CrossModelTransfer.lean) | `#[]` 零公理（`Init`-only） | 群作用 `GroupStruct` / `CarrierGroupSys`、等变映射 `归 ∘ 契 ∘ 属` 分解（`equivHomFactorizesGuiQiShu`）、跨群保活传输（`equivHomTransfersViability`）、破缺对称诱导纤维分裂反例（`SymmetryBreakingFiberSplit`）以及表层约定漂移 `G2`（`SurfaceWithConv`）。 |
| 3 | **有序标尺 · 耗散开放系统** | [`OrderedScale.lean`](../../../formal/Dao/Core/Dissipation/OrderedScale.lean) · [`QuasiMetric.lean`](../../../formal/Dao/Core/Dissipation/QuasiMetric.lean) · [`Deadlines.lean`](../../../formal/Dao/Core/Dissipation/Deadlines.lean) · [`MarginTransfer.lean`](../../../formal/Dao/Core/Dissipation/MarginTransfer.lean) · [`ReservePool.lean`](../../../formal/Dao/Core/Dissipation/ReservePool.lean) · [`StorageEscape.lean`](../../../formal/Dao/Core/Dissipation/StorageEscape.lean) · [`TimeEnvelope.lean`](../../../formal/Dao/Core/Dissipation/TimeEnvelope.lean) · [`WillemsDissipative.lean`](../../../formal/Dao/Analysis/Geometry/WillemsDissipative.lean) | Core: `#[]` 零公理；`WillemsDissipative`: Mathlib 3-ax | 离散预序加性标尺（`OrderedScale`、非消去 `boolOrScale` 见证）、离散耗散网络与循环不变性；连续 `ℝ` 上 Willems 关系型耗散开放系统、循环互联、二次小增益与零供给 ↔ `IsScaleDPI` 逆定理。 |
| 4 | **因果偏序 · 多片图册 · 动态写图** | [`CausalPoset.lean`](../../../formal/Dao/Core/Structure/CausalPoset.lean) · [`CausalCompression.lean`](../../../formal/Dao/Core/Structure/CausalCompression.lean) · [`HorizonAtlas.lean`](../../../formal/Dao/Core/Structure/HorizonAtlas.lean) · [`CoveringAndGluing.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) · [`DynamicWriteGraph.lean`](../../../formal/Dao/Core/Structure/DynamicWriteGraph.lean) · [`SurgicalIntervention.lean`](../../../formal/Dao/Core/Structure/SurgicalIntervention.lean) · [`CoupledWeb.lean`](../../../formal/Dao/Core/Structure/CoupledWeb.lean) · [`OrderAndCycles.lean`](../../../formal/Dao/Core/Structure/OrderAndCycles.lean) | `#[]` 零公理（`Init`-only） | 偏序因果事件网（`先`/`隔`、过去锥局域性与离散小增益/逃逸二分）、多片图册与 Möbius 和乐阻挠（`twistHolonomyRefutesGlobalSection`）、动态写图隔界切（`AirGapCut`）与对象能力隔绝（`ocapNoPullProcess`、侧信道/混淆代理反例）。 |
| 5 | **概率 · 量子 · 决策 · 商提升 · 神经动力学** | [`Probability/`](../../../formal/Dao/Analysis/Probability/)（`RationalStochastic`, `Divergences`, `Coding`, `Recovery` 等） · [`Geometry/`](../../../formal/Dao/Analysis/Geometry/)（`QuantumExactSlice`, `QuantumRelativeEntropy`, `QuantumEntropyBalance` 等） · [`Dynamics/`](../../../formal/Dao/Analysis/Dynamics/)（`DescentAndInvariance`, `ContractionAndTracking`, `MetastabilityAndFlux`, `EntropyBalance`, `FreeEnergyRecovery`, `FourierReadout`, `PhaseResponse`, `EligibilitySNR` 等） · [`Decision/`](../../../formal/Dao/Analysis/Decision/)（`Blackwell`, `BeliefSynthesis`, `SequentialDetection`, `GameEquilibrium` 等） · [`Quotients/`](../../../formal/Dao/Analysis/Quotients/)（`QuantitativeLift`, `DeterministicQuotientBridge`, `AdaptiveQuotientRollout`, `ProbAdaptiveSync`） · [`Learning/Neural/`](../../../formal/Dao/Learning/Neural/)（`AttentionAndICL`, `CompressionAndGrokking`, `EoSConeProjection`, `EoSHypocoerciveTube`, `SuperpositionAndLoRA`, `SymmetrySplitting` 等） · [`RelationalGenesis.lean`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean) | Mathlib 3-ax（`0 sorryAx`）；例外：`RelationalGenesis` 与 `QuantitativeLift` 中 9 条 Lift-1 声明为 `#[]` | 随机核与散度、量子相对熵/熵平衡/精确切片、连续动力系统收缩/下降/亚稳态流、Blackwell 信息序与序贯检测、定量商提升，以及神经网络注意力/Grokking/EoS/LoRA 动力学（范围限对应模型前提）。 |
| 6 | **分层自指边界 · 《文》语义 · 可验证运行时** | [`SelfReferenceBoundary.lean`](../../../formal/Dao/Core/Structure/SelfReferenceBoundary.lean) · [`SituationOperator.lean`](../../../formal/Dao/Core/WenSemantics/SituationOperator.lean) · [`FocusCombinators.lean`](../../../formal/Dao/Core/WenSemantics/FocusCombinators.lean) · [`RehearsalAndMing.lean`](../../../formal/Dao/Core/WenSemantics/RehearsalAndMing.lean) · [`DifferentialRing.lean`](../../../formal/Dao/Core/WenSemantics/DifferentialRing.lean) · [`AuditGuard.lean`](../../../formal/Dao/Alignment/Runtime/AuditGuard.lean) · [`VerdictKernel.lean`](../../../formal/Dao/Alignment/Runtime/VerdictKernel.lean) · [`WasmAst.lean`](../../../formal/Dao/Alignment/Runtime/WasmAst.lean) · [`WasmCodec.lean`](../../../formal/Dao/Alignment/Runtime/WasmCodec.lean) · [`WasmSemantics.lean`](../../../formal/Dao/Alignment/Runtime/WasmSemantics.lean) · [`VerdictWasmScalars.lean`](../../../formal/Dao/Alignment/Runtime/VerdictWasmScalars.lean) · [`VerdictWasmCuts.lean`](../../../formal/Dao/Alignment/Runtime/VerdictWasmCuts.lean) · [`VerdictWasmModule.lean`](../../../formal/Dao/Alignment/Runtime/VerdictWasmModule.lean) · [`ExtractorRefinement.lean`](../../../formal/Dao/Alignment/Runtime/ExtractorRefinement.lean) · [`GatedRuntime.lean`](../../../formal/Dao/Alignment/Runtime/GatedRuntime.lean) | `#[]` 零公理（`Init`-only） | 定义依赖图良基分层与自指真值不可能性（Q2）、《文》情境算子/聚焦组合子/有界演练与一阶微分环、以及 `VerdictKernel → Wasm32` 零导入二进制发射器（`4,329 B`）与保守提取精化。 |

---

## 2. Wave 2 伴随 Lean 模块（4 个，已合入 `main` `cd8609a832`）

| 模块路径 | 公理层级 | 作者线 | 伴随职责（与既有模块的关系） |
|---|---|---|---|
| [`UnifiedDynamicsBus.lean`](../../../formal/Dao/Core/Structure/UnifiedDynamicsBus.lean) | `#[]` 零公理（Rank 0） | `dynamics-bus` | 复用既有 `Process` / `GroupStruct` / `OrderedScale` / `CarrierGroupSys`（不重复定义），建立统一动力学总线、不可逆幺半群见证、离散流守恒与非交换反例。 |
| [`OpenCarrierDynamics.lean`](../../../formal/Dao/Core/Structure/OpenCarrierDynamics.lean) | `#[]` 零公理（Rank 0） | `open-carrier` | 形式化开放扩域动力学、漏边破旧活见证、`VocabRefinement` 充要条件（`追加`/`只填`）、`G1` 静默改名反例与扩域对称破缺见证。 |
| [`SymmetryFlowBridge.lean`](../../../formal/Dao/Analysis/Dynamics/SymmetryFlowBridge.lean) | Mathlib 3-ax（Rank 1，`0 sorryAx`） | `rep-flow-bridge` | 不改 `Dao.Core`；构建 `LinearRep` / `Intertwiner` / `equivariantProjectionDecouplesDynamics` 与二维扰动见证、`SemiFlow` 采样桥、`rotationalNormConserved` 与 `dissipativeScalingBreaksNorm`。 |
| [`CoreKernelMeta.lean`](../../../formal/Dao/Core/WenSemantics/CoreKernelMeta.lean) | `#[]` 零公理（Rank 0） | `wen-l0-metatheory` | 严格零公理的 de Bruijn 元理论（`shift` / `substAt` / `weakening` / `substPreservesTyping` / `subject_reduction` / `wallTaintMonotonic`）及朴素代换破型反例（`naiveSubstBreaksTyping`）。 |

---

## 2.5 Wave 3 并行伴随 Lean 模块（4 个，待 `integrator-3` 汇合）

> **诚实注记**：以下 4 个模块已在各自 Wave 3 独立工作树完成构建与 `#print axioms` 核验（尚未合入本分支 `main`，故仅以源码路径与提交 SHA 标识，不设死链，待 `integrator-3` 汇合与 `verifier-3` 复核后升级为相对链接）。

| 模块路径 | 公理层级 | 作者线 / 提交 | 已核验核心定理与边界（精确 camelCase 名称） |
|---|---|---|---|
| `formal/Dao/Core/WenSemantics/XingDependentMeta.lean` | `#[]` 零公理（Rank 0，`Init`-only，49/49 关键定理） | `xing-pts-meta` / `c230cb506b` | 阶式代数：`instLevelEval`、`instLevelComp`、`imaxZeroRight`、`imaxSuccRight`、`levelNormSound`、`impredicativePropPiWitness`；de Bruijn 与宇宙实例化：`shiftZero`、`shiftAdd`、`shiftShift`、`substShift`、`shiftSubstGe`、`substShiftCancel`、`substComm`、`substCommZero`、`instUnivShift`、`instUnivSubst`、`instUnivId`、`instUnivComp`、`instUnivConstDef`；并行归约/汇合：`parStepTriangle`、`parStepDiamond`、`stepsConfluence`、`convChurchRosser`、`convSortInj`、`convPiInj`、`convPiNotSort`；壁格与依赖 PTS 主体归约：`convWallPreserved`、`wallTaintMonotonic`、`wallTaintMonotonicMulti`、`wallTaintMonotonicExec`、`wallLiPreserved`、`hasTypeWallBound`、`hasTypeWallMono`、`weakeningInsert`、`weakening`、`weakeningPrefix`、`substPreservesTyping`、`substPreservesTypingTop`、`instUnivPreservesTyping`、`hasTypeValidType`、`ctxConv`、`ctxConvTop`、`xingSubjectReduction`、`fixUnfoldPreservesTyping`、`xingExecSubjectReduction`；见证：`exampleSigWf`、`fixInLiWallRefused`、`fixInYunWallAccepted`、`fixNotConvSort`。（边界：不含 `Ind`/`SelfInd`/`Ctor`/`Rec`，且 `let` 采用标准语法型规则 `let x : A := v in b : B[0 := v]`，未包含 `check.rs` 的 NbE `Ctx::define` 透明转换。） |
| `formal/Dao/Core/WenSemantics/XingInductiveMeta.lean` | `#[]` 零公理（Rank 0，`Init`-only，`TOTAL_DECLS=1540 WITH_AXIOMS=0`） | `xing-ind-rec-meta` / `eb829900ed` | 自包含（不依赖 `XingDependentMeta`）。严格正性与名义分离：`instLevelEval`、`instLevelComp`、`instLevelPreservesLeq`、`instLevelZeroPreserved`、`strictPosSelfDirect`、`strictPosRejectsSelfInDom`、`strictPosRejectsNegArrow`、`instUnivPreservesStrictPos`、`equalShapeDistinctTagSeparated`、`boolPolarityTagSeparated`；`β/ζ/ι` 汇合与依赖 `Rec` 主体归约：`betaZetaIotaDiamond`、`betaZetaIotaConfluent`、`convSortInj`、`convPiInj`、`convIndInj`、`convCtorInj`、`weakeningInsert`、`weakening`、`weakeningMany`、`substPreservesTyping`、`substPreservesTypingTop`、`contextConv`、`hasTypeValid`、`iotaSubjectReduction`、`betaZetaIotaSubjectReduction`、`instUnivHasType`、`indInstUnivPreserves`、`stdEnvWf`、`stdEnvTypesWf`；锐利边界反例：`nonPositiveInductiveRefutesConsistency`、`propLargeElimGateRefused`、`propLargeElimBreaksProofIrrelevance`。 |
| `formal/Dao/Analysis/Dynamics/LieAlgebraDynamics.lean` | Mathlib 3-ax（Rank 1，`0 sorryAx`，36/36 关键声明） | `lie-algebra-dynamics` / `865f289332` | 交换子李子代数：`commutantLieSubalgebra`、`memCommutantLieSubalgebraIff`、`commutantLieSubalgebraAntitone`、`lieModuleCommutantSubalgebra`、`lieEigenspace`、`lieFixedSubmodule`、`lieModuleCommutantPreserved`、`memCommutantImageIff`；矩阵指数流（复用 `SymmetryFlowBridge.GroupFlow`/`SemiFlow`）：`matExpFlow`、`matExpFlowZero`、`matExpFlowAdd`、`matExpFlowNegMul`、`matExpFlowMulNeg`、`matExpGroupFlow`、`matExpSemiFlow`、`hasDerivAtMatExpFlow`、`hasDerivAtMatExpFlowRight`、`hasDerivAtMatExpFlowEntry`、`hasDerivAtMatExpFlowEntryRight`、`hasDerivAtMatExpTraj`、`commutingGeneratorsCommuteFlows`、`matExpFlowAddGenerators`、`matExpFlowTranspose`、`matExpFlowOrthogonalOfSkew`、`matExpFlowIntertwinesOfCommute`；ODE 唯一性与度量守恒：`hasDerivAtMatrixMulEntry`、`matExpFlowEqOfDeriv`、`hasDerivAtMetricMatrixZero`、`matExpFlowPreservesMetricMatrix`、`hasDerivAtQuadraticFormZero`、`infinitesimalMetricConserved`、`euclideanNormSqConservedOfSkew`；具体非阿贝尔 `so(3)`：`jx`/`jy`/`jz`、`rx`/`ry`/`rz`、`jxBracketJy`、`jyBracketJz`、`jzBracketJx`、`jxSkew`/`jySkew`/`jzSkew`、`jxMemSkewAdjoint`/`jyMemSkewAdjoint`/`jzMemSkewAdjoint`、`matExpFlowJxEqRx`/`matExpFlowJyEqRy`/`matExpFlowJzEqRz`、`so3LieAlgebraAndNonCommutingFlows`。 |
| `formal/Dao/Analysis/Dynamics/NoetherConservation.lean` | Mathlib 3-ax（Rank 1，`0 sorryAx`，26/26 定理） | `smooth-noether` / `50febf19aa` | 一般赋范空间拉格朗日诺特定理：`constOfHasDerivAtZero`、`fderivPairSplit`、`hasDerivAtNoetherChargeZero`、`noetherFirstTheorem`、`infinitesimalInvarianceOfFamily`、`noetherFirstTheoremFromFamily`、`noetherGaugeQuasiSymmetryTheorem`、`noetherQuasiSymmetryTheorem`；光滑流形曲线守恒（`ModelWithCorners`/`ChartedSpace`/`IsManifold`/`mfderiv`/`ContMDiff`）：`manifoldCurveConservation`、`manifoldCurveConservationOfContMDiff`；经典物理实例：`hasFDerivAtNormSq`、`hasFDerivAtMechanicalLagrangian`、`partialVelDerivMechanical`、`partialPosDerivMechanical`、`directionalDerivZeroOfShiftInv`、`translationSymmetryConservesMomentum`、`rotGen2DApplyZero`、`rotGen2DApplyOne`、`innerRotGen2DSelf`、`innerRotGen2DEq`、`rotationSymmetryConservesAngularMomentum`、`autonomousLagrangianConservesEnergy`；破缺反例：`gravityTrajectoryDeriv`、`hasFDerivAtGravityLagrangian`、`gravityTrajectorySatisfiesEulerLagrange`、`brokenSymmetryNonConserved`。 |

---

## 3. General 《文》纯「理」壁语料（共 7 篇）

全部 7 篇均以纯 `理` 壁（`wall_bits == 0`）、零 `立据`（`Posited`）公设、双语同核（`dual_edition=true`）为契约：

| # | 文件 | 状态 | 形式化内容 |
|---|---|---|---|
| 1 | [`finite_log_readable.gwen`](../../../wen/examples/general/finite_log_readable.gwen) | 已合入 `main` | 对应 `FiniteLog.lean`：`PrefixSplit`、`SoundAlarm`、`ExactPrefixCert`、`splitPassesBad`、`splitRefutesExactCert`。 |
| 2 | [`group_dynamics_bridge.gwen`](../../../wen/examples/general/group_dynamics_bridge.gwen) | 已合入 `main` | 群公理 `GroupAxioms`、群作用 `GroupAction`、等变复合、同轨等价关系（自反/对称/传递）、沿 `步链` 保活与逆元反传等价 `equiv_step_safe_iff`。 |
| 3 | [`transform_information_laws.gwen`](../../../wen/examples/general/transform_information_laws.gwen) | 已合入 `main` | `FiberSplit` / `ExactObsClassifier` / `SoundObsAlarm`、粗化保分裂、`G2` 表约定漂移与非结合二元算子「问读」分裂见证。 |
| 4 | [`stratified_meta_level1.gwen`](../../../wen/examples/general/stratified_meta_level1.gwen) | 已合入 `main` | 第 1 层对第 0 层 `L0Term` 的结构归纳（代换恒等/复合/外延）、优先级偏序与双槽记法展开单射/漏槽反例。 |
| 5 | [`stratified_l0_binders_meta.gwen`](../../../wen/examples/general/stratified_l0_binders_meta.gwen) | 已合入 `main` | 伴随 `CoreKernelMeta.lean` 的第 1 层带绑定器元理论（`零层绑项`、四位 `壁格`、`移位零律`、`外延代换律`、`代换恒等律`、`移位壁不变律`）。 |
| 6 | [`open_carrier_and_monoid.gwen`](../../../wen/examples/general/open_carrier_and_monoid.gwen) | 已合入 `main` | 不可逆 `幺半群作用`（无 `inv`）、`幺轨自反`/`幺轨传递`/`幺轨保卫`、两态吸收锁存 `幺轨非对称见证`；保守开放扩域 `保真扩域`/`扩域步达反射`/`扩域保活`、带 `GuardIff` 与返向回边的 `漏边破旧活` 反例；`G1` 静默改名 `改名破续篇` 与 `首符拒判续篇`。 |
| 7 | [`xing_dependent_and_noether_laws.gwen`](../../../wen/examples/general/xing_dependent_and_noether_laws.gwen) | **Wave 3 新增**（`wall_bits=0`, `dual_edition=true`, `pure_li=true`） | `XingLevel` 阶式代数（`限阶零右律`/`限阶升右律`/`阶代换保值律`/`阶代换恒等律`）；最小李代数公理下 `交换子含零` 与 `交换子闭于李括`；离散诺特定理（`诺特单步离散`/`诺特定理离散形`/`诺特准对称单步`/`诺特准对称离散形`）与异或群 `破缺不守恒见证`。 |

`open_carrier_and_monoid.gwen` 本地核验摘要（`wen_general check --walls --readable`）：`face=0b0fcec7bd8134eb` · `root=44d44eade28b4b1e` · `wall_bits=0 [理(LI)]` · `stratum=0` · `pure_li=true` · `dual_edition=true`。

`xing_dependent_and_noether_laws.gwen` 本地核验摘要（`wen_general check --walls --json`）：`face=6e4f5cb1c5643315` · `root=724401675af60fd4` · `wall_bits=0 [理(LI)]` · `stratum=0` · `pure_li=true` · `dual_edition_verified=true` · `active_derived_rules=[]`。

---

## 4. 公理分层、永久数学边界与开放欠账

### 4.1 证明公理分层（以 [`formal/layers.toml`](../../../formal/layers.toml) 为唯一真源）

| 层级 | 允许公理 | 覆盖范围 |
|---|---|---|
| **严零公理（`#[]`, `Init`-only）** | 空集 `[]`（零 `propext` / `Classical.choice` / `Quot.sound` / `sorryAx`） | `Dao.Core`（仅 `Dao.Core.Meta` 例外）、`Dao.Learning.Discrete`、`Dao.Alignment.{Theory,Governance,Runtime,Evidence}`、隔离区 `Dao.Alignment.OssCommitSplitBridge`、`QuantitativeLift` 中 9 条锁定的 Lift-1 声明；以及 `wen/examples/general/*.gwen` 纯 `理` 壁语料。 |
| **Mathlib 标准三公理** | `[propext, Classical.choice, Quot.sound]`（`0 sorryAx`） | `Dao.Analysis.*`（含 `SymmetryFlowBridge`，以及 Wave 3 待合入的 `LieAlgebraDynamics` 与 `NoetherConservation`）、`Dao.Learning.Neural.*`、`Dao.Alignment.{Quantitative,Bridges}` 中依赖 Mathlib 的模块。 |

### 4.2 永久数学边界（不可靠加工程消除）

1. **自指与无基元封闭边界**（[`SelfReferenceBoundary.lean`](../../../formal/Dao/Core/Structure/SelfReferenceBoundary.lean)）：有限非空无环定义图必留未定义基元，否则必成环；对否定封闭的布尔代码空间不存在内部全称对角真值谓词（`noTotalSelfTruthPredicate`）。
2. **双不推边界**（[`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean)）：
   - **模世之界（`验 ⊭`）**：前缀分裂处，无误有限前缀警报必漏放不安全轨（详见 [`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean)）。
   - **律义之界（`独 ⊭`）**：动力学若与冲突价值取向同时相容，单凭动力学无法推出价值选择（见 [`THEWAY.md`](../../../THEWAY.md)）。
3. **开放对角与非封闭边界**（[`Openness.lean`](../../../formal/Dao/Core/Kernel/Openness.lean)）：Lawvere 笛卡尔对角化（`gapUnsaid`）、构造性开放展开（`Unfolds.neverReturns`）与封闭约束阻挠对角延展（`sealingBlocksDiagonalExtension`）。

### 4.3 仍未闭合的开放欠账

- **依赖型 `Xing` 元理论（Wave 3 分模块闭环，整合与局部 `let`-透明转换仍敞开）**：`XingDependentMeta.lean`（`c230cb506b`, `#[]`）已证明 `Pi`/`imax`/`Lam`/`App`/`Let`/`Conv`/`Fix`（`WallMask.yun` 门控）与宇宙实例化的汇合和 Subject Reduction；`XingInductiveMeta.lean`（`eb829900ed`, `#[]`）已独立证明 `StrictPos`、`IndDecl` 名义分离、依赖 `Rec` 与 `β/ζ/ι` 汇合及 Subject Reduction、非正性坍缩和 Prop 大消去反例；`xing_dependent_and_noether_laws.gwen` 在纯 `理` 壁内补充了 `XingLevel` 阶式代数。**仍敞开**：两套 Lean 演算尚未合一为单个同时涵盖 `Pi`/`Fix` + `Ind`/`Rec` + `check.rs` 局部 `let` 透明转换（NbE `Ctx::define`）的统一机证，也尚未在 Rust `daoli-wen-li` 上建立端到端实现等价证明。
- **有限维连续李代数与光滑诺特定理（Wave 3 覆盖有限维/赋范空间与流形曲线；无穷维仍敞开）**：`LieAlgebraDynamics.lean`（`865f289332`, Mathlib 3-ax）已覆盖交换子李子代数、矩阵指数单参数流、度量守恒与非阿贝尔 `so(3)`；`NoetherConservation.lean`（`50febf19aa`, Mathlib 3-ax）已覆盖一般赋范空间拉格朗日诺特定理/准对称、光滑流形曲线守恒、动量/角动量/能量实例与线性势破缺反例；`xing_dependent_and_noether_laws.gwen` 覆盖抽象李括交换子封闭与离散诺特定理。**仍敞开**：无穷维场论对称性、第二诺特定理（规范对称性）、一般辛/泊松几何与无穷维哈密顿 PDE 仍未形式化。
- **自动反例综合**：`SymmetryBreakingFiberSplit`、`幺轨非对称见证`、`漏边破旧活`、`改名破续篇`、`破缺不守恒见证`、`brokenSymmetryNonConserved`、`so3LieAlgebraAndNonCommutingFlows`、`nonPositiveInductiveRefutesConsistency` 等反例均由人工构造；通用自动反例搜索/综合尚未实现。
- **Lean ↔ 《文》自动陈述等价校验**：当前两边对应依赖人工对照、[`wen/bridges/README.md`](../../../wen/bridges/README.md) 与 `bridges_ledger.json`，尚无自动跨内核陈述等价判定器。
- **外部对齐实证欠账**（见 [`docs/LOOP.md`](../../LOOP.md)）：
  - **`L5`（`partial`）**：`TR2` I 与 `AD1` II-A 已闭环；外部 OSS II-B 仍敞开（`v2` 已隔离至 `DaoQuarantined`，`v3` 得 `NO_W1_SPLIT_OBSERVED`，`v4` Gate 0 触发 `SUPPLY_LIMITED` `5 < 16` 条 green-CI 配对）。
  - **`L10`（`open`）**：`MIR-RRI-1` 与 `MIR-RRI-2`（`BenFPR 0.3600`）已证伪 `Arm3_LiveMirror`；`MIR-RRI-3` 与 `MIR-HW-P1` 仍为 `0` 人类运行（`PENDING_HUMAN_RUNS`）。
  - **`L11`（`open`）**：受控/NOAA 实验为 `Mixed`、`Q6` 为 `DEFEATED`；外部真实多 LLM / 人类机构 `Q10` / `Q13`–`Q15` 运行仍为 `PENDING_LIVE_RUNS`（`live_runs_ledger.jsonl = 0 B`）。
