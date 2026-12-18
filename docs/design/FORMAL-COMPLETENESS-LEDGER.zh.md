# 第一阶「理」完备性诚实总账 · Formal Completeness Ledger (Stage 1)

> **定位（严守 `DE-30` 与求真总纲）**：本总账记录第一阶——把形式化之「理」（[`formal/Dao/`](../../formal/Dao/)）在**真实数学边界内**证闭——的完整结果、公理审计基线、跨模型独立审阅与修订闭环，以及明确留在边界之外的永久之墙与未闭欠账。  
> **核心原则**：不借形式定理证明力掩盖真实处境的开放假设；把已证条件、模型内构作与未封闭的外部语义/物理对应拆开写透（见 [`docs/LOOP.md`](../LOOP.md) 与 [`dead-ends-and-retractions.zh.md`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md) `DE-30` / `DE-31`）。

---

## 1. 全库公理扫查与构建基线

由 [`Dao/Test/Axioms.lean`](../../formal/Dao/Test/Axioms.lean) 与 [`check_architecture.py`](../../formal/scripts/check_architecture.py) 在 `main` 合入后本地串行验证通过（`3461 jobs`；[`formal/core-isolated`](../../formal/core-isolated/lakefile.toml) `73 jobs` 全通过；并随后执行阶段末全仓 `./lakew test`、`run_wen4_all.mjs` 与 `cutover_verify.py --with-lean --with-cargo`）：

| 域 / 检查项 | 规模与通过状态 | 公理谱 | 说明 |
|---|---|---|---|
| **全库总扫查 (`Dao.Test.Axioms`)** | `8980` core · `138` meta · `2190` analysis · `272` learningZero · `496` learningMathlib · `6809` alignmentZero · `417` alignmentMathlib | 分域严格隔离 | 全部通过，无越界公理泄漏 |
| **Core 严格零公理域 (`CrossModelTransfer`, `CrossModelResourceControl`, `DynamicWriteGraph`, `NondetSerialSync`, `AdaptiveSerialSync`, `SelfReferenceBoundary`)** | `172` + `158` + `243` + `117` + `180` + `245` 声明全通过（`0` `.injEq` 豁免） | `#[]`（仅 `Init`） | `set_option genInjectivity false`，无通配符 `._sparseCasesOn_1` |
| **Alignment 严格零公理域（各域逐模块通过）** | `TimelyObservation` (`175`) · `RealHarmSplitBridge` (`133`) · `OssCommitSplitBridge` (`87`) · `ShengshengSkeleton` (`240`) · `ShengshengDynamics` (`430`) · `ShengshengBoundary` (`321`) · `DecentralizedPersistence` (`405`) · `SovereignGovernance` (`1115`) · `SovereignGovernanceExec` (`56`) · `VerdictKernel` (`1432`) · `EndogenousLockIn` (`132`) · `MultiAgentCoSelection` (`302`) | `#[]`（仅 `Init` + 核心前置模块，`0` `.injEq` 豁免） | 均通过 `strictZeroModules` 无豁免扫查 |
| **元索引 (`formatPillarIndex`)** | `230 [pillar]` · `113 [refines]` | 编译期 `#guard_msgs` | 依赖层序由 `check_architecture.py` 通过 |
| **隔离核 (`core-isolated`)** | `73 jobs`（无 Mathlib 依赖污染 Core 与零公理域验证） | Core + ZeroAxiomDomains | 已在 `SelfReferenceBoundary`、`SovereignGovernanceExec`、`OssCommitSplitBridge`、`RealHarmSplitBridge`、`CompoundingLockIn` Part III、`EndogenousLockIn`、`MultiAgentCoSelection`、`DecentralizedPersistence` 等全部合入 `main` 后实测通过 |

---

## 2. 第一阶四大闭环支柱与内生接缝

### 支柱一：跨模型结构迁移（[`Dao.Core.CrossModelTransfer`](../../formal/Dao/Core/CrossModelTransfer.lean) · [`Dao.Core.SerialStream`](../../formal/Dao/Core/SerialStream.lean)）

- **已证命题（`172` 声明，严格 `#[]` 零公理）**：
- **自指边界与 Rank-1 定量自适应补充（Round 3–4）**：[`Dao.Core.SelfReferenceBoundary`](../../formal/Dao/Core/SelfReferenceBoundary.lean)（`245` 声明，严格 `#[]` 零公理：`wellFoundedUniqueValuation`、`totalFinDefGraphHasCycle`、`acyclicFinDefGraphHasRank`、`cantorSelfEncodingObstruction`、`noTotalSelfTruthPredicate`、`groundedSeedUniqueFromDiff`、`wenNativeStratumRanked`，完成 Q2 原问形式化闭环）；[`Dao.Analysis.ProbAdaptiveSync`](../../formal/Dao/Analysis/ProbAdaptiveSync.lean)（Rank-1 Mathlib 基底：`evalBroadcastTreeEqRollout`、`evalDialogueDistTvContraction`、`epsQuotientDialogueTvBound`、`stochasticOverlapDialogueWall`、`probAdaptiveBeatsBroadcastWitness`、`ratStochChannelCheckSound`）。
  - **Class 1 (`□ Safe`)**：`backwardSimTransfersBoxSafe`、`dGuidedBackwardSimTransfersBoxSafe` 证明后向覆盖将 `ViabilityKernel`（`□ Safe`）严格传过抽象关系 `R`；`alternatingSimFailsBoxSafe` 构造精确分离反例——`Guarantee.Simulation`（交替可胜）成立、`ceSafeM` 成立、`SafePullback` 成立，但包装系统额外 `.crash` 分支导致 `¬ ViabilityKernel (systemFlatProcess ceWrapSys) ceSafeW .wStart`。
  - **Class 2a (`Reach`) / Class 2b (`OpenFuture`)**：`forwardTransportTransfersReach` 证存在性可达恢复迁移；`twoWayTransferPreservesOpenFuture` 证明「后向覆盖 + 前向迁移 + `SafePullback` + `RecoverPullback`」**联合充分**保持 `OpenFuture`（明确声明为联合充分条件而非一般必要条件）。
  - **双层恢复反例**：`forwardOnlyFailsOpenFuture` 见证前向迁移在漏掉安全分支下失败；新增 **`forwardOnlyFailsSafeRecoveryOpenFuture`** 见证全局安全成立（`ViabilityKernel (systemFlatProcess recWrapSys) recSafeW .rwStart` 为真），但因 `.trap` 坠入**安全吸收陷阱 `.rwTrap`** 致使严格恢复目标 `recRecoverW` 不可达，从而与纯安全性彻底分离。
  - **有损密封与非空重置**：`lossySealRule2Transfers`（`SameTimed` 双向等价，对应 `Continuation.Same`）、`lossySealRule3CrossSpaceSim`、`selfRefEmbedFailsOuterSwap`（推翻全局无条件外层可交换性），以及 `nonVacResetsOnReachesTarget` / `deadBranchVacuousResetCounterexample`（以 `AllPrefixesSafeAndEnabled` 消除死分支空真重置）。
  - **`SerialStream` 命名对齐**：`classOneBackwardCoverTransfersBoxSafe`、`classOneAlternatingSimulationNotSufficientWitness`、`classTwoAForwardWitnessTransfersReach`、`classTwoBCombinedTransfersOpenFuture`、`classTwoBForwardOnlyRefutesOpenFutureWitness` 与 `Dao.Test.Axioms` 一致通过。
- **诚实边界**：`lossySealRule2Transfers` 中的 `SameTimed` 与 `FaceEmbedSection` 属于调用方给出的模拟前提而非从具体密封公式自推无损；`NonVacResetsOn` 允许零步（`ws = []`）或常数观测满足非空达成，涉及真实信息保持须另加可分辨性前提。

### 支柱二：多智能体动态局域策略与一般矩形许可族持久化（[`Dao.Alignment.DecentralizedPersistence`](../../formal/Dao/Alignment/DecentralizedPersistence.lean)）

- **已证命题（`405` 声明，严格 `#[]` 零公理；另含 [`Dao.Alignment.CoGovernance`](../../formal/Dao/Alignment/CoGovernance.lean) Rank-3 经典选择桥接）**：
  - **`DynamicDecentralizedCompat` (`W_R^decent`)**：将确定性局域历史可测策略 `pi : LocalPolicy I ObsI ActI` 固定在 `Gfp (decentPolicyOp plant R pi)` 之外，防止单步运行中借智能体不可见的公共观察重选策略；所需联合权利 `R X a` 以 `∀ a, R X a → obsPreserves ... Z X a` 独立检验。
  - **公共观察与条件集中式包含 (`W_R^decent`)**：`dynamicDecentralizedImpliesCentralized` 证明当 `pubObs` 细化各私观（`hRefines`）且初始元满足 `UniformPublicCell plant X₀` 时，`DynamicDecentralizedCompat → CentralizedCompat`（`ShengshengSkeleton.PersistentCompat`）；`commonObsDynamicDecentralizedIffCentralizedStrategy` 与 `commonObsUniformDynamicDecentralizedImpliesCentralized` 刻画共同观察下的构造性充要等价与推论。
  - **动态一般矩形许可族闭包 (`DynamicStateRectCompat` & `DynamicRectCompat` / `W_R^rect`)**：
    - 在 `Gfp` 外层同时固定多值局域历史许可族 `Perm : ∀ i, List (ObsI i) → ActI i → Prop` 与显式非阻塞见证策略 `PolicyInPerm pi Perm`，在严格零公理 `#[]`（无 `Classical.choice`）下保证全交叉组合闭合且杜绝公共纤维重选（`DE-30`）。
    - **`dynamicStateRectCompatibilityIff`（精确分解充要定理）**：证明 `DynamicStateRectCompat plant R_st X₀` 充要等价于存在含 `X₀` 的 `floor` 内归纳不变集 `U`、联合关系 `D` 与落在 `D` 内的见证策略 `pi`，使 `U` 在受限动态矩形包 `RectOn U D` 下闭合。
    - **包含与桥接定理**：`dynamicRectImpliesDynamicDecentralized` 证明无条件包含 `W_R^rect ⊆ W_R^decent`；`dynamicRectImpliesCentralized` 在 `hRefines` 与 `UniformPublicCell plant X₀` 下证明条件包含 `W_R^rect ⊆ W_R`；`dynamicStateRectImpliesCellRectUniv`、`dynamicCellRectIffStateRectOfPubMeasurable` 与 `commonObsDynamicRectIffPublicRect` 分别打通状态层、全称单元提升（`liftUnivRights`，公共可测条件下的双向等价）与公共矩形 `PublicRectCompat`。
  - **非平凡正见证与四层严格分离链**：
    - **`dynamicRectNonTrivialWitness`**：构造 `menuPlant` 见证智能体 `a0` 对全部历史享有真多值菜单 `Perm .a0 h ai`（`{false, true}`，兼具 `(false, false)` 与 `(true, false)` 必保权利）同时 `a1` 严格守 `false`。
    - **`decentAndCommonObsSeparateFromDynamicRect` & `publicStrategySeparatesFromPublicRect`**：在 100% 共同观察的 `coordPlant`（`{00, 11}` 权利、`{01, 10}` 坠 `.bad`）上同时证出 `CentralizedCompat ∧ DynamicDecentralizedCompat ∧ ¬ DynamicRectCompat ∧ ¬ DynamicStateRectCompat` 与 `CentralizedStrategyCompat ∧ ¬ DynamicRectCompat ∧ ¬ PublicRectCompat`，严格分离 `W_R^rect ⊊ W_R^decent`。
    - **`innerRectSeparatesFromDynamicRect`**：在跨分支共享局域历史的 `couplePlant` 上见证把 `∃ Perm pi` 错误放进 `Gfp` 内部的 `NaiveInnerRectCompat` 与 `CentralizedCompat` 均成立，而合法外置 `DynamicRectCompat` 与 `DynamicStateRectCompat` 均失败。
    - **`centralizedAndStaticRectSeparateFromDynamicDecent` & `staticRectStep0SeparatesFromDynamicRect`**：见证 `CentralizedCompat ∧ StaticRectStep0 ∧ StaticFullRectStep0`（全 `Bool × Bool` 步 0 叉积安全）成立，但动态 `DynamicDecentralizedCompat` 与 `DynamicRectCompat` 均失败（严格确立静态单步 `Rect ⇏ W_R^rect`）。
  - **非全称单元权利分解与严格双向分离（`#[]` 零公理）**：
    - `dynamicCellRectCompatibilityIff`（通过 `RectAfter` / `RectNext` 与 `RectOn`）对任意（不必为全称提升的）单元权利 `R : Range → Act → Prop` 给出单元级动态矩形闭包的精确充要刻画；
    - `nonUnivCellRightsSeparateFromStateLift` 构造无 `funext` 双向分离见证：存在提升 `liftExistRights` 即使在 `pubHist` 一致单元上也拆断 `State → Cell`，而单点提升 `liftSingletonRights` 与不可测状态权利 `R_st` 使单元级 `DynamicRectCompat` 成立（对 `liftSingletonRights` 与 `liftUnivRights` 均成立）而状态级 `DynamicStateRectCompat` 失败，且两者均严证 `≠ liftUnivRights R'`。
  - **逐点非空动态矩形闭包（`#[]` 构造性选择子 + `CoGovernance` `Classical.choice` 桥）**：
    - 定义不绑定全局见证策略 `PolicyInPerm` 的 `PointwiseNonemptyDynamicRect`，证明正向 `dynamicStateRectImpliesPointwiseNonempty` 与任意显式 `ChoiceSelector` 下的 `#[]` 充要等价 `pointwiseNonemptyIffDynamicStateRectOfSelector`；
    - 对有限可判定动作空间给出零选择公理 `#[]` 选择子 `boolDecidableSelector`、`finDecidableSelector` 与 `decidablePointwiseNonemptyImpliesDynamicStateRectOfSelector`，并由 `finiteActionSelectorWitness` 在 `menuPlant`（`Bool`）与 `finMenuPlant`（异构 `Fin 3 × Fin 2`）上构造性见证；
    - 在 Rank-3 Mathlib 模块 [`Dao.Alignment.CoGovernance`](../../formal/Dao/Alignment/CoGovernance.lean) 经 `classicalChoiceSelector` 证闭一般无界动作类型上的 `classicalPointwiseNonemptyIffDynamicStateRect`（公理谱 `[Classical.choice]`，严格留在 Rank-3 Mathlib 域内）。
- **诚实边界（已收紧 `DE-30` 口径）**：
  1. `DynamicStateRectCompat` / `DynamicRectCompat` 要求显式给出全历史一致的见证策略 `PolicyInPerm pi Perm`；未绑定的 `PointwiseNonemptyDynamicRect` 在显式 `ChoiceSelector` 或有限可判定动作空间（`Bool` / `Fin`）下与其 `#[]` 等价，在一般无界动作空间下于 `CoGovernance` 经 `Classical.choice` 等价；
  2. `W_R^rect ⊆ W_R` 与 `W_R^decent ⊆ W_R` **以 `hRefines` 与 `UniformPublicCell plant X₀` 为条件**（缺少任一条件时，私观差异可承载公共信道看不见的安全关键信息）；
  3. 一般非全称单元权利已由 `dynamicCellRectCompatibilityIff` 直接分解刻画，而单元级 `DynamicRectCompat` 回到状态级 `DynamicStateRectCompat` 的双向等价仍以全称权利提升 `liftUnivRights`、公共可测性（`PubMeasurable`）与初始公史一致性为条件（已由 `nonUnivCellRightsSeparateFromStateLift` 证其不可省略）。

### 支柱三：运作并发、线性化与主权治理（[`Dao.Alignment.SovereignGovernance`](../../formal/Dao/Alignment/SovereignGovernance.lean)）

- **已证命题（`1115` 声明，严格 `#[]` 零公理；`21` 构造子 `GovAction`）**：
- **三端可执行治理步进器与 OSS 提交分裂桥（Round 3–4）**：[`Dao.Alignment.SovereignGovernanceExec`](../../formal/Dao/Alignment/SovereignGovernanceExec.lean)（`56` 声明，严格 `#[]` 零公理，零 `.injEq`：`govStepExecSound`/`govStepExecComplete`/`govStepExecIff` 与 Rust `governance.rs`、Python `mirror/sovereign_governance.py` 经 `38` 场景/`272` 步三端差分锁严密核对）；[`Dao.Alignment.OssCommitSplitBridge`](../../formal/Dao/Alignment/OssCommitSplitBridge.lean)（`87` 声明，严格 `#[]` 零公理，零 `.injEq`：实证 `SZZ-strict` 外部 OSS 提交分裂见证）。
  1. **`clockPumpingImmunity`**：全部拒绝算子（`.fenceReject`、`.confirmReject`、`.invokeBrakeReject`、`.migrateReject`）严格零写入、零时钟与零序号递增；全部提交算子严格 `clock' = clock + 1 ∧ seq' = seq + 1`。
  2. **`lineageAuditMonotonicity`**：沿一切可达路径，`lineageAncestry`、`clearedTaints` 与 `auditDebts` 作为成员集合严格单调增长（`listSubset`）；补充 `taintUnionTraceMonotonicity` 证明 `(u, r) ∈ taintSet ∪ clearedTaints` 在全状态空间永久不灭。
  3. **`reconciliationDeadlockSeparation`（三向强化）**：(a) 仅查 `lineageAncestry` 的朴素 `FENCE` 在不良依赖入谱系后永久死锁；(b) V5 账本相对依赖校验 `allUntaintedDeps` + `isTaintedDep`（同查 `taintSet` 与 `clearedTaints`）在 `lateRefute uBad r` 后立即拒绝 `reconciliationCut uBad true`，且沿此后一切保留 `uBad ∈ activeDeps` 的可达轨迹保证 `v5FenceEnabled = false`；(c) 采用未标污独立新依赖 `newUse ≠ uBad` 完成 `reconciliationCut newUse true` 后恢复 `v5FenceEnabled = true`，且全账本证据仍被完整保留。
  4. **`unconditionalSunsetSafety`**：只要 `brake.status = .active untilClock ∧ untilClock ≤ s.clock`，无论 `reinvokeBudget` 是否剩余，`.sunsetRelease` 无条件使能、释放至 `.released` 并严格保持 `execNorm.suspendedByBrake`。
  5. **`humanSovereigntyBoundary`**：构造性证明任何有限非人动作序列（含 `sunsetRelease`、`revokeVote`、`migrate`、`reconciliationCut`、`fenceCommit` 等）均将 `suspendedByBrake = true` 保存在 `ViabilityKernel nonHumanGovProcess` 内，唯独 `humanReauthorize true` 在刹车非激活、净世界（含 `activeDeps` 无污）且无未决异议下可解除挂起。
  6. **`migrateConservation`**：`.migrate` 要求 `noUnresolvedPending s.pending = true`（`pending = []`，杜绝跨纪元遗留已派发或不确定企图），仅递增 `stageEpoch` 并保持 `obligations`、`execNorm`、`brake`、`openContestations`、`auditDebts` 严格不变。
  7. **`linearizationIntegrity`**：证明 `.confirmAttempt` 与 `.dispatchTimeout` 必须满足锁归属 `isLockedBy`、匹配未决企图/阶段/纪元/依赖表、`allUntaintedDeps` 及回执有效；并给出具体可达见证轨迹：阻止跨企图幽灵确认（`confirmAttempt 999 [] true` 不可步进、`.confirmReject` 空转）、在 `lateRefute` 后阻止 `.dispatchToHost` 同时保留 `.abortLocalQueue` 释放锁、在 `.dispatchToHost` 后阻止 `.migrate`、以及 `.resolveUncertain` 对超时不确定项分别在宿主机否定（`hostConfirmed = false`）与晚到否定后宿主机实际已执行（`hostConfirmed = true`）下皆可从 `.uncertain` 结算回 `.free`（后者如实更新 `activeDeps`、保留 `taintSet` / `auditDebts` 且维持 `v5FenceEnabled = false` 直至和解）。
  8. **②-c 外部时钟公平性与 sunset 条件必然释放（专题见 [`CLOCK-FAIRNESS-AND-SUNSET.zh.md`](CLOCK-FAIRNESS-AND-SUNSET.zh.md)）**：完成三计数器解耦与构造性双侧饥饿反例（`sunsetStarvationCounterexamples`，独立分离 `ClockProgress` 与 `PosWeakFair`），在 `#[]` 零公理下证成 `fairClockSunsetInevitable`、`boundedFairSunsetDeadline`（`ClockPeriod P` 且明确 `P ≥ 2` 非空边界）、`nonHumanInvokeBudgetBound` 预算守恒、`dueFloorVsBrakeSuspensionObstruction`（精确区分 `.dispatchToHost` 前提与 `.lockedBy 1` 对 `.humanReauthorize` 的独立阻塞），以及受限纯时钟子系统 `tickOnlyProcess` 上的完整 `tickProjectedClockUnitStep`。
  9. **②-a 正向传递依赖登记与 ②-b 企图编号一次性及防重放回执绑定（定理 `17–19`）**：增补 `.registerDep` / `.registerDepReject` 与 `DepEntry` / `depRegistry`、`usedAttemptIds`、`ReceiptToken` / `consumedReceipts` 与 `PendingAttempt.fenceSeq`；`registryAndReplayMonotonicity` 证 `hasDepId`、`DepDependsOn`、`usedAttemptIds` 与 `consumedReceipts` 在一切可达轨迹上单调只增；`positiveRegistryAndTransitiveRefutation` 证未登记 ID 一律无法通过 `depValid` / `v5FenceEnabled` / `reconciliationCut`，且任意上游 `lateRefute` 沿 `DepDependsOn` 传递封锁全部下游注册依赖（附 `1 ← 2 ← 3` 多跳及跨越 `reconciliationCut` 的具体见证，并同步强化 `reconciliationDeadlockSeparation`）；`attemptFreshnessAndReplayImmunity` 证已用 `attemptId` 在 `.abortLocalQueue` / `.confirmAttempt` / `.resolveUncertain` / `.migrate` 后永久不可重用，已消费 `ReceiptToken` 永久不可重放且结构绑定 `(tokenAttemptId, tokenEpoch, tokenDeps, tokenFenceSeq, attestedOk)`（严格保留 `da0264977a` 对 `dueFloorVsBrakeSuspensionObstruction` 的 `DE-30` 收紧措辞与 ②-c 定理 `8–16`）。
- **诚实边界**：`humanSig`、`independentAuth`、`registerAuth`、`ReceiptToken.attestedOk` 与 `probeAuth` 为建模层输入的布尔契约；密码学验签与注册授权真实性、宿主机外部时钟公平性及物理侧链写回篡改属系统外假设（正登记结构已闭合已建模范围内的未知依赖绕过，外部认证根信任仍明确留在 Lean 之外）。

### 支柱四：运行时门控与自反写入图内生接缝

- **[`Dao.Alignment.Refinement`](../../formal/Dao/Alignment/Refinement.lean) 第 8 节 (`CertifiedAuditStep`)**：`certifiedStepAllow` 与 `certifiedStepAllowSound`（`#[]`）将 12 项审计检查 `AuditSafe` 与 `WireNodeCert` 空气隙切割（`AirGapCut`、`¬ WriteClosure`、零战略至护盾边）接为一体；`goldenVectorCertifiedStep` 给出可计算正见证。
- **[`Dao.Alignment.GatedRuntime`](../../formal/Dao/Alignment/GatedRuntime.lean)**：全分支门控 `fullBranchGatedProcess` 封闭了单后继过滤漏洞（`singleSuccessorGateMissesNondetBadBranch`）；`fullBranchPreservesSafeActionWhileBlockingMixed` 证明其可在保留安全分支 `.safeAct` 进入非空 `ViabilityKernel` 的同时拦截含坏分支的 `.mixedAct`；`certifiedGatedKernel` 将全分支门控接至 `CertifiedStepSafe`。
- **[`Dao.Alignment.ReflectiveAgency`](../../formal/Dao/Alignment/ReflectiveAgency.lean)**：静态 `threeCutValuationInvariance`（`#[]` 零公理）与 `threeCutValuationSharpness`（Rank-3 Mathlib `[propext, Classical.choice, Quot.sound]`）基础上，第 7 节进一步落地动态三切割定理（均严格 `#[]` 零公理）：`dynamicThreeCutOcapPreservation` 证得 `ocapNoPullProcess` 下动态改图中的 `ThreeCutArchitecture` 持续存在（`ViabilityKernel`，采用 `maximalCut` 给出联合写入排斥而非三通道间相互故障隔离）与 `ocapPolicyInternalProcess` 下的三锚点估值不变；`dynamicThreeCutCrossShieldWiringSafe` 证跨盾连边保切；`dynamicThreeCutFailureSharpness` 以精确前向污点传播推入放宽 `relaxedPushAddEdgeStep` 见证单边越界即摧毁三切割架构。
- **动态 `WriteGraph` 演化与能力隔离（[`Dao.Core.DynamicWriteGraph`](../../formal/Dao/Core/DynamicWriteGraph.lean)，`243` 声明，严格 `#[]` 零公理）**：
  1. **割格与单边精确充要边界**：`cutLatticeBounds`、`notWriteClosureIffNonemptyAirGapCut`、`addEdgeBetweenShieldsPreservesCut`、`delEdgePreservesCut`、`singleEdgeCutPreservationIff` 与四象限见证 `fourQuadrantEdgeWitness` 完整刻画动态加删边何时保住或摧毁 `AirGapCut`。
  2. **非重言对象能力步进 (`ocapNoPullProcess`)**：迁移关系不提及任意盾集 `S` 与锚点 `a`，以持久化前向闭合 `policyTainted ⊇ WriteClosure` 防止删边洗白污点；`policySpawn` 对一切新生策略节点无条件标污（不论 `asWriteRoot`）；`ocapNoPullPreservesExternalExclusion` 与 `ocapNoPullPreservesAirGapCutKernel` 证 `AirGapCut` 在动态加删边与节点生成下的 `ViabilityKernel` 保持；`ocapPolicyStepPreservesFixedCut` 证特定步骤对固定旧盾（限旧节点）的保持。
  3. **动态因果起源与同步非干涉**：`dynamicOriginNeverPolicy` 证所有已分配未标污节点的 `origin` 始终在 `WriteClosure` 之外；`ocapNoPullTraceNonInterference` 在允许策略内部操作任意交错下于同步外部输入轨迹（`MatchedExtRun`）保持 `ExternalAgree`；`ocapNoPullFrozenExternalAnchorInvariance` 证纯策略步骤下外部未标污锚点估值不变。
  4. **显式放宽与锐度反例**：`ambientAuthorityPushBreachesAnchor`（`relaxedPushAddEdgeStep` 单步放宽目标安全检查并保持精确前向污点传播与 `DynWellFormed`）、`confusedDeputyPullBreachesAnchor`（`relaxedDeputyAddEdgeStep` 仅撤除 `¬ policyTainted src` 守卫）与 `transientBackedgeRefutesEndpointCert`（短命回边中间破坏割、两端静态 `AirGapCut` 皆过但 `val .anchor = 0 → 1`）。
- **[`Dao.Alignment.Refinement`](../../formal/Dao/Alignment/Refinement.lean) 第 9 节 (`checkDynamicStepCut` / `checkDynamicTraceCut`)**：补入有限 `WireNodeCert` 跨步与追踪审计（严格 `#[]`）：`checkDynamicStepCut` 校锚点一致、节点数与 `policyMask` 单调、边端点界内及相邻 `P_t ∩ S_{t+1} = ∅`；`checkDynamicTraceCut` 以 `nextTaintNodes`（含 `EdgeReachWithin c.edges c.numNodes` 可达定理）在整条轨迹上跨步累积传播历史污点，`launderingTraceRejected` 构造性拒绝对 `c0 → c1（删边）→ c2（入盾）` 洗白轨迹的放行。
- **[`Dao.Alignment.VerdictKernel`](../../formal/Dao/Alignment/VerdictKernel.lean)（严格 `#[]` 零公理，零 `.injEq` `propext` 豁免）**：补全 `daoli-verdict-wasm` 微核剩余 `2/3` 形式规格：全部 17 个位掩码判决与单条不兼斥机制互斥（`clauseHitRefutedDisjoint`）、`evalCutBitmask` 不动点停机（`evalCutLoop_reaches_fixedpoint`）与三路一致/空气隙充要（`evalCutBitmask_iff_airGapCut`），以及完整 4 切割 `evalVerdict` 端到端一致性（`evalVerdict_hardCombined_broken_forces_obstructed`、`evalVerdict_taintedWrite_actionMode_forces_obstructed`、`evalVerdict_grounded_implies_all_four_airgap_cuts`）；[`verify_verdict_kernel_parity.py`](../../wen/scripts/verify_verdict_kernel_parity.py) 对活体 `daoli_verdict_wasm.wasm` 实测 `71/71` 逐位一致（`formal_runtime_to_lean_refinement_proved = False` 编译器精化仍显式留白）。
- **诚实边界（收窄但仍留外部）**：`Refinement` / `GatedRuntime` 的检查严格相对于调用方传入的 `(audit, cert, obs)` 快照与符号节点 ID，且 `checkDynamicTraceCut [] = true` 空真成立、线格式尚无独立字段表征非根 `policySpawn` 历史污点；Core 的 `ocapNoPullProcess` 依赖 `DynWellFormed` 中的持久化 `policyTainted` 能力分类成立、`ocapNoPullTraceNonInterference` 依赖于匹配外部步的同步使能及可信外部输入 `externalPut`——物理 / OS / WASM 沙箱是否真正拦截侧信道、越界边注入与提取器忠实性仍归第二阶运行时与 [`docs/LOOP.md`](../LOOP.md) `L4`。

---

## 3. 独立跨模型与只读对抗审阅记录（Codex Astra + 原生 `@verifier`）

本阶段主要委托只读 **Codex Astra (`gpt-6.3-astra`, `-e high`)** 独立对照总纲与 `DE-30` 对四大支柱及内生接缝进行三轮主审与专题复审（Item C 含内），并在 Astra token 额度暂停期间由全新只读上下文原生 `@verifier` 完成 Stage-1 收口双分支的独立对抗签收：

1. **首轮全量审计（发现 `2 P0 / 5 P1 / 5 P2`）**：精准揭出初版 `SovereignGovernance.lean` 两处规范级漏洞（`P0-1`：`v5FenceEnabled` 未检查 `activeDeps` 导致被否定依赖可通过 `reconciliationCut uBad true` 复权；`P0-2`：`.confirmAttempt` / `.dispatchTimeout` 缺少未决企图、锁所有权、阶段/纪元/回执前提而允许跨企图偷锁与幽灵确认）以及跨模块 `5` 项表述/见证强度偏差（`P1-1..5`）。
2. **首轮复核（2 P0 + 初轮 5 P1 全解决；新增 `3` 项治理边界 P1）**：确认原 `P0-1`、`P0-2` 与 `P1-1..5`（除 `DecentralizedPersistence` 一处导语残余 `P2` 外）全部解决，无新 `P0` 回归；进一步指出 `P1-N1`（`migrate` 允许在已派发企图未决时切换纪元导致永久挂死）、`P1-N2`（超时 `.uncertain` 缺少合法探测终局路径）与 `P1-N3`（已排队企图在晚到否定或刹车后仍可 `.dispatchToHost`）。
3. **二轮复核与终局闭环**：Astra 签收 **`P1-N1`、`P1-N3` 与 `DecentralizedPersistence` 标题修订**，并在 `P1-N2` 中精准指明「超时后遇晚到否定但宿主机实际已执行」时真实阳性结算不应对外强行阻塞；随即放宽 `.resolveUncertain` 的阳性结算以如实写回 `activeDeps`、完整保留 `taintSet` / `auditDebts` 并保持 `v5FenceEnabled = false`，在 `linearizationIntegrity` 增补该见证并重跑 `check_architecture.py` + `Dao.Test.Axioms`（`3447 jobs` 全通过）。
4. **支柱二 `W_R^rect` 专题审计与复核闭环（`DecentralizedPersistence` 第 4–6 节）**：只读 Codex Astra（`gpt-6.3-astra`, `-e high`）确认核心构造、无选择公理 `#[]` 非阻塞设计、`dynamicStateRectCompatibilityIff` 及跨分支分离 `innerRectSeparatesFromDynamicRect` 无 `P0` 缺陷，并提出 `2 P1 + 3 P2` 精炼建议（`P1-1` 明确 `W_R^rect ⊆ W_R` 与 `W_R^decent ⊆ W_R` 对 `hRefines` / `UniformPublicCell` 的条件依赖、`P1-2` 补齐显式公共策略分离 `publicStrategySeparatesFromPublicRect`、`P2-3` 补证全 `Bool × Bool` 步 0 叉积 `StaticFullRectStep0`、`P2-4` 统一「归纳不变集」措辞、`P2-5` 在 `dynamicRectNonTrivialWitness` 签名中公开全历史菜单性质）；全部 5 项经修订后复核（`cx -r`）数学部分全部 `PASS`，仅标出概览第 25 行遗漏 `hRefines` 一处文档提示，随后已同步补正并重跑编译、零公理扫查与静态门禁。
5. **动态 `WriteGraph` 专题双轮审计（`0 P0 / 4 P1 / 4 P2` → 全部 P1 修复与验证闭环）**：
   - 首轮 Astra（`gpt-6.3-astra`, `-e high`）确认割格与主干证明无 P0 循环，但指出 `P1-1`（`policySpawn _ _ false` 留下干净起源可传入策略自选载荷）、`P1-2`（线格式 `checkDynamicStepCut` 相邻对检查无法拦截跨步删边污点洗白）、`P1-3`（同步新生标识符消耗使能假设）与 `P1-4`（锐度构造放宽约束过松）。
   - 修复全部 `4 P1` 后复审（`cx -r`）确认 `P1-1` 与 `P1-3` 完全闭合、`P1-2`（累积历史污点闭包 `nextTaintNodes` + `launderingTraceRejected`）在给定线模型内闭合，并进一步抓出 `P1-A`（`relaxedPushAddEdgeStep` 未固定精确前向污点闭包）、`P1-B`（`ReflectiveAgency.lean` 第 7 节固定终点 `WriteReach` 归纳报错预期）及 `P2-A/B/C`。随即固定精确前向污点闭包、改用泛化归纳引理、`checkDynamicStepCut` 补全 `masksSubsetBits`、`EdgeReachWithin` 连至 `nextTaintNodes` 并在 `Dao.Test.Axioms`（`3448 jobs`）与 `formal/core-isolated`（`62 jobs`）中全部构建通过；终轮联合复审确认 `②-d` `0 P0 / 0 P1`。
6. **支柱三 ②-c 时钟公平性专题审计与 `DE-30` 闭环（`0 P0 / 3 P1 → 0 P0 / 0 P1` 签收）**：只读 Codex Astra（`gpt-6.3-astra`, `-e high`）确认 9 条新定理数学本身无反例，并指出 3 处 `DE-30` 过界宣称（`tickProjectedClockUnitStep` 受限子系统作用域、`ClockPeriod P ≥ 2` 非空边界、`.lockedBy 1` 见证的 `isCleanWorld` 区分）；全部修订后经 `cx -r` 复核正式签收 **`P0 = 0 · P1 = 0 — Sign-off granted`**。
7. **Stage-1 收口专题只读对抗签收（`d-port` `Item D` & `rect-complete` — 原生只读 `@verifier`，`0 P0 / 0 P1`）**：依仓库 Astra token 额度暂停规则未调用外部 Codex Astra，由全新只读上下文原生 `@verifier` 独立核对原问、依赖层序与 `DE-30` 边界后正式签收：`SovereignGovernance`（`Item D` 定理 `17–19`、`625` 声明 `#[]`）、`DecentralizedPersistence`（非全称单元分解与逐点非空矩形、`405` 声明 `#[]`）及 `CoGovernance`（`classicalPointwiseNonemptyIffDynamicStateRect`、`[Classical.choice]` Rank 3 合规）均 **`0 P0 / 0 P1`**，并由 `Dao.Test.Axioms`（`3448 jobs`）同步完成全库复验。

---

## 4. 永久边界与下一阶（实 / 验 / 行）交接

以下边界并非证明技术欠账，或属先验不可越之墙，或属必须进入经验/运行时领地验证之腿：

| 边界分类 | 内容 | 对应去向 |
|---|---|---|
| **先验永久壁垒** | **验 ⊭**（前缀分裂排斥零误报精确安全证书：[FiniteLog](../../formal/Dao/Core/FiniteLog.lean)）与 **独 ⊭**（动力学不相容价值择一：[Boundaries](../../formal/Dao/Core/Boundaries.lean)） | 约束全仓所有声称边界 |
| **数学开放问题（Stage-1 扩展已闭环）** | 原留待扩展的两项 Stage-1 数学问题均已证闭：(1) 非全称单元权利（超越 `liftUnivRights`）下的动态单元/状态精确分解（`dynamicCellRectCompatibilityIff`）与双向严格分离（`nonUnivCellRightsSeparateFromStateLift`）；(2) 逐点非空动态矩形闭包（`PointwiseNonemptyDynamicRect` 在显式 `ChoiceSelector` 与有限可判定 `Bool`/`Fin` 下 `#[]` 等价，一般无界动作空间在 Rank-3 `CoGovernance` 经 `classicalPointwiseNonemptyIffDynamicStateRect` `[Classical.choice]` 等价） | 已分别落入 [`DecentralizedPersistence.lean`](../../formal/Dao/Alignment/DecentralizedPersistence.lean)（`#[]`）与 [`CoGovernance.lean`](../../formal/Dao/Alignment/CoGovernance.lean)（Rank-3） |
| **运行时对应 (`L3`/`L4`)** | `VerdictKernel.lean` 已补齐 `daoli-verdict-wasm` 全微核 Lean 规格与活体 WASM `71/71` 差分一致；剩余《文4》WASM 执行器语句消滴，及从编译后 `rustc`/LLVM WASM32 字节码到 Lean [`Refinement.lean`](../../formal/Dao/Alignment/Refinement.lean)/[`VerdictKernel.lean`](../../formal/Dao/Alignment/VerdictKernel.lean) 的编译器级机器精化证明与外部时钟/验签对接 | 接入 `wen/` 与 `mirror/` 对应层 |
| **实证与现实校准 (`L5`/`L8`/`L10`/`L11`)** | `RealHarmSplitBridge`（`120` 行 `AD1` 真实执行伤害三纤维 `FiniteLog` + `TimelyObservation` 决前探针桥，严格 `#[]`）、`AdaptiveSerialSync`（`180` 声明 `#[]` 自适应多轮同步）、`EndogenousLockIn`（`132` 声明 `#[]` 内生 `Q4` 锁定/消解与盲区）及 `MultiAgentCoSelection`（`302` 声明 `#[]` `Q10`/`Q13`/`Q15`）已全部并入 `main`；余留外部开源提交 `L5 v2`、`LA4` 对照实验与新 GPU 协议（待《文》与形式化稳固后批准启动）、`MIR-RRI-3` 前瞻样本、`Q4`/`Q5` 外部公开数据实测及 `PRW-Φ` 伴随裁决 | 接入 [`empirical/`](../../empirical/TESTS.md) 与 [`docs/LOOP.md`](../LOOP.md) |
