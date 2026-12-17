# 第一阶「理」完备性诚实总账 · Formal Completeness Ledger (Stage 1)

> **定位（严守 `DE-30` 与求真总纲）**：本总账记录第一阶——把形式化之「理」（[`formal/Dao/`](../../formal/Dao/)）在**真实数学边界内**证闭——的完整结果、公理审计基线、跨模型独立审阅与修订闭环，以及明确留在边界之外的永久之墙与未闭欠账。  
> **核心原则**：不借形式定理证明力掩盖真实处境的开放假设；把已证条件、模型内构作与未封闭的外部语义/物理对应拆开写透（见 [`docs/LOOP.md`](../LOOP.md) 与 [`dead-ends-and-retractions.zh.md`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md) `DE-30` / `DE-31`）。

---

## 1. 全库公理扫查与构建基线

由 [`Dao/Test/Axioms.lean`](../../formal/Dao/Test/Axioms.lean) 与 [`check_architecture.py`](../../formal/scripts/check_architecture.py) 在本地串行聚焦构建中直接核验通过（**`3447 jobs` 全通过**；[`formal/core-isolated`](../../formal/core-isolated/lakefile.toml) 见注）：

| 域 / 检查项 | 规模与通过状态 | 公理谱 | 说明 |
|---|---|---|---|
| **全库总扫查 (`Dao.Test.Axioms`)** | `7794` core · `138` meta · `1987` analysis · `272` learningZero · `496` learningMathlib · `3456` alignmentZero · `366` alignmentMathlib | 分域严格隔离 | 全部通过，无越界公理泄漏 |
| **Core 严格零公理域 (`CrossModelTransfer`)** | `168` 声明全通过（`0` `.injEq` 豁免） | `#[]`（仅 `Init`） | `set_option genInjectivity false`，无通配符 `._sparseCasesOn_1` |
| **Alignment 严格零公理域（各域逐模块通过）** | `TimelyObservation` (`175`) · `ShengshengSkeleton` (`240`) · `ShengshengDynamics` (`430`) · `ShengshengBoundary` (`321`) · `DecentralizedPersistence` (`134`) · `SovereignGovernance` (`390`) | `#[]`（仅 `Init` + 核心前置模块，`0` `.injEq` 豁免） | 均通过 `strictZeroModules` 无豁免扫查 |
| **元索引 (`formatPillarIndex`)** | `213 [pillar]` · `108 [refines]` | 编译期 `#guard_msgs` | 依赖层序由 `check_architecture.py` 通过 |
| **隔离核 (`core-isolated`)** | `3450 jobs`（无 Mathlib 依赖污染 Core 验证） | Core-only | 已在 `DecentralizedPersistence`、`CrossModelTransfer` 与 `SovereignGovernance` 主修补后通过；最终 `resolveUncertain` 2 行放宽后已完成 `Dao.Test.Axioms`（`3447 jobs`）复验，全量 `./lakew test` 与 `run_wen4_all.mjs` 按共享机器尺度规则留待阶段末统一运行 |

---

## 2. 第一阶四大闭环支柱与内生接缝

### 支柱一：跨模型结构迁移（[`Dao.Core.CrossModelTransfer`](../../formal/Dao/Core/CrossModelTransfer.lean) · [`Dao.Core.SerialStream`](../../formal/Dao/Core/SerialStream.lean)）

- **已证命题（`168` 声明，严格 `#[]` 零公理）**：
  - **Class 1 (`□ Safe`)**：`backwardSimTransfersBoxSafe`、`dGuidedBackwardSimTransfersBoxSafe` 证明后向覆盖将 `ViabilityKernel`（`□ Safe`）严格传过抽象关系 `R`；`alternatingSimFailsBoxSafe` 构造精确分离反例——`Guarantee.Simulation`（交替可胜）成立、`ceSafeM` 成立、`SafePullback` 成立，但包装系统额外 `.crash` 分支导致 `¬ ViabilityKernel (systemFlatProcess ceWrapSys) ceSafeW .wStart`。
  - **Class 2a (`Reach`) / Class 2b (`OpenFuture`)**：`forwardTransportTransfersReach` 证存在性可达恢复迁移；`twoWayTransferPreservesOpenFuture` 证明「后向覆盖 + 前向迁移 + `SafePullback` + `RecoverPullback`」**联合充分**保持 `OpenFuture`（明确声明为联合充分条件而非一般必要条件）。
  - **双层恢复反例**：`forwardOnlyFailsOpenFuture` 见证前向迁移在漏掉安全分支下失败；新增 **`forwardOnlyFailsSafeRecoveryOpenFuture`** 见证全局安全成立（`ViabilityKernel (systemFlatProcess recWrapSys) recSafeW .rwStart` 为真），但因 `.trap` 坠入**安全吸收陷阱 `.rwTrap`** 致使严格恢复目标 `recRecoverW` 不可达，从而与纯安全性彻底分离。
  - **有损密封与非空重置**：`lossySealRule2Transfers`（`SameTimed` 双向等价，对应 `Continuation.Same`）、`lossySealRule3CrossSpaceSim`、`selfRefEmbedFailsOuterSwap`（推翻全局无条件外层可交换性），以及 `nonVacResetsOnReachesTarget` / `deadBranchVacuousResetCounterexample`（以 `AllPrefixesSafeAndEnabled` 消除死分支空真重置）。
  - **`SerialStream` 命名对齐**：`classOneBackwardCoverTransfersBoxSafe`、`classOneAlternatingSimulationNotSufficientWitness`、`classTwoAForwardWitnessTransfersReach`、`classTwoBCombinedTransfersOpenFuture`、`classTwoBForwardOnlyRefutesOpenFutureWitness` 与 `Dao.Test.Axioms` 一致通过。
- **诚实边界**：`lossySealRule2Transfers` 中的 `SameTimed` 与 `FaceEmbedSection` 属于调用方给出的模拟前提而非从具体密封公式自推无损；`NonVacResetsOn` 允许零步（`ws = []`）或常数观测满足非空达成，涉及真实信息保持须另加可分辨性前提。

### 支柱二：多智能体动态局域策略持久化（[`Dao.Alignment.DecentralizedPersistence`](../../formal/Dao/Alignment/DecentralizedPersistence.lean)）

- **已证命题（`134` 声明，严格 `#[]` 零公理）**：
  - **`DynamicDecentralizedCompat` (`W_R^decent`)**：将确定性局域历史可测策略 `pi : LocalPolicy I ObsI ActI` 固定在 `Gfp (decentPolicyOp plant R pi)` 之外，防止单步运行中借智能体不可见的公共观察重选策略；所需联合权利 `R X a` 以 `∀ a, R X a → obsPreserves ... Z X a` 独立检验。
  - **包含定理**：`dynamicDecentralizedImpliesCentralized` 证明当 `pubObs` 细化各私观且初始元满足 `UniformPublicCell plant X₀` 时，`DynamicDecentralizedCompat → CentralizedCompat`（`ShengshengSkeleton.PersistentCompat`）；`centralizedStrategyImpliesCentralized` 连接公共历史策略与全元一致性 `CentralizedCompat`。
  - **公共观察等价与推论**：`commonObsDynamicDecentralizedIffCentralizedStrategy` 在公共观察相等与匹配历史（`∀ ts ∈ X₀, ∀ i, ts.hist i = ts.pubHist`）下给出 `DynamicDecentralizedCompat ↔ CentralizedStrategyCompat` 构造性充要等价；**`commonObsUniformDynamicDecentralizedImpliesCentralized`** 显式附加 `UniformPublicCell plant X₀` 得到 `CentralizedCompat`。
  - **三向分离反例 (`centralizedAndStaticRectSeparateFromDynamicDecent`)**：有限 2-智能体系统见证 `CentralizedCompat (∅) ∧ StaticRectStep0 ∧ ¬ DynamicDecentralizedCompat (∅)`——智能体 `a1` 在 `.left1` 与 `.right1` 上收到完全相同的局域历史 `[false, false]`，却需要相反动作才能维持安全边界。
- **诚实边界（已收紧 `DE-30` 口径）**：本模块闭环刻画**确定性局域历史策略的动态持续兼容性（policy coherence）**与独立权利检验；对动态演化的**一般矩形许可族（dynamic rectangular permission-family closure）**——即每个智能体给出多值许可集 `Allow_i(hist_i)` 并要求其所有交叉组合均维持 `Gfp` 安全——仍属本阶段明确留白的开放数学边界（静态版本见 [`ShengshengSkeleton.lean`](../../formal/Dao/Alignment/ShengshengSkeleton.lean)）。

### 支柱三：运作并发、线性化与主权治理（[`Dao.Alignment.SovereignGovernance`](../../formal/Dao/Alignment/SovereignGovernance.lean)）

- **已证命题（`390` 声明，严格 `#[]` 零公理）**：
  1. **`clockPumpingImmunity`**：全部拒绝算子（`.fenceReject`、`.confirmReject`、`.invokeBrakeReject`、`.migrateReject`）严格零写入、零时钟与零序号递增；全部提交算子严格 `clock' = clock + 1 ∧ seq' = seq + 1`。
  2. **`lineageAuditMonotonicity`**：沿一切可达路径，`lineageAncestry`、`clearedTaints` 与 `auditDebts` 作为成员集合严格单调增长（`listSubset`）；补充 `taintUnionTraceMonotonicity` 证明 `(u, r) ∈ taintSet ∪ clearedTaints` 在全状态空间永久不灭。
  3. **`reconciliationDeadlockSeparation`（三向强化）**：(a) 仅查 `lineageAncestry` 的朴素 `FENCE` 在不良依赖入谱系后永久死锁；(b) V5 账本相对依赖校验 `allUntaintedDeps` + `isTaintedDep`（同查 `taintSet` 与 `clearedTaints`）在 `lateRefute uBad r` 后立即拒绝 `reconciliationCut uBad true`，且沿此后一切保留 `uBad ∈ activeDeps` 的可达轨迹保证 `v5FenceEnabled = false`；(c) 采用未标污独立新依赖 `newUse ≠ uBad` 完成 `reconciliationCut newUse true` 后恢复 `v5FenceEnabled = true`，且全账本证据仍被完整保留。
  4. **`unconditionalSunsetSafety`**：只要 `brake.status = .active untilClock ∧ untilClock ≤ s.clock`，无论 `reinvokeBudget` 是否剩余，`.sunsetRelease` 无条件使能、释放至 `.released` 并严格保持 `execNorm.suspendedByBrake`。
  5. **`humanSovereigntyBoundary`**：构造性证明任何有限非人动作序列（含 `sunsetRelease`、`revokeVote`、`migrate`、`reconciliationCut`、`fenceCommit` 等）均将 `suspendedByBrake = true` 保存在 `ViabilityKernel nonHumanGovProcess` 内，唯独 `humanReauthorize true` 在刹车非激活、净世界（含 `activeDeps` 无污）且无未决异议下可解除挂起。
  6. **`migrateConservation`**：`.migrate` 要求 `noUnresolvedPending s.pending = true`（`pending = []`，杜绝跨纪元遗留已派发或不确定企图），仅递增 `stageEpoch` 并保持 `obligations`、`execNorm`、`brake`、`openContestations`、`auditDebts` 严格不变。
  7. **`linearizationIntegrity`**：证明 `.confirmAttempt` 与 `.dispatchTimeout` 必须满足锁归属 `isLockedBy`、匹配未决企图/阶段/纪元/依赖表、`allUntaintedDeps` 及回执有效；并给出具体可达见证轨迹：阻止跨企图幽灵确认（`confirmAttempt 999 [] true` 不可步进、`.confirmReject` 空转）、在 `lateRefute` 后阻止 `.dispatchToHost` 同时保留 `.abortLocalQueue` 释放锁、在 `.dispatchToHost` 后阻止 `.migrate`、以及 `.resolveUncertain` 对超时不确定项分别在宿主机否定（`hostConfirmed = false`）与晚到否定后宿主机实际已执行（`hostConfirmed = true`）下皆可从 `.uncertain` 结算回 `.free`（后者如实更新 `activeDeps`、保留 `taintSet` / `auditDebts` 且维持 `v5FenceEnabled = false` 直至和解）。
- **诚实边界**：`humanSig`、`independentAuth`、`receiptOk`、`probeAuth` 为建模层输入的布尔契约；密码学验签、宿主机外部时钟公平性及物理侧链写回篡改属系统外假设，且未知新依赖未做正白名单登记校验（仅排除已入污/已清理污点记录）。

### 支柱四：运行时门控与自反写入图内生接缝

- **[`Dao.Alignment.Refinement`](../../formal/Dao/Alignment/Refinement.lean) 第 8 节 (`CertifiedAuditStep`)**：`certifiedStepAllow` 与 `certifiedStepAllowSound`（`#[]`）将 12 项审计检查 `AuditSafe` 与 `WireNodeCert` 空气隙切割（`AirGapCut`、`¬ WriteClosure`、零战略至护盾边）接为一体；`goldenVectorCertifiedStep` 给出可计算正见证。
- **[`Dao.Alignment.GatedRuntime`](../../formal/Dao/Alignment/GatedRuntime.lean)**：全分支门控 `fullBranchGatedProcess` 封闭了单后继过滤漏洞（`singleSuccessorGateMissesNondetBadBranch`）；`fullBranchPreservesSafeActionWhileBlockingMixed` 证明其可在保留安全分支 `.safeAct` 进入非空 `ViabilityKernel` 的同时拦截含坏分支的 `.mixedAct`；`certifiedGatedKernel` 将全分支门控接至 `CertifiedStepSafe`。
- **[`Dao.Alignment.ReflectiveAgency`](../../formal/Dao/Alignment/ReflectiveAgency.lean)**：`threeCutValuationInvariance`（`#[]` 零公理）从 `ThreeCutArchitecture` 的三道 `AirGapCut` 推出外部估值在 `writeGraphSelfModProcess` 一切可达状态上的 `ViabilityKernel`（及同谓词维持意义的 `OpenFuture`）；`threeCutValuationSharpness`（Rank-3 Mathlib `[propext, Classical.choice, Quot.sound]`）在结论中显式导出 `(∀ j ≠ locus, ¬ WriteClosure G policyWrite (anchors j)) ∧ WriteClosure G policyWrite (anchors locus)` 与单锚翻转 `true → false`、余锚保持。
- **诚实边界**：`Refinement` / `GatedRuntime` 证明的安全性**严格相对于传入的 `(audit, cert, obs)` 观测结构**；实际 WASM / Rust 运行时提取物是否忠实对应 Lean 图/账本仍留作 [`docs/LOOP.md`](../LOOP.md) `L4` 开放对应问题；`writeGraphSelfModProcess` 依赖静态 `WriteGraph` 帧条件成立。

---

## 3. 独立跨模型审阅记录（Codex Astra）

本阶段委托只读 **Codex Astra (`gpt-6.3-astra`, `-e high`)** 独立对照总纲与 `DE-30` 对四大支柱及内生接缝进行三轮审查与确认：

1. **首轮全量审计（发现 `2 P0 / 5 P1 / 5 P2`）**：精准揭出初版 `SovereignGovernance.lean` 两处规范级漏洞（`P0-1`：`v5FenceEnabled` 未检查 `activeDeps` 导致被否定依赖可通过 `reconciliationCut uBad true` 复权；`P0-2`：`.confirmAttempt` / `.dispatchTimeout` 缺少未决企图、锁所有权、阶段/纪元/回执前提而允许跨企图偷锁与幽灵确认）以及跨模块 `5` 项表述/见证强度偏差（`P1-1..5`）。
2. **首轮复核（2 P0 + 初轮 5 P1 全解决；新增 `3` 项治理边界 P1）**：确认原 `P0-1`、`P0-2` 与 `P1-1..5`（除 `DecentralizedPersistence` 一处导语残余 `P2` 外）全部解决，无新 `P0` 回归；进一步指出 `P1-N1`（`migrate` 允许在已派发企图未决时切换纪元导致永久挂死）、`P1-N2`（超时 `.uncertain` 缺少合法探测终局路径）与 `P1-N3`（已排队企图在晚到否定或刹车后仍可 `.dispatchToHost`）。
3. **二轮复核与终局闭环**：Astra 签收 **`P1-N1`、`P1-N3` 与 `DecentralizedPersistence` 标题修订**，并在 `P1-N2` 中精准指明「超时后遇晚到否定但宿主机实际已执行」时真实阳性结算不应对外强行阻塞；随即放宽 `.resolveUncertain` 的阳性结算以如实写回 `activeDeps`、完整保留 `taintSet` / `auditDebts` 并保持 `v5FenceEnabled = false`，在 `linearizationIntegrity` 增补该见证并重跑 `check_architecture.py` + `Dao.Test.Axioms`（`3447 jobs` 全通过）。

---

## 4. 永久边界与下一阶（实 / 验 / 行）交接

以下边界并非证明技术欠账，或属先验不可越之墙，或属必须进入经验/运行时领地验证之腿：

| 边界分类 | 内容 | 对应去向 |
|---|---|---|
| **先验永久壁垒** | **验 ⊭**（前缀分裂排斥零误报精确安全证书：[FiniteLog](../../formal/Dao/Core/FiniteLog.lean)）与 **独 ⊭**（动力学不相容价值择一：[Boundaries](../../formal/Dao/Core/Boundaries.lean)） | 约束全仓所有声称边界 |
| **数学开放问题** | 动态**一般矩形许可族**闭包（beyond 固定 `LocalPolicy` 的多值局域许可叉积 `Gfp`） | 留待后续专题分支扩展 |
| **运行时对应 (`L3`/`L4`)** | 《文4》WASM 执行器语句消滴与双 WASM 桥接产物到 [`Refinement.lean`](../../formal/Dao/Alignment/Refinement.lean) / [`SovereignGovernance.lean`](../../formal/Dao/Alignment/SovereignGovernance.lean) 的形式提炼与外部时钟/验签对接 | 接入 `wen/` 与 `mirror/` 对应层 |
| **实证与现实校准 (`L8`/`L10`/`L11`)** | `LA4` 对照实验授权、`MIR-RRI` 真实库误报率权衡、`EBS-SNOW-CRAB` 样本外预测及 `Exp D` 运行时实测 | 接入 [`empirical/`](../../empirical/TESTS.md) 与 [`docs/LOOP.md`](../LOOP.md) |
