# `formal/Dao/` 只读主干审计快照（2026-12-22）

> 本文档为只读静态审计归档（来源：`spine-auditor` 在本轮 Stage 1 的消息 `#5`，时间戳 `2026-12-22 16:39:43`）。
> - **审计基线**：`8ed3f16edc32f63f68c13595e8143bf24c910d1e`（共 `272` 个 `formal/Dao/**/*.lean` 文件；此后 `SpineBus.lean` 在 `8f082af6ad` 合入并由 `9dd0342bdb` 接入 `Dao/Core/Spine.lean`，文件数变为 `273`）。
> - **审计范围与方法**：仅做只读源码/导入图/配置扫描，未编辑文件，未运行 Lean 构建、测试或 `nanoda_bin`。
> - **规模分布**（基线 `272` 个 `.lean` 文件）：`Dao.Alignment`: 101，`Dao.Analysis`: 63（含 barrel），`Dao.Core`: 90（含 `Dao/Core.lean`），`Dao.Learning`: 11，`Dao.Test`: 6，`Dao.Tools`: 1。

---

## 1. 传递导入闭包：62 个 `Dao.Analysis.*` 叶/子模块 → `Dao.Core.*`

- **45 个传递连通**（22 个直接导入 + 23 个经 `Analysis` 间接导入）
- **17 个真正断开的纯 Mathlib 孤岛**（传递闭包中 0 个 `Dao.Core*`）

| 子目录 | 总数 | 传递连通（直接 / 间接） | 真正断开 |
|---|---:|---:|---:|
| `Decision` | 13 | 10（5 / 5） | **3** |
| `Dynamics` | 18 | 7（4 / 3） | **11** |
| `Geometry` | 17 | 14（8 / 6） | **3** |
| `Probability` | 10 | 10（3 / 7） | **0** |
| `Quotients` | 4 | 4（2：`ProbAdaptiveSync`、`QuantitativeLift` / 2：`AdaptiveQuotientRollout`、`DeterministicQuotientBridge`） | **0** |

**17 个真正断开的纯 Mathlib 孤岛**（无传递 `Dao.Core*` 导入）：

- **`Decision`（3）**：`DelayedQuestion`、`ReadBudget`、`TimelyReply`
- **`Dynamics`（11）**：`EligibilitySNR`、`FeedbackWeight`、`FieldNoether`、`LieAlgebraDynamics`（→`SymmetryFlowBridge`）、`NoetherConservation`、`PhaseResponse`、`RecentInput`、`ReciprocalResponse`、`SymmetryFlowBridge`、`SymplecticPoisson`（→`LieAlgebraDynamics`、`NoetherConservation`）、`WalkFeedback`（→`FeedbackWeight`）
- **`Geometry`（3）**：`RenouNetwork`、`ReturnDimension`（→`SignalDimension`）、`SignalDimension`

---

## 2. `Dao.Core` 中的平行原语重复（供 `SpineBus.lean` 统一时参照）

**已桥接（应复用，勿重复）**：

- `CoveringAndGluing.lean:704-755`：`dynamicXiangIffGlobalActionQuotient`、`quotientExistsIffAll`（连接 `DynamicXiang`、`GlobalActionQuotient`、`Observation.realizedQuotientExistsIff`）、`ziWriteIsolatedIffModularWriteIsolated`。
- `GroupFactorization.lean:506-538`：`readoutIsolatedOfModularWriteIsolated`、`readoutIsolatedOfModularWriteIsolatedPassiveClosed`。
- `UnifiedDynamicsBus.lean:150,273,311,486,853`：`DynHom.backwardSim`、`dynSysExactSummaryIffKerClosed`、`dynHomPreservesPrefixSplit`、`groupActDynHomViabilityIff`、`DiscreteFlow.flowReachIffMonoidReach`（`Reach` ↔ `MonoidReach`）。
- `Unit.lean:51-128`：委托至 `JointKernel`、`Observation`、`Fixpoint`、`Unfolding`。

**当时仍未统一的 6 类平行原语**：

1. **`Reach` / 传递闭包**：`Unfolding.Reach`（L381，`Trace` 基础）vs `Observation.WriteReach`（L718，归纳 `+`）vs `SelfReferenceBoundary.DepReach`（L89）vs `OrderAndCycles.EdgeReach`（L293）vs `UnifiedDynamicsBus.MonoidReach`（L573，`∃ m, act m s = t`；仅在 L853 为 `DiscreteFlow.toProcess` 桥接）vs `JointKernel.ReachLift`（L72）vs `CrossModelResourceControl.StrategyReach`（L391）vs `Number.{ComplexGenesis.{PhaseReach,StepReach},NumberGenesis.AddReach}` vs `WenSemantics.XingUnifiedMeta.ConstReaches`。
2. **转移系统打包（Transition system bundles）**：`Unfolding.Process`（L338 `Frame`）vs `UnifiedDynamicsBus.DynSys`（L89）vs `BeliefFilter.ObsStep`（L120，仅 `toProcess`）vs `Unit.Triple`（L40）vs `ZiOperator.Zi`（L106，仅 `toProcess`）。注：`DynSys`、`ObsStep`、`Triple` 之间原本无直接适配器；`BeliefFilter.FiberLift`（L311）与 `JointKernel.FiberLift`（被 `Unit.lean:65` 引用）同名，统一前需核对签名一致性。
3. **商的存在性（Quotient existence）**：`Observation.realizedQuotientExistsIff`（L387）、`Observation.ExactSummary`（L318）/ `SurgicalIntervention.GlobalActionQuotient`（L107）/ `ZiOperator.DynamicXiang`（L395）已桥接；**当时尚未接入同一枢纽**：`SurgicalIntervention.PassiveClosed`（L81）、`SurgicalIntervention.ModularSurgicalQuotient`（L125，`surgicalQuotientExistsIff` L138）、`CausalCompression.IsCausalQuotient`（L94）、`NondetSerialSync.NoisyQuotientSyncedOn`（L433）。
4. **写隔离 / 非干扰（Write-isolation / non-interference）**：`ZiOperator.ZiWriteIsolated`（L44）↔ `SurgicalIntervention.ModularWriteIsolated`（L71）→ `GroupFactorization.ReadoutIsolated`（L457）已桥接；**未桥接**：`OpenCarrierDynamics.NoEscape`（L95）、`Observation.AirGapCut`（L753）/ `DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut`（L103）、`CausalPoset.FramedAction`（L173；L363 已桥接至 `ZiWriteIsolated`）、`MacroUnit.FramedWeb`（L118）、`SerialStream.outerFramesPreserved`（L337）。
5. **裁决 / 结果类型（Verdict / outcome types，无共享格/适配器）**：
   - Core：`Openness.TriVerdict`（L203：`allow | openLocus | reject` + `TriVerdict.le`）、`Dissipation.Deadlines.MonitorVerdict`（L168：`t | f | u`）、`CoveringAndGluing.GluingOutcome`（L645：`preserved | obstructed`）、`Kernel.FiniteResponse.Reply`（L92）、`Kernel.ResponseDiagnosis.Diagnosis`（L289）、`Kernel.FiniteReading.Answer`（L65）、`WenSemantics.GradableScaleDrift.GradableVerdict`（L54）、`WenSemantics.SituationOperator.{ParentLawStatus,CompareVerdict}`（L798，L851）。
   - Alignment：`Runtime.AuditGuard.StepVerdict`（L54）、`Theory.TimelyObservation.ProbeVerdict`（L443）、`Theory.CoAlignment.VetoDecision`（L634）、`Governance.GovState.BrakeStatus`（L44）、`Governance.GovV5Contract.ContestationStatus`（L62）、`Evidence.OssCommitSplitV5Bridge.{LocalTestStatus,ProbeStatus}`（L102，L109）。
6. **迭代算子（Iteration operators）**：`UnifiedDynamicsBus.DiscreteFlow.flow`（L805：`f (flow n s)`）vs `Dissipation.QuasiMetric.iterMap`（L44：尾递归 `iterMap g n (g x)`）vs `Observation.paced`（L571：`Bool` 调度两层）vs `Unfolding.Run`（L343：关系式 `Nat → S`）vs `JointChoice.Run`（L135）vs `Extensions.{AdaptiveHorizons,CompoundDynamics,ImpermanentBecoming,IntersubjectiveField}`（`iterStep`/`guidedIter`）vs `Communication.{LocalRegeneration.orbit,SerialStream.runUnder}` vs `Number.CounterMachine.runStepsN`。

（审计时 `SpineBus.lean` 尚未存在；后续 Stage 1 已将 `SpineBus.lean` 合入 `main` 并接入 `Dao/Core/Spine.lean`，覆盖上列第 1、2、4 项中的核心部分。）

---

## 3. `formal/layers.toml` 收紧建议与冻结声明安全清单

**`formal/scripts/check_architecture.py:517-540` 关键不变量**：

- `Dao.Core.Kernel.*` 与 `Dao.Core.Spine` 被硬编码为必选 `spine`。
- 对 `Dao.Core.Spine`，`check_architecture.py` 强制其导入闭包与所有标记为 `"spine"` 的 Rank-0 模块（外加 `Dao.Core.Meta`）**严格相等**。任何从 `"spine" → "extension"` 翻转的 Rank-0 模块，必须同步从 `Dao.Core.Spine` 导入中移除（并确认未被下游 `spine` 模块使用）。

**保守的 `layers.toml` `extension` 候选**（仅窄/叶模块：0 份契约、0 个 `wen/bridges/` 引用、0–1 个非 barrel 调用方）：

- **必须保留为 `spine`**（不得降级）：`Dao.Core.Kernel.*`（含 `BeliefFilter`，见 `check_architecture.py:522,528` 硬编码规则）、`Dissipation.{OrderedScale,ReservePool,StorageEscape,Deadlines}`、`Structure.{SurgicalIntervention,HorizonAtlas,OrderAndCycles,GroupFactorization,TransformDynamicsBridge,UnifiedDynamicsBus,CausalCompression,SelfReferenceBoundary,CoupledWeb,OpenCarrierDynamics,ZiOperator}`、`Communication.{AdaptiveSerialSync,LocalDependence,OperatorGenesis,SerialStream,ProbeCycle}`、`Dao.Alignment.Theory.CostlyGenerativity`（6 份契约）、`Dao.Alignment.Runtime.VerdictWasmModule`（1 份契约）、`Dao.Analysis.Decision.Blackwell`（被 `nanoda-receipts-v1` 与 `CoGovernance` 引用）。
- **可安全降为 `"extension"` 的 Core 候选**（需同步修改 `Dao.Core.Spine.lean`；Stage 1 采取零扰动策略，暂未修改 `layers.toml`）：
  - `"Dao.Core.Structure.CausalPoset" = "extension"`
  - `"Dao.Core.Structure.ChoiceScope" = "extension"`
  - `"Dao.Core.Structure.HeytingCoproduct" = "extension"`
  - `"Dao.Core.Structure.JointChoice" = "extension"`
  - `"Dao.Core.Structure.MacroUnit" = "extension"`（注：导入 `CoupledWeb`，故 `CoupledWeb` 仍须保留为 `spine`）
  - `"Dao.Core.Communication.CrossModelResourceControl" = "extension"`
- **可安全降为 `"extension"` 的非 Core 候选**（无需改 `Dao.Core.Spine.lean`）：
  - `"Dao.Alignment.Governance.GovFairness" = "extension"`
  - `"Dao.Alignment.Runtime.GatedRuntime" = "extension"`
  - `"Dao.Alignment.Runtime.ExtractorRefinement" = "extension"`
- 新增的 `Dao.Core.Structure.SpineBus` 在前缀规则 `"Dao.Core.Structure" = "spine"` 下自动归类为 `"spine"`。

**严禁重命名或破坏的冻结模块 / 声明清单**：

- **`formal/layers.toml` `[[declaration_contracts]]`（共 43 项，与 `Dao.Test.Axioms.PolicySpec` 强一致校验）**：
  - Mathlib `#[]`（9）：`QuantitativeLift.{boolScale,discreteDist,pullDist,liftOneConservativeEmbedding,liftOnePullbackNatural}`、`ReflectiveAgency.{threeCutValuationInvariance,dynamicThreeCutOcapPreservation,dynamicThreeCutCrossShieldWiringSafe,dynamicThreeCutFailureSharpness}`
  - Mathlib `[Classical.choice]`（1）：`CoGovernance.classicalPointwiseNonemptyIffDynamicStateRect`
  - Spine API `#[]`（33）：`Unfolding.projectionExactIff`、`Observation.agreeRefutesClosedCert`、`Fixpoint.{gfpFixed,kernelIffGfp}`、`FiniteLog.{splitPassesBad,exactRange}`、`Boundaries.{ParamIndep.notEntails,soundPrefixMonitorPassesBad}`、`JointKernel.jointKernelIffBestSound`、`Unit.Triple.bodyLargest`、`Continuation.extensionIff`、`Guarantee.transfersIff`、`HorizonAtlas.twistHolonomyRefutesGlobalSection`、`CoupledWeb.ziComposeEmergesMacroZi`、`Openness.{gapUnsaid,endogenousSigmaGenesis}`、`SurgicalIntervention.surgicalQuotientExistsIff`、`FiniteResponse.{repairIff,onDemandIff,supplementIff,repairableIff,yesNoIff,oneReplyIff,diagnose}`、`VoteHandoff.TwoSeats.{handoffIff,continueVotesCorrect}`、`VerdictWasmModule.verifiedVerdictWasm_zero_imports`、`CostlyGenerativity.BudgetedOptions.{jointBudgetFeasibleIff,envRestrictionBreaksKeepsAndTransfer}`、`CostlyGenerativity.ChannelDominance.{zeroErrorDominanceEquiv,regimesExhaustiveFin}`、`CostlyGenerativity.CostlyPluralism.{universalSustainabilityIff,pluralismIsOughtBoundary}`。
- **`wen/spec/bridges_ledger.json`（30 条已核验桥，11 个 Core 文件）+ `wen/bridges/**/*.lean`（50 文件、30 个导入 `Dao.*` 模块、198 个 `Dao.*` token）**：
  - 30 条桥目标覆盖：`Boundaries`、`FiniteLog`、`Fixpoint`、`JointKernel`、`Observation`、`Openness`、`Unfolding`、`Unit`、`CausalCompression`、`HorizonAtlas`、`OrderAndCycles`（外加 20 个 `1_data_bridges` 定义）。
  - `bridges_ledger.json` 之外被 `wen/bridges/` 导入的模块：`Alignment.Theory.{BrakeReview,CompatCore,MultiSeasonRegen,TimelyObservation}`、`Core.Communication.{AdaptiveSerialSync,LocalDependence,OperatorGenesis,SerialStream}`、`Core.Dissipation.{Deadlines,OrderedScale,ReservePool,StorageEscape}`、`Core.Structure.{SelfReferenceBoundary,SurgicalIntervention,TransformDynamicsBridge,UnifiedDynamicsBus}`、`Core.WenSemantics.{GradableScaleDrift,XingDependentMeta,XingUnifiedMeta}`。扫描到的关键 token 包括：`UnifiedDynamicsBus.{MonoidAction,MonoidReach,monoidReachRefl,monoidReachTrans}`、`SurgicalIntervention.{GlobalActionQuotient,PassiveClosed,globalActionQuotientIffFiberConsistent,noExtraneousRootsIffInjective,passiveClosedIffFiberFunctional}`、`TransformDynamicsBridge.{GuardInvariant,StepEquivariant,viabilityKernelInvariant}`、`GroupFactorization.CarrierGroupSys`、`OrderAndCycles.{NestedProfiles,SafeOrder,TotalPreorder,totalRefutesCrossedRelations,totalSafeIffNested}`。
- **`empirical/mirror/nanoda-receipts-v1/mir_rri2_head_receipts.json`（10 个模块、7 个声明 SHA 摘要）**：`CoupledWeb.ziComposeEmergesMacroZi`、`Continuation.extensionIff`、`JointKernel`、`GatedRuntime`、`TR2SplitBridge`、`Blackwell.dominatesIff`、`ProbeControl`、`Boundaries.soundPrefixMonitorPassesBad`、`Observation.{agreeRefutesClosedCert,leastOfRoom}`、`CoAlignment.constitutionalBrakePreservation`。

---

## 4. `Dao.Test.Axioms` 策略与 `nanoda_bin` 调用方式

- **`formal/Dao/Test/Axioms.lean` 规则**：
  - 对全部 `zeroAxiomPrefixes` 强制严格 `#[]` 零公理（仅 `Init`；零 `.injEq` `propext` 泄漏）：`Dao.Core`（排除精确模块 `Dao.Core.Meta`）、`Dao.Learning.Discrete`、`Dao.Alignment.{Theory,Governance,Runtime,Evidence}`，以及隔离区 `Dao.Alignment.OssCommitSplitBridge`。
  - `formal/scripts/check_architecture.py` 强制三方机械一致：`formal/layers.toml`、`formal/core-isolated/lakefile.toml`、`Dao.Test.Axioms.policy`。
  - 上界 `[[declaration_contracts]]`：`axioms ⊆ max_axioms ∧ ¬ sorryAx`。
  - 标签检查：`@[pillar]`（P1–P4 均非空，同时含 `obstruction` 与 `construction`）、`@[refines]`（目标存在、无自环、无环、经 `valueDependsOn` 核验**严格证明项依赖**）、`@[analogous_to]`（目标存在、无自环、不要求证明项依赖）。
- **本机已核验存在的工具路径**：
  - `nanoda_bin`：`/Users/ren/.local/bin/nanoda_bin`
  - `lean4export`：`/Users/ren/.local/bin/lean4export`
  - `lake`：`/Users/ren/.elan/bin/lake`
  - （注：旧回退路径 `/tmp/l10-checker-probe/nanoda_lib/target/release/nanoda_bin` 不存在；`mirror/second_checker.py` 经 `PATH` 或 `OPEN_MIRROR_NANODA_BIN` / `OPEN_MIRROR_LEAN4EXPORT_BIN` / `OPEN_MIRROR_LAKE_BIN` 解析。）
- **当前工作树 `nanoda_bin` 回执校验命令**（源自 `mirror/README.md:279-300` 与 `mirror/second_checker.py:745-980`；须先执行 `(cd formal && ./lakew build <Module>)`，传入**实际拥有**目标声明的模块与零公理声明列表）：

```bash
python3 -B -c '
from pathlib import Path
from tempfile import mkdtemp
from mirror.second_checker import run_second_checker, verify_second_checker_receipt
root = Path.cwd()
mod, target = "Dao.Core.Kernel.ResponseDiagnosis", "Dao.Core.Kernel.FiniteResponse.oneReplyIff"
proof = Path(mkdtemp()) / "proof.ndjson"
receipt = run_second_checker(mod, [target], repo_root=root, require_current_tree=True, save_export=proof, num_threads=1)
res = verify_second_checker_receipt(receipt, repo_root=root, expected_target=target, ndjson_path=proof, require_current_tree=True, require_zero_axioms=True)
print(res.valid, res.note, proof)
'
```

> 注：`mirror/README.md:290` 示例将 `Dao.Core.Kernel.ResponseDiagnosis` 与 `Dao.Core.Kernel.FiniteResponse.oneReplyIff` 配对，而 `second_checker.py:858-863` 会校验声明在 `<Module>` 中的归属，因此 Stage 4 执行时须传入实际**拥有**各目标声明的模块名。底层会调用 `lean4export <mod> -- <decls...>`（带 `export_env`）并运行 `nanoda_bin <cfg.json>`（`unpermitted_axiom_hard_error: true`、`nat_extension: true`、`string_extension: true`、`permitted_axioms: []`）。另：`python3 -B -m mirror.verify_seed --with-nanoda` 会触发可选的 `nanoda_second_checker` 检查。

---

## 未核验项（审计当下）

- 本次审计本身未运行 Lean 构建或测试，也未实际执行 `nanoda_bin`；
- 未逐行比对 `Dao.Core.Kernel.BeliefFilter.FiberLift` 与 `Dao.Core.Kernel.JointKernel.FiberLift` 的签名等价性（仅标注了同名与定义位置）。
