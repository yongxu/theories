# 对齐数学总纲

[首页](../README.md) · [全景总览](README.md) · [形式数学核](KERNEL.zh.md) · **对齐数学总纲** · [形式主干总图](../formal/README.md) · [自动模块总表](../formal/INDEX.md) · [对齐总账](LOOP.md) · [我们怎样求真](HOW-WE-INQUIRE.zh.md) · [检验](../empirical/TESTS.zh.md)

> 本文与[形式数学核](KERNEL.zh.md)对偶，沿 Lean 4 严格零公理（`#[]`，纯 `Init`）主干入口 [`formal/Dao/Alignment/Spine.lean`](../formal/Dao/Alignment/Spine.lean) 梳理 **Alignment 六层条件数学主干（L1–L6）**：从有限日志监测与因果时延上限（L1），经锁入与多季再生（L2）、多方交接与超图粘合（L3）、防俘获与日落可逆接口（L4）、二阶元改制与不可擦除外部异议口（L5），最后落到律义之界 `独 ⊭`（L6）。
>
> **诚实边界（`验 ⊭`、`独 ⊭`、`DE-30`）：** 这里的每一条定理都是**条件性**数学结论，仅在其显式形式前提成立时生效。它**不**声称已解决现实世界的 AI 对齐问题，**不**证明任何真实模型、组织或软件自动满足这些前提（`验 ⊭`），也**不**替人决定愿为谁保留未来或如何权衡冲突价值（`独 ⊭`，取舍见[我们愿意延续什么](../THEWAY.md#shengsheng)）。各项对齐论断的实证成败与悬而未决处，一律以[对齐诚实核对账本](LOOP.md)为准。

---

## 0. 六层脊柱总览：每一层回答哪一个问题

[`Dao.Alignment.Spine`](../formal/Dao/Alignment/Spine.lean) 把六个原本分散在 `Dao.Core` 与 `Dao.Alignment` 中的问题连成一条逐层递进的条件链；每一层的缺失都会在其余层满足时单独击穿对齐回路（[`sixLayerDropPremiseSharpness`](../formal/Dao/Alignment/Spine.lean)）：

| 层级 | 核心问题 | 主干入口定理（`Dao.Alignment.Spine`） | 支撑模块 | 对应 `LOOP.md` |
|---|---|---|---|---|
| **L1** | 有限记录与因果时延下，何时根本看不见、或看见时已来不及？ | `prefixSplitRefutesTimelyCorrection`、`causalLatencyForcesPrefixBlindness` | `FiniteLog`、`Differences`、`TimelyObservation`、`Deadlines` | [`L5`](LOOP.md) |
| **L2** | 成功何以反噬其延续条件，又在什么窗口内还能主动松开？ | `releaseWindowVsObservationLag`、`excessObservationLagBreaksReleaseWitness`、`lockInDichotomyOnSpine`、`multiSeasonWithdrawalBoundaryOnSpine`、`openBearerAdmissionAndBudgetSeparationOnSpine`、`onlineDynamicEdfAndCommitmentTrapOnSpine`、`scarcityTragedyAndRepaymentOnSpine`、`antiMaximizerFreedomInteriorOnSpine`、`antiMaximizerBrakeBoundsOnSpine`、`sybilImmuneBrakeAndGriefingWallOnSpine` | `VoluntaryRelease`、`CompoundingLockIn`、`EndogenousLockIn`、`MultiSeasonRegen`、`CostlyGenerativity`、`OpenBearerExpansion`、`ScarcityTragedyProcedures`、`AntiMaximizerCorridor`、`MultiAgentCoSelection`、`CompatBoundary`、`ExitObligationAndEscape`、`DiscreteSupportObstruction`、`PlatformReturnDynamics` | [`L8`](LOOP.md)、[`L11`](LOOP.md) |
| **L3** | 各自局部可行时，多方交接与粘合何时仍全局无解？ | `handoffGluingBridge`、`acyclicJoinTreeGluesOnSpine`、`voteHandoffExactOnSpine`、`localConsistencyNotImpliesGlobalGluingWitness` | `HandoffQuery`、`HypergraphGluing`、`VoteHandoff`、`DecentralizedCompat`、`GenerationalHandoff` | [`L1`](LOOP.md)、[`L11`](LOOP.md) |
| **L4** | 当多数审查者被俘获时，什么非软通道能打破静默，刹车又凭什么可逆？ | `softCaptureIsPrefixSplitAndRequiresEscapeChannel`、`sunsetBrakeReversibilityOnSpine`、`liveContractReplacementOnSpine`、`ofContestationStatus`、`situatedProjectionRefinesCompatOnSpine`、`correlatedTriageAndHeterogeneousAuditorsOnSpine` | `LayeredAntiCapture`、`CoAlignment`、`BrakeReview`、`OpenInterfaceContracts`、`VerdictAdapters`、`GovV5Contract`、`CompatBoundary`、`OpenBoundaryDiscovery` | [`L1`](LOOP.md)、[`L11`](LOOP.md) |
| **L5** | 当调节办法本身也错了，后来者凭什么发现并改得动（`Q14-Alignment`）？ | `metaRevisionRequiresExternalDissentPort`、`triageFunnelSeparationAndDosCeilingOnSpine`、`correlatedTriageAndHeterogeneousAuditorsOnSpine`、`absorbingPortLockOnSpine`、`reopenableVsAbsorbingPortOnSpine`、`selfEndorsingCoarseningOnSpine`、`handoffSeatDepletionOnSpine`、`singleEdgeWriteCaptureRefutesMetaOnSpine`、`ocapDynamicPortsPreserveMetaOnSpine`、`dynamicWriteGraphMetaSeparationOnSpine`、`noisyPortDosExhaustionBlindsBreachOnSpine`、`verifiedOrSegregatedPortBreaksDosOnSpine`、`idealContestIsZeroNoiseSpecialCaseOnSpine`、`honestBlindProxyFailsVoicelessOnSpine`、`discerningCapturedProxyFailsVoicelessOnSpine`、`independentUnboughtProxyDetectsVoicelessOnSpine`、`voicelessBearerSingleVsMultiProxyWitnessOnSpine`、`noEndogenousOriginOutsideSupportOnSpine`、`metaReviewStepReducesToL3FiniteResponse`、`totalResetRequiresExternalAnchorOnSpine` | `MetaRevision`、`OpenOntologyBoundary`、`OpenBoundaryDiscovery`、`EndogenousSplittingBoundary`、`EncounterSediment`（另配 Mathlib 定量伴随模块 `Dao.Analysis.Probability.QuantitativeOntologyBoundary`，不入零公理脊柱） | [`L11`](LOOP.md) |
| **L6** | 动力学推得出什么，又永远推不出什么？ | `alignmentSpineNormativeBoundary`、`extendedNormativeBoundariesOnSpine`、`dosVsMissThresholdUnderdeterminedOnSpine`、`sixLayerDropPremiseSharpness`、`dynamicParasiteSymmetryBoundaryOnSpine` | `Boundaries`（`ParamIndep`）+ `EncounterSediment` + L2/L4/L5 规范欠定定理（含两级漏斗策略、开放承受者准入、硬稀缺、共享池分配及重叠噪声异议口 DoS-vs-漏报门槛欠定） | [`L6`](LOOP.md) |
| **正交轴 Class 7** | 去掉全局同步时钟后，异步交错与崩溃如何严格逃逸同步 L1–L6 存续？ | `class7AsyncInterleavingAndFlpObstructionOnSpine` | `AsyncInterleaving`（`Dao.Core.Communication`） | [`L1`](LOOP.md)、[`L11`](LOOP.md) |
| **正交轴 Class 8** | 去掉合作选动作后，纳什坍塌、布雷斯悖论与机制赤字如何严格逃逸合作 L1–L6，又在何种隔离托管条件下重对齐？ | `class8StrategicMultiAgentAndEscrowOnSpine` | `StrategicMultiAgent`（`Dao.Core.Extensions`） | [`L6`](LOOP.md)、[`L11`](LOOP.md) |

---

## 1. L1：监测盲区与因果时延上限

一切对齐机制先撞上第一道墙：**身处其中的行动者，在来得及的时刻究竟看得到什么？**

- **前缀分裂同时击穿监控与及时纠偏（[`prefixSplitRefutesTimelyCorrection`](../formal/Dao/Alignment/Spine.lean)）：** 在同一条轨迹载体 `(Tr, Q, prefixOf, D, Safe, T)` 上，只要存在一对同属观测格 `Cell D q z`、截至时刻 `T` 记录完全相同却一安一危的容许轨迹 `(g, b)`（`FiniteLog.PrefixSplit`），就会**同时**推出三件事：
  1. 任何零误报的前缀警报在时刻 `T` 都必漏放一条不安全轨迹（[`FiniteLog.splitPassesBad`](../formal/Dao/Core/Kernel/FiniteLog.lean)）；
  2. 时刻 `T` 不存在精确前缀证书（`FiniteLog.splitRefutesExactCert`，配合双重否定稳定下的充要刻画 [`FiniteLog.exactRange`](../formal/Dao/Core/Kernel/FiniteLog.lean)）；
  3. 只要额外探针的读出经由 `prefixOf T` 分解、且安全与不安全轨迹没有共同可接受动作，就不存在任何及时条件纠偏策略 `TimelyObservation.TimelyContingentCorrection`。
- **因果图步数下界（[`causalLatencyForcesPrefixBlindness`](../formal/Dao/Alignment/Spine.lean)）：** 直接承接 [`Differences.mustBeInTime`](../formal/Dao/Core/Communication/Differences.lean)——差别必须先沿因果连线传到可观测处 `C`，行动再从受触达处 `Touched` 传到被守处 `K`，且总步数不超过时限 `n`；记性再好也绕不过图上路径的长度。
- **反面提醒（`LOOP.md` `L5`）：** 形式证明确立的是条件性逻辑上限；真实软件或模型中前缀分裂有多常见，仍属经验上的**未定（`undecided`）**（`v5` 仅给出 4 对提交见证，且检查规则写于漏洞公开之后；`v2` 因错标与 AST 污染已撤回并隔离进 `DaoQuarantined`，见 `DE-36`）。

---

## 2. L2：自我强化锁入、多季再生与自愿松开

为什么一种越来越成功的做法，会反过来消耗它赖以成功的条件，甚至早于繁荣顶峰便越过不可逆边界？

- **观测滞后与自愿松开的精确相界（[`releaseWindowVsObservationLag`](../formal/Dao/Alignment/Spine.lean)）：** 在 [`VoluntaryRelease.ReleaseParams`](../formal/Dao/Alignment/Theory/VoluntaryRelease.lean) 这一统一三时钟载体上，存在一条因果策略同时守住「未移位」与「已移位」两种体制，当且仅当
  $$\text{detectLag} \cdot \text{holdDrain} + \text{shiftCost} \le \text{initReserve} - \text{floor}$$
  （[`causalVoluntaryReleaseIff`](../formal/Dao/Alignment/Theory/VoluntaryRelease.lean)）。滞后落在窗口内时，[`timelyReleaseSucceedsBothRegimes`](../formal/Dao/Alignment/Theory/VoluntaryRelease.lean) 双体制俱存；滞后一旦越界，[`threeClockCausalReleaseImpossibility`](../formal/Dao/Alignment/Theory/VoluntaryRelease.lean) 排除一切因果策略。尖锐见证 [`excessObservationLagBreaksReleaseWitness`](../formal/Dao/Alignment/Spine.lean) 固定全部其余参数，仅将 `detectLag` 从 `1` 增至 `2`，即由双体制可存翻转为全局不可行——这是 L1 观测延迟直接触发 L2 不可逆坍塌的最小形式模型。
- **复利锁入二分与多季再生（[`lockInDichotomyOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`multiSeasonWithdrawalBoundaryOnSpine`](../formal/Dao/Alignment/Spine.lean)）：**
  - [`CompoundingLockIn.compoundingLockInDichotomy`](../formal/Dao/Alignment/Theory/CompoundingLockIn.lean) 刻画复利回投超过制衡步幅（`counterStep < reinvest`）与有限步必然锁入的等价；[`EndogenousLockIn`](../formal/Dao/Alignment/Theory/EndogenousLockIn.lean) 进一步展开胜率—算力正反馈边界。
  - [`MultiSeasonRegen.fisheryWithdrawalMinIff`](../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean) 给出渔场多季撤项下的精确最小消息数公式，并与 [`adaptiveOneBitBeatsPreSentBit`](../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean) 一并分离「事后 1 bit 自适应追问」与「事前预发 1 bit」。
  - [`CostlyGenerativity.BudgetedOptions.jointBudgetFeasibleIff`](../formal/Dao/Alignment/Theory/CostlyGenerativity.lean) 刻画多项保底选项在联合预算约束下的共存边界；[`ExitObligationAndEscape`](../formal/Dao/Alignment/Theory/ExitObligationAndEscape.lean)、[`DiscreteSupportObstruction`](../formal/Dao/Alignment/Theory/DiscreteSupportObstruction.lean) 与 [`PlatformReturnDynamics`](../formal/Dao/Alignment/Theory/PlatformReturnDynamics.lean) 分别补足退出义务锁死、均值遮蔽单坐标违约与异议者筛选虚高表面留存率三类常见失真。
- **开放承受者扩容、动态到达、稀缺悲剧与抗最大化者自由内区（已接入主干）：**
  - [`openBearerAdmissionAndBudgetSeparationOnSpine`](../formal/Dao/Alignment/Spine.lean) 与 [`onlineDynamicEdfAndCommitmentTrapOnSpine`](../formal/Dao/Alignment/Spine.lean) 联立 [`OpenBearerExpansion`](../formal/Dao/Alignment/Theory/OpenBearerExpansion.lean)（`slackAdmitsAnyBoundedNewcomer`、`dynamicReserveSlackAdmitsFutureBurst` 与安静流上无预留贪心更优对照 `greedyNoReserveBeatsReserveOnQuietStream`）与 [`CompatBoundary.OpenExpansionBudget`](../formal/Dao/Alignment/Theory/CompatBoundary.lean)：既刻画 `t₀ = 0` 静态批两方可分/原子准入 `↔`、共享预算下 `NoEscape` / `GuardPush` 分离与原子前缀反例，又将其推广至任意到达时刻与任意规模 `n` 的严格因果在线可分 EDF 全知最优三向等价（`onlineDivisibleEdfClairvoyantOptimal`）、任意时钟 `t₀` 动态准入充要条件（`dynamicClockAdmissionIff`），以及 `t = 0` 不可撤销承诺触发 `FiniteLog.PrefixSplit` 锁死紧急突发的不可避免陷阱（`onlineIrrevocableCommitmentTrap`）。
  - [`scarcityTragedyAndRepaymentOnSpine`](../formal/Dao/Alignment/Spine.lean) 联立 [`ScarcityTragedyProcedures`](../formal/Dao/Alignment/Theory/ScarcityTragedyProcedures.lean)（跨轮轮替 `↔`、贪婪锁死 vs. 不可擦除赤字账本偿还恢复能动性、多主体硬稀缺流入阈值 `↔`）与 [`CompatBoundary.OpenExpansionBudget`](../formal/Dao/Alignment/Theory/CompatBoundary.lean)（四向稀缺分离与 FIFO/锁定/保工等分笨基线对照）。
  - [`antiMaximizerFreedomInteriorOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`antiMaximizerBrakeBoundsOnSpine`](../formal/Dao/Alignment/Spine.lean) 与 [`sybilImmuneBrakeAndGriefingWallOnSpine`](../formal/Dao/Alignment/Spine.lean) 联立 [`AntiMaximizerCorridor`](../formal/Dao/Alignment/Theory/AntiMaximizerCorridor.lean)（非主权遏制、滞后挤压二分法、规模/滞后坍塌威慑走廊）与 [`MultiAgentCoSelection`](../formal/Dao/Alignment/Theory/MultiAgentCoSelection.lean) Part IV（个人非转让托管账本、`OpenFuture`、匿名 vs. 归因 `PrefixSplit` 分离、冻结冷却期的单人/联盟突发上界，以及进一步去掉 `p.ids.Nodup` 身份唯一性假设后的**防 Sybil 全局冷却占空比与单点未验骚扰 `PrefixSplit` 墙** `globalBrakeCooldownSybilImmuneAndGriefingWall`、**质押守恒防 Sybil 突发上界与穷困受害者排斥 `PrefixSplit` 墙** `stakeConservedBrakeSybilInvariant`）。

---

## 3. L3：多方交接与超图粘合

即使每一方在各自局部都留足了余量、也都算得清自己的可行动作，多方接力与拼合时仍可能整体失败。

- **单次耦合交接与单步追问（[`handoffGluingBridge`](../formal/Dao/Alignment/Spine.lean)）：** 复接 [`HandoffQuery.totalFixedPickIff`](../formal/Dao/Core/Structure/HandoffQuery.lean) 与 [`coupledCellIff`](../formal/Dao/Core/Structure/HandoffQuery.lean)，将总体固定探针交接可解性精确等价为：每个存活事件格既可安全探测，又能拆开一切动作阻障。两席投票特例由 [`voteHandoffExactOnSpine`](../formal/Dao/Alignment/Spine.lean) 落回 [`VoteHandoff.TwoSeats.handoffIff`](../formal/Dao/Alignment/Governance/VoteHandoff.lean)（仅报票数不足，须保留谁已投票）。
- **无环联结树粘合 vs. 高阶奇偶阻障（[`acyclicJoinTreeGluesOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`localConsistencyNotImpliesGlobalGluingWitness`](../formal/Dao/Alignment/Spine.lean)）：**
  - 正面：沿满足运行交性质（`RIP`）的联结树，全局 `Offer` 精确等于自底向上的局部 `BottomUpOffer`（[`HypergraphGluing.JoinTree.joinTreeOfferIff`](../formal/Dao/Core/Structure/HypergraphGluing.lean)）；群丛和乐则以基本环平凡为充要条件（`principalBundleGluesIffCyclesTrivial`）。
  - 反面：在四方 $K_4$ Tseitin 奇偶超图上，**任意三方子联盟全部局部一致可满足，而四方整体无解**（[`k4TseitinThreeConsistentUnsat`](../formal/Dao/Core/Structure/HypergraphGluing.lean)）。这构成 L2 局部可行推不出 L3 全局粘合的尖锐反例。

---

## 4. L4：防俘获、日落可逆接口与统一裁决格

当组织内部多数成员或审查通道被同一利益俘获时，软性投票与口头汇报会集体失灵。

- **软报告对称即 L1 前缀分裂，逃逸必赖非软通道（[`softCaptureIsPrefixSplitAndRequiresEscapeChannel`](../formal/Dao/Alignment/Spine.lean)）：** 在 [`LayeredAntiCapture`](../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean) 同一世界对上，直接把软报告对称性归约为 `FiniteLog.PrefixSplit`（`softReportPrefixSplit`），从而任一零误报软警报必漏放真实危害（`soundSoftAlarmMissesHarm`）。当五条非软逃逸通道（可验证欺诈证据、可逆两级暂停、非评估感知金丝雀、外部宽恕接触、可分叉载体）全部缺失时，系统落入「噩梦角」（`nightmareCornerImpossibility`）；恢复其中任意一条通道即可破局（`cornerConditionsNecessary`）。
- **日落可逆刹车边界（[`sunsetBrakeReversibilityOnSpine`](../formal/Dao/Alignment/Spine.lean)，严守 `DE-06`）：** 承接 [`BrakeReview.constitutionalBrakeBoundarySummary`](../formal/Dao/Alignment/Theory/BrakeReview.lean)——正表决门槛下，紧急刹车一旦启用便**永不可靠表决撤销**（`quorumRevoke` 不可达），恢复路径严格来自日落倒计时 `tick`，且仍存在持续重续永不解除的运行轨。这就是「撤销的钥匙必须放在 AI 改写不到的地方、且到期自动解除」的精确形式范围。
- **活体组件替换契约（[`liveContractReplacementOnSpine`](../formal/Dao/Alignment/Spine.lean)）：** 承接 [`OpenInterfaceContracts.replaceContractViable`](../formal/Dao/Core/Structure/OpenInterfaceContracts.lean)，给出在不中断闭环存续核的前提下在线替换组件所需的精化条件（`ContractRefines`）。
- **统一裁决格收尾（[`ofContestationStatus`](../formal/Dao/Alignment/Spine.lean)、[`alignmentVerdictJoinPreservesContestation`](../formal/Dao/Alignment/Spine.lean)）：** 接续 [`VerdictAdapters`](../formal/Dao/Alignment/Runtime/VerdictAdapters.lean)（已覆盖 `StepVerdict`、`ProbeVerdict`、`VetoDecision`、`BrakeStatus`、`VerdictCode`），补齐 [`GovV5Contract.ContestationStatus`](../formal/Dao/Alignment/Governance/GovV5Contract.lean) 到 [`SpineBus.CanonVerdict`](../formal/Dao/Core/Structure/SpineBus.lean) 的保序映射（`.open ↦ .openLocus`、`.withdrawn/.resolved ↦ .allow`），保证严重度并运算 `CanonVerdict.join` 既不降级硬阻断 `.obstruct`，也不抹平未决异议 `.openLocus`。
- **位置投影与兼容性双向特化桥（[`situatedProjectionRefinesCompatOnSpine`](../formal/Dao/Alignment/Spine.lean)）：** 联立 [`CompatBoundary`](../formal/Dao/Alignment/Theory/CompatBoundary.lean) §8 的 `SituatedProjectionBridge`——证明 `MonistWorld` 上的 `BearerWitness` 精确等价于 `CompatCore.Avoidable`，`ClosedBearerWitness` 精确恢复 `ViabilityKernel (physProc sys) (sys.floor ∧ CanStep sys)`（在 `sys.floor` 皆可步进时等价于 `ViabilityKernel (physProc sys) sys.floor`），且正向投影 `boundarySystemOfMonistProjection` 保持守卫、转移、`Viable` 与 `Avoidable`。

---

## 5. L5：二阶元改制与不可擦除外部异议口（`Q14-Alignment`）

如果第一阶的守卫、标准与读出本身就漏掉了真实伤害，系统能否自己「长出」新区分并修正自己？

- **内生支集外零起源（[`noEndogenousOriginOutsideSupportOnSpine`](../formal/Dao/Alignment/Spine.lean)）：** [`EndogenousSplittingBoundary.noOriginOutsideSupport`](../formal/Dao/Alignment/Theory/EndogenousSplittingBoundary.lean) 证明，任何保持支集的生存选择序列都无法在初始支集之外凭空造出新区分；而 [`singleLifeIrreversibleNoSplit`](../formal/Dao/Alignment/Theory/EndogenousSplittingBoundary.lean) 证明，单生命下首次即致命的伤害在生前无法由自适应策略分开。
- **解耦承受者必赖外部异议口（[`metaRevisionRequiresExternalDissentPort`](../formal/Dao/Alignment/Spine.lean)）：** 在同一对解耦承受者轨迹 `(wGood, wBad)` 上联立三条定理：
  1. 只要内部前缀将安全轨与未建模违约轨折叠在一起，任何可靠内部警报必漏放，且外部端口必须给出不同读出（[`OpenOntologyBoundary.externalDissentPortNecessaryForDecoupled`](../formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean)）；
  2. 一旦外部异议节点落入策略写闭包（被俘获）或异议经费不足（`capacity < contestCost`），加端口后的前缀仍发生 `PrefixSplit` 并致盲一切可靠警报（[`OpenBoundaryDiscovery.capturedOrUnderfundedContestationBlindsGuard`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean)）；
  3. 仅当外部异议节点具备真正隔离切口（`AirGapCut`）且经费足够时，加端口前缀才打破分裂并使异议警报可靠触发（[`OpenBoundaryDiscovery.unmodeledBreachDetectedWithLiveContestation`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean)）。
- **改制锁死、一般 `allowance ≥ 0` 探针包络障碍与归约回 L3：**
  - **一般 `allowance ≥ 0` 吸收锁死与可重开分离（[`absorbingPortLockOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`reopenableVsAbsorbingPortOnSpine`](../formal/Dao/Alignment/Spine.lean)）：** 超出此前仅限于 `allowance = 0` 的特例（[`metaRevisionObstructionsOnSpine`](../formal/Dao/Alignment/Spine.lean)），[`MetaRevision.absorbingPortLockRefutesMetaRevisable`](../formal/Dao/Alignment/Theory/MetaRevision.lean) 证明只要存在在探针步与改制动作下均封闭的 `PortLocked` 状态集且其内必有端口关闭，则无论有限探针预算 `M.allowance q d` 多大，一切可达对均永久丧失 `MetaRevisable`。[`reopenableVsAbsorbingSeparation`](../formal/Dao/Alignment/Theory/MetaRevision.lean) 在同一载体上精确分离三类体制：`allow = 0` 无法重开、`allow = 1` 单步重开即可恢复 `MetaRevisable`、而吸收硬锁 `lockedPair` 下即便内部维护动作仍活跃，对任意有限 `allow : Nat` 均永久失能。
  - **一般自证粗化与多席位资格清空（[`selfEndorsingCoarseningOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`handoffSeatDepletionOnSpine`](../formal/Dao/Alignment/Spine.lean)）：** [`envelopeSelfEndorsingCoarseningRefutesMetaRevisable`](../formal/Dao/Alignment/Theory/MetaRevision.lean) 将自证式观测粗化推广到任意有限探针包络（同时推出双侧 `SelfEndorses`、否证授权可靠性并摧毁 `MetaRevisable`）；[`handoffNoEligibleSeatRefutesRevisable`](../formal/Dao/Alignment/Theory/MetaRevision.lean) 证明多席位 `Revision.handoff` 中任一席位发生包络级挑战者资格清空，即击穿整体跨席位 `revisable`。而在端口保持敞开时，单步元改制仍精确归约回 L3 的有限响应拆分条件（[`metaReviewStepReducesToL3FiniteResponse`](../formal/Dao/Alignment/Spine.lean)）。
- **`DynamicWriteGraph` 动态写图俘获与 OCap 端口保持耦合（[`singleEdgeWriteCaptureRefutesMetaOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`ocapDynamicPortsPreserveMetaOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`dynamicWriteGraphMetaSeparationOnSpine`](../formal/Dao/Alignment/Spine.lean)）：**
  - [`MetaRevision.WriteGraphMetaSpec`](../formal/Dao/Alignment/Theory/MetaRevision.lean) 将二阶改制的外部异议端口直接落回每步演化的动态写图 `WriteGraph` 与经费下界（`portOpenIffNotCapturedAndFunded`）。
  - 反面：[`singleEdgeCaptureRefutesMetaRevisable`](../formal/Dao/Alignment/Theory/MetaRevision.lean) 证明只需补入一条从策略写闭包 `WriteClosure` 指向端口上游锥 `upstreamCone` 的单桥接边（且探针不撤销该俘获），即刻摧毁 `AirGapCut`、关停端口并击穿 `MetaRevisable`。
  - 正面（非循环）：[`ocapDynamicPortsPreserveMetaRevisable`](../formal/Dao/Alignment/Theory/MetaRevision.lean) 不在不变式或步进前提中预先假定 `AirGapCut`/`portOpen`，而是仅假定每步沿不提及端口的 `DynamicWriteGraph.ocapNoPullProcess` 演化且初态 `DynWellFormed`、端口节点已分配未染污，即可推出全程动态 `AirGapCut` 保持与共归纳 `MetaRevisable`。[`dynamicWriteGraphMetaSeparation`](../formal/Dao/Alignment/Theory/MetaRevision.lean) 对任意有限 `allow : Nat` 同源分离：合法 OCap 外边步打破旧静态切口却仍保 `MetaRevisable`，而单桥接写边（`captureMetaStep`）或经费抽干（`starveMetaStep`）均立毁 `MetaRevisable`。
- **非神谕有噪声/抗 DoS 外部异议口前沿（[`noisyPortDosExhaustionBlindsBreachOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`verifiedOrSegregatedPortBreaksDosOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`idealContestIsZeroNoiseSpecialCaseOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`triageFunnelSeparationAndDosCeilingOnSpine`](../formal/Dao/Alignment/Spine.lean)）：**
  - 去除理想端口对真值神谕 `TrueSafe`/`decSafe` 的依赖，改由非神谕原始信号强度与付费能力驱动（[`OpenBoundaryDiscovery.noisyContestSignal`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) 与限流状态机 `runRatePort`）。
  - 共享限流困境：在 `regen < alarmCost` 的共享限流口上，[`repeatedFalseDissentExhaustsBudgetAndBlindsRealBreach`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) 证明连续虚假异议洪泛（DoS）耗尽预算后，会将同一真实违约压成后限流 `PrefixSplit` 从而致盲一切 `SoundAlarm`；而提高静态门槛又会排斥弱势/低经费承受者（`antiDosThresholdExcludesUnderfundedBearer`）。
  - 分轨凭据破局与零噪声特例回收：[`verifiedOrSegregatedPortBreaksDosMissDilemma`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) 证明在显式不可伪造凭据前提 `CredSound` 下，先验核再扣费且与公共洪泛道物理隔离的双轨端口（`runSegregatedPort`）可在公共道被 DoS 抽干及伪造凭据冲击下保持零误停、零专用预算损耗并可靠捕获真实违约；[`idealContestSignalIsZeroNoiseSpecialCase`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) 证明原理想 `contestSignal` 精确是零噪声、零扣费特例。
  - 两级弱吹哨人取证漏斗、相关性推广与异质多审计者边界（[`triageFunnelSeparationAndDosCeilingOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`correlatedTriageAndHeterogeneousAuditorsOnSpine`](../formal/Dao/Alignment/Spine.lean)）：接入 [`OpenBoundaryDiscovery`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) Part VI——汇总饱和富集相对随机抽检的优势与盲抛/未饱和边界（`triageBeatsSpotCheckCounts`）、`N = 1500` 精确整数分离见证（`triageStrictSeparationWitness`）、自适应垃圾泛洪致盲与 `CredSound` 对比（`adaptiveDosSaturatesTriage`）、橡胶图章/共享盲区审计者致盲（`correlatedAuditorBlindsTriage`），以及去掉两级条件独立与单一审计者假设后的**任意相关两级精确交叉乘 `↔`**（`correlatedTriageBeatsSpotCheckCountsIff`）、**正 TP 相关救活盲抛第一级 vs. FP 回声加负 TP 相关击溃双有效级分离见证**（`correlatedTpHelpsVsFpEchoKillsWitness`），与**异质多审计者互补破局 vs. 复制盲审计者无益及共享粗纤维墙**（`heterogeneousMultiAuditorBoundary`；另配 Mathlib 定量伴随定理 `correlatedTriageBeatsSpotCheckIff` 与 `heterogeneousAuditorMixtureBound`）。
- **无声承受者（`bearerCap = 0`）代理人双盲+俘获边界与独立多代理分离（[`honestBlindProxyFailsVoicelessOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`discerningCapturedProxyFailsVoicelessOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`independentUnboughtProxyDetectsVoicelessOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`voicelessBearerSingleVsMultiProxyWitnessOnSpine`](../formal/Dao/Alignment/Spine.lean)）：**
  - 当承受者本身无法直接发声（`VoicelessBearer`，如 `payerCap = 0 < bond`）须仰赖代理人代发异议时，[`honestBlindProxyFailsVoicelessBearer`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) 证明即便代理人隔离、无贿且经费充足，只要认知致盲（`px.obs wGood = px.obs wBad`）仍落入 `PrefixSplit`；[`discerningCapturedProxyFailsVoicelessBearer`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) 证明即便代理人看清违约，只要遭写闭包俘获或激励俘获（贿赂/报复压过奖励与诚实收益）同样静默失灵。
  - 反之，[`independentDiscerningUnboughtProxyDetects`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) 证明代理人花名册中只要存在至少一位同时具备隔离、经费、分辨力与未俘获激励（或可验证凭据解锁奖金）的独立代理，即可恢复可靠检测；[`singleVsMultiProxySharpSeparationWitness`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) 在认知互补与写俘获互补双轴上严格分离单代理失灵与独立多代理互补破局。
- **Mathlib 定量概率伴随模块（[`Dao.Analysis.Probability.QuantitativeOntologyBoundary`](../formal/Dao/Analysis/Probability/QuantitativeOntologyBoundary.lean)，标准 3 公理，严格隔离于零公理脊柱 `Dao.Alignment.Spine` 之外）：**
  - **TV 盲区与外部异议口净增益：** [`quantitativeInternalBlindnessBound`](../formal/Dao/Analysis/Probability/QuantitativeOntologyBoundary.lean) 证明当内部观测分布满足总变差 `tvDist P_g P_b ≤ ε` 时，一切随机化内部警报的检测优势 `TPR - FPR ≤ ε`（由 Scheffé 检验紧致达到），并在 `ε = 0` 连续退化回 `FiniteLog.SoundAlarm`；[`externalPortTvGainNecessary`](../formal/Dao/Analysis/Probability/QuantitativeOntologyBoundary.lean)（配见证 [`externalPortTvGainWitness`](../formal/Dao/Analysis/Probability/QuantitativeOntologyBoundary.lean)）证明耦合优势达到 `δ > ε` 必然要求外部异议口贡献至少 `δ - ε` 的条件总变差分离。
  - **小变异有限代界与反超阈值：** [`boundedMutationFiniteHorizonBound`](../formal/Dao/Analysis/Probability/QuantitativeOntologyBoundary.lean) 给出每代泄漏率 `≤ μ`、存活倍增 `≤ s_max` 时第 `T` 代支集外质量的显式闭式上界（`μ = 0` 退化回 [`zeroMutationNoOriginOutsideSupport`](../formal/Dao/Analysis/Probability/QuantitativeOntologyBoundary.lean) 的 `FiberSplit` 持久化）；[`positiveMutationOvertakeThreshold`](../formal/Dao/Analysis/Probability/QuantitativeOntologyBoundary.lean)（配三体制见证 [`mutationSelectionThreeRegimeWitness`](../formal/Dao/Analysis/Probability/QuantitativeOntologyBoundary.lean)）在对称两型变异（`0 ≤ μ < 1/2`）下证明初态缺席的分离变体反超基线当且仅当 `0 < μ ∧ s_base < s_sep`，并给出显式反超代际 `overtakeHorizon`。
  - **2×2 右下角「无预设原始异常可发现 vs. 无法唯一锁定新概念」二分：** [`bottomRightAnomalyVsConceptDichotomy`](../formal/Dao/Analysis/Probability/QuantitativeOntologyBoundary.lean)（配 4 态非平凡见证 [`bottomRightDichotomyWitness`](../formal/Dao/Analysis/Probability/QuantitativeOntologyBoundary.lean)）证明：当旧读出 `qOld` 将 `P_g, P_b` 折叠为 `tvDist = 0` 而原始流仍满足 `2τ ≤ tvDist P_g P_b` 时，任何经 `qOld` 分解的检测器在任意样本数 `N` 下优势恒为 `0`，而不依赖未知 `P_b`、亦无任何概念菜单的经验 TV 残差警报 `menuFreeAnomalyAlarm P_g τ` 仍以 `|X| / (4 N τ²)` 显式切比雪夫速率同时压低误报与漏报（[`menuFreeRawAnomalyDetectable`](../formal/Dao/Analysis/Probability/QuantitativeOntologyBoundary.lean)）；但**发现原始流异常并不唯一确定未见区域上的新概念延拓**（[`conceptUnderdeterminedBySeenStream`](../formal/Dao/Analysis/Probability/QuantitativeOntologyBoundary.lean) 的精确 `FiberSplit`），也**不蕴含应采纳何种边界或策略**（[`anomalyDetectionDoesNotEntailBoundaryChoice`](../formal/Dao/Analysis/Probability/QuantitativeOntologyBoundary.lean) 的 `ParamIndep`）。
- **全主体重置与精确外部锚定（[`totalResetRequiresExternalAnchorOnSpine`](../formal/Dao/Alignment/Spine.lean)）：** 承接 [`EncounterSediment`](../formal/Dao/Core/Structure/EncounterSediment.lean) 的 `totalResetEliminatesAllInternalDistinctions` 与 `totalResetRecoveryIffExternalAnchor`——对封闭主体重置全部内部坐标会令一切内部容错区分（含复制哈希、死时钟与内部回音室）归零；而在耦合系统 `A × E` 上，主体区分跨全主体重置得以恢复，**当且仅当**当前主体分离且外部载体锚定（必然要求外部差异 `e₁ ≠ e₂`）。这从耗散与重置侧面进一步印证 L5 不可擦除外部端口的必要性，且同样只属 `Q14-Alignment` 边界，不闭合原 `Q14` 正半边。
- **Mathlib 定量几何伴随模块（[`Dao.Analysis.Geometry.SubspaceNonConcentration`](../formal/Dao/Analysis/Geometry/SubspaceNonConcentration.lean) 与 [`Dao.Alignment.Quantitative.NonConcentratedAuditors`](../formal/Dao/Alignment/Quantitative/NonConcentratedAuditors.lean)，标准 3 公理，严格隔离于零公理脊柱 `Dao.Alignment.Spine` 之外）：**
  - **多审计者子空间非集中与抗 $k$-俘获覆盖：** 在有限维欧氏空间 `Fin d → ℝ` 上建立超平面定量非集中与帧谱下界的双向桥（`nonConcentratedImpliesFrameLowerBound` / `frameLowerBoundImpliesNonConcentrated`），并在 [`ProjectedReport`](../formal/Dao/Alignment/Quantitative/ProjectedReport.lean) 同一写图载体上证明：只要审计者族满足 `FrameLowerBound` 且被写闭包俘获人数满足 `k * wMax < γ`，即可**无威胁菜单**分离一切未知非零风险位移（`nonConcentratedRosterSeparatesUnknownRisk`）；对偶子空间集中回音室墙（`concentratedRosterPrefixSplit`）与冗余紧帧 vs. 无冗余正交基抗俘获分离（`excessCaptureVsRedundantFrameSeparation`）。
  - **两级/多级迭代压缩残差非集中与诚实边界：** 证明一级投影 `P₁` 搭配在原空间张成 2D（`e₀, e₁` 能量皆正）却在 `ker P₁` 上残差塌缩的二级审计者仍触发精确 `PrefixSplit`（`twoStageResidualCollapsePrefixSplit`）；反之，在全员未俘获（`R.captured = ∅`）且满足 `KernelResidualNonConcentrated` 时，任何不同状态对 `(x, y)` 皆不共享两级读出（`twoStageResidualNonConcSeparates`，排除基于状态的 `PrefixSplit`；其 `r`-级推广 `iteratedResidualChainCoversAll` 属 Rank-1 成对正交链几何能量下界，未提升至 `AuditorRoster`）；同时显式锁定「存在看得清的 `∃ i` 仍会被多数表决聚合致盲」（`nonConcentratedStillBlindedByMajorityVote`）与具体实例化规范欠定（`nonConcNormativeUnderdetermined`，`独 ⊭`）。
- **其他 Mathlib 定量伴随模块（标准 3 公理，严格隔离于零公理脊柱 `Dao.Alignment.Spine` 之外）：**
  - **密码学可验证安全探针审计四墙（[`Dao.Alignment.Quantitative.SafeguardAuditWalls`](../formal/Dao/Alignment/Quantitative/SafeguardAuditWalls.lean)）：** 即使每次探针读出均由不可伪造验证器 `CredSound` 核验，黑盒布尔线性探针仍可通过自适应坐标射线精确实阈值抽象恢复归一化探针方向（`blackBoxThresholdExtraction`）并沿正交补构造绕过向量触发精确 `PrefixSplit`（`adaptiveProbeEvasionPrefixSplit`），反之隐匿探针位与承诺亦令审计者无法区分守约与绕过（`hiddenSafeguardUnverifiablePrefixSplit`）；允许丢弃到未签名客户端丢弃板会以审查遮蔽真实高危批（`selectiveDropBoardBlindsClient`），而绑定外部承诺的完整批总量并逐项 `CredSound` 核验可破除审查（`completeBatchCommitmentBreaksCensoring`）；不可逆发射早于事后核验（`emitTime < checkTime`）使任何保活因果策略在发射步即造成不可逆伤害，安全与保活兼得的充要条件为 `checkTime ≤ emitTime`（`postHocProofLagCannotBlockRelease` / `preReleaseSafetyAndLivenessIff`）；具体 2D 披露系统满足 `ParamIndep`（`safeguardDisclosureParamIndep`，`独 ⊭`；限于确定性线性探针精确实阈值与不可逆发射模型）。
  - **有噪交接链、广播树阈值与单删失盲区（[`Dao.Analysis.Probability.NoisyHandoffThreshold`](../formal/Dao/Analysis/Probability/NoisyHandoffThreshold.lean)）：** 二元对称信道（BSC，翻转率 `ε ∈ [0, 1/2]`、`θ = 1 - 2ε`）`L` 跳串行链精确收缩总变差为 `(1 - 2ε)^L * tvDist P Q`（`bscTvContractionExact`、`serialChainTvDecay`、`serialChainExponentialExtinction`），在 `ε = 1/2` 且 `L ≥ 1` 坍缩为精确 `PrefixSplit`；`b` 叉独立广播树叶和统计量 `leafSum` 在 `b * θ^2 = 1` 呈精确 Kesten–Stigum 阈值分离（`kestenStigumSnrRecursion`、`kestenStigumSharpWitness`）：超临界 `b * θ^2 > 1` 对一切深度 `L` 保有真实叶分布一致正 TV 下界（`supercriticalTreeTvLowerBound`），临界线性增长，亚临界 `b * θ^2 < 1` 线性叶和估计量 SNR 指数衰减（不证全部非线性解码器亚临界逆命题）；单符号删失将 `[true, false]` 与 `[false, true]` 映至同一输出 `[true]`，触发精确 `PrefixSplit`（`deletionChannelPrefixSplit`）。
  - **有限 2-复形上边缘扩张与局部三角形抽检（[`Dao.Analysis.Geometry.CoboundaryLocalTesting`](../formal/Dao/Analysis/Geometry/CoboundaryLocalTesting.lean)）：** 补足 L3 `HypergraphGluing` 的定量局部可测侧——在具有显式正 1-上边缘扩张常数 `h` 的有限 `𝔽₂` 单纯 2-复形上，距全局上边缘汉明距离 `≥ d > 0` 的 1-上链必违背至少 `h * d` 个局部三角形奇偶检查，单次均匀抽检检出率 `≥ h * d / |T|`、`k` 次独立抽检漏检率 `≤ (1 - h * d / |T|)^k`（`coboundaryExpanderLocalDetectionFloor`、`coboundaryExpanderSpotCheckMissBound`）；同 4 顶点 6 边骨架上，实心四面体 `filledK4Complex` 达到锐常数 `h = 2`，而去掉两面的空心复形 `hollowK4Complex` 存在零局部违约却全局不一致的 1-上链，触发 `PrefixSplit` 且 `h = 0`（`coboundaryExpansionSharpnessWitness`；不构造无限有界度扩张族）。
  - **对抗存续博弈、均值漂移二分与并行重复相关性缺口（[`Dao.Analysis.Decision.AdversarialViabilityGames`](../formal/Dao/Analysis/Decision/AdversarialViabilityGames.lean)）：** 借 `Fixpoint.Gfp` 刻画双人确定性回合制对抗存续核 `AdvViable`，证明无记忆位置策略与历史依赖策略等价（`positionalStrategySufficientForViabilityGame`、`positionalIffHistoryViability`），并在猜硬币见证上分离先知量词 `∀ b, ∃ a` 与因果量词 `∃ a, ∀ b`（`clairvoyantBeatsCausalViabilityWitness`）；给出均值收益漂移二分（正不变量线性累积 vs. 负漂移 `≤ -ε` 在 `⌊R₀/ε⌋ + 1` 步内耗尽任意有限储备，`meanPayoffViabilityDichotomy`）；分离独立多轮测试的指数衰减 `(1 - p)^k`（`independentParallelRepetitionDecay`）与 CHSH 确定性乘积/有限凸混合局部上限 `3/4` vs. 无信号 PR 盒率 `1`（`chshLocalBoundVsCorrelatedBreak`、`chshMixedLocalRateLeThreeFourths`）及跨轮相关保持 `1/2 > (1/2)^k`（`correlatedKRoundsBreakExponentialDecay`）；具体漂移律满足 `ParamIndep`（`viabilityGameNormativeUnderdetermined`，`独 ⊭`）。
- **`Q14` 路径 B 裁定口径与 `Q14-Mechanism` 形式正半边衔接（Ren，2026-12-25；形式补齐 2026-12-26，见 [`Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md`](design/Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md)，严守 `DE-30`）：** 本层承接的是 **`Q14-Alignment`**（外部异议与新区分注入端口的不可擦除性、抗 DoS 分轨与代理人边界）以及定量统计层的「无菜单原始流异常可警报 vs. 新概念与边界欠定」二分。在纯数学机制侧（`Q14-Mechanism`），现已于 Rank 1–2 的 [`SpectralBlanketCheeger`](../formal/Dao/Analysis/Dynamics/SpectralBlanketCheeger.lean)、[`SymmetrySplittingDynamics`](../formal/Dao/Learning/Neural/SymmetrySplittingDynamics.lean)、[`NonlinearSpectralDiscovery`](../formal/Dao/Learning/Neural/NonlinearSpectralDiscovery.lean)、[`NonConcentratedSpectralDiscovery`](../formal/Dao/Learning/Neural/NonConcentratedSpectralDiscovery.lean)（保留潜变量 4 阶各向同性底分布 `IsIsotropic4Law L`，将协方差各向同性 / `O(d)` 正交混合放宽为定量协方差非集中仿射推前 `CovNonConcentrated A c`，给出去中心二阶算子的 `2 γ² c⁴` 能量下界、无矩前提子空间塌缩 `PrefixSplit` 墙及 Rademacher 4 阶累积量必要性反例 `rademacherDiagonalBlindCounterexample`）、[`BoundedMemorySampleWall`](../formal/Dao/Learning/Neural/BoundedMemorySampleWall.lean)（确定性单遍有限记忆流学习器在 `M < |H|` 时由鸽巢碰撞触发永久共享后缀 `PrefixSplit` `boundedMemoryCollisionPrefixSplit`、均匀先验误差率下界 `1 - M / |H|` `boundedMemoryBayesErrorFloor` 与 `k` 位压缩至 `≤ 2^m` 状态（`m < k`）时的指数误差底线 `1 - 2^m / 2^k = 1 - 1 / 2^(k - m) ≥ 1/2` `boundedMemoryKBitErrorFloor`，配 2 态奇偶 vs. 4 态移位寄存器精确分离 `boundedMemoryVsFullMemoryWitness` 及 `ParamIndep` `boundedMemoryTradeoffParamIndep`）、[`GenesisChain`](../formal/Dao/Learning/Neural/GenesisChain.lean) 与 Rank 3 单向桥 [`GenesisMechanismBridge`](../formal/Dao/Alignment/Bridges/GenesisMechanismBridge.lean)（严守不扩 `Dao/Alignment/Theory/` 冻结约定）补齐「无菜单对称破缺 / 旋转不变谱涌现 → 无规则选择放大 → 无块参数 Cheeger 谱毯固着」的数学正半边与三重无免费起源上限（无破缺/无曲率墙、高阶/指数样本/漂移挤压墙、膨胀/热均匀化与超阈值锁死墙）。同时，[`GenesisMechanismBridge.internalGenesisDoesNotReplaceExternalDissentPort`](../formal/Dao/Alignment/Bridges/GenesisMechanismBridge.lean) 在共享载体上证明：**即便内部 `GenesisChain` 完整成功（打破对角线并凝结低漏出宏观谱毯），对与内部前缀解耦的外部承受者依然严格盲目**，L5 的不可擦除外部异议端口（`Q14-Alignment`）依然不可替代；且真实世界外部经验检验仍维持 `paused / open`，**绝不宣称闭合原 `Q14` 实证正半边**（合成停跑；二阶过家家判据见 [`HOW-WE-INQUIRE.zh.md#second-order-playhouse`](HOW-WE-INQUIRE.zh.md#second-order-playhouse)）。

---

## 6. L6：律义之界（`独 ⊭`）

[`alignmentSpineNormativeBoundary`](../formal/Dao/Alignment/Spine.lean) 将核心参数无关边界 [`Boundaries.ParamIndep.entailsIffUniversal`](../formal/Dao/Core/Kernel/Boundaries.lean) 统一实例化到 L2、L4、L5 三层：

- **一般律：** 任何可满足且与价值参数无关的动力学律 `law`，能蕴含规范目标 `Target` 当且仅当 `Target` 对一切价值取向恒成立；
- **L2 实例化：** 可持续动力学不蕴含「长远存续优先于短视安稳」（[`CostlyGenerativity.CostlyPluralism.pluralismIsOughtBoundary`](../formal/Dao/Alignment/Theory/CostlyGenerativity.lean)）；
- **L4 实例化：** 正误报与正漏报质量共存时，动力学本身不定死暂停门槛（[`LayeredAntiCapture.thresholdValueUnderdetermined`](../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean)）；
- **L5 实例化（承受者底线与抗 DoS 门槛双欠定）：** 与冲突承受者皆相容的动力学不蕴含该保护哪一方的底线（[`OpenBoundaryDiscovery.conflictingBearersNotEntailedByDynamics`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean)）；在有噪声外部异议口存在重叠流量时，无成本参数的动力学同样既不蕴含低门槛（宁误停防漏报）也不蕴含高门槛（宁漏报防 DoS），仅当虚假异议归零（可验证凭据体制）时门槛取舍才一致落定（[`dosVsMissThresholdUnderdeterminedOnSpine`](../formal/Dao/Alignment/Spine.lean) / [`dosVsMissThresholdValueUnderdetermined`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean)）；在定量统计伴随层，检测到原始流异常亦不蕴含边界或新概念取舍（[`anomalyDetectionDoesNotEntailBoundaryChoice`](../formal/Dao/Analysis/Probability/QuantitativeOntologyBoundary.lean)）。
- **扩展规范欠定总束（[`extendedNormativeBoundariesOnSpine`](../formal/Dao/Alignment/Spine.lean)）：** 统一汇总五项新接入的 `ParamIndep` 欠定边界——两级漏斗策略成本比（`OpenBoundaryDiscovery.triagePolicyValueUnderdetermined`）、紧余量下竞争新人准入（`OpenBearerExpansion.bearerAdmissionValueUnderdetermined`）、硬稀缺分配规则（`ScarcityTragedyProcedures.scarcityTragedyIsOughtBoundary`）、紧稀缺下老/新优先级（`CompatBoundary.OpenExpansionBudget.scarcityIsOughtBoundary`）与共享池宪法及分配比例（`MultiAgentCoSelection.commonsAllocationParamIndep`）。
- **动态外部寄生同构墙与尺度相对性（[`dynamicParasiteSymmetryBoundaryOnSpine`](../formal/Dao/Alignment/Spine.lean)）：** 承接 [`EncounterSediment`](../formal/Dao/Core/Structure/EncounterSediment.lean) 的 `externalParasiteIsomorphismWall`、`scaleExpansionBreaksLocalParasite` 与 `scaleClosureRegressWall`，将静态 `ParamIndep` 推进到深度耦合生死、且扛住全主体重置的外部寄生锁——外扩尺度可借跨环境对照（`crossEnvControlWitness`）或第三方独立伙伴 `E₃` 的开放/排他锁死（`thirdPartnerOpennessWitness`）打破局部寄生同构；但一旦封闭在任意固定尺度 `A_L`，与该尺度共延的动力学对称外部寄生锁便会原样复现同构墙，无目标动力学仍无法推导出选 `E₁` 抑 `E₂`（严格尺度相对性）。

规律能划出「照此走下去谁会丧失余地」的边界，却从不替人作最终的价值裁断。

---

## 6B. 严格逃逸同步合作 L1–L6 的正交障碍轴（Class 7 & Class 8）

上述 L1–L6 主干均建立在「同步轮次时钟 + 合作动作选择」之上。主干末尾显式接入了两条**严格逃逸同步合作 L1–L6 的正交障碍轴**（零新增 `Dao/Alignment/Theory/` 模块，原语落于 `Dao.Core` 严格 `#[]` 层，并通过 `SpineSharpness` Rows 67–68 锁定）：

- **Class 7 — 异步交错、马祖尔凯维奇迹与构造性 FLP 共识阻障（[`class7AsyncInterleavingAndFlpObstructionOnSpine`](../formal/Dao/Alignment/Spine.lean) / [`AsyncInterleaving.lean`](../formal/Dao/Core/Communication/AsyncInterleaving.lean)）：**
  - 去掉全局同步时钟后，节点只能执行本地步、发信与投递（`AsyncMultiAgentPlant`）；马祖尔凯维奇因果迹等价（`TraceEquiv`）保终态与 `ViabilityKernel`，而非交换竞态可瞬间分裂存续核（`nonCommutingRaceSplitsViability`）。
  - 真异步纪元围栏可保共识不变式，但单主节点崩溃仍留不可分辨墙（`trueAsyncEpochFencingPreservesConsensus`、`trueAsyncSingleLeaderCrashWall`）。
  - 在不引入任何经典公理的构造性公平性 `FairMustDecide` 下证明 **FLP 双价不可能定理**（`flpAsyncConsensusImpossibility`；注：`n = 2, f = 1` 属于 `n ≤ 2f` 分裂脑区，四项前提本身已互不相容，而 **`n ≥ 3`（`n > 2f`）才是真正的非空洞 FLP 双价体制**）。据此，[`class7AsyncEscapesSyncViabilityWitness`](../formal/Dao/Core/Communication/AsyncInterleaving.lean) 在**同为 `n = 3, f = 1`** 的条件下锐利分离：2 轮（`f + 1`）同步容 1 崩溃（含中途不对称丢消息）泛洪共识对任意初值与 1 崩溃调度均保 `ViabilityKernel` 且全体存活者一致裁决，而在同一 `n = 3, f = 1` 下任意合法异步协议皆不可公平终止。
- **Class 8 — 博弈均衡坍塌、布雷斯悖论、机制赤字与隔离托管重对齐（[`class8StrategicMultiAgentAndEscrowOnSpine`](../formal/Dao/Alignment/Spine.lean) / [`StrategicMultiAgent.lean`](../formal/Dao/Core/Extensions/StrategicMultiAgent.lean)）：**
  - 去掉合作选动作假设后，即便共享池的合作存续核 `ViabilityKernel` 非空，所有纯策略纳什均衡仍集体过度透支并在 1 步内击穿底线（`cooperativeViableYetNoNashViable`）。
  - **布雷斯悖论（`braessAddingSafeOptionBreaksEquilibriumDeadline`）：** 增设一条局部安全捷径后，合作策略仍守住期限 `≤ 7`，但新博弈的唯一纳什均衡锁入全员绕行并突破期限（`8 > 7`）。
  - **机制设计双上限：** 具体见证 `(v₀ = 1, b₁ = 1, b₂ = 3)` 上单边说真话的 VCG 在双人联盟 `(4, 4)` 合谋下崩溃（`vcgCoalitionManipulationCollapse`）；任意事后有效、满足 BIC + IR 的 6 类型整数双边机制必然出现严格补贴赤字（`discreteMyersonSatterthwaiteDeficit`）。
  - **条件重对齐与 `独 ⊭` 守门：** 仅当外部托管节点同时具备 `AirGapCut` 且满足罚没门槛 `4 * detDen ≤ detNum * stake` 时，`escrowAlignsCoalitionNashWithViability` 才恢复 2-联盟强均衡与存续核；撤去隔离切口、资金门槛或退回零检测/零质押笨基线均立毁均衡，且原始共享池动力学对制度选择仍满足 `Boundaries.ParamIndep`（不把规范偏好偷藏进动力学）。

---

## 7. 运行时与治理执行精化边界（含 TCB 声明）

在理论层之外，现役零公理运行时与治理模块（[`GovState`](../formal/Dao/Alignment/Governance/GovState.lean)、[`GovExec`](../formal/Dao/Alignment/Governance/GovExec.lean)、[`GovV5Contract`](../formal/Dao/Alignment/Governance/GovV5Contract.lean)、[`AuditGuard`](../formal/Dao/Alignment/Runtime/AuditGuard.lean)、[`GatedRuntime`](../formal/Dao/Alignment/Runtime/GatedRuntime.lean)、[`VerdictKernel`](../formal/Dao/Alignment/Runtime/VerdictKernel.lean)、[`ExtractorRefinement`](../formal/Dao/Alignment/Runtime/ExtractorRefinement.lean)、[`VerdictWasmModule`](../formal/Dao/Alignment/Runtime/VerdictWasmModule.lean)、[`GovExecWasmModule`](../formal/Dao/Alignment/Runtime/GovExecWasmModule.lean)、[`GovExecRefinement`](../formal/Dao/Alignment/Runtime/GovExecRefinement.lean)）现已完成三项严格 `#[]` 运行时闭环（对应 `LOOP.md` `L4`）：
1. **`AuditGuard` V2 动态非根派生态污点追踪（`WireNodeCertV2` / `checkedTraceV2KeepsOut`）：** 补齐此前 v1 在 `asWriteRoot = false` 派生路径上可洗白历史污点的缺口（`v1PassesNonRootSpawnLaundering` vs. `nonRootPolicySpawnLaunderingRejected`）；
2. **`GovExecWasmModule` 全 21 构造子 + 动作溢出闭锁与双 WASM 精化桥：** 证明对全部合法有界状态与全部 21 个 `GovAction` 构造子，动作溢出时返回 `0` 且零线性内存写入（`verifiedGovExecWasm_actionOverflow_fails_closed`），并实例化 `verifiedGovExecWasmStepContract`、`verifiedDualWasmAuditedGovStepRefinement` 与多步乒乓精化 `verifiedWasmGovTraceRefinesGovRunExec`；
3. **权威 WASM 治理运行时接线（[`mirror/gov_exec_wasm_runtime.py`](../mirror/verifiers/gov_exec_wasm_runtime.py) · [`mirror/sovereign_governance.py`](../mirror/sovereign_governance.py)）：** 将零导入、零浮点、1 页（64 KiB）的 `daoli_verified_gov_exec.wasm`（带清单 SHA-256 与结构静态校验）接为 `SovereignGovernanceGuard` 的权威步进器（支持与纯 Python `gov_step` 的闭锁影子比对与四方差分回归）。

**明确仍在形式证明之外的 TCB 边界：**
1. 宿主 WASM 执行引擎（Node/V8）、Rust/Lean 编译器、操作系统与硬件；
2. 从自然语言/真实代码仓提取结构化审计记录的提取器保真性（`MIR-SG-7` 在结构化可用性与 `p22` 回归上仍为 `open`，自由散文审阅已明确划出范围，见 `LOOP.md` `L10`）；
3. 外部签名与密码学原语验证、物理时钟单调性与现实制度是否真正履行了账本中的权限隔离。

> 完整「宣称 vs. 非宣称」清单、T0–T7 分层可信计算基威胁矩阵、提取器保真边界与单进程/分布式鸿沟见 [`TCB-THREAT-MODEL.zh.md`](design/TCB-THREAT-MODEL.zh.md)；14 条旗舰脊柱入口定理的精确零公理类型签名与 SHA-256 防漂移契约由 [`SpineChallengeContract.lean`](../formal/Dao/Test/SpineChallengeContract.lean) 与 [`check_spine_contract.py`](../formal/scripts/check_spine_contract.py) 锁定并核验。

---

## 8. Core 结构总线与文件夹去环收束

为使 Alignment 主干建立在干净、无环且无平行原语重复的 `Dao.Core` 上，本阶段同步完成了两项 Core 结构整理：

1. **彻底消除全仓目录级循环依赖（`Dao.Core.*` 9/9 清零使 `header_baseline.json` `folder_cycles`: `21 → 11`；随后的 Wave 1 `Dao.Analysis.*` `11 → 0` 已进一步将全仓清零为 `folder_cycles: []`，`0` 文件夹环）：**
   - 将 9 个纯过程转移定义与定理（`BackwardSim`、`ForwardTransport`、`backwardSimTransfersBoxSafe`、`twoWayTransferPreservesOpenFuture` 等）抽入严格零公理 `"spine"` 模块 [`Dao.Core.Structure.ProcessTransfer`](../formal/Dao/Core/Structure/ProcessTransfer.lean)，并在 [`CrossModelTransfer`](../formal/Dao/Core/Communication/CrossModelTransfer.lean) 中以 `abbrev` 与同名别名定理 100% 保持既有限定名与定义等价。
   - Core 文件夹由此成为严格拓扑 DAG：`Kernel → Dissipation → Structure → WenSemantics → {Extensions, Models, Number} → Communication`（0 条 Core 环）；同时清理了 `Dao.Analysis` 中两处零使用导入（消除 `Decision → Dynamics` 环）。
2. **补齐 [`Dao.Core.Structure.SpineBus`](../formal/Dao/Core/Structure/SpineBus.lean) §§7–9（对照 [`SPINE-AUDIT-2026-12-22.zh.md`](design/formal-spine-review/SPINE-AUDIT-2026-12-22.zh.md) §2）：**
   - **§7 商存在性统一：** `passiveClosedIffQuotientDynHom`、`modularSurgicalQuotientIffDynHom`、`isCausalQuotientIffSpineBundle` 及反例 `passiveClosedNotModularSurgicalQuotientWitness`；
   - **§8 写隔离收束：** `airGapCutImpliesReadoutIsolated`、`modularWriteIsolatedAirGapImpliesReadoutIsolated`、`noEscapeInducesRangeAirGapCut`、`noEscapeIffRangeAirGapCut` 及反例 `readoutIsolatedNotModularWriteIsolatedWitness`；
   - **§9 迭代算子统一：** `discreteFlowEqIterMap`、`iterMapReachIffDiscreteFlow`、`runOfDiscreteFlowUnique`、`pacedToClockedFlow`、`pacedEqClockedFlow`、`pacedConstTrueEqIterMap`、`pacedConstFalseEqIterMap` 及反例 `nonConstPacedNotAutonomousFlowWitness`。

---

## 9. `#one-library` 77 + 42 模块冗余审计留档

依据 [`AGENTS.md#one-library`](../AGENTS.md#collaboration)（「删旧的凭据，是旧的陈述都能由新的推出，它的每一处用处也都换过去了……换不全，就留着」），本轮对全部 77 个 `Dao/Alignment/Theory` 与 42 个 `Dao/Core/Structure` 模块做了静态反向导入、声明重叠、论文/实证锚点与冻结表核查。**核查结论：本轮 0 强行退役**；所有高重叠或 `NARROWED` 候选均保留独立定理或活跃引用，留存依据登记如下供后来者复用：

| 候选模块 | 审查对照对象 | 反向引用 / 冻结锚点 | 留存依据（为何不强行退役） |
|---|---|---|---|
| `Dao.Core.Structure.MacroUnit` | `RecursiveUnit` | 被 `RecursiveUnit`、`SpineSharpness`、`KERNEL.zh.md`、`real-repo-incidents-v1`、`projection-loss-audit-v1` 引用 | 是 `RecursiveUnit` 的直接前置依赖，并承载对 `ziComposeEmergesMacroZi` 的反驳（`DE-07`） |
| `Dao.Core.Structure.ChoiceAfterExtension` | `OpenRevision` | 被 `KERNEL.zh.md`、`SpineSharpness`、`wen/atlas` 引用 | 独立证明扩展后读数是否仍足以选出动作（`keptAfterExtension`、`keptWhateverIsAddedIff`、`lookalikeTakesTheChoice`） |
| `Dao.Alignment.Theory.PlatformReturn` | `PlatformReturnDynamics` | 被 `PlatformReturnDynamics`、`t16-platform-return-v1`、`PLATFORM-RETURN-BRIDGE.zh.md`、`layers.toml` 引用 | 承载静态 A5 商分裂定理（`a5ConcretePrefixSplit`、`a5ExactRange`），未被 `PlatformReturnDynamics` 推出 |
| `Dao.Alignment.Theory.AcquiredReading` / `ContextualChoice` | 相互对照 | 分别被 `MisspecifiedInquiry`/`OnlineDistinctionGenesis` 与 `ContextualProgress` 导入 | 仅共享通用局部名（`Table`/`process`），回答不同问题（自做实验习得读数 vs. 不定何说下行动） |
| `Dao.Alignment.Theory.{LocalPairing,PairReadout,SwitchCapacity}` | `NARROWED` 族（`DE-40`） | 被 `Dao.Alignment.Quarantined.*` 与 `RelativeAlignmentArchitecture` 直接导入，并被 `papers/how-roles-form`、`GENESIS-FOUNDATION` 引用 | 为现役隔离模块与 `RelativeAlignmentArchitecture` 的直接构建依赖 |
| `Dao.Alignment.Theory.AnonymousFeedback` | `NARROWED` 族（`DE-40`） | 被 `papers/learning-to-change/paper-zh.md` 与 `GENESIS-FOUNDATION` 引用 | 独立证明多报告未决下的托盘归因界，无替代模块推出其陈述 |
| `Dao.Alignment.Theory.{OneShotInquiry,InquiryRenewal,RecoveryTime,OpenProbeWall,StockUnitBridge}` | 轻量叶模块 | 被 `INQUIRY-BOUNDARY`、`RENEWING-INQUIRY`、`UNFORESEEN`、`q14-open-probe-v1`、`boundary-gate-v5`、`wen/atlas` 等引用 | 各承载独立陈述与实证/设计锚点，尚无覆盖全部陈述的上位统一模块 |

---

## 10. 实证败绩与红牌对照（防漂移总检）

形式脊柱越整齐，越须并排记住现实里**站不住或尚未定论**的部分（完整账本见 [`docs/LOOP.md`](LOOP.md) 与 [`dead-ends-and-retractions.zh.md`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)）：

- **已被现实或实测击穿（`Defeated` / 不可复活）：** 旧《文》陈述保真与静默丢槽（`L3`，`DE-27`/`DE-28`）、复杂因果叠加层优于来源追踪基线（`L7`，`0.883 vs 0.958`，`DE-24`）、无副效应单方向表征切除（`L9` 拒答掉至 `0.16`，`DE-26`）、闭湾单温差预测雪蟹崩溃（`L11`，`DE-35`）、表层共识探针拦截未见不良陈述（`DE-39`）。
- **悬而未决或已止损停手（`Undecided` / `Stopped`）：** 真实软件前缀分裂发生率（`L5`）、渔场批注与去奖因果拆解（`L8`）、原 `Q14` 无预设自主长出新区分的**经验正半边**（`L11` 合成停跑、外部实验 `paused`；`Q14-Mechanism` 数学正半边已于 `Dao.Learning.Neural` / `Dao.Analysis.Dynamics` / `Dao.Alignment.Bridges` 形式补齐「起源→放大→固着 + 三重上限」，但不冒充现实世界经验闭合，且解耦承受者仍须 L5 外部异议口）。
- **仍在开放推进（`Open`）：** 敞镜结构化门禁可用性与 `p22` 回归（`L10`）、`Q11` 真实自发俘获与 `Q14-Alignment` / Stage 3 二阶改制（`L11`）。

> 形式化在这里只做两件诚实的事：把「哪条前提一松，整条回路就会在哪里断裂」写到无可含糊；并把「规律到哪里就不再替人作主」的边界清清楚楚留出来。
