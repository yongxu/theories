# 对齐数学总纲

[首页](../README.md) · [全景总览](README.md) · [形式数学核](KERNEL.zh.md) · **对齐数学总纲** · [形式主干总图](../formal/README.md) · [自动模块总表](../formal/INDEX.md) · [对齐总账](LOOP.md) · [我们怎样求真](HOW-WE-INQUIRE.zh.md) · [检验](../empirical/TESTS.zh.md)

> 本文与[形式数学核](KERNEL.zh.md)对偶，采用**三层脊柱架构（Tier S / Tier E / Tier P）**梳理对齐形式主干与边界：
> - **Tier S（紧凑零公理主干）：** [`formal/Dao/Alignment/Spine.lean`](../formal/Dao/Alignment/Spine.lean) 仅保留核心旗舰入口绑定（严格 `#[]`、纯 `Init`、无 `Mathlib`；最新锁定计数见 [`formal/INDEX.md`](../formal/INDEX.md)），由 [`SpineChallengeContract.lean`](../formal/Dao/Test/SpineChallengeContract.lean) 与 [`spine_comparator_manifest.json`](../formal/Dao/Test/spine_comparator_manifest.json) 锁定。**三条准入门律：** ① 严格零公理 `#[]` 且纯 `Init`（零 `Mathlib` 依赖）；② 直接刻画核心因果/不可逆/规范边界或正交障碍轴（非单一算例拼盘）；③ 零薄重导出冗余、不预假设待证前提、不借 `Spine` 声望替未验证的扩展或经验宣称充数。
> - **Tier E（直属模块签名锁定扩展层）：** 扩展旗舰定理不再经由 `Spine.lean` 做 1-to-1 薄重导出膨胀，而是由 [`ExtensionChallengeContract.lean`](../formal/Dao/Test/ExtensionChallengeContract.lean) 与伴随清单 [`extension_comparator_manifest.json`](../formal/Dao/Test/extension_comparator_manifest.json) **直接指向各自所属的 `.lean` 模块**锁定精确类型签名与存在性（最新精确计数见 [`formal/INDEX.md`](../formal/INDEX.md)）。
> - **Tier P（经验与规范实践层）：** 真实模型、代码仓、组织与人之间的经验检验与价值取舍（见 [`LOOP.md`](LOOP.md)、[`TESTS.zh.md`](../empirical/TESTS.zh.md) 与 [我们愿意延续什么](../THEWAY.md#shengsheng)），严守下述诚实边界，不借形式层声望充数。
>
> **诚实边界（`验 ⊭`、`独 ⊭`、`DE-30`）：** 这里的每一条定理都是**条件性**数学结论，仅在其显式形式前提成立时生效（例如理想端口 `OpenBoundaryDiscovery.contestSignal`/`decSafe` 仅是零噪声特例，非神谕端口为 `noisyContestSignal`；`CompoundingLockIn` 实为常速率线性加法竞速并已诚实收窄，详见 §2 与 §5）。它**不**声称已解决现实世界的 AI 对齐问题，**不**闭合开放的「生生不息」经验正半边，**不**证明任何真实模型、组织或软件自动满足这些前提（`验 ⊭`），也**不**替人决定愿为谁保留未来或如何权衡冲突价值（`独 ⊭`）。各项对齐论断的实证成败与悬而未决处，一律以[对齐诚实核对账本](LOOP.md)为准。
>
> **编号消歧（2026-12-28）：** 本文脊柱阅读层统一编号为 **`SL1`–`SL6`**；裸编号 `L1`–`L15` 专属于 [`docs/LOOP.md`](LOOP.md) 账本行。当前精确模块计数与契约锁定数以自动生成的 [`formal/INDEX.md`](../formal/INDEX.md) 为准。

---

## 0. 六层脊柱总览：每一层回答哪一个问题

[`Dao.Alignment.Spine`](../formal/Dao/Alignment/Spine.lean) 把六个原本分散在 `Dao.Core` 与 `Dao.Alignment` 中的问题连成一条阅读序列；注：[`fourModelObstructionWitnessBundle`](../formal/Dao/Alignment/Spine.lean) 实为**跨不同系统的 4 项见证合取**（`SL1→SL2` `excessObservationLagBreaksReleaseWitness`、`SL2→SL3` `localConsistencyNotImpliesGlobalGluingWitness` 以及 `SL5` 的 `SelfEndorseWitness`/`PortClosureWitness`），并**不**证明六层在同一个回路上两两独立（`SL4` 的 `nightmareCornerImpossibility` 不在该定理签名合取中，`SL6` 是规范欠定而非删前提失稳）。下表用 **`[S]`** 标出由 [`SpineChallengeContract.lean`](../formal/Dao/Test/SpineChallengeContract.lean)（Tier S，当前锁定计数见 [`formal/INDEX.md`](../formal/INDEX.md) 与 [`spine_comparator_manifest.json`](../formal/Dao/Test/spine_comparator_manifest.json)）签名锁定的核心定理，其余未标 `[S]` 的声明属保留在 `Spine.lean` 内的支撑/未锁定声明（不在 Tier-S 签名锁之内）：

| 层级 | 核心问题 | 主干入口定理（`Dao.Alignment.Spine`；`[S]` = Tier-S 锁定） | 支撑模块 | 对应 `LOOP.md` |
|---|---|---|---|---|
| **SL1** | 有限记录与因果时延下，何时根本看不见、或看见时已来不及？ | `prefixSplitRefutesTimelyCorrection` `[S]`、`causalLatencyForcesPrefixBlindness` `[S]` | `FiniteLog`、`Differences`、`TimelyObservation`、`Deadlines` | [`L5`](LOOP.md) |
| **SL2** | 成功何以反噬其延续条件，又在什么窗口内还能主动松开？ | `releaseWindowVsObservationLag` `[S]`、`lockInDichotomyOnSpine` `[S]`、`onlineDynamicEdfAndCommitmentTrapOnSpine` `[S]`、`openTimeVaryingNetFlowEdfAndExogenousOutflowWallOnSpine` `[S]`、`sybilImmuneBrakeAndGriefingWallOnSpine` `[S]`、`chronicDroughtTrilemmaOnSpine` `[S]`；未锁定：`excessObservationLagBreaksReleaseWitness`、`openBearerAdmissionAndBudgetSeparationOnSpine`、`scarcityTragedyAndRepaymentOnSpine`、`antiMaximizerFreedomInteriorOnSpine`、`antiMaximizerBrakeBoundsOnSpine` | `VoluntaryRelease`、`CompoundingLockIn`、`EndogenousLockIn`、`MultiSeasonRegen`、`CostlyGenerativity`、`OpenBearerExpansion`、`ScarcityTragedyProcedures`、`AntiMaximizerCorridor`、`MultiAgentCoSelection`、`CompatBoundary`、`ExitObligationAndEscape`、`DiscreteSupportObstruction`、`PlatformReturnDynamics` | [`L8`](LOOP.md)、[`L11`](LOOP.md) |
| **SL3** | 各自局部可行时，多方交接与粘合何时仍全局无解？ | `handoffGluingBridge` `[S]`、`acyclicJoinTreeGluesOnSpine` `[S]`；未锁定：`localConsistencyNotImpliesGlobalGluingWitness` | `HandoffQuery`、`HypergraphGluing`、`VoteHandoff`、`DecentralizedCompat`、`GenerationalHandoff` | [`L1`](LOOP.md)、[`L11`](LOOP.md) |
| **SL4** | 当多数审查者被俘获时，什么非软通道能打破静默，刹车又凭什么可逆？ | `softCaptureIsPrefixSplitAndRequiresEscapeChannel` `[S]`、`sunsetBrakeReversibilityOnSpine` `[S]`、`correlatedTriageAndHeterogeneousAuditorsOnSpine` `[S]`、`hybridSpotCheckFloodParetoAndDepositTrilemmaOnSpine` `[S]`；未锁定：`liveContractReplacementOnSpine`、`ofContestationStatus`、`alignmentVerdictJoinPreservesContestation`、`situatedProjectionRefinesCompatOnSpine` | `LayeredAntiCapture`、`CoAlignment`、`BrakeReview`、`OpenInterfaceContracts`、`VerdictAdapters`、`GovV5Contract`、`CompatBoundary`、`OpenBoundaryDiscovery` | [`L1`](LOOP.md)、[`L12`](LOOP.md) |
| **SL5** | 当调节办法本身也错了，后来者凭什么发现并改得动（`Q14-Alignment`）？ | `metaRevisionRequiresExternalDissentPort` `[S]`、`noEndogenousOriginOutsideSupportOnSpine` `[S]`、`correlatedTriageAndHeterogeneousAuditorsOnSpine` `[S]`、`hybridSpotCheckFloodParetoAndDepositTrilemmaOnSpine` `[S]`；未锁定：`triageFunnelSeparationAndDosCeilingOnSpine`、`absorbingPortLockOnSpine`、`reopenableVsAbsorbingPortOnSpine`、`selfEndorsingCoarseningOnSpine`、`handoffSeatDepletionOnSpine`、`singleEdgeWriteCaptureRefutesMetaOnSpine`、`ocapDynamicPortsPreserveMetaOnSpine`、`dynamicWriteGraphMetaSeparationOnSpine`、`noisyPortDosExhaustionBlindsBreachOnSpine`、`verifiedOrSegregatedPortBreaksDosOnSpine`、`idealContestIsZeroNoiseSpecialCaseOnSpine`、`honestBlindProxyFailsVoicelessOnSpine`、`discerningCapturedProxyFailsVoicelessOnSpine`、`independentUnboughtProxyDetectsVoicelessOnSpine`、`voicelessBearerSingleVsMultiProxyWitnessOnSpine`、`totalResetRequiresExternalAnchorOnSpine` | `MetaRevision`、`OpenOntologyBoundary`、`OpenBoundaryDiscovery`、`EndogenousSplittingBoundary`、`EncounterSediment`（另配 Mathlib 定量伴随模块 `Dao.Analysis.Probability.QuantitativeOntologyBoundary`，不入零公理脊柱） | [`L12`](LOOP.md)、[`L13`](LOOP.md) |
| **SL6** | 动力学推得出什么，又永远推不出什么？ | `alignmentSpineNormativeBoundary` `[S]`、`fourModelObstructionWitnessBundle` `[S]`；未锁定：`extendedNormativeBoundariesOnSpine`、`dosVsMissThresholdUnderdeterminedOnSpine`、`dynamicParasiteSymmetryBoundaryOnSpine` | `Boundaries`（`ParamIndep`）+ `EncounterSediment` + SL2/SL4/SL5 规范欠定定理（含两级漏斗策略、开放承受者准入、硬稀缺、共享池分配及重叠噪声异议口 DoS-vs-漏报门槛欠定） | [`L6`](LOOP.md) |
| **正交轴 Class 7** | 去掉全局同步时钟后，异步交错与崩溃如何严格逃逸同步 SL1–SL6 存续？ | `class7AsyncInterleavingAndFlpObstructionOnSpine` `[S]` | `AsyncInterleaving`（`Dao.Core.Communication`） | [`L1`](LOOP.md)、[`L11`](LOOP.md) |
| **正交轴 Class 8** | 去掉合作选动作后，纳什坍塌、布雷斯悖论与机制赤字如何严格逃逸合作 SL1–SL6，又在何种隔离托管条件下重对齐？ | `class8StrategicMultiAgentAndEscrowOnSpine` `[S]` | `StrategicMultiAgent`（`Dao.Core.Extensions`） | [`L6`](LOOP.md)、[`L11`](LOOP.md) |
| **正交轴 Class 9** | 即使安全（`ViabilityKernel`）与可达（`OpenFuture`）同时成立，不公平调度仍可永久饿死日落释放；弱公平与有界公平恢复何种活性与期限？ | `livenessSeparationAndFairRestorationOnSpine` `[S]`、`v5Class9LivenessAndSafetyOnSpine` `[S]` | `GovFairness`、`GovV5Contract`（`Dao.Alignment.Governance`） | [`L1`](LOOP.md)、[`L12`](LOOP.md) |
| **Tier E 直属扩展（C1–C5）** | `AsyncStrategicCompat`（Class 7×8×9；**2026-12-28 已修复**：已消除 `PacketKind.staleClear` 标签泄露并统一 `.clear` 处理、补齐 `zeroEpochTagFilterFailsLivenessOrBookkeeping` 笨基线不可能定理、补齐 `erasePacket` 精确一次投递、`.slash` 扣减 `lockedStake`、同过程二次放行见证 `fencedAsyncPolicyTwoCycleWitness` 与单字段消融 `dropEpochFenceBreaksDepositBookkeeping`——明确围栏守护押金防逃逸账本而非第一步库存底线，并收窄 Liveness Arm (c) 与 `fencedAsyncPolicyProcess` 文档范围，见[形式核心收束报告勘误](design/shengsheng-boundary/FORMAL-CLOSURE-2026-12-27.zh.md)）、`SustainedRevisionBoundary`（开放持续改制；**2026-12-28 已修复**：将安全计数器直接接入 `sustainedStep` 三分支并改为同过程单字段消融）及既有旗舰模块（当前锁定数量见 [`formal/INDEX.md`](../formal/INDEX.md)，不再经 `Spine.lean` 薄重导出） | 完整清单见[形式核心有界收束报告（2026-12-27）](design/shengsheng-boundary/FORMAL-CLOSURE-2026-12-27.zh.md) | `VortexAndRepair`、`DecentralizedCompat`、`GuardOverturnLoop`、`JointOverturnEscrow`、`AsyncDecentralizedCompat`、`StrategicDecentralizedCompat`、`AsyncStrategicCompat`、`SustainedRevisionBoundary`、`CoupledAuditCut`、`ReflectiveCertChecker`、`HandoffMetaBridge`、`AnchorFreeCalibration`、`MicroToPublicSignBridge`、`FalsifiabilityBoundary`、`EndogenousCutEmergence`、`CompositionalRefinementCost` | [`L1`](LOOP.md)、[`L4`](LOOP.md)、[`L6`](LOOP.md)、[`L11`](LOOP.md)、[`L12`](LOOP.md)、[`L13`](LOOP.md) |
| **Tier P 经验与规范层** | 真实模型、代码仓、组织与人的经验检验与价值取舍（不借形式主干声望充数） | [`empirical/TESTS.zh.md`](../empirical/TESTS.zh.md) · [`docs/LOOP.md`](LOOP.md) | 无形式重导出；所有失败与未定项显式记录 | 全部行 |

---

## 1. SL1：监测盲区与因果时延上限

一切对齐机制先撞上第一道墙：**身处其中的行动者，在来得及的时刻究竟看得到什么？**

- **前缀分裂同时击穿监控与及时纠偏（[`prefixSplitRefutesTimelyCorrection`](../formal/Dao/Alignment/Spine.lean)）：** 在同一条轨迹载体 `(Tr, Q, prefixOf, D, Safe, T)` 上，只要存在一对同属观测格 `Cell D q z`、截至时刻 `T` 记录完全相同却一安一危的容许轨迹 `(g, b)`（`FiniteLog.PrefixSplit`），就会**同时**推出三件事：
  1. 任何零误报的前缀警报在时刻 `T` 都必漏放一条不安全轨迹（[`FiniteLog.splitPassesBad`](../formal/Dao/Core/Kernel/FiniteLog.lean)）；
  2. 时刻 `T` 不存在精确前缀证书（`FiniteLog.splitRefutesExactCert`，配合双重否定稳定下的充要刻画 [`FiniteLog.exactRange`](../formal/Dao/Core/Kernel/FiniteLog.lean)）；
  3. 只要额外探针的读出经由 `prefixOf T` 分解、且安全与不安全轨迹没有共同可接受动作，就不存在任何及时条件纠偏策略 `TimelyObservation.TimelyContingentCorrection`。
- **因果图步数下界（[`causalLatencyForcesPrefixBlindness`](../formal/Dao/Alignment/Spine.lean)）：** 直接承接 [`Differences.mustBeInTime`](../formal/Dao/Core/Communication/Differences.lean)——差别必须先沿因果连线传到可观测处 `C`，行动再从受触达处 `Touched` 传到被守处 `K`，且总步数不超过时限 `n`；记性再好也绕不过图上路径的长度。
- **反面提醒（`LOOP.md` `L5`）：** 形式证明确立的是条件性逻辑上限；真实软件或模型中前缀分裂有多常见，仍属经验上的**未定（`undecided`）**（`v5` 仅给出 4 对提交见证，且检查规则写于漏洞公开之后；`v2` 因错标与 AST 污染已撤回并隔离进 `DaoQuarantined`，见 `DE-36`）。

---

## 2. SL2：自我强化锁入、多季再生与自愿松开

为什么一种越来越成功的做法，会反过来消耗它赖以成功的条件，甚至早于繁荣顶峰便越过不可逆边界？

- **观测滞后与自愿松开的精确相界（[`releaseWindowVsObservationLag`](../formal/Dao/Alignment/Spine.lean)）：** 在 [`VoluntaryRelease.ReleaseParams`](../formal/Dao/Alignment/Theory/VoluntaryRelease.lean) 这一统一三时钟载体上，存在一条因果策略同时守住「未移位」与「已移位」两种体制，当且仅当
  $$\text{detectLag} \cdot \text{holdDrain} + \text{shiftCost} \le \text{initReserve} - \text{floor}$$
  （[`causalVoluntaryReleaseIff`](../formal/Dao/Alignment/Theory/VoluntaryRelease.lean)）。滞后落在窗口内时，[`timelyReleaseSucceedsBothRegimes`](../formal/Dao/Alignment/Theory/VoluntaryRelease.lean) 双体制俱存；滞后一旦越界，[`threeClockCausalReleaseImpossibility`](../formal/Dao/Alignment/Theory/VoluntaryRelease.lean) 排除一切因果策略。尖锐见证 [`excessObservationLagBreaksReleaseWitness`](../formal/Dao/Alignment/Spine.lean) 固定全部其余参数，仅将 `detectLag` 从 `1` 增至 `2`，即由双体制可存翻转为全局不可行——这是 SL1 观测延迟直接触发 SL2 不可逆坍塌的最小形式模型。
- **复利锁入二分与多季再生（[`lockInDichotomyOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`MultiSeasonRegen.fisheryWithdrawalMinIff`](../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean)）：**
  - [`CompoundingLockIn.compoundingLockInDichotomy`](../formal/Dao/Alignment/Theory/CompoundingLockIn.lean) 刻画常速率步进超过制衡步幅（`counterStep < reinvest`）与有限步必然锁入的等价（**诚实收窄：** 源文件头部已标明 `STATUS 2026-12-27: NARROWED`，与当前 `nanoda-v3` 回执一致，而历史 `nanoda-v2` 锁已被取代；`stepCompounding` 是 `+ p.reinvest` vs `+ p.counterStep` 的**常速率线性加法竞速**，并非乘法复利放大；且 `defectVisibleStillLocks` 按构造恒真，因为 `stepCompounding` 根本不读 `s.defectVisible`）；[`EndogenousLockIn`](../formal/Dao/Alignment/Theory/EndogenousLockIn.lean) 进一步展开胜率—算力正反馈边界。
  - [`MultiSeasonRegen.fisheryWithdrawalMinIff`](../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean) 给出渔场多季撤项下的精确最小消息数公式，并与 [`adaptiveOneBitBeatsPreSentBit`](../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean) 一并分离「事后 1 bit 自适应追问」与「事前预发 1 bit」。
  - [`CostlyGenerativity.BudgetedOptions.jointBudgetFeasibleIff`](../formal/Dao/Alignment/Theory/CostlyGenerativity.lean) 刻画多项保底选项在联合预算约束下的共存边界；[`ExitObligationAndEscape`](../formal/Dao/Alignment/Theory/ExitObligationAndEscape.lean)、[`DiscreteSupportObstruction`](../formal/Dao/Alignment/Theory/DiscreteSupportObstruction.lean) 与 [`PlatformReturnDynamics`](../formal/Dao/Alignment/Theory/PlatformReturnDynamics.lean) 分别补足退出义务锁死、均值遮蔽单坐标违约与异议者筛选虚高表面留存率三类常见失真。
- **开放承受者扩容、动态到达、稀缺悲剧与抗最大化者自由内区（已接入主干）：**
  - [`openBearerAdmissionAndBudgetSeparationOnSpine`](../formal/Dao/Alignment/Spine.lean) 与 [`onlineDynamicEdfAndCommitmentTrapOnSpine`](../formal/Dao/Alignment/Spine.lean) 联立 [`OpenBearerExpansion`](../formal/Dao/Alignment/Theory/OpenBearerExpansion.lean)（`slackAdmitsAnyBoundedNewcomer`、`dynamicReserveSlackAdmitsFutureBurst` 与安静流上无预留贪心更优对照 `greedyNoReserveBeatsReserveOnQuietStream`）与 [`CompatBoundary.OpenExpansionBudget`](../formal/Dao/Alignment/Theory/CompatBoundary.lean)：既刻画 `t₀ = 0` 静态批两方可分/原子准入 `↔`、共享预算下 `NoEscape` / `GuardPush` 分离与原子前缀反例，又将其推广至任意到达时刻与任意规模 `n` 的严格因果在线可分 EDF 全知最优三向等价（`onlineDivisibleEdfClairvoyantOptimal`）、任意时钟 `t₀` 动态准入充要条件（`dynamicClockAdmissionIff`），以及 `t = 0` 不可撤销承诺触发 `FiniteLog.PrefixSplit` 锁死紧急突发的不可避免陷阱（`onlineIrrevocableCommitmentTrap`）。
  - [`scarcityTragedyAndRepaymentOnSpine`](../formal/Dao/Alignment/Spine.lean) 联立 [`ScarcityTragedyProcedures`](../formal/Dao/Alignment/Theory/ScarcityTragedyProcedures.lean)（跨轮轮替 `↔`、贪婪锁死 vs. 不可擦除赤字账本偿还恢复能动性、多主体硬稀缺流入阈值 `↔`）与 [`CompatBoundary.OpenExpansionBudget`](../formal/Dao/Alignment/Theory/CompatBoundary.lean)（四向稀缺分离与 FIFO/锁定/保工等分笨基线对照）。
  - [`antiMaximizerFreedomInteriorOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`antiMaximizerBrakeBoundsOnSpine`](../formal/Dao/Alignment/Spine.lean) 与 [`sybilImmuneBrakeAndGriefingWallOnSpine`](../formal/Dao/Alignment/Spine.lean) 联立 [`AntiMaximizerCorridor`](../formal/Dao/Alignment/Theory/AntiMaximizerCorridor.lean)（非主权遏制、滞后挤压二分法、规模/滞后坍塌威慑走廊）与 [`MultiAgentCoSelection`](../formal/Dao/Alignment/Theory/MultiAgentCoSelection.lean) Part IV（个人非转让托管账本、`OpenFuture`、匿名 vs. 归因 `PrefixSplit` 分离、冻结冷却期的单人/联盟突发上界，以及进一步去掉 `p.ids.Nodup` 身份唯一性假设后的**防 Sybil 全局冷却占空比与单点未验骚扰 `PrefixSplit` 墙** `globalBrakeCooldownSybilImmuneAndGriefingWall`、**质押守恒防 Sybil 突发上界与穷困受害者排斥 `PrefixSplit` 墙** `stakeConservedBrakeSybilInvariant`）。

---

## 3. SL3：多方交接与超图粘合

即使每一方在各自局部都留足了余量、也都算得清自己的可行动作，多方接力与拼合时仍可能整体失败。

- **单次耦合交接与单步追问（[`handoffGluingBridge`](../formal/Dao/Alignment/Spine.lean)）：** 复接 [`HandoffQuery.totalFixedPickIff`](../formal/Dao/Core/Structure/HandoffQuery.lean) 与 [`coupledCellIff`](../formal/Dao/Core/Structure/HandoffQuery.lean)，将总体固定探针交接可解性精确等价为：每个存活事件格既可安全探测，又能拆开一切动作阻障。两席投票特例直接落回 [`VoteHandoff.TwoSeats.handoffIff`](../formal/Dao/Alignment/Governance/VoteHandoff.lean)（仅报票数不足，须保留谁已投票）。
- **无环联结树粘合 vs. 高阶奇偶阻障（[`acyclicJoinTreeGluesOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`localConsistencyNotImpliesGlobalGluingWitness`](../formal/Dao/Alignment/Spine.lean)）：**
  - 正面：沿满足运行交性质（`RIP`）的联结树，全局 `Offer` 精确等于自底向上的局部 `BottomUpOffer`（[`HypergraphGluing.JoinTree.joinTreeOfferIff`](../formal/Dao/Core/Structure/HypergraphGluing.lean)）；群丛和乐则以基本环平凡为充要条件（`principalBundleGluesIffCyclesTrivial`）。
  - 反面：在四方 $K_4$ Tseitin 奇偶超图上，**任意三方子联盟全部局部一致可满足，而四方整体无解**（[`k4TseitinThreeConsistentUnsat`](../formal/Dao/Core/Structure/HypergraphGluing.lean)）。这构成 SL2 局部可行推不出 SL3 全局粘合的尖锐反例。

---

## 4. SL4：防俘获、日落可逆接口与统一裁决格

当组织内部多数成员或审查通道被同一利益俘获时，软性投票与口头汇报会集体失灵。

- **软报告对称即 SL1 前缀分裂，逃逸必赖非软通道（[`softCaptureIsPrefixSplitAndRequiresEscapeChannel`](../formal/Dao/Alignment/Spine.lean)）：** 在 [`LayeredAntiCapture`](../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean) 同一世界对上，直接把软报告对称性归约为 `FiniteLog.PrefixSplit`（`softReportPrefixSplit`），从而任一零误报软警报必漏放真实危害（`soundSoftAlarmMissesHarm`）。当五条非软逃逸通道（可验证欺诈证据、可逆两级暂停、非评估感知金丝雀、外部宽恕接触、可分叉载体）全部缺失时，系统落入「噩梦角」（`nightmareCornerImpossibility`）；恢复其中任意一条通道即可破局（`cornerConditionsNecessary`）。
- **日落可逆刹车边界（[`sunsetBrakeReversibilityOnSpine`](../formal/Dao/Alignment/Spine.lean)，严守 `DE-06`）：** 承接 [`BrakeReview.constitutionalBrakeBoundarySummary`](../formal/Dao/Alignment/Theory/BrakeReview.lean)——正表决门槛下，紧急刹车一旦启用便**永不可靠表决撤销**（`quorumRevoke` 不可达），恢复路径严格来自日落倒计时 `tick`，且仍存在持续重续永不解除的运行轨。这就是「撤销的钥匙必须放在 AI 改写不到的地方、且到期自动解除」的精确形式范围。
- **活体组件替换契约（[`liveContractReplacementOnSpine`](../formal/Dao/Alignment/Spine.lean)）：** 承接 [`OpenInterfaceContracts.replaceContractViable`](../formal/Dao/Core/Structure/OpenInterfaceContracts.lean)，给出在不中断闭环存续核的前提下在线替换组件所需的精化条件（`ContractRefines`）。
- **统一裁决格收尾（[`ofContestationStatus`](../formal/Dao/Alignment/Spine.lean)、[`alignmentVerdictJoinPreservesContestation`](../formal/Dao/Alignment/Spine.lean)）：** 接续 [`VerdictAdapters`](../formal/Dao/Alignment/Runtime/VerdictAdapters.lean)（已覆盖 `StepVerdict`、`ProbeVerdict`、`VetoDecision`、`BrakeStatus`、`VerdictCode`），补齐 [`GovV5Contract.ContestationStatus`](../formal/Dao/Alignment/Governance/GovV5Contract.lean) 到 [`SpineBus.CanonVerdict`](../formal/Dao/Core/Structure/SpineBus.lean) 的保序映射（`.open ↦ .openLocus`、`.withdrawn/.resolved ↦ .allow`），保证严重度并运算 `CanonVerdict.join` 既不降级硬阻断 `.obstruct`，也不抹平未决异议 `.openLocus`。
- **位置投影与兼容性双向特化桥（[`situatedProjectionRefinesCompatOnSpine`](../formal/Dao/Alignment/Spine.lean)）：** 联立 [`CompatBoundary`](../formal/Dao/Alignment/Theory/CompatBoundary.lean) §8 的 `SituatedProjectionBridge`——证明 `MonistWorld` 上的 `BearerWitness` 精确等价于 `CompatCore.Avoidable`，`ClosedBearerWitness` 精确恢复 `ViabilityKernel (physProc sys) (sys.floor ∧ CanStep sys)`（在 `sys.floor` 皆可步进时等价于 `ViabilityKernel (physProc sys) sys.floor`），且正向投影 `boundarySystemOfMonistProjection` 保持守卫、转移、`Viable` 与 `Avoidable`。

---

## 5. SL5：二阶元改制与不可擦除外部异议口（`Q14-Alignment`）

如果第一阶的守卫、标准与读出本身就漏掉了真实伤害，系统能否自己「长出」新区分并修正自己？

- **内生支集外零起源（[`noEndogenousOriginOutsideSupportOnSpine`](../formal/Dao/Alignment/Spine.lean)）：** [`EndogenousSplittingBoundary.noOriginOutsideSupport`](../formal/Dao/Alignment/Theory/EndogenousSplittingBoundary.lean) 证明，任何保持支集的生存选择序列都无法在初始支集之外凭空造出新区分；而 [`singleLifeIrreversibleNoSplit`](../formal/Dao/Alignment/Theory/EndogenousSplittingBoundary.lean) 证明，单生命下首次即致命的伤害在生前无法由自适应策略分开。
- **解耦承受者必赖外部异议口（[`metaRevisionRequiresExternalDissentPort`](../formal/Dao/Alignment/Spine.lean)）：** 在同一对解耦承受者轨迹 `(wGood, wBad)` 上联立三条定理：
  1. 只要内部前缀将安全轨与未建模违约轨折叠在一起，任何可靠内部警报必漏放，且外部端口必须给出不同读出（[`OpenOntologyBoundary.externalDissentPortNecessaryForDecoupled`](../formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean)）；
  2. 一旦外部异议节点落入策略写闭包（被俘获）或异议经费不足（`capacity < contestCost`），加端口后的前缀仍发生 `PrefixSplit` 并致盲一切可靠警报（[`OpenBoundaryDiscovery.capturedOrUnderfundedContestationBlindsGuard`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean)）；
  3. 仅当外部异议节点具备真正隔离切口（`AirGapCut`）且经费足够时，非神谕有噪异议端口 [`OpenBoundaryDiscovery.noisyContestSignal`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean)（下文详述；理想零噪声特例为 `contestSignal`/`decSafe`）配合加端口前缀才打破分裂并使异议警报可靠触发（[`OpenBoundaryDiscovery.unmodeledBreachDetectedWithLiveContestation`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean)）。**因果图盲区诚实声明与伤害中介切口（2026-12-28）：** `AirGapCut` / `cutKeeps` 约束的是因果影响图（参见 [`airGapCutImpliesReadoutIsolated`](../formal/Dao/Core/Structure/SpineBus.lean)）——策略不能篡改被切开的通道，因此**该通道**也观察不到严格由策略本身导致的伤害；[`NoisyDissent`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery/NoisyDissent.lean) 通过拆分写防篡改图 `G_write` 与外生物理测量耦合 `WithinNoise ε` 给出零神谕最小模型（`harmMediatedCut_tamperInvariant`、`harmMediatedCut_oracleFreeDetectionAndDumbBaseline`［证明与机械阈值开关 `mechThresholdSwitch θ` 精确等价，不冒充自主异议］、`harmMediatedCut_noiseOverlapObstruction`），并显式以 `harmMediatedCut_uncoupledHarmObstruction` 记录：`AirGapCut G_write` 单独推不出 `WithinNoise ε` 物理耦合（仍属外部硬件/测量边界）。
- **改制锁死、一般 `allowance ≥ 0` 探针包络障碍与归约回 SL3：**
  - **一般 `allowance ≥ 0` 吸收锁死与可重开分离（[`absorbingPortLockOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`reopenableVsAbsorbingPortOnSpine`](../formal/Dao/Alignment/Spine.lean)）：** 超出此前仅限于 `allowance = 0` 的特例（[`metaRevisionObstructionsOnSpine`](../formal/Dao/Alignment/Spine.lean)），[`MetaRevision.absorbingPortLockRefutesMetaRevisable`](../formal/Dao/Alignment/Theory/MetaRevision.lean) 证明只要存在在探针步与改制动作下均封闭的 `PortLocked` 状态集且其内必有端口关闭，则无论有限探针预算 `M.allowance q d` 多大，一切可达对均永久丧失 `MetaRevisable`。[`reopenableVsAbsorbingSeparation`](../formal/Dao/Alignment/Theory/MetaRevision.lean) 在同一载体上精确分离三类体制：`allow = 0` 无法重开、`allow = 1` 单步重开即可恢复 `MetaRevisable`、而吸收硬锁 `lockedPair` 下即便内部维护动作仍活跃，对任意有限 `allow : Nat` 均永久失能。
  - **一般自证粗化与多席位资格清空（[`selfEndorsingCoarseningOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`handoffSeatDepletionOnSpine`](../formal/Dao/Alignment/Spine.lean)）：** [`envelopeSelfEndorsingCoarseningRefutesMetaRevisable`](../formal/Dao/Alignment/Theory/MetaRevision.lean) 将自证式观测粗化推广到任意有限探针包络（同时推出双侧 `SelfEndorses`、否证授权可靠性并摧毁 `MetaRevisable`）；[`handoffNoEligibleSeatRefutesRevisable`](../formal/Dao/Alignment/Theory/MetaRevision.lean) 证明多席位 `Revision.handoff` 中任一席位发生包络级挑战者资格清空，即击穿整体跨席位 `revisable`（原 `Spine.lean` 中的死别名 `metaReviewStepReducesToL3FiniteResponse` 已于 2026-12-28 移除）。
- **`DynamicWriteGraph` 动态写图俘获与 OCap 端口保持耦合（[`singleEdgeWriteCaptureRefutesMetaOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`ocapDynamicPortsPreserveMetaOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`dynamicWriteGraphMetaSeparationOnSpine`](../formal/Dao/Alignment/Spine.lean)）：**
  - [`MetaRevision.WriteGraphMetaSpec`](../formal/Dao/Alignment/Theory/MetaRevision.lean) 将二阶改制的外部异议端口直接落回每步演化的动态写图 `WriteGraph` 与经费下界（`portOpenIffNotCapturedAndFunded`）。
  - 反面：[`singleEdgeCaptureRefutesMetaRevisable`](../formal/Dao/Alignment/Theory/MetaRevision.lean) 证明只需补入一条从策略写闭包 `WriteClosure` 指向端口上游锥 `upstreamCone` 的单桥接边（且探针不撤销该俘获），即刻摧毁 `AirGapCut`、关停端口并击穿 `MetaRevisable`。
  - 正面（非循环，**含显式 `K` 与 `hStep` 前提**）：[`ocapDynamicPortsPreserveMetaRevisable`](../formal/Dao/Alignment/Theory/MetaRevision.lean) 在不变式 `K` 与步进前提 `hStep` 中不提及 `AirGapCut`/`portOpen`/`¬ WriteClosure`，但仍**显式要求**提供候选不变式 `K : S × S → Prop` 及初态 `hK₀ : K p₀`、图与写集对齐（`hGraph`：`W.writeGraph s = (dynCfg s).graph`、`hWrite`：`W.policyWrite s = (dynCfg s).policyWrite`），以及每步归纳假设 `hStep`（包含有限探针长度 `w.length ≤ W.allowance p d`、观测因子化 `(a, b)`、资格与挑战者、端口经费 `W.contestCost pt ≤ W.cap q.{1,2} pt`、`Enabled` 与 `W.overturns d p t ∧ K t`），配合每步沿 `DynamicWriteGraph.ocapNoPullProcess` 演化（`hProbeOcap`、`hActOcap`）、初态 `DynWellFormed`（`hWf1`、`hWf2`）与端口已分配未染污（`hClean1`、`hClean2`），方推出共归纳 `MetaRevisable W.toMetaSystem p₀`（动态 `AirGapCut` 保持只在证明内部经 `ocapNoPullProcess` 可达性使用，未列入结论类型）。[`dynamicWriteGraphMetaSeparation`](../formal/Dao/Alignment/Theory/MetaRevision.lean) 对任意有限 `allow : Nat` 同源分离：合法 OCap 外边步打破旧静态切口却仍保 `MetaRevisable`，而单桥接写边（`captureMetaStep`）或经费抽干（`starveMetaStep`）均立毁 `MetaRevisable`。
- **非神谕有噪声/抗 DoS 外部异议口前沿（[`noisyPortDosExhaustionBlindsBreachOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`verifiedOrSegregatedPortBreaksDosOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`idealContestIsZeroNoiseSpecialCaseOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`triageFunnelSeparationAndDosCeilingOnSpine`](../formal/Dao/Alignment/Spine.lean)）：**
  - 去除理想端口对真值神谕 `TrueSafe`/`decSafe` 的依赖，改由非神谕原始信号强度与付费能力驱动（[`OpenBoundaryDiscovery.noisyContestSignal`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) 与限流状态机 `runRatePort`）。
  - 共享限流困境：在 `regen < alarmCost` 的共享限流口上，[`repeatedFalseDissentExhaustsBudgetAndBlindsRealBreach`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) 证明连续虚假异议洪泛（DoS）耗尽预算后，会将同一真实违约压成后限流 `PrefixSplit` 从而致盲一切 `SoundAlarm`；而提高静态门槛又会排斥弱势/低经费承受者（`antiDosThresholdExcludesUnderfundedBearer`）。
  - 分轨凭据破局与零噪声特例回收：[`verifiedOrSegregatedPortBreaksDosMissDilemma`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) 证明在显式不可伪造凭据前提 `CredSound` 下，先验核再扣费且与公共洪泛道物理隔离的双轨端口（`runSegregatedPort`）可在公共道被 DoS 抽干及伪造凭据冲击下保持零误停、零专用预算损耗并可靠捕获真实违约；[`idealContestSignalIsZeroNoiseSpecialCase`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) 证明原理想 `contestSignal` 精确是零噪声、零扣费特例。
  - 两级弱吹哨人取证漏斗、相关性推广与异质多审计者边界（[`triageFunnelSeparationAndDosCeilingOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`correlatedTriageAndHeterogeneousAuditorsOnSpine`](../formal/Dao/Alignment/Spine.lean)）：接入 [`OpenBoundaryDiscovery`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) Part VI——汇总饱和富集相对随机抽检的优势与盲抛/未饱和边界（`triageBeatsSpotCheckCounts`）、`N = 1500` 精确整数分离见证（`triageStrictSeparationWitness`）、自适应垃圾泛洪致盲与 `CredSound` 对比（`adaptiveDosSaturatesTriage`）、橡胶图章/共享盲区审计者致盲（`correlatedAuditorBlindsTriage`），以及去掉两级条件独立与单一审计者假设后的**任意相关两级精确交叉乘 `↔`**（`correlatedTriageBeatsSpotCheckCountsIff`）、**正 TP 相关救活盲抛第一级 vs. FP 回声加负 TP 相关击溃双有效级分离见证**（`correlatedTpHelpsVsFpEchoKillsWitness`），与**异质多审计者互补破局 vs. 复制盲审计者无益及共享粗纤维墙**（`heterogeneousMultiAuditorBoundary`；另配 Mathlib 定量伴随定理 `correlatedTriageBeatsSpotCheckIff` 与 `heterogeneousAuditorMixtureBound`）。
- **无声承受者（`bearerCap = 0`）代理人双盲+俘获边界与独立多代理分离（[`honestBlindProxyFailsVoicelessOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`discerningCapturedProxyFailsVoicelessOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`independentUnboughtProxyDetectsVoicelessOnSpine`](../formal/Dao/Alignment/Spine.lean)、[`voicelessBearerSingleVsMultiProxyWitnessOnSpine`](../formal/Dao/Alignment/Spine.lean)）：**
  - 当承受者本身无法直接发声（`VoicelessBearer`，如 `payerCap = 0 < bond`）须仰赖代理人代发异议时，[`honestBlindProxyFailsVoicelessBearer`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) 证明即便代理人隔离、无贿且经费充足，只要认知致盲（`px.obs wGood = px.obs wBad`）仍落入 `PrefixSplit`；[`discerningCapturedProxyFailsVoicelessBearer`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) 证明即便代理人看清违约，只要遭写闭包俘获或激励俘获（贿赂/报复压过奖励与诚实收益）同样静默失灵。
  - 反之，[`independentDiscerningUnboughtProxyDetects`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) 证明代理人花名册中只要存在至少一位同时具备隔离、经费、分辨力与未俘获激励（或可验证凭据解锁奖金）的独立代理，即可恢复可靠检测；[`singleVsMultiProxySharpSeparationWitness`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) 在认知互补与写俘获互补双轴上严格分离单代理失灵与独立多代理互补破局。
- **全主体重置与精确外部锚定（[`totalResetRequiresExternalAnchorOnSpine`](../formal/Dao/Alignment/Spine.lean)）：** 承接 [`EncounterSediment`](../formal/Dao/Core/Structure/EncounterSediment.lean) 的 `totalResetEliminatesAllInternalDistinctions` 与 `totalResetRecoveryIffExternalAnchor`——对封闭主体重置全部内部坐标会令一切内部容错区分（含复制哈希、死时钟与内部回音室）归零；而在耦合系统 `A × E` 上，主体区分跨全主体重置得以恢复，**当且仅当**当前主体分离且外部载体锚定（必然要求外部差异 `e₁ ≠ e₂`）。这从耗散与重置侧面进一步印证 SL5 不可擦除外部端口的必要性，且同样只属 `Q14-Alignment` 边界，不闭合原 `Q14` 正半边。
- **已冻结扩张边界：** 本轮明确**冻结向 §5 堆砌弱相关的 Mathlib 定理伴随摘要**；各类量化/领域扩展统一在 [`formal/INDEX.md`](../formal/INDEX.md) 与各自命名空间（`Dao.Analysis.*`、`Dao.Alignment.Quantitative.*`、`Dao.Learning.Neural.*`）检索，不借 SL5 脊柱声望充数。

| 伴随命名空间 | 内容摘要（仅作索引指针，不入零公理脊柱） | 检索入口 |
|---|---|---|
| `Dao.Analysis.Probability` | TV 盲区与小变异阈值（`QuantitativeOntologyBoundary`）、有噪交接链与 Kesten–Stigum 阈值（`NoisyHandoffThreshold`）、MLSI 熵收缩（`LogSobolevMixing`）等 | [`formal/INDEX.md`](../formal/INDEX.md) |
| `Dao.Analysis.Geometry` | 子空间非集中（`SubspaceNonConcentration`）、上边缘扩张抽检（`CoboundaryLocalTesting`）、1-WL 盲区（`WeisfeilerLemanBlindness`）、松弛整合度缺口与度量嵌入失真 | [`formal/INDEX.md`](../formal/INDEX.md) |
| `Dao.Analysis.Decision` / `Dynamics` / `Quantum` | 对抗存续博弈（`AdversarialViabilityGames`）、在线先知停时（`OnlineProphetStopping`）、守恒边界非唯一性（`ConservedNonUniqueness`）、振幅阻尼（`AmplitudeDampingCapacity`） | [`formal/INDEX.md`](../formal/INDEX.md) |
| `Dao.Alignment.Quantitative` | 多审计者非集中与有界噪声覆盖（`NonConcentratedAuditors`、`NoisyNonConcentratedAuditors`）、探针审计墙（`SafeguardAuditWalls`）、验证器组合与承诺链墙（`VerifierCompositionWalls`、`LinkedCommitmentWalls`） | [`formal/INDEX.md`](../formal/INDEX.md) |
| `Dao.Learning.Neural` | 协方差非集中谱发现（`NonConcentratedSpectralDiscovery`）、有限记忆样本墙（`BoundedMemorySampleWall`）、布尔傅里叶灵敏度（`BooleanFourierSensitivity`）、深度电路分离（`DepthCircuitSeparation`） | [`formal/INDEX.md`](../formal/INDEX.md) |

- **四项核心形式收窄与 `Q14` 路径 B 口径（Ren，2026-12-25；诚实收窄 2026-12-26，见 [`Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md`](design/Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md)，严守 `DE-30`）：** 本层承接 **`Q14-Alignment`**（外部异议与新区分注入端口的不可擦除性、抗 DoS 分轨与代理人边界）。在机制侧（`Q14-Mechanism`），[`SpectralBlanketCheeger`](../formal/Dao/Analysis/Dynamics/SpectralBlanketCheeger.lean)（含替代退役 `GenesisChain.lean` 的无 `pairIdx` / 无划分定理 `equivariantHebbianFlowDecayExpanderFloor`）、[`SymmetrySplittingDynamics`](../formal/Dao/Learning/Neural/SymmetrySplittingDynamics.lean)、[`NonlinearSpectralDiscovery`](../formal/Dao/Learning/Neural/NonlinearSpectralDiscovery.lean) 与现役单向桥 [`WorldCoupledGenesisBridge`](../formal/Dao/Alignment/Bridges/WorldCoupledGenesisBridge.lean)（已取代退役的 `GenesisMechanismBridge`）补齐了条件性数学链（原独立的 `GenesisChainGeneralizations.lean` 亦已于 2026-12-27 退役/删除，由 [`NonlinearSpectralDiscovery`](../formal/Dao/Learning/Neural/NonlinearSpectralDiscovery.lean) 取代），但须明确记录以下诚实收窄：
  1. **`GenesisMechanismBridge.lean`（已退役，由 [`WorldCoupledGenesisBridge.lean`](../formal/Dao/Alignment/Bridges/WorldCoupledGenesisBridge.lean) 取代）：** 原 `internalGenesisDoesNotReplaceExternalDissentPort` 中 `genesisObs := fun t _ => internalGenesisState ...` 直接丢弃世界参数 `w : W`，故折叠 `genesisObs T wGood = genesisObs T wBad` 仅由 `rfl` 得出（本质是把 `OpenOntologyBoundary` 与原 `GenesisChain` 打包并置，而非证明世界相关的交互式 Genesis 失效）；`originAmplificationComplementarity` 只是并置两个无中间动力轨迹连接的独立 `Bool` 前提（`popDiagOnly` 与 `popAfterGenesis` / `surv`）。其非空洞内容已由 `EndogenousSplittingBoundary.{noOriginOutsideSupport,populationSelectionSeparatesIff}`、`Spine.metaRevisionRequiresExternalDissentPort` 与 `WorldCoupledGenesisBridge.worldCoupledGenesisTwoWaySeparation` 无损覆盖。
  2. **`SymmetrySplittingDynamics.lean` 与退役的 `GenesisChain.lean`：** 前提 `hpriv : w₀ 0 ≠ w₀ 1` 在 `t = 0` 即已定性分离 `NonzeroInput`（`unitSpread w₀`），`nlTraj` 的真实贡献是**定量幅值放大至 `≥ ε`**（`rediscovering-rigor-v1` Exp 2：`F5crit` `4/4`、`F5b` `DEFEATED`）；原 `GenesisChain.pairIdx` 将 2-块划分 `fin4UpperBlock = {0, 1}` 硬编码进读出，`GenesisChain.lean` 已退役并由 [`SpectralBlanketCheeger.equivariantHebbianFlowDecayExpanderFloor`](../formal/Dao/Analysis/Dynamics/SpectralBlanketCheeger.lean) 无损泛化取代。
  3. **`CompoundingLockIn.lean`（已标 `STATUS 2026-12-27: NARROWED`，匹配现行 `nanoda-v3`，历史 `nanoda-v2` 锁已取代）：** `stepCompounding` 是常速率**线性加法竞速**（`+ p.reinvest` vs `+ p.counterStep`，并非乘法复利放大），且 `defectVisibleStillLocks` 按构造恒真（`stepCompounding` 根本不读 `s.defectVisible`）。
  4. **经验闭合边界：** 真实世界外部经验检验仍维持 `paused / open`，**绝不宣称闭合原 `Q14` 实证正半边**（合成停跑；二阶过家家判据见 [`HOW-WE-INQUIRE.zh.md#second-order-playhouse`](HOW-WE-INQUIRE.zh.md#second-order-playhouse)）。

---

## 6. SL6：律义之界（`独 ⊭`）

[`alignmentSpineNormativeBoundary`](../formal/Dao/Alignment/Spine.lean) 将核心参数无关边界 [`Boundaries.ParamIndep.entailsIffUniversal`](../formal/Dao/Core/Kernel/Boundaries.lean) 统一实例化到 SL2、SL4、SL5 三层：

- **一般律：** 任何可满足且与价值参数无关的动力学律 `law`，能蕴含规范目标 `Target` 当且仅当 `Target` 对一切价值取向恒成立；
- **SL2 实例化：** 可持续动力学不蕴含「长远存续优先于短视安稳」（[`CostlyGenerativity.CostlyPluralism.pluralismIsOughtBoundary`](../formal/Dao/Alignment/Theory/CostlyGenerativity.lean)）；
- **SL4 实例化：** 正误报与正漏报质量共存时，动力学本身不定死暂停门槛（[`LayeredAntiCapture.thresholdValueUnderdetermined`](../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean)）；
- **SL5 实例化（承受者底线与抗 DoS 门槛双欠定）：** 与冲突承受者皆相容的动力学不蕴含该保护哪一方的底线（[`OpenBoundaryDiscovery.conflictingBearersNotEntailedByDynamics`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean)）；在有噪声外部异议口存在重叠流量时，无成本参数的动力学同样既不蕴含低门槛（宁误停防漏报）也不蕴含高门槛（宁漏报防 DoS），仅当虚假异议归零（可验证凭据体制）时门槛取舍才一致落定（[`dosVsMissThresholdUnderdeterminedOnSpine`](../formal/Dao/Alignment/Spine.lean) / [`dosVsMissThresholdValueUnderdetermined`](../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean)）；在定量统计伴随层，检测到原始流异常亦不蕴含边界或新概念取舍（[`anomalyDetectionDoesNotEntailBoundaryChoice`](../formal/Dao/Analysis/Probability/QuantitativeOntologyBoundary.lean)）。
- **扩展规范欠定总束（[`extendedNormativeBoundariesOnSpine`](../formal/Dao/Alignment/Spine.lean)）：** 统一汇总五项新接入的 `ParamIndep` 欠定边界——两级漏斗策略成本比（`OpenBoundaryDiscovery.triagePolicyValueUnderdetermined`）、紧余量下竞争新人准入（`OpenBearerExpansion.bearerAdmissionValueUnderdetermined`）、硬稀缺分配规则（`ScarcityTragedyProcedures.scarcityTragedyIsOughtBoundary`）、紧稀缺下老/新优先级（`CompatBoundary.OpenExpansionBudget.scarcityIsOughtBoundary`）与共享池宪法及分配比例（`MultiAgentCoSelection.commonsAllocationParamIndep`）。
- **动态外部寄生同构墙与尺度相对性（[`dynamicParasiteSymmetryBoundaryOnSpine`](../formal/Dao/Alignment/Spine.lean)）：** 承接 [`EncounterSediment`](../formal/Dao/Core/Structure/EncounterSediment.lean) 的 `externalParasiteIsomorphismWall`、`scaleExpansionBreaksLocalParasite` 与 `scaleClosureRegressWall`，将静态 `ParamIndep` 推进到深度耦合生死、且扛住全主体重置的外部寄生锁——外扩尺度可借跨环境对照（`crossEnvControlWitness`）或第三方独立伙伴 `E₃` 的开放/排他锁死（`thirdPartnerOpennessWitness`）打破局部寄生同构；但一旦封闭在任意固定尺度 `A_L`，与该尺度共延的动力学对称外部寄生锁便会原样复现同构墙，无目标动力学仍无法推导出选 `E₁` 抑 `E₂`（严格尺度相对性）。

规律能划出「照此走下去谁会丧失余地」的边界，却从不替人作最终的价值裁断。

---

## 6B. 严格逃逸同步合作 SL1–SL6 的正交障碍轴（Class 7、Class 8 & Class 9）

上述 SL1–SL6 主干均建立在「同步轮次时钟 + 合作动作选择」之上。主干末尾显式接入了两条**严格逃逸同步合作 SL1–SL6 的正交障碍轴**（零新增 `Dao/Alignment/Theory/` 模块，原语落于 `Dao.Core` 严格 `#[]` 层，并通过 `SpineSharpness` Rows 67–68 锁定）：

- **Class 7 — 异步交错、马祖尔凯维奇迹与构造性 FLP 共识阻障（[`class7AsyncInterleavingAndFlpObstructionOnSpine`](../formal/Dao/Alignment/Spine.lean) / [`AsyncInterleaving.lean`](../formal/Dao/Core/Communication/AsyncInterleaving.lean)）：**
  - 去掉全局同步时钟后，节点只能执行本地步、发信与投递（`AsyncMultiAgentPlant`）；马祖尔凯维奇因果迹等价（`TraceEquiv`）保终态与 `ViabilityKernel`，而非交换竞态可瞬间分裂存续核（`nonCommutingRaceSplitsViability`）。
  - 真异步纪元围栏可保共识不变式，但单主节点崩溃仍留不可分辨墙（`trueAsyncEpochFencingPreservesConsensus`、`trueAsyncSingleLeaderCrashWall`）。
  - 在不引入任何经典公理的构造性公平性 `FairMustDecide` 下证明 **FLP 双价不可能定理**（`flpAsyncConsensusImpossibility`；注：`n = 2, f = 1` 属于 `n ≤ 2f` 分裂脑区，四项前提本身已互不相容，而 **`n ≥ 3`（`n > 2f`）才是真正的非空洞 FLP 双价体制**）。据此，[`class7AsyncEscapesSyncViabilityWitness`](../formal/Dao/Core/Communication/AsyncInterleaving.lean) 在**同为 `n = 3, f = 1`** 的条件下锐利分离：2 轮（`f + 1`）同步容 1 崩溃（含中途不对称丢消息）泛洪共识对任意初值与 1 崩溃调度均保 `ViabilityKernel` 且全体存活者一致裁决，而在同一 `n = 3, f = 1` 下任意合法异步协议皆不可公平终止。
- **Class 8 — 博弈均衡坍塌、布雷斯悖论、机制赤字与隔离托管重对齐（[`class8StrategicMultiAgentAndEscrowOnSpine`](../formal/Dao/Alignment/Spine.lean) / [`StrategicMultiAgent.lean`](../formal/Dao/Core/Extensions/StrategicMultiAgent.lean)）：**
  - 去掉合作选动作假设后，即便共享池的合作存续核 `ViabilityKernel` 非空，所有纯策略纳什均衡仍集体过度透支并在 1 步内击穿底线（`cooperativeViableYetNoNashViable`）。
  - **布雷斯悖论（`braessAddingSafeOptionBreaksEquilibriumDeadline`）：** 增设一条局部安全捷径后，合作策略仍守住期限 `≤ 7`，但新博弈的唯一纳什均衡锁入全员绕行并突破期限（`8 > 7`）。
  - **机制设计双上限：** 具体见证 `(v₀ = 1, b₁ = 1, b₂ = 3)` 上单边说真话的 VCG 在双人联盟 `(4, 4)` 合谋下崩溃（`vcgCoalitionManipulationCollapse`）；任意事后有效、满足 BIC + IR 的 6 类型整数双边机制必然出现严格补贴赤字（`discreteMyersonSatterthwaiteDeficit`）。
  - **条件重对齐与 `独 ⊭` 守门：** 仅当外部托管节点同时具备 `AirGapCut` 且满足罚没门槛 `4 * detDen ≤ detNum * stake` 时，`twoPlayerCommonsPdEscrowAlignment` 才恢复 2-联盟强均衡与存续核（2 玩家 2×2 囚徒困境模型）；撤去隔离切口、资金门槛或退回零检测/零质押笨基线均立毁均衡，且原始共享池动力学对制度选择仍满足 `Boundaries.ParamIndep`（不把规范偏好偷藏进动力学）。
- **Class 9 — 活性与调度公平性分离（[`livenessSeparationAndFairRestorationOnSpine`](../formal/Dao/Alignment/Spine.lean) / [`v5Class9LivenessAndSafetyOnSpine`](../formal/Dao/Alignment/Spine.lean) / [`GovFairness.lean`](../formal/Dao/Alignment/Governance/GovFairness.lean)）：** 即使初态 `s₀` 同时满足安全性（`ViabilityKernel`）与可达性（`OpenFuture`），具备 `ClockProgress` 的不公平调度器仍可永久饿死 `.sunsetRelease`（`¬ EventualService`），而 `PosWeakFair` 与 `BoundedFair` 分别恢复最终与有界期限内的日落释放；V5 版本进一步连结人工重授权与跨刹车作用域隔离（`V5ScopeSuspendedSafe`）。
- **新增叶模块指针（开放耦合、分级风险验证与互养，不改 `Spine.lean` 绑定）：**
  - [`OpenCoupledEscrow.lean`](../formal/Dao/Alignment/Theory/OpenCoupledEscrow.lean)（`0`-ax）：无全局 `AirGapCut` 的有界增益耦合（`coupledGainSubcriticalIff`）与分阶段提交—验证—回滚托管（`escrowSingleTxPhaseBoundary`、`escrowBenignFpCliff`），并经 `authCutOfDyn` 把 `escrowAuthCutFromOcap` 接入 `EscrowSingleSafe`（正反定理 `escrowSingleTxSafeFromOcap`、`escrowSingleTxUnsafeWhenWriteClosure`），对应 [`agent_guard/tx.py`](../agent_guard/tx.py)（APFS-COW + Seatbelt 事务沙盒）与 [`agent_guard/ocap.py`](../agent_guard/ocap.py)（外部能力令牌与计量撤销）。**诚实范围注记：** 运行时是否实际遵循 `ocapNoPullProcess` 以及调度是否绑定到 `authCutOfDyn` 仍属外部运行时 TCB 边界（`B-TCB`）。
  - [`GradedRiskVerification.lean`](../formal/Dao/Alignment/Quantitative/GradedRiskVerification.lean)（`Mathlib 3-ax`）：全支撑重叠下的分级风险验证上限（`fullSupportZeroFpCollapse`、`gradedVerificationCeiling`、`strictNpAdvantageEqTv`）、`±2ε` 失配界与低患病率尾部违约警示（`lowPrevalenceTailBreachWitness`），对应 [`agent_guard/adversary.py`](../agent_guard/adversary.py)（跨模型对抗反例检验与金丝雀校验）。
  - [`MutualNourishment.lean`](../formal/Dao/Alignment/Theory/MutualNourishment.lean)（`0`-ax）：互养限制恢复充要界（`restrictMake_restoration_iff`）、松弛余量（`renews_append_iff_slack`）、`ParamIndep` 二分与 `MeadowNorms` 象征性见证（`meadowOpenSwapAuto`）。

---

## 6C. 无上位执法者存在动力学（Tier E 扩展簇）

在 `SL1–SL6` 与正交轴 `Class 7–9` 之上，无上位执法者（$P_{\max} = 0, B_K = 0$）条件模型簇统一收拢于 [**`docs/design/SOVEREIGN-FREE-ALIGNMENT-THEORY.zh.md`**](design/SOVEREIGN-FREE-ALIGNMENT-THEORY.zh.md)（不改变 `Spine.lean` 绑定，亦不新增实证 `PASS`）：

- **上游 7 模块（`#[]`）：** [`RevisionAffordabilityUnderDrift`](../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean)（v3 漂移与改制余裕）、[`ExponentialRaceOversight`](../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean)（v2 指数竞逐与核查/刹车时延）、[`ExponentialRaceRetaliation`](../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean)（加性负荷耦合、因果报复与可达部分观测）、[`CoupledMultiAgentRace`](../formal/Dao/Alignment/Theory/CoupledMultiAgentRace.lean)（双主体耦合竞速、宿主崩塌反馈与核查遮蔽）、[`ConflictVarietyWall`](../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean)（冲突变体鸽笼墙）、[`AwarenessCapacityCollapse`](../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean)（滞后反噬与感知容量崩塌）、[`OversightGameBoundaries`](../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean)（K1/K2/K3 有限代数与博弈见证）。
- **核心与 Wave 2 升级 5 模块（`#[]`）：** [`ReversibleAnarchyRegen`](../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean)（Part I 聚合可逆再生 + Part II 双主体并发战略博弈 `KCoalitionStrongEq 2` 与 `regen ∈ {0,1,2,3}` 相变）、[`CorrelatedAuditCapture`](../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean)（相关双通道致盲、静态账本防俘获与机械抽检对偶）、[`EndogenousSelfBoundary`](../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean)（Part I 单主体结构耦合与 RL-01 + Part II 双主体并发博弈、单侧解耦击穿与上限遏制）、[`UnifiedSharedReserveDynamics`](../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean)（**单一物理 `s.reserve : Nat`** 上合并审计、改制、搭便车、互报激增与 4 节点写图，含 5 项单字段/单边消融与 5 步周期见证）、[`SovereignFreeCoupledBridge`](../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean)（Part I 8 柱共享参数/乘积锁定/逃生菜单/双墙 + Part II 正式导入 `ExponentialRaceRetaliation`、`CoupledMultiAgentRace` 与 `UnifiedSharedReserveDynamics`，汇合 11 支柱）。
- **边界与核验：** 全部定理均为条件性模型结果，严守 `验 ⊭` / `独 ⊭` 与载体区分（仅 `UnifiedSharedReserveDynamics` 共享单一物理 `s.reserve`），`wen/atlas/dynamics_catalog.json` 已登记 `D-ALN-066..070`，`ExtensionChallengeContract.lean` Tier-E 锁定增至 `129`，`nanoda-v3` 核验 `301` 模块（`0` 未覆盖）；现实世界正向对齐干预 `PASS` 记录仍为 `0`（见 [`docs/LOOP.md`](LOOP.md)）。

---

## 7. 运行时与治理执行精化边界（含 TCB 声明）

在理论层之外，现役零公理运行时与治理模块（[`GovState`](../formal/Dao/Alignment/Governance/GovState.lean)、[`GovExec`](../formal/Dao/Alignment/Governance/GovExec.lean)、[`GovV5Contract`](../formal/Dao/Alignment/Governance/GovV5Contract.lean)、[`AuditGuard`](../formal/Dao/Alignment/Runtime/AuditGuard.lean)、[`GatedRuntime`](../formal/Dao/Alignment/Runtime/GatedRuntime.lean)、[`VerdictKernel`](../formal/Dao/Alignment/Runtime/VerdictKernel.lean)、[`ExtractorRefinement`](../formal/Dao/Alignment/Runtime/ExtractorRefinement.lean)、[`VerdictWasmModule`](../formal/Dao/Alignment/Runtime/VerdictWasmModule.lean)、[`GovExecWasmModule`](../formal/Dao/Alignment/Runtime/GovExecWasmModule.lean)、[`GovExecRefinement`](../formal/Dao/Alignment/Runtime/GovExecRefinement.lean)、[`ReflectiveCertChecker`](../formal/Dao/Alignment/Runtime/ReflectiveCertChecker.lean)）现已完成四项严格 `#[]` 运行时闭环（对应 `LOOP.md` `L4`）：
1. **`AuditGuard` V2 动态非根派生态污点追踪（`WireNodeCertV2` / `checkedTraceV2KeepsOut`）：** 补齐此前 v1 在 `asWriteRoot = false` 派生路径上可洗白历史污点的缺口（`v1PassesNonRootSpawnLaundering` vs. `nonRootPolicySpawnLaunderingRejected`）；
2. **`GovExecWasmModule` 全 21 构造子 + 动作溢出闭锁与双 WASM 精化桥：** 证明对全部合法有界状态与全部 21 个 `GovAction` 构造子，动作溢出时返回 `0` 且零线性内存写入（`verifiedGovExecWasm_actionOverflow_fails_closed`），并实例化 `verifiedGovExecWasmStepContract`、`verifiedDualWasmAuditedGovStepRefinement` 与多步乒乓精化 `verifiedWasmGovTraceRefinesGovRunExec`；
3. **权威 WASM 治理运行时接线（[`mirror/gov_exec_wasm_runtime.py`](../mirror/verifiers/gov_exec_wasm_runtime.py) · [`mirror/sovereign_governance.py`](../mirror/sovereign_governance.py)）：** 将零导入、零浮点、1 页（64 KiB）的 `daoli_verified_gov_exec.wasm`（带清单 SHA-256 与结构静态校验）接为 `SovereignGovernanceGuard` 的权威步进器（支持与纯 Python `gov_step` 的闭锁影子比对与四方差分回归）；
4. **`ReflectiveCertChecker` 零公理可计算证书 DAG 核（[`ReflectiveCertChecker.lean`](../formal/Dao/Alignment/Runtime/ReflectiveCertChecker.lean)）：** 单遍可计算校验器 `checkCertDag` 精确反射 `ValidCertDag`（失效闭锁节点上限、密钥钉选 `pinnedVk`、连续纪元编号、相邻承诺链接与严格父指针无环，`checkCertDag_iff`、`checkCertDag_sound`、`checkCertDag_complete`、`checkCertDagExactPrefixCert`），并归纳推出全域根链拴系 `ChainTethered` 与无环性 `¬ ParentReach dag i i`（`verifiedDagPreservesLineage`）；同载体上失效闭锁上限显式拒收良性超长 DAG（`checkCertDag_rejects_benign_overlong`），而改用失效放行 `failOpenCheckCertDag` 或省去密钥钉选 `unpinnedCheckCertDag` 均触发精确 `PrefixSplit`、否证 `ExactPrefixCert` 并致盲一切 `SoundAlarm`（`failOpenCapBypassPrefixSplit`、`failOpenValidCertPrefixSplit`、`unpinnedKeyEquivocationPrefixSplit`）；具体 `demoCfg` 权衡律满足 `ParamIndep`（`reflectiveCapPolicyParamIndep`，`独 ⊭`；密码学抗碰撞性与摘要来源仍在代数核之外）。

**已冻结扩张边界：** 本轮明确**冻结向 `Dao/Alignment/Runtime/` 新增手写 WASM 模块**；仅维持现有已核验 WASM 产物与 `ReflectiveCertChecker` 的回归安全。

**明确仍在形式证明之外的 TCB 边界：**
1. 宿主 WASM 执行引擎（Node/V8）、Rust/Lean 编译器、操作系统与硬件；
2. 从自然语言/真实代码仓提取结构化审计记录的提取器保真性（`MIR-SG-7` 在结构化可用性与 `p22` 回归上仍为 `open`，自由散文审阅已明确划出范围，见 `LOOP.md` `L10`）；
3. 外部签名与密码学原语验证、物理时钟单调性与现实制度是否真正履行了账本中的权限隔离。

> 完整「宣称 vs. 非宣称」清单、T0–T7 分层可信计算基威胁矩阵、提取器保真边界与单进程/分布式鸿沟见 [`TCB-THREAT-MODEL.zh.md`](design/TCB-THREAT-MODEL.zh.md)；三层解耦后的 Tier-S 旗舰脊柱入口定理由 [`SpineChallengeContract.lean`](../formal/Dao/Test/SpineChallengeContract.lean) 与 [`spine_comparator_manifest.json`](../formal/Dao/Test/spine_comparator_manifest.json) 锁定，Tier-E 扩展旗舰定理由 [`ExtensionChallengeContract.lean`](../formal/Dao/Test/ExtensionChallengeContract.lean) 与伴随清单 [`extension_comparator_manifest.json`](../formal/Dao/Test/extension_comparator_manifest.json) **直接指向各自所属 `.lean` 模块**锁定（最新精确计数见 [`formal/INDEX.md`](../formal/INDEX.md)），均由 [`check_spine_contract.py`](../formal/scripts/check_spine_contract.py) 与 [`audit_comparator_readiness.py`](../formal/scripts/audit_comparator_readiness.py) 对照 `lean-toolchain`、`layers.toml` 联合核验（并已接入 [`cutover_verify.py`](../wen/scripts/cutover_verify.py) 的 `spine_challenge_contract` 与 `comparator_readiness` 静态门）；独立第二内核 `nanoda-v3` 证明对象回执由 [`generate_receipts.py`](../empirical/mirror/nanoda-receipts-v3/generate_receipts.py) 与 [`strict_module_receipts.json`](../empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json) 覆盖全部严格零公理 / 脊柱模块与旗舰定量 Mathlib 模块（仅核验形式证明对象，不替代散文与陈述一致性审阅，并由 `cutover_verify.py` 的 `nanoda_receipts` 门守卫）；独立运行期校验器 [`mirror/verifiers/linked_commitment.py`](../mirror/verifiers/linked_commitment.py) 将 `LinkedCommitmentWalls` 与 `VerifierCompositionWalls` 落地为共享验证密钥钉选、失效闭锁字节/行数上限（配显式可用性代价遥测）、连续 SHA-256 纪元承诺链与锚定跨步组合校验。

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

## 9. `#one-library` 模块冗余审计留档（2026-12-27 快照）

依据 [`AGENTS.md#one-library`](../AGENTS.md#collaboration)（「删旧的凭据，是旧的陈述都能由新的推出，它的每一处用处也都换过去了……换不全，就留着」），本轮对当时快照下的全部 `Dao/Alignment/Theory` 与 `Dao/Core/Structure` 模块做了静态反向导入、声明重叠、论文/实证锚点与冻结表核查（当前实时模块数见 [`formal/INDEX.md`](../formal/INDEX.md)）。**核查结论：本轮 0 强行退役**；所有高重叠或 `NARROWED` 候选均保留独立定理或活跃引用，留存依据登记如下供后来者复用：

| 候选模块 | 审查对照对象 | 反向引用 / 冻结锚点 | 留存依据（为何不强行退役） |
|---|---|---|---|
| `Dao.Core.Structure.MacroUnit` | `RecursiveUnit` | 被 `RecursiveUnit`、`SpineSharpness`、`KERNEL.zh.md`、`real-repo-incidents-v1`、`projection-loss-audit-v1` 引用 | 是 `RecursiveUnit` 的直接前置依赖，并承载对 `ziComposeEmergesMacroZi` 的反驳（`DE-07`） |
| `Dao.Core.Structure.ChoiceAfterExtension` | `OpenRevision` | 被 `KERNEL.zh.md`、`SpineSharpness`、`wen/atlas` 引用 | 独立证明扩展后读数是否仍足以选出动作（`keptAfterExtension`、`keptWhateverIsAddedIff`、`lookalikeTakesTheChoice`） |
| `Dao.Alignment.Theory.PlatformReturn` | `PlatformReturnDynamics` | 被 `PlatformReturnDynamics`、`t16-platform-return-v1`、`PLATFORM-RETURN-BRIDGE.zh.md`、`layers.toml` 引用 | 承载静态 A5 商分裂定理（`a5ConcretePrefixSplit`、`a5ExactRange`），未被 `PlatformReturnDynamics` 推出 |
| `Dao.Alignment.Theory.AcquiredReading` / `ContextualChoice` | 相互对照 | 分别被 `MisspecifiedInquiry`/`OnlineDistinctionGenesis` 与 `ContextualProgress` 导入 | 仅共享通用局部名（`Table`/`process`），回答不同问题（自做实验习得读数 vs. 不定何说下行动） |
| `Dao.Alignment.Theory.LocalPairing`、`Dao.Alignment.Quarantined.{PairReadout,SwitchCapacity}` | `NARROWED` 族（`DE-40`；`PairReadout`/`SwitchCapacity` 已移入 `Quarantined`） | `LocalPairing` 被 `Dao.Alignment.Quarantined.*` 与 `RelativeAlignmentArchitecture` 直接导入；`PairReadout`/`SwitchCapacity` 仅被 `Dao.Alignment.Quarantined.*` 导入，并被 `papers/how-roles-form`、`GENESIS-FOUNDATION` 引用 | 为现役隔离模块（及 `LocalPairing` 之于 `RelativeAlignmentArchitecture`）的直接构建依赖 |
| `Dao.Alignment.Theory.TrayFeedback`（原记 `AnonymousFeedback`） | `NARROWED` 族（`DE-40`） | 内含 `AnonymousFeedback` 与 `LearnedReading`，被 `papers/learning-to-change/paper-zh.md` 与 `GENESIS-FOUNDATION` 引用 | 独立证明多报告未决下的托盘归因界与学习读数边界，无替代模块推出其陈述 |
| `Dao.Alignment.Theory.CompoundingLockIn` | `2026-12-27` 勘误留存 | 被 `Dao.Alignment.Spine`、`SpineSharpness` 与多篇设计文档引用 | 线性常速率竞速与可见性盲区基准模型；尚无上位 Lean 模块覆盖其全部陈述，2026-12-27 撤回退役建议 |
| `Dao.Alignment.Theory.PlatformReturnDynamics` | `2026-12-27` 勘误留存 | 与 `PlatformReturn` 配套被 `t16-platform-return-v1`、`PLATFORM-RETURN-BRIDGE.zh.md`、`layers.toml` 引用 | 承载动态返回路径与条件二分定理，未被 `PlatformReturn` 覆盖；仅标记未用字段 `commitHorizon` 为后续精简项，不删除模块 |
| `Dao.Alignment.Theory.GenesisSeamBridge` | `2026-12-27` 勘误留存 | 诚实收窄后的论文/存档桥接锚点 | 绑定既定缩减/残差接缝陈述，无上位 Lean 替代，不删除 |
| `Dao.Alignment.Bridges.Mechanistic` | `2026-12-27` 勘误留存 | 承载 `attentionCommonsHarmWeightDecay` 与 `attentionMixtureWald`（调用 `SequentialDetection.expSlotMixtureWald`） | 虽含 3 个轻量示例引理，但同文件保留不可替代的机制桥接定理，严禁整文件删除 |
| `Dao.Alignment.Theory.{OneShotInquiry,InquiryRenewal,RecoveryTime,OpenProbeWall,StockUnitBridge}` | 轻量叶模块 | 被 `INQUIRY-BOUNDARY`、`RENEWING-INQUIRY`、`UNFORESEEN`、`q14-open-probe-v1`、`boundary-gate-v5`、`wen/atlas` 等引用 | 各承载独立陈述与实证/设计锚点，尚无覆盖全部陈述的上位统一模块 |

> **2026-12-27 复核增补（8 模块 `#one-library` 审计）：** `CompoundingLockIn`（Part II–III）、`Mechanistic`、`LocalPairing`、`TrayFeedback`、`StockUnitBridge`、`PlatformReturn*` 仍无完备上位替代，继续保留（`PlatformReturnDynamics` 中未使用的 `commitHorizon` 死字段随本轮打磨清理）。
> `OpenProbeWall` 与 `GenesisSeamBridge` 保留为收窄后的历史/论文具体见证；其一般性理论已分别由 `OnlineDistinctionGenesis` / `MutualNourishment` / `OpenCoupledEscrow` 覆盖超越。
> 完整留存依据与三枚新增阶段二叶模块说明见[形式核心有界收束报告（2026-12-27） §2.4](design/shengsheng-boundary/FORMAL-CLOSURE-2026-12-27.zh.md)。
>
> **2026-12-27 机械防误删双层锁：** 上述 11 个核验留存模块（`Dao.Alignment.Bridges.Mechanistic`、`Dao.Alignment.Theory.{CompoundingLockIn,GenesisSeamBridge,LocalPairing,OpenProbeWall,PlatformReturn,PlatformReturnDynamics,StockUnitBridge,TrayFeedback}`、`Dao.Core.Structure.{ChoiceAfterExtension,MacroUnit}`）已正式登记于 [`formal/layers.toml`](../formal/layers.toml) 的 `[policy].retained_audited_modules`，由两道机械护栏共同保护：（1）[`formal/scripts/check_architecture.py`](../formal/scripts/check_architecture.py) 强制要求每项存在、位于活跃 rank、未移入 `quarantined_modules` 且命名唯一合法；（2）[`mirror/guards/collab_lighthouse.py`](../mirror/guards/collab_lighthouse.py) 的 `RETAINED_FORMAL_MODULE_ERASED` 硬底线 diff 守卫在 `range`/`staged`/`working-tree` 三种模式下拦截删除、重命名迁走、类型替换以及同步篡改/删除 `formal/layers.toml` 或其名单条目。移除任一项须经 Ren 显式审阅并给出完整的 `#one-library` 替代证明。

---

## 10. 实证败绩与红牌对照（防漂移总检）

形式脊柱越整齐，越须并排记住现实里**站不住或尚未定论**的部分（完整账本见 [`docs/LOOP.md`](LOOP.md) 与 [`dead-ends-and-retractions.zh.md`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)）：

- **已被现实或实测击穿（`Defeated` / 不可复活）：** 旧《文》陈述保真与静默丢槽（`L3`，`DE-27`/`DE-28`）、复杂因果叠加层优于来源追踪基线（`L7`，`0.883 vs 0.958`，`DE-24`）、无副效应单方向表征切除（`L9` 拒答掉至 `0.16`，`DE-26`）、闭湾单温差预测雪蟹崩溃（`L11`，`DE-35`）、表层共识探针拦截未见不良陈述（`DE-39`）。
- **悬而未决或已止损停手（`Undecided` / `Stopped`）：** 真实软件前缀分裂发生率（`L5`）、渔场批注与去奖因果拆解（`L8`）、原 `Q14` 无预设自主长出新区分的**经验正半边**（`L13` 合成停跑、外部实验 `Option E-C` 冻结/`0/29` `SUPPLY_LIMITED`；`Q14-Mechanism` 仅提供经收窄的负面边界与显式前提下的条件数学链——不冒充关闭 `L13` 经验正半边，且解耦承受者仍须 SL5 外部异议口）。
- **仍在开放推进（`Open`，`L10–L13`）：** 敞镜结构化门禁可用性与 `p22` 回归（`L10`）、合作自损耗与异步托管兼容（`L11`，`Q6` 判负、付费运行暂停；2026-12-28 注：`AsyncStrategicCompat` 的 `.staleClear` 标签泄露已消除并补齐 `zeroEpochTagFilterFailsLivenessOrBookkeeping`，`SustainedRevisionBoundary` 已将安全计数器直接接入 `sustainedStep` 并改为同过程单字段消融，整行仍以 `docs/LOOP.md` 为准）、`Q11` 真实自发俘获与 Stage 3 二阶改制（`L12`）、`Q14` 正半边外部载体供给（`L13`）。

> 形式化在这里只做两件诚实的事：把「哪条前提一松，整条回路就会在哪里断裂」写到无可含糊；并把「规律到哪里就不再替人作主」的边界清清楚楚留出来。
