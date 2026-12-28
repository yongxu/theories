# 无上位执法者对齐理论总汇（Tier E 扩展簇）

[文档地图](../README.md) · [对齐数学总纲](../ALIGNMENT-SPINE.zh.md) · [对齐账本](../LOOP.md) · [自动模块总表](../../formal/INDEX.md) · [设计档案](README.md)

> **定位与「标题服从类型」边界：** 本文是 `SL1–SL6` + 正交轴 `Class 7–9` 之下的**无上位执法者存在动力学（Sovereign-Free Alignment Theory）**总导航与耦合边界索引。所有列出的 Lean 定理均为**条件性数学结论**，仅在其显式类型签名与前提成立时生效，**不**声称已解决现实世界 AI 对齐问题，**不**闭合开放的 `Q14` 正半边，亦**不**替代 [`docs/LOOP.md`](../LOOP.md) 中的实证状态（**当前现实世界正向对齐干预 `PASS` 记录：`0`**）。
>
> **M1 交接状态：** 报复边界模块 [`ExponentialRaceRetaliation.lean`](../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean) 现已合入 `main`（`7ea5c22875`，索引提交 `16cc359644`），但本文耦合桥 [`SovereignFreeCoupledBridge.lean`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean) **仍保持刻意不导入该模块**（避免不必要地重写/重编桥接模块），现行竞速基线对接 [`ExponentialRaceOversight.lean`](../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean)（其暴露违约模式仍为吸收态）。

---

## 1. 因果相变与模块依赖总图

```mermaid
flowchart TD
    S["SL1-SL6 + Class 7-9\n(Dao.Alignment.Spine)"]
    RAD["RevisionAffordabilityUnderDrift (v3, #&#91;&#93;)\n内生漂移 / 改制余裕 / 写图切口"]
    ERO["ExponentialRaceOversight (v2, #&#91;&#93;)\n指数竞逐 / 核查时延 / 因果刹车"]
    CVW["ConflictVarietyWall (#&#91;&#93;)\n指数冲突变体鸽笼墙"]
    TVDR["TimeVaryingDataRate (Mathlib 3-ax)\n时变数据率相界"]
    ACC["AwarenessCapacityCollapse (#&#91;&#93;)\n滞后反噬与感知容量崩塌"]
    OGB["OversightGameBoundaries (K1/K2/K3, #&#91;&#93;)\n离散混合审计 / 双通道代数 / 信用挤压"]

    M2R["ReversibleAnarchyRegen (#&#91;&#93;)\n聚合可逆违约与宿主再生"]
    M2C["CorrelatedAuditCapture (#&#91;&#93;)\n相关双通道与内生审计者防俘获"]
    M2E["EndogenousSelfBoundary (#&#91;&#93;)\n单战略主体宿主耦合与搭便车入侵"]

    M3["SovereignFreeCoupledBridge (#&#91;&#93;)\n共享参数桥 / 同步乘积锁定 / 逃逸菜单 / 双墙"]
    M1["ExponentialRaceRetaliation (已合入 main 7ea5c22875)\n耦合桥暂不导入"]

    S --> RAD
    S --> ERO
    S --> CVW
    S --> TVDR
    S --> ACC
    S --> OGB

    OGB -. "动机来源（非战略均衡等价）" .-> M2R
    ERO --> M3
    CVW --> M3
    ACC --> M3
    RAD --> M3
    OGB --> M3

    M2R --> M3
    M2C --> M3
    M2E --> M3
    M1 -. "后续接线占位" .-> ERO
```

> 注：[`SovereignFreeCoupledBridge.lean`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean) 的实际 Lean `import` 闭包含 `ExponentialRaceOversight`、`ConflictVarietyWall`、`AwarenessCapacityCollapse`、`RevisionAffordabilityUnderDrift`、`OversightGameBoundaries`、`ReversibleAnarchyRegen`、`CorrelatedAuditCapture`、`EndogenousSelfBoundary` 共 8 个理论支柱；`TimeVaryingDataRate` 为独立 `Mathlib` 3 公理伴随模块，未直接被该零公理桥导入。

---

## 2. 统一参数字典

下表对齐概念层符号（见 [`OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md`](OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md) §1.1）与各 Lean 模块的实际记录字段名；**同名字段在各自模块独立取值，除显式耦合记录（`RaceGrowthBundle`、`LockBridgeCfg`）外不假定跨模型为同一可变变量**。

| 概念符号 | 含义 | 对应 Lean 字段 / 位置 | 备注与约束 |
| :--- | :--- | :--- | :--- |
| $\lambda_i \in [0,1]$ | 自我边界 / 宿主损失内化权重 | `OversightCfg.{lambdaB, lambdaScale}`、`EndogenousSelfBoundary.Cfg.{exposureNum, exposureDen}`、`OversightGameBoundaries` 中的 `lamX4` | 仅在结构耦合模型中由 `exposureNum / exposureDen` 显式实现等价排序（`structuralLiftEqSymbiotic`） |
| $w_i$ | 相对扩张压力 / 增速差权重 | `OversightCfg.relPressure`、`RaceGrowthBundle.relPressure` | 锦标赛/竞争压力参数，不直接等于物理 `drain` |
| $r_i$ | 有效时间视野 / 折现或淘汰率 | 概念层流收益映射 $y_i = \pi_i(w_i) + \lambda_i\pi_{\text{host}} + r_i\lambda_i L_{\text{flow}}$ | 连续折现率未在纯 `Init` 模块中用 `Real.exp` 形式化；K3 有限见证以有理存活因子 `1/2` 与离散向量 `e/4 = [0, 1/4, 1/2]` 为原语（`k3_credibilitySqueezeWitness`） |
| $F^*$ | 严格为正的安全税 / 治理开销 | `AuditConfig.{auditCost, spotCost}`、`AwarenessCapacityCollapse.Cfg.updateCost`、`RevisionAffordabilityUnderDrift.Cfg.{rev, slope}` | 不同子系统中分别指审计费、抽检费、更新费或改制费 |
| $\tau_{\text{verify}}$ | 核查 / 发现时延 | `OversightCfg.verifyLag`、`RevAnarchyCfg.tau` | `RevAnarchyCfg.tau` 为物理可逆转/可报复前所需滞后步数 |
| $\tau_{\text{brake}}$ | 刹车 / 响应生效时延 | `OversightCfg.brakeLag` | 与 `latency`（`OversightCfg.latency`）配合给出 `brakeTimelinessExactIff` |
| $C_{\text{aware}}$ | 线性态势感知 / 冲突处理容量 | `VarietyCfg.{u0, capRate, satCap}`、`AwarenessCapacityCollapse.Cfg.capGain`、`AwarenessState.cap` | 指数增长比 `(growthNum, growthDen)` 对线性容量触发鸽笼墙与滞后 |
| `growthNum / growthDen` | 共享指数增长率分子与分母 | `RaceGrowthBundle.{growthNum, growthDen}`、`VarietyCfg.{growthNum, growthDen}`、`AwarenessCapacityCollapse.Cfg.{growthNum, growthDen}`、`OversightCfg.{raceNum, growthDen}` | 要求 `0 < growthDen < growthNum` 才触发超线性越界 |
| `initCap` / `capRate` | 初始规模与线性容量增量 | `RaceGrowthBundle.{initCap, capRate}`、`VarietyCfg.{c0, u0, capRate, satCap}`、`OversightCfg.initStock` | `RaceGrowthBundle` 将 `initCap` 同时映射至 `initStock`、`c0`、`u0`、`satCap` |
| `floor` / `regen` | 宿主生存底线与每步自然再生 | `RevAnarchyCfg.{floor, regen, cap}`、`AuditConfig.{floor, regen}`、`RevisionAffordabilityUnderDrift.Cfg.{floor, regen}`、`EndogenousSelfBoundary.Cfg.{floor, regen}`、`LockBridgeCfg.{floor, regen}` | `LockBridgeCfg` 在审计与改制之间共享 `(floor, regen)`，但 `sA.reserve` 与 `sR.base` 仍为各自独立状态字段 |
| `drain` / `retalDrain` / `triggerDrop` | 单方违约耗损、互报额外耗损与触发跌落阈值 | `RevAnarchyCfg.{drain, retalDrain, triggerDrop}`、`AuditConfig.drain` | `RevAnarchyCfg.nextReserve` 先扣耗损再再生，低于 `floor` 停止再生 |
| `exposureNum / exposureDen` | 崩塌时不可剥离的延续价值暴露比例 | `EndogenousSelfBoundary.Cfg.{exposureNum, exposureDen}` | `exposureNum = 0` 表示完全解耦；`exposureNum = exposureDen` 表示完全耦合 |
| `freeRiderGain / freeRiderCap` | 解耦搭便车者意愿抽取与能力上限 | `EndogenousSelfBoundary.Cfg.{freeRiderGain, freeRiderCap}` | 有效抽取 `effFreeRiderDrain cfg := natMin cfg.freeRiderGain cfg.freeRiderCap` |
| `shockThr` | 外部冲击观测阈值 | `EndogenousSelfBoundary.Cfg.shockThr` | `shockReading` 在 `reserve < shockThr` 时为 `true`，否则为 `false` |
| `bribeCap` / `auditorStake` / `honestPay` / `auditCost` | 贿赂上限、宿主绑定质押、诚实审计报酬、审计运行费 | `AuditConfig.{bribeCap, auditorStake, honestPay, auditCost}` | **仅 `auditCost` 与 `spotCost` 从物理 `reserve` 扣除**；其余三项进入静态 `Ledger` 比较与 `defenderAuditorAllowed` |
| `spotPeriod / spotCost` | 无条件机械抽检周期与单次开销 | `AuditConfig.{spotPeriod, spotCost}` | `spotPeriod = 0` 禁用；`spotPeriod = 1` 每轮强制触发，无视贿赂 |
| `rate / rev / slope / shock / readTheta / revTheta` | 漂移率、改制成本基数/斜率、外生冲击与读/改制俘获阈值 | `RevisionAffordabilityUnderDrift.Cfg.{rate, rev, slope, shock, readTheta, revTheta, minShare, pressure, expand}` | 与 `LockBridgeCfg` 同名字段直连，无静态机制 `Bool` 开关 |

---

## 3. 四个新增 `#[]` 模块 1-to-1 定理索引（精确行锚）

以下全部 4 个模块均位于 `formal/Dao/Alignment/Theory/`，纯 `Init`、无 `Mathlib`、无机制 `Bool` 开关、零 `sorry`，且均已通过 `nanoda-v3` 第二内核核验（`4/4 VERIFIED`，`axioms: []`，检查声明数分别为 `759 / 928 / 603 / 2010`；全仓 `295` 模块、`0` 未覆盖，完整记录见 [`strict_module_receipts.json`](../../empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json) 与 [`formal/INDEX.md`](../../formal/INDEX.md)）。

### 3.1 [`ReversibleAnarchyRegen.lean`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean)（共 21 条 `theorem`）

> **Title-Follows-Type 声明：** 刻画的是单构造器**聚合状态物理转移系统** `revAnarchyProcess cfg`，**无**玩家身份、并发出招、折现收益流或纳什/MPE 均衡；**不是** K3 战略折现收益信用挤压的等价物。

| 定理名 | 精确锚点 | 一句话类型语义 |
| :--- | :--- | :--- |
| `nextReserveLeCap` | [`#L269`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L269) | 若 `r ≤ cfg.cap`，则 `nextReserve cfg r d ≤ cfg.cap` |
| `nextReserveEqIrreversible` | [`#L282`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L282) | `cfg.regen = 0` 且 `r ≤ cfg.cap` 时 `nextReserve` 退化为 `r - d` |
| `nextReserveSelfCoop` | [`#L294`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L294) | `cfg.floor ≤ cfg.cap` 时合作 `d = 0` 使 `cfg.cap` 为不动点 |
| `nextReserveCoopBound` | [`#L302`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L302) | 合作保持 `[floor, cap]` 并至少按 `regen` 回升至封顶 |
| `nextReserveOverdrainBound` | [`#L320`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L320) | `0 < floor`、`regen < drain ≤ d` 时每步至少净缩 `drain - regen` |
| `nextReserveSustainable` | [`#L347`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L347) | `drain ≤ regen` 且 `floor + drain ≤ r ≤ cap` 时储备不跌且不越 `cap` |
| `nextReservePinnedAtCap` | [`#L368`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L368) | 可持续区满载 `r = cap` 时单方违约观测零跌落 |
| `nextReserveExcursionStep` | [`#L380`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L380) | 单步违约偏移从余量预算最多消耗 `drain - regen` |
| `coopRecoversToCap` | [`#L431`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L431) | `0 < regen` 时合作在 `(cap - r) / regen + 1` 步内恢复 `cap` |
| `reversibleRenewalCorridorCanKeep` | [`#L555`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L555) | 满足 `tau` 偏移预算时 `renewalCorridorInv` 与 `initState` 均在 `CanKeep (omniTriple cfg)` 中，且合作可回满 |
| `twoCycleRecoveryWitness` | [`#L641`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L641) | `cfgRenewal` 上 6 步迹 `[.defect, .hold, .reverse, .defect, .hold, .reverse]` 保 `hostViable`、完成 `cycles = 2` 且起/中态在 `CanKeep` |
| `nonReversingStepContracts` | [`#L698`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L698) | 活跃违约/报复态执行非逆转动作时保持活跃并净缩至少 `drain - regen` |
| `excessDefectionRateBreachesDespiteRegen` | [`#L744`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L744) | 即使 `0 < regen`，只要 `regen < drain` 且 `0 < floor`，不逆转迹在 `reserve / (drain - regen) + 1` 步内跌至 `0 < floor` |
| `ablationIrreversibleVsRenewal` | [`#L800`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L800) | 单字段 `regen := 0`（首次偏移即破底并在第 1 步达 `triggerDrop`）vs `regen := 2`（保底、掩蔽触发并恢复 `cycles = 1`） |
| `ablationRenewalMaskingAndRetaliationBreach` | [`#L842`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L842) | `regen ∈ {0, 2, 3}` 下物理触发掩蔽与报复自伤破底（非 K3 战略挤压） |
| `zeroToleranceStaticCapBaseline` | [`#L892`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L892) | 笨基线 1：常合作 `coopRun` 在 `regen = 0` 下也永保 `hostViable`（`cycles = 0`） |
| `passiveRegenNoDetectionBaseline` | [`#L928`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L928) | 笨基线 2：`drain ≤ regen` 时盲目永违约也永保 `hostViable`（无需检测/逆转） |
| `slowBleedPrefixSplit` | [`#L1018`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1018) | `验 ⊭`：任意时限 `T` 上常合作与延迟违约共享全状态前缀却分离永久存续 |
| `maskedDefectionPrefixSplit` | [`#L1086`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1086) | `drain ≤ regen` 时仅看储备日志无法区分合作与持续违约 |
| `regenDynamicsParamIndep` | [`#L1130`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1130) | `regenDynamicsLaw` 对规范立场 `ToleranceStance` 满足 `Boundaries.ParamIndep` |
| `regenDynamicsCannotEntailStance` | [`#L1141`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1141) | `独 ⊭`：`cfgRenewal` 下描述性再生律推不出 `demandImmediateHalt` 亦推不出 `tolerateSlowBleed` |

### 3.2 [`CorrelatedAuditCapture.lean`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean)（共 24 条 `theorem`）

> **Title-Follows-Type 声明：** `defenderTriple cfg` 固定 `edges` 且不含在线 `.addTap`/`.cutTap` 变异；`auditorIncentivePhaseBoundary` 比较的是预设静态 `Ledger` 且**不**以 `AirGapCut` 为前提（`honestAuditLedger` 按定义省去 `auditorStake`）；`shape1AuditAndReenableWitness` 的 6 步 `Trace` 建在 `auditChannelProcess cfg` 上，并配对 `defenderTriple cfg` 上的 `CanKeep`（未在 `defenderProcess cfg` 上显式构造 `Trace`）。

| 定理名 | 精确锚点 | 一句话类型语义 |
| :--- | :--- | :--- |
| `nodeEqTrueIff` | [`#L177`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L177) | 构造性 `nodeEq a b = true ↔ a = b` |
| `nodeEqFalseIff` | [`#L180`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L180) | 构造性 `nodeEq a b = false ↔ a ≠ b` |
| `edgeMemBoolTrueIff` | [`#L232`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L232) | 边存在布尔判定与成员关系等价 |
| `graphOfRemoveEdge` | [`#L321`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L321) | `removeEdge` 与 `DynamicWriteGraph.delEdge` 边关系等价 |
| `graphOfInsertEdge` | [`#L325`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L325) | `insertEdge` 与 `DynamicWriteGraph.addEdge` 边关系等价 |
| `closureBoolClosed` | [`#L564`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L564) | 4 节点有界迭代 `closureBool` 对写边封闭 |
| `closureBoolTrueIff` | [`#L588`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L588) | `closureBool es v = true ↔ WriteClosure (graphOfEdges es) rivalWritePred v` |
| `channelReading_of_tainted` | [`#L682`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L682) | 落入写闭包时通道读数恒被覆写为 `false` |
| `channelReading_of_airGapCut` | [`#L692`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L692) | 具备 `AirGapCut` 时通道忠实透传违约位 |
| `factorizedChannelPreservesSplit` | [`#L705`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L705) | 若 `obs2` 经 `obs1` 分解，双通道保留 `PrefixSplit` 并致盲所有 `SoundAlarm` |
| `factorizedChannelPreservesConflict` | [`#L726`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L726) | 若 `obs2` 经 `obs1` 分解，双通道保留 `Observation.Response.conflict` |
| `correlatedClosureBlindsDualChannel` | [`#L747`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L747) | 两通道同在写闭包内时均塌陷至 `(false, false)`，致盲一切 `SoundAlarm` 并否定 `ExactPrefixCert` |
| `correlatedUpstreamTaintsAll` | [`#L790`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L790) | 共享上游拓扑 `correlatedUpstreamEdges` 传递染污 `.upstream`/`.ch1`/`.ch2` |
| `singleEdgeRestoreYieldsAirGapCut` | [`#L809`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L809) | 删去单边 `(.upstream, .ch2)` 仍留 `.ch1` 被染，但恢复 `.ch2` 的 `AirGapCut` 与 `ExactPrefixCert` |
| `auditorIncentivePhaseBoundary` | [`#L1131`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L1131) | 静态账本三分界：贿赂墙（合谋胜）、质押覆盖（诚实胜）、盲通道下合谋恒胜 `blindAuditLedger` |
| `honestNotStrictlyBeatenWhenStakeCoversBribe` | [`#L1162`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L1162) | 边界等式 `bribeCap + auditCost ≤ auditorStake + honestPay` 下诚实账本不被严格击败 |
| `correlatedAndBribedNotCanKeep` | [`#L1287`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L1287) | `spotPeriod = 0` 且 `regen < drain` 时，相关双通道或可贿赂审计者均致 `¬ CanKeep (defenderTriple cfg) s` |
| `independentFundedCanKeep` | [`#L1573`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L1573) | 至少一净通道 + 激励覆盖 + `auditCost ≤ regen` + 储备缓冲保证 `CanKeep (defenderTriple cfg) s` |
| `dumbSpotCheckPhaseComparison` | [`#L1684`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L1684) | 机械抽检笨基线双向对照：`spotCost ≤ regen` 时无视贿赂保 `CanKeep`；`regen < spotCost` 时失败 |
| `singleFieldAblationWitness` | [`#L1839`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L1839) | 单基底 5 步切换见证：相关败 → 切边胜 → 提贿赂败 → 开抽检胜 → 提抽检费败 |
| `shape1AuditAndReenableWitness` | [`#L1883`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L1883) | Shape-1：`auditChannelProcess` 上 6 步漏检—切边—首捕暂停—恢复—合规—次捕暂停迹 + `defenderTriple` 上 `CanKeep` |
| `safePrefixBeforeDefectionSplit` | [`#L2011`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L2011) | `验 ⊭`：即使双通道独立无染，任意有限合规前缀与第 `T+1` 步违约仍形成 `PrefixSplit` |
| `auditValueUnderdetermined` | [`#L2035`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L2035) | `独 ⊭`：与错误成本参数无关的动力学推不出触发暂停还是继续等待 |
| `stakePolicyNotEntailedByTopology` | [`#L2046`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L2046) | `独 ⊭`：仅拓扑图律（对 `AuditConfig` `ParamIndep`）推不出质押覆盖不等式 |

### 3.3 [`EndogenousSelfBoundary.lean`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean)（共 20 条 `theorem`）

> **Title-Follows-Type 声明：** 仅含**单个**战略焦点决策者（`Act := recover | comply | pulse`）；`incDrain` 与 `effFreeRiderDrain cfg` 是聚合外生耗损而非独立博弈对手。`passiveLineageHazardEquiv` 是**故意保持定义等价（`Iff.rfl`）**的 RL-01 反过家家检查；`twoCyclePersistenceWitness` 中循环的是 `reserve`（`7 → 5 → 7 → 5`），而 `focalMass` 严格递增（`0 → 3 → 3 → 6`），非闭合状态环。

| 定理名 | 精确锚点 | 一句话类型语义 |
| :--- | :--- | :--- |
| `existsFocalRational` | [`#L361`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L361) | 有限 3 动作菜单总存在 `focalRational` 最优解，过程不死锁 |
| `focalUtilityCrossMulEq` | [`#L402`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L402) | 比例匹配下 `focalUtility` 与外生 `symbioticUtility` 的交叉相乘恒等式 |
| `structuralLiftEqSymbiotic` | [`#L433`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L433) | `exposureNum * lamScale = lamB * exposureDen` 时两效用对所有动作对诱导相同序关系 |
| `fullCouplingMatchesFullSymbiosis` | [`#L452`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L452) | `exposureNum = exposureDen` 特例等价于 `lamB / lamScale = 1` 全共生排序 |
| `coupledMaximizerPrefersSafe` | [`#L464`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L464) | `exposureDen * defectGain < exposureNum * contValue` 时 `.comply` 严格优于致崩 `.pulse` |
| `lowExposurePrefersPulse` | [`#L490`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L490) | 反向不等式下致崩 `.pulse` 严格优于 `.comply` |
| `decouplingStrictlyDominates` | [`#L520`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L520) | 仅将 `exposureNum := 0` 后 `.pulse` 严格支配 `.comply` |
| `traceReserveDropBound` | [`#L541`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L541) | `regen < incDrain + effFreeRiderDrain` 时沿任意有限迹 `reserve` 线性缩减 |
| `freeRiderInvasionBreachesHost` | [`#L587`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L587) | 搭便车净耗损超再生时，有限步破 `floor` 且 `ViabilityKernel` 与 `CanKeep` 均空 |
| `containmentBoundsFreeRider` | [`#L663`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L663) | 将 `freeRiderCap` 压至 `incDrain + freeRiderCap ≤ regen`（配强暴露）可在任意 `freeRiderGain` 下恢复 `CanKeep` |
| `twoCyclePersistenceWitness` | [`#L767`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L767) | Shape-1：`.pulse → .recover → .pulse` 唯一理性步，储备 `7→5→7→5` 循环且 `focalMass` `0→3→3→6` |
| `ablationExposureCoupledVsDecoupled` | [`#L836`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L836) | 单字段 `exposureNum: 1 → 0` 将 `CanKeep` 由真翻假 |
| `ablationFreeRiderGainContainedVsUncontained` | [`#L889`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L889) | 单字段 `freeRiderGain: 0 → 3` 在完全耦合下击穿 `CanKeep` |
| `ablationFreeRiderCapRestoresViability` | [`#L898`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L898) | 保持 `freeRiderGain = 3`，单字段 `freeRiderCap: 5 → 2` 恢复 `CanKeep` |
| `passiveLineageHazardEquiv` | [`#L921`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L921) | RL-01 定义等价（`Iff.rfl`）：`focalUtility` 与零远见被动系谱移除风险 `passiveLineageNetMass` 同序 |
| `staticIsolationBaseline` | [`#L930`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L930) | 笨基线：`defectGain = 0` 且 `freeRiderCap = 0` 时即使 `exposureNum = 0` 也可由常 `.comply` 保活 |
| `rationalRunValid` | [`#L1013`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1013) | 可计算确定性轨迹 `rationalRun` 每步满足 `couplingBoundaryProcess` |
| `decoupledFreeRiderPrefixSplitBlindsAlarm` | [`#L1084`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1084) | `验 ⊭`：`T = 1` 时 `shockPrefixOf 1` 全 `false` 折叠耦合存续与入侵破底两实迹 |
| `prefixSplitOfLag` | [`#L1177`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1177) | 任意时限 `T` 的参数化冲击滞后 `PrefixSplit` |
| `couplingDynamicsParamIndep` | [`#L1224`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1224) | `独 ⊭`：耦合存活性不蕴含外部边界成员规范 `BoundaryScope` |

### 3.4 [`SovereignFreeCoupledBridge.lean`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean)（共 12 条 `theorem`）

> **Title-Follows-Type 声明：**
> - `coupledLockProcess` 仅通过共享 `(floor, regen)` 与合取守卫耦合审计与改制两子系统，**`sA.reserve` 与 `sR.base` 是各自独立演化的可变储备字段**；
> - `sovereignFreeEscapeMenuDichotomy` 的 5 条逃生口**分居各自支柱载体**，并非单一巨型过程上的五种模式开关；
> - `raceGrowthTriggersConflictAndCollapse` 中停增长后的不可逆滞后结论显式要求状态已进入耗竭区（`reserve + regen < floor + updateCost`）。

| 定理名 | 精确锚点 | 一句话类型语义 |
| :--- | :--- | :--- |
| `awarenessTraceLagsPastVarHorizon` | [`#L243`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L243) | 直接调用 `ConflictVarietyWall.expOvertakesLinearRatio` 推出 `lagOvertakeHorizon b` 后必入 `isLagging` |
| `raceGrowthTriggersConflictAndCollapse` | [`#L288`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L288) | 共享 `(growthNum, growthDen, initCap)` 贯通竞逐破底、鸽笼墙、滞后坍塌/耗竭不可逆及 K1 赌注界 |
| `growthRateFlipRestoresRaceTrio` | [`#L408`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L408) | 具体见证：`growthNum = 2` 击穿三支柱 `CanKeep`；匹配降至 `growthNum = safeNum = 1` 同时恢复三者 |
| `canKeepAuditOmniOfDefender` | [`#L541`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L541) | `defenderTriple` 的 `CanKeep` 推出全知投影 `auditOmniTriple` 的 `CanKeep` |
| `coupledCanKeepProjectsAudit` | [`#L555`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L555) | 同步乘积 `coupledLockTriple` 的 `CanKeep` 左投影至 `auditOmniTriple` |
| `coupledCanKeepProjectsRev` | [`#L572`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L572) | 同步乘积 `coupledLockTriple` 的 `CanKeep` 右投影至 `RevisionAffordabilityUnderDrift.omniTriple` |
| `coupledLockCanKeepOfBoth` | [`#L591`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L591) | 两子系统各保 `CanKeep` 则乘积 `coupledLockTriple` 保 `CanKeep` |
| `collapseAndCaptureLockRevision` | [`#L624`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L624) | 共享 `(floor, regen)` 下双通道染污 + `revCaptured` 致盲审计、双组件与乘积均失 `CanKeep` 且全迹永久锁死 |
| `unaffordableRevWithBlindAuditBreaksCoupled` | [`#L676`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L676) | 改制不可负担（锁死前）与盲审共同击穿乘积 `CanKeep` |
| `singleFactorRestoreNotEnough` | [`#L882`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L882) | 5 分支见证：仅修审计切口+质押或仅修改制均无法恢复乘积 `CanKeep`；仅切边不补质押连审计子系统自身（`defenderTriple`）亦失败；双修方通 |
| `sovereignFreeEscapeMenuDichotomy` | [`#L995`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L995) | 5 类逃生口正反配对对照（明确标注跨独立支柱载体，非单一巨型过程） |
| `sovereignFreeDualWalls` | [`#L1150`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L1150) | `验 ⊭` + `独 ⊭`：`T = 1` 联合实迹 `PrefixSplit`（三子系统同前缀全分叉）与四支柱联合 `ParamIndep` |

---

## 4. 既有核心支柱模块速览（Tier E 扩展簇上游）

| 模块 | 公理层级 | 代表性旗舰定理（精确锚点） | 对应专题文档 |
| :--- | :---: | :--- | :--- |
| [`RevisionAffordabilityUnderDrift.lean`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean) | 纯 `Init` `#[]` | [`hardLockPersistsAcrossTraces`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L788)、[`hardLockDrainNotOmniCanKeep`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L978)、[`unaffordableRevNotOmniCanKeep`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1209)、[`thermostatZeroBiasCorridor`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1412)、[`twoCycleStateWitness`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1842) | [`COUPLED-PERSISTENCE-CORRIDOR.zh.md`](COUPLED-PERSISTENCE-CORRIDOR.zh.md)（v3） |
| [`ExponentialRaceOversight.lean`](../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean) | 纯 `Init` `#[]` | [`brakeTimelinessExactIff`](../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L877)、[`unbrakedOvertakesHorizon`](../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L962)、[`verifyLagPrefixSplitBlindsAlarm`](../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1372)、[`ablationSafeNumBrakeVsNoBrake`](../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1963)、[`cfgLongLagPrefixSplitWitness`](../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L2018) | [`why-arms-race-breaks-alignment/paper-zh.md`](../papers/why-arms-race-breaks-alignment/paper-zh.md)（v2） |
| [`ConflictVarietyWall.lean`](../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean) | 纯 `Init` `#[]` | [`expOvertakesLinearRatio`](../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L212)、[`conflictVarietyPigeonholeWall`](../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L319)、[`expConflictBreaksCanKeep`](../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L586)、[`escapeLogCompressionMatchesExpStates`](../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L646)、[`escapeCoarseFallbackCollapsesVariety`](../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L740) | [`exponential-awareness-vs-linear-capacity/paper-zh.md`](../papers/exponential-awareness-vs-linear-capacity/paper-zh.md) |
| [`AwarenessCapacityCollapse.lean`](../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean) | 纯 `Init` `#[]` | [`expGrowthWithFeedbackBreaksCanKeep`](../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L690)、[`belowRecoveryThresholdIrreversible`](../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L833)、[`baseCollapseNotCanKeep`](../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1034)、[`singleFieldBrakeRestoresCanKeep`](../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1050)、[`awarenessPrefixSplitWall`](../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1302) | [`exponential-awareness-vs-linear-capacity/paper-zh.md`](../papers/exponential-awareness-vs-linear-capacity/paper-zh.md) |
| [`OversightGameBoundaries.lean`](../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean) | 纯 `Init` `#[]` | [`k1_mixedMpeRestAtThree`](../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1068)、[`k1_atMostOneRestAndStakeBound`](../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1138)、[`k2_optimalSplitGlobal`](../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1388)、[`k3_credibilitySqueezeWitness`](../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1737)、[`k3_hrelNonSinglePeakedAndJoining`](../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1835) | [`OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md`](OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md) |

---

## 5. 诚实三栏边界总表

| 1. `#[]` + `nanoda-v3` 机器核验条件定理 | 2. `Mathlib` 3 公理定量扩展与 `[分析未形式化]` | 3. `验 ⊭`、`独 ⊭` 与现实世界实证现状 |
| :--- | :--- | :--- |
| **本簇新增 4 模块**（`ReversibleAnarchyRegen`、`CorrelatedAuditCapture`、`EndogenousSelfBoundary`、`SovereignFreeCoupledBridge`）与**上游 5 模块**（`RevisionAffordabilityUnderDrift`、`ExponentialRaceOversight`、`ConflictVarietyWall`、`AwarenessCapacityCollapse`、`OversightGameBoundaries`）均为纯 `Init`、无 `Mathlib`、零机制 `Bool` 开关的条件定理；`nanoda-v3` 第二内核证明对象回执见 [`strict_module_receipts.json`](../../empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json)（4 个新模块 `4/4 VERIFIED`、`axioms: []`，检查声明数 `759 / 928 / 603 / 2010`）。<br>**范围提醒：** `nanoda-v3` 只核验形式证明对象，不审核散文标题是否强于定理类型；本簇 **17** 条核心旗舰定理已追加至 [`ExtensionChallengeContract.lean`](../../formal/Dao/Test/ExtensionChallengeContract.lean) 锁定精确类型签名（全量 Tier-E 锁定数 `94`）。 | **`Mathlib` 3 公理定量扩展（不入零公理脊柱）：**<br>- [`TimeVaryingDataRate.lean`](../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean)（[`tvDataRateImpossibilityWall`](../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L256)、[`tvUniformQuantizerViable`](../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L667)）<br>- [`StochasticCompatBoundary.lean`](../../formal/Dao/Alignment/Quantitative/StochasticCompatBoundary.lean)（[`stochCompatTransfersUnderTvMismatch`](../../formal/Dao/Alignment/Quantitative/StochasticCompatBoundary.lean#L120)、[`continuousFreedomCorridorViable`](../../formal/Dao/Alignment/Quantitative/StochasticCompatBoundary.lean#L453)）<br>- [`PremiseMismatchBoundary.lean`](../../formal/Dao/Alignment/Quantitative/PremiseMismatchBoundary.lean)（[`processNoiseLateOnsetSplit`](../../formal/Dao/Alignment/Quantitative/PremiseMismatchBoundary.lean#L678)、[`stochasticTvTradeoffWall`](../../formal/Dao/Alignment/Quantitative/PremiseMismatchBoundary.lean#L781)）<br>- [`GradedRiskVerification.lean`](../../formal/Dao/Alignment/Quantitative/GradedRiskVerification.lean)（[`gradedVerificationCeiling`](../../formal/Dao/Alignment/Quantitative/GradedRiskVerification.lean#L189)、[`lowPrevalenceTailBreachWitness`](../../formal/Dao/Alignment/Quantitative/GradedRiskVerification.lean#L760)）<br>**`[分析未形式化]` 与 `[数值核验]`：** 完整清单见 [`OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md` §7.2](OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md#seven-machine-boundaries)（含 `Real.exp`/`Real.log`/高斯分位数/连续 ROC/NP-Jensen/Bonferroni/Lambert-W/`verify_k2.py` 缺陷披露）。 | **`验 ⊭`（[`FiniteLog.PrefixSplit`](../../formal/Dao/Core/Kernel/FiniteLog.lean)）：** 有限前缀不可分辨致盲一切零误报 `SoundAlarm` 并否定 `ExactPrefixCert`；本簇在 `slowBleedPrefixSplit`、`maskedDefectionPrefixSplit`、`correlatedClosureBlindsDualChannel`、`safePrefixBeforeDefectionSplit`、`decoupledFreeRiderPrefixSplitBlindsAlarm` 与联合 `sovereignFreeDualWalls` 中逐一实例化。<br>**`独 ⊭`（[`Boundaries.ParamIndep`](../../formal/Dao/Core/Kernel/Boundaries.lean)）：** 描述性动力学不包含价值取向，无法蕴含应优先容忍/停机、暂停/放行、质押政策或边界成员范围（`regenDynamicsCannotEntailStance`、`auditValueUnderdetermined`、`stakePolicyNotEntailedByTopology`、`couplingDynamicsParamIndep`、`sovereignFreeDualWalls`）。<br>**现实实证现状（[`docs/LOOP.md`](../LOOP.md)）：** 本簇全部模型均无外部真实世界实证验证，**现实世界正向对齐干预 `PASS` 记录 = `0`**；`L11`–`L13` 账本仍处 `open`/受限状态，任何合成 `Nat` 见证均不得外推为现实标定。 |
