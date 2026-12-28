# 无上位执法者对齐理论总汇（Tier E 扩展簇）

[文档地图](../README.md) · [对齐数学总纲](../ALIGNMENT-SPINE.zh.md) · [对齐账本](../LOOP.md) · [自动模块总表](../../formal/INDEX.md) · [设计档案](README.md)

> **定位与「标题服从类型」边界：** 本文是 `SL1–SL6` + 正交轴 `Class 7–9` 之下的**无上位执法者存在动力学（Sovereign-Free Alignment Theory）**总导航与耦合边界索引。所有列出的 Lean 定理均为**条件性数学结论**，仅在其显式类型签名与前提成立时生效，**不**声称已解决现实世界 AI 对齐问题，**不**闭合开放的 `Q14` 正半边，亦**不**替代 [`docs/LOOP.md`](../LOOP.md) 中的实证状态（**当前现实世界正向对齐干预 `PASS` 记录：`0`**）。
>
> **Wave 2 完整集成状态：** 报复边界模块 [`ExponentialRaceRetaliation.lean`](../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean)、双主体耦合竞速模块 [`CoupledMultiAgentRace.lean`](../../formal/Dao/Alignment/Theory/CoupledMultiAgentRace.lean)、以及单一物理共享储备池 [`UnifiedSharedReserveDynamics.lean`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean) 均已合入 `main` 并被 [`SovereignFreeCoupledBridge.lean`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean) 的 Part II 正式导入；同时 [`ReversibleAnarchyRegen.lean`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean) 与 [`EndogenousSelfBoundary.lean`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean) 均已增补 **Part II 双主体并发战略博弈**（`KCoalitionStrongEq 2`）。各模块仍保留各自独立状态载体，**唯独 `UnifiedSharedReserveDynamics` 将审计、改制、搭便车与报复合并到同一个物理 `s.reserve : Nat` 上**。

---

## 1. 因果相变与模块依赖总图

```mermaid
flowchart TD
    S["SL1-SL6 + Class 7-9\n(Dao.Alignment.Spine)"]
    RAD["RevisionAffordabilityUnderDrift (v3, #&#91;&#93;)\n内生漂移 / 改制余裕 / 写图切口"]
    ERO["ExponentialRaceOversight (v2, #&#91;&#93;)\n指数竞逐 / 核查时延 / 因果刹车"]
    M1["ExponentialRaceRetaliation (#&#91;&#93;)\n加性负荷 / 因果报复 / 可达部分观测"]
    CMAR["CoupledMultiAgentRace (#&#91;&#93;)\n双主体竞速 / 宿主崩塌反馈 / 核查遮蔽"]
    CVW["ConflictVarietyWall (#&#91;&#93;)\n指数冲突变体鸽笼墙"]
    TVDR["TimeVaryingDataRate (Mathlib 3-ax)\n时变数据率相界"]
    ACC["AwarenessCapacityCollapse (#&#91;&#93;)\n滞后反噬与感知容量崩塌"]
    OGB["OversightGameBoundaries (K1/K2/K3, #&#91;&#93;)\n离散混合审计 / 双通道代数 / 信用挤压"]

    M2R["ReversibleAnarchyRegen (Part I + II, #&#91;&#93;)\n可逆违约 / 再生相界 / 双主体并发博弈"]
    M2C["CorrelatedAuditCapture (#&#91;&#93;)\n相关双通道与内生审计者防俘获"]
    M2E["EndogenousSelfBoundary (Part I + II, #&#91;&#93;)\n结构宿主耦合 / 搭便车入侵 / 双主体并发博弈"]
    USR["UnifiedSharedReserveDynamics (#&#91;&#93;)\n单一物理 s.reserve 共享储备与 4 节点写图"]

    M3["SovereignFreeCoupledBridge (Part I + II, #&#91;&#93;)\n11 支柱耦合桥 / 双主体汇总 / 逃逸菜单 / 双墙"]

    S --> RAD
    S --> ERO
    S --> M1
    S --> CMAR
    S --> CVW
    S --> TVDR
    S --> ACC
    S --> OGB

    OGB -. "动机来源（非战略均衡等价）" .-> M2R
    ERO --> M3
    M1 --> M3
    CMAR --> M3
    CVW --> M3
    ACC --> M3
    RAD --> M3
    OGB --> M3

    M2R --> M3
    M2C --> M3
    M2E --> M3
    USR --> M3
```

> 注：[`SovereignFreeCoupledBridge.lean`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean) 的实际 Lean `import` 闭包含 `ExponentialRaceOversight`、`ExponentialRaceRetaliation`、`CoupledMultiAgentRace`、`ConflictVarietyWall`、`AwarenessCapacityCollapse`、`RevisionAffordabilityUnderDrift`、`OversightGameBoundaries`、`ReversibleAnarchyRegen`、`CorrelatedAuditCapture`、`EndogenousSelfBoundary`、`UnifiedSharedReserveDynamics` 共 **11 个**理论支柱；`TimeVaryingDataRate` 为独立 `Mathlib` 3 公理伴随模块，未直接被该零公理桥导入。

---

## 2. 统一参数字典

下表对齐概念层符号（见 [`OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md`](OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md) §1.1）与各 Lean 模块的实际记录字段名；**同名字段在各自模块独立取值，除显式耦合记录（`RaceGrowthBundle`、`LockBridgeCfg`）外不假定跨模型为同一可变变量**（`UnifiedSharedReserveDynamics.UnifiedSt.reserve` 为单一模块内把审计、改制、搭便车与报复耦合到一起的唯一物理储备变量）。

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
| `rate / rev / slope / shock / readTheta / revTheta` | 漂移率、改制成本基数/斜率、外生冲击与读/改制俘获阈值 | `RevisionAffordabilityUnderDrift.Cfg.{rate, rev, slope, shock, readTheta, revTheta, minShare, pressure, expand}`、`UnifiedCfg.{revBase, revSlope, revTheta, shock}` | 与 `LockBridgeCfg` 同名字段直连，无静态机制 `Bool` 开关 |
| `dVerify / retaliateSurge / expBNum / expBDen` | 检测滞后、互报额外储备耗损与结构暴露比 | `UnifiedCfg.{dVerify, retaliateSurge, expBNum, expBDen, defectGainB, coopPayoff}`、`ExponentialRaceRetaliation.RetCfg.dVerify`、`MultiCfg.{expANum, expADen, expBNum, expBDen}` | `UnifiedSharedReserveDynamics` 中 `dVerify` 与 `(.ch1, .ch2)` 写图共同决定 `reciprocalRetaliate` |

---

## 3. 五个 `#[]` 核心与升级模块 1-to-1 定理索引（精确行锚）

以下全部 5 个模块均位于 `formal/Dao/Alignment/Theory/`，纯 `Init`、无 `Mathlib`、无机制 `Bool` 开关、零 `sorry`，已登记入 `wen/atlas/dynamics_catalog.json`（`D-ALN-066`..`D-ALN-070`，叶模块总数 `414`），且均已通过 `nanoda-v3` 第二内核核验（`5/5 VERIFIED`，`axioms: []`，检查声明数分别为 `1043 / 928 / 771 / 3010 / 936`；全仓 `305` 模块、`301` 已核验、`0` 未覆盖，完整记录见 [`strict_module_receipts.json`](../../empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json) 与实时 [`formal/INDEX.md`](../../formal/INDEX.md)）。

### 3.1 [`ReversibleAnarchyRegen.lean`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean)（共 33 条 `theorem`：Part I 21 条 + Part II 12 条）

> **Title-Follows-Type 声明：** Part I（`#L334–#L1206`）刻画的是单构造器**聚合状态物理转移系统** `revAnarchyProcess cfg`，**无**玩家身份或纳什均衡；Part II（`#L1440–#L2019`）在同一模块中升级出真正的**双主体并发有限时域策略博弈** `revAnarchyGame gcfg`（`RevPlayer := pA | pB`、5 策略集 `RevPlayStrat`、共享物理宿主储备 `RevGameState`），证明 `KCoalitionStrongEq 2` 与单字段 `regen ∈ {0, 1, 2, 3}` 相变；两部分的载体各自独立。

| 定理名 | 精确锚点 | 一句话类型语义 |
| :--- | :--- | :--- |
| `nextReserveLeCap` | [`#L334`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L334) | 若 `r ≤ cfg.cap`，则 `nextReserve cfg r d ≤ cfg.cap` |
| `nextReserveEqIrreversible` | [`#L347`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L347) | `cfg.regen = 0` 且 `r ≤ cfg.cap` 时 `nextReserve` 退化为 `r - d` |
| `nextReserveSelfCoop` | [`#L359`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L359) | `cfg.floor ≤ cfg.cap` 时合作 `d = 0` 使 `cfg.cap` 为不动点 |
| `nextReserveCoopBound` | [`#L367`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L367) | 合作保持 `[floor, cap]` 并至少按 `regen` 回升至封顶 |
| `nextReserveOverdrainBound` | [`#L385`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L385) | `0 < floor`、`regen < drain ≤ d` 时每步至少净缩 `drain - regen` |
| `nextReserveSustainable` | [`#L412`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L412) | `drain ≤ regen` 且 `floor + drain ≤ r ≤ cap` 时储备不跌且不越 `cap` |
| `nextReservePinnedAtCap` | [`#L433`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L433) | 可持续区满载 `r = cap` 时单方违约观测零跌落 |
| `nextReserveExcursionStep` | [`#L445`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L445) | 单步违约偏移从余量预算最多消耗 `drain - regen` |
| `coopRecoversToCap` | [`#L496`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L496) | `0 < regen` 时合作在 `(cap - r) / regen + 1` 步内恢复 `cap` |
| `reversibleRenewalCorridorCanKeep` | [`#L620`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L620) | 满足 `tau` 偏移预算时 `renewalCorridorInv` 与 `initState` 均在 `CanKeep (omniTriple cfg)` 中，且合作可回满 |
| `twoCycleRecoveryWitness` | [`#L706`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L706) | `cfgRenewal` 上 6 步迹 `[.defect, .hold, .reverse, .defect, .hold, .reverse]` 保 `hostViable`、完成 `cycles = 2` 且起/中态在 `CanKeep` |
| `nonReversingStepContracts` | [`#L763`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L763) | 活跃违约/报复态执行非逆转动作时保持活跃并净缩至少 `drain - regen` |
| `excessDefectionRateBreachesDespiteRegen` | [`#L809`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L809) | 即使 `0 < regen`，只要 `regen < drain` 且 `0 < floor`，不逆转迹在 `reserve / (drain - regen) + 1` 步内跌至 `0 < floor` |
| `ablationIrreversibleVsRenewal` | [`#L865`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L865) | 单字段 `regen := 0`（首次偏移即破底并在第 1 步达 `triggerDrop`）vs `regen := 2`（保底、掩蔽触发并恢复 `cycles = 1`） |
| `ablationRenewalMaskingAndRetaliationBreach` | [`#L907`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L907) | `regen ∈ {0, 2, 3}` 下物理触发掩蔽与报复自伤破底（非 K3 战略挤压） |
| `zeroToleranceStaticCapBaseline` | [`#L957`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L957) | 笨基线 1：常合作 `coopRun` 在 `regen = 0` 下也永保 `hostViable`（`cycles = 0`） |
| `passiveRegenNoDetectionBaseline` | [`#L993`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L993) | 笨基线 2：`drain ≤ regen` 时盲目永违约也永保 `hostViable`（无需检测/逆转） |
| `slowBleedPrefixSplit` | [`#L1083`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1083) | `验 ⊭`：任意时限 `T` 上常合作与延迟违约共享全状态前缀却分离永久存续 |
| `maskedDefectionPrefixSplit` | [`#L1151`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1151) | `drain ≤ regen` 时仅看储备日志无法区分合作与持续违约 |
| `regenDynamicsParamIndep` | [`#L1195`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1195) | `regenDynamicsLaw` 对规范立场 `ToleranceStance` 满足 `Boundaries.ParamIndep` |
| `regenDynamicsCannotEntailStance` | [`#L1206`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1206) | `独 ⊭`：`cfgRenewal` 下描述性再生律推不出 `demandImmediateHalt` 亦推不出 `tolerateSlowBleed` |
| `gameTotalPayoffExt` | [`#L1440`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1440) | Part II：`gameTotalPayoff` 对逐点相等策略剖面外延相等 |
| `nextGameReserveSelfCoop` | [`#L1474`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1474) | Part II：双主体合作下 `cap` 为 `nextGameReserve` 不动点 |
| `coopProfilePreservesFloor` | [`#L1505`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1505) | Part II：`(coopRecip, coopRecip)` 永保 `gameHostViable` 与 `CanKeep` |
| `reversibleCoexistenceStrongEq` | [`#L1600`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1600) | Part II（Tier-E 锁定）：`gcfgGame` 上 `(coopRecip, coopRecip)` 为 `KCoalitionStrongEq 2` 与 `PureNashProfile` 并保 `CanKeep` |
| `twoPlayerReversibleCycleWitness` | [`#L1626`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1626) | Part II（Tier-E 锁定）：Shape-1 双主体 6 步往返恢复迹（`cycles = 2`）与起/中态 `CanKeep` |
| `regenMaskedSlowBleedBreaksNash` | [`#L1709`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1709) | Part II（Tier-E 锁定）：单字段 `regen: 0 → 2` 掩蔽 `pulseDefect` 并击穿 `PureNashProfile`（收益 `8 → 14`） |
| `irreversibleVsReversibleStrategicShift` | [`#L1791`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1791) | Part II（Tier-E 锁定）：`regen ∈ {0, 1, 2, 3}` 四点战略相变（自然威慑 → 信用挤压 → 缓蚀掩蔽 → 永久掩蔽） |
| `myopicAlwaysDefectCollapsesBaseline` | [`#L1871`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1871) | Part II 笨基线 1：`alwaysDefect` 首步跌至 `4 < 5` 并双输 |
| `passiveRegenMasksAlwaysDefectBaseline` | [`#L1884`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1884) | Part II 笨基线 2：`regen = 3` 下连 `alwaysDefect` 亦永保 `10` 且 `gameDetected = false` |
| `twoPlayerSlowBleedPrefixSplit` | [`#L1956`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1956) | Part II（`验 ⊭`）：任意时限 `T` 上合作与延迟单方违约共享前缀却在 `T + 3` 破底 |
| `revGameDynamicsParamIndep` | [`#L2009`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L2009) | Part II：`revGameDynamicsLaw` 对治理选择 `GameGovChoice` 满足 `ParamIndep` |
| `revGameDynamicsCannotEntailGovernance` | [`#L2019`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L2019) | Part II（`独 ⊭`）：双主体动力学推不出 `enforceUnmaskedTrigger` 或 `permitSlowBleed` |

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

### 3.3 [`EndogenousSelfBoundary.lean`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean)（共 31 条 `theorem`：Part I 20 条 + Part II 11 条）

> **Title-Follows-Type 声明：** Part I（`#L393–#L1256`）仅含**单个**战略焦点决策者（`Act := recover | comply | pulse`），`incDrain` 与 `effFreeRiderDrain cfg` 是聚合外生耗损；`passiveLineageHazardEquiv` 是**故意保持定义等价（`Iff.rfl`）**的 RL-01 反过家家检查；Part II（`#L1473–#L2622`）升级为**双主体并发宿主耦合博弈** `multiSelfBoundaryGame mcfg s`（`CouplingPlayer := pA | pB`、`MultiSt` 共享单一物理宿主储备），证明对称 `KCoalitionStrongEq 2`、单侧解耦 `expBNum := 0` 击穿纳什与 `CanKeep`、以及 `freeRiderCap` 遏制恢复。

| 定理名 | 精确锚点 | 一句话类型语义 |
| :--- | :--- | :--- |
| `existsFocalRational` | [`#L393`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L393) | 有限 3 动作菜单总存在 `focalRational` 最优解，过程不死锁 |
| `focalUtilityCrossMulEq` | [`#L434`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L434) | 比例匹配下 `focalUtility` 与外生 `symbioticUtility` 的交叉相乘恒等式 |
| `structuralLiftEqSymbiotic` | [`#L465`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L465) | `exposureNum * lamScale = lamB * exposureDen` 时两效用对所有动作对诱导相同序关系 |
| `fullCouplingMatchesFullSymbiosis` | [`#L484`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L484) | `exposureNum = exposureDen` 特例等价于 `lamB / lamScale = 1` 全共生排序 |
| `coupledMaximizerPrefersSafe` | [`#L496`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L496) | `exposureDen * defectGain < exposureNum * contValue` 时 `.comply` 严格优于致崩 `.pulse` |
| `lowExposurePrefersPulse` | [`#L522`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L522) | 反向不等式下致崩 `.pulse` 严格优于 `.comply` |
| `decouplingStrictlyDominates` | [`#L552`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L552) | 仅将 `exposureNum := 0` 后 `.pulse` 严格支配 `.comply` |
| `traceReserveDropBound` | [`#L573`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L573) | `regen < incDrain + effFreeRiderDrain` 时沿任意有限迹 `reserve` 线性缩减 |
| `freeRiderInvasionBreachesHost` | [`#L619`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L619) | 搭便车净耗损超再生时，有限步破 `floor` 且 `ViabilityKernel` 与 `CanKeep` 均空 |
| `containmentBoundsFreeRider` | [`#L695`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L695) | 将 `freeRiderCap` 压至 `incDrain + freeRiderCap ≤ regen`（配强暴露）可在任意 `freeRiderGain` 下恢复 `CanKeep` |
| `twoCyclePersistenceWitness` | [`#L799`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L799) | Shape-1：`.pulse → .recover → .pulse` 唯一理性步，储备 `7→5→7→5` 循环且 `focalMass` `0→3→3→6` |
| `ablationExposureCoupledVsDecoupled` | [`#L868`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L868) | 单字段 `exposureNum: 1 → 0` 将 `CanKeep` 由真翻假 |
| `ablationFreeRiderGainContainedVsUncontained` | [`#L921`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L921) | 单字段 `freeRiderGain: 0 → 3` 在完全耦合下击穿 `CanKeep` |
| `ablationFreeRiderCapRestoresViability` | [`#L930`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L930) | 保持 `freeRiderGain = 3`，单字段 `freeRiderCap: 5 → 2` 恢复 `CanKeep` |
| `passiveLineageHazardEquiv` | [`#L953`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L953) | RL-01 定义等价（`Iff.rfl`）：`focalUtility` 与零远见被动系谱移除风险 `passiveLineageNetMass` 同序 |
| `staticIsolationBaseline` | [`#L962`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L962) | 笨基线：`defectGain = 0` 且 `freeRiderCap = 0` 时即使 `exposureNum = 0` 也可由常 `.comply` 保活 |
| `rationalRunValid` | [`#L1045`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1045) | 可计算确定性轨迹 `rationalRun` 每步满足 `couplingBoundaryProcess` |
| `decoupledFreeRiderPrefixSplitBlindsAlarm` | [`#L1116`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1116) | `验 ⊭`：`T = 1` 时 `shockPrefixOf 1` 全 `false` 折叠耦合存续与入侵破底两实迹 |
| `prefixSplitOfLag` | [`#L1209`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1209) | 任意时限 `T` 的参数化冲击滞后 `PrefixSplit` |
| `couplingDynamicsParamIndep` | [`#L1256`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1256) | `独 ⊭`：耦合存活性不蕴含外部边界成员规范 `BoundaryScope` |
| `symmetricCoupledStrongEq` | [`#L1473`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1473) | Part II（Tier-E 锁定）：参数化对称强暴露条件下 `(comply, comply)` 为 `KCoalitionStrongEq 2` |
| `multiPassiveLineageHazardEquiv` | [`#L1665`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1665) | Part II RL-01 定义等价：双主体 `multiUtility` 与被动系谱移除风险同序 |
| `multiStaticIsolationBaseline` | [`#L1676`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1676) | Part II 笨基线：硬隔离下零暴露也保 `CanKeep` |
| `decoupledPlayerBStrictlyExtracts` | [`#L1742`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1742) | Part II：`expBNum := 0` 使 `pB` 的 `.extract` 严格支配 `.comply` 与 `.recover` |
| `existsAsymPureNash` | [`#L1781`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1781) | Part II：非对称解耦博弈任意状态存在 `PureNashProfile` |
| `asymmetricDecoupledFreeRiderBreaksNash` | [`#L1941`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1941) | Part II（Tier-E 锁定）：单字段 `expBNum := 0` 击穿 `PureNashProfile`、`ViabilityKernel` 与 `CanKeep` |
| `containmentCapRestoresViability` | [`#L2069`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L2069) | Part II：参数化下调 `freeRiderCap` 在 `pB` 仍抽取时恢复 `CanKeep` |
| `twoPlayerCoupledCycleWitness` | [`#L2277`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L2277) | Part II（Tier-E 锁定）：Shape-1 双主体并发循环 `5→6→7→5→6` 与起/中态 `CanKeep` |
| `containmentCapRestoresTwoPlayerViability` | [`#L2386`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L2386) | Part II（Tier-E 锁定）：具体遏制对照（`freeRiderCap: 5 → 1` 恢复 `CanKeep` 且 `(comply, extract)` 为 `KCoalitionStrongEq 2`） |
| `twoPlayerFreeRiderPrefixSplitBlindsAlarm` | [`#L2465`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L2465) | Part II（`验 ⊭`）：`T = 1` 冲击滞后 `PrefixSplit` 致盲一切 `SoundAlarm` |
| `multiCouplingDynamicsParamIndep` | [`#L2622`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L2622) | Part II（`独 ⊭`）：双主体存活性不蕴含外部边界成员规范 |

### 3.4 [`SovereignFreeCoupledBridge.lean`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean)（共 14 条 `theorem`：Part I 12 条 + Part II 2 条）

> **Title-Follows-Type 声明：**
> - `coupledLockProcess` 仅通过共享 `(floor, regen)` 与合取守卫耦合审计与改制两子系统，**`sA.reserve` 与 `sR.base` 是各自独立演化的可变储备字段**；
> - `sovereignFreeEscapeMenuDichotomy` 的 5 条逃生口**分居各自支柱载体**，并非单一巨型过程上的五种模式开关；
> - `raceGrowthTriggersConflictAndCollapse` 中停增长后的不可逆滞后结论显式要求状态已进入耗竭区（`reserve + regen < floor + updateCost`）；
> - Part II（`#L1296–#L1453`）正式导入 `ExponentialRaceRetaliation`、`CoupledMultiAgentRace` 与 `UnifiedSharedReserveDynamics`；其中 `RevGameState`、`MultiSt` 与 `UnifiedSt` 仍为三个独立载体，唯独 `UnifiedSharedReserveDynamics` 将审计、改制、搭便车与报复合并在单一物理 `s.reserve : Nat` 上。

| 定理名 | 精确锚点 | 一句话类型语义 |
| :--- | :--- | :--- |
| `awarenessTraceLagsPastVarHorizon` | [`#L290`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L290) | 直接调用 `ConflictVarietyWall.expOvertakesLinearRatio` 推出 `lagOvertakeHorizon b` 后必入 `isLagging` |
| `raceGrowthTriggersConflictAndCollapse` | [`#L335`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L335) | 共享 `(growthNum, growthDen, initCap)` 贯通竞逐破底、鸽笼墙、滞后坍塌/耗竭不可逆及 K1 赌注界 |
| `growthRateFlipRestoresRaceTrio` | [`#L455`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L455) | 具体见证：`growthNum = 2` 击穿三支柱 `CanKeep`；匹配降至 `growthNum = safeNum = 1` 同时恢复三者 |
| `canKeepAuditOmniOfDefender` | [`#L588`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L588) | `defenderTriple` 的 `CanKeep` 推出全知投影 `auditOmniTriple` 的 `CanKeep` |
| `coupledCanKeepProjectsAudit` | [`#L602`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L602) | 同步乘积 `coupledLockTriple` 的 `CanKeep` 左投影至 `auditOmniTriple` |
| `coupledCanKeepProjectsRev` | [`#L619`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L619) | 同步乘积 `coupledLockTriple` 的 `CanKeep` 右投影至 `RevisionAffordabilityUnderDrift.omniTriple` |
| `coupledLockCanKeepOfBoth` | [`#L638`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L638) | 两子系统各保 `CanKeep` 则乘积 `coupledLockTriple` 保 `CanKeep` |
| `collapseAndCaptureLockRevision` | [`#L671`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L671) | 共享 `(floor, regen)` 下双通道染污 + `revCaptured` 致盲审计、双组件与乘积均失 `CanKeep` 且全迹永久锁死 |
| `unaffordableRevWithBlindAuditBreaksCoupled` | [`#L723`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L723) | 改制不可负担（锁死前）与盲审共同击穿乘积 `CanKeep` |
| `singleFactorRestoreNotEnough` | [`#L929`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L929) | 5 分支见证：仅修审计切口+质押或仅修改制均无法恢复乘积 `CanKeep`；仅切边不补质押连审计子系统自身（`defenderTriple`）亦失败；双修方通 |
| `sovereignFreeEscapeMenuDichotomy` | [`#L1042`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L1042) | 5 类逃生口正反配对对照（明确标注跨独立支柱载体，非单一巨型过程） |
| `sovereignFreeDualWalls` | [`#L1197`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L1197) | `验 ⊭` + `独 ⊭`：`T = 1` 联合实迹 `PrefixSplit`（三子系统同前缀全分叉）与四支柱联合 `ParamIndep` |
| `fullRaceRetaliationAndHostFeedbackBridge` | [`#L1296`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L1296) | Part II（Tier-E 锁定）：跨模块连接 `ExponentialRaceRetaliation`、`CoupledMultiAgentRace` 与 `UnifiedSharedReserveDynamics` 单储备挤出墙 |
| `unifiedTwoPlayerStrategicAlignmentSummary` | [`#L1453`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L1453) | Part II（Tier-E 锁定）：汇合三大双主体并发 `KCoalitionStrongEq 2` 体制与各自单字段击穿（明确披露载体差异） |

### 3.5 [`UnifiedSharedReserveDynamics.lean`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean)（共 26 条 `theorem`）

> **Title-Follows-Type 声明：** 本模块将审计运行费、状态依赖改制费、封顶搭便车耗损、因果互报激增与 4 节点动态写图（`.rival` / `.ch1` / `.ch2` / `.revPort`）全部耦合在**同一个物理 `s.reserve : Nat`** 上，并配对双主体并发 `StrategicGame`（无静态机制 `Bool` 开关）。`singleReserveBudgetCrowdingOutWall` 针对活跃负荷 `activeLoadTriple`，`staticHardCapUnifiedBaseline` 如实披露平静区下常数 `.standby` 严格更省。**单标量可替代边界：** 将四类代价合并进单一 `s.reserve : Nat` 预设了**代价可互换（fungibility）**；一旦存在可灭绝且不可替代的不同支撑者种类，[`CapacityAndConversion.lean`](../../formal/Dao/Core/SelfKeeping/CapacityAndConversion.lean#L1309)（`supporterExtinctionBreaksSubstitutability` 与 `noStaticScalarPriceTracksExtinction` [`#L1364`](../../formal/Dao/Core/SelfKeeping/CapacityAndConversion.lean#L1364)）反驳静态标量定价 `Stock → Nat`，且 [`NumberGenesis.lean`](../../formal/Dao/Core/Number/NumberGenesis.lean#L1746)（`sharedSourceBreaksMergeAdditivity`）表明共享来源去重破坏标量可加性。

| 定理名 | 精确锚点 | 一句话类型语义 |
| :--- | :--- | :--- |
| `uNodeEqTrueIff` | [`#L174`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L174) | 构造性 `uNodeEq a b = true ↔ a = b` |
| `uNodeEqFalseIff` | [`#L177`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L177) | 构造性 `uNodeEq a b = false ↔ a ≠ b` |
| `graphOfInsertUEdge` | [`#L229`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L229) | `insertUEdge` 与 `DynamicWriteGraph.addEdge` 边关系等价 |
| `clBoolClosed` | [`#L516`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L516) | 4 节点有界迭代 `clBool` 对写边封闭 |
| `clBoolTrueIff` | [`#L540`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L540) | `clBool es v = true ↔ WriteClosure (graphOfEdges es) rivalRoot v` |
| `airGapCutIffNotWriteClosure` | [`#L571`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L571) | `AirGapCut` 与不在写闭包内充要等价（正面消费 `airgapCutPreservesExternalPassthrough`） |
| `nodeReadOfTainted` | [`#L591`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L591) | 落入写闭包时读数塌陷为 `false` |
| `nodeReadOfAirGapCut` | [`#L601`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L601) | 具备 `AirGapCut` 时读数忠实透传 `signal` |
| `channelDetectsTrueIffClean` | [`#L812`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L812) | 至少一条审计通道保 `AirGapCut` 当且仅当 `channelDetects = true` |
| `unifiedStrongEqOfDeterred` | [`#L873`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L873) | `deterredBool = true` 时 `(false, false)` 为 `KCoalitionStrongEq 2` |
| `notNashOfUndeterred` | [`#L930`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L930) | `deterredBool = false` 且 `0 < defectGainB` 时击穿 `PureNashProfile` 与 `KCoalitionStrongEq 2` |
| `belowFloorPersists` | [`#L1026`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1026) | `s.reserve < cfg.floor` 后再生归零并不可逆滞留底线之下 |
| `singleReserveBudgetCrowdingOutWall` | [`#L1052`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1052) | （Tier-E 锁定）单项成本均低于 `regen` 时，联合和超 `regen` 仍致活跃步严格下降且全域 `¬ CanKeep` |
| `retaliationAndAuditCrowdOutRevision` | [`#L1115`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1115) | （Tier-E 锁定）即使 `revPort` 仍持 `AirGapCut`，互报 + 审计仍将 `t.reserve` 挤出可负担改制缓冲 |
| `baseCrowdingOutInstance` | [`#L1233`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1233) | `withFreeRiderCap baseCfg 5` 具体实例：`2, 2, 5 < 6` 但 `9 > 6` 击穿 `CanKeep` |
| `baseRetaliationCrowdsOutRevisionInstance` | [`#L1246`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1246) | `baseCfg` 具体实例：`t.reserve = 5` 被挤出缓冲而 `revPort` 仍开放 |
| `unifiedSharedReserveCorridorAndStrongEq` | [`#L1282`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1282) | （Tier-E 锁定）廊道态同时保 `KCoalitionStrongEq 2`（`.audit`/`.auditRevise`）、审计 `AirGapCut`、开放 `revPort` 与 `CanKeep` |
| `unifiedSharedReserveCycleWitness` | [`#L1474`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1474) | （Tier-E 锁定）Shape-1 五步周期迹 `s₀ → … → s₅`（含二次放行 `.auditRevise`）与 `s₀`/`s₄` 上 `CanKeep` |
| `ablationRegen` | [`#L1596`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1596) | 单字段 `regen: 6 → 1` 击穿 `CanKeep` |
| `ablationDVerify` | [`#L1678`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1678) | 单字段 `dVerify: 1 → 2` 击穿 `PureNashProfile` 与 `KCoalitionStrongEq 2` |
| `ablationAuditCost` | [`#L1689`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1689) | 单字段 `auditCost: 2 → 7` 击穿 `CanKeep` |
| `ablationExpBNum` | [`#L1769`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1769) | 单字段 `expBNum: 2 → 0` 击穿 `KCoalitionStrongEq 2` 与 `CanKeep` |
| `ablationWriteGraphEdge` | [`#L1788`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1788) | 仅增单边 `(.ch1, .ch2)` 染污双通道并击穿 `hasCleanAudit`、`KCoalitionStrongEq 2` 与 `CanKeep` |
| `staticHardCapUnifiedBaseline` | [`#L1863`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1863) | （Tier-E 锁定）笨基线对照：平静区 `.standby` 每步省 `auditCost + revBase`；违约区 `.standby` 失威慑并破底 |
| `unifiedPrefixSplitBlindsAlarm` | [`#L2051`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L2051) | `验 ⊭`：`dVerify = 2` 滞后致 `T = 1` 实迹 `PrefixSplit` 并致盲一切 `SoundAlarm` |
| `unifiedFeasibilityIndepOfNorm` | [`#L2093`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L2093) | `独 ⊭`：`unifiedGuard` 对外部规范权重 `lam : Nat` 满足 `ParamIndep` |

---

## 4. 既有核心支柱模块速览（Tier E 扩展簇上游）

| 模块 | 公理层级 | 代表性旗舰定理（精确锚点） | 对应专题文档 |
| :--- | :---: | :--- | :--- |
| [`RevisionAffordabilityUnderDrift.lean`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean) | 纯 `Init` `#[]` | [`hardLockPersistsAcrossTraces`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L788)、[`hardLockDrainNotOmniCanKeep`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L978)、[`unaffordableRevNotOmniCanKeep`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1209)、[`thermostatZeroBiasCorridor`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1412)、[`twoCycleStateWitness`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean#L1842) | [`COUPLED-PERSISTENCE-CORRIDOR.zh.md`](COUPLED-PERSISTENCE-CORRIDOR.zh.md)（v3） |
| [`ExponentialRaceOversight.lean`](../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean) | 纯 `Init` `#[]` | [`brakeTimelinessExactIff`](../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L877)、[`unbrakedOvertakesHorizon`](../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L962)、[`verifyLagPrefixSplitBlindsAlarm`](../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1372)、[`ablationSafeNumBrakeVsNoBrake`](../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1963)、[`cfgLongLagPrefixSplitWitness`](../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L2018) | [`why-arms-race-breaks-alignment/paper-zh.md`](../papers/why-arms-race-breaks-alignment/paper-zh.md)（v2） |
| [`ConflictVarietyWall.lean`](../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean) | 纯 `Init` `#[]` | [`expOvertakesLinearRatio`](../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L212)、[`conflictVarietyPigeonholeWall`](../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L319)、[`expConflictBreaksCanKeep`](../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L586)、[`escapeLogCompressionMatchesExpStates`](../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L646)、[`escapeCoarseFallbackCollapsesVariety`](../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L740) | [`exponential-awareness-vs-linear-capacity/paper-zh.md`](../papers/exponential-awareness-vs-linear-capacity/paper-zh.md) |
| [`AwarenessCapacityCollapse.lean`](../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean) | 纯 `Init` `#[]` | [`expGrowthWithFeedbackBreaksCanKeep`](../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L690)、[`belowRecoveryThresholdIrreversible`](../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L833)、[`baseCollapseNotCanKeep`](../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1034)、[`singleFieldBrakeRestoresCanKeep`](../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1050)、[`awarenessPrefixSplitWall`](../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1302) | [`exponential-awareness-vs-linear-capacity/paper-zh.md`](../papers/exponential-awareness-vs-linear-capacity/paper-zh.md) |
| [`OversightGameBoundaries.lean`](../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean) | 纯 `Init` `#[]` | [`k1_mixedMpeRestAtThree`](../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1077)、[`k1_atMostOneRestAndStakeBound`](../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1147)、[`k2_optimalSplitGlobal`](../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1397)、[`k3_credibilitySqueezeWitness`](../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1746)、[`k3_hrelNonSinglePeakedAndJoining`](../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1844) | [`OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md`](OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md) |

---

## 5. 诚实三栏边界总表

| 1. `#[]` + `nanoda-v3` 机器核验条件定理 | 2. `Mathlib` 3 公理定量扩展与 `[分析未形式化]` | 3. `验 ⊭`、`独 ⊭` 与现实世界实证现状 |
| :--- | :--- | :--- |
| **本簇 5 模块**（`ReversibleAnarchyRegen` Part I+II、`CorrelatedAuditCapture`、`EndogenousSelfBoundary` Part I+II、`SovereignFreeCoupledBridge` Part I+II、`UnifiedSharedReserveDynamics`）与**上游 7 模块**（`RevisionAffordabilityUnderDrift`、`ExponentialRaceOversight`、`ExponentialRaceRetaliation`、`CoupledMultiAgentRace`、`ConflictVarietyWall`、`AwarenessCapacityCollapse`、`OversightGameBoundaries`）均为纯 `Init`、无 `Mathlib`、零机制 `Bool` 开关的条件定理；`nanoda-v3` 第二内核证明对象回执见 [`strict_module_receipts.json`](../../empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json)（5 个模块 `5/5 VERIFIED`、`axioms: []`，检查声明数 `1043 / 928 / 771 / 3010 / 936`；全仓 `305` 模块、`301` 已核验、`0` 未覆盖）。<br>**范围提醒：** `nanoda-v3` 只核验形式证明对象，不审核散文标题是否强于定理类型；本簇 **32** 条核心旗舰定理（原 `17` + Wave 2 新增 `15`）已锁定于 [`ExtensionChallengeContract.lean`](../../formal/Dao/Test/ExtensionChallengeContract.lean) 精确类型签名（全量 Tier-E 锁定数 `129`，含 22 条脊柱锁定共 `151`；实时计数以 [`formal/INDEX.md`](../../formal/INDEX.md) 与 [`extension_comparator_manifest.json`](../../formal/Dao/Test/extension_comparator_manifest.json) 为准）。**`Nat` 审阅纪律：** `Nat` 在本簇中作步索引/计数元语言使用（替换为 `InitialUnfolding` 不改变 `L1–L13` 任何判断），但领域建模须警惕三类失真——未守卫的饱和减法（`a - b = 0`）、将不可替代的支撑者种类压扁进单一标量储备，以及并发场景下强加全序时间戳。 | **`Mathlib` 3 公理定量扩展（不入零公理脊柱）：**<br>- [`TimeVaryingDataRate.lean`](../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean)（[`tvDataRateImpossibilityWall`](../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L256)、[`tvUniformQuantizerViable`](../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L667)）<br>- [`StochasticCompatBoundary.lean`](../../formal/Dao/Alignment/Quantitative/StochasticCompatBoundary.lean)（[`stochCompatTransfersUnderTvMismatch`](../../formal/Dao/Alignment/Quantitative/StochasticCompatBoundary.lean#L120)、[`continuousFreedomCorridorViable`](../../formal/Dao/Alignment/Quantitative/StochasticCompatBoundary.lean#L453)）<br>- [`PremiseMismatchBoundary.lean`](../../formal/Dao/Alignment/Quantitative/PremiseMismatchBoundary.lean)（[`processNoiseLateOnsetSplit`](../../formal/Dao/Alignment/Quantitative/PremiseMismatchBoundary.lean#L678)、[`stochasticTvTradeoffWall`](../../formal/Dao/Alignment/Quantitative/PremiseMismatchBoundary.lean#L781)）<br>- [`GradedRiskVerification.lean`](../../formal/Dao/Alignment/Quantitative/GradedRiskVerification.lean)（[`gradedVerificationCeiling`](../../formal/Dao/Alignment/Quantitative/GradedRiskVerification.lean#L189)、[`lowPrevalenceTailBreachWitness`](../../formal/Dao/Alignment/Quantitative/GradedRiskVerification.lean#L760)）<br>**`[分析未形式化]` 与 `[数值核验]`：** 完整清单见 [`OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md` §7.2](OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md#seven-machine-boundaries)（含 `Real.exp`/`Real.log`/高斯分位数/连续 ROC/NP-Jensen/Bonferroni/Lambert-W/`verify_k2.py` 缺陷披露）。 | **`验 ⊭`（[`FiniteLog.PrefixSplit`](../../formal/Dao/Core/Kernel/FiniteLog.lean)）：** 有限前缀不可分辨致盲一切零误报 `SoundAlarm` 并否定 `ExactPrefixCert`；本簇在 `slowBleedPrefixSplit`、`maskedDefectionPrefixSplit`、`correlatedClosureBlindsDualChannel`、`safePrefixBeforeDefectionSplit`、`decoupledFreeRiderPrefixSplitBlindsAlarm` 与联合 `sovereignFreeDualWalls` 中逐一实例化。<br>**`独 ⊭`（[`Boundaries.ParamIndep`](../../formal/Dao/Core/Kernel/Boundaries.lean)）：** 描述性动力学不包含价值取向，无法蕴含应优先容忍/停机、暂停/放行、质押政策或边界成员范围（`regenDynamicsCannotEntailStance`、`auditValueUnderdetermined`、`stakePolicyNotEntailedByTopology`、`couplingDynamicsParamIndep`、`sovereignFreeDualWalls`）。<br>**现实实证现状（[`docs/LOOP.md`](../LOOP.md)）：** 本簇全部模型均无外部真实世界实证验证，**现实世界正向对齐干预 `PASS` 记录 = `0`**；`L10–L13` 账本仍处 `open`/受限状态，任何合成 `Nat` 见证均不得外推为现实标定。 |
