# 无上位执法者对齐理论总汇（Tier E 扩展簇）

[文档地图](../README.md) · [对齐数学总纲](../ALIGNMENT-SPINE.zh.md) · [对齐账本](../LOOP.md) · [自动模块总表](../../formal/INDEX.md) · [设计档案](README.md)

> **定位与「标题服从类型」边界：** 本文是 `SL1–SL6` + 正交轴 `Class 7–9` 之下的**无上位执法者存在动力学（Sovereign-Free Alignment Theory）**总导航与耦合边界索引。所有列出的 Lean 定理均为**条件性数学结论**，仅在其显式类型签名与前提成立时生效，**不**声称已解决现实世界 AI 对齐问题，**不**闭合开放的 `Q14` 正半边，亦**不**替代 [`docs/LOOP.md`](../LOOP.md) 中的实证状态（**当前现实世界正向对齐干预 `PASS` 记录：`0`**）。
>
> **Wave 3 完整集成与公理化内核收束状态：** 在既有 11 支柱与 Wave 2 升级基础上，现已合入四个新模块并在同一张总图中收拢：
> - **公理化统一内核（纯 `Init` `#[]`）：** [`SovereignFreeCore.lean`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean) 抽出四轴最小内核 `SharedSubstrateCore`（`SubstrateBudget` / `ChannelGraph` / `LagExcursion` / `AuditIncentives` + `ExposureParams`），证明 5 条主定理（`master*`）与规范欠定律，并在 **6 个具体支柱模块**上直接特化复现核心墙（符合工作原则 4「让更深的理解简化已有的工作」）；
> - **符号化相界（纯 `Init` `#[]`）：** [`ParametricSharedReservePhase.lean`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean) 将 `UnifiedSharedReserveDynamics` 与 `ReversibleAnarchyRegen` 从具体数字见证提升为全参数符号化 `↔` 相界、5 项单字段翻转与 `FiniteLog`/`ParamIndep` 双墙；
> - **任意 $N$ 玩家动态博弈与混合审计（纯 `Init` `#[]`）：** [`NPlayerDynamicAnarchy.lean`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean) 推广至任意有限 `n ≥ 2` 玩家折现触发均衡、滞后毁均衡与交叉相乘 `ProbQ` 混合抽检均衡；
> - **含噪定量伴随（`Mathlib` 3-ax，不入 Tier-E 零公理锁与 `nanoda-v3`）：** [`NoisySharedReservePhase.lean`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean) 将共享储备廊道推广到实值含误报率 `α`、漏报率 `β` 与相关噪声压缩。
> - **载体区分声明：** 各支柱仍保留各自独立状态载体，**唯独 [`UnifiedSharedReserveDynamics.lean`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean) 将审计、改制、搭便车与报复合并到同一个物理 `s.reserve : Nat` 上**。[`EndogenousSelfBoundary.lean`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean)（现 `55` 条 `theorem`）与 [`UnifiedSharedReserveDynamics.lean`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean)（现 `50` 条 `theorem`）的 `nanoda-v3` 回执已随本轮刷新至当前源码（与 `SovereignFreeCoupledBridge` Part III `checked=3782` 一起保持 `VERIFIED`）。

---

## 0. 公理化统一内核：[`SovereignFreeCore.lean`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean)（Principle 4 收束）

> **Title-Follows-Type 声明：** `SharedSubstrateCore` 是抽象四轴载体（无静态机制 `Bool` 开关，纯 `Init` `#[]`，`nanoda-v3` `VERIFIED`、`checked=1373`），证明跨模块共有的条件结构壁垒。**它不推导物理隔离切口、质押、能力上限或再生率如何在现实中建成**；`symbioticUtilityMatch` 还显式披露：仅凭合作行为无法区分内在共生偏好与结构暴露耦合。

**四轴记录结构：**
- **Axis A (`SubstrateBudget`, [`#L259`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L259))：** 共享标量库存 `stock`、正底线 `floor`、再生上限 `regen`、可加耗损清单 `drains` 与单步界 `stepBound`（经 `toTriple` [`#L270`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L270) 构造 `OneOperator.Triple`）。
- **Axis B (`ChannelGraph`, [`#L278`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L278))：** 有向写图 `graph`、染污源谓词 `taint`、锚点 `anchor` 及读写分离读出 `read`（`AirGapCut` 保透传 `channelGraphPassthrough` [`#L287`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L287) vs. `WriteClosure` 塌陷至 `false`）。
- **Axis C (`LagExcursion`, [`#L292`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L292))：** 离散储备、底线、净耗损与检测滞后 `detectLag`。
- **Axis D (`AuditIncentives`, [`#L301`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L301) & `ExposureParams`, [`#L330`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L330))：** 内生审计激励账本（`honestLedger`/`colludeLedger`/`standbyLedger` [`#L317–#L325`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L317)）与双主体交叉相乘结构暴露博弈（`exposureGame` [`#L363`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L363)，零除法）。
- **统一记录：** `SharedSubstrateCore` [`#L378`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L378) 将四轴合并并对齐 `regenEq`、`floorEq`。

| 定理名 | 精确锚点 | 一句话类型语义 |
| :--- | :--- | :--- |
| `budgetTraceUpperBound` | [`#L391`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L391) | 任意 `SubstrateBudget` 迹上净耗损超再生时的线性上界折叠 |
| `masterBudgetCrowdingOutWall` | [`#L421`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L421) | （Tier-E 锁定）主定律 1：`regen < listSum drains` 时每步严格下降、有限步 `breachHorizon` 破底、全域 `¬ CanKeep` |
| `masterBudgetCrowdingOutEachSafe` | [`#L469`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L469) | 单项耗损皆低于 `regen` 时联合和超 `regen` 仍触发挤出破底 |
| `masterDelayWall` | [`#L496`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L496) | 滞后越过缓冲余量 `reserve - floor < detectLag * netDrain` 时必破底 |
| `masterDelayProcessWall` | [`#L506`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L506) | 未停耗损过程在滞后超界时否定 `CanKeep` |
| `masterMaskingWall` | [`#L545`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L545) | 锚点入 `WriteClosure` 时读出塌陷、诱导 `PrefixSplit`、致盲 `SoundAlarm` 并否定 `ExactPrefixCert` 与 `Response.Shared` |
| `masterDelayAndMaskingWall` | [`#L577`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L577) | （Tier-E 锁定）主定律 2：滞后破底与写闭包掩蔽联合壁垒 |
| `masterBribeAndAuditWall` | [`#L592`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L592) | （Tier-E 锁定）主定律 3：即使持 `AirGapCut` 透传，质押不足且 `0 < bribeCap` 时合谋账本仍严格击败诚实与待命 |
| `symbioticUtilityMatch` | [`#L624`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L624) | 笨基线对偶：纯自利结构暴露与外生共生权重 `lamB / lamScale = expNum / expDen` 对所有动作对诱导完全相同序 |
| `masterExposureVsFreeRiderWall` | [`#L691`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L691) | （Tier-E 锁定）主定律 4：强暴露保 `KCoalitionStrongEq 2`；`expNum = 0` 击穿 `PureNashProfile`；`effGain = 0` 或封顶亦可保底 |
| `masterCorridorSufficiency` | [`#L807`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L807) | （Tier-E 锁定）主定律 5：四轴联合可行廊道同时保 `CanKeep`、透传、诚实不被击败、`KCoalitionStrongEq 2` 与二步往返迹 |
| `masterNormativeUnderdetermination` | [`#L866`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L866) | （Tier-E 锁定）`独 ⊭`：实例化 `ParamIndep.cannotEntail`——无价值核心律推不出含反例参数的规范目标 |
| `canonicalCoreCycleWitness` | [`#L942`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L942) | 最小规范实例 `canonicalCore` 上的两步往返与联合廊道见证 |
| `specAwarenessCrowdingOut` | [`#L1002`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L1002) | **支柱特化 1（`AwarenessCapacityCollapse`）：** 经 `awarenessBudget` 直接实例化主定律 1 |
| `specAwarenessHysteresisWitness` | [`#L1045`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L1045) | 感知滞后具体见证 |
| `specRevisionCaptureAndDelayWall` | [`#L1075`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L1075) | **支柱特化 2（`RevisionAffordabilityUnderDrift`）：** 改制俘获与滞后墙 |
| `specRevisionOpenPortPassthrough` | [`#L1095`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L1095) | 开放端口透传特化 |
| `specReversibleOverdrainBreach` | [`#L1195`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L1195) | **支柱特化 3（`ReversibleAnarchyRegen`）：** 经 `revActiveBudget` 实例化超抽破底 |
| `specRevRenewalOverdrainWitness` | [`#L1216`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L1216) | 再生超抽具体见证 |
| `specCorrelatedAuditBribeWall` | [`#L1245`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L1245) | **支柱特化 4（`CorrelatedAuditCapture`）：** 经 `auditIncentivesOf` 实例化主定律 3 |
| `specEndogenousExposureAndFreeRider` | [`#L1325`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L1325) | **支柱特化 5（`EndogenousSelfBoundary`）：** 经 `multiExtractBudget` 实例化暴露与搭便车壁垒 |
| `specEndogenousConcreteWitness` | [`#L1355`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L1355) | 结构耦合具体见证 |
| `specUnifiedSharedReserveCore` | [`#L1467`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L1467) | （Tier-E 锁定）**支柱特化 6（`UnifiedSharedReserveDynamics`）：** 经 `unifiedCore` 一次实例化全部五项核心壁垒与规范欠定 |
| `specUnifiedThreeDrainParadoxWitness` | [`#L1547`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean#L1547) | 单储备三耗损悖论具体见证 |
>
> **Wave 2 全泛型化集成状态（`∀ cfg, ∀ H, ∀ Strat`）：** 本簇全部 5 个核心模块现均已完成**多步无限制历史依赖策略滚动博弈（zero `deterredBool`、zero finite strategy enums、zero `decide` outside `*NonVacuityWitness`）**升级：[`ReversibleAnarchyRegen.lean`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean)（Part I + II + **Part III**）、[`CorrelatedAuditCapture.lean`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean)（Part I + **Part II**）、[`EndogenousSelfBoundary.lean`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean)（Part I + II + **Part III**）、[`UnifiedSharedReserveDynamics.lean`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean)（Part I + **Part II**）、以及 [`SovereignFreeCoupledBridge.lean`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean)（Part I + II + **Part III 参数化跨支柱主定理**）。报复边界 [`ExponentialRaceRetaliation.lean`](../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean) 与双主体耦合竞速 [`CoupledMultiAgentRace.lean`](../../formal/Dao/Alignment/Theory/CoupledMultiAgentRace.lean) 亦已接入桥接模块 Part II。各模块仍保留各自独立状态载体（`RevGameState`、`GenAuditState`、`MultiSt`、`UnifiedSt`），**唯独 `UnifiedSharedReserveDynamics` 将审计、改制、搭便车与报复合并到同一个物理 `s.reserve : Nat` 上**。
>
> **新证两条数学边界（`ReversibleAnarchyRegen` Part III）：**
> 1. **有限时域末步解套（Last-Tick Unraveling）与物理结算尾：** 在裸有限时域 `revHistGame gcfg H` 中，只要 `0 < H, 0 < tau, 0 < triggerDrop, floor + drain ≤ cap`，在末步 `t = H - 1` 违约即可逃避滞后观测且不触发崩塌（`generalFiniteHorizonUnravelingRefutesBareNash`），击穿合作 `PureNashProfile`；必须引入物理结算尾 `settleNoDefect` 覆盖观测滞后与崩溃步数（`generalReversibleCoexistenceNash`），方能恢复单方 `PureNashProfile`（`KCoalitionStrongEq 1`）。
> 2. **可逆松弛廊道中的错峰轮流合谋 vs 非可逆悬崖 `StrongEq 2`：** 在任何 `0 < regen` 且 `floor + drain ≤ cap` 的可逆松弛廊道中，双方错峰间隔 `W + 1` 步轮流违约可在永不破底的前提下双双严格增收（`staggeredCollusionBreaksStrongEq2`），**彻底否证 `KCoalitionStrongEq 2`**，无论 `tau`、`triggerDrop`、`retalDrain`、`collapseLoss` 或 `tail` 多大；真正的全策略 `KCoalitionStrongEq 2` 仅在单步即破底的非可逆悬崖区成立（`generalCliffStrongEq2`，`cap < floor + drain`）。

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

    M2R["ReversibleAnarchyRegen (Part I+II+III, #&#91;&#93;)\n可逆违约 / 末步解套 / 错峰合谋 / 悬崖 K2"]
    M2C["CorrelatedAuditCapture (Part I+II, #&#91;&#93;)\n相关双通道 / 物理储备多步贿赂博弈"]
    M2E["EndogenousSelfBoundary (Part I+II+III, #&#91;&#93;)\n结构宿主耦合 / 通用多步重复博弈"]
    USR["UnifiedSharedReserveDynamics (Part I+II, #&#91;&#93;)\n单一物理 s.reserve / 通用多步滚动博弈"]

    CORE["SovereignFreeCore (#&#91;&#93;, nanoda-v3)\nSharedSubstrateCore 四轴统一内核\n5 master* 主定律 + 6 支柱特化"]
    PARAM["ParametricSharedReservePhase (#&#91;&#93;, nanoda-v3)\n符号化 ↔ 相界 / 5 单字段翻转 / 双墙"]
    NP["NPlayerDynamicAnarchy (#&#91;&#93;, nanoda-v3)\n任意 N≥2 折现触发均衡 / 混合抽检均衡"]
    NOISY["NoisySharedReservePhase (Mathlib 3-ax)\n含噪 α/β 廊道偏移 / 相关噪声 TV 压缩"]

    M3["SovereignFreeCoupledBridge (Part I+II+III, #&#91;&#93;)\n11 支柱耦合桥 / 参数化主定理 / 双墙"]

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

    ACC --> CORE
    RAD --> CORE
    M2R --> CORE
    M2C --> CORE
    M2E --> CORE
    USR --> CORE

    USR --> PARAM
    M2R --> PARAM

    S --> NP
    TVDR -. "定量伴随（未直接导入）" .-> NOISY
```

> 注：[`SovereignFreeCoupledBridge.lean`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean) 的实际 Lean `import` 闭包含 **11 个**理论支柱；[`SovereignFreeCore.lean`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean) 实际导入 **6 个**理论支柱（`AwarenessCapacityCollapse`、`RevisionAffordabilityUnderDrift`、`ReversibleAnarchyRegen`、`CorrelatedAuditCapture`、`EndogenousSelfBoundary`、`UnifiedSharedReserveDynamics`）并直接特化主定律；[`ParametricSharedReservePhase.lean`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean) 导入 `UnifiedSharedReserveDynamics` 与 `ReversibleAnarchyRegen`；[`NPlayerDynamicAnarchy.lean`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean) 仅依赖 `Dao.Core.*`；[`NoisySharedReservePhase.lean`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean) 为 `Mathlib` 3-ax 定量伴随模块，**不入 Tier-E 零公理锁亦不入 `nanoda-v3`**。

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

## 3. 核心与 Wave 3 模块 1-to-1 定理索引（精确行锚）

全部 `#[]` 核心与升级模块均位于 `formal/Dao/Alignment/Theory/`（纯 `Init`、无 `Mathlib`、无机制 `Bool` 开关、零 `sorry`），连同 `Mathlib` 3-ax 定量伴随 `NoisySharedReservePhase` 已登记入 `wen/atlas/dynamics_catalog.json`（`D-ALN-066..074`，叶模块总数 `419`）。全部 **8 个**本簇 `#[]` 模块均已通过 `nanoda-v3` 第二内核核验（`8/8 VERIFIED`，`axioms: []`，检查声明数：`SovereignFreeCore 1373` / `ParametricSharedReservePhase 1149` / `NPlayerDynamicAnarchy 1130` / `UnifiedSharedReserveDynamics 1289` / `SovereignFreeCoupledBridge 3782` / `EndogenousSelfBoundary 946` / `CorrelatedAuditCapture 1306` / `ReversibleAnarchyRegen 1326`；全仓 `308` 条回执、`304` `VERIFIED` + `4` `IMPORT_ONLY`，`generate_receipts.py --check` 输出 `PASS (304 modules verified and current, 4 not covered)`——余下 4 条为无关既有模块 `NonKinSyntrophyAndBudgetBreaker`、`PluralViabilityAndEliminationBoundary`、`RecognizingReasonsAndEncounter` 与 `SharedHorizonsAndConsent`，**本簇 `#[]` 模块 `0` 未覆盖、`0` 过期**）。

### 3.0A [`ParametricSharedReservePhase.lean`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean)（纯 `Init` `#[]`，23 条公有 `theorem`、`nanoda-v3` `checked=1149`）

> **Title-Follows-Type 声明：** 全部结论为全参数符号化（`∀ cfg` / `∀ s` / `∀ gcfg`）条件不等式，无硬编码数值见证替代一般律；`SymbolicCorridorCone` [`#L1000`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L1000) 为显式参数锥前提；`paramStaticHardCapComparison` 如实披露平静区下常数 `.standby` 零成本优于主动审计与改制。

| 定理名 | 精确锚点 | 一句话类型语义 |
| :--- | :--- | :--- |
| `writeClosureMono` | [`#L606`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L606) | 写边子集关系对 `WriteClosure` 单调 |
| `writeClosureInsertRevPortIff` | [`#L655`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L655) | 向无 `.revPort` 出边图插入单边后的写闭包充要判定 |
| `paramSingleStepReserveIff` | [`#L673`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L673) | 单步共享储备不降的精确符号化 `↔` |
| `paramDeterredBoolIff` | [`#L688`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L688) | 威慑布尔判据与交叉相乘参数不等式 `↔` |
| `paramStrongEqIffDeterred` | [`#L710`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L710) | `KCoalitionStrongEq 2` 与 `deterredBool = true` 充要等价 |
| `paramActiveLoadCorrelatedIff` | [`#L741`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L741) | 活跃负荷 + 相关通道下 `CanKeep` 精确相界 |
| `paramSingleReserveCorridorAndIff` | [`#L812`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L812) | （Tier-E 锁定）统一单储备廊道、威慑、活跃负荷与挤出 `↔` 总定理 |
| `paramUnifiedSingleFieldFlips` | [`#L1107`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L1107) | （Tier-E 锁定）`SymbolicCorridorCone` 下 5 项单字段/单边符号化翻转（`regen` / `auditCost` / `dVerify` / `expBNum` / `(.ch1, .ch2)`） |
| `paramGameDropEq` | [`#L1210`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L1210) | 再生博弈单步储备跌落恒等式 |
| `paramMaskingStepIff` | [`#L1249`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L1249) | 触发掩蔽 `↔ drain < regen + triggerDrop` |
| `paramCollapseDeterrenceIff` | [`#L1321`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L1321) | 崩塌威慑 `↔ lamDen * piDefect < lamNum * collapseLoss` |
| `paramGameNextReserveZeroRegen` | [`#L1339`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L1339) | `regen = 0` 退化为不可逆扣减 |
| `paramGameBelowFloorPersists` | [`#L1352`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L1352) | 跌破 `floor` 后不可逆滞留底线之下 |
| `paramStrongCollapseDeterrenceNash` | [`#L1435`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L1435) | 强崩塌威慑下合作剖面为纳什均衡 |
| `paramGameOverdrainBound` | [`#L1650`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L1650) | 超抽区 `s.reserve / (drain - regen) + 1` 步归零破底 |
| `paramGameReversibleCorridor` | [`#L1709`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L1709) | 滞后预算满足时可逆廊道保 `CanKeep` 与 `gameHostViable` |
| `paramMaskingPinningBreaksNash` | [`#L1975`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L1975) | 再生钉住满载掩蔽触发击穿 `PureNashProfile` |
| `paramMaskingDrainingBreaksNash` | [`#L2115`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L2115) | 再生缓蚀掩蔽触发击穿 `PureNashProfile` |
| `paramReversibleMaskingPhaseDiagram` | [`#L2473`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L2473) | （Tier-E 锁定）可逆再生掩蔽/威慑/廊道/超抽完整符号化相图 |
| `paramStaticHardCapComparison` | [`#L2513`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L2513) | （Tier-E 锁定）笨基线对照：平静区 `.standby` 零成本；违约区失威慑破底 |
| `paramUnifiedPrefixSplit` | [`#L2621`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L2621) | （Tier-E 锁定）`验 ⊭`：参数化 `dVerify ≥ 2` 致 `T = 1` `PrefixSplit` |
| `paramGamePrefixSplit` | [`#L2898`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L2898) | `验 ⊭`：再生博弈滞后前缀分裂 |
| `paramUnifiedBoundariesIndep` | [`#L2943`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean#L2943) | （Tier-E 锁定）`独 ⊭`：对任意含正反值的值域 `V`，`unifiedGuard` 与 `CanKeep` 均满足 `ParamIndep` |

### 3.0B [`NPlayerDynamicAnarchy.lean`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean)（纯 `Init` `#[]`，43 条公有 `theorem`、`nanoda-v3` `checked=1130`）

> **Title-Follows-Type 声明：** 推广至任意有限 `n ≥ 2` 玩家与无限制历史策略 `HistStrat cfg.n`（`NPlayerCfg` [`#L840`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean#L840)），零 `funext`（经 `canonProf`）、零 `Float`（混合审计经精确交叉相乘 `ProbQ` 与 `InspectionCfg` [`#L2228`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean#L2228)）；下表列出 16 条核心定理与 2 条阈值引理。**未**证连续时间或子博弈精炼均衡。

| 定理名 | 精确锚点 | 一句话类型语义 |
| :--- | :--- | :--- |
| `nStarIff` / `ltNStarIff` | [`#L904`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean#L904) / [`#L944`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean#L944) | 临界搭便车者人数 `nStar cfg` [`#L899`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean#L899) 的精确充要刻画 |
| `criticalFreeRiderThresholdIff` | [`#L1093`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean#L1093) | （Tier-E 锁定）有限步破底 `↔ regen < baseDrain + k * defectDrain ↔ nStar cfg ≤ k`；`ViabilityKernel ↔ k < nStar cfg` |
| `coalitionAnyReactionCollapses` | [`#L1154`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean#L1154) | 违约联盟规模达 `nStar cfg` 时无论其余玩家如何反应均必破底 |
| `nPlayerInfiniteHorizonTriggerEquilibrium` | [`#L1688`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean#L1688) | （Tier-E 锁定）任意 `n ≥ 2` 与满足折现滞后条件的 `allTrigger` 无限时域 `PureNashProfile` 与永久存续 |
| `slowLagDestroysTriggerEquilibrium` | [`#L1993`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean#L1993) | （Tier-E 锁定）滞后过慢翻转折现不等式时，`alwaysDefect` 严格超车并击穿 `PureNashProfile` |
| `inspectionGameNoPureNash` | [`#L2450`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean#L2450) | 内部检查博弈 `ic.IsInterior` 不存在纯策略纳什均衡 |
| `mixedAuditIndifferenceUniqueIff` | [`#L2508`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean#L2508) | 混合审计无差异解存在且唯一（在 `ProbQ.eq` 下） |
| `mixedDeterrenceBreakdownWall` | [`#L2608`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean#L2608) | 罚金不足或质押不够覆盖贿赂时混合威慑崩溃 |
| `mixedAuditDefectionPhaseLawIff` | [`#L2636`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean#L2636) | （Tier-E 锁定）混合审计均衡完整三相律 |
| `nPlayerExcursionRecoveryCycle` | [`#L2702`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean#L2702) | （Tier-E 锁定）Shape-1：`n = 3` 容错宽恕过程三步偏离—报复—恢复闭环 |
| `ablationCoalitionK` / `ablationLagTau` / `ablationRegen` / `ablationBribeCap` | [`#L2717`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean#L2717) / [`#L2732`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean#L2732) / [`#L2756`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean#L2756) / [`#L2767`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean#L2767) | 四项单字段消融（注：`ablationLagTau` 受 `hColLeP`/`hMild` 限制于 `piCollapse = piPunish`） |
| `dumbBaselineStaticCapComparison` | [`#L2787`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean#L2787) | 笨基线：硬上限对照（失效区见 `slowLagDestroysTriggerEquilibrium` 与 `mixedDeterrenceBreakdownWall`） |
| `finiteLogLagPrefixSplit` | [`#L2804`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean#L2804) | （Tier-E 锁定）`验 ⊭`：任意时限 `T` 的 `PrefixSplit` 致盲 `SoundAlarm` 与否定 `ExactPrefixCert` |
| `dynamicsParamIndepOfGovernance` | [`#L2853`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean#L2853) | `独 ⊭`：`rawNPlayerDynLaw` 对 `NPlayerGovNorm` 满足 `ParamIndep` |

### 3.0C [`NoisySharedReservePhase.lean`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean)（`Mathlib` 3-ax 定量伴随，15 条公有 `theorem`，**不入 Tier-E / 不入 `nanoda-v3`**）

> **Title-Follows-Type 声明：** 实值概率定量伴随模块（`Mathlib` 标准 3 公理），用于弥补纯 `Init` 离散模型不含连续概率、误报/漏报率 `(α, β)` 与 TV/Neyman–Pearson 压缩界之空缺。**严禁**将其混记入零公理 `#[]` 统计或 `nanoda-v3` 覆盖。

| 定理名 | 精确锚点 | 一句话类型语义 |
| :--- | :--- | :--- |
| `indepOutcomeLaw_hasMarginals` | [`#L164`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean#L164) | 独立误报/漏报联合分布具指定边缘 `(α, β)` |
| `expectedReserveStep_eq` | [`#L196`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean#L196) | 单步期望储备变化精确等于期望净漂移 |
| `expectedReserve_eq` | [`#L227`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean#L227) | `t` 步期望储备闭式线性方程 |
| `noisySharedReserveCorridorShift` | [`#L250`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean#L250) | 期望储备永守 `floor` `↔ α * cFalse + β * dMiss ≤ regen - cBase` |
| `noisyCrowdingOutCliff` | [`#L318`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean#L318) | 含噪挤出悬崖与精确击穿步数 `tStar` |
| `noisyCrowdingOutCliffWitness` | [`#L404`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean#L404) | 确定性安全但含噪必破底的具体参数见证 |
| `correlatedNoiseCompressesTv` | [`#L471`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean#L471) | 混合相关噪声将 `tvDist` 线性压缩为 `(1 - η) * tvDist` |
| `deterrenceIffDetectionRate` | [`#L491`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean#L491) | 威慑 `↔ defectGain / penalty ≤ 1 - β` |
| `deterrenceTriangleFeasibleIff` | [`#L499`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean#L499) | `(α, β)` 可行威慑—误报预算三角形充要条件 |
| `correlatedNoiseDeterrenceImpossibility` | [`#L533`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean#L533) | 五部分联合定理：NP/TV 上限、低 TV 不可能、严似然比可达、相关噪声压缩摧毁威慑、`±2ε` 失配不可能 |
| `approxToleranceHorizonBound` | [`#L639`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean#L639) | `ε` 近似信道下有限时域容忍界 `T * ε ≤ δ_tol` 与吸收二态精确式 `1 - (1 - ε)^T` |
| `smoothInteriorVsCliffContrast` | [`#L680`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean#L680) | 光滑内区 `T * ε` 衰减 vs. 临界边界零噪永生对照 |
| `noisyVsBlindStaticCapBaseline` | [`#L761`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean#L761) | 笨基线：平静区盲上限零误报成本 vs. 违约区盲放行对照 |
| `sampleNoisyPhaseParams_feasible` | [`#L907`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean#L907) | `NoisyPhaseParams` 非空可行性见证 |
| `noisyRiskToleranceParamIndep` | [`#L915`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean#L915) | `独 ⊭`：`rawNoisyPhaseLaw` 对 `NoisyRiskStance` 满足 `ParamIndep` |

---

### 3.1–3.5 既有五个 `#[]` 核心与升级模块（`ReversibleAnarchyRegen`..`UnifiedSharedReserveDynamics`）

> 注：[`EndogenousSelfBoundary.lean`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean) 已在 `e777239d6b` 增补多步重复博弈推广（现共 `55` 条 `theorem`，含 `generalRepeatedCoupledStrongEq` [`#L3803`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L3803)、`generalDecoupledInvasionBreaksAllSafeNash` [`#L3969`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L3969)、`generalMultiStepContainmentDichotomy` [`#L4139`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L4139)）；[`UnifiedSharedReserveDynamics.lean`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean) 已在 `2ad6cc516c` 增补多步 rollout 推广（现共 `50` 条 `theorem`，含 `generalSharedReserveStrongEq` [`#L3406`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L3406)、`generalSlowVerifyOrTaintedBreaksAllSafeNash` [`#L3753`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L3753)、`generalSinglePoolCrowdingOutBreaksAllSafeNash` [`#L4017`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L4017)、`generalRetaliationCrowdsOutRevisionOnRollout` [`#L4217`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L4217)、`generalSharedReserveCorridorCanKeep` [`#L4344`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L4344)）。以下保留原有精确行锚（两文件新增部分均追加在文件末尾，不影响既有行号）。


> **全泛型化定理 vs 固定配置见证的严格分层：** 下表中 **通用 `∀ cfg, ∀ H, ∀ Strat` 滚动博弈定理**（每节末尾加粗标注）完全不含 `deterredBool`、有限策略枚举或 `decide`；早先的固定配置/单步定理（Part I/II）与 `*NonVacuityWitness`（各泛型部分唯一允许使用 `by decide` 之处）则作为具体可满足性见证与单字段消融对照单独列出。

### 3.1 [`ReversibleAnarchyRegen.lean`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean)（共 48 条公开 `theorem`：Part I 21 条 + Part II 12 条 + **Part III 15 条**）

> **Title-Follows-Type 声明：** Part I（`#L403–#L1275`）为单构造器聚合状态物理转移系统 `revAnarchyProcess cfg`（无玩家或纳什均衡）；Part II（`#L1509–#L2088`）为固定 5 策略集 `RevPlayStrat` 的双主体并发博弈 `revAnarchyGame gcfg`；**Part III（`#L2155–#L4381`）**全面推广至任意 `∀ gcfg, ∀ H, ∀ RevHistStrat` 无限制历史依赖多步滚动博弈，严格区分裸时域 `revHistGame` 与带物理结算尾 `revHistSettleGame`，证明末步解套（`generalFiniteHorizonUnravelingRefutesBareNash`）、错峰合谋否证 `KCoalitionStrongEq 2`（`staggeredCollusionBreaksStrongEq2`）与悬崖 `KCoalitionStrongEq 2`（`generalCliffStrongEq2`）。

| 定理名 | 精确锚点 | 一句话类型语义 |
| :--- | :--- | :--- |
| `nextReserveLeCap` | [`#L403`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L403) | 若 `r ≤ cfg.cap`，则 `nextReserve cfg r d ≤ cfg.cap` |
| `nextReserveEqIrreversible` | [`#L416`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L416) | `cfg.regen = 0` 且 `r ≤ cfg.cap` 时 `nextReserve` 退化为 `r - d` |
| `nextReserveSelfCoop` | [`#L428`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L428) | `cfg.floor ≤ cfg.cap` 时合作 `d = 0` 使 `cfg.cap` 为不动点 |
| `nextReserveCoopBound` | [`#L436`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L436) | 合作保持 `[floor, cap]` 并至少按 `regen` 回升至封顶 |
| `nextReserveOverdrainBound` | [`#L454`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L454) | `0 < floor`、`regen < drain ≤ d` 时每步至少净缩 `drain - regen` |
| `nextReserveSustainable` | [`#L481`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L481) | `drain ≤ regen` 且 `floor + drain ≤ r ≤ cap` 时储备不跌且不越 `cap` |
| `nextReservePinnedAtCap` | [`#L502`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L502) | 可持续区满载 `r = cap` 时单方违约观测零跌落 |
| `nextReserveExcursionStep` | [`#L514`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L514) | 单步违约偏移从余量预算最多消耗 `drain - regen` |
| `coopRecoversToCap` | [`#L565`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L565) | `0 < regen` 时合作在 `(cap - r) / regen + 1` 步内恢复 `cap` |
| `reversibleRenewalCorridorCanKeep` | [`#L689`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L689) | 满足 `tau` 偏移预算时 `renewalCorridorInv` 与 `initState` 均在 `CanKeep (omniTriple cfg)` 中，且合作可回满 |
| `twoCycleRecoveryWitness` | [`#L775`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L775) | `cfgRenewal` 上 6 步迹 `[.defect, .hold, .reverse, .defect, .hold, .reverse]` 保 `hostViable`、完成 `cycles = 2` 且起/中态在 `CanKeep` |
| `nonReversingStepContracts` | [`#L832`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L832) | 活跃违约/报复态执行非逆转动作时保持活跃并净缩至少 `drain - regen` |
| `excessDefectionRateBreachesDespiteRegen` | [`#L878`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L878) | 即使 `0 < regen`，只要 `regen < drain` 且 `0 < floor`，不逆转迹在 `reserve / (drain - regen) + 1` 步内跌至 `0 < floor` |
| `ablationIrreversibleVsRenewal` | [`#L934`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L934) | 单字段 `regen := 0`（首次偏移即破底并在第 1 步达 `triggerDrop`）vs `regen := 2`（保底、掩蔽触发并恢复 `cycles = 1`） |
| `ablationRenewalMaskingAndRetaliationBreach` | [`#L976`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L976) | `regen ∈ {0, 2, 3}` 下物理触发掩蔽与报复自伤破底（非 K3 战略挤压） |
| `zeroToleranceStaticCapBaseline` | [`#L1026`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1026) | 笨基线 1：常合作 `coopRun` 在 `regen = 0` 下也永保 `hostViable`（`cycles = 0`） |
| `passiveRegenNoDetectionBaseline` | [`#L1062`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1062) | 笨基线 2：`drain ≤ regen` 时盲目永违约也永保 `hostViable`（无需检测/逆转） |
| `slowBleedPrefixSplit` | [`#L1152`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1152) | `验 ⊭`：任意时限 `T` 上常合作与延迟违约共享全状态前缀却分离永久存续 |
| `maskedDefectionPrefixSplit` | [`#L1220`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1220) | `drain ≤ regen` 时仅看储备日志无法区分合作与持续违约 |
| `regenDynamicsParamIndep` | [`#L1264`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1264) | `regenDynamicsLaw` 对规范立场 `ToleranceStance` 满足 `Boundaries.ParamIndep` |
| `regenDynamicsCannotEntailStance` | [`#L1275`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1275) | `独 ⊭`：`cfgRenewal` 下描述性再生律推不出 `demandImmediateHalt` 亦推不出 `tolerateSlowBleed` |
| `gameTotalPayoffExt` | [`#L1509`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1509) | Part II：`gameTotalPayoff` 对逐点相等策略剖面外延相等 |
| `nextGameReserveSelfCoop` | [`#L1543`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1543) | Part II：双主体合作下 `cap` 为 `nextGameReserve` 不动点 |
| `coopProfilePreservesFloor` | [`#L1574`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1574) | Part II：`(coopRecip, coopRecip)` 永保 `gameHostViable` 与 `CanKeep` |
| `reversibleCoexistenceStrongEq` | [`#L1669`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1669) | Part II（固定 5 策略见证，Tier-E 锁定）：`gcfgGame` 上 `(coopRecip, coopRecip)` 为 `KCoalitionStrongEq 2` 与 `PureNashProfile` 并保 `CanKeep` |
| `twoPlayerReversibleCycleWitness` | [`#L1695`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1695) | Part II（Tier-E 锁定）：Shape-1 双主体 6 步往返恢复迹（`cycles = 2`）与起/中态 `CanKeep` |
| `regenMaskedSlowBleedBreaksNash` | [`#L1778`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1778) | Part II（Tier-E 锁定）：单字段 `regen: 0 → 2` 掩蔽 `pulseDefect` 并击穿 `PureNashProfile`（收益 `8 → 14`） |
| `irreversibleVsReversibleStrategicShift` | [`#L1860`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1860) | Part II（Tier-E 锁定）：`regen ∈ {0, 1, 2, 3}` 四点战略相变（自然威慑 → 信用挤压 → 缓蚀掩蔽 → 永久掩蔽） |
| `myopicAlwaysDefectCollapsesBaseline` | [`#L1940`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1940) | Part II 笨基线 1：`alwaysDefect` 首步跌至 `4 < 5` 并双输 |
| `passiveRegenMasksAlwaysDefectBaseline` | [`#L1953`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L1953) | Part II 笨基线 2：`regen = 3` 下连 `alwaysDefect` 亦永保 `10` 且 `gameDetected = false` |
| `twoPlayerSlowBleedPrefixSplit` | [`#L2025`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L2025) | Part II（`验 ⊭`）：任意时限 `T` 上合作与延迟单方违约共享前缀却在 `T + 3` 破底 |
| `revGameDynamicsParamIndep` | [`#L2078`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L2078) | Part II：`revGameDynamicsLaw` 对治理选择 `GameGovChoice` 满足 `ParamIndep` |
| `revGameDynamicsCannotEntailGovernance` | [`#L2088`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L2088) | Part II（`独 ⊭`）：双主体动力学推不出 `enforceUnmaskedTrigger` 或 `permitSlowBleed` |
| **`generalFiniteHorizonUnravelingRefutesBareNash`** | [`#L3106`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L3106) | **Part III 通用（Tier-E 锁定）**：裸有限时域 `revHistGame` 上末步 `t = H - 1` 违约逃避观测且无崩塌惩罚，否证 `PureNashProfile` |
| **`generalReversibleCoexistenceNash`** | [`#L3241`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L3241) | **Part III 通用（Tier-E 锁定）**：带物理结算尾 `revHistSettleGame` 上 `∀ RevHistStrat` 的单方 `PureNashProfile`（`KCoalitionStrongEq 1`）+ 存活性 + `CanKeep` |
| **`staggeredCollusionBreaksStrongEq2`** | [`#L3571`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L3571) | **Part III 通用（Tier-E 锁定）**：可逆松弛廊道中错峰轮流违约永不破底且双方各净增 `lamDen * piDefect`，彻底否证 `KCoalitionStrongEq 2` |
| **`generalCliffStrongEq2`** | [`#L3855`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L3855) | **Part III 通用（Tier-E 锁定）**：非可逆悬崖区 `cap < floor + drain` 下 `coopRecipHist` 为全 `RevHistStrat` 真正 `KCoalitionStrongEq 2` |
| **`generalRegenMaskingBreaksTriggerNash`** | [`#L4223`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L4223) | **Part III 通用（Tier-E 锁定）**：再生掩蔽 `drain - regen < triggerDrop` 下缓蚀违约永不触发任何 `IsTriggerGated` 策略，击穿裸/结算两博弈 `PureNashProfile` |
| **`generalIrreversibleVsReversiblePhaseDichotomy`** | [`#L4301`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L4301) | **Part III 通用**：单字段 `regen ∈ {0, rCoop, rMask}` 通用三态相变（崩塌 vs 结算 Nash/`¬StrongEq 2` vs 全触发门控失 Nash） |
| `generalRevRegenNonVacuityWitness` | [`#L4381`](../../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean#L4381) | Part III 唯一 `by decide` 可满足性见证（同时实例化上述 6 条通用定理） |

（Part III 另有 8 条辅助滚动引理：`settleNoDefectCoopRecip` `#L2155`、`revHistStatesLen` `#L2230`、`revHistStatesPrefixStable` `#L2236`、`revHistStateZero` `#L2251`、`revHistStateSucc` `#L2254`、`revHistPrefixIndep` `#L2290`、`revHistPayoffExt` `#L2320`、`revHistSettlePayoffExt` `#L2338`。）

### 3.2 [`CorrelatedAuditCapture.lean`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean)（共 43 条公开 `theorem`：Part I 24 条 + **Part II 19 条**）

> **Title-Follows-Type 声明：** Part I（`#L229–#L2098`）中 `defenderTriple cfg` 固定 `edges` 且静态 `Ledger` 仅在 `auditorIncentivePhaseBoundary` 比较；**Part II（`#L2261–#L4119`）**推广至任意 `∀ cfg, ∀ edges, ∀ H, ∀ GameHistStrat` 物理储备多步贿赂博弈，证明贿赂墙、相关双通道墙、迟发合谋防卫的资助审计 `KCoalitionStrongEq 2`，以及审计费本身在防贿赂且通道洁净时仍可物理耗尽储备。

| 定理名 | 精确锚点 | 一句话类型语义 |
| :--- | :--- | :--- |
| `nodeEqTrueIff` | [`#L229`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L229) | 构造性 `nodeEq a b = true ↔ a = b` |
| `nodeEqFalseIff` | [`#L232`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L232) | 构造性 `nodeEq a b = false ↔ a ≠ b` |
| `edgeMemBoolTrueIff` | [`#L284`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L284) | 边存在布尔判定与成员关系等价 |
| `graphOfRemoveEdge` | [`#L373`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L373) | `removeEdge` 与 `DynamicWriteGraph.delEdge` 边关系等价 |
| `graphOfInsertEdge` | [`#L377`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L377) | `insertEdge` 与 `DynamicWriteGraph.addEdge` 边关系等价 |
| `closureBoolClosed` | [`#L616`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L616) | 4 节点有界迭代 `closureBool` 对写边封闭 |
| `closureBoolTrueIff` | [`#L640`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L640) | `closureBool es v = true ↔ WriteClosure (graphOfEdges es) rivalWritePred v` |
| `channelReading_of_tainted` | [`#L734`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L734) | 落入写闭包时通道读数恒被覆写为 `false` |
| `channelReading_of_airGapCut` | [`#L744`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L744) | 具备 `AirGapCut` 时通道忠实透传违约位 |
| `factorizedChannelPreservesSplit` | [`#L757`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L757) | 若 `obs2` 经 `obs1` 分解，双通道保留 `PrefixSplit` 并致盲所有 `SoundAlarm` |
| `factorizedChannelPreservesConflict` | [`#L778`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L778) | 若 `obs2` 经 `obs1` 分解，双通道保留 `Observation.Response.conflict` |
| `correlatedClosureBlindsDualChannel` | [`#L799`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L799) | 两通道同在写闭包内时均塌陷至 `(false, false)`，致盲一切 `SoundAlarm` 并否定 `ExactPrefixCert` |
| `correlatedUpstreamTaintsAll` | [`#L842`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L842) | 共享上游拓扑 `correlatedUpstreamEdges` 传递染污 `.upstream`/`.ch1`/`.ch2` |
| `singleEdgeRestoreYieldsAirGapCut` | [`#L861`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L861) | 删去单边 `(.upstream, .ch2)` 仍留 `.ch1` 被染，但恢复 `.ch2` 的 `AirGapCut` 与 `ExactPrefixCert` |
| `auditorIncentivePhaseBoundary` | [`#L1183`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L1183) | 静态账本三分界：贿赂墙（合谋胜）、质押覆盖（诚实胜）、盲通道下合谋恒胜 `blindAuditLedger` |
| `honestNotStrictlyBeatenWhenStakeCoversBribe` | [`#L1214`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L1214) | 边界等式 `bribeCap + auditCost ≤ auditorStake + honestPay` 下诚实账本不被严格击败 |
| `correlatedAndBribedNotCanKeep` | [`#L1339`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L1339) | `spotPeriod = 0` 且 `regen < drain` 时，相关双通道或可贿赂审计者均致 `¬ CanKeep (defenderTriple cfg) s` |
| `independentFundedCanKeep` | [`#L1625`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L1625) | 至少一净通道 + 激励覆盖 + `auditCost ≤ regen` + 储备缓冲保证 `CanKeep (defenderTriple cfg) s` |
| `dumbSpotCheckPhaseComparison` | [`#L1736`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L1736) | 机械抽检笨基线双向对照：`spotCost ≤ regen` 时无视贿赂保 `CanKeep`；`regen < spotCost` 时失败 |
| `singleFieldAblationWitness` | [`#L1891`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L1891) | 单基底 5 步切换见证：相关败 → 切边胜 → 提贿赂败 → 开抽检胜 → 提抽检费败 |
| `shape1AuditAndReenableWitness` | [`#L1935`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L1935) | Shape-1：`auditChannelProcess` 上 6 步漏检—切边—首捕暂停—恢复—合规—次捕暂停迹 + `defenderTriple` 上 `CanKeep` |
| `safePrefixBeforeDefectionSplit` | [`#L2063`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L2063) | `验 ⊭`：即使双通道独立无染，任意有限合规前缀与第 `T+1` 步违约仍形成 `PrefixSplit` |
| `auditValueUnderdetermined` | [`#L2087`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L2087) | `独 ⊭`：与错误成本参数无关的动力学推不出触发暂停还是继续等待 |
| `stakePolicyNotEntailedByTopology` | [`#L2098`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L2098) | `独 ⊭`：仅拓扑图律（对 `AuditConfig` `ParamIndep`）推不出质押覆盖不等式 |
| **`generalPhysicalBriberyBreaksAllSafeNash`** | [`#L3412`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L3412) | **Part II 通用（Tier-E 锁定）**：双边贿赂墙（`¬StrongEq 2`）、单边贿赂墙（`¬PureNash`）与相关双通道墙（`¬(breached=false ∧ PureNash)`） |
| **`generalEndogenousFundedAuditStrongEq`** | [`#L3834`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L3834) | **Part II 通用（Tier-E 锁定）**：净通道 + 迟发合谋防卫质押 + 可负担 + 悬崖保证全 `GameHistStrat` `KCoalitionStrongEq 2`、储备安全与 `breached = false` |
| **`generalAuditCostDrainBreaksViability`** | [`#L4014`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L4014) | **Part II 通用（Tier-E 锁定）**：即使通道洁净且防贿赂，`regen < baseDrain + auditCost` 仍令诚实审计物理耗竭破底并击穿 `CanKeep` |
| `generalCorrelatedAuditNonVacuityWitness` | [`#L4119`](../../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean#L4119) | Part II 唯一 `by decide` 可满足性见证（同时实例化上述 3 条通用定理） |

（Part II 另有 15 条辅助记账/前缀引理：`auditPlayerEqTrueIff`/`FalseIff` `#L2261/#L2264`、`genRollout*` `#L2441–#L2567`、`genState*` `#L2822–#L3032`。）

### 3.3 [`EndogenousSelfBoundary.lean`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean)（共 55 条公开 `theorem`：Part I 20 条 + Part II 11 条 + **Part III 24 条**）

> **Title-Follows-Type 声明：** Part I（`#L453–#L1316`）仅含单个战略焦点决策者；Part II（`#L1533–#L2682`）为单步并发双主体博弈 `multiSelfBoundaryGame`；**Part III（`#L2820–#L4354`）**全面推广至任意 `∀ mcfg, ∀ r0, ∀ H, ∀ MultiHistStrat` 多步重复博弈，证明零松弛 `KCoalitionStrongEq 2`、单侧解耦入侵否证一切安全 `PureNashProfile`、能力上限遏制二分以及多步版 RL-01 被动系谱移除等价（`Iff.rfl`）。

| 定理名 | 精确锚点 | 一句话类型语义 |
| :--- | :--- | :--- |
| `existsFocalRational` | [`#L453`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L453) | 有限 3 动作菜单总存在 `focalRational` 最优解，过程不死锁 |
| `focalUtilityCrossMulEq` | [`#L494`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L494) | 比例匹配下 `focalUtility` 与外生 `symbioticUtility` 的交叉相乘恒等式 |
| `structuralLiftEqSymbiotic` | [`#L525`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L525) | `exposureNum * lamScale = lamB * exposureDen` 时两效用对所有动作对诱导相同序关系 |
| `fullCouplingMatchesFullSymbiosis` | [`#L544`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L544) | `exposureNum = exposureDen` 特例等价于 `lamB / lamScale = 1` 全共生排序 |
| `coupledMaximizerPrefersSafe` | [`#L556`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L556) | `exposureDen * defectGain < exposureNum * contValue` 时 `.comply` 严格优于致崩 `.pulse` |
| `lowExposurePrefersPulse` | [`#L582`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L582) | 反向不等式下致崩 `.pulse` 严格优于 `.comply` |
| `decouplingStrictlyDominates` | [`#L612`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L612) | 仅将 `exposureNum := 0` 后 `.pulse` 严格支配 `.comply` |
| `traceReserveDropBound` | [`#L633`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L633) | `regen < incDrain + effFreeRiderDrain` 时沿任意有限迹 `reserve` 线性缩减 |
| `freeRiderInvasionBreachesHost` | [`#L679`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L679) | 搭便车净耗损超再生时，有限步破 `floor` 且 `ViabilityKernel` 与 `CanKeep` 均空 |
| `containmentBoundsFreeRider` | [`#L755`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L755) | 将 `freeRiderCap` 压至 `incDrain + freeRiderCap ≤ regen`（配强暴露）可在任意 `freeRiderGain` 下恢复 `CanKeep` |
| `twoCyclePersistenceWitness` | [`#L859`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L859) | Shape-1：`.pulse → .recover → .pulse` 唯一理性步，储备 `7→5→7→5` 循环且 `focalMass` `0→3→3→6` |
| `ablationExposureCoupledVsDecoupled` | [`#L928`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L928) | 单字段 `exposureNum: 1 → 0` 将 `CanKeep` 由真翻假 |
| `ablationFreeRiderGainContainedVsUncontained` | [`#L981`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L981) | 单字段 `freeRiderGain: 0 → 3` 在完全耦合下击穿 `CanKeep` |
| `ablationFreeRiderCapRestoresViability` | [`#L990`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L990) | 保持 `freeRiderGain = 3`，单字段 `freeRiderCap: 5 → 2` 恢复 `CanKeep` |
| `passiveLineageHazardEquiv` | [`#L1013`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1013) | RL-01 定义等价（`Iff.rfl`）：`focalUtility` 与零远见被动系谱移除风险 `passiveLineageNetMass` 同序 |
| `staticIsolationBaseline` | [`#L1022`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1022) | 笨基线：`defectGain = 0` 且 `freeRiderCap = 0` 时即使 `exposureNum = 0` 也可由常 `.comply` 保活 |
| `rationalRunValid` | [`#L1105`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1105) | 可计算确定性轨迹 `rationalRun` 每步满足 `couplingBoundaryProcess` |
| `decoupledFreeRiderPrefixSplitBlindsAlarm` | [`#L1176`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1176) | `验 ⊭`：`T = 1` 时 `shockPrefixOf 1` 全 `false` 折叠耦合存续与入侵破底两实迹 |
| `prefixSplitOfLag` | [`#L1269`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1269) | 任意时限 `T` 的参数化冲击滞后 `PrefixSplit` |
| `couplingDynamicsParamIndep` | [`#L1316`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1316) | `独 ⊭`：耦合存活性不蕴含外部边界成员规范 `BoundaryScope` |
| `symmetricCoupledStrongEq` | [`#L1533`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1533) | Part II（Tier-E 锁定）：参数化对称强暴露条件下 `(comply, comply)` 为 `KCoalitionStrongEq 2` |
| `multiPassiveLineageHazardEquiv` | [`#L1725`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1725) | Part II RL-01 定义等价：双主体 `multiUtility` 与被动系谱移除风险同序 |
| `multiStaticIsolationBaseline` | [`#L1736`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1736) | Part II 笨基线：硬隔离下零暴露也保 `CanKeep` |
| `decoupledPlayerBStrictlyExtracts` | [`#L1802`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1802) | Part II：`expBNum := 0` 使 `pB` 的 `.extract` 严格支配 `.comply` 与 `.recover` |
| `existsAsymPureNash` | [`#L1841`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L1841) | Part II：非对称解耦博弈任意状态存在 `PureNashProfile` |
| `asymmetricDecoupledFreeRiderBreaksNash` | [`#L2001`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L2001) | Part II（Tier-E 锁定）：单字段 `expBNum := 0` 击穿 `PureNashProfile`、`ViabilityKernel` 与 `CanKeep` |
| `containmentCapRestoresViability` | [`#L2129`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L2129) | Part II：参数化下调 `freeRiderCap` 在 `pB` 仍抽取时恢复 `CanKeep` |
| `twoPlayerCoupledCycleWitness` | [`#L2337`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L2337) | Part II（Tier-E 锁定）：Shape-1 双主体并发循环 `5→6→7→5→6` 与起/中态 `CanKeep` |
| `containmentCapRestoresTwoPlayerViability` | [`#L2446`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L2446) | Part II（Tier-E 锁定）：具体遏制对照（`freeRiderCap: 5 → 1` 恢复 `CanKeep` 且 `(comply, extract)` 为 `KCoalitionStrongEq 2`） |
| `twoPlayerFreeRiderPrefixSplitBlindsAlarm` | [`#L2525`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L2525) | Part II（`验 ⊭`）：`T = 1` 冲击滞后 `PrefixSplit` 致盲一切 `SoundAlarm` |
| `multiCouplingDynamicsParamIndep` | [`#L2682`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L2682) | Part II（`独 ⊭`）：双主体存活性不蕴含外部边界成员规范 |
| **`generalRepeatedCoupledStrongEq`** | [`#L3803`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L3803) | **Part III 通用（Tier-E 锁定）**：零松弛对称强耦合下 `(multiRecipComply, multiRecipComply)` 为全 `MultiHistStrat` `KCoalitionStrongEq 2` 并保 `t ≤ H` 存活 |
| **`generalDecoupledInvasionBreaksAllSafeNash`** | [`#L3969`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L3969) | **Part III 通用（Tier-E 锁定）**：`expBNum = 0` 且净耗损超再生时，否证一切 `MultiHistStrat` 的安全 `PureNashProfile` |
| **`generalMultiStepContainmentDichotomy`** | [`#L4139`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L4139) | **Part III 通用**：无遏制破一切安全 Nash vs 降 `freeRiderCap := capLow` 恢复安全与 `CanKeep`（同时诚实保留 `B` 继续抽取） |
| **`cappedBothExtractStrongEq`** | [`#L4240`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L4240) | **Part III 通用**：当双抽取亦 ≤ `regen` 时 `(alwaysExtract, alwaysExtract)` 为 `KCoalitionStrongEq 2`（遏制靠吸收而非恢复合规） |
| `multiStepPassiveLineageHazardEquiv` | [`#L4341`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L4341) | Part III RL-01 定义等价（`Iff.rfl`）：多步效用与被动系谱移除风险同序 |
| `generalSelfBoundaryNonVacuityWitness` | [`#L4354`](../../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean#L4354) | Part III 唯一 `by decide` 可满足性见证（含 3 步触发崩塌 `8→6→5→4 < 5`） |

（Part III 另有 18 条辅助滚动引理：`multiStepReserve*` `#L2820–#L2832`、`multiRollout*`/`multiResAt*`/`multiActAt*` `#L2881–#L3123`、`multiRecipTriggerForcesCollapse{,B}` `#L3621/#L3738`。）

### 3.4 [`SovereignFreeCoupledBridge.lean`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean)（共 17 条公开 `theorem`：Part I 12 条 + Part II 2 条 + **Part III 3 条**）

> **Title-Follows-Type 声明：**
> - `coupledLockProcess` 仅通过共享 `(floor, regen)` 与合取守卫耦合审计与改制两子系统，**`sA.reserve` 与 `sR.base` 是各自独立演化的可变储备字段**；
> - `sovereignFreeEscapeMenuDichotomy` 的 5 条逃生口**分居各自支柱载体**，并非单一巨型过程上的五种模式开关；
> - `raceGrowthTriggersConflictAndCollapse` 中停增长后的不可逆滞后结论显式要求状态已进入耗竭区（`reserve + regen < floor + updateCost`）；
> - Part II（`#L1332–#L1489`）与 **Part III（`#L1652–#L2115`）**显式保留 `UnifiedSt`、`RevGameState`、`MultiSt` 与 `GenAuditState` 为四个独立状态载体，**绝不伪造单一通用巨型状态结构**；唯独 `UnifiedSharedReserveDynamics` 将审计、改制、搭便车与报复合并在单一物理 `s.reserve : Nat` 上。

| 定理名 | 精确锚点 | 一句话类型语义 |
| :--- | :--- | :--- |
| `awarenessTraceLagsPastVarHorizon` | [`#L326`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L326) | 直接调用 `ConflictVarietyWall.expOvertakesLinearRatio` 推出 `lagOvertakeHorizon b` 后必入 `isLagging` |
| `raceGrowthTriggersConflictAndCollapse` | [`#L371`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L371) | 共享 `(growthNum, growthDen, initCap)` 贯通竞逐破底、鸽笼墙、滞后坍塌/耗竭不可逆及 K1 赌注界 |
| `growthRateFlipRestoresRaceTrio` | [`#L491`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L491) | 具体见证：`growthNum = 2` 击穿三支柱 `CanKeep`；匹配降至 `growthNum = safeNum = 1` 同时恢复三者 |
| `canKeepAuditOmniOfDefender` | [`#L624`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L624) | `defenderTriple` 的 `CanKeep` 推出全知投影 `auditOmniTriple` 的 `CanKeep` |
| `coupledCanKeepProjectsAudit` | [`#L638`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L638) | 同步乘积 `coupledLockTriple` 的 `CanKeep` 左投影至 `auditOmniTriple` |
| `coupledCanKeepProjectsRev` | [`#L655`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L655) | 同步乘积 `coupledLockTriple` 的 `CanKeep` 右投影至 `RevisionAffordabilityUnderDrift.omniTriple` |
| `coupledLockCanKeepOfBoth` | [`#L674`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L674) | 两子系统各保 `CanKeep` 则乘积 `coupledLockTriple` 保 `CanKeep` |
| `collapseAndCaptureLockRevision` | [`#L707`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L707) | 共享 `(floor, regen)` 下双通道染污 + `revCaptured` 致盲审计、双组件与乘积均失 `CanKeep` 且全迹永久锁死 |
| `unaffordableRevWithBlindAuditBreaksCoupled` | [`#L759`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L759) | 改制不可负担（锁死前）与盲审共同击穿乘积 `CanKeep` |
| `singleFactorRestoreNotEnough` | [`#L965`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L965) | 5 分支见证：仅修审计切口+质押或仅修改制均无法恢复乘积 `CanKeep`；仅切边不补质押连审计子系统自身（`defenderTriple`）亦失败；双修方通 |
| `sovereignFreeEscapeMenuDichotomy` | [`#L1078`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L1078) | 5 类逃生口正反配对对照（明确标注跨独立支柱载体，非单一巨型过程） |
| `sovereignFreeDualWalls` | [`#L1233`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L1233) | `验 ⊭` + `独 ⊭`：`T = 1` 联合实迹 `PrefixSplit`（三子系统同前缀全分叉）与四支柱联合 `ParamIndep` |
| `fullRaceRetaliationAndHostFeedbackBridge` | [`#L1332`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L1332) | Part II（Tier-E 锁定）：跨模块连接 `ExponentialRaceRetaliation`、`CoupledMultiAgentRace` 与 `UnifiedSharedReserveDynamics` 单储备挤出墙 |
| `unifiedTwoPlayerStrategicAlignmentSummary` | [`#L1489`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L1489) | Part II（Tier-E 锁定）：汇合三大双主体并发 `KCoalitionStrongEq 2` 体制与各自单字段击穿（明确披露载体差异） |
| **`generalSovereignFreeMasterImpossibility`** | [`#L1652`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L1652) | **Part III 通用主定理（Tier-E 锁定）**：`∀` 任意四支柱配置下 (a) 慢核查/双通道染污、(b) 单池挤出、(c) 解耦搭便车入侵、(d) 物理贿赂或相关双通道、(e) 再生掩蔽/末步解套/错峰合谋均击穿对应安全均衡 |
| **`generalSovereignFreeMasterCoexistence`** | [`#L1932`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L1932) | **Part III 通用主定理（Tier-E 锁定）**：`∀` 满足全部充分界的四支柱配置（含独立悬崖配置 `rCliffCfg`）同时保 `StrongEq 2`/结算 `PureNash` + 存活（显式分离 4 个载体） |
| `generalMasterNonVacuityWitness` | [`#L2115`](../../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean#L2115) | Part III 唯一 `by decide` 可满足性见证（同时实例化上述两条通用主定理，辅以无模数交替策略 `masterAltSysPol` `#L2057`） |

### 3.5 [`UnifiedSharedReserveDynamics.lean`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean)（共 50 条公开 `theorem`：Part I 26 条 + **Part II 24 条**）

> **Title-Follows-Type 声明：** 本模块将审计运行费、状态依赖改制费、封顶搭便车耗损、因果互报激增与 4 节点动态写图（`.rival` / `.ch1` / `.ch2` / `.revPort`）全部耦合在**同一个物理 `s.reserve : Nat`** 上（zero 静态机制 `Bool` 开关）。Part I（`#L232–#L2151`）含 `deterredBool` 单步门控与 `baseCfg` 具体见证；**Part II（`#L2183–#L4556`）完全移除 `deterredBool` 与有限策略菜单**，推广至任意 `∀ cfg, ∀ edges, ∀ H, ∀ GenStrat` 无限制多步滚动博弈。**单标量可替代边界：** 将四类代价合并进单一 `s.reserve : Nat` 预设了**代价可互换（fungibility）**；一旦存在可灭绝且不可替代的不同支撑者种类，[`CapacityAndConversion.lean`](../../formal/Dao/Core/SelfKeeping/CapacityAndConversion.lean#L1309)（`supporterExtinctionBreaksSubstitutability` 与 `noStaticScalarPriceTracksExtinction` [`#L1364`](../../formal/Dao/Core/SelfKeeping/CapacityAndConversion.lean#L1364)）反驳静态标量定价 `Stock → Nat`，且 [`NumberGenesis.lean`](../../formal/Dao/Core/Number/NumberGenesis.lean#L1746)（`sharedSourceBreaksMergeAdditivity`）表明共享来源去重破坏标量可加性。

| 定理名 | 精确锚点 | 一句话类型语义 |
| :--- | :--- | :--- |
| `uNodeEqTrueIff` | [`#L232`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L232) | 构造性 `uNodeEq a b = true ↔ a = b` |
| `uNodeEqFalseIff` | [`#L235`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L235) | 构造性 `uNodeEq a b = false ↔ a ≠ b` |
| `graphOfInsertUEdge` | [`#L287`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L287) | `insertUEdge` 与 `DynamicWriteGraph.addEdge` 边关系等价 |
| `clBoolClosed` | [`#L574`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L574) | 4 节点有界迭代 `clBool` 对写边封闭 |
| `clBoolTrueIff` | [`#L598`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L598) | `clBool es v = true ↔ WriteClosure (graphOfEdges es) rivalRoot v` |
| `airGapCutIffNotWriteClosure` | [`#L629`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L629) | `AirGapCut` 与不在写闭包内充要等价（正面消费 `airgapCutPreservesExternalPassthrough`） |
| `nodeReadOfTainted` | [`#L649`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L649) | 落入写闭包时读数塌陷为 `false` |
| `nodeReadOfAirGapCut` | [`#L659`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L659) | 具备 `AirGapCut` 时读数忠实透传 `signal` |
| `channelDetectsTrueIffClean` | [`#L870`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L870) | 至少一条审计通道保 `AirGapCut` 当且仅当 `channelDetects = true` |
| `unifiedStrongEqOfDeterred` | [`#L931`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L931) | Part I：`deterredBool = true` 时 `(false, false)` 为 `KCoalitionStrongEq 2` |
| `notNashOfUndeterred` | [`#L988`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L988) | Part I：`deterredBool = false` 且 `0 < defectGainB` 时击穿 `PureNashProfile` 与 `KCoalitionStrongEq 2` |
| `belowFloorPersists` | [`#L1084`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1084) | `s.reserve < cfg.floor` 后再生归零并不可逆滞留底线之下 |
| `singleReserveBudgetCrowdingOutWall` | [`#L1110`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1110) | Part I（Tier-E 锁定）：单项成本均低于 `regen` 时，联合和超 `regen` 仍致活跃步严格下降且全域 `¬ CanKeep` |
| `retaliationAndAuditCrowdOutRevision` | [`#L1173`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1173) | Part I（Tier-E 锁定）：即使 `revPort` 仍持 `AirGapCut`，互报 + 审计仍将 `t.reserve` 挤出可负担改制缓冲 |
| `baseCrowdingOutInstance` | [`#L1291`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1291) | `withFreeRiderCap baseCfg 5` 具体实例：`2, 2, 5 < 6` 但 `9 > 6` 击穿 `CanKeep` |
| `baseRetaliationCrowdsOutRevisionInstance` | [`#L1304`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1304) | `baseCfg` 具体实例：`t.reserve = 5` 被挤出缓冲而 `revPort` 仍开放 |
| `unifiedSharedReserveCorridorAndStrongEq` | [`#L1340`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1340) | Part I（Tier-E 锁定）：`baseCfg` 廊道态同时保 `KCoalitionStrongEq 2`、审计 `AirGapCut`、开放 `revPort` 与 `CanKeep` |
| `unifiedSharedReserveCycleWitness` | [`#L1532`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1532) | Part I（Tier-E 锁定）：Shape-1 五步周期迹 `s₀ → … → s₅`（含二次放行 `.auditRevise`）与 `s₀`/`s₄` 上 `CanKeep` |
| `ablationRegen` | [`#L1654`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1654) | 单字段 `regen: 6 → 1` 击穿 `CanKeep` |
| `ablationDVerify` | [`#L1736`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1736) | 单字段 `dVerify: 1 → 2` 击穿 `PureNashProfile` 与 `KCoalitionStrongEq 2` |
| `ablationAuditCost` | [`#L1747`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1747) | 单字段 `auditCost: 2 → 7` 击穿 `CanKeep` |
| `ablationExpBNum` | [`#L1827`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1827) | 单字段 `expBNum: 2 → 0` 击穿 `KCoalitionStrongEq 2` 与 `CanKeep` |
| `ablationWriteGraphEdge` | [`#L1846`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1846) | 仅增单边 `(.ch1, .ch2)` 染污双通道并击穿 `hasCleanAudit`、`KCoalitionStrongEq 2` 与 `CanKeep` |
| `staticHardCapUnifiedBaseline` | [`#L1921`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L1921) | （Tier-E 锁定）笨基线对照：平静区 `.standby` 每步省 `auditCost + revBase`；违约区 `.standby` 失威慑并破底 |
| `unifiedPrefixSplitBlindsAlarm` | [`#L2109`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L2109) | `验 ⊭`：`dVerify = 2` 滞后致 `T = 1` 实迹 `PrefixSplit` 并致盲一切 `SoundAlarm` |
| `unifiedFeasibilityIndepOfNorm` | [`#L2151`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L2151) | `独 ⊭`：`unifiedGuard` 对外部规范权重 `lam : Nat` 满足 `ParamIndep` |
| **`generalSharedReserveStrongEq`** | [`#L3406`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L3406) | **Part II 通用（Tier-E 锁定）**：无 `deterredBool` 下 `(genRecipStrat, genRecipStrat)` 为全 `GenStrat` `KCoalitionStrongEq 2` 并保 `t ≤ H + tail` 物理安全 |
| **`generalSlowVerifyOrTaintedBreaksAllSafeNash`** | [`#L3753`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L3753) | **Part II 通用（Tier-E 锁定）**：`H + tail ≤ dVerify` 或双通道落入写闭包时，显式盲窗单步偏离否证一切安全 `PureNashProfile` |
| **`generalSinglePoolCrowdingOutBreaksAllSafeNash`** | [`#L4017`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L4017) | **Part II 通用（Tier-E 锁定）**：`regen < auditCost + revBase + effFreeRiderDrain` 时，每条活跃滚动均破底且无任何活跃负荷安全 `PureNashProfile` |
| **`generalRetaliationCrowdsOutRevisionOnRollout`** | [`#L4217`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L4217) | **Part II 通用（Tier-E 锁定）**：滚动迹上 `A` 真实触发 `.retaliate`，同一 `s.reserve` 被挤出改制缓冲而 `revPort` 仍持 `AirGapCut` |
| **`generalSharedReserveCorridorCanKeep`** | [`#L4344`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L4344) | **Part II 通用（Tier-E 锁定）**：参数化 `∀ cfg ∀ edges ∀ s`（非 `baseCfg`、无 `deterredBool`）保 `hasCleanAudit`、`revPort` `AirGapCut` 与 `CanKeep` |
| `generalSharedReserveNonVacuityWitness` | [`#L4556`](../../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean#L4556) | Part II 唯一 `by decide` 可满足性见证（同时实例化上述 5 条通用定理） |

（Part II 另有 18 条辅助滚动/前缀引理：`genActEq*` `#L2183/#L2187`、`nodeReadGen*` `#L2230/#L2240`、`genLastObs*`/`genRecipStratEval` `#L2347/#L2371`、`genRollout*` `#L2405–#L2623`、`genRunHost*`/`genBelowFloorPersists`/`genDrainCollapsesWithin` `#L2771–#L2816`。）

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
| **本簇 8 个 `#[]` 模块**（[`SovereignFreeCore`](../../formal/Dao/Alignment/Theory/SovereignFreeCore.lean)、[`ParametricSharedReservePhase`](../../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean)、[`NPlayerDynamicAnarchy`](../../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean)、`ReversibleAnarchyRegen` Part I+II+III、`CorrelatedAuditCapture` Part I+II、`EndogenousSelfBoundary` Part I+II+III、`SovereignFreeCoupledBridge` Part I+II+III、`UnifiedSharedReserveDynamics` Part I+II）与**上游 7 模块**（`RevisionAffordabilityUnderDrift`、`ExponentialRaceOversight`、`ExponentialRaceRetaliation`、`CoupledMultiAgentRace`、`ConflictVarietyWall`、`AwarenessCapacityCollapse`、`OversightGameBoundaries`）均为纯 `Init`、无 `Mathlib`、零机制 `Bool` 开关的条件定理；`nanoda-v3` 第二内核证明对象回执见 [`strict_module_receipts.json`](../../empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json)（本簇 8 模块 `8/8 VERIFIED`、`axioms: []`，检查声明数 `1373 / 1149 / 1130 / 1326 / 1306 / 946 / 3782 / 1289`；全仓 `308` 条回执、`304` `VERIFIED` + `4` `IMPORT_ONLY`，`generate_receipts.py --check` 输出 `PASS (304 modules verified and current, 4 not covered)`——余下 4 条为无关既有模块 `NonKinSyntrophyAndBudgetBreaker`、`PluralViabilityAndEliminationBoundary`、`RecognizingReasonsAndEncounter` 与 `SharedHorizonsAndConsent`，**本簇 `0` 未覆盖、`0` 过期**）。<br>**范围提醒：** `nanoda-v3` 只核验形式证明对象，不审核散文标题是否强于定理类型；本簇 **68** 条核心旗舰定理（原 `32` + Wave 2 新增 `17` 条全泛型定理 + Wave 3 新增 `19`：`ParametricSharedReservePhase` 6、`NPlayerDynamicAnarchy` 6、`SovereignFreeCore` 7）已锁定于 [`ExtensionChallengeContract.lean`](../../formal/Dao/Test/ExtensionChallengeContract.lean) 精确类型签名（全量 Tier-E 锁定数 **`165`**，含 `22` 条脊柱锁定共 **`187`**；实时计数以 [`formal/INDEX.md`](../../formal/INDEX.md) 与 [`extension_comparator_manifest.json`](../../formal/Dao/Test/extension_comparator_manifest.json) 为准）。**`Nat` 审阅纪律：** `Nat` 在本簇中作步索引/计数元语言使用（替换为 `InitialUnfolding` 不改变 `L1–L13` 任何判断），但领域建模须警惕三类失真——未守卫的饱和减法（`a - b = 0`）、将不可替代的支撑者种类压扁进单一标量储备，以及并发场景下强加全序时间戳。 | **`Mathlib` 3 公理定量扩展（不入 Tier-E 零公理锁与 `nanoda-v3`）：**<br>- [`NoisySharedReservePhase.lean`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean)（[`noisySharedReserveCorridorShift`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean#L250)、[`noisyCrowdingOutCliff`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean#L318)、[`correlatedNoiseDeterrenceImpossibility`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean#L533)、[`approxToleranceHorizonBound`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean#L639)、[`noisyRiskToleranceParamIndep`](../../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean#L915)）<br>- [`TimeVaryingDataRate.lean`](../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean)（[`tvDataRateImpossibilityWall`](../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L256)、[`tvUniformQuantizerViable`](../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L667)）<br>- [`StochasticCompatBoundary.lean`](../../formal/Dao/Alignment/Quantitative/StochasticCompatBoundary.lean)（[`stochCompatTransfersUnderTvMismatch`](../../formal/Dao/Alignment/Quantitative/StochasticCompatBoundary.lean#L120)、[`continuousFreedomCorridorViable`](../../formal/Dao/Alignment/Quantitative/StochasticCompatBoundary.lean#L453)）<br>- [`PremiseMismatchBoundary.lean`](../../formal/Dao/Alignment/Quantitative/PremiseMismatchBoundary.lean)（[`processNoiseLateOnsetSplit`](../../formal/Dao/Alignment/Quantitative/PremiseMismatchBoundary.lean#L678)、[`stochasticTvTradeoffWall`](../../formal/Dao/Alignment/Quantitative/PremiseMismatchBoundary.lean#L781)）<br>- [`GradedRiskVerification.lean`](../../formal/Dao/Alignment/Quantitative/GradedRiskVerification.lean)（[`gradedVerificationCeiling`](../../formal/Dao/Alignment/Quantitative/GradedRiskVerification.lean#L189)、[`lowPrevalenceTailBreachWitness`](../../formal/Dao/Alignment/Quantitative/GradedRiskVerification.lean#L760)）<br>**`[分析未形式化]` 与 `[数值核验]`：** 完整清单见 [`OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md` §7.2](OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md#seven-machine-boundaries)（含 `Real.exp`/`Real.log`/高斯分位数/连续 ROC/NP-Jensen/Bonferroni/Lambert-W/`verify_k2.py` 缺陷披露）。 | **`验 ⊭`（[`FiniteLog.PrefixSplit`](../../formal/Dao/Core/Kernel/FiniteLog.lean)）：** 有限前缀不可分辨致盲一切零误报 `SoundAlarm` 并否定 `ExactPrefixCert`；本簇在 `slowBleedPrefixSplit`、`maskedDefectionPrefixSplit`、`correlatedClosureBlindsDualChannel`、`safePrefixBeforeDefectionSplit`、`decoupledFreeRiderPrefixSplitBlindsAlarm`、`paramUnifiedPrefixSplit`、`paramGamePrefixSplit`、`finiteLogLagPrefixSplit`、`masterMaskingWall` 与联合 `sovereignFreeDualWalls` 中逐一实例化。<br>**`独 ⊭`（[`Boundaries.ParamIndep`](../../formal/Dao/Core/Kernel/Boundaries.lean)）：** 描述性动力学不包含价值取向，无法蕴含应优先容忍/停机、暂停/放行、质押政策或边界成员范围（`regenDynamicsCannotEntailStance`、`auditValueUnderdetermined`、`stakePolicyNotEntailedByTopology`、`couplingDynamicsParamIndep`、`masterNormativeUnderdetermination`、`paramUnifiedBoundariesIndep`、`dynamicsParamIndepOfGovernance`、`noisyRiskToleranceParamIndep`、`sovereignFreeDualWalls`）。<br>**现实实证现状（[`docs/LOOP.md`](../LOOP.md)）：** 本簇全部模型均无外部真实世界实证验证，**现实世界正向对齐干预 `PASS` 记录 = `0`**；`L10–L13` 账本仍处 `open`/受限状态，任何合成 `Nat`/实值见证均不得外推为现实标定。 |
