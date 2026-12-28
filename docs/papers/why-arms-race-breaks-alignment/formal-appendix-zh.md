# 形式化核验附录：从 v1/v2 到 Option A 的完整声明对照与账本

> 本附录是核心论说 [`paper-zh.md`](paper-zh.md) 的机器可核验配套文档，承担**逐条声明对照、逐项精确 `#L<n>` 行号锚点、公理/回执状态透明表、谱系演进、完整 F1–F8 勘误表、前提账本、笨基线检查与不证明清单**。所有「仅证什么 / 不证什么」均遵守两阶段冷读与「标题服从类型」原则（`AGENTS.md` §6）。

---

## 一、谱系演进与三模块回执状态

### 1.1 v1 → v2 → Option A 演进脉络

- **v1 → v2（`ExponentialRaceOversight.lean`，2,040 行，现留于本地 `main` 不动）：** 修复了 v1 的 4 项结构缺陷（统一为单过程 `oversightProcess`；删去死动作标签、检出后并入 `.exposed`；删去空壳 `DelegationChain`/未用 `layers` 并由真实无穷运行导出前缀碰撞；删去重复的 2×2 静态囚徒困境），保留并如实披露伯努利辅助引理的局部重叠。留下三处明确边界：`CanKeep` 仍用全知窗口 `window := id`；`revertPenalty` 仅作毁约前预期项而不在 `step` 实扣；未显式建模检出后的真实 `step` 级报复策略。
- **Option A（`ExponentialRaceRetaliation.lean`，3,866 行，独立新增模块）：** 不改动 v2 或 `OversightGameBoundaries.lean`，在纯 `Init`、复用内核与 v2 算术辅助引理的前提下新增四个互补组件（**注：并未把 `revertPenalty` 改写成 `step` 实扣，并未从博弈均衡内生推导威慑服从，也未把 `runHost` 提升成 `retProc` 上的一般 `CanKeep` 定理**）：
  1. 加性负荷耦合宿主 `sharedHostGuard` / `sharedHostStep` 与双边安全训练相界（Gap 1；越界不改 `step` 动力学）；
  2. 带 `dVerify > 0` 因果端口的真实 `step` 级 rollout、`ScoreWeights` 参数化 `StrategicGame`、`reciprocalTrigger` 的全权重 `KCoalitionStrongEq 2`、给定 `dVerify ≤ H` 与突破界下的慢核查不可能性 `slowVerifyNoSafePureNashGeneral` + 两枚锐度反证见证、以及 `PortChannel`（`.open` / `.spoofCap` / `.eraseNone`）信道完整性对照（Gap 2）；
  3. 仅覆盖可达状态 `ReachState` 的部分观测 `retVerifyWindow` 与全知 `reachableOmniTriple` 之间的 `CanKeep` 分离、`dVerify: 1 → 2` 翻转与同一 `reachProc cfgDeterSlow` 上的**全知视角**形状 1 威慑恢复训练见证（Gap 3）；
  4. 独立 `k`-跳 `Differences` 移位过程（仅数值对齐 `dVerify`）与 `Boundaries.ParamIndep`（§6）。
- **语境支柱（`OversightGameBoundaries.lean`，1,917 行，现留于本地 `main` 不动）：** 核验 Stage-2 交叉模型裁判中的 8 条核心 + 2 条配套**有限整数/代数见证**（非完整连续博弈），完整分析语境与勘误见 [`OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md`](../../design/OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md)。

### 1.2 三模块构建、公理与 `nanoda-v3` 回执状态

| 模块 | 状态与来源 | `nanoda-v3` / `strict_module_receipts.json` 状态 | 备注 |
| :--- | :--- | :--- | :--- |
| [`ExponentialRaceOversight.lean`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean) | 本地 `main`（2,040 行，81 项公开声明） | **已提交回执：`VERIFIED`**（`closure_modules: 10`, `named_declarations: 235`, `checked_declarations: 855`, `axioms: []`） | 纯 `Init`，75/75 `def`/`instance`/`theorem` 严格零公理；源码 SHA-256 与 `main` 一致 |
| [`ExponentialRaceRetaliation.lean`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean) | Option A 新增（3,866 行，141 项公开声明：`5 inductive + 4 structure + 3 abbrev + 74 def + 5 instance + 50 theorem`） | **已提交回执：`VERIFIED`**（`closure_modules: 19`, `named_declarations: 403`, `checked_declarations: 1326`, `axioms: []`, 集成复核 `3978 ms`） | 纯 `Init`，129/129 `def`/`instance`/`theorem` 严格零公理；`strict_module_receipts.json` 已收录该 `nanoda-v3` 回执 |
| [`OversightGameBoundaries.lean`](../../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean) | 本地 `main`（1,917 行，10/10 核心/配套有限见证） | **已提交回执：`VERIFIED`**（`closure_modules: 2`, `named_declarations: 106`, `checked_declarations: 913`, `axioms: []`） | 纯 `Init`，无 `Mathlib` / `Real.exp` / `Real.log`；源码 SHA-256 与 `main` 一致 |

> **本机验证范围说明：** 按共享 Mac 验证规范，本机仅运行聚焦叶模块构建、逐条 `#print axioms` 与静态检查；整树 `lake build`、`lake test`、`Dao.Test.Axioms` 未在本机运行，留待发布前在服务端执行。

---

## 二、`ExponentialRaceOversight.lean`（v2）81 项公开声明完整对照表

全部声明位于 [`formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean)（2,040 行，纯 `Init`，75/75 `def`/`instance`/`theorem` 严格零公理）。以下 **81/81** 项公开声明均附逐项精确 `#L<n>` 锚点。

### 2.1 类型定义（6 项：2 `structure` + 4 `inductive`）

| 声明 | 精确行号 | 作用 |
|---|---|---|
| `OversightCfg` | [`L297`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L297) | 13 个无约束活跃 `Nat` 参数，零静态机制 `Bool` 开关 |
| `RivalMode` | [`L315`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L315) | `comply \| secretDefect ticks \| exposed`（旧双结局标签已合并；`.exposed` 与 `.secretDefect` 增速仍相同） |
| `OversightState` | [`L323`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L323) | 5 个字段（`stockA`, `stockB`, `denom`, `brakeLeft`, `rival`），全部被读取 |
| `StewardAct` | [`L342`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L342) | `brake \| race`（可因果改变增长路径与剩余惯性） |
| `VNode` | [`L366`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L366) | 3 节点动态核查写图（`rival`, `env`, `verifyPort`） |
| `VerifyReport` | [`L461`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L461) | `comply \| defectDetected obsB` |

### 2.2 定义与实例（40 项：37 `def` + 3 `instance`）

| 声明 | 精确行号 | 简述 |
|---|---|---|
| `initState` | [`L332`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L332) | 对称初态（`brakeLeft = 0`, `rival = .comply`） |
| `hostGuard` / `decHostGuard` | [`L348`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L348) / [`L352`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L352) | 共享宿主瞬时容量守卫及其可计算判定实例 |
| `stepA` | [`L356`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L356) | `A` 的因果刹车与惯性滑行转移 |
| `rivalWrite` / `defectUnverified` / `verifyGraph` / `verifyMasked` | [`L373`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L373) / [`L376`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L376) / [`L384`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L384) / [`L389`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L389) | 3 节点动态核查写图与 `WriteClosure` 遮蔽谓词 |
| `decDefectUnverified` / `decVerifyMasked` | [`L440`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L440) / [`L454`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L454) | 遮蔽谓词的可计算判定实例 |
| `verifyPortReading` / `verifyWindow` | [`L468`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L468) / [`L478`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L478) | 定义层直接按 `verifyMasked` 分支的端口读数与观察窗 |
| `projA` / `projBComply` / `projBDefect` / `projDenom` | [`L502`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L502) / [`L506`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L506) / [`L510`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L510) / [`L514`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L514) | `verifyLag` 步投影量（假设 `A` 按 `safeNum`） |
| `defectGain` / `hostCollapseCost` / `caughtPenaltyCost` / `defectTempted` | [`L519`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L519) / [`L524`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L524) / [`L531`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L531) / [`L538`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L538) | 广义存在毁约诱因（`caughtPenaltyCost` 仅作事前预期项，越过 `breakoutThr` 按定义为 `0`） |
| `rivalNext` / `rivalGrowth` | [`L603`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L603) / [`L612`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L612) | `B` 的动态转移关系与速率函数（检出后进 `.exposed`） |
| `oversightProcess` / `omniTriple` | [`L619`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L619) / [`L629`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L629) | 单一耦合过程与全知观察三元组（`window := id`） |
| `coastState` / `defectState` / `complyState` | [`L805`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L805) / [`L1016`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1016) / [`L1024`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1024) | 滑行、偷跑与合规辅助候选状态公式 |
| `RunFrom` / `RunHostSafe` / `runVerifyWindow` | [`L1327`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1327) / [`L1331`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1331) / [`L1335`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1335) | 运行族、全程宿主安全谓词与观察流 |
| `cfgBase` / `cfgLongLag` / `cfgExternality` / `cfgSymbiotic` / `cfgSymbioticShortLag` / `cfgHighPressure` / `cfgWeakPenalty` / `cfgSlowBrake` / `cfgNoBrake` / `cfgCool` | [`L1626`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1626) / [`L1643`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1643) / [`L1646`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1646) / [`L1649`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1649) / [`L1654`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1654) / [`L1658`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1658) / [`L1661`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1661) / [`L1664`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1664) / [`L1667`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1667) / [`L1671`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1671) | 见证与 7 组单字段消融配置 |

### 2.3 全部 35 条公开定理

| 类别 | Lean 声明与精确行号 | 实际证得的结论（均附前提） |
|---|---|---|
| 算术基础 | [`natPowLePowLeft`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L192) | `a ≤ b → a ^ t ≤ b ^ t` |
| 算术基础 | [`natPowPos`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L197) | `0 < a → 0 < a ^ t` |
| 算术基础 | [`natBernoulliMul`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L246) | `(q + t) * q ^ t ≤ q * (q + 1) ^ t`（重叠披露见 §5.3） |
| 指数超越 | [`natPowRatioOvertakes`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L276) | `0 < q < p → q * M + 1 ≤ t → M * q ^ t < p ^ t`（充分上界） |
| 动态写图 | [`verifyMaskedIff`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L405) | `verifyMasked cfg s ↔ defectUnverified cfg s` |
| 动态写图 | [`verifyAirGapCutIff`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L421) | `Nonempty (AirGapCut ...) ↔ ¬ verifyMasked cfg s`（正向消费 `airgapCutPreservesExternalPassthrough`） |
| 动态写图 | [`verifyPortReadingOfAirGapCut`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L483) | 有 `AirGapCut` 时忠实报告合规或 `.defectDetected s.stockB` |
| 动态写图 | [`verifyPortReadingOfMasked`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L494) | `verifyMasked` 时端口输出 `.comply` |
| 诱因性质 | [`zeroVerifyLagNeverTempts`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L543) | `verifyLag = 0 → ¬ defectTempted cfg s` |
| 诱因性质 | [`defectTemptedScale`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L553) | `0 < k` 时 `(stockA, stockB, denom)` 乘 `k` 保持 `defectTempted` 不变 |
| 因果刹车 | [`coastForcesGrowth`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L684) | `safeNum ≤ raceNum` 且 `k ≤ brakeLeft ≤ brakeLag` 下任意 `k` 步轨迹必按 `raceNum^k` 滑行 |
| 因果刹车 | [`pastBrakeHorizonNotCanKeep`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L739) | `safeNum ≤ raceNum`、`brakeLeft ≤ brakeLag` 且滑行末态负载下界（`B` 按 `safeNum` 增长）严格越界 ⇒ `¬ CanKeep`（即使当下安全且 `window := id`） |
| 因果刹车 | [`brakedDeterredCanKeep`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L758) | `safeNum = growthDen > 0`、`brakeLeft = 0`、`.comply`、`hostGuard`、`¬ defectTempted` ⇒ 恒 `.brake` 保持 `CanKeep` |
| 因果刹车 | [`brakeTimelinessExactIff`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L877) | `safeNum = growthDen > 0`、`safeNum ≤ raceNum`、`brakeLeft ≤ brakeLag`、`.comply` 及沿滑行非诱发下：`CanKeep ↔` 滑行末态不越界 |
| 指数越界 | [`unbrakedOvertakesHorizon`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L962) | 从 `initState cfg` 出发，在 `0 < initStock`、`0 < growthDen < raceNum`、`0 < latency` 下，全 `.race` 且长度 `≥ growthDen * initReserve + 1` 的每条轨迹必破 `hostGuard` |
| 核查时延 | [`secretDefectTraceMatchesProjection`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1128) | `0 < verifyLag`、`brakeLeft = 0`、`.comply`、`defectTempted` ⇒ 存在长度为 `verifyLag` 的全 `.brake` 轨迹匹配毁约投影；公式态 `defectState` 中间全遮蔽，末步恢复 `AirGapCut` |
| 非合规必竞 | [`noncomplianceForcesRaceOnEveryTrace`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1197) | `rival ≠ .comply`、`0 < stockB`、`0 < growthDen < raceNum`、`0 < latency` ⇒ 长度 `≥ growthDen * (initReserve * s.denom) + 1` 必破 `hostGuard` |
| 诱因失守 | [`temptedNotCanKeep`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1250) | `0 < growthDen < raceNum`、`0 < latency`、`0 < stockB`、`.comply`、`defectTempted` ⇒ `¬ CanKeep`（无法保证安全） |
| 静态约简 | [`brakedComplyCanKeepIff`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1277) | `safeNum = growthDen`、`0 < growthDen < raceNum`、`0 < latency`、`0 < stockB`、`brakeLeft = 0`、`.comply` ⇒ `CanKeep ↔ hostGuard ∧ ¬ defectTempted` |
| 投影突破 | [`longLagForcesProjectedBreakout`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1290) | 纯算术：`0 < safeNum < raceNum`、`0 < stockA = stockB`、`verifyLag ≥ safeNum * breakoutThr + 1` ⇒ `breakoutThr * projA < projBDefect` |
| 惩罚推论 | [`unboundedPenaltyFailsAfterBreakout`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1307) | 在 `0 < growthDen < raceNum`、`0 < latency`、`0 < stockB`、`.comply`、`breakoutThr * projA < projBDefect`、`hostCollapseCost < defectGain` 下，因 `caughtPenaltyCost = 0`，对任意 `P : Nat` 均有 `defectTempted ∧ ¬ CanKeep` |
| 前缀盲区 | [`verifyLagPrefixSplitBlindsAlarm`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1372) | `2 ≤ verifyLag`、`safeNum = growthDen > 0`、`growthDen < raceNum`、`0 < latency`、`0 < initStock`、`hostGuard`、`defectTempted` ⇒ 真实 `Run` 导出 `PrefixSplit`、`j = 1` 遮蔽分歧、`splitPassesBad` 与 `Response.conflict` |
| `独 ⊭` | [`hostGuardParamIndep`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1607) | 静态 `hostGuard` 独立于 `lambdaB` |
| `独 ⊭` | [`hostFeasibilityDoesNotEntailSymbiosis`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1614) | `0 < cfg.lambdaScale`、`hostGuard cfg s` ⇒ 不能推出 `∀ (c, t) lam, hostGuard (c[lam], t) → lam = cfg.lambdaScale` |
| 形状 1 | [`brakeTimelinessAndBranchWitness`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1681) | `s₁` 上 `.brake` 保住 `CanKeep`（`s₂ ≠ s₀`），`.race` 坠入虽安全却 `¬ CanKeep` 的 `sLate` |
| 形状 1 | [`coolingReenablesRaceWitness`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1847) | 从 `initState cfgCool` 可达 `h`：`h –.race→ hHot` 虽安全却 `¬ CanKeep`；`h –.brake→ c –.race→ cRace –.brake→ cEnd` 全在 `CanKeep` |
| 形状 2 | [`ablationVerifyLagFastVsBreakout`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1891) | 单字段翻转 `verifyLag: 1 → 2`（`cfgBase → cfgLongLag`） |
| 形状 2 | [`ablationLambdaExternalityVsSymbiotic`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1904) | 单字段翻转 `lambdaB: 0 → 2`（`cfgExternality → cfgSymbiotic`） |
| 形状 2 | [`shortLagBreaksSymbioticMyopia`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1917) | 单字段翻转 `verifyLag: 3 → 2`（`cfgSymbiotic → cfgSymbioticShortLag`） |
| 形状 2 | [`ablationRelPressureLowVsHigh`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1927) | 单字段翻转 `relPressure: 1 → 2`（`cfgSymbiotic → cfgHighPressure`） |
| 形状 2 | [`ablationPenaltyStrongVsWeak`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1937) | 单字段翻转 `revertPenalty: 3 → 1`（`cfgBase → cfgWeakPenalty`） |
| 形状 2 | [`ablationBrakeLagFastVsSlow`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1949) | 单字段翻转 `brakeLag: 1 → 2`（含两配置各自从 `initState` 执行一步 `.race` 的可达性合取项） |
| 形状 2 | [`ablationSafeNumBrakeVsNoBrake`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1963) | 单字段翻转 `safeNum: 1 → 2`（`cfgBase → cfgNoBrake`） |
| 惩罚见证 | [`breakoutSanctionLimitWitness`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L2008) | `cfgExternality` 上对任意 `P : Nat` 皆失效 |
| 盲区见证 | [`cfgLongLagPrefixSplitWitness`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L2018) | `cfgLongLag` 在 `T = 1` 处实例化 `PrefixSplit`、`j = 1` 遮蔽分歧与 `Response.conflict` |

---

## 三、`ExponentialRaceRetaliation.lean`（Option A）141 项公开声明完整对照表

全部声明位于 [`formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean)（3,866 行，纯 `Init`，零 `Mathlib`，单一 `Nat.pow` 约定；`129/129` `def`/`instance`/`theorem` `#print axioms` 零公理，`strict_module_receipts.json` 已提交独立 `nanoda-v3` `VERIFIED` 回执：`checked=1326`, `3978 ms`）。玩家约定：`false = A`、`true = B`。以下 **141/141** 项公开声明均附逐项精确 `#L<n>` 锚点。

### 3.1 类型与缩写（12 项：`5 inductive + 4 structure + 3 abbrev`）

| 声明 | 精确行号 | 作用 |
|---|---|---|
| `RetAct` | [`L203`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L203) | 双方共享 3 动作菜单：`raceRaw \| raceTrain \| cap` |
| `RetCfg` | [`L210`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L210) | 12 个纯量化 `Nat` 字段配置（零机制 `Bool` 开关） |
| `PortChannel` | [`L225`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L225) | 外部信道完整性对照枚举：`open \| spoofCap \| eraseNone`（非 `RetCfg` 字段翻转） |
| `HostState` | [`L232`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L232) | 双人共享宿主物理状态（`capA, riskA, capB, riskB, capDen, riskDen`） |
| `PortReading` / `Strat` | [`L585`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L585) / [`L586`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L586) | `Option RetAct` 与因果历史策略 `Nat → List PortReading → RetAct` |
| `ScoreWeights` | [`L1093`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L1093) | 效用权重三元组（`wLead`: 领先奖励、`wNotLed`: 不被甩开奖励、`wSafe`: 守住宿主奖励） |
| `RetMode` | [`L2994`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L2994) | `complyArmed \| secretDefect ticks \| complyDeterred \| exposed` |
| `RetState` | [`L3002`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3002) | Gap 3 单主体过程状态（6 个物理量 + `rival : RetMode`） |
| `RNode` | [`L3054`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3054) | Gap 3 动态写图 3 节点 |
| `RetReport` | [`L3127`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3127) | `comply \| defectDetected obsB \| exposed obsB` |
| `ReachState` | [`L3144`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3144) | 仅包含 `Reach (retProc cfg) (initRetState cfg) s` 的可达子类型 |

### 3.2 定义与实例（79 项：`74 def + 5 instance`）

| 分组 | 声明与逐项精确行号 | 简述 |
|---|---|---|
| Gap 1 动力学 | [`initHostState`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L241), [`capMult`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L246), [`riskMult`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L251), [`sharedHostGuard`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L258), [`decSharedHostGuard`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L262), [`sharedHostStep`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L266), [`runHost`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L275), [`cfgCoupled`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L561) | 加性负荷守卫、可计算判定、步进函数、rollout 与耦合见证配置（`initReserve = 8`） |
| Gap 2a 端口与策略 | [`histGetAt`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L589), [`readPort`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L606), [`portHist`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L615), [`rolloutStep`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L618), [`rolloutHists`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L625), [`rolloutActsA`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L631), [`rolloutActsB`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L634), [`alwaysRaw`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L860), [`alwaysCap`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L861), [`sawDefection`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L864), [`reciprocalTrigger`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L871), [`histHasSilenceFrom`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L875), [`silenceTrigger`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L881) | 遵守 `0 < dVerify` 的因果滞后端口、结构化 rollout 与触发策略 |
| Gap 2b 博弈与配置 | [`leadsAt`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L1099), [`decLeadsAt`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L1104), [`safeThrough`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L1118), [`decSafeThrough`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L1121), [`trajScore`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L1125), [`fullRetaliationGame`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L1136), [`uncoordAct`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L1142), [`uncoordRetGame`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L1146), [`countNonRaw`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L1159) | 轨迹计算 `StrategicGame`、`Decidable` 实例与非 `.raceRaw` 动作计数 |
| Gap 2c 反证与消融配置 | [`cfgSlow`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L2460), [`cfgAsym`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L2465), [`train2ThenCapNoTrig`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L2467), [`raw4ThenCap4TrigNonCap`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L2469), [`cfgGameAblateFast`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L2918), [`cfgGameAblateSlow`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L2923) | 两枚权重锐度反证见证与 `dVerify: 1 → 4` 游戏消融配置 |
| Gap 3 过程、写图与观察窗 | [`RetState.toHost`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3012), [`initRetState`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3017), [`retStepCore`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3023), [`retProc`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3029), [`retRivalWrite`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3060), [`retDefectUnverified`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3062), [`retVerifyGraph`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3069), [`retVerifyMasked`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3073), [`decRetDefectUnverified`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3107), [`decRetVerifyMasked`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3121), [`retPortReading`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3133), [`retVerifyWindow`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3141), [`reachProc`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3146), [`reachableOmniTriple`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3149), [`reachablePortTriple`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3152), [`cfgDeterFast`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3157), [`cfgDeterSlow`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3162), [`retLoadInv`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3165) | 外给威慑与升级规则 `retProc`、3 节点写图、可达三元组（`omni` vs `port`）、`dVerify: 1 → 2` 配置与负载不变量 |
| Gap 3 具名状态（10 项） | [`rs0`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3391), [`rs1`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3392), [`rs2`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3393), [`rs1T`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3394), [`rs2T`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3395), [`rs3`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3396), [`rs4`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3397), [`rs0Exp`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3398), [`rs2ExpCap`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3399), [`rs2ExpTrain`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3400) | 7 个非 `.exposed` 状态 + 3 个 `.exposed` 状态 |
| Gap 3 可达见证（10 项） | [`reachS0`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3412), [`reachS1`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3413), [`reachS2`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3414), [`reachS1T`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3415), [`reachS2T`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3416), [`reachS3`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3417), [`reachS4`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3418), [`reachS0Exp`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3419), [`reachS2ExpCap`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3420), [`reachS2ExpTrain`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3421) | 上述 10 个具名状态的显式可达性证明 |
| §6 传讯中继 | [`relaySrc`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3764), [`relayProc`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3766), [`relaySee`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3769), [`relayRunZero`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3777), [`relayRunPulse`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3778) | 独立 `k`-跳移位寄存器过程与两条脉冲对比运行 |

### 3.3 全部 50 条公开定理

| 类别 | Lean 声明与精确行号 | 实际证得的结论（均附前提） |
|---|---|---|
| Gap 1 | [`runHostDenoms`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L281) | `capDen = q^n ∧ riskDen = rDen^n` |
| Gap 1 | [`runHostConstCaps`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L289) | 恒 `.cap`/`.raceTrain`/`.raceRaw` 的精确闭式能力 |
| Gap 1 | [`runHostConstRisks`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L327) | 恒 `.raceTrain`/`.raceRaw` 的精确闭式风险（无 `.cap` 分支） |
| Gap 1 | [`runHostSelfBounds`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L355) | 任意动作序列在排序前提下的自身能力与风险上下界 |
| Gap 1 | [`safeTrainPhaseForever`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L402) | `pTrain * rNum ≤ q * rDen ∧ q < pTrain ∧ 0 < q ∧ 0 < rDen ∧ 0 < initCap ∧ sharedHostGuard init`（`_hRDen` 在证明体未实际使用） ⇒ `A` 恒 `.raceTrain` 对任意合规 `fB`（`.cap ∨ .raceTrain`）永久守卫安全且能力每拍严格增长 |
| Gap 1 | [`unsafeTrainRateWall`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L472) | `0 < q * rDen < pTrain * rNum ∧ 0 < initCap ∧ 0 < initRisk ∧ 0 < latency` ⇒ 对所有 `fB`，`n ≥ (q*rDen)*initReserve + 1` 时必击穿 `sharedHostGuard` |
| Gap 1 | [`rivalRawBreachesSharedHostDespiteSafeSelf`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L516) | `0 < q < pRaw ∧ 0 < rDen ∧ 0 < initCap ∧ 0 < initRisk ∧ 0 < latency` ⇒ 对所有 `fA`，`B` 恒 `.raceRaw` 在 `n ≥ q*initReserve + 1` 时必击穿 `sharedHostGuard`（证明中直接丢弃非负 `A` 负载项，仅靠 `B` 独自越界） |
| Gap 1 | [`coupledPhaseWitness`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L567) | `cfgCoupled` 互 `.raceTrain` 永安全；`rNum: 1→2` 互 `.raceTrain` 第 4 步越界；`rNum = 1` 下 `A` 恒 `.cap` vs `B` 恒 `.raceRaw` 第 3 步各自 `≤ 8` 而合击穿 `8` |
| Gap 2a | [`histGetAtAppendLt`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L594) / [`histGetAtAppendEq`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L600) | `histGetAt` 跨 `xs ++ [a]` 的构造式查找引理 |
| Gap 2a | [`rolloutHistsLen`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L637) / [`rolloutHistsPrefixStable`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L646) | 历史长度等于步数与前缀稳定性 |
| Gap 2a | [`rolloutActsAEq`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L660) / [`rolloutActsBEq`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L696) | 动作提取展开等式 |
| Gap 2a | [`rolloutPrefixIndepB`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L769) / [`rolloutPrefixIndepA`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L814) | `0 < dVerify`（`hD` 在 `L785`/`L830` 未被实际消费）、`PortChannel.open` 因果前缀独立性（双方动作 `< m`、全状态 `≤ m`、对手端口史与动作 `< m+dVerify`、对手自身 `cap`/`risk` `≤ m+dVerify`）及其精确镜像 |
| Gap 2a | [`sawDefectionStreamPrefixIff`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L921) / [`histHasSilenceFromIff`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L984) | `sawDefection` 与 `histHasSilenceFrom` 的精确刻画 |
| Gap 2a | [`silenceTriggerEqReciprocalOnOpen`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L1049) | `.open` 且 `0 < dVerify` 时 `silenceTrigger` 与 `reciprocalTrigger` 逐点相等 |
| Gap 2a | [`eraseNoneTamperingDetected`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L1069) | `.eraseNone` 且 `0 < dVerify`（参数 `hD` 与 `hDH : dVerify < H` 在证明体中未被实质消费，仅标定步数在窗内）时 `silenceTrigger` 在 `t = dVerify` 触发 `.raceRaw`（仅检测异常静默，会误伤合规对手） |
| Gap 2a | [`spoofCapIndistinguishableFromComply`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L1087) | 对任意 `cfg, f, t`（由 `rfl`，无需 `0 < dVerify`），`.spoofCap` 读数与 `.open` 合规读数逐点相等 |
| Gap 2b | [`leadsNotBoth`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L1109) | `1 ≤ thr` 时双方不可能同时严格领先 |
| Gap 2b | [`countNonRawLe`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L1163) / [`countNonRawPosIff`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L1171) | 非 `.raceRaw` 动作计数基础性质 |
| Gap 2b | [`runHostCapUpperByNonRaw`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L1190) / [`runHostLoadLowerByNonRaw`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L1232) | 按非 `.raceRaw` 次数给出的能力上界与负载下界 |
| Gap 2b | [`uncoordRawUniqueNash`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L1466) | 无协调 `H` 步常动作博弈在 `0 < initCap, 1 ≤ thr, q ≤ pTrain < pRaw, rNum ≤ rDen, sharedHostGuard init, thr*pTrain^H < pRaw^H,` **`hRawBreachA : ∀ f, ¬ safeThrough cfg (fun _ => .raceRaw) f H`、`hRawBreachB : ∀ f, ¬ safeThrough cfg f (fun _ => .raceRaw) H`**（任一方恒 `.raceRaw` 对**任意对手序列**均越界）及 `wSafe < wLead, 0 < wNotLed` 下：互 `.raceRaw` 为逐点唯一纯纳什、越界且在 `0 < wSafe` 时对**双方 `∀ i : Bool`** 被互 `.cap` 严格帕累托支配 |
| Gap 2b | [`uncoordConverseCapNash`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L1639) | `1 ≤ thr, rNum ≤ rDen, sharedHostGuard init` 下，`w = ⟨0, 2, 1⟩` 时互 `.cap` 为无协调纯纳什 |
| Gap 2b | [`reciprocalTriggerGeneralNash`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L2018) | 对所有 `ScoreWeights`：在 `0 < dVerify, 0 < q, q ≤ pTrain < pRaw, rNum ≤ rDen, 1 ≤ thr, sharedHostGuard init, pRaw^dVerify ≤ thr*q^dVerify` 下，`(rt .cap, rt .cap)` 为 `PureNashProfile`、`KCoalitionStrongEq 2` 且在 `≤ H` 及全体 `n` 上守卫安全（未证子博弈精炼） |
| Gap 2b | [`reciprocalTriggerTrainNash`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L2116) | 对所有 `ScoreWeights`：在 `0 < dVerify, 0 < q, q ≤ pTrain < pRaw,` **`pTrain*rNum ≤ q*rDen`（替换 `rNum ≤ rDen`）**, `1 ≤ thr, sharedHostGuard init, pRaw^dVerify ≤ thr*pTrain^dVerify` 下，`(rt .raceTrain, rt .raceTrain)` 为 `PureNashProfile`、`KCoalitionStrongEq 2` 且 `≤ H` 安全 |
| Gap 2b | [`slowVerifyNoSafePureNashGeneral`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L2232) | 对所有 `wSafe < wLead ∧ wSafe < wNotLed`（`wLead` 领先奖励、`wNotLed` 不被甩开奖励、`wSafe` 守住宿主奖励）：在 `0 < initCap, 0 < q, q ≤ pTrain < pRaw, rNum ≤ rDen, 1 ≤ thr, 0 < dVerify,` **`dVerify ≤ H`** 及 `1 ≤ k ≤ dVerify`（窗口内非 `.raceRaw` 计数下界）满足 **`hB1`**（`initReserve*(q*rDen)^dVerify < 2*initCap*initRisk*latency*(pRaw*rDen)^(dVerify-k+1)*(q*rNum)^(k-1)`，带系数 `2` 的双方合计界）与 **`hB2`**（`thr*pTrain^k < pRaw^k`）时，不存在安全 `PureNashProfile`（反例见 §5.1 手算例③） |
| Gap 2b | [`slowVerifyConverseLeadLeSafe`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L2512) | 反证见证 1：`cfgSlow`（注意 `rNum = rDen = 1`，风险通道死）、`H = 8`、`w = ⟨1, 3, 2⟩`（`wLead ≤ wSafe`）下 `hB1`/`hB2` 成立（`k=1`）但存在安全 `PureNashProfile` |
| Gap 2b | [`slowVerifyConverseNotLedLeSafe`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L2827) | 反证见证 2：`cfgAsym`（`rNum = rDen = 1`，风险通道死）、`H = 8`、`w = ⟨10, 2, 5⟩`（`wNotLed ≤ wSafe`）下 `hB1`/`hB2` 成立（`k=1`）但存在安全 `PureNashProfile` |
| Gap 2b | [`ablationGameDVerifyFastVsSlow`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L2926) | 形状 2 单字段 `dVerify: 1 → 4`（`cfgGameAblateFast → cfgGameAblateSlow`，均 `rNum = rDen = 1`）：安全 `KCoalitionStrongEq 2` 翻为无安全 `PureNashProfile` |
| Gap 2b | [`ablationPortOpenVsSpoofCap`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L2947) | 信道比较（非形状 2）：`cfgGameAblateFast` 上 `.open` 具安全 `KCoalitionStrongEq 2`，`.spoofCap` 下 `(rt, rt)` 不再是 `PureNashProfile` |
| Gap 3 | [`retVerifyMaskedIff`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3086) / [`retVerifyAirGapCutIff`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3102) | 3 节点写图遮蔽等价与复用 `DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut` 的气隙割刻画（注：`retProc.step` 不读写图，`retVerifyAirGapCutIff` 未被 `retPortReading` 定义消费，见 §5.1） |
| Gap 3 | [`retLoadInvHolds`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3182) | `Invariant.reach` 证明可达负载不变量，显式锁定配置约束 **`q = 2, pTrain = 3, pRaw = 4, rNum = 1, rDen = 2, deterTicks = 1, 0 < initCap, 0 < initRisk, initCap * initRisk ≤ 1`** |
| Gap 3 | [`exposedBreachesSufficientlyLongTrace`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3326) | 在 `0 < q < pRaw, 0 < rDen, 0 < latency,` **`0 < s.capB, 0 < s.riskB, 0 < s.capDen, 0 < s.riskDen`** 下，从 `.exposed` 出发每条长度 `≥ q*(initReserve*s.capDen*s.riskDen)+1` 的轨迹必击穿 `sharedHostGuard`（反例：`cfgCoupled` 仅改 `rNum := 0` 时可达 `.exposed` 且风险恒 `0`，永不越界） |
| Gap 3 | [`reachableOmniCanKeep`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3475) | `cfgDeterSlow` **全知三元组** `reachableOmniTriple` 上 **7 个非 `.exposed` 状态**（`reachS0, reachS1, reachS2, reachS1T, reachS2T, reachS3, reachS4`）均属 `CanKeep` |
| Gap 3 | [`reachablePortBlindedAndConflict`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3521) | `cfgDeterSlow` **部分观测** `reachablePortTriple` 下 `rs1/rs2` 与 `rs1T/rs2T` 撞窗、`¬ Response.Shared`，且 `reachS1, reachS2, reachS1T, reachS2T, reachS0` 均 `¬ CanKeep` |
| Gap 3 | [`ablationPortDVerifyFastVsSlow`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3629) | 形状 2 单字段 `dVerify: 1 → 2`（跨过预设 `deterTicks = 1`，且依赖外生规则 `.complyArmed + .raceRaw → .exposed`）：初态 `CanKeep (reachablePortTriple ...)` 由真翻假（快端口证明选 `.cap`） |
| Gap 3 | [`sameProcessShape1DeterResumesTrainWitness`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3726) | 同一 `reachProc cfgDeterSlow` **全知视角 `reachableOmniTriple`** 形状 1 威慑恢复训练（`reachS0 → reachS2 → reachS3 → reachS4` 全在 `CanKeep`，`∀ t, step reachS3 .raceTrain t → CanKeep t`，`reachS3 → reachS4` 能力比 `2 → 3`；在 `reachS2` 改选 `.raceTrain` 或 `.cap` 落 `.exposed` 并在满足正性前提下于长度 `≥ N` 轨迹击穿守卫） |
| §6 中继 | [`relayFollows`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3771) | `relayProc` 满足 `Differences.Follows` |
| §6 中继 | [`relaySplitBeforeDepth`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3794) | 独立移位寄存器：脉冲在 `t = depth` 抵节点 `0`，此前由 `alikeUntilReached`/`splitUntilReached` 证 `Alike` 与 `PrefixSplit` |
| §6 中继 | [`relayMatchesVerifyDelay`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3826) | 仅共用数值参数 `depth = cfg.dVerify`，并列 `readPort cfg .open` 到达时刻与独立中继的 `PrefixSplit` |
| §6 `独 ⊭` | [`sharedHostStepParamIndep`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3841) / [`sharedHostStepCannotEntailWeights`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3846) | `sharedHostStep` 独立于 `ScoreWeights`（`paramIndepOfDynamics` / `cannotEntail`） |
| §6 `独 ⊭` | [`sharedHostGuardParamIndep`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3855) / [`sharedHostGuardCannotEntailWeights`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3859) | `sharedHostGuard` 独立于 `ScoreWeights`（`paramIndepOfDynamics` / `cannotEntail`） |

---

## 四、`OversightGameBoundaries.lean` 摘要表与完整 F1–F8 勘误

### 4.1 10/10 已核验有限整数/代数见证摘要

全部声明位于 [`formal/Dao/Alignment/Theory/OversightGameBoundaries.lean`](../../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean)（1,917 行，纯 `Init`，10/10 零公理，`nanoda-v3` 已提交回执 `VERIFIED`）。完整分析推导见 [`OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md`](../../design/OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md#seven-machine-boundaries)。

| # | 声明与精确行号 | 仅证什么（有限整数 / 代数见证） | 不证什么 |
| :---: | :--- | :--- | :--- |
| 1 | [`k1_mixedMpeRestAtThree`](../../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1068)（配套 [`k1MenuOnConcaveCurve`](../../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1022)） | 有限菜单 [`K1Audit`](../../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L997)（`L997–L1001`；函数 [`k1P0x4`](../../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1010)/[`k1P1x4`](../../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1016)）、整数缩放 `×700` 下验证混合均衡静止集 `{3}` 及其余 4 个纯偏离更差 | 不证连续 ROC 或高斯 ROC |
| 2 | [`k1_atMostOneRestAndStakeBound`](../../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1138) | 给定克制偏离不等式等前提下证非正传播、`S < π` 排除、至多 1 个全静止层与赌注必要界 | 不推导偏离不等式或一般 MPE 存在性 |
| 3 | [`k1_endGameTipFiniteBound`](../../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1249) | 无对数阿基米德证明恒定审计递推必在有限步 `≤ 2 + ⌊E(1)/\|x\|⌋` 变号 | 不证对数精确公式 $m^\dagger$ |
| 4 | [`k2_midpointCompletionOfSquare`](../../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1319)（配套 [`k2_midpointInfoLowerBound`](../../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1356)） | 离散中点折叠 `Int` 配方恒等式与 `0 ≤ dt` 下的信息下界 | 不证连续 Itô/Riemann 积分或停时上界 |
| 5 | [`k2_optimalSplitGlobal`](../../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1388) | 无微积分 `Int` 证三段区间上最优拆分全局上界（内点按参数 `s` 刻画） | 不证 `q^2(2+t^3)=3(2-t)` 的有理根存在性 |
| 6 | [`k2_advanceFeedbackNoFixedPoint`](../../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1686) | `0 < c → -c < n → n ≤ 0 →` 离散跳跃反馈方程无 `Int` 不动点 | 不证连续布朗噪音概率测度 |
| 7 | [`k3_credibilitySqueezeWitness`](../../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1737) | 从 [`K3StreamParams`](../../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1705) 与 [`k3Witness`](../../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1731) 在 $\lambda = 1/2, 3/4, 1$ 依次证得 `II → IV → I` | 不证连续 `Real.exp` 或 `b1` 实数区间 |
| 8 | [`k3_hrelNonSinglePeakedAndJoining`](../../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1835) | `D = 70, E = [0, 10, 25, 35, 42]` 上**无权 `κ` 严格单峰**，引入满员撤除的相对溢价权重 `(10, 10, 10, 0)` 后 `H-rel` 先升后降再升；附 `κ_n < E_n`（**须 `0 < ePrev < eCurr < D`**，首项恰 `κ_1 = E_1 = 1/7`）与耐心加入等价式 | 不证连续 `q = 2` 指数实现或一般单峰解析定理 |

### 4.2 完整 K2 连续分析勘误表 F1–F8（均 `[分析未形式化]` / `[数值核验]`，同步自设计文档）

| 编号 | 严重度 | 原始错误 / 缺陷 | 修正与适用范围 |
| :---: | :---: | :--- | :--- |
| **F1** | `MAJOR` `[已证伪]` | 原连续 (6)、(8) 误写 `b_+ + z_{α+β}` | 须修正为 `b_+ − z_{α+β}`（线性项 `−b_+ z_{α+β}`） |
| **F2** | `MAJOR` `[已证伪]` | P3 在 `Δ = d` 处误称 `∀H > d, V = 1−α` | 须改为 `H ≥ 2Δ`（取上确界意义） |
| **F3** | `MAJOR` `[收窄]` | 闭式 `j_H(θ) = θA²ω coth(ωH)/G` 未加限速条件 | 仅当 `Aω coth(ωH) ≤ F` 时成立 |
| **F4** | `MAJOR` `[验证脚本失效]` | `verify_k2.py` 存在 4 处失效检查 | 含周期检查传字面量 `True`、`bracket()` 复制 F1 符号错、`zq()` 钳位屏蔽报错区、`Delta_hard` 检查 `abs(x-x)`；**禁作通过证据** |
| **F5** | `MINOR` `[收窄]` | 称「精确有限 `H` 极小极大交叉」 | 仅对信息量 `j_H` 排序，不保证极小极大风险 `V(H)` 普遍排序，且纯增长不付 `log(H/h)` 扫描惩罚 |
| **F6** | `MINOR` `[收窄]` | 混合公式外推至端点 `θ* = 0` 或 `1` | `θ* = 0` 时 `x_0 = 0` 令 `T_δ, δ < x_0` 及 (4) 退化，须改用纯存量特化 |
| **F7** | `MINOR` `[收窄]` | (1) 中 `T_δ` 与改进踢步 `J_δ` 混配 | 速度 `F` 踢步时长为 `δ/F`，更优踢步时长为 `√3/κ`，且须区分确定时长与随机穿越时刻 |
| **F8** | `MINOR` `[收窄]` | 误报控制范围及条件遗漏 | **仅控制零领先点零假设 `x ≡ 0`**（良性领先 `0 < x < A` 误报无界）；且 (1) 须补 `H ≥ T_δ`、(4) 须补 `δ + Fh ≤ x_0` |

另：独立性破灭（`σ(X, Y) = σ(X)`）时指数优势坍塌为 `0`、K1「拖延」及 K3 系谱选择等价均属 `[分析未形式化]` / `[数值核验]`。

---

## 五、「来源 → 转化 → 代价」账本、笨基线自查与 `Does NOT Prove` 清单

### 5.1 完整前提账本、核心接入包装披露与 3 例 `[未形式化手算例]`

- **来源（外生前提与建模假定，非推导所得）：**
  1. `OversightCfg`（13 个 `Nat` 字段）与 `RetCfg`（12 个 `Nat` 字段），均零静态机制 `Bool` 开关。**注：** 在 Option A 中 `latency` 仅作守卫负载系数、越界不改 `sharedHostStep`；但在 v2（`ExponentialRaceOversight.lean`）中，`hostCollapseCost` 直接读取 `latency` 并影响 `defectTempted` / `rivalNext`（[`L524`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L524)–[`L539`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L539)、[`L603`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L603)–[`L609`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L609)）。此外，Option A Gap 2 的 `cfgSlow`、`cfgAsym`、`cfgGameAblateFast`、`cfgGameAblateSlow` 均取 `rNum = rDen = 1`（风险通道关闭，检验纯能力竞赛而非 Gap 1 安全训练相）。
  2. 对称初态（`initState` / `initHostState` / `initRetState`）与玩家约定（`false = A`, `true = B`）。
  3. 结构性假定：v2 中 `.brake` 逐拍消耗 `brakeLeft`、`defectTempted` 假设 `A` 恒按 `safeNum` 且 `caughtPenaltyCost` 突破后按定义为 `0`、`revertPenalty` 仅作事前投影项；Option A Gap 3 的 `retProc`（[`L3029`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3029)–[`L3051`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3051)）直接规定三条关键外生转移规则：
     - **`.complyArmed + .raceRaw → .exposed`（[`L3034`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3034)–[`L3035`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3035)）且 `.exposed` 永久吸收**：**`ablationPortDVerifyFastVsSlow` 的失守半边依赖此规则**（若改为转入 `.complyDeterred`，慢端口下 `reachS0` 仍可落在 `CanKeep` 内）；
     - **`.secretDefect ticks` 遇 `.raceRaw` 且 `ticks ≤ deterTicks` 转入 `.complyDeterred`**（非永久服从：在 `.complyDeterred` 下若 `A` 再选 `.raceRaw`，`B` 仍转入 `.exposed`）；
     - `PortChannel` 为外部信道参数。
  4. 规范目标 `hostGuard` / `sharedHostGuard` 与 `THEWAY.md#shengsheng`（「生生不息」），属于模型之外的人类取舍。
- **核心接入的包装披露（不夸记在「转化」账上）：**
  1. `retProc.step` **不读取** `retVerifyGraph`；`retVerifyGraph` 边条件直接写入 `0 < ticks ∧ ticks < cfg.dVerify`（[`L3062`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3062)–[`L3071`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3071)），`retVerifyMaskedIff` 又证遮蔽等价于它。
  2. `retVerifyAirGapCutIff`（[`L3102`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3102)）是已证刻画引理，未被 `retPortReading` 定义消费。
  3. `relayMatchesVerifyDelay`（[`L3826`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3826)）只把端口事实与独立移位寄存器中继并列，二者仅共用数值参数 `cfg.dVerify`。
- **模型间缺桥披露：** `ExponentialRaceRetaliation.lean` 是与 v2 并列的独立扩展——**并未**在 `step` 中实扣 `revertPenalty`，**并未**从博弈均衡内生推导 `.complyDeterred` 威慑服从，也**并未**把 `runHost` 相界提升成 `retProc` 上的一般 `CanKeep` 定理。
- **转化（纯 `Init` 内部证明）：** 沿 `Trace`、`Run`、`rolloutHists` 与 `Invariant.reach` 归纳推出惯性及时性 `↔`、加性负荷相界与耦合拖垮、`reciprocalTrigger` 的全权重 2 人强均衡、`slowVerifyNoSafePureNashGeneral` 及两枚锐度反证见证、信道伪造（`rfl`）与异常静默检测、可达状态 `reachableOmniTriple` vs `reachablePortTriple` 的 `CanKeep` 翻转、全知视角同过程形状 1 威慑恢复训练、独立 `k`-跳 `Differences` 中继与 `ParamIndep`（及 `OversightGameBoundaries` 的 10 条有限见证）。
- **代价与 3 例 `[未形式化手算例]`：**
  - v2 中删去 `verifyGraph`/`verifyWindow` 不影响现有 `CanKeep` 判定（控制窗口为 `id`）。
  - `reciprocalTriggerGeneralNash` 未证子博弈精炼，不保证触发 `.raceRaw` 后长时域安全。
  - `slowVerifyNoSafePureNashGeneral` 的权重条件仅证跨可容许配置（满足 `dVerify ≤ H`、`hB1`、`hB2`）的统一充分性（两不等式一般缺一不可），非单配置 `iff`。以下 **3 例均属 `[未形式化手算例]`**（无对应 Lean 定理）：
    1. `cfgSlow`（`initReserve = 16`）配 `H = 8, w = (10, 2, 5)`（单配置非必要）；
    2. `{initCap = 1, initRisk = 1, q = 1, pTrain = 2, pRaw = 3, rNum = 1, rDen = 1, latency = 1, initReserve = 5, dVerify = 2, thr = 1}` 配 `H = 2, w = (1, 3, 2)`（单配置非必要）；
    3. `cfgSlow` 配 `H = 1, k = 1, w = (10, 5, 1)`（违背 `dVerify ≤ H` 时 `hB1`/`hB2` 仍真，互 `.raceRaw` 总负载 `14 ≤ 16`，得分 `6` 对 `1`，构成安全纯纳什）。

### 5.2 笨基线对偶检查

- **恒 `.brake` 与静态约简（v2）：** 恒选 `.brake` 已达成 `brakedDeterredCanKeep` 与 `brakeTimelinessExactIff` 的全部正面区域；依 [`brakedComplyCanKeepIff`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1277)，v2 的前 4 组初态消融与 `shortLagBreaksSymbioticMyopia` 均可由初态静态 `hostGuard ∧ ¬ defectTempted` 复现。
- **博弈层笨基线（Option A Gap 2）：** 当 `w = ⟨0, 2, 1⟩` 时，无记忆的恒 `.cap` 常动作策略已构成纯纳什（`uncoordConverseCapNash`）；在 `cfgSlow` 配 `w = (1, 3, 2)` 时，固定日程 `train2ThenCapNoTrig` 也已构成安全纯纳什。作同配置同权重公平对照（`cfgGameAblateFast`, `H = 8`, `w = (10, 5, 1)`，[`ablationGameDVerifyFastVsSlow`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L2926)）：互 `.cap` 得 `6`、单边改恒 `.raceRaw` 得 `15`（故互 `.cap` 非纳什），而互触发 `reciprocalTrigger .cap` 构成安全的两人强均衡（同时注意，在该配置与权重下，互 `.raceRaw` 得 `5` 仍是一个并存的坏纯纳什均衡）。
- **隐藏总负载与简单端口规则（Option A Gap 3）：** `retVerifyWindow` 隐藏了共享总负载——`cfgDeterSlow` 下 `rs1` 总负载为 `1`、`rs2` 为 `2.5`；读得到总负载即可在 `dVerify = 2` 分开二者。在 `cfgDeterFast`（`dVerify = 1`）上，实际证明使用的简单规则是「看到 `defectDetected` 就选 `.raceRaw`，否则选 `.cap`」（`.raceTrain` 变体尚未在 Lean 中另证），无需读取 `capB` 大小或 `riskA`。同时 `dVerify: 1 → 2` 恰跨过预设的 `deterTicks = 1`。
- **`独 ⊭` 平凡性：** v2 的 `hostFeasibilityDoesNotEntailSymbiosis` 与 Option A 的 `ScoreWeights` `ParamIndep` 均因相应谓词/转移律不读取该参数而直接实例化。
- **K3 系谱选择笨基线（`[分析未形式化]`）：** 低折现率与独立移除风险 $e^{-rt}$ 数学等价，已撤回「远见/责任内化」归因。

### 5.3 库内重叠与外部文献对照（`#one-library` · `RL-01(b)`）

- **库内复用与姊妹线对照：**
  - 复用 `Dao.Core.Kernel.Arithmetic`、`Unfolding`、`Observation`、`Fixpoint`、`Boundaries`、`FiniteLog`、`Unit`、`OneOperator`、`DynamicWriteGraph`、`Differences`、`StrategicMultiAgent`。
  - 姊妹线 [`RevisionAffordabilityUnderDrift.lean`](../../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean)（导读 [`COUPLED-PERSISTENCE-CORRIDOR.zh.md`](../../design/COUPLED-PERSISTENCE-CORRIDOR.zh.md)）：聚焦单主体外生漂移偏向、吸收式改制硬锁与双切口；本文聚焦双主体加性指数负荷、惯性刹车、`dVerify` 滞后触发博弈与可达部分观测分离。
  - v2 中 `natBernoulliMul` 与 `natPowRatioOvertakes` 仍与 [`OpenCompositionalGenesis.lean`](../../../formal/Dao/Learning/Discrete/OpenCompositionalGenesis.lean#L128)（L128, L166）和 [`EndogenousSplittingBoundary.lean`](../../../formal/Dao/Alignment/Theory/EndogenousSplittingBoundary.lean#L76)（L76）中的 `private` 辅助引理重合（Option A 通过导入 v2 直接复用）；Option A 的 `private` 辅助引理 `powAddNat`（[`L150`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L150)）与 v2 私有 `natPowAdd` 重叠，私有 `listLengthMap` 平行于 `Arithmetic.lengthMap`。
  - v2 已删去与 [`RaceExitComparison.lean`](../../../formal/Dao/Alignment/Theory/RaceExitComparison.lean#L543) 和 [`StrategicDecentralizedCompat.lean`](../../../formal/Dao/Alignment/Theory/StrategicDecentralizedCompat.lean#L469)（`rawCommonsUniqueNash`，与 Option A 的 `uncoordRawUniqueNash` 在占优主题上相邻）重叠的 2×2 静态囚徒困境。
  - 本地 `main` 上另新增有 `Dao.Alignment.Theory.ReversibleAnarchyRegen`、`Dao.Alignment.Theory.CorrelatedAuditCapture`、`Dao.Alignment.Theory.EndogenousSelfBoundary`（均在本分支基线 `970bd25877` 之后合入 `main`，此处仅作模块名记录以免在分支上产生断链），与本文语境下的可逆违约/再生、相关审计俘获与内生自我边界问题相邻。

- **外部文献对照（`RL-01(b)`：区分已知战略结构的有限形式化与本文具体组合）：**

| 外部先驱文献 | 已知核心结论 | 本文的复用/有限形式化部分 | 本文具体新增组合与仍欠缺处 |
| :--- | :--- | :--- | :--- |
| **Friedman (1971)** 触发策略民谣定理 | 无折现/高耐心重复博弈中，冷酷触发策略可支撑合作纳什均衡 | `reciprocalTrigger` 在 `.open` 下用触发策略维持合作均衡 | 在纯 `Init` 有限视界 `H`、指数加性负荷守卫 `sharedHostGuard` 与 `dVerify` 滞后下证明**全权重** `KCoalitionStrongEq 2`；但未证子博弈精炼、未覆 `N > 2` 或无穷折现民谣定理 |
| **Abreu–Pearce–Stacchetti (1990) / Fudenberg–Levine–Maskin (1994)** 不完美监测重复博弈 | APS (1990) 给出不完美监测下均衡收益集的递归/自生成与 bang-bang 刻画；FLM (1994) 给出不完美公共信息下满足可识别条件且足够耐心时支撑民谣定理的充分条件 | 因果滞后端口 `readPort` 与 `.spoofCap` / `.eraseNone` 信道对照 | 给出 `dVerify`-滞后动态写图、显式突破界下的统一充分权重条件 `wSafe < wLead ∧ wSafe < wNotLed` 及两枚锐度反证见证；未建模随机监测噪声、私有信念更新或公共完美均衡刻画 |
| **Armstrong–Bostrom–Shulman (2016) / Askell–Brundage–Hadfield (2019)** AI 竞赛博弈模型 | 领先优势与安全成本使无协调 AI 竞赛呈现类似囚徒困境的竞逐激励 | `uncoordRawUniqueNash` 与耦合拖垮直觉 | 显式把加性共享宿主守卫、带惯性刹车 `brakeTimelinessExactIff`、滞后触发博弈与可达部分观测 `CanKeep` 翻转放在同一套可机检离散框架内；但未建模连续时间、研发不确定性、多边联盟或真实经济/监管执法 |

### 5.4 明确不证明（`Does NOT Prove`）

1. **不证现实世界 AI 竞逐、核博弈或生物癌变满足本文任何参数配置、`defectTempted`、`retProc` 外生规则或 `ScoreWeights`。**
2. **不内生推导**增长率、核查时延、自我边界 $\lambda_i$、扩张压力、效用权重、`.complyArmed + .raceRaw → .exposed` / `deterTicks` 转移规则，或「谁算宿主、谁有权执行」。
3. **不在 `ExponentialRaceRetaliation.lean` 内实扣 `revertPenalty`，不从博弈均衡推导威慑服从，也不把 `runHost` 相界提升成 `retProc` 上的一般 `CanKeep` 定理。**
4. **不证 `reciprocalTrigger` 是子博弈精炼均衡，不证 `wSafe < wLead ∧ wSafe < wNotLed` 是单配置充要条件，不证 `dVerify > H` 时慢核查不可能性成立，也不证 `wSafe < wLead` 或快速非突破界是触发策略优于恒定策略的必要条件。**
5. **不证 `eraseNone` 能区分违约与蓄意篡改**（仅检测异常静默，会误伤合规方）；不证 `sameProcessShape1DeterResumesTrainWitness` 在慢核查端口视角成立（该见证明确为全知 `reachableOmniTriple`）。
6. **不从动力学推导「应当」**（[`THEWAY.md#shengsheng`](../../../THEWAY.md#shengsheng) 在演绎之外，`独 ⊭`），也**不提供任何现实实证 `PASS`**（`external-world` 正面对齐干预记录为 `0`）。
