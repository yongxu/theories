# 耦合指数竞赛、因果刹车、核查时延与自我边界的动力学（v2）：思想论说与零公理形式核验

> 这篇短文把两件事严格分开写，同时给人看，也给机器核对：
>
> - **【人类思想论断】** 我们对当下缺乏共同上位执法者的指数型竞争处境（以核军控与前沿 AI 竞逐为例，并以癌细胞对待宿主为类比；商业利润仅是其中一类域特例）的判断与主张：当参与者倾向以自我边界 $\lambda_i < 1$ 把共享宿主视作外部性，且安全税 $F^* > 0$ 与决策/核查时延固定存在时，仅把对齐当作「单边训练即可解开的技巧题」可能从起点就问偏了；在「生生不息」的价值立场下，我们主张同时探索**内部自我边界扩展（$\lambda_{\text{eff}} \to 1$）**与**跨竞争方的可核查限速与反制安排**（其各自必要性仍待现实辨认）。
> - **【机器可核验的条件边界】** [`ExponentialRaceOversight.lean`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean)（v2，2040 行，**81 项公开声明**：2 个 `structure` + 4 个 `inductive` + 37 个 `def` + 3 个 `instance` + 35 个 `theorem`）用纯 `Init`、**严格零公理（`#[]`，75/75 `def`/`instance`/`theorem` 连 `propext`、`Quot.sound`、`Classical.choice` 亦不使用；零 `sorry`、零警告、零 `omega`）**形式化了**单一耦合过程 `oversightProcess cfg`**。针对 v1 的 5 项结构缺陷：**4 项已正面修复**（统一为单过程；删去死动作标签并将检出后合并为单一吸收态 `.exposed`；删去空壳 `DelegationChain`/未用 `layers` 并由真实无穷运行导出前缀碰撞；删去重复的 2×2 囚徒困境），**伯努利不等式局部重复仍保留并如实披露**（见 §4.2）；此外需诚实说明：核查端口 `verifyGraph`/`verifyWindow` 与 `CanKeep` 控制判定仍未接通（`CanKeep` 使用 `window := id`），`revertPenalty` 仅作毁约前投影项而不在 `step` 中实扣（见 §4.1–§4.2）。
>
> **实证边界：** 本文的全部形式断言均为条件数学推演，**未对本文主张做过任何现实世界实证检验**；截至本文写作时，本项目 `external-world` 正面对齐干预记录仍为 `0`（注：非干预类 `external-world` 观察项另有记录，如 `EV18`）。本模块已通过 Opus (`high`/`medium`) 与 Astra (`high`) 三轮只读两阶段冷读签收，并取得独立第二证明器 `nanoda-v3` 回执（`VERIFIED`，`checked=855`，`axioms=[]`）；整树 `Dao.Test.Axioms` 检查仍待推送后由 CI 运行（本机仅跑聚焦构建与逐条 `#print axioms`）。

---

## 一、从 v1 到 v2：广义存在动力学模型与参数域

v2 在**广义存在动力学**框架下将模型统一为**同一个耦合过程 `oversightProcess cfg`**（不以企业利润或金融质押为母模型，商业契约只是域特例之一）：

- **共享宿主容量 `initReserve` 与负载系数 `latency`：** 两个子系统 `A`（焦点协调者）与 `B`（竞争方）共同受瞬时容量守卫 `hostGuard`（[`L348`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L348)）约束：`(s.stockA + s.stockB) * cfg.latency ≤ cfg.initReserve * s.denom`。**说明：** `latency` 只是守卫中的负载系数，不产生动态延迟；越过 `hostGuard` 在模型中仅指谓词失败，不引发额外的动力学惩罚。
- **安全税 `F*` 与有惯性的因果刹车 `brakeLag`：** 支付安全税表现为把增速分子从 `raceNum` 降到 `safeNum`（在 `safeNum ≤ raceNum` 时税差 `F* = raceNum - safeNum ≥ 0`；严格正税另需 `safeNum < raceNum`）。两种动作 `StewardAct` **可以**因果改变 `stockA` 增长路径与剩余惯性 `brakeLeft`：`.brake` 在 `brakeLeft > 0` 时仍按 `raceNum` 滑行并将 `brakeLeft` 减 1，归零后才按 `safeNum` 增长；`.race` 按 `raceNum` 扩张并将 `brakeLeft` 重置为 `cfg.brakeLag`。
- **动态核查时延 `verifyLag` 与 3 节点写图 `verifyGraph`：** 当 `B` 秘密毁约（进入 `.secretDefect ticks`）且 `0 < ticks ∧ ticks < cfg.verifyLag` 时，`verifyGraph`（[`L384`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L384)）接通 `.rival → .verifyPort`，使 `verifyMasked`（`WriteClosure`）成立并直接在**定义层**将 `verifyPortReading`（[`L468`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L468)）遮蔽为 `.comply`。一旦 `ticks ≥ cfg.verifyLag`，`AirGapCut` 恢复，端口暴露 `.defectDetected s.stockB`；紧接着下一步 `rivalNext`（[`L603`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L603)）转入单一吸收态 `.exposed`（仍按 `raceNum` 增长；v2 已删去物理上完全等效的旧双结局标签，且不建模能将 `.exposed` 压回 `.comply` 的外部主权执法者，也不单独建模由检出触发的报复策略）。
- **自我边界 $\lambda_B$、相对扩张压力 $w_B$ 与毁约诱因 `defectTempted`：** 仅在 `s.rival = .comply` 时，`B` 可依据 `defectTempted`（[`L538`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L538)）进入 `.secretDefect 1`（**诱因仅允许毁约，不强制毁约**）。`defectTempted` 在 `verifyLag` 步投影窗（**假设 `A` 全程按 `safeNum` 运行，即便处于惯性滑行中**）内比较三项（三项代价/收益对 `(stockA, stockB, denom)` 为 1-齐次，`defectTempted` 布尔真值为 0-齐次尺度不变）：
  - 扩张收益 `defectGain = lambdaScale * relPressure * (projBDefect - projBComply)`（`w_B = relPressure` 加权自身增量扩张，不直接刻画零和相对效用）；
  - 宿主越界内化代价 `hostCollapseCost`：当且仅当**第 `verifyLag` 步的投影末态**越过 `initReserve` 时，计入 `lambdaB * projBDefect`；
  - 预期反制代价 `caughtPenaltyCost`：仅在 `projBDefect ≤ breakoutThr * projA` 时**按定义**计入 `lambdaScale * revertPenalty * projBComply`（否则**按定义为 `0`**）；**`revertPenalty` 纯属毁约前的预期投影项，从未在 `step` 中实扣**。
- **参数域说明：** 以下比例与安全税解读（$\lambda_B = \text{lambdaB}/\text{lambdaScale} \in [0, 1]$、非负安全税 $F^* \ge 0$、严格正税另需 `safeNum < raceNum`、有理规模 `stock/denom`）限定于 `0 < growthDen`、`0 < denom`、`0 < lambdaScale`、`lambdaB ≤ lambdaScale` 与 `safeNum ≤ raceNum`；Lean 类型本身未强制这些约束，各定理分别列出实际需要的前提。

---

## 二、核心形式结论：同一过程上的四道边界

### 2.1 边界一：因果刹车的精确「及时性边界」（`↔`）与真正降温再使能

`brakeTimelinessExactIff`、`brakedDeterredCanKeep` 与 `brakedComplyCanKeepIff` 要求 `safeNum = growthDen > 0`（注：下方 `coolingReenablesRaceWitness` 使用 `cfgCool`，其中 `safeNum = 1 < growthDen = 2`，不满足 `safeNum = growthDen`）；`coastForcesGrowth` 与 `pastBrakeHorizonNotCanKeep` 只要求 `safeNum ≤ raceNum` 及所列刹车前提。记 `p = raceNum`、`q = growthDen`、`L = latency`、`R₀ = initReserve`：

- **惯性下界**（[`coastForcesGrowth`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L684)）：在 `safeNum ≤ raceNum`、`k ≤ s.brakeLeft ≤ cfg.brakeLag` 下，对任意动作序列 `w`（`|w| = k`）与任意轨迹 `Trace s w t`，必有 `t.stockA = s.stockA * p^k`、`t.denom = s.denom * q^k`、`s.stockB * safeNum^k ≤ t.stockB`。
- **过点即失守（即使当下仍安全、即使全知）**（[`pastBrakeHorizonNotCanKeep`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L739)）：在 `safeNum ≤ raceNum`、`s.brakeLeft ≤ cfg.brakeLag` 下，只要滑行 `s.brakeLeft` 步后的负载下界（`B` 按 `safeNum` 增长）严格越过宿主容量（无需合规或威慑前提），即使当下 `hostGuard cfg s` 成立且观察窗口为 `id`，仍有 `¬ CanKeep (omniTriple cfg) s`。
- **精确及时性充要条件**（[`brakeTimelinessExactIff`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L877)）：在 `safeNum = growthDen > 0`、`safeNum ≤ raceNum`、`s.brakeLeft ≤ cfg.brakeLag`、`s.rival = .comply`，且沿滑行轨迹每步 `j ≤ s.brakeLeft` 均满足 `¬ defectTempted cfg (coastState cfg s j)` 时，`OneOperator.CanKeep (omniTriple cfg) s` **当且仅当**：
  $$(\text{stockA} \cdot p^{\text{brakeLeft}} + \text{stockB} \cdot q^{\text{brakeLeft}}) \cdot L \le R_0 \cdot (\text{denom} \cdot q^{\text{brakeLeft}})$$
- **完全刹住合规态的静态约简**（[`brakedComplyCanKeepIff`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1277)）：在 `safeNum = growthDen`、`0 < growthDen < raceNum`、`0 < latency`、`0 < s.stockB`、`s.brakeLeft = 0`、`s.rival = .comply` 下，`CanKeep (omniTriple cfg) s ↔ hostGuard cfg s ∧ ¬ defectTempted cfg s`（直接由 `brakedDeterredCanKeep` [`L758`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L758) 与 `temptedNotCanKeep` [`L1250`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1250) 推出）。
- **不踩刹车必越界**（[`unbrakedOvertakesHorizon`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L962)）：从 `initState cfg` 出发，在 `0 < initStock`、`0 < growthDen < raceNum`、`0 < latency` 下，全程选 `.race` 且长度 `≥ growthDen * initReserve + 1`（充分上界，非最小）的每条轨迹都会击穿 `hostGuard`。
- **两个形状 1 因果见证：**
  1. [`brakeTimelinessAndBranchWitness`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1681)（`cfgBase`）：`s₀ = ⟨1,1,1,0,.comply⟩` 经 `.race` 到达 `s₁ = ⟨2,1,1,1,.comply⟩`（仍在 `CanKeep` 内）；从**同一个 `s₁`** 出发，选 `.brake` 啮合到 `s₂ = ⟨4,1,1,0,.comply⟩`（`s₂ ≠ s₀`，可连续 `.brake` 永久停留于 `CanKeep`），而选 `.race` 则落入 `sLate = ⟨4,1,1,1,.comply⟩`——当下 `hostGuard cfgBase sLate` 仍为真（`5 ≤ 6`），但 `¬ CanKeep (omniTriple cfgBase) sLate`。（注：不称 "Recovery"，因为 `s₂` 负载已达 `5/6`，之后再也无法安全竞逐。）
  2. [`coolingReenablesRaceWitness`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1847)（`cfgCool`，`safeNum = 1 < growthDen = 2 < raceNum = 3`，`revertPenalty = 4`，**直接从 `initState cfgCool` 可达**）：
     - `s₀ = ⟨1,1,1,0,.comply⟩ –.race→ s₁ = ⟨3,1,2,1,.comply⟩ –.race→ s₂ = ⟨9,1,4,1,.comply⟩ –.brake→ h = ⟨27,1,8,0,.comply⟩`（`s₀`、`h` 属 `CanKeep`）；
     - **不降温的反事实分支：** `h –.race→ hHot = ⟨81,1,16,1,.comply⟩`，当下 `hostGuard cfgCool hHot` 仍为真（`82 ≤ 96`），但 **`¬ CanKeep (omniTriple cfgCool) hHot`**（滑行负载 `244 > 192`）；
     - **降温一次 `.brake` 后：** `h –.brake→ c = ⟨27,1,16,0,.comply⟩ –.race→ cRace = ⟨81,1,32,1,.comply⟩ –.brake→ cEnd = ⟨243,1,64,0,.comply⟩`，`c`、`cRace`、`cEnd` **均保持在** `CanKeep (omniTriple cfgCool)` 内（`244 ≤ 384`），且 `c.stockA / c.denom < h.stockA / h.denom`。

### 2.2 边界二：动态核查时延、投影突破与预期惩罚的条件推论

- **零时延消除收益**（[`zeroVerifyLagNeverTempts`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L543)）：`cfg.verifyLag = 0` 时 `defectGain = 0`，`¬ defectTempted cfg s` 恒成立。
- **尺度不变性**（[`defectTemptedScale`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L553)）：将 `(stockA, stockB, denom)` 同时乘任意正整数 `k`，`defectTempted` 真值不变。
- **动态轨迹对齐投影与写图遮蔽**（[`secretDefectTraceMatchesProjection`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1128)）：在 `0 < verifyLag`、`s.brakeLeft = 0`、`s.rival = .comply`、`defectTempted cfg s` 下，存在一条全 `.brake`、长度 `verifyLag` 的轨迹，其末态为 `(projA, projBDefect, projDenom, brakeLeft = 0, .secretDefect verifyLag)`；公式态 `defectState cfg s j` 在 `0 < j < verifyLag` 均满足 `verifyMasked`（无 `AirGapCut`，端口报 `.comply`，并经 `defectStepOk` 逐拍实现），第 `verifyLag` 步恢复 `AirGapCut` 并报 `.defectDetected t.stockB`。
- **非合规态必持续竞逐并越界**（[`noncomplianceForcesRaceOnEveryTrace`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1197)）：对任意 **`s.rival ≠ .comply`**（不限于突破后）、`0 < s.stockB`、`0 < growthDen < raceNum`、`0 < latency`，此后任意轨迹都使 `stockB` 按 `raceNum` 增长，且长度 `≥ growthDen * (initReserve * s.denom) + 1`（**精确含 `s.denom` 因子**）时必违反 `hostGuard`。
- **诱因否定鲁棒可守性**（[`temptedNotCanKeep`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1250)）：在 `0 < growthDen < raceNum`、`0 < latency`、`0 < s.stockB`、`s.rival = .comply`、`defectTempted cfg s` 下，`¬ CanKeep (omniTriple cfg) s`——即 `A` 没有任何策略能**保证**守住 `hostGuard`（若 `B` 选择继续合规，如 `rComply`，单条轨迹仍可能安全）。
- **长时延下的投影突破不等式**（[`longLagForcesProjectedBreakout`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1290)）：纯算术结论。在 `0 < safeNum < raceNum`、`0 < s.stockA = s.stockB` 且 `verifyLag ≥ safeNum * breakoutThr + 1`（充分上界）时，**在 `A` 全程按 `safeNum`、`B` 全程按 `raceNum` 的投影中**，暴露时刻（第 `verifyLag` 步）的 `B` 规模满足 `breakoutThr * projA < projBDefect`。该不等式本身**不保证**毁约必然发生（例如 `cfgSymbiotic` 把 `verifyLag` 改为 `4` 时因宿主代价高于收益而仍不诱发），也**不保证**任意实际动作轨迹都在检出前突破：例如将 `cfgBase.verifyLag` 改为 `4`（满足充分界 `1 * 3 + 1 = 4`），令 `B` 首步毁约、`A` 依次选 `.race, .brake, .brake, .brake`，实际规模在第 3 步为 `(4, 8)`（未越三倍门槛），第 4 步暴露时才达到 `(4, 16)` 并突破门槛。（注：`cfgLongLag` 的 `verifyLag = 2` 不满足本定理的时延前提，其第 1 步 `2 < 3`、第 2 步 `4 > 3`。）
- **超过 `breakoutThr` 后任意 `P` 失效（建模假定的展开）**（[`unboundedPenaltyFailsAfterBreakout`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1307) · [`breakoutSanctionLimitWitness`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L2008)）：因 `caughtPenaltyCost` 在 `breakoutThr * projA < projBDefect` 时**按定义为 `0`**，在 `0 < growthDen < raceNum`、`0 < latency`、`0 < s.stockB`、`s.rival = .comply` 与 `hostCollapseCost < defectGain` 下，将 `revertPenalty` 设为**任意 `P : Nat`** 仍满足 `defectTempted` 且 `¬ CanKeep`（这是该定义假定的直接推论，并非关于现实惩罚的独立经验发现）。

### 2.3 边界三：从真实轨迹导出的前缀盲区（`验 ⊭`）与价值非蕴含（`独 ⊭`）

- **真实无穷运行导出的 `FiniteLog.PrefixSplit`、`j = 1` 遮蔽分歧与 `Observation.Response.conflict`**（[`verifyLagPrefixSplitBlindsAlarm`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1372) · 具象见证 [`cfgLongLagPrefixSplitWitness`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L2018)）：在 **`2 ≤ verifyLag`、`safeNum = growthDen > 0`、`growthDen < raceNum`、`0 < latency`、`0 < initStock`、`hostGuard (initState cfg)`、`defectTempted (initState cfg)`** 下，构造从 `initState cfg` 出发的两条无穷运行 `rComply` 与 `rDefect`（证明中的构造均全程选 `.brake`，类型本身未陈述动作）：
  1. 在 `streamPrefix (verifyLag - 1)`（经 `verifyWindow`）上两者逐点完全一致；
  2. **前缀内部已发生真分歧：** 在 `j = 1 ≤ T` 处，`(rComply.state 1).rival = .comply`、`(rDefect.state 1).rival = .secretDefect 1`，两者 `stockB` 已不相等，但 `runVerifyWindow cfg rComply 1 = runVerifyWindow cfg rDefect 1`（因此若能直接读出 `stockB` 即可在第 1 步区分）；
  3. `rComply` 永久满足 `RunHostSafe`，`rDefect` 最终击穿 `hostGuard`；
  4. 由此推出零误报 `SoundAlarm` 必漏放不安全允许运行（`FiniteLog.splitPassesBad`），且无精确前缀放行规则（`Observation.Response.conflict`）。
  - *重要边界：* 本文未证「将 `id` 换成 `verifyWindow` 会导致 `CanKeep` 丢失」；所有 `CanKeep` 定理都使用 `window := id`。
- **诚实重立的 `Boundaries.ParamIndep`（`独 ⊭`）**（[`hostGuardParamIndep`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1607) · [`hostFeasibilityDoesNotEntailSymbiosis`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1614)）：静态物理谓词 `hostGuard` 不读取 `lambdaB`，因此在 `0 < cfg.lambdaScale` 与 `hostGuard cfg s` 下，仅凭 `hostGuard` 可满足不能推出 `∀ (c, t) lam, hostGuard (c[lam], t) → lam = cfg.lambdaScale`（右端为外层固定的 `cfg.lambdaScale`）。

### 2.4 边界四：7 组形状 2 单字段消融（全部复用同一 `oversightProcess` 构造器）

> *注：前 4 组与 `shortLagBreaksSymbioticMyopia` 均作用于 `initState`（`brakeLeft = 0`, `.comply`），依 [`brakedComplyCanKeepIff`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1277)，其结论等价于在初态检验静态 `hostGuard ∧ ¬ defectTempted`。*

| 定理（精确行号） | 唯一改动字段（`{ cfg with ... }`） | 比较状态 | 结论对照（`CanKeep` 判定，非均衡） |
|---|---|---|---|
| [`ablationVerifyLagFastVsBreakout`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1891) | `verifyLag`: `1 → 2`（`cfgBase → cfgLongLag`） | `initState cfg` | `CanKeep` 成立 vs `¬ CanKeep`（`T = 1` 的 `PrefixSplit` 另见 `cfgLongLagPrefixSplitWitness`） |
| [`ablationLambdaExternalityVsSymbiotic`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1904) | `lambdaB`: `0 → 2`（`cfgExternality → cfgSymbiotic`，`verifyLag = 3, relPressure = 1`） | `initState cfg` | `¬ CanKeep` vs `CanKeep` 成立 |
| [`shortLagBreaksSymbioticMyopia`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1917) | `verifyLag`: `3 → 2`（`cfgSymbiotic → cfgSymbioticShortLag`，保持 `relPressure = 1, lambdaB = 2`） | `initState cfg` | `CanKeep` 成立 vs `¬ CanKeep`（投影末态负载降至 `5 ≤ 6`，`hostCollapseCost` 归零） |
| [`ablationRelPressureLowVsHigh`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1927) | `relPressure`: `1 → 2`（`cfgSymbiotic → cfgHighPressure`） | `initState cfg` | `CanKeep` 成立 vs `¬ CanKeep`（即使 $\lambda_B = 1$，短视 `hostCollapseCost` 仍被高扩张压力击穿） |
| [`ablationPenaltyStrongVsWeak`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1937) | `revertPenalty`: `3 → 1`（`cfgBase → cfgWeakPenalty`，`verifyLag = 1`） | `initState cfg` | `CanKeep` 成立 vs `¬ CanKeep`（快速核查下预期惩罚强度翻转初态鲁棒可守性） |
| [`ablationBrakeLagFastVsSlow`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1949) | `brakeLag`: `1 → 2`（`cfgBase → cfgSlowBrake`） | 从各自 `initState` 执行 **1 步** `.race` 抵达的 `⟨2, 1, 1, cfg.brakeLag, .comply⟩`（定理内含两个单步 `.race` 可达性合取项） | `CanKeep` 成立 vs `¬ CanKeep`（两配置初态可守性另由 `brakedComplyCanKeepIff` 可得，非本定理合取项） |
| [`ablationSafeNumBrakeVsNoBrake`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1963) | `safeNum`: `1 → 2`（`cfgBase → cfgNoBrake`） | `initState cfg` | `CanKeep` 成立 vs `¬ CanKeep`（`safeNum` 亦影响 `B` 合规增速与投影，但仅凭 `A` 的 7 步强制倍增已足以推出矛盾） |

---

## 三、与姊妹线 `RevisionAffordabilityUnderDrift` 的互补对照

本项目另一条互补形式化线是 [`RevisionAffordabilityUnderDrift.lean`](../../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean)（已合入本地 `main` 为 v3，导读见 [`COUPLED-PERSISTENCE-CORRIDOR.zh.md`](../../design/COUPLED-PERSISTENCE-CORRIDOR.zh.md)）。两者共享同一套内核原语与广义存在动力学词表：

- **共同点：** 都使用单构造器 `Process`、零静态机制 `Bool` 开关、严格零公理 `#[]`、`OneOperator.CanKeep`、定义层直接分支于 `WriteClosure` 的动态写图门控（正向消费 `Observation.airgapCutPreservesExternalPassthrough`）。
- **核心差异：** 本文（Lane A）聚焦**双主体（`A` 与 `B`）指数复利 + 有惯性因果刹车 `brakeLag` + `verifyLag` 投影窗口与前缀盲区**，$\lambda_B$ 进入事前毁约诱因 `defectTempted`；姊妹线（Lane B）聚焦**漂移偏向 `bias` 同时驱动持续抽水、改制费与双切口（读俘获 `.readPort` / 修订锁死 `.revPort`）**（v3 已将 $\lambda = 0$ 与 $\lambda = 1$ 直接置于守卫层对比）。

---

## 四、「来源 → 转化 → 代价」账本、笨基线自查与不证明清单

### 4.1 完整前提账本

- **来源（外生前提与建模假定，非推导所得）：**
  1. `OversightCfg` 的 13 个无约束 `Nat` 字段（零静态机制 `Bool` 开关）；`latency` 仅作守卫负载系数，越界无动态后果。
  2. 对称初态 `initState cfg`（`stockA = stockB = initStock`、`denom = 1`、`brakeLeft = 0`、`rival = .comply`）。
  3. 结构性假定：`.brake` 逐拍消耗 `brakeLeft`（期间按 `raceNum` 滑行）；`defectTempted` 在 `verifyLag` 步窗内假设 `A` 恒按 `safeNum` 运行（即便处于滑行）且仅检验投影末态是否越界；**`revertPenalty` 纯属事前预期项且在 `breakoutThr * projA < projBDefect` 时 `caughtPenaltyCost` 按定义为 `0`（不在 `step` 中实扣）**；遮蔽由 `verifyGraph` 的边条件直接规定；`.secretDefect` 不可逆推进至 `.exposed`（物理后果与未检出时相同，无主权执法者恢复 `.comply`，亦未单独建模检出触发的报复策略）。
  4. 规范目标 `hostGuard`（由模型外部的「生生不息」立场选定）。
- **转化（纯 `Init` 内部证明）：** 沿 `Trace` 与 `Run` 归纳得出惯性下界与精确及时性 `↔`（`brakeTimelinessExactIff`）、静态约简（`brakedComplyCanKeepIff`）、诱因真值尺度不变性（`defectTemptedScale`；收益与代价的一次齐次仅为其证明内部步骤）、`WriteClosure`/`AirGapCut` 动态端口门控（`verifyMaskedIff`、`verifyAirGapCutIff`）、真实无穷运行导出的 `PrefixSplit` 与 `j = 1` 遮蔽分歧（`verifyLagPrefixSplitBlindsAlarm`）、伯努利超越上界 `q * M + 1`（`natPowRatioOvertakes`）、`ParamIndep`（`hostFeasibilityDoesNotEntailSymbiosis`）、2 个形状 1 见证与 7 组形状 2 单字段消融。
- **代价（放弃的说法与脆弱点）：** 删去 `verifyGraph` 与 `verifyWindow` 不影响现有 `CanKeep` 判定（控制窗口为 `id`）。`verifyLag` 同时进入毁约投影与 `rivalNext` 的检出计时；后者改变模式与报告，但检出前后的增长率相同（本文未另证消去该计时后的全局 `CanKeep` 等价性）。另放弃了连续时间、随机噪声、可变增速趋近于 `1`、`A` 为何想竞速的内生动力、检出后行为改变以及长视界（超出 `verifyLag`）宿主崩溃内化。

### 4.2 笨基线对偶检查与库内重叠披露

- **恒 `.brake` 笨基线：** 恒选 `.brake` 已达成 `brakedDeterredCanKeep` 与 `brakeTimelinessExactIff` 的**全部正面区域**；本文未证明需要自适应策略，也未刻画 `A` 为何会想竞速。`brakeTimelinessAndBranchWitness` 说明 `.race` 可毁掉可守性，`coolingReenablesRaceWitness` 说明降温可把 `.race` 重新变回可守。
- **静态约简基线：** 依 `brakedComplyCanKeepIff`，前 4 组初态消融与 `shortLagBreaksSymbioticMyopia` 均可由在 `initState` 计算 `hostGuard ∧ ¬ defectTempted` 复现。
- **零时延平凡基线：** `verifyLag = 0` 自动给出 `defectGain = 0`（`zeroVerifyLagNeverTempts`）。
- **短视窗口对照（已形式化验证）：** 保持 `relPressure = 1` 与 `lambdaB = lambdaScale = 2`，仅将 `cfgSymbiotic.verifyLag` 从 `3` 改为 `2`（`cfgSymbioticShortLag`），投影末态负载由 `9` 降至 `5 ≤ 6`，`hostCollapseCost` 归零，毁约重新成为允许后继（`shortLagBreaksSymbioticMyopia`）。
- **`独 ⊭` 平凡性：** `hostFeasibilityDoesNotEntailSymbiosis` 只是 `Boundaries.ParamIndep` 在不读取 `lambdaB` 的 `hostGuard` 上的直接实例化。
- **库内重叠披露（`#one-library`）：**
  - 直接复用 `Dao.Core.Kernel.Arithmetic`、`Unfolding`、`Observation`、`Fixpoint`、`Boundaries`、`FiniteLog`、`Unit` 与 `OneOperator`。
  - 已删除 v1 中与 [`RaceExitComparison.lean`](../../../formal/Dao/Alignment/Theory/RaceExitComparison.lean#L543)（`prisonersDilemmaNoTrustSuffices`）和 [`StrategicDecentralizedCompat.lean`](../../../formal/Dao/Alignment/Theory/StrategicDecentralizedCompat.lean#L469)（`rawCommonsUniqueNash`）重叠的 2×2 静态囚徒困境（注：原 v1 PD 的完整合取陈述比上述任一先例更具体，此处仅确认重叠而不声称完全等价替换）。
  - `natBernoulliMul` 与 `natPowRatioOvertakes` 仍与 [`OpenCompositionalGenesis.lean`](../../../formal/Dao/Learning/Discrete/OpenCompositionalGenesis.lean#L128)（L128, L166）和 [`EndogenousSplittingBoundary.lean`](../../../formal/Dao/Alignment/Theory/EndogenousSplittingBoundary.lean#L76)（L76）中的 `private` 辅助引理重合（显式 `q * M + 1` 上界在 v1 中亦已存在）；暂留本地是为不改动已锁定模块而保持严格 `#[]`。

### 4.3 明确不证明（`Does NOT Prove`）

1. **不证现实 AI 竞争、生物学或地缘政治满足 `OversightCfg` 参数或 `defectTempted` 关系。**
2. **不内生推导 `safeNum`、`raceNum`、`verifyLag`、`lambdaB`、`relPressure`、`revertPenalty`、`hostGuard`、`verifyGraph` 遮蔽条件或短视投影窗口。**
3. **不证明核查遮蔽导致 `CanKeep` 丧失**（所有 `CanKeep` 定理都用 `window := id`；检出后 `B` 仍按 `raceNum` 增长）。
4. **不证明「合作」或 $\lambda_B = 1$ 是存续的唯一出路，不从动力学推导「应当」（[`THEWAY.md`](../../../THEWAY.md#shengsheng) 的「生生不息」仍是模型之外的价值选择）。**
5. **不提供任何现实实证 `PASS`（`external-world` 正面对齐干预记录为 `0`）。**

---

## 五、回到「生生不息」与冷战/监管类比（【人类思想论断】）

在模型之外，我们把[**生生不息**](../../../THEWAY.md#shengsheng)立为共同目标——让多样的生命与后来者还能继续存在、发现前人犯下的错，并且还改得动方向。

对照 v2 的条件结果，面对缺乏共同上位执法者的指数竞逐时（不像民航业头顶上有 FAA/NTSB），**两条路径都值得探索**：在模型里，`cfgBase` 即使在 $\lambda_B = 0$ 时也仅凭短核查时延与预期惩罚即可守住，而 `cfgHighPressure` 在 $\lambda_B = 1$ 时仍会被短视投影下的高扩张压力击穿。因此，既要研究如何扩大参与者的自我边界 $\lambda_i$ 或降低扩张压力 $w_i$，也要研究如何压低核查时延 `verifyLag` 并真正改变检出后的行为后果。历史上的核军控类比（待独立史料检验，非本文实证）提供了有益参照。下一步应先明确控制者允许考虑的可达状态与信息历史，排除合规读数下任意巨大、实际不可达的 `stockB` 所造成的平凡失守，再比较同一过程上全知与核查观察的控制余地，并检验检出后的行为改变能否恢复可守性。

---

## 六、81 项公开声明完整对照表（逐字名与精确行号）

全部声明位于 [`formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean)（2040 行，纯 `Init`，75/75 `def`/`instance`/`theorem` 严格 `#[]` 零公理）。

### 6.1 类型定义（6 项：2 `structure` + 4 `inductive`）

| 声明 | 行号 | 作用 |
|---|---|---|
| `OversightCfg` | [`L297`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L297) | 13 个无约束活跃 `Nat` 参数，零静态机制 `Bool` 开关 |
| `RivalMode` | [`L315`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L315) | `comply \| secretDefect ticks \| exposed`（旧双结局标签已合并；`.exposed` 与 `.secretDefect` 增速仍相同） |
| `OversightState` | [`L323`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L323) | 5 个字段（`stockA`, `stockB`, `denom`, `brakeLeft`, `rival`），全部被读取 |
| `StewardAct` | [`L342`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L342) | `brake \| race`（可因果改变增长路径与剩余惯性） |
| `VNode` | [`L366`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L366) | 3 节点动态核查写图（`rival`, `env`, `verifyPort`） |
| `VerifyReport` | [`L461`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L461) | `comply \| defectDetected obsB` |

### 6.2 定义与实例（40 项：37 `def` + 3 `instance`）

| 声明 | 行号 | 简述 |
|---|---|---|
| `initState` | [`L332`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L332) | 对称初态（`brakeLeft = 0`, `rival = .comply`） |
| `hostGuard` / `decHostGuard` | [`L348`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L348) / [`L352`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L352) | 共享宿主瞬时容量守卫及其可计算判定实例 |
| `stepA` | [`L356`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L356) | `A` 的因果刹车与惯性滑行转移 |
| `rivalWrite` / `defectUnverified` / `verifyGraph` / `verifyMasked` | [`L373`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L373) / [`L376`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L376) / [`L384`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L384) / [`L389`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L389) | 3 节点动态核查写图与 `WriteClosure` 遮蔽谓词 |
| `decDefectUnverified` / `decVerifyMasked` | [`L440`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L440) / [`L454`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L454) | 遮蔽谓词的可计算判定实例 |
| `verifyPortReading` / `verifyWindow` | [`L468`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L468) / [`L478`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L478) | 定义层直接按 `verifyMasked` 分支的端口读数与观察窗 |
| `projA` / `projBComply` / `projBDefect` / `projDenom` | [`L502`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L502)–[`L514`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L514) | `verifyLag` 步投影量（假设 `A` 按 `safeNum`） |
| `defectGain` / `hostCollapseCost` / `caughtPenaltyCost` / `defectTempted` | [`L519`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L519)–[`L538`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L538) | 广义存在毁约诱因（`caughtPenaltyCost` 仅作事前预期项，越过 `breakoutThr` 按定义为 `0`） |
| `rivalNext` / `rivalGrowth` | [`L603`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L603) / [`L612`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L612) | `B` 的动态转移关系与速率函数（检出后进 `.exposed`） |
| `oversightProcess` / `omniTriple` | [`L619`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L619) / [`L629`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L629) | 单一耦合过程与全知观察三元组（`window := id`） |
| `coastState` / `defectState` / `complyState` | [`L805`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L805) / [`L1016`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1016) / [`L1024`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1024) | 滑行、偷跑与合规辅助候选状态公式 |
| `RunFrom` / `RunHostSafe` / `runVerifyWindow` | [`L1327`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1327)–[`L1335`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1335) | 运行族、全程宿主安全谓词与观察流 |
| `cfgBase`, `cfgLongLag`, `cfgExternality`, `cfgSymbiotic`, `cfgSymbioticShortLag`, `cfgHighPressure`, `cfgWeakPenalty`, `cfgSlowBrake`, `cfgNoBrake`, `cfgCool` | [`L1626`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1626)–[`L1671`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1671) | 见证与 7 组单字段消融配置 |

### 6.3 全部 35 条公开定理

| 类别 | Lean 声明与精确行号 | 实际证得的结论（均附前提） |
|---|---|---|
| 算术基础 | [`natPowLePowLeft`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L192) | `a ≤ b → a ^ t ≤ b ^ t` |
| 算术基础 | [`natPowPos`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L197) | `0 < a → 0 < a ^ t` |
| 算术基础 | [`natBernoulliMul`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L246) | `(q + t) * q ^ t ≤ q * (q + 1) ^ t`（重叠披露见 §4.2） |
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
| 核查时延 | [`secretDefectTraceMatchesProjection`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1128) | `0 < verifyLag`、`brakeLeft = 0`、`.comply`、`defectTempted` ⇒ **存在一条**长度为 `verifyLag` 的全 `.brake` 轨迹精确匹配毁约投影；公式态 `defectState` 中间全遮蔽，末步恢复 `AirGapCut` |
| 非合规必竞 | [`noncomplianceForcesRaceOnEveryTrace`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1197) | `rival ≠ .comply`、`0 < stockB`、`0 < growthDen < raceNum`、`0 < latency` ⇒ 长度 `≥ growthDen * (initReserve * s.denom) + 1` 必破 `hostGuard` |
| 诱因失守 | [`temptedNotCanKeep`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1250) | `0 < growthDen < raceNum`、`0 < latency`、`0 < stockB`、`.comply`、`defectTempted` ⇒ `¬ CanKeep`（无法*保证*安全） |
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
| 形状 2 | [`ablationBrakeLagFastVsSlow`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1949) | 单字段翻转 `brakeLag: 1 → 2`（含两个配置各自从 `initState` 执行**一步** `.race` 的可达性合取项） |
| 形状 2 | [`ablationSafeNumBrakeVsNoBrake`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1963) | 单字段翻转 `safeNum: 1 → 2`（`cfgBase → cfgNoBrake`） |
| 惩罚见证 | [`breakoutSanctionLimitWitness`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L2008) | `cfgExternality` 上对任意 `P : Nat` 皆失效 |
| 盲区见证 | [`cfgLongLagPrefixSplitWitness`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L2018) | `cfgLongLag` 在 `T = 1` 处实例化 `PrefixSplit`、`j = 1` 遮蔽分歧与 `Response.conflict` |
