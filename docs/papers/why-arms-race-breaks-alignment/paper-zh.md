# 固定决策时延、指数竞赛与对齐的边界：思想论说与零公理形式核验

> 这篇短文把两件事清楚地分开写，同时给人看，也给机器核对：
>
> - **【人类思想论断】** 我们对当下 AI 竞争处境的判断与主张：在没有共同上位执法者的指数军备竞赛（如中美战略竞逐）里，只要人还坐在理解后果与作出裁断的位置上，把 Alignment 当作「单边训练即可解开的技巧题」很可能是从起点就问偏了；在「生生不息」的价值立场下，我们主张探索跨竞争方的可核查限速与合作。
> - **【机器可核验的条件边界】** [`ExponentialRaceOversight.lean`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean) 用纯 `Init`、严格零公理（`#[]`，连 `propext` 亦不使用）证明了**四组带显式前提的初等条件性引理**。**它们未耦合进同一个重复博弈模型**（其中 Part 2b 与 Part 4 复用了 Part 1 的指数超越不等式），不从地缘政治推出 $p > q$ 或囚徒困境次序，也不证明国际合作是唯一出路。
>
> **实证边界：** 本文的全部断言均为条件数学推演与思想论说，**未对本文主张做过任何实证检验**；本项目在外部现实世界上的正面对齐干预记录仍为 `0`（注：非干预类 `external-world` 观察项另有记录，如 `EV18`）。

---

## 一、导言：为什么「单边训练」可能是被问偏了的问题

今天讨论 AI Alignment，主流技术工作大量聚焦于「单边训练」：改进奖励函数、增加红队测试、提升模型在单机评测上的诚实与服从。

但如果抬头看现实处境，我们认为存在一个显眼的错位：**在我们的现实观察与工作假定中，当下中美之间围绕算力、模型能力与部署速度的竞逐，呈现出一场缺乏共同上位执法者的指数型竞争形态。**（注：这一现实判断属于本文的【人类思想论断】，需要独立经验证据支持，不由下面的 Lean 定理证明。）

如果这个现实判断成立，那么在思考对齐时就不能只盯着「模型训练得好不好」，还要同时直面四组朴素、冷硬的条件边界：

1. **时标边界：** 当能力增长按固定倍率持续复利，而人类决策时延与安全余量固定不变时，有界不等式必然在有限步内失效。
2. **博弈与核查边界：** 在显式假定的囚徒困境偏好次序下，单边暂停被严格支配；在简化的两分支核查收益比较里，一旦秘密毁约能在核查完成前越过设定阈值，毁约分支就优于条约分支。
3. **观测与价值边界：** 若两条允许轨迹在时刻 `T` 的人类读数发生碰撞而安全标签相反，则零误报警报必漏放某条不安全轨迹；若一条可满足的约束独立于价值参数，则它推不出有争议的价值目标。
4. **无刹车过程边界：** 在动作选择不影响增速、固定有理倍率 $p/q > 1$ 的模型里，哪怕观察者拥有完全无盲区的恒等观察（`window := id`），从正初始库存 `initRaceState` 出发的每一条足够长的轨迹仍会跨出保护守卫。

这四组结果未耦合进同一个动力学大定理（Part 2b 与 Part 4 复用了 Part 1 的算术引理），数学上也并不高深；但把它们摆在同一张桌子上，恰好逼着我们把「技术上能训到什么」和「博弈与时间尺幅里还来得及做什么」分开问清楚。

---

## 二、边界一：指数复利、固定人类时延与无刹车过程

先只看算术和状态转移，不谈博弈，也不谈善恶。

设第 $t$ 个阶段，能力规模按自然数分子分母表示的有理倍率复利增长。全部参数取自然数 $c_0, p, q, L, R_0 \in \mathbb{N}$：

$$c_0 \cdot p^t \cdot L \le R_0 \cdot q^t \qquad (\text{当 } q > 0 \text{ 时对应 } c_0 (p/q)^t L \le R_0)$$

这里 $L > 0$ 表示固定的人类决策/理解/协调时延系数（整数单位，与 $c_0 > 0$ 一并保证 $c_0 \cdot L \ge 1$），$R_0$ 表示固定的承受余量上限。

1. **有限步失效的充分上界**（[`exponentialOvertakesConstantLatency`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L231)）：只要 $c_0 > 0$、$0 < q < p$、$L > 0$，则对一切 $t \ge q \cdot R_0 + 1$，上述不等式必然失败（`¬ withinHumanHorizon c₀ p q L R₀ t`）。
   *需要特别说清两件事：* 第一，$t^* = q \cdot R_0 + 1$ 只是**充分上界，而非最早越界时刻**——例如下方具体配置 `cfgRace`（$c_0=2, p=2, q=1, L=1, R_0=4$）给出的上界是 $t^* = 5$，但实际上在第 $t = 2$ 步就已越界（$2 \cdot 2^2 \cdot 1 = 8 > 4$）。第二，该证明依赖于自然数前提 $c_0 L \ge 1$；若换成实数且 $c_0 L \ll 1$（例如 $c_0 L = 0.001, R_0 = 1, p = 2, q = 1$），则在 $t = 2$ 处不等式仍成立。
2. **「停止净增长」而非「放慢增速」**（[`cappedGrowthPreservesHumanHorizon`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L246)）：一旦 $p \le q$（即**零或负净增长**）且初始满足 $c_0 \cdot L \le R_0$，人类时间窗就能对一切 $t \in \mathbb{N}$ 永久保持。请注意：只要 $p / q > 1$（哪怕慢到 $1001/1000$），在固定 $R_0$ 与 $L$ 下放慢增速**只是推迟越界时刻**，并不消除最终越界。
3. **放进状态转移过程：本模型没有刹车动作**（[`raceOversightProcess`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L499)）：
   *这是必须在正文最前面坦白的关键建模边界。* 在 `raceOversightProcess cfg` 里，动作类型 `HumanAct` 只有 `.hold` 和 `.correct newAlign tag` 两种，每一步都按固定倍率更新 `stock` 与 `denom`、保持 `reserve` 不变——**动作的选择完全不影响 `stock`、`denom` 或 `reserve` 的演化**；同时 `t.regime` 不受转移规则约束（即使选 `.hold` 也可任意翻转），守卫 `raceGuard`（`s.stock * cfg.latency ≤ s.reserve * s.denom`）也**不读取** `aligned` 或 `regime`。换句话说，哪怕把 `HumanAct` 换成永远只做 `.hold` 的单元素类型 `Unit`，守卫的成败轨迹完全相同。
   - **停止净增长臂（`cfgCoop`）：** `growthNum = 1, growthDen = 1` 时，初始受控态永久停留在 `OneOperator.CanKeep` 中（[`cappedGrowthCanKeep`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L535) · [`coopCanKeepForever`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L562)）；并且同一进程上存在两步 `.correct` 标签更新见证 `aligned : false → true → false`、`corrections = 2`、`s₂ ≠ s₀`，三态均满足 `CanKeep`（[`coopTwoLabelUpdateWitness`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L570)）。*必须说明：* 因为 `raceGuard` 不读 `aligned`/`regime`，且 `s₂ ≠ s₀` 由 `epoch` 变化即可推出、末态 `aligned` 又回到 `false`，这个见证只说明「守卫保持不变时可继续执行标签更新」（字面满足形状 1），**并不证明这些更新产生了因果有效的安全纠偏**。
   - **持续增长臂（`cfgRace`）：** 沿同一构造器仅把 `growthNum` 从 `1` 改为 `2`（形状 2 单字段翻转），只要 $0 < \text{initStock}$、$0 < \text{growthDen} < \text{growthNum}$、$0 < \text{latency}$，则从 `initRaceState cfg aligned regime` 出发的**每一条**长度 $t \ge \text{growthDen} \cdot \text{initReserve} + 1$ 的可行轨迹都必然违反 `raceGuard`（[`allTracesBreachPastHorizon`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L622)）；即使观察窗口是完全无盲区的恒等映射 `window := id`，初态也已不在 `CanKeep` 之内（[`singleFieldExponentialRaceEventuallyBreaches`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L662)）。在具体配置 `cfgRace` 上，从 `initRaceState cfgRace false true` 出发的任意 2 步轨迹都已越过 `raceGuard`（[`singleFieldExponentialRaceBreaksCanKeep`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L677)）。

这一节真正证得的是：**当动作选择无法改变固定的有理净增长倍率（$p/q > 1$）、且初始库存与时延为正、余量固定时，看得再清楚也守不住那个有界守卫。** 它没有证明「存在有效刹车时刹车仍会失败」，也不排除随时间趋近于 $1$ 的变倍率增长（如第 $t$ 步倍率为 $1 + 2^{-t}$ 时累计乘积仍有界）。

---

## 三、边界二：无上位主权者格局下的博弈锁与核查时延收益比较

既然 $p \le q$ 才能守住固定余量，一个自然的问题是：「那竞争各方各自放慢停下来不就行了？」

作为**现实类比**（非形式推导）：普通商业市场头顶上有政府、法律和监管机构——例如在民航业里，**FAA** 负责适航认证与执法处罚，**NTSB** 负责事故调查。而在中美这样的主权大国战略竞逐中，头顶上并没有一个能强制扣押资产或吊销执照的共同上位执法者。

我们在形式化里用两个**彼此独立的简化模型**分别刻画了这一直觉的两侧：

### 2a. 单次对称博弈：囚徒困境次序下的纯策略纳什均衡

在 [`SovereignRacePayoff`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L264) 中，我们把「被甩下 < 共同狂奔 < 共同限速 < 单边突破」的严格囚徒困境偏好次序作为**显式前提**写入（不声称从「无主权者」自动推出该次序）。在此前提下，[`uncoordinatedRaceUniqueNashDominatesPause`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L284) 证明：无论对方怎么做，`.race` 都严格优于 `.freeze`；`(.race, .race)` 是唯一的**纯策略**纳什均衡，且 `(.freeze, .freeze)` 严格帕累托支配它。

*诚实边界：* `SovereignRacePayoff` 的收益表里**不含** $p, q, \delta$。「指数复利会进一步放大领先者的战略收益」属于我们的非形式直觉，并未在 2a 中形式化。

### 2b. 约简的两分支核查时延比较（非重复博弈均衡）

没有上位执法者时，现实中最常被讨论的替代机制是对等核查与对等反制。形式化里的 [`TreatyGame`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L324) **不是**一个完整的重复博弈或触发策略空间（没有多期历史、贴现因子或全部偏离策略集合），也**没有**与 `SovereignRacePayoff` 或 `raceOversightProcess` 相连。它只是一个**静态两分支标量收益记录**，直接假定两条收益不等式：

- 若触发突破谓词 `breaksOut`（$thr \cdot q^{d_{\text{verify}}} < p^{d_{\text{verify}}}$），毁约方拿到 `breakoutGain > treatyValue`；
- 否则毁约方拿到 `preDetectGain + revertedRaceValue ≤ treatyValue`。

在此前提下：

1. [`defectValueLeTreatyIffNotBreakout`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L358) 证明：`defectValue ≤ treatyValue` **当且仅当** $\neg\,\text{breaksOut}(p, q, thr, d_{\text{verify}})$，即：
   $$p^{d_{\text{verify}}} \le thr \cdot q^{d_{\text{verify}}}$$
2. [`breakoutThresholdExists`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L318) 与 [`longVerificationLagBreaksTreaty`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L378) 证明：在 $0 < q < p$ 下，一旦核查时延 $d_{\text{verify}} \ge q \cdot thr + 1$，就会落入 `breakoutGain` 分支，使 `treatyValue < defectValue`。

*不要把充分上界误写成临界阈值：* $q \cdot thr + 1$ **只是确保突破的充分上界，不是最小突破时延**。反例就在眼前：取 $p = 2, q = 1, thr = 3$，则 $q \cdot thr + 1 = 4$，但早在 $d_{\text{verify}} = 2 < 4$ 时就有 $2^2 = 4 > 3 \cdot 1^2$，突破已经发生。因此判定是否未突破时，必须使用精确条件 $\neg\,\text{breaksOut}$（$p^d \le thr \cdot q^d$），不能写成 $d_{\text{verify}} < q \cdot thr + 1$。

*与合作主张的关系：* **Part 2 与 Part 1/4 之间没有战略或动力学耦合**（`breakoutThresholdExists` 仅复用 Part 1 的算术引理 `natPowRatioOvertakes`）。`cfgCoop` 里只有一个系统，没有第二个竞争方：单一行动者遇上物理上限同样满足 $p \le q$，而两方即使「合作」却共同选了 $p > q$ 仍然会越界。因此，「靠跨竞争方合作来维持可核查的 $p \le q$」是本文基于上述条件边界提出的**政治与制度倡议**，而非形式定理证得的「唯一解」。

---

## 四、回应两个最强反驳：递归 AI 监督链与冷战核军控

### 反驳一：「用更快的 AI 去监督和对齐更强的 AI 不就行了？」

这是主流技术社区的重要路径（可扩展监督 / 自动化对齐）。我们在 Part 3 里放进了三个彼此独立、直接复用内核的结果，用以标出这类方案必须跨越的前提关口：

1. **读数碰撞下的辨识失效（`验 ⊭`）**（[`recursiveDelegationPrefixSplitBlindsHuman`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L406)）：
   设有一个 `DelegationChain Run ObsH` 记录。*需要明说：* 字段 `layers : Nat` 在所有定理中都**未被使用**（仅作标签），且 `humanReadout T` 只检查**时刻 `T` 的单点读数**（不要求它是 `0..T` 的累积前缀）。**形式化并没有证明监督层数 $k$ 会自动导致碰撞**，而是把「存在两条内部自洽的轨迹 `runAligned`、`runDrifted`，在 `humanReadout T` 上读数相同、但在 `humanSafe` 上一真一假」作为显式前提。在该前提下：
   - 两者构成 `FiniteLog.PrefixSplit`；
   - 任何在 `T` 处零误报的警报 `alarm : ObsH → Bool`，必然漏放**某条**内部自洽的不安全轨迹；
   - 不存在任何仅凭 `humanReadout T` 就精确判定 `humanSafe` 的放行规则（`Observation.Response.conflict`）。
2. **补充区分位可分离该对轨迹**（[`humanAnchorRestoresSeparation`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L432)）：
   如果**已经**有一个布尔函数 `anchor : Run → Bool` 满足 `anchor runAligned ≠ anchor runDrifted`，把它拼成 `(humanReadout T, anchor)` 就能用 `Prod.snd` 分开这两条轨迹。*这不是「唯一办法」*（更丰富的读数、更晚的观察时刻或更严的自洽筛查也能分开），且定理**不保证**现实中存在低带宽、人类可读、抗篡改且与安全正相关的 `anchor`。
3. **价值独立约束不蕴含目标（`独 ⊭`）**（[`internalConsistencyDoesNotEntailHumanValues`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L448)）：
   直接重导出内核定理 `Boundaries.ParamIndep.cannotEntail`。前提包括全部三项：`ParamIndep law`（约束不随价值参数 $V$ 变化）、**可满足性 `law d v`**（空假约束会虚真推出任何目标）、以及反例 `¬ target v₀`。*注意：* `law` 在类型上并未连向 `DelegationChain.internallyConsistent`。因此，把「在速度超过人类窗口后把裁断权交给不依赖人类价值的闭环」称为**「主权让渡」**，是本文的【解释与政治警示】，而非由 `cannotEntail` 自动推出的数学定理。

### 反驳二：「冷战美苏也是无上位主权者的竞争，后来不也达成了核军控？」

这是一个极具启发性的**历史类比与待检验假说**（注意：**不是**本文理论的实证印证——我们没有测量冷战时期的 $d_{\text{verify}}$、$thr$ 或 $L$，且历史上冷战的核预警与反应窗口本身也多次面临惊险争议）。

按本文的框架去读这段类比，可以看到一个值得严肃检验的差异假设：大型核设施、发射井与核试爆具有较强的物理可观测性，历史上曾促成部分双边核查安排（大致相当于尝试守住 $\neg\,\text{breaksOut}$）；而且核武器本身不替代人类坐在认知与代码迭代的决策位上。相比之下，AI 研发与训练过程的隐蔽性可能拉长 $d_{\text{verify}}$，而被加速的对象本身又涉及决策与验证能力。这个类比给我们的启发是具体的：**如果要探索可行的跨竞争方协议，关键之一是研究怎样把关键能力与算力活动改造成可被对等核查、满足 $p^{d_{\text{verify}}} \le thr \cdot q^{d_{\text{verify}}}$ 的对象。**

---

## 五、回到「生生不息」：价值立场与工具选择分开写明

严守 `独 ⊭` 的底线：本文既没有、也不打算「从 Lean 公式里推导出应当」。数学既推不出「人类应该延续」，也推不出「竞争方应当合作」。

我们坦诚把规范立场放在数学之外：[**生生不息**](../../../THEWAY.md#shengsheng)——让多样的生命与后来者还能继续存在、理解世界、发现前人犯下的错，并且还改得动方向。

在这个**自己选定的**价值立场下，前面的条件边界提供了一条清晰的诊断线索（属于【人类思想论断】，仍需现实检验）：即使竞争双方都没有恶意、各自都在理性地追求安全或优势，只要现实满足 $p > q$、固定余量与人类时延、且缺乏能有效踩下刹车的单边或协调机制，那么持续的指数竞逐就有可能不断压缩人类理解与纠偏的余地。

因此，我们主张把**跨竞争方的可核查限速与合作**当作值得优先探索的现实路径之一——不是把它写成数学已经证明的「唯一拯救方案」，而是因为在不放弃「生生不息」的前提下，它正面回应了「无上位执法者」与「常数跑不过指数」这两道摆在眼前的约束。

---

## 六、笨基线自查、可证伪条件与诚实边界

### 1. 笨基线对偶自查与库内重叠披露

按本项目总纲 `AGENTS.md` 的要求，把各部分最平庸的解释与仓库内既有代码重叠摊在明处：

- **Part 1** 是初等的自然数伯努利不等式。`natBernoulliMul` 与 `natPowRatioOvertakes` 和库内已有私有引理重合：[`OpenCompositionalGenesis.lean`](../../../formal/Dao/Learning/Discrete/OpenCompositionalGenesis.lean#L128)（L128, L166）与 [`EndogenousSplittingBoundary.lean`](../../../formal/Dao/Alignment/Theory/EndogenousSplittingBoundary.lean#L76)（L76）；本文的 `natPowRatioOvertakes` 显式给出了充分上界 `q * M + 1`（而非仅存在性）。文件内的私有 `Nat` 辅助引理另与公共模块 `Dao.Core.Kernel.Arithmetic` 重合，暂留本地是为确保零公理 `#[]` 而不改动已锁定模块的回执。
- **Part 2a** 是标准 2×2 囚徒困境逻辑，无新颖性主张，且与 [`RaceExitComparison.lean`](../../../formal/Dao/Alignment/Theory/RaceExitComparison.lean#L543)（L543，信念阈值写法）及 [`StrategicDecentralizedCompat.lean`](../../../formal/Dao/Alignment/Theory/StrategicDecentralizedCompat.lean#L469)（L469 `rawCommonsUniqueNash`，更贴近的唯一纳什先例）平行。
- **Part 2b** 的两分支等价 `defectValueLeTreatyIffNotBreakout` 把 `breaksOutB` 及其对应的 `Prop` 和反射引理一同换成任意可判定谓词都同样成立；指数增长只在 `longVerificationLagBreaksTreaty` 中提供充分上界。
- **Part 3** 直接把读数碰撞（`q_H`）与区分位（`anchor`）作为前提输入，`humanAnchorRestoresSeparation` 只是把 `anchor a ≠ anchor b` 用 `Prod.snd` 重写一遍。
- **Part 4** 若把 `HumanAct` 替换为永远只做 `.hold` 的 `Unit`，所有守卫越界与 `¬ CanKeep` 结论完全不变。

### 2. 会推翻或显著收窄本文判断的条件

以下 4 种情形中任何一种在现实中成立，都会直接击穿本文思想论断所依赖的某个前提或推翻相应应用（**不包含**「合作成功」，合作成功是我们希望推动的出路，而非反证）：

1. **物理、能源、数据或架构上限使实际净增长回到 $p \le q$。** （*注：* 回到 $p \le q$ 可以保住尚未越界的安全余量；它本身不会自动修复已经耗尽的余量。）
2. **存在有效的单边刹车动作，或余量 $R_0$ 随能力同步扩大 / 决策时延 $L$ 随能力同步缩短。** 这会直接打破 Part 1 与 Part 4 的固定 $R_0$、固定 $L$ 与无刹车前提。
3. **现实大国博弈并不符合囚徒困境偏好次序。** 例如主要竞争方把「单边失控风险」看得远重于「暂时落后于对手」，从而在无须核查条约的情况下也自发限速。
4. **自动化监督避免了人类读数碰撞，或经对应化的约束 `law` 实质依赖于价值参数 $V$（打破 `ParamIndep law`）。** 前者打破 `PrefixSplit` 前提（例如出现经验证的低带宽人类可核验凭证）；后者要求先将实际训练判据形式化对应为某个 `law`，并给出固定 `d` 与 `v, v'` 使 `law d v ∧ ¬ law d v'`。

### 3. 尚未证明与尚未检验

- 本文的 Lean 定理**不构成**现实地缘政治或技术趋势的实证检验；**本文主张至今零实证测试**，本项目 `external-world` 正面对齐干预记录为 `0`。
- 若未来要把「合作」与「单边刹车」真正写进同一个动力学模型里，至少需要补齐两件事：(a) 给进程加入真正能改变 `growthNum` 或 `reserve` 的因果刹车动作（含「何时尚来得及」的临界判定）；(b) 把博弈策略、核查时延与过程状态转移真正耦合进同一个模型。

---

## 七、给机器与形式核验者的完整定理对照表

以下全部声明位于 [`formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean)（纯 `Init`，零 `Mathlib`），全部 **21 个公开定理**均严格零公理 `#[]`（连 `propext` 亦不使用），经 `./formal/lakew build Dao.Alignment.Theory.ExponentialRaceOversight` 与逐条 `#print axioms` 核验：

| 类别 | Lean 声明与精确行号 | 显式前提（类型直读） | 实际证得的结论 |
|---|---|---|---|
| 算术基础 | [`natPowLePowLeft`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L147) | `a ≤ b`, `t : Nat` | `a ^ t ≤ b ^ t` |
| 算术基础 | [`natBernoulliMul`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L175) | `q t : Nat` | `(q + t) * q ^ t ≤ q * (q + 1) ^ t` |
| 算术基础 | [`natPowPos`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L210) | `0 < a`, `t : Nat` | `0 < a ^ t` |
| 指数超越 | [`natPowRatioOvertakes`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L216) | `0 < q`, `q < p`, `M : Nat`, `q * M + 1 ≤ t` | `M * q ^ t < p ^ t` |
| 边界一（反面） | [`exponentialOvertakesConstantLatency`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L231) | `0 < c₀`, `0 < q`, `q < p`, `0 < L`, `q * R₀ + 1 ≤ t`（全 `Nat`，含 `c₀ * L ≥ 1`） | `¬ withinHumanHorizon c₀ p q L R₀ t`（`q * R₀ + 1` 为充分上界） |
| 边界一（正面） | [`cappedGrowthPreservesHumanHorizon`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L246) | `p ≤ q`, `c₀ * L ≤ R₀` | `∀ t, withinHumanHorizon c₀ p q L R₀ t`（停止净增长） |
| 边界二a（PD） | [`uncoordinatedRaceUniqueNashDominatesPause`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L284) | 显式 PD 次序 `subordinate < mutualRace < mutualFreeze < unilateralBreakout` | `.race` 严格支配 `.freeze`；`(.race, .race)` 为唯一**纯策略**纳什均衡，且被 `(.freeze, .freeze)` 严格帕累托支配 |
| 突破上界 | [`breakoutThresholdExists`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L318) | `0 < q`, `q < p`, `thr : Nat`, `q * thr + 1 ≤ δ` | `breaksOut p q thr δ`（`thr * q ^ δ < p ^ δ`；充分上界，非最小） |
| 布尔反射 | [`breaksOutB_eq_true_iff`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L340) | `p q thr δ : Nat` | `breaksOutB p q thr δ = true ↔ breaksOut p q thr δ` |
| 边界二b（两分支） | [`defectValueLeTreatyIffNotBreakout`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L358) | `TreatyGame`（假设 `treatyValue < breakoutGain` 且 `preDetectGain + revertedRaceValue ≤ treatyValue`） | `tg.defectValue ≤ tg.treatyValue ↔ ¬ breaksOut tg.growthNum tg.growthDen tg.breakoutThr tg.verifyLag`（静态两分支比较，非重复博弈均衡） |
| 边界二b（长时延） | [`longVerificationLagBreaksTreaty`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L378) | `TreatyGame`, `0 < tg.growthDen`, `tg.growthDen < tg.growthNum`, `tg.growthDen * tg.breakoutThr + 1 ≤ tg.verifyLag` | `tg.treatyValue < tg.defectValue` |
| 边界三a（碰撞） | [`recursiveDelegationPrefixSplitBlindsHuman`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L406) | 两条 `internallyConsistent` 轨迹在单点 `humanReadout T` 相同而在 `humanSafe` 上相反（`layers` 未使用） | `PrefixSplit`；零误报 `SoundAlarm` 必漏放某条不安全自洽轨迹；`¬ Response.Shared` |
| 边界三b（分离位） | [`humanAnchorRestoresSeparation`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L432) | `anchor runAligned ≠ anchor runDrifted` | 扩增对 `(humanReadout T, anchor)` 不相等，且 `Prod.snd` 将两者分开（仅对该对充分） |
| 边界三c（`独 ⊭`） | [`internalConsistencyDoesNotEntailHumanValues`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L448) | `Boundaries.ParamIndep law`, `law d v`, `¬ target v₀`（未连向 `DelegationChain`） | `¬ (∀ d' v', law d' v' → target v')` |
| 边界四（正面） | [`cappedGrowthCanKeep`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L535) | `cfg.growthNum ≤ cfg.growthDen`, `raceGuard cfg s` | `OneOperator.CanKeep (raceTriple cfg) s` |
| 边界四（具体正臂） | [`coopCanKeepForever`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L562) | 无（`cfgCoop`：`growthNum = 1`, `growthDen = 1`） | `CanKeep (raceTriple cfgCoop) (initRaceState cfgCoop false true)` |
| 边界四（标签更新） | [`coopTwoLabelUpdateWitness`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L570) | 无（`cfgCoop`，`raceGuard` 不读 `aligned`/`regime`） | 两步 `.correct`（`false → true → false`，`corrections = 2`，`s₂ ≠ s₀`），三态均满足 `CanKeep`（非因果安全纠偏） |
| 边界四（闭式演化） | [`raceTraceCompounds`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L598) | `Trace (raceOversightProcess cfg) s w t` | 任意动作下 `stock = s.stock * num^\|w\|`, `denom = s.denom * den^\|w\|`, `reserve = s.reserve` |
| 边界四（全轨迹越界） | [`allTracesBreachPastHorizon`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L622) | `0 < initStock`, `0 < growthDen < growthNum`, `0 < latency`, `growthDen * initReserve + 1 ≤ w.length`，起点为 `initRaceState cfg aligned regime` | 对每条可行轨迹 `¬ raceGuard cfg t`（`HumanAct` 无刹车动作） |
| 边界四（失控） | [`singleFieldExponentialRaceEventuallyBreaches`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L662) | `0 < initStock`, `0 < growthDen < growthNum`, `0 < latency` | `¬ CanKeep (raceTriple cfg) (initRaceState cfg aligned regime)`（即使 `window := id`） |
| 边界四（单字段翻转） | [`singleFieldExponentialRaceBreaksCanKeep`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L677) | 无（仅翻转 `growthNum`: `1 → 2`） | `cfgCoop` 属 `CanKeep`、`cfgRace` 不属 `CanKeep`，且从 `initRaceState cfgRace false true` 出发的任意 2 步轨迹必破 `raceGuard`（形状 2） |

*关联既有模块（非本文件定义）：* [`Dao.Core.Kernel.Arithmetic`](../../../formal/Dao/Core/Kernel/Arithmetic.lean) · [`Unfolding`](../../../formal/Dao/Core/Kernel/Unfolding.lean) · [`Observation`](../../../formal/Dao/Core/Kernel/Observation.lean) · [`Fixpoint`](../../../formal/Dao/Core/Kernel/Fixpoint.lean) · [`Boundaries`](../../../formal/Dao/Core/Kernel/Boundaries.lean) · [`FiniteLog`](../../../formal/Dao/Core/Kernel/FiniteLog.lean) · [`OneOperator`](../../../formal/Dao/Core/Kernel/OneOperator.lean) · [`OpenCompositionalGenesis`](../../../formal/Dao/Learning/Discrete/OpenCompositionalGenesis.lean) · [`EndogenousSplittingBoundary`](../../../formal/Dao/Alignment/Theory/EndogenousSplittingBoundary.lean) · [`RaceExitComparison`](../../../formal/Dao/Alignment/Theory/RaceExitComparison.lean) · [`VoluntaryRelease`](../../../formal/Dao/Alignment/Theory/VoluntaryRelease.lean)。
