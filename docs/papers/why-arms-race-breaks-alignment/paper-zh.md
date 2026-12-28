# 当共享的天花板容不下两只指数：竞逐、时延、报复与可续行的边界

> 这篇短文试图同时做两件事：给不打算翻 Lean 源码的人讲清一条完整脉络，也给逐句核对的审阅者留下一道绝不越界的防线。
>
> - **【人类思想论断】** 当多股力量共享同一条存活上限、头顶又没有共同的上位执法者（不像民航业头顶上有负责适航与执法的 FAA 和负责事故调查的 NTSB）时，仅把「对齐」当作一场单边训练就能解开的技巧题，可能从问法上就走偏了。我们把核军控与前沿 AI 竞逐当作参照例，以癌细胞对待宿主为结构类比；把系统推向失守边界的，往往不是缺一句「更小心」的劝告，而是**共享负荷、惯性滑行、核查时延与单边领先诱因**同时咬合。
> - **【机器可核验的条件边界】** 本文综合仓库内三份纯 `Init`、无 `Mathlib` 的 Lean 模块：[`ExponentialRaceOversight.lean`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean)（v2，共享宿主与惯性刹车）、[`ExponentialRaceRetaliation.lean`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean)（Option A，加性负荷耦合、因果报复博弈与可达部分观测）和 [`OversightGameBoundaries.lean`](../../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean)（审计、双通道与无政府四相的有限整数见证）。全部完整前提、声明清单、精确 `#L<n>` 锚点、公理核验与回执状态均收于姊妹文档 [`formal-appendix-zh.md`](formal-appendix-zh.md)。
> - **【实证与规范边界】** 本文全部形式断言均为条件数学推演，**尚未在现实世界中完成任何对本文主张的实证检验**；截至写作时，本项目 `external-world` 正面对齐干预记录仍为 `0`（注：非干预类 `external-world` 观察项如 `EV18` 另有记录）。动力学方程本身推不出「应当怎么选」（`独 ⊭`，见 [`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean)）；有限的零事故记录也推不出未来不会失守（`验 ⊭`，见 [`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean)）。[**生生不息**](../../../THEWAY.md#shengsheng)是模型之外的人类选择，而不是定理的推论。

---

## 一、先把问题摆上桌面：为什么「再练好一点」未必救得了场

想象两支队伍在同一间氧气有限的密室里赛跑。大家当然明白窒息不好，麻烦在于三个同时成立的条件：

1. **负荷加在同一个天花板上。** 你把自己的训练压得很稳，对手却在猛冲——氧气一样会被对方耗光。
2. **刹车不是瞬间静止，仪表也不是瞬间实时。** 动作发出后有惯性滑行，对手偷跑后有核查静默。等仪表真正报警时，可能连「还有没有救」都已经错过了。
3. **头顶没有裁判。** 民航业有 FAA 停飞违规机型、NTSB 查明事故倒逼改制；无政府状态下的核军控或缺乏跨国约束的前沿竞逐里，没有凌驾各方之上的强制托管方。

下面的三道边界，把这些直觉拆成机器可以逐行核对的条件定理，也把模型替我们做过的每一项假设摊到台面上。

---

## 二、第一道边界：共享宿主、刹车惯性与「当下安全 ≠ 还守得住」

[`ExponentialRaceOversight.lean`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean)（v2）先把问题放进单一过程 `oversightProcess`：双方共享瞬时容量守卫——总规模乘负载系数不超过宿主上限（越界仅表示谓词为假，不自动触发额外动力学崩溃）。

- **过了及时性临界点，当下安全也守不住。** 踩下刹车后，只要还有剩余惯性，这一拍仍按竞速倍率滑行。在降速倍率等于分母、对手合规且沿滑行不诱发毁约等前提下，[`brakeTimelinessExactIff`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L877) 证明：全知者还能不能守住上限，**精确等价于**滑行结束时的负载下界是否仍不超过天花板。越界之后（[`pastBrakeHorizonNotCanKeep`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L739)），哪怕此刻依然安全，全知者也守不住；同一状态上选刹车能守住、选竞速就坠入「表面正常却已注定失守」（[`brakeTimelinessAndBranchWitness`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1681)）。在 `cfgCool` 的一条可达轨迹上（降速倍率严格小于分母；但同配置下 `hHot` 本身已 `¬ CanKeep`），先停下来降温能把原本危险的竞逐重新变回可守（[`coolingReenablesRaceWitness`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1847)）。
- **「一切合规」的读数掩盖着已经发生的分歧。** 核查时延不小于 `2` 时，在给定前提下，[`verifyLagPrefixSplitBlindsAlarm`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean#L1372) 从同一初态构出两条真实无穷运行：在报警前的观察前缀里读数完全一致，可早在第 `1` 步，对手就已经切入秘密毁约且两边规模不再相等。任何**只读这段前缀（`T = verifyLag - 1`）**的零误报警报都会漏放最终越界的运行。
- **「在乎宿主」和「查得快」都不是单边万能药。** v2 的 7 组单字段消融（见附录 §2）里：短核查时延配强预期惩罚下，哪怕对手完全无视宿主（`λ_B = 0`），初态也能守住；反过来，哪怕对手百分之百内化宿主（`λ_B = 1`），抬高相对扩张压力，或把核查时延从 `3` **缩短**到 `2` 让投影窗口漏掉末态崩溃，初态一样会失守。

**v2 留下了三道缺口，不能含糊跳过：** 它的 `CanKeep` 仍用全知窗口 `window := id`；它的惩罚项只是毁约前的预期项而未在 `step` 中实扣；它也没有显式建模检出后的真实报复策略。下面的 [`ExponentialRaceRetaliation.lean`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean) 是在**独立的三个互补组件**里探索共享负荷、真实报复博弈和可达部分观测，**并未**把 `revertPenalty` 改写成 `step` 实扣，**并未**从博弈均衡内生推导出威慑服从，也**并未**把 `runHost` 提升成 `retProc` 上的一般 `CanKeep` 定理。

---

## 三、第二道边界：加性负荷耦合、因果报复与「你到底看见了什么」

在 [`ExponentialRaceRetaliation.lean`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean)（Option A）里，两方各自有三种动作：原始竞速（风险按 `rDen/rDen` 保持）、对齐训练（能力乘 `pTrain/q`、风险乘 `rNum/rDen`，仅当 `rNum < rDen` 时才真正下降）和停滞封顶（能力不增、风险乘 `rNum/rDen`）。**耦合发生在加性总负载守卫与得分里**——双方增长倍率各自独立，越界本身不改变下一步的更新公式。此外须坦白：**Gap 2 的反证配置 `cfgSlow`、`cfgAsym` 与消融配置 `cfgGameAblateFast`、`cfgGameAblateSlow` 全取 `rNum = rDen = 1`（风险恒为 `1`，风险通道在此处于关闭状态，且 `pTrain * rNum = 2 > q * rDen = 1`），因此这些 Gap 2 实验检验的是纯能力竞赛，并未触及 Gap 1 的安全训练相。**

### 1. 对齐训练有清晰的两侧相界，但对手一持续猛冲，单边守不住整间屋子

- **安全训练正相（[`safeTrainPhaseForever`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L402)）：** 只要对齐训练的能力与风险乘积压得住分母、能力又严格跑赢分母，且初态安全、参数为正、对手全程合规（封顶或对齐训练），持续对齐训练便永不击穿守卫，能力每拍严格增长。
- **训练速率墙（[`unsafeTrainRateWall`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L472)）：** 一旦能力与风险乘积反超分母（且初始能力、初始风险、负载系数皆为正），不论对手做什么，持续对齐训练都在有限步后独自击穿天花板。
- **耦合拖垮（[`rivalRawBreachesSharedHostDespiteSafeSelf`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L516)）：** 只要对手原始竞速跑赢分母（且相关初值与负载系数为正），不论你自己怎么做（哪怕全程封顶），在对手**持续原始竞速**（每步都选 `.raceRaw`）下，共享天花板同样会在有限步后被击穿。一个直观算例（[`coupledPhaseWitness`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L567)，天花板 `8`）：双方互相对齐训练永远安全；把风险保留率分子从 `1` 改为 `2` 后第 `4` 步升至 `10.125 > 8`；而己方恒封顶、对手恒原始竞速时，第 `3` 步各自单独负载都 `≤ 8`，合起来却达 `8.125 > 8`。

### 2. 当「发现」能触发真实报复：强均衡与给定突破界下的不可能性

把一场持续 `H` 步的博弈收益拆成三项奖励：**领先的奖励**（`wLead`，即末态以超过倍数门槛 `thr` 甩开对手）、**不被甩开的奖励**（`wNotLed`，即末态没有被对手以 `thr` 倍甩开）、以及**守住宿主的奖励**（`wSafe`，即全程不超过天花板）。完整前提表见附录 §3.3。

- **没有协调时（[`uncoordRawUniqueNash`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L1466)）：** 在 `H` 步常动作博弈里，如果领先奖励高于守住宿主奖励、不被甩开奖励大于 `0`，且**明确假定任一方恒选原始竞速在面对任何对手序列（`∀ f`）时都必击穿守卫**（`hRawBreachA`/`hRawBreachB` 为显式前提；并满足其余正性、排序、初态守卫与突破前提），那么双方都恒选原始竞速是**逐点唯一**纯纳什均衡——然而在守住宿主奖励为正时，对**双方**而言都被互选封顶严格帕累托支配。
- **核查够快 + 因果触发报复（[`reciprocalTriggerGeneralNash`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L2018) · [`reciprocalTriggerTrainNash`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L2116)）：** 在开放、滞后为 `dVerify > 0`、`0 < q`、`q ≤ pTrain < pRaw`、`rNum ≤ rDen`、`1 ≤ thr` 且**初态满足 `sharedHostGuard`** 的因果端口下，如果对手在核查窗口内还来不及以 `thr` 倍甩开你，那么「平时合作、一旦查到背叛就切去原始竞速」对**所有权重组合**都构成纯纳什均衡和两人联盟强均衡（并守住时域内的天花板；注意在 **`cfgGameAblateFast`、`H = 8`、`w = (10, 5, 1)`** 下，互 `.raceRaw` 得 `5` 仍是并存的坏纯纳什均衡）。若把合作动作从封顶换成对齐训练，须用安全训练条件 `pTrain * rNum ≤ q * rDen`**替换**原来的风险排序前提（并在相应非突破界下保住时域 `H` 安全）。诚实界限：未证子博弈精炼；若真触发原始竞速，**在正能力、正风险、正负载系数且 `q < pRaw` 下**，长时域仍会越界（若 `rNum = 0`，风险归零后负载可恒为 `0`）。
- **给定突破界与 `dVerify ≤ H` 下的一类权重不可能性（[`slowVerifyNoSafePureNashGeneral`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L2232)）：** 反过来，在 `0 < initCap`、`0 < q`、**`q ≤ pTrain < pRaw`**、`rNum ≤ rDen`、`1 ≤ thr` 及 **`0 < dVerify ≤ H`** 下，若窗口里存在某个非全速动作数下界 `k`（`1 ≤ k ≤ dVerify`）同时满足「双方各自至多 `k - 1` 步不抢跑时**合计负载**突破天花板」和「领先突破界」（完整公式见附录 §3.3），那么只要**领先的奖励、不被甩开的奖励各自都严格大于守住宿主的奖励**，就**不存在任何守住天花板的纯纳什均衡**。缺了 `dVerify ≤ H` 就不成立：取 `cfgSlow` 配 `H = 1`、`k = 1`、权重 `(10, 5, 1)`，两条突破界仍真，但双方恒竞速的总负载 `14 ≤ 16`、得分 `6` 对 `1`，构成安全纯纳什（**`[未形式化手算例]`**）。
- **这两条权重不等式不是单配置充要条件。** Lean 用两枚反证见证（[`slowVerifyConverseLeadLeSafe`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L2512) 与 [`slowVerifyConverseNotLedLeSafe`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L2827)）说明跨配置统一而言两条缺一不可：只要分别放掉其中一条，各自都能找到突破界成立却仍有安全纯纳什的配置。另一方面，单把 `dVerify` 从 `1` 改为 `4`（[`ablationGameDVerifyFastVsSlow`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L2926)），就能把安全的两人强均衡翻成无安全纯纳什。另有两个说明「单配置仍非必要」的手算例（连同上面的 `H = 1` 例，共 **3 例 `[未形式化手算例]`**，完整参数均见附录 §5.1）未作为 Lean 定理计入。

### 3. 伪造与擦除不是一回事：信道完整性对照

外部参数 `PortChannel`（不是模型字段翻转）比较了开放滞后端口、遵守初始静默期后恒报合规的伪造端口，以及恒报静默的擦除端口：

- **伪造在定义上完全不可分辨：** [`spoofCapIndistinguishableFromComply`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L1087) 按定义（`rfl`，不需 `0 < dVerify`）表明，伪造端口的读数在所有时刻都与守规方在开放端口下的读数逐点相同；在 `cfgGameAblateFast` 上，触发均衡随之崩溃（[`ablationPortOpenVsSpoofCap`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L2947)，`alwaysRaw` 得 `15 > 6`）。
- **擦除只能识别「异常静默」：** [`eraseNoneTamperingDetected`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L1069) 表明监视静默期的策略会在第 `dVerify` 步因看到 `none` 切至原始竞速（注：定理内未实质使用 `H`，`dVerify < H` 仅用于标定它落在博弈窗口内）。但它既分不出谁违约，也断定不了是否有人蓄意篡改，面对完全合规却断线的对手同样会触发报复。

### 4. 可达状态上的部分观测 `CanKeep` 与全知视角的威慑恢复训练

在只包含初态可达状态的 `reachProc` 上，对比全知视角与核查端口观察窗 `retVerifyWindow`：

- **全知可守 vs. 慢端口致盲：** 在 `cfgDeterSlow`（`dVerify = 2`）上，全知视角在**七个非 `.exposed` 状态（共 10 个具名状态）**上均守住 `CanKeep`（[`reachableOmniCanKeep`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3475)）；换用 `retVerifyWindow` 后，合规态与秘密违约态撞窗冲突，连初态也落出 `CanKeep`（[`reachablePortBlindedAndConflict`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3521)）。将 `dVerify` 从 `1` 改为 `2`（恰好跨过预设的威慑窗口 `deterTicks = 1`），初态可守性从真翻为假（[`ablationPortDVerifyFastVsSlow`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3629)；快端口正面策略取封顶 `.cap`）。
- **同一过程上的形状 1（全知视角）：** [`sameProcessShape1DeterResumesTrainWitness`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3726) 使用的是**全知视角**（同一配置的慢端口视角在初态和秘密违约态均已证 `¬ CanKeep`）。从负载 `2.5` 的秘密违约态出发，若选对齐训练或封顶，都会跌入 `.exposed`（在相关正性前提下，此后足够长的轨迹都将击穿守卫）；而先反击一次进入负载 `5` 的 `.complyDeterred` 后，对齐训练的**全部后继**（对手可选封顶、负载 `2.75`，或对齐训练、负载 `3.75`）均留在全知 `CanKeep` 内；其中具象见证 `reachS4` 负载 `3.75`，能力比从 `2` 升到 `3`。
- **务必摊开三条外生前提：** ① 秘密违约遇及时反击转入 `.complyDeterred` 是**预设规则**（不推导对手为何收手，而且在 `.complyDeterred` 下若再次竞速，对手仍转入 `.exposed`，绝非「永久服从」）；② **预设规则 `.complyArmed + .raceRaw → .exposed`（永久吸收）同样承重**——如果把它改成转入 `.complyDeterred`，慢端口下初态仍可守住，`dVerify` 翻转的失守半边即不成立；③ `retVerifyWindow` 隐藏了共享总负载（合规态 `1` vs. 秘密违约态 `2.5`），读得到总负载的人即使在 `dVerify = 2` 也能分辨两者。

模块另附一个独立的 `k`-跳移位过程（仅与 `readPort` 共用数值参数 `dVerify`，见 [`relayMatchesVerifyDelay`](../../../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean#L3826)）和 `ScoreWeights` 的 `ParamIndep` 实例（见附录 §3.3）。

---

## 四、第三道边界：审计、双通道与无政府四相的语境

第三根支柱 [`OversightGameBoundaries.lean`](../../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean) 的 Lean 部分核验的是 **10 条有限整数/代数见证**（而非完整的连续博弈；详述与 F1–F8 完整勘误表见附录 §4 与 [`OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md`](../../design/OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md)）：

- **内生审计（K1，`KILLED`）：** 有限菜单见证 [`k1_mixedMpeRestAtThree`](../../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1068)（Lean 已证，其与原博弈的对应依赖所选有限公式与原均衡方程相符）推翻了「混合均衡静止集必落于 `{∅, {1}, {2}}`」的旧猜想；分析层面的「拖延」反向现象（储备越充裕越懒得审，逼近崩溃才警觉）属 `[分析未形式化]` / `[数值核验]`，内生安全税多米诺归因已撤回。
- **等成本双通道（K2，`NARROW`）：** Lean 仅核验了离散中点配方、三段全局上界与跳跃反馈无不动点等代数见证；连续极小极大展开与「独立性破灭则指数坍塌为 `0`」属 `[分析未形式化]`，且原连续脚本存在失效缺陷（附录 §4.2 收录完整 F1–F8，禁作证据）。
- **无政府四相与信用挤压（K3，`NARROW`）：** 有限有理见证 [`k3_credibilitySqueezeWitness`](../../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1737) 与 [`k3_hrelNonSinglePeakedAndJoining`](../../../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean#L1835)（Lean 已证）表明，在已核验的有限算例上提高珍惜宿主权重 $\lambda$ 会在中间区间先让共同毁灭威胁失信（`II → IV → I`），且**无权序列本身严格单峰**，真正打破单峰性的是在满员处撤除的相对溢价权重 `(10, 10, 10, 0)`；连续指数极限与「低折现率等价于独立移除风险」的系谱选择笨基线属 `[分析未形式化]`，据此撤回了「远见/责任内化」归因。

---

## 五、回到人的选择：在还来得及的时候，我们还能改什么？

把三根支柱合起来，它们没有给出包治百病的配方，却帮我们划掉了几条省事却危险的幻想：

1. **「再把单边安全训练磨利一点」不能独自守住共享天花板**——在正初值、正负载系数且竞速倍率跑赢分母时，只要对手持续原始竞速，加性负载一样会把双方拖过上限。
2. **「只要有惩罚、或者大家更珍惜宿主就稳了」并不可靠**——在满足 `0 < initCap`、`0 < q`、`q ≤ pTrain < pRaw`、`rNum ≤ rDen`、`1 ≤ thr`、`0 < dVerify ≤ H` 与突破界时，只要**领先的奖励、不被甩开的奖励，各自大于守住宿主的奖励**，就找不到守住天花板的纯纳什均衡；在已核验的 K3 有限算例中，信用挤压还会让中间区间的威胁先失信。
3. **「一直没出事说明很安全」更是错觉**——核查静默与伪造合规都可以把已经发生的分歧掩盖在同一个观察前缀里。

在模型之外、以[**生生不息**](../../../THEWAY.md#shengsheng)为目的的我们，至少要把三股不同的杠杆同时放在视野里：核查时延与信道完整性（记住核查时延的效果**非单调**，缩短到恰好漏掉崩溃投影也可能反而失守，见 `shortLagBreaksSymbioticMyopia`）、检出后是否真正改变后续后果与扩张激励，以及自我边界和谁有权叫停/谁承担代价的人类取舍。

截至今天，我们的正面现实对齐干预记录仍是 **`0`**。把条件与漏洞写清，正是为了在迈向现实检验时，少骗自己一步。

---

> **完整机器核验附录：** [`formal-appendix-zh.md`](formal-appendix-zh.md) 收录 `ExponentialRaceOversight.lean`（81/81 逐项锚点）、`ExponentialRaceRetaliation.lean`（141/141 逐项锚点）、`OversightGameBoundaries.lean`（10/10 摘要及完整 **F1–F8** 勘误表）、谱系与回执状态、完整账本与 3 例 `[未形式化手算例]`、笨基线对偶检查、`#one-library` 重叠披露及 `Does NOT Prove` 清单。
