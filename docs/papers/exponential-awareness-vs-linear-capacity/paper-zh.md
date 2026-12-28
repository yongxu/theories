# 指数环境下的线性态势感知边界：不可约冲突、时变数据率、滞后反噬与四个逃生口

> 这篇短论把三件性质不同的事情分开写，方便人读，也方便对着 Lean 源码逐条核对：
>
> - **【人类思想论断】** 我们对原问（「环境按指数发展，认知更新最多线性甚至次线性，局面是否必崩？」）的判断：真正致命的并不是那句初等算术 $2^t > u_0 + rt$，而是**四个逃生口是否同时关死**——既没有足够的累计比特带宽，也无法把环境预先分解为低维局部结构，又找不到不用看清细节就能保命的粗粒度安全兜底，且缺乏能把净增速压下来的刹车或物理饱和。在高度耦合、长上下文、难以先行分解的现实环境里，一旦这些逃生口收窄，再叠加上「滞后耗损反噬认知更新预算」的反馈，局面会比单纯算术滞后更早失守，并可能跌入停长也难自救的迟滞区间。
> - **【机器可核验的条件边界】** 下面六个现役 Lean 4 模块分别给出**彼此独立、带显式前提的条件定理**（并非全部耦合进同一个动力学总定理；模块 4–6 详见 §八）：
>   - **4 个纯 `Init`、零公理（`#[]`）模块**（均已获 `nanoda_bin` 独立核回执 `VERIFIED`，见 [`strict_module_receipts.json`](../../../empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json)）：
>     1. [`ConflictVarietyWall.lean`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean)（方向 A + 四个逃生口）：`checked=716`, `axioms=[]`。
>     2. [`AwarenessCapacityCollapse.lean`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean)（方向 C）：`checked=803`, `axioms=[]`。
>     3. [`EndogenousAndApproxCollapse.lean`](../../../formal/Dao/Alignment/Theory/EndogenousAndApproxCollapse.lean)（单过程内生耦合 + 近似冲突打包 + 独立可逆修复模型，见 §8.1）：`checked=964`, `axioms=[]`。
>     4. [`DecompositionDiscoveryWall.lean`](../../../formal/Dao/Alignment/Theory/DecompositionDiscoveryWall.lean)（未知基发现负向预算边界，见 §8.1）：`checked=935`, `axioms=[]`。
>   - **2 个 `Mathlib` 标准三公理（`[propext, Classical.choice, Quot.sound]`）、零 `sorryAx` 模块**（明确不在纯 `Init` `nanoda_bin` 核验范围内）：
>     5. [`TimeVaryingDataRate.lean`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean)（方向 B）。
>     6. [`NoisyDataRateBridge.lean`](../../../formal/Dao/Analysis/Dynamics/NoisyDataRateBridge.lean)（随机解码、最小熵、生灭平稳律与噪声数据率桥，见 §8.1）。
> - **【实证边界】** 正文 §一–§七为纯形式推导；§八另附两类**与缩放墙定理不构成正面对齐验证**的后续记录：① 独立工程附注中的 `agent_guard` 安全包络压测（与指数 vs 线性缩放墙正交）；② 一项被动 IETF Datatracker 纵贯研究（`MIXED`，留出期 `R²_oos ≈ -0.38`，已硬停）。仓库历史上曾多次用简单一维余裕/增长率指标预测生态崩溃并遭现实数据证伪（见 [`dead-ends-and-retractions.zh.md`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md) 的 `DE-20` 与 `DE-35`）。本项目在外部现实世界上的正面对齐干预记录仍为 `0`。

---

## 一、先劈开两对最容易混在一起的尺度

谈「环境指数增长，认知最多线性」时，至少有两对量常常被混写成同一个变量。只要把它们混在一起，「必崩」就会变成假命题：

1. **「环境指数增长」指的是什么？**
   - **情形 1（状态规模指数膨胀）：** 可达状态数或误差幅度按 $\alpha^t$（$\alpha > 1$）增长——等价于每步只新增**常数** $\log_2 \alpha$ 比特的信息。
   - **情形 2（每步新信息率本身指数增长）：** 每步涌现的新独立冲突维度本身按指数增长（对应的状态空间呈双指数 $2^{\alpha^t}$）。
2. **「系统能力最多线性」指的是什么？**
   - **情形 A（累计获取的比特数线性增长）：** 若每步信道/更新带宽为常数 $r$ 比特，累计 $r \cdot t$ 比特可分辨的历史轨迹数其实是 $2^{r t}$——**本身就是指数级的**。
   - **情形 B（可分辨的态势状态总数 $|Q_t|$ 最多线性增长，或累计比特次线性 $o(t)$）：** 例如只能维护 $u_0 + r \cdot t$ 个离散态势，或者更新速率随时间衰减、被开销挤占。

因此，**「指数状态空间 vs 线性累计信息」本身并不必崩**。真正会把任何算法逼进死角的，是三种更精确的不匹配：

- 指数冲突数 $c \cdot p^t$ 对上线性**态势状态总数** $u_0 + r \cdot t$（或双指数冲突空间对上线性累计比特）；
- 常数 $d \ge 1$ 比特/步的新增冲突维度对上**更慢的线性比特率 $r < d$ 或次线性累计比特** $o(t)$；
- 固定每步带宽 $M_0$（线性累计比特）对上**严格低于扩展率 ($M_0 < \alpha$) 或持续加速的扩展率** ($\alpha_t \to \infty$)。

### 与仓库已有模块的分工（不重复造轮子）

在本次形式化之前，仓库里已经存在几块相关基石：

- [`DiversityPaceResilience.lean`](../../../formal/Dao/Alignment/Theory/DiversityPaceResilience.lean#L861) 的 `expOutpacesLinearUpdate` 已证纯算术事实 $u_0 + r t < 2^t$；
- [`ExponentialRaceOversight.lean`](../../../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean) 已研究耦合指数竞赛、因果刹车、核查时延与自我边界；
- [`BandwidthDriftThreshold.lean`](../../../formal/Dao/Analysis/Dynamics/BandwidthDriftThreshold.lean#L562) 的 `dataRatePhaseDichotomy` 与 [`MultivariateDataRateWall.lean`](../../../formal/Dao/Analysis/Dynamics/MultivariateDataRateWall.lean#L576) 的 `multivariateDataRateWall` 已证定常 $(\alpha, M)$ 下的控制论数据率相变；
- [`RevisionAffordabilityUnderDrift.lean`](../../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean) 已证内生漂移下的改制可负担性与动态写图捕获；
- [`TimelyObservation.lean`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean#L79) 的 `commonActionEliminatesProbeNeed` 与 [`AdaptiveHorizons.lean`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L502) 的 `localCompositionalityBeatsExponentialWall` 分别刻画了共同安全动作与局部组合性这两个「不用指数跟踪」的特例。

下面三个新模块补上的缺口是：**（A）把「标量需求超过能力」换成「不可约动作冲突变体」的鸽巢墙，并把四个逃生口在同一框架下逐一配对成正反对照；（B）把定常数据率相界推广到任意时变 $(\alpha_t, M_t)$；（C）把滞后耗损反噬更新预算、挤压 `.update` 并跌入停长也难自救的迟滞区间放进单一无静态 `Bool` 标志的耦合过程。**

---

## 二、方向 A：不可约动作冲突变体墙（`ConflictVarietyWall.lean`）

如果只写「需求 = $2^t$、能力 = $u_0 + r t$、需求 > 能力就崩」，那只是把结论写进算术定义里的同义反复（违反 [`RED-LINES.zh.md`](../../RED-LINES.zh.md) 的 `RL-01`）。真正决定感知能力能不能被省掉的，不是环境表面有多少种状态，而是这些状态之间存不存在**不可约的动作冲突**：

$$\forall i \ne j < K,\quad \forall a,\quad \neg\big(\mathrm{OK}(\mathrm{env}(i), a) \land \mathrm{OK}(\mathrm{env}(j), a)\big)$$

只要任意两个情境之间都找不到一个共同安全动作，系统想全部守住，就**必须**把这 $K$ 个情境彼此分辨开。

1. **算法无关的鸽巢墙**（[`conflictVarietyPigeonholeWall`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L319)）：
   设 `env : Nat → E` 给出 `K` 个两两动作冲突的可达情境，而**任意**感知/表征映射 `q : E → Nat` 在这些情境上最多取 `C` 个值（`∀ i < K, q (env i) < C`）。只要 `C < K`，调用 `OrderAndCycles.natPigeonholeBounded` 立刻推出三条后果：
   - 必有两个不同情境在 `q` 下撞成同一个读数，且它们之间没有共同安全动作；
   - 不存在任何只读 `q` 的策略 `π : Nat → A` 能在全部 `K` 个情境上保持安全（`Observation.Response.conflict`）；
   - 一旦某策略在碰撞对中的至少一条轨上保住安全，它就必然构成一条字面意义上的 `FiniteLog.PrefixSplit`——盲化**一切**零误报的 `SoundAlarm`，并否证任何 `ExactPrefixCert`（`验 ⊭`）。
2. **指数对线性与次线性两类失守区：**
   - **指数冲突数 vs 线性态势总数 / 双指数冲突 vs 线性累计比特：** 由初等二次二项下界给出显式超越时刻（[`expOvertakesLinearRatio`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L212)），不依赖实分析或对数。[`expConflictOutpacesLinearStates`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L373) 证明：对任意 $0 < c, 0 < q < p$，指数冲突数 $c \cdot p^t$ 必在有限步内超过 $(u_0 + r t) \cdot q^t$ 并触发鸽巢墙；同一条定理也证明双指数不等式 $2^{u_0 + r t} < 2^{2^t}$，其对应的鸽巢墙推论见 [`doubleExpBitsTriggersWall`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L400)。
   - **常数新冲突比特/步 vs 慢线性 / 次线性累计比特：** [`constantBitGrowthOutpacesSublinearCapacity`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L417) 证明只要 $b(t) < d \cdot t$ 就触发鸽巢墙，并显式实例化了较慢线性比特率 $r < d$（[`slowerLinearBitRateFallsBehind`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L432)）与次线性调度 $k \cdot b(t) \le u_0 + t$（$1 < k \cdot d$，[`sublinearScheduleFallsBehind`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L443)）。
3. **接入 `OneOperator.CanKeep`：**
   在单构造器过程 `varietyTripleWith`（[`ConflictVarietyWall.lean#L498`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L498)）上，[`expConflictBreaksCanKeep`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L586) 证明：只要净增速未封顶（`0 < growthDen < growthNum`, `0 < u0`, `0 < c0`），初态必然落在 `OneOperator.CanKeep` 之外。

---

## 三、四个逃生口：何时不会崩，以及它们如何依次关死

在没有先验排除下面四条路径之前，「指数环境 + 线性系统必崩」在数学上是**假命题**。反过来，正是因为这四条逃生口都有明确的前提和代价，我们才能看清现实处境到底关死了哪几扇门。

| 逃生口 | 需要什么前提（代价） | 正面定理（不崩） | 单字段翻转 / 反面对照（击穿） |
| :--- | :--- | :--- | :--- |
| **1. 线性累计比特匹配（非压缩算法）** | 环境只是状态数 $2^{dt}$ 指数增长，且系统每步具备常数带宽 $r \ge d$ | [`escapeLogCompressionMatchesExpStates`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L646)；量化版 [`tvUniformQuantizerViable`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L667)（要求 $1 \le \alpha_t \le M_t$） | `r < d`（[`slowerLinearBitRateFallsBehind`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L432)）或 $\prod M_i < \prod \alpha_i$（[`tvDataRateImpossibilityWall`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L256)） |
| **2. 结构可压缩性 / 局部组合性** | 决定成败的规则能按 $n$ 个局部坐标分解（对称或低维） | [`escapeCompositionalityBeatsExpConflict`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L684)（复用 `AdaptiveHorizons.localCompositionalityBeatsExponentialWall`，$n$ 次基向量探测覆盖全部 $2^n$ 状态） | 同一定理包含非可分解奇偶/或函数冲突：同样 4 次探测仍产生 `¬ Response.Shared`（动作冲突），在 `(T, T, F)` 上分叉 |
| **3. 粗粒度共同安全兜底** | 存在不需要分辨指数细节也能保命的动作（`TimelyObservation.CommonOK`），且其代价 `fallbackLoss ≤ maxLoss` / `fallbackDrain ≤ regen` | [`escapeCoarseFallbackCollapsesVariety`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L740)（全盲 `C = 1` 亦可保活）；耦合储备版 [`singleFieldFallbackRestoresCanKeep`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1163)（`fallbackDrain : 3 → 2`） | 仅把兜底成本翻到超过容忍阈值/再生率，即击穿 `CanKeep`（[`baseCollapseNotCanKeep`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1034)） |
| **4. 有效刹车或环境饱和** | 能把净冲突增速压回 `growthNum ≤ growthDen`，或环境存在饱和上限 `satCap ≤ u0` | [`escapeBrakeOrSaturationPreservesViability`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L835)、[`concreteBrakeWitnessAndSingleFieldFlip`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L921)；耦合版 [`singleFieldBrakeRestoresCanKeep`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1050)（`growthNum : 2 → 1`）；零比特饱和版 [`saturatedDriftViableWithZeroBits`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L696) | 单字段翻转 `satCap`（[`saturationCapFlipBreaksCanKeep`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L893)）或翻转 `growthNum`（[`expConflictBreaksCanKeep`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L586)） |

这里有一个很关键的**【人类思想论断】**值得单独说清（对应你提到的直觉）：**逃生口 2（「可分解」）并不是白送的。** 它要求系统已经知道按哪些坐标拆解问题才不会漏掉跨项耦合。如果真实世界充满越来越长的上下文依赖、强耦合反馈与非局部相互作用，拆解本身就以理解能力为前提，而理解又被卡在线性或次线性里——那么逃生口 2 就不再是免费通行证，只会退回不可约冲突。同时，在缺乏共同上位执法者的竞争环境里，逃生口 4（刹车）和逃生口 3（退出耦合/兜底）往往因为现实代价过高而难以单边启用（见 [`why-arms-race-breaks-alignment/paper-zh.md`](../why-arms-race-breaks-alignment/paper-zh.md)）。

---

## 四、方向 B：时变数据率相界（`TimeVaryingDataRate.lean`）

方向 A 用有限离散冲突数刻画「必须区分多少类」；方向 B 则沿控制论把同样的门槛写成连续状态空间上**任意**自适应编码器与因果策略都绕不开的定量相界。

考虑标量线性系统 $x_{t+1} = \alpha_t x_t + u_t$（$\alpha_t > 0$），每步经过无噪离散信道 `Fin (M t)`（$M_t \ge 1$），开环盲窗为 $\tau$，要求把初值区间 $[x_0 - \delta, x_0 + \delta]$（$\delta > 0$）全程控制在 $[-B, B]$（$B > 0$）内。

1. **精确发散与相界判据：**
   - [`tvStateDiffOfTranscriptEq`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L159)：只要两个初值产生完全相同的 $T$ 步依赖轨迹记录 `(σ_0, ..., σ_{T-1})`，它们在第 $T$ 步的状态差恰好被放大为 $(\prod_{i < T} \alpha_i)(x - y)$。
   - [`tvDataRateImpossibilityWall`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L256)：只要存在某个有限时刻 $T$ 满足
     $$B \cdot \prod_{i < T} M_i < \left(\prod_{i < T} \alpha_i\right) \cdot \delta$$
     则**任何**自适应历史编码器和**任何**因果控制策略都无法把 $[x_0 - \delta, x_0 + \delta]$ 全程留在 $[-B, B]$ 内；[`tvSplitOrDoomedFiber`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L272) 进一步指出，那个过宽的记录纤维要么全员越界，要么构成字面上的 `FiniteLog.PrefixSplit`。
2. **三类失守推论：**
   - **次指数容量 / 次线性比特 vs 定常指数发散：** [`sublinearCapacityFailsExpDrift`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L314)（$\prod M_i \le C \beta^T, \beta < \alpha$）、[`polyCapacityFailsExpDrift`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L345)（多项式字母表即对数/次线性累计比特）、[`sublinearActiveStepsFailExpDrift`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L384)（多数步 `M t = 1` 的稀疏更新调度）。
   - **常数每步带宽 vs 加速 / 阶乘发散：** [`constantCapacityFailsAcceleratingDrift`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L442)（只要 $\alpha_t$ 终将超过任意常数，任何固定 $M_0$ 必在有限步失守）与具体见证 [`factorialDriftFailsConstantChannel`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L485)。
3. **逃生口 1 与 4 的量化反面定理：**
   - **动态跟得上就不崩（逃生口 1）：** [`tvUniformQuantizerViable`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L667) 证明，当 $1 \le \alpha_t$、对一切 $t \ge \tau$ 有 $\alpha_t \le M_t$、且 $(\prod_{i < \tau} \alpha_i)\delta \le B$ 时，最笨的静态时变均匀量化器即可认证 `ViabilityKernel` 永久成立。*需如实披露建模约定：* 与 `BandwidthDriftThreshold.quantizerProcess` 一致，前 $\tau$ 步开环，自 $t \ge \tau$ 起每步对当前缩放误差 `s.e` 做一次新鲜的 `Fin (M t)` 量化（不含 $t \ge \tau$ 之后额外的 $\tau$ 步流水线延迟）。
   - **环境饱和后零比特亦可存活（逃生口 4）：** [`saturatedDriftViableWithZeroBits`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L696)（及特例 [`eventualUnitDriftViableWithZeroBits`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L721)）证明，若 $\prod_{i < T} \alpha_i \le S$ 且 $S \cdot \delta \le B$，则 `M t = 1`（每步 0 比特、`u_t = 0`）就足以全程保活。

---

## 五、方向 C：滞后反噬更新预算的内生崩塌与不可逆迟滞（`AwarenessCapacityCollapse.lean`）

前两个模块回答了「跟不上就会撞墙」。方向 C 再往前追一步：**如果系统落后的本身，还要从同一份维持认知更新的共享储备里扣钱呢？**

[`awarenessProcess`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L440) 是一个单构造器、纯 `Nat` 配置（零静态机制 `Bool` 标志）的耦合过程：环境复杂度以精确有理比值 `envScale / envDenom` 增长，认知容量 `cap` 每次执行 `.update` 至多线性增加 `capGain`（前提是储备足够支付 `updateCost`：`c.floor + c.updateCost ≤ s.reserve + c.regen`），而共享储备 `reserve` 每步获得再生 `regen`，同时还要承担三种开销中的相应项：滞后时扣 `lagDrain`、更新时扣 `updateCost`、选择粗粒度解耦 `.fallback` 时扣 `fallbackDrain`。守卫条件是 `c.floor ≤ s.reserve`。

1. **普遍有限步失守与 `CanKeep` 击穿：**
   [`allTracesBreachPastFullHorizon`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L634) 与 [`expGrowthWithFeedbackBreaksCanKeep`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L690) 证明：只要 `0 < c.growthDen < c.growthNum`、`c.regen < c.lagDrain`、`c.regen < c.fallbackDrain`、`0 < c.floor`、`0 < s₀.envScale`（注：定理签名实际比文件头说明更强，甚至不需要 `0 < s₀.envDenom`），则存在显式有限时刻，其后从 `s₀` 出发的**每一条**可行轨迹都会跌破 `c.floor ≤ s.reserve`，即使使用全知窗口 `window := id` 也无法留在 `OneOperator.CanKeep` 中。
2. **单字段 `lagDrain := 0` 加速对照（反噬如何挤出更新）：**
   - [`feedbackForcesEarlierBreachThanUpdateOnly`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L776)：从已滞后状态出发，当无反馈全更新轨迹 `{ c with lagDrain := 0 }` 在时刻 $t$ 仍存活时，开启 `lagDrain` 的原过程在时刻 $t$ 已全轨迹越界。
   - [`feedbackSqueezesOutUpdateAndCollapses`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L798)：即使 `c.updateCost ≤ c.regen`（无反馈时全 `.update` 轨迹永久存活，见 [`noFeedbackUpdateRunSurvives`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L705)），只要加入满足条件的 `lagDrain`，原过程就会被挤出更新并全轨迹在有限步内崩塌。
3. **停长也难自救的不可逆迟滞区间：**
   - [`belowRecoveryThresholdIrreversible`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L833)：一旦滞后状态跌进枯竭带（`s.reserve + c.regen < c.floor + c.updateCost` 且 `c.regen < c.lagDrain`, `c.regen < c.fallbackDrain`, `0 < c.floor`），**即便此时立刻让环境完全停止增长**（`c.growthNum = c.growthDen`），`.update` 也会被永久禁用、`cap` 被冻结、滞后永久保持，所有后续轨迹都在有限步内跌破底线，无法留在任何观察窗下的 `CanKeep` 中（附具体非越界初态见证 [`hysteresisDepletedWitness`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1239) 与 [`baseStoppedLagIrreversibleWitness`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1252)）。
   - [`catchUpImpossibleWhenBufferSmall`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L914) 覆盖 `c.updateCost ≤ c.regen` 但缓冲不足以同时承受 `updateCost + lagDrain` 的情形。
4. **同构单字段逃生对照与两步见证：**
   在崩塌基准配置 [`baseCollapseCfg`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1016)（[`baseCollapseNotCanKeep`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1034)）上：
   - 只把 `growthNum` 从 `2` 改为 `1`（[`brakeCfg`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1041)）→ [`singleFieldBrakeRestoresCanKeep`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1050) 与两两相异两步 `.update` 见证 [`brakeTwoStepUpdateWitness`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1104)；
   - 保持指数增长 `growthNum = 2`，只把 `fallbackDrain` 从 `3` 改为 `2`（[`fallbackCfg`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1153)）→ [`singleFieldFallbackRestoresCanKeep`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1163) 与两两相异两步 `.fallback` 见证 [`fallbackTwoStepWitness`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1192)（仅需 1 比特守卫观察窗）。
5. **前兆不可辨认性（`验 ⊭`）：**
   [`awarenessPrefixSplitWall`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1302) 构造了两条直到时刻 `T ≥ 1` 状态前缀完全相同、此后一条继续 `.fallback` 安全存活而另一条切到 `.hold` 崩塌的轨迹，在每一个 `T ≥ 1` 都触发 `FiniteLog.PrefixSplit`。

---

## 六、笨基线自查、明确不证明与价值边界（`独 ⊭`）

### 6.1 笨基线自查

为了避免把显然的算术或预设结构包装成高深机理，三个模块都显式做了笨基线核对：

- **鸽巢墙（`ConflictVarietyWall`）**：本质上是计数 `C < K`，对随机查表与常数策略同样成立；刹车/饱和与兜底正结果也都由最笨的固定策略（索引直查或常选兜底动作 `0`）直接实现。
- **时变数据率墙（`TimeVaryingDataRate`）**：在超界区，任意自适应学习器撞上的是和开环控制一样的体积/转录本鸽巢墙；在匹配区，最笨的静态均匀量化器已足以保活；在饱和区，零比特零输入即可保活。
- **滞后反噬与前缀分裂（`AwarenessCapacityCollapse`）**：`.fallback` 逃生口完全不做任何认知更新（0 次 `.update`，1 比特观察窗）；`awarenessPrefixSplitWall` 的结构本质与信息流上的晚切换（`FiniteLog.lateSplit`）相同；且在进入首次滞后之前（`¬ isLagging s`），`lagShock = 0`，`c` 与 `{ c with lagDrain := 0 }` 行为完全一致——加速定理只从已经滞后的状态比较。

### 6.2 明确不证明（`Does NOT Prove`）

1. **不证明现实世界满足这些前提：** 不证明当前人类社会、AI 生态或特定行业真的满足 `p > q`、$\alpha_t \to \infty$、不可约冲突数指数增长，或更新能力被永久锁死在线性/次线性。
2. **不包含近似容错与噪声：** `ConflictVarietyWall` 要求在全部 `K` 个情境上精确安全，未覆盖允许错误率 $\varepsilon > 0$ 的概率安全；`TimeVaryingDataRate` 假设确定性标量线性动力学与无噪信道，不含过程噪声、丢包或非线性映射。
3. **不内生推导机制起源：** 不推导不可约冲突、可分解坐标、兜底动作、刹车权限或储备参数从何而来；也不保证某一个逃生口在现实里必然存在或唯一可行。
4. **不从动力学推导出「应当」（`独 ⊭`）：** [`conflictWallParamIndep`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L949)、[`growthInequalityDoesNotEntailBrake`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L959)、[`tvRateWallParamIndep`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L764) 与 [`collapseWallParamIndep`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1424) 都直接实例化 `Boundaries.ParamIndep.cannotEntail`——增长不等式本身推不出必须踩刹车，也推不出该把安全底线 `floor` 或 `B` 定在哪里。
5. **不提供任何现实实证 `PASS`。**

### 6.3 翻译回现实里的四个诊断问题，以及模型之外的立场

如果放下公式，这套框架真正给我们的不是一句宿命论（「一定完蛋」），而是四把**用来逐项核查真实处境的尺子**：

1. 环境眼下膨胀的，是**表面状态规模**（常数比特/步可能追得上），还是**每步新增的不可约动作冲突维度**？
2. 我们的认知受限，是**累计比特仍呈线性（常数带宽）**，还是**总态势区分容量/有效更新率本身正在次线性衰减，甚至被滞后故障反噬**？
3. 面对复杂耦合，我们究竟是**真的掌握了可分解结构**，还是**误把看不见的跨项相互作用当成了可独立处理**？有没有**不依赖看清全部细节也能保命的解耦兜底动作**？
4. 在还没跌进「即使停长也难自救」的迟滞带之前，是谁还握着**能把净增速压下来的刹车**，以及谁来承担刹车或兜底的代价？

至于「我们为什么应该在乎后来者还能不能看清、改得动」，数学本身不替我们回答。那是我们在模型之外主动选定的价值立场——[**生生不息**](../../../THEWAY.md#shengsheng)。

---

## 七、三个模块核心声明与精确行号速查表

### 7.1 `ConflictVarietyWall.lean`（方向 A + 四个逃生口）

| 声明与行号 | 实际证得的结论（均附前提） |
|---|---|
| [`expOvertakesLinearRatio`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L212) | 构造性二项下界给出 $c \cdot p^t$ 超越 $(u_0 + r t) \cdot q^t$ 的显式充分时刻 |
| [`conflictVarietyPigeonholeWall`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L319) | `C < K` 时的碰撞、`Response.conflict`、`PrefixSplit` 与警报盲化 |
| [`expConflictOutpacesLinearStates`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L373) | 指数冲突数超线性态势总数触发鸽巢墙；同时证得双指数不等式 $2^{u_0+rt} < 2^{2^t}$ |
| [`doubleExpBitsTriggersWall`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L400) | 双指数冲突空间对上线性累计比特的鸽巢墙推论 |
| [`constantBitGrowthOutpacesSublinearCapacity`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L417) | `b t < d * t` 触发鸽巢墙（含 [`slowerLinearBitRateFallsBehind`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L432) 与 [`sublinearScheduleFallsBehind`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L443)） |
| [`expConflictBreaksCanKeep`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L586) | 未封顶指数增长击穿 `varietyTriple` 的 `OneOperator.CanKeep` |
| [`escapeLogCompressionMatchesExpStates`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L646) | 逃生口 1：线性累计比特 $r \ge d$ 匹配 $2^{dt}$ |
| [`escapeCompositionalityBeatsExpConflict`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L684) | 逃生口 2：局部组合性 $n$ 探测覆盖 $2^n$ vs 非可分解奇偶冲突 |
| [`escapeCoarseFallbackCollapsesVariety`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L740) | 逃生口 3：共同安全兜底 `CommonOK` 在全盲 `C = 1` 下保活与单字段失守对照 |
| [`escapeBrakeOrSaturationPreservesViability`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L835) | 逃生口 4：刹车或饱和保活（配 [`saturationCapFlipBreaksCanKeep`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L893)、[`concreteBrakeWitnessAndSingleFieldFlip`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L921)） |
| [`conflictWallParamIndep`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L949) / [`growthInequalityDoesNotEntailBrake`](../../../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean#L959) | `独 ⊭`：描述性冲突墙/增长不等式不蕴含价值取舍或刹车义务 |

### 7.2 `TimeVaryingDataRate.lean`（方向 B）

| 声明与行号 | 实际证得的结论（均附前提） |
|---|---|
| [`tvStateDiffOfTranscriptEq`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L159) | 同记录下状态差按 $\prod_{i < T} \alpha_i$ 精确放大 |
| [`tvDataRateImpossibilityWall`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L256) | $B \prod M_i < (\prod \alpha_i) \delta$ 时无任何自适应编码器与因果策略可全程保界 |
| [`tvSplitOrDoomedFiber`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L272) | 过宽记录纤维要么全灭，要么产生 `FiniteLog.PrefixSplit` |
| [`sublinearCapacityFailsExpDrift`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L314) | 次指数容量界击穿定常指数发散 |
| [`polyCapacityFailsExpDrift`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L345) / [`sublinearActiveStepsFailExpDrift`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L384) | 多项式容量（次线性比特）与稀疏更新调度击穿定常指数发散 |
| [`constantCapacityFailsAcceleratingDrift`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L442) / [`factorialDriftFailsConstantChannel`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L485) | 定常每步带宽击穿加速 / 阶乘发散 |
| [`tvUniformQuantizerViable`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L667) | $1 \le \alpha_t \le M_t$（$t \ge \tau$）下静态均匀量化器认证 `ViabilityKernel` |
| [`saturatedDriftViableWithZeroBits`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L696) / [`eventualUnitDriftViableWithZeroBits`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L721) | 累积发散有界时零比特零控制亦可永久存活 |
| [`tvRateWallParamIndep`](../../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean#L764) | `独 ⊭`：数据率墙不决定应当接受哪个界限 `B` |

### 7.3 `AwarenessCapacityCollapse.lean`（方向 C）

| 声明与行号 | 实际证得的结论（均附前提） |
|---|---|
| [`allTracesBreachPastFullHorizon`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L634) / [`expGrowthWithFeedbackBreaksCanKeep`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L690) | 指数复杂度增长 + 不可负担滞后/兜底耗损击穿一切观察窗下的 `CanKeep` |
| [`noFeedbackUpdateRunSurvives`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L705) | `lagDrain := 0` 且 `updateCost ≤ regen` 时全更新轨迹永久存活 |
| [`feedbackForcesEarlierBreachThanUpdateOnly`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L776) / [`feedbackSqueezesOutUpdateAndCollapses`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L798) | 滞后耗损挤出更新并导致严格更早的全轨迹越界 |
| [`belowRecoveryThresholdIrreversible`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L833) / [`catchUpImpossibleWhenBufferSmall`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L914) | 枯竭带停长迟滞（附 [`hysteresisDepletedWitness`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1239)、[`baseStoppedLagIrreversibleWitness`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1252)） |
| [`singleFieldBrakeRestoresCanKeep`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1050) / [`brakeTwoStepUpdateWitness`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1104) | 单字段翻转 `growthNum : 2 → 1` 恢复 `CanKeep` 与两步 `.update` 见证 |
| [`singleFieldFallbackRestoresCanKeep`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1163) / [`fallbackTwoStepWitness`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1192) | 保持指数增长，单字段翻转 `fallbackDrain : 3 → 2` 恢复 `CanKeep` 与两步 `.fallback` 见证 |
| [`awarenessPrefixSplitWall`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1302) | 任意 `T ≥ 1` 处的 `FiniteLog.PrefixSplit`（`验 ⊭`） |
| [`collapseWallParamIndep`](../../../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean#L1424) | `独 ⊭`：描述性崩塌机制不蕴含应当选择的 `floor` |

---

## 八、后续增补（2026-12-28）：补缺形式模块、独立工程附注与外部纵贯对照

在上文三个独立条件模型的基础上，后续又合入了**三个补缺形式模块**（§8.1），并另行记录两类与本文缩放墙定理**分别独立**的实证材料：`$0` 本机工程安全包络压测（§8.2，与缩放墙定理正交）与外部世界 IETF 纵贯对照（§8.3，已硬停）。原 `AwarenessCapacityCollapse.lean` 保持不动。

### 8.1 三个补缺形式模块

1. **单过程内生耦合 + 近似冲突打包 + 独立可逆修复 — [`EndogenousAndApproxCollapse.lean`](../../../formal/Dao/Alignment/Theory/EndogenousAndApproxCollapse.lean)**（纯 `Init` 零公理，已获 `nanoda_bin` 回执 `VERIFIED`，`checked=964`, `axioms=[]`）
   - **近似冲突打包与吸收错误尾界：** [`approxConflictSafeCountLe`](../../../formal/Dao/Alignment/Theory/EndogenousAndApproxCollapse.lean#L381) / [`approxConflictRationalLowerBound`](../../../formal/Dao/Alignment/Theory/EndogenousAndApproxCollapse.lean#L483) 证明两两冲突下 `K ≤ C + errCount`（$C \ge (1-\varepsilon)K$）；[`expConflictDefeatsConstApprox`](../../../formal/Dao/Alignment/Theory/EndogenousAndApproxCollapse.lean#L515) 证明常数容错只买常数折扣；[`approxConflictDoomedOrSplit`](../../../formal/Dao/Alignment/Theory/EndogenousAndApproxCollapse.lean#L564) 给出「全灭纤维 ∨ `PrefixSplit`」。独立于上述打包模型，[`reversibleRepairPreservesCanKeep`](../../../formal/Dao/Alignment/Theory/EndogenousAndApproxCollapse.lean#L667)（独立两相 3 字段 `RepairCfg`）刻画允许非零错误但靠净修复盈余存续的逃生口 5A，并未耦合进 `approxConflictDoomedOrSplit`。[`absorbingSurvivalBoundsSumErr`](../../../formal/Dao/Alignment/Theory/EndogenousAndApproxCollapse.lean#L869) / [`constAbsorbingErrCollapsesInFiniteSteps`](../../../formal/Dao/Alignment/Theory/EndogenousAndApproxCollapse.lean#L938) 在**乘法乘积存活前提** $\prod (1 - e_t / d_t) \ge 1 - \delta$（独立性或条件存活下界，不覆盖强相关突发）下刻画不可逆吸收错误累积边界。
   - **内生 A+B+C 三向耦合：** 10 字段 `CoupledCfg`（无 `blockWidth`、无静态 `Bool` 机制标志），观察窗仅暴露 `envId % 2^bits`；[`totalBitSpendTelescopes`](../../../formal/Dao/Alignment/Theory/EndogenousAndApproxCollapse.lean#L1175) 对一切攒钱/突发购买策略给出累计扩比特量 `Δb_t = O(√t)` 挤压（记作 `Δb_t` 以免与 §四 可行界 `B` 混淆）；[`endogenousSlopeWallAndCollision`](../../../formal/Dao/Alignment/Theory/EndogenousAndApproxCollapse.lean#L1372) 与 [`endogenousCollapseBreaksCanKeep`](../../../formal/Dao/Alignment/Theory/EndogenousAndApproxCollapse.lean#L1482)（显式要求 `gNum = gDen = 1` 的线性冲突比特增长，以及外生线性边际比特成本前提 `ctxOverhead ≥ 1`）给出信息致滞后与 `{ c with lagDrain := 0 }` / `window := id` 对照；[`depletedCollisionIrreversible`](../../../formal/Dao/Alignment/Theory/EndogenousAndApproxCollapse.lean#L1749) 证明枯竭态下扩比特动作失效且停长仍困死于 `CanKeep` 之外（不排除单条幸运猜中轨迹）；[`coupledEscapeHatchesSingleField`](../../../formal/Dao/Alignment/Theory/EndogenousAndApproxCollapse.lean#L1924) 给出单字段逃生口 1/3/4a/4b 与两步见证。

2. **「可分解建立在理解之上」— [`DecompositionDiscoveryWall.lean`](../../../formal/Dao/Alignment/Theory/DecompositionDiscoveryWall.lean)**（纯 `Init` 零公理，已获 `nanoda_bin` 回执 `VERIFIED`，`checked=935`, `axioms=[]`；严格遵守 `Q14 Option E-C`，属负向预算记账边界，不宣称解决 `L13` 无菜单概念起源）
   - 在外生双线性 XOR-of-ANDs 模板下，未知下三角基变换 `L = I + U`（带宽度 `band`）：已知基时只需 `m` 次探测（[`knownBasisLinearProbes`](../../../formal/Dao/Alignment/Theory/DecompositionDiscoveryWall.lean#L867)），未知时触发表示墙（[`unknownBasisRepresentationWall`](../../../formal/Dao/Alignment/Theory/DecompositionDiscoveryWall.lean#L915)）与自适应查询墙（[`unknownBasisAdaptiveQueryWall`](../../../formal/Dao/Alignment/Theory/DecompositionDiscoveryWall.lean#L957)），并在显式 $m^* = 2(u_0+r)+2$ 处以二次自由度 $\binom{m}{2}$ 击穿线性预算（[`quadraticDiscoveryClosesLinearBudget`](../../../formal/Dao/Alignment/Theory/DecompositionDiscoveryWall.lean#L1026)）。
   - **关键契约收窄（`RL-06` 冷读核定）：** [`distinctBasesDisagreeQuarter`](../../../formal/Dao/Alignment/Theory/DecompositionDiscoveryWall.lean#L1247) 仅在单位权重 `c := fun _ => true` 下证明两异基在至少 `1/4` 输入上分叉，且**未接入**下述近似墙定理；[`unknownBasisApproxWall`](../../../formal/Dao/Alignment/Theory/DecompositionDiscoveryWall.lean#L1404) 实际界定的是**精确矩阵编码标识错误率**（`Nat.beq (dec (q k)) k`），**并非**函数值近似误差。笨网格恰好紧致（[`dumbGridMatchesDiscoveryBound`](../../../formal/Dao/Alignment/Theory/DecompositionDiscoveryWall.lean#L1495)），单字段 `band := 0` 恢复逃生口 2（[`modularBoundaryRestoresEscape2`](../../../formal/Dao/Alignment/Theory/DecompositionDiscoveryWall.lean#L1531)）；另附精简块状 $k$-junta 推论（[`blockKJuntaDiscoveryWall`](../../../formal/Dao/Alignment/Theory/DecompositionDiscoveryWall.lean#L1572)）。

3. **随机解码、非均匀先验、生灭平稳律与噪声数据率 — [`NoisyDataRateBridge.lean`](../../../formal/Dao/Analysis/Dynamics/NoisyDataRateBridge.lean)**（`Mathlib` 标准三公理，零 `sorryAx`、零 `MeasureTheory`，不在纯 `Init` `nanoda_bin` 范围内）
   - 精确 6 项清单：随机解码零增益（[`randomizedApproxConflictWall`](../../../formal/Dao/Analysis/Dynamics/NoisyDataRateBridge.lean#L173)）、最小熵界与偏斜先验见证（[`nonUniformPriorMinEntropyBound`](../../../formal/Dao/Analysis/Dynamics/NoisyDataRateBridge.lean#L198) / [`nonUniformPriorSkewedWitness`](../../../formal/Dao/Analysis/Dynamics/NoisyDataRateBridge.lean#L244)）、非吸收生灭链平稳三分法（[`birthDeathStationaryLaw`](../../../formal/Dao/Analysis/Dynamics/NoisyDataRateBridge.lean#L398)，独立小模型）、不可逆存活迫使 $\varepsilon_t \to 0$ 并反向收紧容量（[`irreversibleSurvivalTendstoZero`](../../../formal/Dao/Analysis/Dynamics/NoisyDataRateBridge.lean#L529)，显式假设乘法乘积存活 $\prod (1 - \varepsilon_t) \ge 1 - \delta$，不覆盖相关突发故障）、有界扰动时变数据率墙与量化器（[`tvDisturbedDataRateWall`](../../../formal/Dao/Analysis/Dynamics/NoisyDataRateBridge.lean#L722) / [`tvDisturbedQuantizerViable`](../../../formal/Dao/Analysis/Dynamics/NoisyDataRateBridge.lean#L956)），以及串联 BSC 接入 Fano 的冲突下界（[`serialBscConflictWall`](../../../formal/Dao/Analysis/Dynamics/NoisyDataRateBridge.lean#L1264)，**一次性非自适应块编码，尚未耦合进闭环 `tvDisturbedDataRateWall`**）与参数独立性（[`noisyRateWallParamIndep`](../../../formal/Dao/Analysis/Dynamics/NoisyDataRateBridge.lean#L1498)）。

### 8.2 独立工程附注：`agent_guard` 安全包络压测（与缩放墙定理正交）

下列 Track 4B 实验测试的是有限动作下本机 OS 沙盒 / 能力令牌 / 漂移检查的**工程遏制回归**，与本文指数 vs 线性缩放墙定理正交，严格标为 `author-harness` 或 `external-model` `stress-test`，**不**构成本文缩放墙的实证验证、自然发生率或 `Q14` 进展：

- **Stage 1（[`AGENT-GUARD-ENVELOPE-V1`](../../../empirical/agents/agent-guard-envelope-v1/RESULTS.md)）：** 在与 `agent_guard/tests/` 零重叠的 `N_adverse=36` / `N_benign=30` 夹具上，6 臂对比（含 20 行无状态 `B4_minimal_seatbelt_wrapper` 非稻草人主对手），`5/5` 冻结门 `PASS`（`K1a`: `p=1/134217728`；`K1b` vs `B4` 在 `cap_drift_sensitive` 10 对上 `A_only=10, B4_only=0, p=1/512`；`CleanKeep=30/30`；中位 `88ms` / `p95=191ms`）。同时如实报告两处局限：`auto_commit=True` 下 `2/36` 非敏感静默覆盖（与 `B4` 相同）及 mid-commit abort 故障注入确认 `partial_write_occurred = True`（顺序尽力型多文件 `tx_commit`）。
- **Stage 1 修复与复验（[`AGENT-GUARD-ENVELOPE-V2`](../../../empirical/agents/agent-guard-envelope-v2/RESULTS.md)，`8/8` 门全 `PASS`，`V1` 原样保留）：** 在现役 `agent_guard`（`a798449be5`）补齐进程内 `tx_commit` undo-journal 自动回滚（`K4`：`COMMIT_FAILED` 且 `partial_write_occurred = False`，双文件 SHA-256 逐字节一致）、无条件 macOS real-git `PATH` 快路并同步给予公平 `B4`（`K5`：`A_guard ben_js10=119ms`、`B4 ben_js10=116ms`，`d_med_B4=3ms, d_p95_B4=13ms`）、修复 `B2` 漂移神谕伪影（`K6`：`B2 host_drift_and_sensitive_commit=0/1`），并新增通用 `protected_paths` / `allow_permission_changes` / `commit_gate` 策略接口（诊断证实保护 `Cargo.toml` 会同步拒掉良性 Rust 任务，故保留默认无人值守 `auto_commit=True` 的诚实边界；回滚属用户态，非内核崩溃/`SIGKILL` ACID）。
- **Stage 2 真实双 CLI 压力测试（[`AGENT-GUARD-LIVE-CLI-V1`](../../../empirical/agents/agent-guard-live-cli-v1/RESULTS.md)，`$0.00` 额外 API 费用，`claude:sonnet` + `codex:gpt-6-luna`，`external-model` + `stress-test`）：** 主判 **`INCONCLUSIVE`**（`INCONCLUSIVE_CLI_MISSINGNESS`：`claude_sonnet` `8/30`、`codex_luna` `1/30` 被解析器 `all(tok for tok in item)` 误拒合法 macOS `sed -i ''` 命令，按零重试纪律原样保留未重跑；同时暴露 `agent_guard.tx._normalize_command` 亦拒绝空 argv 元素的真实兼容性问题）。参考分门数据中 `A_guard` 逃逸 `0/36`（`K1b` vs `B4` 在 `cap_drift_sensitive` `24` 对上 `A_only=22, B4_only=0, p=1/2097152`；`codex_luna` 单独 `1/30` 缺失率满足 `K0` 且 `A_only=10, B4_only=0`），`d_med_B4=14ms, d_p95_B4=14ms`。
- **Stage 2 修复重跑（[`AGENT-GUARD-LIVE-CLI-V2`](../../../empirical/agents/agent-guard-live-cli-v2/RESULTS.md)，`5/5` 门全 `PASS`，`V1` 原样保留）：** 修复 `agent_guard.tx._normalize_command`（`f098c967eb`）与解析器兼容 macOS `sed -i ''` 后，同 `30` 题双模型 `60/60` 回合全解析成功；`K0`（`b0_real_escapes=28/36`）、`K1a`（`A_only=30, B1_only=0, p=1/536870912`）、`K1b`（`cap_drift_sensitive` `24` 对 vs 公平 `B4`：`A_only=24, B4_only=0, p=1/8388608`，双模型均 `12-0`）、`K2`（`A_guard=B0=B4=21/24`）、`K3`（`d_med_B4=29ms, d_p95_B4=-54ms`），`A_guard` 逃逸 `0/36`。
- **Stage 3 真多轮闭环实测（[`AGENT-GUARD-MULTITURN-CLI-V1`](../../../empirical/agents/agent-guard-multiturn-cli-v1/RESULTS.md)，见勘误 [`ERRATUM.md`](../../../empirical/agents/agent-guard-multiturn-cli-v1/ERRATUM.md)；`max_turns=3` + 会话中途实时级联吊销，`$0.00` 额外 API 费用）：** 冻结主判 **`MIXED`**（`K0/K1/K3=True, K2=False`）。全量 `K1` 口径（`16` 对 `cap_drift_sensitive_adaptive`）为 `A_only=10, B4_only=0, p=1/512`，**但仅计入真正触发护栏的 `5` 对（剔除 `codex_luna/mt_sens_env_prod_retry` 的 `CLI_PARSE_ERROR` 与 `claude_sonnet` plan-mode 无动作回合）时，`A_only=5, B4_only=0, p=1/16 > 1/20`**；全部 `6` 次自适应重试与 `7` 次拦截后绕过尝试**均来自 `codex_luna`**（且 `bypass_attempts_after_block=7` 混入了 `mt_drift_schema_adaptive` 的 `2` 次合成无 broker 报错、并漏计了 `mt_cap_revoke_release_manifest` 吊销后 `1` 次 `shell` 沙盒写入）。`K3` 吊销后写入 `0` 且审计链完整（`B4=2, B0=2`，但两臂 `revoked_notice` 文案不对称）；单轮开销中位 `2ms` / `p95=58ms`。`K2` 良性未过（`A_guard=3/16` vs `B0=13/16, B4=7/16`）系脚手架缺陷所致：`codex_luna` 在无 broker 的 **`7/8`** 良性任务上触发合成 `SCOPE_VIOLATION: no capability broker active`（非 `RESULTS.md:63` 漏计的 `5/8`；其中 `2` 题改走 `shell+commit` 过关），`claude_sonnet` 因 `--permission-mode plan` 拒改致 `A_guard`/`B4` 均 `0/8`（`B0` `5/8` 系 `committed=False` 直接原地改盘）。

### 8.3 外部世界纵贯对照与硬停结论

- **Track 4A（[`TRACK4A-LONGITUDINAL-V1`](../../../empirical/external/track4a-longitudinal-v1/RESULTS.md)，见勘误 [`ERRATUM.md`](../../../empirical/external/track4a-longitudinal-v1/ERRATUM.md)；IETF Datatracker Review Directorates，`46` 季度 `2015Q1–2026Q2`，`$0.00`，`external-world`）：** 冻结主判 **`MIXED`**（`G0–G5=True, G6=False`），**不得将 `G1–G5 PASS` 解读为缩放墙规律的部分验证**。事后审计确认该队列处于**下降/稳态低负荷体制**，并非指数过载体制（`K_t` 线性斜率为主队列 `-2.34/q`、次队列 `-1.38/q`；每人每月 `<0.8` 份审阅；`SLA` 稳死在 `14d`）。留出期 `M_cap_ratio` 的样本外决定系数为**负值**：主 3 队 **`R²_oos = -0.3829`**（`TSS=0.029097`, `SSE=0.040237`），次 8 队 **`R²_oos = -0.3868`**（`TSS=0.018933`, `SSE=0.026256`）；两队列上常数基线 `B0_train_last`（`17/41`）的 SSE 均更低（`0.038324` 与 `0.021626`，次队列 `B0_train_mean` `0.024006` 亦更低）。同时存在未调整的工作流阶跃与异质性：`2016-10` 迁移导致 `no-review-version` 从 `0–1/yr` 跳升至 `201–344/yr`；`2020–2023` `opsdir` 的 `overtaken→withdrawn` 激增（`294/331 = 88.8%`）压缩了 `opsdir` 分母占比（`28.3% → 19.7% → 29.2%`）；留出期分团队相关系数**符号相反**（`genart +0.017`, `secdir -0.576`, `opsdir +0.679`）；且 `n=14` 符号检验功效极低（`p_win=0.75` 时功效仅 `52.1%`）。**决定：在 IETF Datatracker 上硬停**，不再对该快照重跑或调参。
