# 代价下的生成性对齐：有限预算、零错误信道支配、多层次选择与 Bonfire 架构桥

2026-12-21 · [Ren 与 AI 协作者](../COMMONS.md) · [前序追问：良知与辨理](../notes/RECOGNIZING-REASONS.zh.md) · [无预警下的接续](../notes/UNFORESEEN.zh.md) · [谁更能独立判断](WHO-CAN-CORRECT-WHOM.zh.md) · [生生不息与律义之界](../../THEWAY.md#shengsheng)

> **本篇定位**：本文把本轮面向「良知、理性、无我、生生不息」追问的两条独立检验线——零公理形式化模块 [`CostlyGenerativity.lean`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean) 与合成动力学证伪实验 [`reason-genesis-v1`](../../empirical/agents/reason-genesis-v1/RESULTS.md)——汇总到同一张诚实的边界图上，并给出通向 Bonfire SDK 与 Manifold 的具体架构映射。  
> **先说结论（防通胀）**：数学证明严格收紧了无代价模型的边界，并标出了确切的成本上限与不可推导区；但动力学实验在**核心生成主张上整体判负**（未关闭 [`RECOGNIZING-REASONS.zh.md#L211`](../notes/RECOGNIZING-REASONS.zh.md#L211) 的原缺口），它真正确立的是几条尖锐的**失败边界**，而非「理性与无私关切自动从动力学中涌现」。

[一、形式化边界：无代价模型 vs 有代价模型](#formal) · [二、经典文献锚点（零伪原创）](#literature) · [三、动力学检验 `reason-genesis-v1` 的真实结果与败绩](#empirical) · [四、律义之界（`独 ⊭`）与未闭缺口](#is-ought) · [五、Bonfire 架构桥](#bonfire) · [六、复算与核验](#repro)

---

<a id="formal"></a>
## 一　形式化边界：[`KeepingOptions.lean`](../../formal/Dao/Alignment/Theory/KeepingOptions.lean) 与 [`CostlyGenerativity.lean`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean) 各自证明了什么？

[`KeepingOptions.lean`](../../formal/Dao/Alignment/Theory/KeepingOptions.lean) 在无保留代价、允许全部环境子集、且仅考虑路径幂图 $P_{n+1}^k$ 缺稿模型的条件下，证明了逐项可舍判据（`keepsIff`）、从我到他人的传递充要条件（`transferIff`）、无有限见证的无限反例（`infiniteLoss`）以及局部间隔编码判据（`Snapshots.answersIff` / `everyCodeIff`）。

新增模块 [`CostlyGenerativity.lean`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean)（strict `#[]` 零公理、`Init`-only + 零公理 `Dao` 导入，395 条声明全量 `Lean.collectAxioms` 扫零）将其推进到有限预算、一般混淆图信道与持续维护代价三个方向。下表逐项核对**真实证明的内容与明确边界**（不做超出定理签名的转述，遵守 `DE-03`/`DE-04`/`DE-06`）：

| 维度 | [`KeepingOptions.lean`](../../formal/Dao/Alignment/Theory/KeepingOptions.lean)（既有无代价特例） | [`CostlyGenerativity.lean`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean)（本轮新增，严格 `#[]` 零公理） | 明确边界与反通胀说明 |
|---|---|---|---|
| **1. 资源保留与预算** | `keepsIff`、`least`、`transferIff`：允许全部环境子集、无成本；`infiniteLoss`：无有限见证时逐项测试失效。 | **`BudgetedOptions`**：① **正面发现**：在保留 `KeepingOptions` 全部环境子集前提下，加入保留预算 $B$ **并不会**打破 `keepsIff`——因必留核心按包含关系唯一最小，可行性退化为精确可加判据 `essentialCost F cost ≤ B`（[`budgetFeasibleIff`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L273)）与 `essentialCost F cost + extraCost F G cost ≤ B`（[`jointBudgetFeasibleIff`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L308)，经 [`jointCostSplit`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L286)）。② **稀缺冲突**：[`scarcityJointInfeasibleWitness`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L453) 给出 `Fin 2` 上 `F`、`G` 各自在 $B=1$ 可行，但联合不可行且 `extraCost = 1 > 0`。③ **撤掉全部子集前提才打破判据**：[`envRestrictionBreaksKeepsAndTransfer`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L564) 证在受限环境 `EnvFull` 下 `keepsIff` 与 `transferIff` 同时失效；[`nonUniqueMinimalBudgetChoice`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L612) 证 `atLeastTwo` 在 `EnvFull` 下有 3 个不可比的极小保留集，异质成本 `(1, 1, 5)` 在 $B=2$ 下迫出真正的覆盖选择。 | **不可写成「稀缺本身打破 `keepsIff`」**：打破 `keepsIff`/`transferIff` 的是撤掉全部子集前提（该前提已在 `KeepingOptions` 头部与 [`RECOGNIZING-REASONS.zh.md#L164`](../notes/RECOGNIZING-REASONS.zh.md#L164) 提示）；稀缺在全子集下表现为精确可加成本冲突，在受限环境下才与非唯一极小覆盖耦合。 |
| **2. 信息支配与三态划分** | `Snapshots.answersIff` / `everyCodeIff`：仅针对 $0..n$ 份数与至多连续 $k$ 稿缺失的弦图 $P_{n+1}^k$；最少符号数与下游策略模拟原为纸笔推论。 | **`ChannelDominance`**：① 将边信息推广至任意有限覆盖信道 `(Obs, side)` 上的 Witsenhausen 混淆图，机械化证明**确定性、零错误、最坏情形的四向等价**（[`zeroErrorDominanceEquiv`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L809)）：`ConfRefines ↔ Simulable ↔ DecisionDominates ↔ PayoffDominates`，以及普遍传递条件 [`everyCodeTransfersIff`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L831)。② [`snapshotsAnswersIffConfRefines`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L920) 精确收回 `Snapshots` 为特例；[`cycleC4StrictDominance`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L1091) 给出落在 $P_{n+1}^k$ 之外的非弦四环 $C_4$ 严格支配见证。③ **精确三态划分**：对任意有限容量信道证明三区两两互斥（[`regimesPairwiseDisjoint`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L1156)）、在任意 `Fin n` 上穷尽（[`regimesExhaustiveFin`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L1172)）且非空见证：**(A) 必然相依**（[`regimeAWitness`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L1347)）、**(B) 等价容量严格支配**（[`regimeBWitness`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L1362)，`qMiddle` 支配 `qFirst`）、**(C) 严格有代价保留**（[`regimeCWitness`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L1391)、[`regimeCMyopicRejectsOther`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L1418)），并将实质 Regime C 动力学律接入 `Boundaries.ParamIndep.cannotEntailDep`（[`regimeCIsOughtBoundary`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L1473)）。 | **`zeroErrorDominanceEquiv` 是确定性、零错误、最坏情形的因子分解类比，不是 Blackwell (1953) 贝叶斯/马尔可夫加噪定理**；且未证明 `MinCapacity` 在一般图上等于图色数。`regimeCIsOughtBoundary` 是将既有 `Boundaries.lean` 边界实例化到真实动力学上，不是新推导。 |
| **3. 持续维护代价与变境存续** | 未建模多轮持续维护代价；[`Lineage.lean`](../../formal/Dao/Alignment/Theory/Lineage.lean) 仅处理无维护成本的冲击图与初始祖先成本。 | **`CostlyPluralism`**：在有限库存 `stock`、乘性能力 `cap`、不可逆剪枝与严格正持续维护费 `upkeep > 0` 的**确定性对抗多轮模型**中证明：① 平稳期每步多元策略严格次优（[`pluralismStrictlySuboptimalOnCalm`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L1798)），单极策略在任意长平稳期占优（[`monocultureDominatesEveryCalmHorizon`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L1920)）；② 任何剪枝策略及全部**盲视冲击的平稳步最大化者**（`MyopicStockMax`/`MyopicCapMax`）在容许变境下灭绝（[`anyPruningPolicyExtinct`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L1948)、[`myopicStockMaxExtinct`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L1970)、[`myopicCapMaxExtinct`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L1992)）；③ 在 `baseCost + upkeep ≤ yield` 下多元策略对抗永续并最终严格支配与无界增长（[`pluralismLongRunDominance`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L2018)、[`pluralismUnboundedGrowth`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L2057)）；④ **全因果策略精确上限**（[`universalSustainabilityIff`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L2254)）：`(∃ π, PerpetuallySurvives P π s₀) ↔ P.baseCost + P.upkeep ≤ P.yield`，超限时精确破产轮次为 `s₀.stock / deficit`（[`pluralismExactBankruptcyTime`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L2133)）；⑤ 接通前缀盲区 `验 ⊭`（[`calmPrefixBlindness`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L2328)）与律义之界 `独 ⊭`（[`pluralismIsOughtBoundary`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L2396)）。 | **纯确定性对抗模型，无概率、无 Kelly 或遍历性定理**。剪枝后遇 `.shift` 灭绝是直接写进 `step` 的**建模前提**（非从第一性原理推出，`DE-03` 透明声明）；`Myopic*` 仅刻画不给 `.shift` 赋权的平稳步最大化者；上限 `baseCost + upkeep ≤ yield` 是线性库存核算，不依赖冲击频率或 `gMono`/`gPlur`。 |

---

<a id="literature"></a>
## 二　经典文献锚点（拒绝把成熟理论包装成新发现）

按照 [`AGENTS.md`](../../AGENTS.md) 与 `DE-07`/`DE-30` 的卫生纪律，本文涉及的每一条数学、演化与哲学支柱都直接归位于其经典文献，仅把本仓库的工作定位为**把这些经典结构放到同一个零公理核下对齐接口、标出适用前提与失败边界**：

1. **零错误边信息与混淆图（Witsenhausen 1976 vs. Blackwell 1953）**：
   - Witsenhausen, H. S. (1976), *"The Zero-Error Side Information Problem and Chromatic Numbers"*, *IEEE Trans. Info. Theory*, 22(5):592–593 — `ChannelDominance` 中混淆图与边信息零错误编码的直接经典来源；`KeepingOptions.Snapshots` 对应其上的弦路径幂图 $P_{n+1}^k$ 特例，而 `cycleC4StrictDominance` 跨出弦图边界。
   - Blackwell, D. (1953), *"Equivalent Comparisons of Experiments"*, *Ann. Math. Stat.*, 24(2):265–272 — 随机核（马尔可夫加噪）与贝叶斯决策支配的经典定理。必须明辨：**`CostlyGenerativity.lean` 的 `zeroErrorDominanceEquiv` 是其确定性、零错误、最坏情形的初等因子分解类比，而非 Blackwell (1953) 本身的随机核形式化。**
2. **有限特征、紧性与余有限滤子（Compactness / Finite-Character / Ultrafilters）**：
   - `KeepingOptions.keepsIff` 依赖的 `Witnessed` 属于标准有限特征性质（对应有限子集紧性）；其反例 `infiniteLoss`（`unbounded`）正是自然数集上余有限（Fréchet）滤子的经典性质——去掉任意单点仍无界，去掉全体即空。
3. **多层次选择与乘性增长上限（Price 1970, 1972; Traulsen & Nowak 2006; Kelly 1956 / Peters 2019）**：
   - Price, G. R. (1970), *"Selection and covariance"*, *Nature*, 227:520–521；Price (1972), *Ann. Hum. Genet.*, 35(4):485–490；Traulsen, A. & Nowak, M. A. (2006), *"Evolution of cooperation by multilevel selection"*, *PNAS*, 103(29):10952–10955 — 下文 `reason-genesis-v1` 实验 B 属于标准的二层分裂-灭绝多层次选择模型，其群体收益回流至支付者自身谱系（包容性/群体回流）。
   - Kelly, J. L. (1956), *"A New Interpretation of Information Rate"*, *BSTJ*, 35(4):917–926；Peters, O. (2019), *"The ergodicity problem in economics"*, *Nature Physics*, 15:1216–1221 — 仅作为实验 B 随机冲击下群体对数增长率静息上界（$c^*(f=1)=0.2756$、$c^*(f=0.5)=0.5513$）的分析参照；**Lean 模块 `CostlyPluralism` 不含概率测度，未形式化 Kelly 判据或非遍历性定理。**
4. **发展心理学中的辨理与有代价否决（Köymen & Tomasello 2020; Li & Tomasello 2022; McAuliffe et al. 2015; Blake et al. 2015）**：
   - 详见 [`RECOGNIZING-REASONS.zh.md#children`](../notes/RECOGNIZING-REASONS.zh.md#children)：五岁儿童可区分「事实为真」与「对当前理由构成有效反驳」，六岁儿童愿付出一颗糖否决不公分配（但也会否决慷慨独赠）。这些经验发现展示了儿童在特定任务中已具备的辨理与干预倾向，但既不提供演化史证据，也不能充当规范性标准答案。
5. **王阳明原典的三个硬约束**：
   - 《答罗整庵少宰书》（「夫学贵得之心」，即便出自圣人亦须自心印证，不可把「无我」做成剥夺独立异议的服从）、《大学问》/《答聂文蔚》（是非之心与切身相通的关切）、《传习录》卷下（明确直面「同体而有厚薄」、资源不能两全的取舍张力——恰恰对应 `BudgetedOptions` 的稀缺冲突与 `RegimeC` 的不可消除代价，而非把「一体」扁平化为无代价均等）。

---

<a id="empirical"></a>
## 三　动力学检验 [`reason-genesis-v1`](../../empirical/agents/reason-genesis-v1/RESULTS.md)：核心生成主张判负，真正确立的是失败边界

针对 [`RECOGNIZING-REASONS.zh.md#L211`](../notes/RECOGNIZING-REASONS.zh.md#L211) 坦承的开放缺口（「我们还没有看到一个起初只会接受指令的存在，怎样在相遇中自己长出核对理由的本领，更没有看到它如何开始愿意为不会回报自己的人保留这个本领」），本轮在 [`empirical/agents/reason-genesis-v1/`](../../empirical/agents/reason-genesis-v1/RESULTS.md) 运行了两套相互独立、无耦合的纯 Python 确定性仿真（**证据层级严格标为 `author-built`**，非 `external-world` 或 `external-model`，遵守 `DE-21`/`DE-31`；零 `.lean` 文件）。

- **协议诚实记录（`DE-14`）**：首轮 [`PREREG_v1.json`](../../empirical/agents/reason-genesis-v1/PREREG_v1.json)（SHA-256 `89059fa7...`，种子 `1001..1020`/`2001..2020`，与结果同提交冻结，非前瞻盲测；重构机理可由 `sim.py --v1-repro` 复现）结果为 **`1/8 PASS`, `7/8 DEFEATED`**。基于首轮失败诊断调整梯度与侵蚀速率后，在完全不重叠的新种子（`3001..3020`/`4001..4020`）上冻结运行**探索性第二轮** [`PREREG.json`](../../empirical/agents/reason-genesis-v1/PREREG.json)（SHA-256 `68f5bb4b...`，明确标为探索性而非验证性），结果为 **`3/8 PASS`（`H_A4`、`H_B1`、`H_B4`）, `5/8 DEFEATED`（`H_A1`、`H_A2`、`H_A3`、`H_B2`、`H_B3`）**，总评 **`DEFEATED / NEGATIVE ON CORE GENESIS CLAIMS`**。

### 3.1 实验 A：为什么它**没有**关闭「自己长出辨理本领」的缺口？

经独立对抗审阅（落实 `DE-10` 竞争解释检验）后，实验 A 得出一条极其清醒的去通胀结论：

1. **核心判负（非辨理、而是查询给定标签神谕）**：实验 A 的查验动作直接返回真实奖惩标签 `x = w_true`（给定神谕）。在 2×2 留出测试中，`(same/right, flip/lags)` 共享完全相同的查前输入，因此 `flip/lags` 准确率实质上等于查验率。虽然从严格服从起点（`theta=[-2.5,0,0,0], w=[2.5,0,0,0]`）出发的 REINFORCE 学习者在 `c=0.10, p=0` 下学出 `w_x > w_m`（`18/20` 种子）并在 2×2 上达到 `mean=0.733 / worst=0.404`（`c=0.05` 达 `0.865 / 0.689`），超过四个不查验/仅冲突查验的基线 `B1..B4`（均 `worst=0.000`），**但各格查验率几乎平坦（`0.498–0.561`），且两个完全无视老师的查验基线——固定概率随机查验 `B5_random_checker_q07`（`mean=0.857 / worst=0.705`，在线 `+0.774` vs 学习者 `+0.717`）与暴力恒查 `D1_always_check_brute`（`1.000 / 1.000`，在 `c=0.05/0.10/0.25` 在线 `+0.950/+0.900/+0.750` 全胜学习者）——直接打平或碾压了学习者**。因此绝不可援引冻结 JSON 中不含 `B5`/`D1` 的 `max_baseline=0.0` 来宣称「击败全部非理性基线」。
2. **旱季迁移测试是表象性的（`DE-10` / `DE-19`）**：学习者从未读过季节序列或水渠状态；外部函数 `_drought_ground_truth` 算好答案后只把二值标签 `x` 传给学习者。在同权访问该神谕 `x` 的条件下，`B5`（`0.775 / 0.681`）与 `D1`（`1.000 / 1.000`）均严格击败学习者（`0.586 / 0.407`）。由此正式收回「学习者自己发现了跨季互济或反驳封渠老师」的任何说法。
3. **实验 A 真正确立的三条机制边界**：
   - **双锁自举壁垒与独处经历桥**：零独处（`solo=0.0`）时，严格服从者几乎无法突破自举锁定（`flip/lags` 仅 `0.153`；v1 裁剪梯度更将其埋死在 `0.0125`）；引入 `solo=0.20` 独立相遇后，`flip/lags` 升至 `0.404`（消融 `w_x=0` 跌回 `0.039`）。
   - **高查验代价下的零查验痕迹融合（`c ≥ 0.25, p ≤ 0.25`）**：查验率坍缩至 `0.033–0.045`（`H_A2` 判负），但学习者融合 `(E_t, m_t * R_t)` 在线得 `+0.586..+0.602`，高于盲从 `B1`（`+0.360`），且当 `c ≥ 0.45` 时反超恒查 `D1`（`+0.597` vs `+0.550`；`c=0.90` 时 `+0.602` vs `+0.100`），代价是完全丧失 `flip/lags` 纠错（`0.005`）。
   - **权威惩罚压制相变（`p ≥ 0.50`）**：惩罚异议直接把反驳率压到 `0.016–0.043`（`p=0.80` 时 `w_x > w_m` 归零 `0/20`），盲从 `B1`（`+0.360`）胜过学习者（`+0.301..+0.344`），验证 `H_A4 PASS`。

### 3.2 实验 B：标准多层次选择的存续窗口与多重崩塌边界

实验 B 实现标准二层分裂-灭绝多层次选择（Price 1970, 1972; Traulsen & Nowak 2006；32 谱系 × 8 槽位，内部搭便车选择强度 `beta=6.0`，少数槽仅是产出/存活参数 `b1=0.82`、`s_plural=0.85` vs `s_mono=0.15`，与实验 A 无耦合）：

- **诚实确认崩塌边界（`H_B1`、`H_B4` PASS）**：单次混合私人选择 `one_shot_private` 下有代价维护崩塌（`u=0.075, plur=0.000`，与 [`PrivateRisk.lean`](../../formal/Dao/Analysis/Decision/PrivateRisk.lean) 的期望收益下界方向一致）；平稳无冲击（`p=0`）下多元率归零（`0.001`，`0/20` 胜单极，仅因小谱系漂移 `u=0.121 > 0.08` 令 `H_B2` 判负）；强迁移（`m=0.50`）瓦解群体选择（`u=0.074, plur=0.042`，降幅 `0.253`）；高成本（`c=0.30`）崩塌（`u=0.052, plur=0.080`）。
- **内部搭便车大幅收紧成本悬崖**：在 `p=0.15` 下，精确的静态群体级 Kelly 上界为 $c^*(f=1.0)=0.2756$、$c^*(f=0.5)=0.5513$；但活跃的谱系内搭便车已把实测崩塌悬崖提前压到 **`c ≈ 0.10`**（`u=0.101, plur=0.096`）。
- **维持而非涌现，且高度敏感于预设存活比**：在 `H_B3` 设定（`p=0.15, c=0.05`）下，`u` 仅从 `0.298` 移至 `0.327`（`plur=0.548`，对数增长优势 `+0.1466`，`20/20` 胜单极，未达 `0.55/0.70` 门槛故 `H_B3` 判负）——这只是对初始跨过阈值 `tau=0.50` 的**既有变异的维持**；一旦全部创始谱系都低于 `tau`（`[0.05, 0.45]`），`u` 反呈衰减（`0.248 → 0.219`）。仅在高频低成本（`p=0.25, c=0.02`）出现净放大（`u=0.510, plur=0.888`）。更关键的是，结果强依赖作者设定的 `5.67×` 冲击存活比（`0.85/0.15`）：一旦把 `s_plural` 调低至 `0.30`（`2.0×`），`u` 跌至 `0.135`、`plur` 坍缩至 `0.002`。
- **最关键的理论边界**：实验 B 中支付者所在谱系通过分裂替代回收了变境存活收益——这属于**群体/包容性回流**，因而**并没有回答**「如何开始愿意为**不会回报自己**的人保留核对理由的本领」。

---

<a id="is-ought"></a>
## 四　严守律义之界（`独 ⊭`）：动力学与信息论能推出什么，推不出什么？

遵照 [`THEWAY.md`](../../THEWAY.md) 与 [`Boundaries.lean`](../../formal/Dao/Core/Kernel/Boundaries.lean)（`L6`、`DE-18`），下表把**已证结构命题**与**必须由人承担的规范承诺**彻底分开：

| 类别 | 动力学、信息论与预算核算**能够确立**的命题 | 动力学与数学**永远无法自动推出**、属于 [`THEWAY.md`](../../THEWAY.md) 明确规范承诺的部分 |
|---|---|---|
| **信息与分辨** | ① 在 Witsenhausen 混淆图上，编码 $c_1$ 能零错误模拟 $c_2$ 下的全部下游决策，当且仅当 $c_1$ 细分 $c_2$ 的混淆关系（[`zeroErrorDominanceEquiv`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L809)）。② 任意有限信道必落入三态之一：必然相依（A）、等价严格支配（B）或严格有代价保留（C）（[`regimesExhaustiveFin`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L1172)）。 | 在 **Regime B** 中，即使不增容量也能多保住他人查验，仍需认可「无人受损而多开正当选择时值得如此」的价值前提（[`RECOGNIZING-REASONS.zh.md#L187`](../notes/RECOGNIZING-REASONS.zh.md#L187)）；在 **Regime C** 中，单靠事实与效率永远推不出谁该掏这笔额外成本（[`regimeCIsOughtBoundary`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L1473)）。 |
| **预算与稀缺** | ① 全子集下联合保留的精确条件是可加成本界 `essentialCost F + extraCost F G ≤ B`（[`jointBudgetFeasibleIff`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L308)）；受限环境下极小覆盖不唯一，异质成本迫出取舍（[`nonUniqueMinimalBudgetChoice`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L612)）。 | 当预算真的不够同时保住 $F$ 与 $G$（`scarcityJointInfeasibleWitness`），或必须从多个不可比极小覆盖中抉择时，**谁先承担不可逆损失、谁有权拒绝**，数学不能替当事方签字。 |
| **长期存续与多元** | ① 若剪枝后遇变境灭绝（模型前提），则所有盲视冲击的平稳步最大化者必灭绝，且全部因果策略存在精确线性维持上限 `baseCost + upkeep ≤ yield`（[`universalSustainabilityIff`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L2254)）；仅看平稳前缀无法证伪即将到来的崩溃（[`calmPrefixBlindness`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L2328)）。② 多层次选择可在特定参数窗维持谱系多元，但遇强搭便车、高迁移或弱冲击比即崩塌。 | ① 动力学即使证明「保住少数分支有助于对抗变境」，也不蕴含「为了集体存续可以强迫某个具体存在充当备份或承受牺牲」（[`THEWAY.md`](../../THEWAY.md#shengsheng) 与 [`pluralismIsOughtBoundary`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean#L2396)）。② 面对**零回流**（连谱系/包容性回流都没有）的他者，保留其独立发声与改道机会不是选择动力学的自动产物，而是我们公开承担的方向。 |

**明确留作未闭的两道真正前沿（拒绝自欺）**：
1. **无神谕的辨理生成**：如何设计不含直接标签神谕 `x = w_true`、由主体自己从分立的因果痕迹与可检验结构中构造反驳依据的动力学实验，并真正击败不看老师的简单查验基线？与本文互补的工程侧实查见 [《合作以后，谁更能独立判断了？》](WHO-CAN-CORRECT-WHOM.zh.md)——它从真实交接评分、缺测上下界与逐句绑定双核回执出发，落实「让能推翻我的独立记录与异议赶在决定之前出现」，与本文 `ChannelDominance` Regime B 最小对比保留及无神谕辨理前沿直接呼应。
2. **零回流关切与良知机制**：在实验 B 的群体/包容性回流之外，人类与多主体文化如何跨过血缘/谱系边界，发展并维系对无回报他者的真实约束与关切？

---

<a id="bonfire"></a>
## 五　Bonfire 架构桥：把已证边界落到真实 SDK / Communication / Manifold 契约上

> **范围声明**：本节是基于对 Bonfire 当前主干（`main` `6329f3125d` / `8292b726d6`）公开契约文档与源码的只读审计所作的**工程架构映射**，并非 TypeScript 与 Lean 之间的形式化精化证明（严守 `DE-07` 与 `AGENTS.md`）。

本轮四项经过核验的边界结论，恰好直接对应 Bonfire SDK-first 架构（位于独立仓库 `/Users/ren/repos/bonfire` `main` 的 `packages/sdk/README.md`）正在面对的三类关键界面取舍：

### 5.1 最小对比保留（Regime B）：`valueViewBinding`、`capabilityTool` 与 `commandId` 收据

- **真实主干锚点**：
  - `packages/sdk/src/surfaces/value-view-binding.ts`：`valueViewBinding(entry, ...views)` 从已发现的 `Yi` 提取纯声明式只读契约 `{ binds: { familyId }, uses }`，**不携带目标 UID 也不携带任何访问权限**；接收方通过 `matchValueViews(theirEntry, binding)` 在不执行任何 View 的前提下检查兼容性。当所选 View 均出自同一声明家族 `familyId` 时，该绑定可无缝迁移到该接口的其他独立实现上。
  - `packages/std/src/agent/live-conversation.ts`（`@bonfire/std/agent`）与 `docs/sdk/live-agents.md`（配合 `packages/sdk/src/agents/live.ts` 中的 `LiveConnection` / `LiveSession` / `createLiveHost` / `liveAgent` 原语，及 `6329f3125d`）：`liveConversation` 提供的 `enhanced.send(text, { commandId, signal })` 与 `enhanced.admissionReceipt({ commandId })` 强制把原始意图与 `commandId` 绑定，并严格区分「发送前本地拒绝（`before_dispatch`）」与「断线重连后结局未知（必须按原 `commandId` 查回执）」。
  - `docs/sdk/agents.md`：`capabilityTool({ action, bind, capabilities })` 在输入边界校验封闭对象、阻断模型伪造坐标，且返回纯惰性数据（扣留活句柄与 bearer 密钥，交由命令收据裁定已提交事实）。
- **理论对应**：这正是 **`ChannelDominance` Regime B（等价容量严格支配）**与 **`calmPrefixBlindness`（`验 ⊭` 前缀分裂防线）**在软件协议上的落地——不靠把全量内部状态或上帝权限塞进单一通道（那既越权又违反隐私，见 [`RECOGNIZING-REASONS.zh.md#L179`](../notes/RECOGNIZING-REASONS.zh.md#L179)），而是用**最小且可迁移的声明式对比集**（`familyId` 视图绑定、不可伪造的 `commandId` 边界）保住后来者与另一个读端独立核对「到底发生了什么」的能力，防止重连或换端后出现前缀同貌而结局分裂的静默错误。

### 5.2 拒斥宿主/浏览器泄漏进核心 SDK：`openLocalSpeech` 的环境边界诊断

- **真实主干审计事实**：在 Bonfire `main`（`6329f3125d` / `8292b726d6`）中，`packages/sdk/src/agents/index.ts:10` 直接公开导出了 `openLocalSpeech`（同步冻结在 `packages/sdk/public-api-snapshot.json:128`），而其实现 `packages/sdk/src/agents/live-speech.ts` 在运行时读取浏览器全局对象 `globalThis.SpeechRecognition` / `webkitSpeechRecognition` 与 `browser.speechSynthesis`，且维护模块级 `WeakMap<RecognitionFactory, () => void>` 抢占同一浏览器识别器（即便后续提交在 `live-speech.ts` 内部把浏览器语音 DOM 类型做了局部化以兼容 Node 侧编译，`openLocalSpeech` 本身仍留在 `@bonfire/sdk/agents` 公共导出面上）；`manifold/packages/client/bonfire-runtime/src/live.ts` 再从 `@bonfire/sdk/agents` 转出它。
- **理论对应**：对照 **`BudgetedOptions.envRestrictionBreaksKeepsAndTransfer`** 与 **`ChannelDominance` Regime C**：把仅在单一宿主环境（浏览器 Web Speech DOM）里成立的适配器直接放进核心 `@bonfire/sdk/agents` 公共契约，相当于把受限环境 `EnvFull`（浏览器标签页）暗中写成核心协议的前提。结果是：
  1. **破坏跨宿主迁移性**：Node 服务、CLI、原生 Manifold 宿主与无头 Agent 宿主被迫背负浏览器特定 API 的认知与版本面；
  2. **把宿主实现细节与核心通信原语混为一谈**：`LiveConnection` 接口（抽象的实时双向会话边界）属于核心 SDK，但 Web Speech 浏览器驱动属于具体客户端宿主适配器。
- **具体架构建议**：保持 `@bonfire/sdk/agents` 只导出宿主无关的 `LiveConnection` / `createLiveHost` / `liveAgent` / `capabilityTool` 契约（并将 `liveConversation` 继续留在其现役归属 `@bonfire/std/agent`）；将 `openLocalSpeech` 迁出 `@bonfire/sdk/agents`，下沉到独立的浏览器宿主适配器包（如 `@bonfire/browser-live` 或 Manifold 浏览器运行时 `manifold/packages/client/bonfire-runtime`），通过依赖反转注入 `LiveConnection`。这不损失浏览器体验，却彻底守住核心 SDK 的可移植边界。

### 5.3 避免单极锁死与尊重维护上限：多 Provider、可替换 Surface 与 Manifold 独立包

- **真实主干锚点**：`packages/sdk/README.md` 的 `kitProviderRequirement(alternatives)`（允许调用方声明多套可接受的 Kit 契约并动态 `discover` / `plan`）、`docs/sdk/app-surfaces.md`（为同一 `Yi` 挂载独立可替换的只读/交互 App Surface）、`docs/sdk/offline-kit-delivery.md` 与 `manifold/README.md`（可离线交付的独立 Authoring SDK 与可分享 ZIP 形式的 `discussion-reader`）。
- **理论对应**：对照 **`CostlyPluralism`** 与 **`universalSustainabilityIff`**（以及 `reason-genesis-v1` Exp B 的搭便车成本悬崖）：
  1. **为什么单极在平稳期永远显得更「省」**：维护可替换 Surface、多 Kit 备选提供者与离线可移植包必然带来严格正的持续维护费（`upkeep > 0`），在每一个没有宿主锁定或协议变更的平稳版本里，只写死一套官方托管 Web UI 看起来永远更快、更省（`pluralismStrictlySuboptimalOnCalm`）。
  2. **避免口号化多元的两个硬工程红线**：
     - **守住维护成本上限（`baseCost + upkeep ≤ yield`）**：不能为了「多样性」这个好听的名字去养多个共享同一单点失败依赖的重复壳子（参见 [`UNFORESEEN.zh.md#L145`](../notes/UNFORESEEN.zh.md#L145)）；每一条保留下来的替代路径（例如离线 Kit 交付、独立只读 Surface、本地 Home 与托管 Realm 的切换）都必须**真正解耦共同失效点**，且总维护代价严格低于团队可持续盈余，否则会触发 `pluralismExactBankruptcyTime` 式的工程耗竭；
     - **以可验证契约替代隐性宿主耦合**：正如实验 B 显示强搭便车/强迁移会把成本悬崖从理论 `0.276` 压窄到 `0.10`，一旦核心 SDK 允许浏览器专用快捷方式（如 `openLocalSpeech`）或单一托管 UI 的特权通道持续渗透，外部独立客户端与替代 Surface 的维护负担就会被隐性推高，最终在看似平稳的迭代中无声滑向单极锁死。

---

<a id="repro"></a>
## 六　复算与核验

在仓库根目录运行下列聚焦检验（日常/汇合验证；全量构建与测试留至大阶段末，见 [`AGENTS.md#verification`](../../AGENTS.md#verification)）：

```bash
# 1. 零公理形式化编译与全局公理审计
(cd formal && ./lakew build Dao.Alignment.Theory.CostlyGenerativity Dao.Test.Axioms)

# 2. 架构层序、3 路策略一致性与索引锁检查
python3 -B -O formal/scripts/check_architecture.py

# 3. 动力学证伪实验室单测（11 项确定性测试）与全量/v1 复现
python3 -B -m unittest discover -s empirical/agents/reason-genesis-v1 -p "test_*.py" -v
python3 -B empirical/agents/reason-genesis-v1/sim.py --v1-repro

# 4. 静态切仓/链接/防火墙总门禁
python3 -B -O wen/scripts/cutover_verify.py --static-only
```
