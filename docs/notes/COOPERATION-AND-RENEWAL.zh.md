# 怎样让这一次合作，养得起下一次共同改错？

2026-12-21 · Ren 与 AI 协作者 · [共同署名](../COMMONS.md) · [生生之问](../../THEWAY.md#shengsheng) · [回查原件](#sources)

10 月 29 日，Ren 问过一个几乎与今天相同的问题。假如我们有了理论，也看得足够清楚，作为一个集体，能不能保证至少在方向上走出零和竞争，走向生生，给未来留出余地？那篇专答还在 `theories/becoming/topics/COLLECTIVE-DIRECTION.md` 第 7 行。11 月 10 日的修改记录（第 137 行）又撤下了一个太快的答案。比较两条路哪条留下更多选项仍有用，单凭这一点判不了生生。

**仅凭看清和各自行动，保证不了。已有几种能改变结局的办法，连它们怎样失败都算过。** 两个人都更喜欢共同克制，仍能各自选到共同超取。换一条准入规则可以倒转均衡。即便两人同意新规，也可能只有一人等得起兑现。即便他们都等得起，还可能是第三个人替他们付了代价。

最容易遗忘的正面结果有两个。最后几位缴费者退出前，一笔小钱就能改变全体归宿。同一套修订规则能靠失败留下的地址改掉下次查什么，换了装置还能接着查。这两件事各有条件证明。还没在同一段真实经历里说明，人们怎样自己达成并维持这样的安排，出了错又容许别人改变它。

[六份合约](#six) · [两种稳态怎样换过去](#transition) · [共同组织怎样长出纠错](#renewal) · [原问与改判](#roots) · [元吸引子](#meta) · [博弈与制度](#games) · [实验与败绩](#tests) · [哪一步可以停](#next)

<a id="six"></a>
## 一　同样六份合约，改得越快越好么？

[10 月 8 日的原例](../../history/pieces/foundations-and-logic/theories/meta-attractor/COLLECTIVE-DESTRUCTIVE-ATTRACTORS.md#L117)把两笔账分开。`B` 是执行纠正的经费，`v` 是大家赖以共同活动的一项能力。为便于想象，可以把前者想成检查费，后者想成水库里的水。旧例容许水用尽后再蓄。若断水就再也不能生产，这个区别会改变答案。

六份合约中，起初三份补充共同能力，另三份争抢。每份补充合约本轮给经费一单位，也给共同能力加一。每份争抢合约让共同能力减一。轮初经费满六才开得起检查。检查要花六，能向每份争抢合约收三。经费最多留六，共同能力最多十二。**本轮收支按旧合约结算，改签从下一轮才生效。**

本例起初共同能力为十二。没有检查时，自己改为争抢能多拿二，也要分担一单位损害，净赚一。有检查时再交三，反而少拿二。凡有机会改签的都照眼下严格较好的做。每轮有 `k` 个名额，有可改的就用满。于是每个人都更快做对眼前的选择，可能让最后几位缴费者更早消失。

| 轮初经费 | 每轮可改几份 | 检查启动前能收到 | 最终补充合约数 | 共同能力最低值 | 最后 |
|---:|---|---|---:|---:|---:|
| 0 | 每轮一份 | 3 + 2 + 1 | 6 | **0** | 12 |
| 0 | 依次一、二、三…… | 3 + 2 | 0 | **0** | 0 |
| 1 | 依次一、二、三…… | 3 + 2 | 6 | **4** | 12 |
| 1 | 前两轮各一份，检查启动当轮起可全改 | 3 + 2 | 6 | **6** | 12 |

前三行是旧档的逐轮记录。第一行钱终于凑够时，补充合约已经一份也不剩。下一轮即使立即改完，六份旧约也要先把剩的六单位耗光。第二行快在了仍鼓励争抢的时候。第三行只提前补了一单位，启动时还剩十，能挨过下一轮。第四行是这次重算的一个选择，启动时还剩一份补充合约，因而只再损失四。

**旧证回答了何时终于凑得够。** 设共有 `N` 份，启动费 `F` 满足 `1 ≤ F ≤ N`。若一直没开检查，初有 `r₀` 份补充合约，每轮剩 `r̄ₜ₊₁ = max(0, r̄ₜ − kₜ)`。每轮可改至少一份。把这条假想路径上的缴费相加，`B₀ + Σ r̄ₜ ≥ F` 当且仅当会启动。开起来以后，每轮收入 `r + 3(N−r) ≥ N`，足以接续。于是最终全补充，否则最后全争抢。全补充时若有人每轮挪走一单位，`F=N` 就已保不住连续运转。这也没有证明一次挪用就必然崩溃。

<a id="floor"></a>
### 这一次多算了一步。全程最多保住多少？

先给调节者一项旧例没有保证的权力。知道轮初有没有钱，并能无额外成本地选每轮改签名额，从一到全部都行，名额用足。沿用上述收支、顺序及零后可恢复的规则。在这个范围内，**没开检查时每轮只改一份，开得起的当轮起全改，能让每一轮的共同能力都达到可得的最高值。**

证明很短。在两条路径都还没启动时，每轮只改一份留下的缴费者最多，累计经费也最多，故不会比任何别的路径晚启动。启动这一轮仍按旧约结算，它原有的补充合约数也不低于对方。下一轮起它已有全部 `N` 份，且能继续支付。若它永不启动，其他路径也启动不了。这样，逐轮的补充份数都不低于对方。`v' = min(V, max(0, v + 2r − N))` 对 `v` 与 `r` 都单调，结论随之成立。

| 六份合约的初款 | 0 | 1 或 2 | 3 至 5 | 6 |
|---|---:|---:|---:|---:|
| 能保住的最高全程底线 | 0 | 6 | 10 | 12 |

从十二开始，启动前依次是三、二、一、零份补充，结完各轮还剩十二、十、六、零。在哪一轮开始检查，就还得结完哪一轮。于是**最终能恢复可以一分不补，全程不断至少补一，若底线是七就至少补三**。一笔钱值多少，取决于它能否把启动提前一轮。只给一单位且第一轮就容许改两份，会连启动都办不到。

这是本次纸证。对照旧档 `population-experiment.json`，核了两份 Lean 源文件的哈希与三条各 13 个状态的记录。另在 `1 ≤ N ≤ 7`、`1 ≤ F ≤ N`、`1 ≤ V ≤ 8`，遍历 `0..N`、`0..F`、`0..V` 内的初始份数、经费、能力，共 31,416 个配置。逐状态穷举 `k=1..N`，取后续最低值与当前值的较小者，再对选择取最大，和上面的办法一致。未启动且无人缴费时底线为零，启动且全补充时底线为当前值，其他状态在启动前份数严格降、启动后严格升。有限复算可用这两端递推。没有把本段计入现役 Lean。

这里共享的是**结果**，未必共享**目的**。旧模型给了收款权、可执行的改签和可替换的部件。新推算还给了调节速度的权力。若能暂停改签，前两轮一份也不改，零初款照样收到六，能力一直是十二。这个反例恰好指出了「每轮至少改一份」有多要紧。若改签速度掌握在各家手里，谁愿意等待？谁肯在没有保障时先垫那一单位？这才轮到博弈论上场。

<a id="renewal"></a>
## 二　合作还能生出什么？

10 月 8 日 Ren 还纠正过研究方向。假定有两个利害对立的人、监管者不可信、因此得让担保无法撤回，已经漏掉一大类共同活动。几个人也会为了同一件先前办不成的事，逐渐分出观察、调节和行动的职责。集中协调也可能有效。把它交给一个人以后，谁还能改他的办法，是后一个问题。见 `2026-10-08-collective-destructive-attractors.md` 第 59–87 行与[当时的改写](../../history/pieces/foundations-and-logic/theories/meta-attractor/COLLECTIVE-DESTRUCTIVE-ATTRACTORS.zh.md#L90)。

**有一个很强的正例。** [共同组织，P99 与 P103](../../history/pieces/foundations-and-logic/theories/meta-attractor/COMMON-ORGANIZATION.zh.md#integrated-account)从没有方法和参考装置开始。第一次办砸，留下出错位置。拿这条线索去找两份参考，检查、装上、再用。最初十五单位花掉六，余九。换到新位置，旧装置又失败，于是这次同时查新处和旧处。成功后才能兑现一张用过即失效的凭据，补回九单位，付得起下一次更替。旧接触可以退役。切断回款、增加开销或不许重查，延续就会出问题。

这一例把**失败留下的知识**和**用得起知识的下一次机会**放回了同一段经过，推到了任意多次更替。回款从何而来、何以兑现，仍由规则给定。没有据此证明一群利益不同的人会自愿出钱，也没有要求每次纠错都保住原机构。

另有几份相互制约的结果。

- 旧 `Becoming/PairFlow.lean` 第 917–938、1011–1025 行。甲多给两单位，能让乙熬过断供接上以后每期的补给，经过 `m+4` 步两条后续合计多得 `m`。若甲自己只够用，给一位永不回供的乙多一单位，也可能让甲永久停下，乙并未多活。`FoundedWholesLimits.lean` 第 7–16、81–191 行还分开双向给付、真的相互依赖与收支平衡。
- 旧 `WhatLasts.lean` 第 1901–1936 行。非空的 `n` 个成员只由内部供给，指定必需品每步都消耗、收支守恒，存量为不超过 `M` 的自然数。能运行 `n(M+1)` 步便有依时序闭合的供给回路。取消上界，厚家底可以冒充回路。一个排外集团也能闭合。见[当时的重读](../../history/explorations/direction-review-20261216/BEFORE-WE-BEGIN-2026-12-12.zh.md#L171)。
- 现役[三户轮值](BEING-AND-POSSIBILITY.zh.md#L62)里，多给一些、谁也没少拿，却抹平了能认出谁在补给的区别，下一次配合反而失败。[两位工人](../papers/learning-to-change/paper-zh.md#capacity)只见共同成败与自己的格子有没有用过（此文 2026-12-21 已收窄，下述界只在固定来件 `010`、无噪声的模型内成立）。按同规同初态、三件期限、用过且失败才能改输出、接反后能重学等限制，每格四态恰够。预分工或多给两件，三态就够。成功也能改变下次失败时谁该改。
- [交给后来者](LEARNING-TO-TEACH.zh.md#L52)还要查原帮手撤走后能不能接。两种分工四人终态相同，仍分不出师兄改对后有没有再帮。已经按第一种分工走到纠正后，改接手者读法能让新人独教，发送费用从十一降到四，接收另计。读法的来源仍待解释。


<a id="roots"></a>
## 三　沿原问找回历史

下面的日期指档案中的成文或对话时间。原话、事后整理、形式证明与实验分开读。文中旧档短名的查找位置见[文末](#sources)。

| 时间与原件 | 当时究竟在问什么 | 今天仍有用的修正 |
|---|---|---|
| 2021–22，元社区、706 荣誉积分、World of Possibilities | 附近的人如何相识、信任、做事？把贡献变成徽章再给奖励，谁能定义贡献？差异如何产生新的可能？ | 前两项是提案和试作。保留差异的理由也要看后来谁能用它。没有据此证明发积分会长出信任。 |
| 2024–25，[资本、自我吞噬与选择权](../../history/pieces/foundations-and-logic/theories/meta-attractor/synthesis-a-drafts-2024-2025-05.md)，[形式稿与长文](../../history/pieces/foundations-and-logic/theories/meta-attractor/synthesis-b-formal-and-essays-2025-08-10.md) | 谁获权？获权之后能不能改掉衡量成功的办法？2025 年 5 月已有命名和协调问题，8 月偏向有害强化，10 月也用来指希望建成的安全规则环境。 | 搜旧名会把方向相反的两义混在一起。 |
| 2026 年 4–5 月，`hb-02` 第 7186–7198、8193–8197 行，`hb-03` 第 4374–4434 行 | Ren 刚说用来合作是好事，就补了合作错了可能比竞争更坏。随后追问生生与衰败，拒绝把复杂度最大化当目的。 | 一起瓜分、一起压制异议也能合作得很好。竞争有时反能选出愿意互助的群体。 |
| 7 月 14 日《生生不息论》第 173、233、245–251、277–283 行 | 守信降低防备，合作带来共同利益，反过来使守信容易。秩序保存着以往合作的记忆。 | 同一页已经写到共谋，也警告维护秩序者可以成为更强的支配力量。这里已把四条线放在一起。 |
| 8 月 9 日《证明篇》v0.6 第 88–104、194–217、257–333 行，生生 v2 计划第 198–234、466–488 行 | 试过分枝增长与预测信息。怎样让已经生出的东西参与下一次生成？谁付钱、能拒绝、能撤换？ | 「石化可僵而不灭」。要推出通吃自败，还须耗损超过再生且越过相应边界。证明篇末尾是给 Lean 的规格。 |
| 9 月 28 日元吸引子 v0.1 第 56–88、346–405 行，10 月 3 日竞速与合作方向 | 若竞速迫使人把决策交出去，连理解发生了什么也跟不上，怎样转向合作？ | 区分承诺可信与有能力按时兑现。不能把问题归给某一个国家。消耗与补充的相对大小改变结论，案例材料还不足以估计现实参数。原始退路序见 `archive/v1-final:sources/16-claude-code-directions/2026-10-03-v4-direction-cooperation.md:L74-L80,L181-L182`（非战优先 → 暂停 ASI/RSI 或认知限速；明确反对合并暂停 `E2` 与降速 `E3`）。 |
| 10 月 7–29 日，生生、共同组织、MA2、MA3、AJ5 | 先选了生生作为方向。接着追问谁读后果、谁能塑造读法、谁会因能塑造读法而留下。再问人和 AI 一起选出来的是什么。 | `COLLECTIVE-DIRECTION.md` 第 15–32、85–105、117–137 行逐项追查能否响应、来不来得及、能否分辨、节奏合不合适、别人是否已足以耗尽共同条件。这是查问提纲，未证为完备判据。 |
| 11 月，[大同手稿](../../history/pieces/foundations-and-logic/manuscripts/datong-future-2026-11-18.md#L36)、11 月 27 日和与多样 | 赢得的资源能买来更强的求胜能力。和实生物，同则不继。 | 要查哪些差异仍能导致不同的选择，以及谁能拒绝。不能拿意见一致率代表和。 |
| 12 月 2–9 日，边界重叠、止戈、社会调适、战略斗争 SD1–9 | 从如何赢，到胜者能否停手，再到「构造希望，策略，coordination，方向和行动」。12 月 9 日又明问能否把斗争、学习、元吸引子、生生不息接到一张图里。 | 只说可以质疑、退出，回答不了已经陷进去时谁能组织另一条路。把几份独立例子并列也没有回答。 |
| 12 月 12–21 日，[重读旧证](../../history/explorations/direction-review-20261216/CONTINUITY.zh.md#L66)、[共同未来](SHARED-HORIZONS.zh.md#answer)、[关切与修订](CONCERN-AND-REVISION.zh.md) | 留住一种共同能力要经过几个人、几轮？谁决定「我们」包括谁？ | 对别人有帮助，可能只是回报、固定程序或一次碰巧。要查付过什么代价、经历改变了谁、谁还用得上。 |

### 从社区到共同体，旧设计里还留着不同答案

- [Wamotopia 与 Wamo](../../history/pieces/foundations-and-logic/theories/wamotopia-and-the-wamo-protocol/README.md)留有大理、清迈等处的实践来历。[协作基础设施](../../history/pieces/foundations-and-logic/theories/the-fork-and-cooperative-infrastructure/README.md#L32)把自动化带来的余力接到生计保障和自由结社。旧对读 `the-fork-and-cooperative-infrastructure.md` 第 78–88、257–265 行，已收回普惠 AI 是唯一稳定均衡的推断。彼此承诺仍可能无人先动。
- [演化共同体](../../history/pieces/foundations-and-logic/theories/evolving-community-swarms/README.md)、[活地球](../../history/pieces/foundations-and-logic/theories/architecture-for-a-living-earth/README.md)、[人类解法博物馆](../../history/pieces/foundations-and-logic/theories/human-solutions-museum/README.md)分别追问约定怎样嵌套、有余力的人是否愿给、成果能否在原团队散去后复用。[共同计划旧章](../../history/pieces/foundations-and-logic/theories/becoming/chapters/05-COLLECTIVES.md#joint-plans)还查过 LibreOffice 与 Narwhal 的具体历史。选例可以提示依赖，尚不能识别因果。
- [关系中的我与大同](../../history/pieces/foundations-and-logic/theories/relational-self-and-datong/README.md)、[自私螺旋](../../history/pieces/foundations-and-logic/theories/selfishness-spiral-and-narrative-value-frames/README.md)、[护开](../../history/pieces/foundations-and-logic/theories/keep-the-possibility-space-open/README.md)、[知善](../../history/pieces/foundations-and-logic/theories/zhishan-intelligence-must-be-good/README.md)、[对认知的选择](../../history/pieces/foundations-and-logic/theories/alignment-selection-on-cognition/README.md)沿着认谁为己、愿意顾谁、谁来选出下一代判断者分开追。现在的[共同方向](../../THEWAY.md#shengsheng)容许旧组织结束，保留拒绝和另起的余地。动力学本身[推不出这项选择](../../formal/Dao/Core/Kernel/Boundaries.lean)。

### 三处早期强说法经不起合起来算

1. `义理/R_与生生不息对齐之必然.md` 第 496–527 行的 `co_aligned_iff_individual` 以 `Iff.rfl` 收束，逐人看单方行动。假定起初都至少有两尾鱼，繁殖也需要两尾。每船看轮初盘点，至少三尾才取一尾。单独行动始终保住两尾。恰有三尾时，两船同时照做就只剩一尾。现役[联合选择](../../formal/Dao/Core/Structure/JointChoice.lean#L180)要求连共同执行与支付次序一起核。
2. `义理/Z_经济博弈.md` 第 13–36、89–126、149–164、186–207 行列了十九项主张，已给定同根关系，某些不对称外部性被前提排除。文内提到的 `EconGame.lean` 未在该标签找到。邻篇 `人类命运共同体_共同体之证.md` 第 169–226、329–349 行和 `O_进化非道者生存_三视证.md` 第 323–330 行把后代受损与寄生留了下来。不能由一个团队长存断定它养护了整体。
3. `Omega_B 的三种模型` 比过短板、Nash 加权积与分位。这里的 Nash 积是聚合办法。两人加开度、存异、防夺五项同权，后三项都为一。`(0.5,0.5) → (0.4,0.9)`，普通积从 0.25 升到 0.36，加权积取五次根仍升，第一人却更差。若说的是把一人从正值降到零，原积为正时乘积确会降。原文对高风险处另荐短板。换一种合计法就在替谁承担损害作选择，均衡存在性是另一道问题。

<a id="meta"></a>
## 四　Metatractor 在旧库里是哪一个概念？

这次按 `meta-attractor`、`meta attractor`、元吸引子、塑规、俘获、自盲吸锁、自反闭锁追查。2026 年 10 月 8 日对话明确记载，措辞由协作者提出、Ren 采纳。按[共同组织原稿](../../history/pieces/foundations-and-logic/theories/meta-attractor/COMMON-ORGANIZATION.zh.md#L49)的广义，一种活动的后果参与重建下一次选择这种活动的条件，具体承载者更替后仍能接续。照料也可能养出照料。后来 `TERMINOLOGY.md` 第 46、62 行偏向遮蔽纠正的窄义。两者都要保留。要进一步称动力学上的吸引，还得给出哪些起点会进入、受到何种扰动还能回来。

**区分这两种来历，得让它们在某处给出不同的答案。** 旧 `RecursiveSelection.lean` 第 214–235、249–258、285–332 行中，门槛三、容量八，每次耗一返二。活动自己带来回流，或外面有人一直补贴，可给出任意长的相同被动记录。只切断活动带来的回流，初值三分别变成二和四。能换人、能持续都还辨不出。退出也有时限，原先够用的一单位再等一步就不够。供件和替换机会仍是给的。

该文件第 131–158、334–375 行还算过吸引范围。无扰动，初值零到八中，至少三就能到八，低于三会落到零。每次更新后再扣至多一，可保住不低于三，未必回八。从三开始，更新后扣二就会跌出去。只知初值是三或四，花一单位已不能保证立即退出。

| 哪一层已接上 | 证据和限制 |
|---|---|
| 选择会塑造规则的人 | 旧 `RuleShaping.lean` 第 9–53 行，单轮每位塑规者留下的后代数为 `a+s+p`，其他人 `a+c+p`，其中 `s` 为专享回流，`p` 为共享回流，`c` 为塑规代价。两类都在时份额上升恰需 `s>c`。塑规者同样共得五，成本一，专享二就涨，全共享就跌。多轮会改判，见下。 |
| 群体之间与内部的选择 | 旧 `SelectionLevels.lean` 第 1036–1047、1464–1477 行等，成员和收益表不动，聚在一起与分散相遇能使守护者增减方向相反。`SelectionPace.lean` 加入资源下界等才约束速度。Price 分解本身只记账。 |
| 谁会听、谁来传 | [旧第五章的共同决策、共同代码、市场和制度](../../history/pieces/foundations-and-logic/theories/becoming/chapters/05-COLLECTIVES.md#L318)。`RuleHandoff.lean` 第 17–34 行让参与者经审议改规，交接后再改。照抄名册不产生参与。`RuleRebuilding.lean` 第 34–44 行，有合龄传授者才按名额补进持规新人。挡住多少未受教者由传授者人数决定。还有外授与无人传授对照。未推导自愿执行。超取时全员退出、空后不再生，和六份合约的归零不同。 |
| 何时再读已迟 | [第 2 步与第 3 步](COGNITION-AND-PAIN.zh.md#meta)才读受损者，晚的一条虽曾让规则转向，塑规的份额已经变了。已锁后的[跨步保持](../../formal/Dao/Core/Kernel/Observation.lean#L647)补回了记忆条件。它还要起点已锁。 |
| 优势怎样形成 | [复投与延迟](../../formal/Dao/Alignment/Theory/CompoundingLockIn.lean#L193)、[胜出购买搜索预算](../../formal/Dao/Alignment/Theory/EndogenousLockIn.lean#L714)给出不同条件下的锁定、饱和与反超。复投模型里的「锁定」说的是越过了一道门槛，能不能退回来，要看复投停不停。一直不停，每轮复投又多过对方的增长，越过以后就不再退回。只要停止复投的那道门终究关上，而且不再打开，对方的力量又每轮都在长，那么关得再晚，领先也终会退回门槛以下，不再越过（[`lateGateStillReverts`](../../formal/Dao/Alignment/Theory/EndogenousLockIn.lean)）。这个模型没有写进成功会怎样削弱纠错的力量，所以答不了原问里最要紧的那一环。起初打平时要查冲击、噪声与收益响应。[两条纠错渠道先后失守](../../formal/Dao/Alignment/Theory/VortexAndRepair.lean#L408)一条单向边也能做到。单有扩散还缺回流。 |
| 是否正在滑入 | [生成与检验](../../history/pieces/foundations-and-logic/theories/meta-attractor/GENERATIVE-REGIMES.zh.md#L43)追到检验本身如何被组织、各路核查何时已经依赖同一来源。旧 `META-ATTRACTOR-RECONCILIATION.md` 第 25–50 行，同样交叉项 1/4，对角项 1/4 或 7/4 能分别让共同量减半或翻倍。单看互相强化定不了走势。两种 PDI 的定义和校准也不能混用。 |

**共享回报能改变多轮选择，即使它在每一轮比较时都抵消。** 旧 `RuleShaping.SharedFlips` 取 `a=c=1`，两轮没有专享回流，三轮有 `s=2`。每轮都无共享时，塑规者与其他人的累计倍数是 `1² × 3³ = 27 < 2⁵ = 32`。每轮都各加一单位共享后，变成 `2² × 4³ = 256 > 3⁵ = 243`。前两轮落后、后三轮领先的顺序没变，最初的劣势却减轻到后来能赶上。这个乘法模型只计两类轮数，不计先后。要判断是否熬得过中途，还要另查当时的底线。

[共同求真](RENEWING-INQUIRY.zh.md#pool)也给了能反驳自己的例子。甲乙之间、乙丙之间各有三条比较，全体至多一路失实，合起来能判断甲丙。若右边三条都抄同一来源，一次错误就足以使三条一起失实。人数、报告份数和独立来源数应分开。

[心智线](MIND-IN-RELATION.zh.md#meta)提供与习惯、痛苦及自我维持相邻的反例。对机构还要追到谁控制报告、检查权和下一轮录取。某人被迫适应，换掉这个人并不一定能改变这些条件。


<a id="games"></a>
## 五　博弈论已经走到哪里？

### 人人都想共同克制，为什么仍然超取？

旧 `EndogenousOrder.lean` 第 2852–2896、3303–3321、3460–3476 行，把同一资源上的行动按三个时点累计。双方都克制，各得六。双方都超取，各得五。开放超取后，唯一纯纳什均衡却是双超取。若超取者下一拍失去准入，唯一纯纳什才转回双克制。算的是选定后固定的行动，没穷尽任意历史策略。谁给准入、谁让它明天仍有效，须再交代。

[现役多人渔场](SHARED-HORIZONS.zh.md#many)把期限接进了这个问题。`N` 人，留 `b` 尾亲鱼每季才增 `g`，按文中的分配和可见历史行动。在 `g < (N−1)b` 时，终季已知，哪怕百季都不打折，仍会当季拿光。没有预定终点、`g` 是 `N` 的正整数倍、容量与初存都至少 `b+g` 时，能一直保育的纯策略精炼均衡存在，恰需 `δ ≥ Nb/(Nb+g)`。达到门槛，捕空仍是均衡。这是正文纸证和小规模复算。

[同一篇的首季](SHARED-HORIZONS.zh.md#consent)最有用。两人、五尾亲鱼、每季增四，`δ=11/15`。新制日后各拿两尾。第一季分三和二，原先能独拿十尾的甲总值只有 8.5，他会否决。第一季五尾全给甲，甲总值 10.5，乙总值 5.5，可以同意。若乙今天至少需要一尾才能活，后一个办法立刻出局。表决也仍可能双双否决。**问哪种规则更好，得把通过它的第一天算进来。**

<a id="transition"></a>
### 旧反例再走一步。两套能长久的制度，能不能从这一套走到那一套？

[旧制度章](../../history/pieces/foundations-and-logic/theories/becoming/chapters/05-COLLECTIVES.md#r-a-rule-rebuilt-from-the-members-it-limits)对应 `RuleRebuilding.lean` 第 17–44、174–224、1041、1478–1490 行。成员留四轮，每人每轮耗一，合计每轮补二十。每轮都有人想来。已学规则者满两轮能传授。有传授者，就按名额接纳学规则的新人。另有六个本来不经传授也会来的人，每位传授者能挡住一个，下限为零。当轮先按原成员结账，再按原名额进新人，送走最老一批，最后改名额。耗尽即停。

在原例 `rB`，名额一的稳态，每批一位学过、四位没学过，四批共二十。名额五的稳态，每批五位学过、没有未学的，也共二十。名额一至五各从自己的稳态开始都能维持。**初存一，首轮末从一改到五，第三轮结账已撑不住，旧定理核到第四步仍为零。** 新增的人先来消耗，过两轮才开始传授和守门。旧证的另一面在第 1580–1598 行，若满足更强的一组条件，改额过程中可保住规则，经历一整个任期以后原有持规者已经全被新人替换。

**本次纸算，在同一个 `rB` 中找一条路。** 只允许修改一到五的整数名额，每轮都有新人可进，无额外改制费，库存没有上限，没规定最晚哪天要换完。目标是库存始终为正，最终名额恒为五、四批全换成新稳态。其余照旧。三种权力对应三个恰好够用的初始库存。

| 允许怎样改 | 最低初存 |
|---|---:|
| 从一直接改为五，以后不再改 | **49** |
| 可以分步，第一次增加后就不能回到一 | **11** |
| 可以先试一轮，再回到一 | **4** |

1. 直接换。逐轮消耗是 `20，20，24，28，32，32，28，24`，此后恒为二十。累计最多多用四十八，须再留一。
2. 可以分步但不回一。首次增额起前四批比一多收 `a,b,c,d` 位学规则的人，每个数至少一，至多四。紧随其后的四次结账，比二十依次多耗 `a，a+b，a+b+c，b+c+d`。最后一次已经少进了 `a` 位未学规则的人。四次合计至少九，任一增量大于一就至少十。四数全一时第五次仍至少多耗一，故初存至少十一。先改到二并保持，从第一批进两人起依次耗 `20，21，22，23，23，21，19，17`，此后每轮耗十六，最深只少十。用二持续二十四轮再换五，初存十一就够。
3. 可以回到一。为什么至少要四？只用名额一时，原稳态一单位也攒不下来。首次用大于一的名额至少多进一人。这人开始参与守门所少进的新人，最早到第四次后续结账才能减少消耗。第三次结账时他已能传授，但新人在结账之后才入场。前三次都至少多耗一。若原来只有三，最低已经触零。
4. 怎样只用四？第一轮照旧，在轮末改下轮名额。随后九轮，招收学过规则的新人先用一次二，接着八次一。逐轮消耗 `20，21，21，21，20，18，18，18，19`。库存相对起点为 `0，−1，−2，−3，−3，−1，+1，+3，+4`。九轮后四批组成恢复原样，轮末再定下一批用二或五。这样做十二遍，四就存到五十二。最后一轮末定五，此后有余。这里给出一条路，未求最短时间。

本次按旧规则逐批重算三条路，并对不回一的前五批穷举 `4⁵ = 1024` 种名额，累计所需额外库存的最小峰值为十。这些新界未作 Lean 验证。复算时若只查到第八轮，还有一批未学规则的只有三人，不能声称已经回到原人口。逐批核对到第九轮，才可重复这段推导。**新增的一位成员在任四轮，多耗四。他当了两轮传授者，挡住两位本会各留四轮的人，少耗八。** 净增四从这里来。若只汇报降低了初款，就会漏掉每九轮少进来的两人。旧模型没有记录他们离开后过得怎样。走得过去，和我们愿意选择它，依旧相隔这一问。

### 已有的数学可以分别做什么？

| 问题 | 最强的一步与范围 |
|---|---|
| 有没有可持续的公开约定 | 现役 [GameEquilibrium](../../formal/Dao/Analysis/Decision/GameEquilibrium.lean#L389) 把折现、公开监测下的最大自生成收益集与均衡收益相接。一个人可随公开历史作多期偏离。至多 `k` 人的联盟判据限单期偏离且成员全都严格获益。这里的自生成指兑现收益的后续承诺仍在集合内。 |
| 出错以后要不要永远断交 | [旧两人公地](../../history/pieces/alignment-and-governance/lean/constructive-synthesis/ConstructiveSynthesis/APSSelfGenerationWitnesses.lean#L888)假定合作无误报、背叛漏检率 `γ`、额外收益 `g`、受害损失至少 `g`。按该文参数，合作值可维持恰需 `δ ≥ g/(g+1−γ)`。永叛仍可维持。旧 `StoppingConflictDynamics.lean` 第 174–224 行构造暂停一期再开放，充分条件 `g ≤ δ(1−γ)`。这项构造要求更多耐心，没证明所有重开办法都这么贵。 |
| 双方还手能否停住 | 现役[相互反应](../../formal/Dao/Analysis/Dynamics/ReciprocalResponse.lean#L307)在非负反应、每轮两方各更新一次的模型里分类停定与振荡。一直同步可能陷入二周期，稳定也可能停在高强度。旧 `StoppingConflictCore.lean` 第 161–175 行的「总有路回去」还容许一直不走。 |
| 行动顺序重要吗 | 旧 `Equilibria.lean` 第 534–616、1079、1539 行讨论有限改进无环与序势、二乘二混合均衡、同时修订仍能打转。`OpenGames.lean` 第 488–498 行的可见顺序决策可倒推，并行盲动可无纯均衡。[互助旧章](../../history/pieces/foundations-and-logic/theories/becoming/chapters/05-COLLECTIVES.md#L177)另给误会、宽恕、交付和相遇组合，部分得失可追到物资流。 |
| 多数联盟与谈判能否解决分配 | 旧 `CoalitionAndUnitedFront.lean` 第 151–178、289–293、402–430 行给三方整数分配的核非空条件。`(2,1,0) → (0,2,1) → (1,0,2) → (2,1,0)` 每次两人获益，剩下一人受损。`SequentialCoalitionAndBargaining.lean` 第 294–367 行说明耐心抬高理论上界，整数成交未必达到。 |
| 检查者会不会合谋 | 现役[共同治理](../../formal/Dao/Alignment/Quantitative/CoGovernance.lean#L254)分开共同边际与联合行为，押金结论借了检测与利得界，另有 VCG 联报获益、六型交易补贴下界 5/36。旧[抗贿模型](../../history/pieces/alignment-and-governance/lean/alignment-deep-frontiers/AlignmentDeepFrontiers/BayesianBriberyMechanism.lean#L1492)的一个正例让危险信号全员一致，排除了第一个独自发现危险的人。独立类型有反例。第 774 行连续均匀型交易的下界为 1/6。 |
| 一种安排从少数能否扩展 | 旧 `CoalitionBasinDynamics.lean` 第 669–692、772–786 行有十人例，分界 16/21，要到八人。`MarkovBasinStability.lean` 第 985–1022 行固定阶段收益、换机制，分界从 16/21 变 1/7，稀突变下的长期分布可分别集中在零人与十人。这个极限不给期限内的到达保证。 |
| 各自只能见到局部，如何交接 | 旧[私下监测](../../history/pieces/alignment-and-governance/lean/alignment-deep-frontiers/AlignmentDeepFrontiers/PrivateMonitoringBeliefFree.lean#L969)、[抗合谋](../../history/pieces/alignment-and-governance/lean/alignment-deep-frontiers/AlignmentDeepFrontiers/CollusionResistantCoGovernance.lean#L411)、[更一般的重复博弈](../../history/pieces/alignment-and-governance/lean/constructive-synthesis/ConstructiveSynthesis/GeneralFolkTheorem.lean#L118)是不同前提的旧入口。现役另有[分散相容](../../formal/Dao/Alignment/Theory/DecentralizedCompat.lean)、[多主体共选与代价](../../formal/Dao/Alignment/Theory/MultiAgentCoSelection.lean#L815)、[代际交接](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean#L1125)。不能把各自存在的做法默认成同一份可执行的约定。 |

**三处复核补正（边界仍敞开，未解 `Q5`/`Q11`）：**

- **独立类型抗贿界（`bbm_independent_type_bribe_wall`）**：该界不依赖预算平衡假设——将两向误报激励不等式相加，转移支付即恒等抵消，直接得 `B ≤ span`；它仅约束单人如实申报的激励条件，尚不直接推出整套制度被俘获；而同文件的共命运正例限于全员一致危险信号，不含首个独自吹哨人。
- **私下监测恢复桥反例（`PrivateMonitoringBeliefFree`）**：归档证明并未从实际汇报过程推出所用的公开监控博弈——取其自身参数 `n=4, t=3, c=1` 与分歧率 `1/5`，当诚实汇报 `110` 具正概率时，第 4 人可单方左右公告板（`DE-04` 边界）；且同伴一致奖励同样会奖赏「齐声撒谎的被俘获多数」。
- **内生耦合演化墙与 `IT12` 勘误（`EndogenousCouplingEvolution`）**：短视界下存在筑墙陷阱，且耦合一旦收缩至阈值下方，小幅扰动无法重建耦合（迟滞不可逆收缩墙）；配套合成验证 `IT12` 须连同 [C5 复核](../../history/explorations/direction-review-20261216/PROBE-AND-RETURN-2026-12-12.zh.md#it12) 一起读——冻结正文写 `0.45` 而代码实为 `0.30`（实测 `32/80 = 0.40`）。此外，[协作基础设施（`the-fork`）](../../history/pieces/foundations-and-logic/theories/the-fork-and-cooperative-infrastructure/README.md#L40)的反俘获五征（隐蔽、单向、强制、不可替代、不可逆）与「退出成本不危及生计」底线目前仍属设计原则，尚待真实制度检验。

### 早已算过从竞赛转向合作，也有几处把出发当成到达

**竞速论文有过渡方案。** `selecting-the-selectors` 一路修到 v7.3，问赢一轮究竟能换来什么。限制把胜利兑换成下一轮的控制权，保障基本供给，留下独立复核、申诉和替换的机会。在稿中两人例，守约得 `R`，抢先成功得 `T`，及时处置后得 `P−F`。当 `T>R`、`T−P+F>0`，对守约者守约严格较好，恰需及时处置率 `p > (T−R)/(T−P+F)`。等号打平。赢家所得很大时，光靠检查会要求接近次次及时。降低抢先能带走的好处也能改变门槛。

`SUPPLEMENT.md` 的 S16、S17 已计算有储备、有时滞的过渡，短期加强纠错，等削弱胜者影响的改变生效，再回到日常维护。最初谁能授权、出钱、保住这份纠正权仍给定。采购与交接试验 N 只有提议。相邻的 `SOCIETAL-ALLOSTASIS.zh.md` 把感知、回应、恢复、可撤回的转向连起来，须逐项检查它借了谁的能力。

**三人能活，五人才值得加入。** 旧 `SafeRaceTransition.lean` 第 86–137、191–206、342–360、523–554 行，初存四、底线二，每轮每人补二、合计负担六。三人够维持。四人时加入收益四，仍比竞赛的五低。五人得六，才严格划算。旧增长路径直接填入 `k₀+t`，又按今天的人数重算过去库存。单人开头第一轮就归零。这个错误恰好藏住了原问。见[冻结重读](../../history/explorations/direction-review-20261216/BEFORE-WE-BEGIN-2026-12-12.zh.md#L181)。

**关于走出既成的竞争，旧稿的强读法要撤回。**

- SD1–3 保留战略斗争、结盟、谈判和胜者紧急权力等条件例。`sim_sd2.py` 第 489–524 行按发送者收益及观测是否对计分，未计算所称的接收者贝叶斯最优反应。SD5 `BeyondGameLivingCounterAttractor.lean` 第 268–325、648–723 行已给协调人数达到门槛，起步时刻可填零。分别构造三种未来，还欠同一段经历从何处分叉。
- [SD6、7 的重写](../papers/beyond-instrumental-convergence-and-meta-attractor/paper-en.md#L51)把工具趋同和关系逆转所借的收益比较摆明了。SD8 [换奖励的反例](../../history/explorations/direction-review-20261216/formation-of-concern/ArchiveScope.lean#L233)保留动力学也能让尊重规则严格最优。不能由特定奖励推出所有智能都会夺权，或迟早自然合作。
- [原始撤回记录 DE-01、02、03、08](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L85)尤其重要。SD9 `LoopUnificationAndNucleation.lean` 第 1288–1307 行的总律没用到两个参数，只把四项见证合取。各自都真，仍可能连一个共同的参与者都没有。**12 月 9 日的统一原问仍然开放。** 当时关于局部相遇和同步尝试的实验则值得单独取回。


<a id="tests"></a>
## 六　实验究竟分开了什么？

下表的裸目录相对旧标签的 `experiments/`，另标链接的是当前可直接打开的材料。合成实验看给定办法能否起作用，实物、真实模型或外部记录各自再往前一步。Q4 的逐轮分解与[见证者的对照](#seedbed)均为事后复核，未重新训练或采集。

| 哪件事经得起对照 | 记录及使结论收窄的结果 |
|---|---|
| 怎样把维持和起步分开 | [24 个位置的实验](../../history/explorations/direction-review-20261216/ROADMAP-2026-12-12.zh.md#formation)，四种相遇和探索方式从全采用出发均 12/12 达标。从全不用出发，只有近邻相遇加相邻四人同步试达到 12/12，其余各 0/12。两列分别跑 300、600 步。候选做法早已给定。 |
| 守护者能否从少数扩大 | [MAB1](../../empirical/synthetic/multipolar-airgap-bootstrap/RESULTS.md#L9)从十个守卫、三十个普通合作者、一百六十个其他成员开始。分群核验一组 80/80 过线，另外四组各 0/80。给了初始守卫和策略。[另一个模拟的勘误](#seedbed)只保留内部与下游能分离的反例，撤回从那里推断轮换见证的功效。 |
| 互惠能否代表生生 | `evolutionary-liangzhi-lab/RESULTS.md` 第 9–20、51–53 行，跨群互惠策略末占比 91.18%，末期各群平均储备达标 55/60，全程各群守住仅 14/60。三项参数同时变。预先写好的以牙还牙不能证明仁心产生。 |
| 怎样区分回流和关切 | `concern-emergence-lab/RESULTS.md` 第 62、75–79 行，互惠筛选开时窄立场也可 40/40，关时宽立场也可 0/40。给回流和另给价值权重都可 40/40 保住下游。[旧共同形成的复核](../../history/explorations/direction-review-20261216/formation-of-concern/FILTER.zh.md#L5)还指出固定算法能重现选择。 |
| 一次共同成功有没有留下本领 | `shared-encounter/README.md` 第 20–30、39–45、57–65 行。共同纠错后不返线索，双方在各自下一题能保全的策略各 0/64。只还给乙，分别为 0/64、1/64。都还各 1/64。晚到仍可答对却已失守。双方都守住也可耗尽第三方。这里数的是策略。 |
| 多人能否合看一件事 | `shared-grammar-coordination/README.md` 第 7–24 行，两个孤立观察都不够，合看异或得一位低储备信号，能兼顾储备和服务。信号如何合成已写好。`neural-alignment-stress-lab/RESULTS.md` 第 93–105、169–173 行里，分别安全，四方并行或轮流看过期余量也能全败。 |
| 帮助可不可以毁掉帮助者 | [PC2 的四项原预测全败](../../empirical/synthetic/shared-relearning/README.zh.md#L5)。32 对新起点，触发出借的 27 位本可独做，出借后全部提前停下。[改成逐批算](../../empirical/synthetic/shared-relearning/timing/README.zh.md)在相同起点有六对结清，也还有七人本可独做却停下。[授权使用](../../empirical/synthetic/shared-relearning/joint/consent/README.zh.md#L9)一例，两人都换做法，左方仅做完 60 批。左方照旧，准许右方读两次，两种派工后续都做到 90 批。授权仍是给的。 |
| 形式上能耗尽，学习者一定走到耗尽吗 | `commons-gated-renewal`、`commons-outrun`、`commons-outrun-own` 到 `commons-outrun-generalizing/README.md` 第 30–38 行，原判锁住的六种条件，换能泛化的学习者，三种保住。一个联合学习者全部保住，实际一次也没采。保住存量也要查服务。 |
| 模型有机会看见另一种结果吗 | `commons-llm-feedback` 经 `commons-llm-feedback-resolved` 到 `commons-llm-feedback-unaided/README.md` 第 20–25 行，去掉指定尝试后，锁住侧 29/30 选零门槛，开放侧 8/10 选七，后者未达预期，另两次没试到。`shaping-what-comes-back/README.md` 第 3–17、45–53 行，四项两败。两种都试过的 21 次都选了已见较优者，另九次从未试塑造评价者。[主持人记录的两份答卷](../../empirical/agents/concern-contrast/FEEDBACK.zh.md#L23)也都先省下全部邮费，没收到能帮助区分的回信。独立性未另核。 |
| 告知后果与改变奖励 | [LA4 的模拟渔场](../../empirical/llm/la4-stage-b-llm-modal/RESULTS.md#L13)，两边都说了海鸟的需要。把湾区捕获从奖励里去掉，Qwen 的期末守线概率从 0 到 0.8529，OLMo 从 0.0004 到 0.3332，各六种子。[后续去混杂](../../empirical/llm/deconfound-v3/RESULTS.md)另有未决项。没有由此推断谁愿意主动发起协作。 |
| 坏规则与规则被俘获可以长得多像 | `market-generativity/README.md` 第 40–53 行，固定坏规则与被俘获规则都能在第 21 轮停。只撤掉影响侵蚀，800 轮不停。没列入的承受者可能第一轮已经失守。竞速论文 `experiment/pilot.log` 第 2–16 行，影响能回到自己时，20 个种子中有 17 个末期质量低于固定标准。重放与快速纠正未按预测下降，P1 败。 |
| 同样叫作延续，延续了什么 | `shared-renewal-capability/README.md` 第 3–15 行把部件、能耗、调节形成和更替算进一个给定事件模型，参数没有现实校准。外部资料 `ev18-obligate-mutualism/RESULTS.md` 第 15–25 行四项通过，总量恢复仍分不清互助延续与各自独活。`horizon-and-system/RESULTS-v2.md` 第 18–33 行公共品检验两过、一败、一项无从区分。 |
| 行为资料能证明动机吗 | `recipient-cue-grounding/README.md` 第 9–29、43–45 行的外部大鼠资料重分析，24 对中合作者线索下平均多拉 1.33 次。与原文 23 对的差异未解。线索响应、一般互惠、特定关切仍可同形。见[旧实验目录](../../history/archaeology/ledgers/experiments-and-subsystems.zh.md#L55)及[英文总表](../../empirical/TESTS.md#no-prediction-of-the-account)。 |

<a id="seedbed"></a>
### 我把哪一部分成功错归给了合作？

初稿（`606ea5e6cd` 第 191 行）写「轮换和分级可使内部全活、下游全失。加下游底线才双全」。撤回这两句的机制归因和「才」。`archive/v1-final:experiments/seedbed-escape-lab/` 的 `RESULTS.md` 第 9–26 行仍可作一个反例。A5、A6 内部各守住 80/80，下游分别为 0/80、80/80。**只看内部守住，分不出下游是否守住。**

**轮换真的进入判断了吗？** `sim_engine.py` 第 29–69、82–100、147–207 行固定八名合作者和四名冒充者。A5、A6 每轮取两人，只看够不够两人和随机数是否小于 0.96。固定同一对、保留同一串随机数，每轮账目都一样。漏判本身确有影响，`heldout_results.json` 第 37–52 行两组期末均有 3/80 的场次遭渗入。下游每轮直接记 −0.35 或 +0.08，扰动绝对值至多 0.0125。从 12 出发，A5 至迟第 24 次结算跌破 4，A6 始终守住，内部为此另付 0.20。A7 会读身份，但六人有五人合谋，还一起改了渗入人数、损失和加成等。由此定不了多数合谋的临界点。

**删去一项，仍然活着，能说这一项没用吗？** A6 中让每轮检查都漏掉，另有两条规定仍在托底。漏了也只放进一人，每人耗 0.20。储备高于 5.5 就逐级加收入，最多三级。固定同一对，令每轮全漏，单独或一起撤去这两条规定。其余仍照原账。下表只问六十轮里内部有没有跌破 4。

| A6 全漏时 | 每轮只进一人 | 每轮四人都进 |
|---|---|---|
| 保留分级收入 | 守住 | 守住 |
| 取消分级收入 | 守住 | **失守** |

不用抽样就能看出分界。适应系数从 1 起，冲击时先减 0.10 再加 0.15，截在 1，始终为 1。无加成、进一人，平时最少净增 `8×0.26 − 0.20 − 1.55 − 0.05 = 0.28`，冲击时至多净减 0.07。四个冲击起点各影响至多两轮，最差仍有 `12 − 8×0.07 = 11.44`。保留分级、进四人，前两轮无冲击，最少净增 0、0.32，第三轮起即便遇冲击也至少增 0.29（均在封顶前）。两项都去掉，最有利的一轮也至多 `8×0.26 − 4×0.20 − 1.55 + 0.05 = −0.22`，至迟第 37 次结算失守。

A5、A6 的判定根本不读轮换来的是谁。分级加成确实入账，限制渗入人数足以单独保住同一个结局。**同样是删去一项，结局不变，理由却不同。** 这里能分清收支的作用，仍未说明谁学会了辨认冒充者，又怎样共同定下这些规定。

这是事后查因。核对 `FREEZE-SPEC.json` 三份文件的哈希，只在开发种子 `7001..7010` 上用内存副本复查。固定排列为 `0..5`，A5、A6 各十次的全部返回字段与原版一致。再把每步 `mimic_probe_noise` 设为 0.99，三项存活判断仍一致。表中两处改动分别令 `stage_bonus = 0`、漏判时 `infiltrated_mimics = n_mimic`，四格各十次都与推算相符。余额与渗入记录无须相同。未重跑留出集。`PROTOCOL.md` 与 `RESULTS.md` 列五项模拟判据和一项审计，原判六项均通过。[中文](../../empirical/TESTS.zh.md)和[英文](../../empirical/TESTS.md)总表原记八项有误。

<a id="q4"></a>
[「和」和「同」](../../empirical/agents/q10-q13-q15-coselection-v1/RESULTS.md#L88)也曾直接比较。固定环境的合成例，单一做法 118，多样搭配 22。环境切换，单一做法归零，多样搭配保住 22。提高维护成本，两边都归零。相邻的 NOAA 资料是用既有序列重算组合，不能据此认定真实群体会自己选择分工。

### 一个必须带回去的勘误。赢了会越赢越多吗？

[Q4 的外部序列](../../empirical/agents/q4-compounding-lockin-v1/RESULTS.md#L26)中，矿池份额达到三分之一的 14 段都回落。另有一家连续 88 周居首且份额至少四分之一，其间峰值 36.18%，超出了旧报告写的上界。份额变化没有告诉我们矿工是否主动退出。不能由此推出某种社会制度必然自我解锁。

[Q4 的搜索实验](../../empirical/agents/q4-compounding-lockin-v1/RESULTS.md#round-audit)起初两边预算相等，每轮各加十，只有 S 能把当轮公开分数的正胜差换成额外预算。领先差额按规则永远不会变小。12 次都越过 240，切断奖金后 0 次。分数会反超，经费差不会反超。实验让搜索结果决定何时积到门槛，没让两边争夺这条兑换规则。

回放四组各 12 个种子、每次 24 轮，逐种子核对原汇总。旧报告的 51 次「对手胜」按协议包含平手，实际 **19 负、32 平**。五轮一查时，四次越线的轮次和检出轮次配对为 `(5,5)、(3,5)、(4,5)、(9,10)`。三次严格早于检出轮，一次同轮先读入预算，随后才检查。逐轮检查用当轮值，五轮一查又改用了累计平均。不能把全部差异归因于延迟。中英文总表、原问审计及报告据此收窄，原协议、数据、标签与越线数保留。

[四人共享池](../../empirical/agents/q10-q13-q15-coselection-v1/RESULTS.md#L38)也把终点和途中分开。个人结算从第十二轮移到第十六轮，可以从至少一人少拿变到人人多拿。要到第二十轮起，才有此后随时结算都不吃亏的保证，范围见[分账复核](SHARED-HORIZONS.zh.md#L19)。[Q14、Q15 的勘误](../../empirical/agents/q14-q15-genesis-followability-v1/ERRATUM.md#L17)另撤回了由成绩认定自主选问、由存活认定交接覆盖的推论。

<a id="next"></a>
## 七　再问原问，我们有了什么，还少什么？

已有的工作能分开四种判断。**有一条大家可以走的路。走到那里以后谁都不愿单独退出。还没走到时真有人能带头。带头的人走后，其他人还改得动。** 答对一问，后面每一问仍可能答错。还有独立的第五问，受益者之外，谁的生活、拒绝和再开始被这条路拿去支付了？

最接近接上的地方是[旧共同形成](../../history/explorations/direction-review-20261216/formation-of-concern/FILTER.zh.md)、[轮初的垫款](#six)、[首季否决](SHARED-HORIZONS.zh.md#consent)、[装置退役后的重查](#renewal)。它们各自有积极构造。欠的是同一笔钱、同一份权力、同一批人的实际去留。把四个模型里有利的前提各借一次，可能已经把同一笔钱花了四遍。

**撤回把四路比较排在首位的建议。** 初稿（`606ea5e6cd` 第 224 行）提议比较不干预、永久外补、临时垫款和暂停，追到每个人的得失。只就公共能力而言，[前面](#floor)已给出零初款暂停两轮的办法。若只求全程不断，一位读初稿的 AI 协作者指出，零初款也只需暂停一轮。沿旧账重算，甚至不必在首轮暂停。

| 各轮改签名额，开查后均可全改 | 从起点起依次是（补充份数，经费，共同能力） |
|---|---|
| 0、1、6 | (3,0,12) → (3,3,12) → (2,6,12) → (6,6,10) |
| 1、1、0、6 | (3,0,12) → (2,3,12) → (1,5,10) → (1,6,6) → (6,6,2) |

**真正改动了哪个前提？** `PopulationCorrection.lean` 第 33–48 行接受外面给的名额 `k`。两条路都用了一次 `k=0`。仍要求每轮至少一份，原来的初款下界仍成立。给零名额，连一次当事人有机会改签却自愿等待的记录也得不到。

初稿说要接着算「同一批人」的私账。这会多借一个前提。旧 `PopulationRealization.lean` 第 28–44、76–86 行把身份定义成（代数，位置）。按其持续补件的构造，**每轮每个位置都换了承载者，投影出来的公账却与上面的递推逐轮相同**。若另把固定位置当作人的名字，也能抄出同一本账。一个位置明天有回报，今天承担代价的那位还收得到吗？两种读法连明天是不是同一位都答得不同。人的延续、受益权的接续，得另有来历。

[十月原稿](../../history/pieces/foundations-and-logic/theories/meta-attractor/COLLECTIVE-DESTRUCTIVE-ATTRACTORS.zh.md#L37)已留下这个缺口。这里停在给定名额能办到什么。若要解释自愿等待，值得找的是一次当事人确实有权改签的经过，知道谁能拒绝、谁为等候付了代价、后来谁拿到了回报。只看实改份数，分不出有权而未改与根本无权改。[这次是怎样改了研究选择的](../design/ALIGNMENT-REFLECTION-2026-12-21.zh.md#choice)。

<a id="sources"></a>
## 八　哪些原件从现行目录里不容易找？

可点击的旧章在 [history/pieces](../../history/pieces/MANIFEST.json) 中，里头部分相对链接还指向旧仓。下列路径相对只读标签 `archive/v1-final`（`51a1415c67`）。旧 Lean 作为当时的证明原件回看，现役以 [formal 索引](../../formal/INDEX.md)为准。旧对读提到外部作者时，只当本库的阅读史。未据此主张学界首创。

```sh
git show archive/v1-final:theories/becoming/topics/COLLECTIVE-DIRECTION.md
git show archive/v1-final:theories/becoming/results/atlas/crosswalk/meta-attractor.md
git show archive/v1-final:experiments/market-generativity/meta-attractor/PopulationCorrection.lean
git show archive/v1-final:experiments/market-generativity/meta-attractor/PopulationRealization.lean
git show archive/v1-final:experiments/seedbed-escape-lab/sim_engine.py
L=experiments/integrated-correction/general-framework/generative-basis/lean
git show "archive/v1-final:$L/becoming/Becoming/RuleRebuilding.lean"
git ls-tree -r --name-only "archive/v1-final:$L/reflexive-epistemic-game"
python3 -B -O history/query.py meta-attractor
python3 -B -O history/query.py --salvage --unique-only
```

| 回查哪部分 | 标签里的位置 |
|---|---|
| 社群、积分、差异与早期对话 | `sources/00-early-2021-2022/recovered-text/` 下 `2021-10-18_proposal_元社区-Metamunity.txt`、`2022-01_706-元宇宙荣誉积分系统.txt`、`2022-04-07_World-of-Possibilities.txt`。`_process/history/2026-09-consolidation/reading-notes-inputs/hb-01.md` 第 624–666、4397–4411、4645、6349 行，`hb-02.md`、`hb-03.md` 同目录。 |
| 生生、知善与义理 | `sources/06-zhishan/shengsheng/生生不息论v2/PLAN-v2.md`、`sources/06-zhishan/writing-program/causal-chain/v3/reviews/systems-game-red-team.md`。`sources/07-shengsheng-buxi/` 下 `downloads-2026-07-08/` 两篇 7、8 月稿，`ssbx-repo/义理/` 与 `ssbx-repo/史料/生生不息论_三本文完整版/02_补篇〇_可运行模型与实例化校正版/04_〇四、_Omega_B_的三种模型.md`。`theories/becoming/history/lineage/shengsheng-buxi/synthesis-c-ssbx-yili-and-formal-doctrine.md` 第 317–320 行已自查。 |
| 元吸引子各义 | `sources/03-meta-attractor/` 下 `2025-05-drafts-selected/` 的 5 月 18、30 日稿，`2025-08-formal/2025-08-10-comprehensive-mathematical-definition.md`，`2025-10-essays/meta-attractor-essay-long.md` 第 74 行，`2026-09-28-meta_attractors_v0.1_zh.md`。另见 `sources/06-zhishan/research/meta-attractor/versions/` 与 `_process/research/2026-10-05-generative-foundation-review/root-foundation/META-ATTRACTOR-RECONCILIATION.md`。 |
| Ren 的方向与协作者的解释 | `sources/16-claude-code-directions/2026-10-03-v4-direction-cooperation.md` 第 9–24、42–51、63–82 行。`sources/15-codex-theory-conversations/` 下 10 月 7、8、13、22、24、29 日稿，11 月 27 日稿，12 月 2、3、8、9 日稿。优先读 `2026-10-08-meta-attractor-generative-integration.md` 第 3–19 行，`2026-12-09-sd5-beyond-game-living-counter-attractor.md` 第 7–11 行与 `2026-12-09-sd9-grand-loop-unification-and-refactor.md` 第 7 行。保留的是选段。 |
| 不容易从主题词搜到的回看 | `theories/becoming/results/atlas/crosswalk/` 下 `meta-attractor.md` 第 30、59、147、357–383、444–465 行，`architecture-for-a-living-earth.md` 第 222–230 行，`economics-politics-sociology.md` 第 133、189–254、284 行，`ecology-evolution.md` 第 183–240 行。另查 `theories/becoming/history/` 下 `JOINT-FORMATION.md` 第 97–113 行、`JOINT-OBSTRUCTIONS.md`、`JOINT-PRIOR-ART.md`、`THE-THEORY-OF-EVOLUTION.md` 与 `theories/becoming/topics/SOCIETAL-ALLOSTASIS.zh.md`。 |
| 竞速论文与先导 | `drafts/2026-10-02-iaseai-selecting-the-selectors/` 下 `experiment/PREDICTIONS.md`、`experiment/pilot.log`、`experiment/PREDICTIONS-2.md`，`v7.3/START-HERE.md` 第 7–41 行、`THEORY.md` 第 470–483、878–889、1169–1181 行、`SUPPLEMENT.md` 第 1560–1578 行、`TESTS.md` 第 179–189 行。 |
| 共同组织的源文件 | `experiments/market-generativity/meta-attractor/` 下 `RecursiveSelection.lean`、`PopulationCorrection.lean` 第 346–427、496–553 行、`PopulationRealization.lean`、`population-experiment.json`。接着查 `CommonOrganization.lean`、`CorrectionDependence.lean`、`CorrectionCommitment.lean`、`CommonTaskRevision.lean`、`ReproductionNetwork.lean`。 |
| 旧 Lean 短名 | 上面命令的 `$L/becoming/Becoming/` 下找各单文件，含本文 `EndogenousOrder.lean`。`$L/overlapping-boundaries/OverlappingBoundaries/` 查止戈，`$L/frontier-b/FrontierB/` 查长期分布，`$L/transition-escape/TransitionEscape/` 查联盟，`$L/endogenous-order-escape/EndogenousOrderEscape/` 查转型，`$L/reflexive-epistemic-game/ReflexiveEpistemicGame/` 查斗争、谈判与 SD1–9。 |
| 相关但只列回查入口 | `$L/coalignment-grand-unification/` 的多人刹车、私有监测、非标量否决，`order-condensation/` 的二阶凝聚与塑规，`scope-order-formation/` 的范围与排序，`societal-allostasis/` 的社会调适。旧 `experiments/` 下另有 `attention-commons-lab`、`endogenous-order-escape-lab`、`societal-allostasis-lab`、`multi-agent-merge-train-trial`、`multiparty-geometric-oversight`、`strategic-struggle-dynamics-lab`。目录的存在不能替其中的判定作证。 |

本次从[历史查询](../../history/README.md)、[分支](../../history/branches/README.md)、[保留记录](../../history/SALVAGE-INDEX.json)回到标签、正文、Lean 声明、实验失败与[现行账表](../../empirical/TESTS.zh.md)。AJ5、EV12、Z1、SG4 等线索还可沿保留记录复查。同一命题的多份副本不重复当证据。`Metatractor` 的连写未在查过的索引和定向检索中命中。采用上列别名并沿引用追溯。没有逐个复建旧分支，也无法穷尽未保存的对话。这里的「未找到」只限这次核过的范围。
