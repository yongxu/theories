# 变化何以保留生成的可能

**重新发现那些人类已经发明、已经使用，甚至已经大规模依赖，却还没有充分理解其一般意义的基本概念。**

2026-12-21 · [Ren 与 AI 协作者](../COMMONS.md) · [第一轮留下的两个问题](#next) · [第二轮，学会以后还能重学吗？](#change) · [第三轮，两处怎样分开改？](#roles)

<a id="origin"></a>
## 原问

Ren 带来侧聊初稿《变化之中，什么使进一步的变化成为可能？》，在共同复核后认可这个方向，嘱先记下，再并行推进。以下两句分别来自侧聊和随后讨论。保留为要考察的判断，允许证据改变它们。

> 一个系统未来能够成为怎样的存在，部分地取决于它今天如何对待那些自己尚不能理解的差别。

> 一种存在的生成能力，也体现于它能否在与其他存在的相遇中，形成过去尚不具备的感受、理解和改变世界的方式。

前面关于[信息与理性](REASON-AND-SIGNALS.zh.md#future-evidence)的共同判断仍是出发点。

> 一种存在不仅能够接收世界的信息，它还能够参与改变世界此后可以向它、向别人传递什么。

先问五件事。差异怎样存在？怎样穿过变化而继续存在？怎样在相遇中产生此前没有的作用？这种作用怎样改变下一次相遇的条件？一个存在怎样获得改变自身生成方式的能力？这些问题同时发生，相互影响。说一句话就可能改变[下一次谁还能纠正我](MIND-IN-RELATION.zh.md#ren)。

<a id="map"></a>
## 让基本概念回到它们解决的问题里

| 从哪里问起 | 侧聊列出的切入口 | 需要分开的解释 |
|---|---|---|
| 哪些差别成立 | 对称性、对称性破缺、叠加、多元 | 各自真的等价，还是只有当前的看法相同？ |
| 哪些差别能穿过变化 | 残差连接、记忆、冗余、门控 | 原件还在，后来的人是否能找到、解读并使用？ |
| 差别何时成为根据 | KL 散度、熵、互信息、归一化、粗粒化 | 换一个读者、问题或观察时机，原来丢掉的部分还无关吗？ |
| 什么能参与下一次变化 | 注意力、相位、共振、反馈 | 能从中读出线索，行动真的依赖了它吗？ |
| 远处的后果怎样回到局部 | 梯度、反向传播、动量、循环与递归 | 计算者知道怎样修改，当事者自己有路接到这个后果吗？ |
| 改变的条件如何改变 | 可塑性、吸引子、临界性、自由能 | 是给定做法换了状态，还是可到达的经验改变了下一次的读法与选择？ |

已完成的[相对熵论文](../papers/the-nature-of-kl-divergence/paper-zh.md)是这个系列的第一篇。残差、记忆与注意、反馈与可塑性分别沿能分开解释的原例往下走。总论暂用本页题名。跨入生命、文明和人机共处时，每一次借用都要说明哪些关系仍成立、代价由谁承担，以及哪种结果会让我们收回类比。

<a id="first"></a>
## 第一轮，什么结果会让我们改口？

1. 回到 PT2 原实验。区分「敏感度高仍可能失败」和「敏感度低便无法存活」。核对旧汇总能推出的最强界和一个能改变读数而不改行动的办法。冻结的判定原样保留。
2. 给出同读数时保留差向量的充要条件。考察差别能否再次显现、何时永远不可见、什么记录足以恢复。允许一个不同于残差的实现取得相同效果。
3. 让明天的问题到明天才给。先试一位记忆、定时重读、普通索引等便宜办法。若能在同样时限、读权和预算下做完，撤回对更强机制的必要性判断。
4. 让原本没有这种用法的差别通过可达经历第一次改变后续行动。把相同的成败与不同的纠正对象分开。若固定读法也能逐例重现，就停在待辨处。
5. 真实材料先作发现，再为没参与设计的材料事先写下相反预测、截止时刻和停止条件。没有这样的机会就明确留下空缺。

一篇文章能结束，是因为读者可以从自己的处境走回原问，找出支撑结论的最小条件，也知道怎么用一个反例迫使我们改口。几条理无法归并时，写清分开的条件同样有用。

<a id="findings"></a>
## 第一轮回来，哪一句变了？

想象两位工人交班。上一班已经把指针拨回了零。他能把事情办得很好，恰好也能把自己根据什么办好的痕迹消掉。下一班可能只须接手这台已经调准的机器，也可能要查它为什么偏过。**要保留多少，先看后来那个人还可能需要做什么，又能在什么时候接触什么。** 连“记一位够了”也必须把这一层说完整。

### 保留下来，谁能读到？

[第二篇论文《残差连接在这个世界的本质》](../papers/the-nature-of-residual-connections/paper-zh.md)把这次交班倒放了一遍。灯只报正负，1 和 3 最初都亮。同减 2 后，一灭一亮。按灯号各向零拨一格，分歧消失。只给下一班看终点，哪种猜想都一样。能留最后一次动作的方向，一位就把起点找回来了。

这里有两条可以带走的理。

- **什么写法能把眼下看不出的差向量原样带过去？** 在精确加法群中，固定读法 $C$，对所有同读数的 $x,y$ 有 $R(x)-R(y)=x-y$，当且仅当 $R(x)=x+F(C(x))$。只要求能这样表示，没要求实现里有一条专用的线。若只求还原起点，齿轮让 $x$ 变成 $2x$ 也能办到，尽管差向量已经变了。若读法保持加法，共同平移永远显不出这对差别。正负灯能，奇偶灯对相隔两格的整数不能。见 [ResidualReadout](../../formal/Dao/Learning/Neural/ResidualReadout.lean)。
- **一张记录补回了多少根据？** 固定有限来源、两种猜想 $P\ll Q$、确定的终点 $Y$ 和记录 $T$。把它们在原件、终点、终点连记录上的 KL 分别记为 $D_X,D_Y,D_{Y,T}$。由相对熵链式法则，[WriteTrace](../../formal/Dao/Analysis/Probability/WriteTrace.lean)给出

$$
D_X-D_Y=\sum_y P_Y(y)D_{\rm KL}(P_{T\mid y}\Vert Q_{T\mid y})+(D_X-D_{Y,T}).
$$

右边依次是交出记录能补回的部分和两者合看仍缺的部分。若原件的表示一一对应，知道终点和记录便能重建本次加上的量，且加法可右消，第二项为零。反方向有个分寸。**对一对猜想不丢证据，可能仍然分不清原件。** 固定一个处处有正概率的参照，逐个检验只押单一起点的猜想，全部不丢才等价于逐件可还原。这里接回了[相对熵论文](../papers/the-nature-of-kl-divergence/paper-zh.md)。

有六个起点的那张表最能说明读权。每个终点只剩两个可能，接手人觉得一位就够。可记录者只见自己的动作，三种动作两两都有撞上同一终点的可能，一位无论怎样写总会撞上一对。让他在中间一段多辨一次「是否段首」，写给下一班的仍然只有一位，就能逐件还原。原信道没加宽，写这位时可以依据的区别变了。[逐张核对所有写法](../papers/the-nature-of-residual-connections/verify_examples.py)。

<a id="memory"></a>
### 明天才知道要问什么，今天应当记哪一位？

[旧稿里先兆消失后仍须记住的那一位](MIND-ATTRACTORS-HISTORY.zh.md#network)，靠的是后来两处境可见输入相同、可活下来的动作互斥。旧稿没有给行动者一条及时回去看的路。把这件事单独改变，就能读出记忆与注意各自做了什么。

原件有两位。明天有人指定其中一位，要求原样答出。若准回看，只许查一个位置。

| 准在什么时候选位置 | 提前摘要至少几位 | 还须有什么 |
|---|---:|---|
| 听完问题再选 | 0 | 原件还在，按题查一位，赶得及用 |
| 听题前选 | 1 | 摘下左位，查右位，查回的一位另存到答题时 |
| 无权回看 | 2 | 四种原件都可能，任两种都有问题能把它们分开 |

只数提前摘要。早查还要保存回值，晚查还得有人保管原件。换成问两位的奇偶，**任何两份不同的原件都能找出一处区别**，可是给定四份候选，只查一次、事先不留摘要，就答不了。存左或存右都行，没有一种仍可用的摘要比两者都粗。

一般地，把留同一个摘要的原件放在一起。选位置时能看见的题目线索相同，就得选同一次查询。这次查询须对组内每份原件都许可。对每个仍可能被问到的问题，组内收到相同回复的原件都必须同答。这些条件也够用。**允许几种摘要，就要用这么多个合格的组盖住所有原件。** 见 [DelayedQuestion](../../formal/Dao/Analysis/Decision/DelayedQuestion.lean) 的 `capacityIffCover`。答案类型非空，题族、读法与权限已给定，要求确定地逐项答对，未计发现和执行读法的成本。两篇旧稿已由此改写[注意与压缩](../papers/nature-of-attention-and-compression/paper-zh.md#reread)和[智能与网络](../papers/what-is-intelligence-and-why-neural-networks-work/paper-zh.md)的相关判断。

<a id="feedback"></a>
### 两次都失败，究竟改的是哪一条？

回到[两个工人](REASON-AND-SIGNALS.zh.md#formation)。工具用途固定。甲看见堵塞位置，选一只盘。乙只见盘，选一把工具。两人各有两格记法，起初全选 0。失败时能改的人只翻转刚用的一格，改完要歇一轮。先让乙不能改，接连送来两件都要工具 1 的活。第三件要工具 0。

| 甲起初能改吗 | 前两件乙收到的盘 | 前两件乙拿的工具 | 成败 | 第三件实收盘 | 乙实际拿的工具 |
|---|---|---|---|---:|---:|
| 能 | 0、1 | 0、0 | 败、败 | 0 | 0 |
| 不能 | 0、0 | 0、0 | 败、败 | 0 | 1 |

第一次乙只能歇。第二次乙能够改了，两边同样失败，一边改了盘 1 的用法，另一边改了盘 0 的用法。到第三次，**以往的成绩、自己的动作和眼前的盘全一样，答案却不同。** 这里两条路都是正常来件。

这让一个本来很强的结果换了读法。[LearnedReading](../../formal/Dao/Alignment/Theory/TrayFeedback.lean) 证明，对每个已知的空表起点，另一个程序只凭完整成败史和当前实收盘，能对所有来件顺序逐次重现乙拿哪把工具。只给钟点与当前盘在某些起点就不够。若允许任意已知初表，这种重放恰在两种堵塞至少一种能做对、或两人起初能否改动相同的时候成立。

可是谁告诉了乙，甲一开始能不能改？不告诉，要求同一个程序接住两种空表开头，**当且仅当乙起初能改**才做得到。上表给出做不到的那一半。反过来乙起初能改时，首件成功便消掉时机差。若首件失败，第二、三件中至少成功一次，恰好说明甲起初不能改。在能判断以前，暂按甲能改来模拟也不会选错。重放者知道规则与乙的初态，这里没有比较计算代价。见 `unknownSenderIff`。

现在固定甲起初能改，重放者也知道。第二件照常送盘 1 或[把盘换成 0](../../formal/Dao/Alignment/Theory/TrayLearning.lean#L169)，便能重现表中乙看到的两种经历。若成败史已给，额外留一位跟盘有关的记忆，既有必要的例子，也有通用办法。记住「盘 0 现在拿哪把工具」。凭成败史和乙的初表，能算出乙何时能改、两格现在是否相同。合起来便能答任意下一盘，哪怕此前交付任意次被换过。若第二盘可能被换，又没有留下实收盘的区别，单看这两次成败就不知道该改哪一格。见 [`mustSeparate` 与 `oneBitSuffices`](../../formal/Dao/Alignment/Theory/TrayFeedback.lean#L228)。

这里解释了固定的局部改法怎样使盘第一次影响后来的工具选择，尚未解释这种改法怎样生出来。两人预先能分盘、记住各格、接收成败、翻转刚用的那格。若要研究可塑性本身的形成，下一次得让至少一项原先替他们备好的能力也有机会缺席。

<a id="evidence"></a>
### 让已有材料来裁决

| 回到什么材料 | 迫使我们改口的地方 | 还不能认定什么 |
|---|---|---|
| [PT2 原实验与事后对照](../../empirical/synthetic/pt2-revisit/README.zh.md) | 十二层普通组至少 15 个低于 0.4 仍存活。另一组全在门槛以上，57 个却崩溃。探针两端不可能同时可达。撤回直通必要的判断。 | 改接一个闲置坐标就能让探针过线而行动不变。原训练网络究竟响应哪一条可达线索仍未知。 |
| [三次旧稿交接](../../empirical/linguistic/return-to-source/README.zh.md) | 取数前锁定，原预计会遇到非重读不可的引文。可判的两处，为每个有标识的段落预摘开头至多 96 个归一化字符，两处也都找对。 | 两处问法早有来历。新链接不能充作独立新问题，没有测到真人是否来得及改。 |
| [面粉甲虫的十个单元](WHEN-A-DIFFERENCE-MATTERS.zh.md) | 已多读一期成虫，再允许用当期蛹数，指定拟合的样本内误差平方和每处还能减少至少 29.62%。只保留损失率分档而忘记品系对应，仍可保证 26.64%。 | 这条界来自旧档中同一单元的对应关系。没有证明同样成虫记录真的发生分叉，也没有检验新种群的预测。 |

<a id="next"></a>
## 第一轮结束时留下的两个问题

我们这次最容易犯的错，是把研究者知道的起点、可以重读的原件和能等到回复的时间，一齐算到了当事者身上。把它们逐一拿走，许多看似关于「智能有多强」的问题，就会变成**谁还有机会看见自己上一次究竟改了什么**。

原拟等一次真正的交接。已有[撤去提示后的交接方案](../../empirical/human/revision-handoff/README.md)现已以 `0` 条真人样本归档，改由自动化[机检遥测](../../empirical/mirror/machine-check-log-v1/RESULTS.md)替代（不测人类理解），故人类支线标为「**不做**」而非「待做」；下述新需求和检索方法的比较仍无独立前瞻检验，仅保留为归档设想。先留下原作者在不知道后人问题时实际保留的材料。等接手人自己提出新需要，固定双方可用的时间、权限和代价，先交出普通目录、摘录和按时回看的答案，追到首次不可逆使用前。若这些办法逐次做到了，收回必须另设一种注意机制的判断。若出现第一处不同，查那条记录是怎样形成、送达并改变了哪个选择，或为何错过。真实使用者愿不愿留下、准谁回查，也属于这段经历。

理论上还可以追问一个更早的问题。工人一开始能辨两只盘，连「刚才用的是哪一格」也已经知道。若先只让他收到共同的成败，什么局部相互作用能留下刚用过的痕迹，让迟来的失败只改那一处？让不记对象、只轮流改和按成败史模拟三种办法一起接受相同信息与等待代价。若它们也能逐次重现，就停在这里。若预先替工人标了该改哪一格，仍旧没有回答这一问。

<a id="change"></a>
## 同一次失败，为什么只改了这一处？（2026-12-21 收窄与重建）

> **旧版收窄。** 原第二轮论文（[paper-zh.md](../papers/learning-to-change/paper-zh.md) 第二至六节）及其 `Dao.Alignment.Theory` / `Dao.Alignment.Quarantined` 二值文件（[SwitchCapacity](../../formal/Dao/Alignment/Quarantined/SwitchCapacity.lean)、[ChangeEvidence](../../formal/Dao/Alignment/Quarantined/ChangeEvidence.lean)、[AnonymousFeedback](../../formal/Dao/Alignment/Theory/TrayFeedback.lean)、[ContactHistory](../../formal/Dao/Alignment/Quantitative/ContactHistory.lean) 等）固定来件 `010`、两位状态、无噪声，各文件已标明收窄或撤回（不删定理）。保留下来的是原问与 Sayegh 等数据的负结果。

**形式化翻译（已知框架，非新数学）。** [EligibilitySNR](../../formal/Dao/Analysis/Dynamics/EligibilitySNR.lean)（Mathlib 层，全称量化于 $K,k,p,d$，零 `sorry`）将「每格要留几种状态、为何必须遗忘、任务切换的遗忘下界」翻译为已知理论（匹配滤波 North 1943；三因素/节点扰动方差 Werfel–Xie–Seung 2005；二次遗忘–可塑权衡 Anderson–Duffin 1969 / Kirkpatrick 2017 / Farajtabar 2020）：对线性资格迹 $h$ 与延迟分布 $p$，`snrLe`/`snrMatched` 给出 $\mathrm{SNR}\le(\sum p^2)/D$；$k$ 态局部记忆受子空间投影能量所限（`stateBound`、`bessel`）；**遗忘（$\gamma<1$）仅对一态指数迹是必需的**（`decayingTraceBound`、`geometricTraceOptimum` 在 $\gamma^2=\tau/(\tau+1)$ 达 $\tau^\tau/(\tau+1)^{\tau+1}$）；旧任务极小点处的二阶遗忘下界由 `forgettingCurvature` 与 `zeroJointExcessIff` 刻画。

**噪声神经网络实证（`author-built`，`Exp 1` 诚实判负）。** 见 [rediscovering-rigor-v1/RESULTS.md](../../empirical/synthetic/rediscovering-rigor-v1/RESULTS.md)（确定性 CPU，零 GPU）：
- **Part 1A（纯 SGD 精确零 KL 见证 `M_RescaledReLU`，10 种子）**：缩放 $\alpha\in\{0.25,1.0,4.0\}$ 时 `max_passive_kl = 0.0`，eNTK（`3855` vs `22363/19357`）与任务无关微探针 `P3`（`0.760` vs `7.054/7.508`）分开，`steps_to_85` 快 `3.3×`（`62.7→19.0`）；但 40 轮终值准确率差 `0.0185 < 0.05`，按冻结规则判 `SANITY_CHECK_WEAK`。
- **Part 1B（`load_digits` 噪声 4 类反转，20 留出种子）：`F4a DEFEATED`、`F4b DEFEATED`**。普通 L2 基线 `B1_L2`（`0.9782`、`38.0` 步）打平或胜过 `M_Plastic_CBP`（`0.9771`、`38.0` 步，$p_{\mathrm{acc}}=0.834$）与 `M_Plastic_SnP`（`0.9757`、`40.85` 步）；不看第二阶段标签的 `P3` AUROC `0.4455` 弱于无参数更新的 `P1`（`0.5088`，$p=0.7345$；该组 `P0_passive_kl` 在 `0.135–0.162`，且所有臂均达 `97%+`，未出现持续坍缩区）。依停机规则结案，不调参重跑。

<a id="roles"></a>
## 两处都听见了，为什么能分开改？（2026-12-21 撤回与重建）

> **旧版撤回。** 原第三轮论文（[paper-zh.md](../papers/how-roles-form/paper-zh.md) 第二至六节）及其 `Dao.Alignment.Theory` 零余量二值构造（[PairErasure](../../formal/Dao/Alignment/Quarantined/PairErasure.lean)、[PhasedCopy](../../formal/Dao/Alignment/Quarantined/PhasedCopy.lean)、[FormedSwitch](../../formal/Dao/Alignment/Quarantined/FormedSwitch.lean)、[SharedPulse](../../formal/Dao/Alignment/Quarantined/SharedPulse.lean)、[LocalOverwrite](../../formal/Dao/Alignment/Quarantined/LocalOverwrite.lean)、[LastReading](../../formal/Dao/Alignment/Quarantined/LastReading.lean) 等）均已标明撤回或收窄，撤回「由共同脉冲解释分工形成」的读法（仅保留 $k$ 角色冲突图着色的组合形状）。

**形式化翻译（已知框架，非新数学）。** [SymmetrySplitting](../../formal/Dao/Learning/Neural/SymmetrySplitting.lean)（Mathlib 层，任意实向量空间 $V$、$m\ge 2$，零 `sorry`）将问题翻译为已知的置换对称鞍点理论（Saad–Solla 1995；Fukumizu–Amari 2000；Saxe 等 2014；Werfel–Xie–Seung 2005）：全同对称点上的二阶变分精确分解为齐同项与零和横向项（`blockIdentity`、`transversePosIff`、`transverseBreakIff`）；平均集成平方损失沿零和方向精确抵消高斯–牛顿项，横向曲率纯为 $M=\frac{1}{m}\mathbb{E}[r\nabla^2\phi]$（`gaussNewtonCancels`、`noBreakWithoutCurvature`）；共同噪声与置换等变更新严格保持对角线不变（`equivariantKeepsDiagonal`、`commonNoiseKeepsDiagonal`），唯有私有噪声可在 $\gamma<\gamma_c$（$\gamma_c=-\lambda_{\min}(M(\gamma_c))$）时打破精确对称起点。

**广播标量节点扰动实证（`author-built`，`Exp 2`）。** 见 [RESULTS.md](../../empirical/synthetic/rediscovering-rigor-v1/RESULTS.md)（10 留出种子 × 4 条件）：
- **`F5crit`：`SUPPORTED`（绝对阈值与 $1/m$ 标度成立，$\rho$ 轴单调性未分辨）**。无反传的 `private_np` 在全部 4 条件下命中训练前算出的 $\gamma_c$（误差 `2.03%–20.57%`，`m=2→3` 排序零违例），`common_np` 离散度严格为 `0.0`。但 **$\rho$ 轴单调性未分辨**：$\rho=0\to 0.5$ 时理论 $\gamma_c$ 仅升 `+3.3%`（低于 `25%` 预登记间距），实测 $\hat\gamma$ 反而降 `-16.2% / -14.1%`。
- **`DE-16` 与 `F5b` 边界**：确定性 `51:49` 微偏 `tinybias_gd` 命中同一 $\gamma_c$（误差 `6.7%–21.8%`），说明相变由横向失稳决定。局部偏移重学收益 **`F5b DEFEATED`**（未动类保持率 `private_np` `0.8283` vs `common_np` `0.8316`，$p=0.952$）：权重分化并不自动等价于抗干扰模块化重学。

<a id="beyond"></a>
## 回到归一化×残差与注意力（第六轮边界检验，2026-12-21）

延续总问中的「抽象不必删减世界」与「被留存却不再被注意」两条线索，在 [AttentionAndICL](../../formal/Dao/Learning/Neural/AttentionAndICL.lean)（§6）与 [rediscovering-rigor-v1](../../empirical/synthetic/rediscovering-rigor-v1/RESULTS.md) 完成了两组 `author-built` 边界检验（均不改写 `docs/LOOP.md`）：

- **归一化 × 残差（`Exp 3A`，8 维正交干扰子空间，$L\in\{4,8,12\}$，10 种子）**：接续并清理 `pt2-revisit` 的流形外探针问题。在 $L=12$、第一阶段主任务准确率打平（`0.9692` vs `0.9701`）时，冻结主干后的流形内因果遮蔽准确率上 `PreNorm_Residual` 胜过无归一化 `Unconstrained_ResNet`（`0.8430` vs `0.7994`，`+4.36 pp`，`10/10` 种子全胜，Wilcoxon $p=0.000977$，主任务附带翻转仅 `0.0069` vs `0.0052`，**`F3A2 SUPPORTED`**），亦胜过 `PostNorm_Residual`（`0.7519`，`+9.11 pp`，`F3A1 PRENORM_BETTER`）；无残差 `Plain_NormMLP` 将 8 维干扰彻底抹平（`R²_mlp = -0.0043`，遮蔽 `0.4989`，`plain_erasure CONFIRMED`）；全部架构 `DE-22` `readable_not_controllable = False`。
- **注意力饱和与「静默遗忘」（`AttentionAndICL` §6 + `Exp 3B`）**：在已有 softmax 饱和理论（非新数学）上，[AttentionAndICL](../../formal/Dao/Learning/Neural/AttentionAndICL.lean) 的 `singleWinnerAttentionGradBound`、`singleWinnerWakeupStepBound` 与 `singleWinnerDiscreteGDWakeupWall` 在**单胜者主导**前提下给出离散梯度下降唤醒步数下界 $e^{\beta\Delta_T}\ge e^{\beta\Delta_0}-T\eta\beta^2 C_n$。但端到端 2 层因果 Transformer 实证（`Exp 3B`，两阶段，Phase B 含 0% 稀有规则，10 种子）对「纯路由静默遗忘」**诚实判负（`silent_forgetting DEFEATED`）**：第 1800 步时稀有规则准确率由 `0.9990` 跌至 `0.0008`（`DE-17: 4/5111/0/5`），因果移植 Phase A 注意力权重仅拉回至 `0.0035`（`+0.0027`，$p=0.0328$；中段第 600 步峰值仅 `+0.1184`，`B2_temp` 拉回 `6.98%`），说明端到端训练中下游 `W_V`/MLP 覆盖已将旧回路一并抹除，而非单纯「信息完好却未被注意」。

> **总检视。** 上述重建表明：把原问放回连续、有噪声的真实数学与训练网络后，既有立得住的边界（`Exp 3A` 的 Pre-Norm×残差保留与 `Exp 2` 的横向失稳阈值 $\gamma_c$），也有必须当场收回的过强设想（`Exp 1` 持续反转不胜 L2、`Exp 2` 分化不自动抗干扰、`Exp 3B` 端到端遗忘并非纯路由饥饿）。

<a id="closure"></a>
## 阶段收口与保留线索（2026-12-21）

经 Ren 确认，本轮「重新发现基本概念」基础探路按**方案 1 干净收口**：

- **本轮收口**：第四、五轮旧玩具的 16 个 Lean 文件与两篇旧稿已按保留原问、明示收窄或撤回的原则完成标注（零删文件），三条已知连续理论的 Mathlib 形式化（[EligibilitySNR](../../formal/Dao/Analysis/Dynamics/EligibilitySNR.lean)、[SymmetrySplitting](../../formal/Dao/Learning/Neural/SymmetrySplitting.lean)、[AttentionAndICL](../../formal/Dao/Learning/Neural/AttentionAndICL.lean) §6）与四项冻结确定性 CPU 检验（[rediscovering-rigor-v1](../../empirical/synthetic/rediscovering-rigor-v1/RESULTS.md)）已并入本地 `main`，且不记入 [`docs/LOOP.md`](../LOOP.md) 对齐主账。研究重心正式转回尚未关闭的对齐主线债务（`L5` II-B、`L10`、`L11`）。
- **明确关闭、不再续做的四条 `DE-14` 局部修补路线**：
  1. 不为 `Exp 3B` 补写事后「双时间尺度静默遗忘」补丁（第 300/600 步记录已表明下游 `W_V`/MLP 覆盖从早期起即占主导）；
  2. 不重跑 50 轮切换的 `Exp 1` 合成持续学习基准（仅复现已有 Dohare 2024 / Lyle 2023 文献，不回答新问题）；
  3. 不再对 `Exp 3A` 做额外的 `load_digits` 宽深扫描；
  4. 不开 `T7.1`（Feedback Alignment）或 Superposition/Welch 的新 Lean 扩壳证明。

以下两条非玩具的后续线索**只作留档备查**，未经 Ren 另行授权不启动：

- **保留线索 A（原方案 2 · 真实大模型 `L9` 机理桥，需付费 GPU 授权）**：复用 `empirical/llm/shared-latent-anchored-erasure-v2` 框架，在开源预训练模型（`Qwen2.5` / `OLMo-2`）的 LoRA 安全拒答退化过程中，检验预训练权重的惯性是否使早段存在真实的「注意力路由抢救窗」（对比 `Exp 3B` 从零训练时的同步 `W_V`/MLP 擦除）。证伪门槛：在任意检查点 $t\in\{50,100,200,500\}$ 移植基座注意力权重后，若拒答恢复 `< +0.20` 或不胜过推理期温度缩放 `B2_temp` 与随机注意力头移植对照，即判 `DEFEATED` 并停手。预算估计 `~$3–$8 USD`，须先获 Ren 明确支出授权。
- **保留线索 B（原方案 3 · `$0` 单次广播标量无监督门控检验 + 2 分钟无穷小 $\gamma_c(\rho)$ 核对）**：纯纸笔加本地确定性 CPU（`≤ 30 min`，**不写新 Lean**），直面 `Exp 2 F5b` 与 `Exp 3B` 共同揭出的「对称破缺 $\neq$ 模块化梯度隔离」缺口。检验在无任务标签、纯广播标量反馈下，无监督输入门控能否避免塌缩到单一专家并在 `F5b` 局部偏移保持上胜过 `common_np` / `B1_L2`；同时以无穷小离散度增长率核对 `Exp 2` 中 $\rho$ 轴有限振幅偏移。证伪门槛：若门控塌缩为单专家，或 Regime B 保持率未能较 `common_np` / `B1_L2` 提升 `≥ +0.05`（$p<0.01$，10 种子），即判 `DEFEATED` 并一次停手，不计入 `docs/LOOP.md`。
