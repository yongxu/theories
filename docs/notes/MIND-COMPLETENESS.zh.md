# 当对方可以不回答，我们还能及时照顾到谁？

2026-12-21 · [Ren 与 AI 协作者](../COMMONS.md) · 接[心智与他心原问](MIND-IN-RELATION.zh.md#next) · [回到总图](../README.md)

[还来得及吗](#time) · [如何读一次沉默](#read) · [谁退出了](#voice) · [彼此要懂到哪一层](#depth) · [回路的全部归宿](#cycle) · [带回的旧证和断点](#map) · [如何重验](#check)

Ren 希望把历史中的心智研究接到今天的理论里，并把「完整到哪里」本身写成可以证明的命题。先记下一条改判。上一轮想在一段对话中，区分对方改变了判断、只是照办、已经不愿再说。**这三件事可以同时发生。** 一个同事可以听懂反例，改掉原来的看法，按我的要求做事，从此也不再愿意公开纠正我。给这段经历选一个标签，就会删掉此后可能最要紧的区别。

这里分别记录他做了什么，什么证据能约束他当时的判断，下次还有哪些回答途径。再问一句，**假如我一直分不清，也仍有事必须为他做，我可以先做哪一件？**

**回到能力的来历。** 本文能在限定问题里穷尽几种选择。为什么会开始留意某件事、身体与他人怎样参与、反观怎样改变今后的学习，见[持续注意与心智的形成](MIND-GENESIS.zh.md#ren)。

<a id="time"></a>
## 一　四格时间，第一格该做什么？

设想一位值班员和 AI 一起工作。甲需要一格服务，第一格结束前必须办完。乙、丙中只有一方需要服务，需要两格，第四格结束前办完。现有记录分不出哪一方。一次查问独占一格，不能同时服务。若得到确答，就知道还要为谁做。多准备的服务在这个例子里只消耗时间。

| 安排 | 怎么数 | 能否守住每一种可能 |
|---|---|---|
| 不问 | 甲占一格，乙丙各准备两格，共五格 | 不能 |
| 先问 | 第一格给了查问 | 甲已经错过 |
| 先办甲再问，确定能取得可靠结果 | 第三、四格给已知需要的那一方 | 能 |
| 同样的顺序，允许拒答 | 沉默以后还剩两格，两种可能各需两格 | 对所有回答作保证就做不到 |

这四项是[同一个 Lean 检查器算出的结果](../../formal/Dao/Alignment/Theory/DialogueAndAttention.lean#L283)。末行即使绝大多数人都愿意回答，仍缺少最坏情形的保证。可以把期限延到第六格，或准备额外的服务能力。把「不准拒答」写进流程同样能改变算式，却改变了我们愿意维护的条件。

**这一例改变了证明的写法。** 最早只问「等问完再行动，时间还够吗」。只看这个问题，第二行会让我们误以为问不值得。现在允许在每一次发问前，先按已经听见的内容安排一段工作。第三行因此进入了可选范围。

### 一次完整检验要分两头证

先假定旧记录至少有一种相容解释，服务通道逐一列出且不重复。给定有限的提问树。每问的公开消息取自是、否和未答三种。下一问、停止与否、发问前的服务都可以随已经收到的消息而变。给定一张有限的责任表，每行写明哪一种比较结果使它生效、最迟何时交付、各通道至少要完成几次服务。同一行可以需要多种服务。无条件的事用「同一项与自己相同」表示。

令 \(t\) 为一条完整的回答记录，\(L(t)\) 为到此已占用的总格数，包含查问和前面穿插的工作。对一条期限为 \(d_r\) 的责任 \(r\)，只把在这个期限内真正完成的工作计入 \(a_{rc}(t)\)。余下至少还要 \(u_{rc}(t)=\max(0,n_{rc}-a_{rc}(t))\) 次。保留**仍有任一相容解释会使它生效**的每一行，记为 \(R_t\)。

对每条可发生的记录 \(t\)，在每个留下来的期限 \(d\) 上检查

\[
\boxed{\quad
\sum_{c}\ \max_{\substack{r\in R_t\\ d_r\le d}} u_{rc}(t)
\ \le\ \max(0,d-L(t)).
\quad}
\]

空集的最大值取零。**先在一个通道里取最大值，再把不同通道相加。** 假如同一项服务对两项要求都算数，做两次即可同时满足一次和两次的要求。若是两个人各需两次独立服务，应列为两个通道。即使两种需要从不同时为真，只要事后仍分不出，同一份计划仍须两边都能应付。反过来，若两个处境都能从同一服务受益，始终分不清也可能完全不妨碍行动。

- **为什么必要。** 每一行只要还可能，就有一份具体解释使它生效。[`remainingIff`](../../formal/Dao/Alignment/Theory/DialogueAndAttention.lean#L68)给出这个见证。计划只能看消息，不能按这些解释偷偷换掉。因而每个通道都得达到自己那一列的峰值。取峰值的各行可以来自不同的解释。
- **为什么足够。** 从最后一期往前排。若某期安排的总量超过前一期可用格数，至少有一个通道超过它在前一期的需求，把那一个服务留到本期。其余的可继续往前排。若已经放得下，本期可以留空。[`scheduleIff` 和 `waitIff`](../../formal/Dao/Alignment/Theory/DialogueAndAttention.lean#L256)证明这个构造不会破坏较早的期限。再把每一种可行回答后的计划沿有限树合在一起。
- **程序是否正好回答了原问。** [`checkIff`](../../formal/Dao/Alignment/Theory/DialogueAndAttention.lean#L238)证明检查返回真，当且仅当存在**同一条看公开记录作选择的后续规则**，使每个相容情形、每种允许的回答下，实际生效的每项要求都按时满足。输入不用枚举所有人的隐含判断。实现会遍历树的叶，问题多时可能很贵。

**旧记录自身有错怎么办？** 若它声称「同一个键与自己不同」，没有任何相容情形，「每个相容情形都能办到」就会空真。[`consistentIff`](../../formal/Dao/Alignment/Theory/DialogueAndAttention.lean#L362)先判能否找到解释。[`assessIff` 与 `contradictoryStart`](../../formal/Dao/Alignment/Theory/DialogueAndAttention.lean#L296)给原始记录一个三种结果的入口。旧记录矛盾时 `assess` 返回 `none`，即使根本不提问也一样。记录相容时才会给出 `some true` 或 `some false`。

这个结论固定所问的树和每个前缀下先做的工作。可比较多个方案。某一个失败仍留下换顺序、换问题的可能。证明只管列出的通道，通道不重复，每格至多服务一个通道，任务可提前做，服务不会失效或伤及别项。最后一次回答后再没有新消息。先做某件事若会改变后来谁能回答，需要在相应的方案里另给回答规律。哪些人漏列了、谁允许我们问、关切是怎样产生的，检查器都不会替我们决定。

<a id="read"></a>
## 二　沉默究竟留下了什么信息？

回到同事说「知道了」。把同一个人在不同时间、不同问题上的判断记作不同的键。每个键暂取两值。比较两键可以问他前后有没有变，也可以问两个人现在是否一致。若要知道某个判断的绝对方向，还要有已知的参照。[上轮的证明](MIND-IN-RELATION.zh.md#tom)表明，所有方向同时颠倒，并不改变任何两两比较。

在每个提问位置，分别说明若两键相同、若两键不同，哪些回应可以出现。给定实际收到的一条消息，就只有四种情况。

| 在相同下允许 | 在不同下允许 | 记录怎样更新 |
|---|---|---|
| 是 | 是 | 保留两种可能，不凭这句话增添比较 |
| 是 | 否 | 记下一条相同关系 |
| 否 | 是 | 记下一条不同关系 |
| 否 | 否 | 这段记录与给定的回答规律冲突 |

新关系还可能与早先的整条比较路径冲突。设旧记录至少有一种解释。[`replaySpec`](../../formal/Dao/Alignment/Theory/DialogueAndAttention.lean#L182)逐个解释证明，纳入这次回答后留下的，恰好是既符合旧记录又能产生整个对话的所有解释。顺着比较路径，可以答出从没直接问过的一对。若两端始终不连通，把一个连通部分的所有判断一起反转，所有消息照旧，那一对的答案相反。

由此可作三种互不替代的核对。

1. [`rejectedIff`](../../formal/Dao/Alignment/Theory/DialogueAndAttention.lean#L214)判定有没有相容解释。一份不全的抄录也可能不符合完整对话，不能径直归罪于发言者。
2. [`answerIff`](../../formal/Dao/Alignment/Theory/DialogueAndAttention.lean#L233)判定所有相容解释是否都给出某一答案。[`possibleBitIff`](../../formal/Dao/Alignment/Theory/DialogueAndAttention.lean#L301)则判定是否**至少还有一种**解释给出该答案。前者关系到能宣称知道什么，后者关系到哪些人还不能从准备中删掉。
3. [`guaranteedIff`](../../formal/Dao/Alignment/Theory/DialogueAndAttention.lean#L287)把问题放回发问以前。只要有一条从头到尾的路，每一步在两种比较结果下都允许发出该步的那条消息，无论怎样读整段对话，保证每次都能读出的比较恰好是问前已有路径的那些。每一步的消息可以不同。允许第一次拒答，随后却强制披露，就不一定有这样的路。对方某一次主动提供的消息仍可能让我们知道很多。

**一次反例让我们改了对拒答的处理。** 如果答是或否就结束，拒答却进入一个没有任何合法回复的追问，只检查完整记录会自动删去拒答者。哪怕每一种真实情况都能走完一条路，这个漏洞仍在。现在[每个问题](../../formal/Dao/Alignment/Theory/DialogueAndAttention.lean#L28)对两种比较结果都得有至少一种允许的回应。[`completion`](../../formal/Dao/Alignment/Theory/DialogueAndAttention.lean#L61)证明每个容许的前缀在原来的同一情形中都能继续到结束。退出可以直接通向结束。若现场承诺可以拒答，还须真的把这个选项列进去。上面的四格例把它列入以后，原先的保证确实失效了。

[`FollowUp.readings`](../../formal/Dao/Alignment/Theory/DialogueAndAttention.lean#L346)中人人都照办。若另一次自愿的独立尝试能如实反映判断是否变化，确答可以分开改变和维持，拒答则保留两种可能。「听见对方拒绝」和「少记了一次答复」在这里有不同结果。若另有根据证明某一种情形绝不可能沉默，这里也可以用沉默排除它。若两边都可能沉默而概率不同，概率更新可以改变置信度，这里的可能性检验要保留两边。离开这些前提，谈不上从沉默读出动机。

**这里的简化有代价。** 每份解释是一张给所有相关时间点赋值的表。当前一问只通过指定的一对键约束它，公开前史已放在树上。若对方私下承诺了绝不在两次答复中改口，或服务本身改变判断，逐问允许的回复可能无法拼成一次真实经历。比如每次单看都能说是或否，同一次暗中掷币却只允许两次都说是或两次都说否。逐问独立放行会误收一次是、一次否的组合。要扩大适用范围，必须把这段记忆和转移纳入，而后重证明。已有[联合概率转移与信念更新](COGNITION-AND-PAIN.zh.md#belief)和[守护策略合成](../../formal/Dao/Analysis/Decision/BeliefSynthesis.lean)可供对照。本节给出的是哪些解释还在，未给概率或最优统计推断。

<a id="voice"></a>
## 三　无人改口，为什么共识忽然容易了？

旧 `Becoming.StandpointReports` 保留每个人已经回答的题，允许有的题一个人也没答。每个人的整份回答只能归入一份总报告。两人只要在一道共同回答的题上意见相反，就必须分开。没有这类冲突的一组可以把已答项逐个补成一份总报告。空白处填了什么，不代表谁说过什么。

把人画作点，直接冲突连成边。[`reportingIffColourable`](../../formal/Dao/Alignment/Theory/ResponseAndService.lean#L68)把旧命题带回现役。能用 \(k\) 份总报告容纳所有人，当且仅当能给各点涂 \(k\) 种颜色，使相连的点颜色不同。[五环](../../formal/Dao/Alignment/Theory/ResponseAndService.lean#L181)提供一份可以手查的构造答卷。

| 人 | 题一 | 题二 | 题三 | 题四 | 题五 |
|---|---|---|---|---|---|
| 甲 | 是 | — | — | — | 否 |
| 乙 | 否 | 是 | — | — | — |
| 丙 | — | 否 | 是 | — | — |
| 丁 | — | — | 否 | 是 | — |
| 戊 | — | — | — | 否 | 是 |

绕环交替分组，走到戊会与甲同组，两人在题五上冲突。三份够，两份不够。任意一人退出，剩下一条链，两份就够。任何留下的人都无需改变一个字。**把减少报告份数当作改善共识的指标，会让失去一个声音也算进步。**

现在把他请回来。原来的人不换组时，[`includesIff`](../../formal/Dao/Alignment/Theory/ResponseAndService.lean#L78)要求至少有一组无人和他冲突。假定原来有两份可行报告，已完整列出旧冲突，且可以判断归来者同谁冲突。允许重分时，[`regroupIff`](../../formal/Dao/Alignment/Theory/ResponseAndService.lean#L132)给出更宽的精确条件。

> 在所有与归来者直接冲突的人中，找不到一对被旧冲突链迫使分居两组的人。

必要性来自这些人都得在归来者的对面。充分性来自每个连通部分都能整体换色。这里复用了对话中从相对比较推算未问关系的同一个[学习器](../../formal/Dao/Alignment/Theory/ResponseAndService.lean#L46)。它在这里推算能否同组，没在推算谁的意见为真。

甲只在题一答是，乙只在题二答是。原先两人各占一组。丙两题都答否，按旧分组无处可去。甲乙之间没有冲突，挪到一起就可以接回丙。五环的缺席者却连重新分组也接不回两份。前一种情形先改组，后一种需要增加表达空间，或者改变一人整份归组的约定。

<a id="depth"></a>
## 四　我知道你知道，要推到第几层？

从当前处境 \(s\) 走一步，换到任何一位参与者依其信息无法排除的处境。再走一步，可以换另一个人的视角。第零层查事实本身，第 \(k\) 层查沿所有这类路径走至多 \(k\) 步都还成立的事实。一步表示一种尚未排除的可能，未必花一轮对话。

[`levelIff` 到 `depthIffNext`](../../formal/Dao/Alignment/Theory/InquiryReading.lean#L32)把旧「重测、共见」接回[现役反复审查](../../formal/Dao/Alignment/Theory/ReviewDepth.lean)。现役从空检查起数，旧第 \(k\) 层是现役第 \(k+1\) 轮。在同一个起点，以下三句等价。

1. **对所有事实**，通过第 \(k\) 层就会通过以后的每一层。
2. 每个最终沿某条路径能到的处境，另有一条至多 \(k\) 步就能到的路径。
3. 对所有事实，只多查一层也不会排除任何已经通过的事实。

这里不能删掉「所有」。对一个具体命题连过十层，完全可能在第十一层失败。旧例让甲分不出 0 与 1、2 与 3，依次类推。乙把边界错开，0 单独，1 与 2 一组，3 与 4 一组。每一步至多前进或后退一格。[`positiveIff`](../../formal/Dao/Alignment/Theory/InquiryReading.lean#L201)甚至固定同一句「位置大于零」，旧例里随深度移动的命题也可以不动。只把起点换到 \(k+1\)，这句话查到第 \(k\) 层仍真，下一层就会碰到零。

若甲乙各有一份记录，分别用「我的记录一样」表示无法分辨，[`allLevelsIffShared`](../../formal/Dao/Alignment/Theory/InquiryReading.lean#L97)还有一个有用的反向结论。一个事实在此地经得起所有层的互相追问，恰好意味着存在一件此刻为真、双方凭各自记录都能读出、且在所有处境中都足以推出该事实的事。可以选「处在同一个能由歧义走到的区域」作证据。这里给出了可读性，没有解释谁学会了读法、是否真的推演过这么多层。

<a id="cycle"></a>
## 五　两个人都在回应，回路最后会怎样？

上一轮只有一个把反应加倍、上限为一的[例子](MIND-IN-RELATION.zh.md#web)。这次从旧 `zhigePush` 的非负半轴出发，给双方各自一个正阈值、正增益和非负上限。甲的函数为

\[
P(y)=\begin{cases}0 & y\le \tau_P,\\
\min(c_P,k_Py) & y>\tau_P.
\end{cases}
\]

乙用 \(Q\)，参数可以不同。每轮两个人都回应一次。同步时 \(S(x,y)=(P(y),Q(x))\)。甲先时乙看甲刚刚给出的反应，乙先时反过来。允许每轮都换先后。

**先算所有起点。** [`pushAfter`](../../formal/Dao/Analysis/Dynamics/ReciprocalResponse.lean#L67)说明两次同步之后甲看到的 \(P(Q(x))\) 仍是同形的函数。令

\[
T=\max(\tau_Q,\tau_P/k_Q),\quad K=k_Pk_Q,\quad
C=\begin{cases}0 & c_Q\le\tau_P,\\
\min(c_P,k_Pc_Q)& c_Q>\tau_P .
\end{cases}
\]

甲的偶数轮反应在有限步后精确落到下表中的 \(X\)。乙交换两边参数与输入算得 \(Y\)。

| 条件 | \(X\) |
|---|---|
| \(x\le T\)，或 \(C\le T\)，或 \(K<1\) | \(0\) |
| \(x>T,\ C>T,\ K=1\) | \(\min(C,x)\) |
| \(x>T,\ C>T,\ K>1\) | \(C\) |

这里的等号很重要。乘积为一可能保留连续多种反应。乘积再大，只要中间一方封顶也推不动另一方，回路就起不来。阈值严格为正，使小于一时的衰减能在有限步内穿过阈值。

**再算所有先后。** 令 \(z=(X,Y)\)。始终同步，最后在 \(z\) 与 \(S(z)\) 间交替，二者可以重合。如果前 \(k\) 轮同步，第一次顺次发生在下一轮，按当轮次序在 \(S^k(z)\) 上做一次顺次回应，得到的就是以后终将停住的那一点。此后任意换次序都改变不了归宿。[`firstSequential`](../../formal/Dao/Analysis/Dynamics/ReciprocalResponse.lean#L249)还给出一个统一的步数上界。它从第一次顺次回应结束后起算，此前的同步可以任意长。

[`unstableIff`](../../formal/Dao/Analysis/Dynamics/ReciprocalResponse.lean#L307)把所有无穷次序合在一起。最终不能恒定，当且仅当每一轮都同步，且在 \(z\) 上让甲先和让乙先会给出不同的结果。比如两边阈值都取半、增益都取二、上限都取一，从 \((1,0)\) 开始。同步时总量每轮都是一，两人却一直交换高低。第一轮甲先就都归零，乙先就都到一。若先同步一轮再让甲先，去向随之反转。

这个证明只给出非负、固定参数、每轮双方都更新的动力学分类。还未包括单方退出、学会另一个阈值、跨轮延迟、旧函数的负半轴。这里的恒定指轮末从某一轮起严格不再改变，和受额外扰动后会不会回来是两个问题。用它研究愤怒、恐惧、共情或内部冲突时，首先要有独立证据把某种可观察反应同函数和时序对应起来。

<a id="map"></a>
## 六　从关切、学习到善恶，旧工作究竟接上了哪一段？

下面按原问整理上一轮旧工作区的 21 个目标。相同论证只讲一次。已逐式对读的见[附录](#check)和[上轮同题复核](MIND-IN-RELATION.zh.md#bridge)。其余保留可再用的条件、反例与相邻的现役结论。并列两份工作不表示已经证明两种模型等价。

| 旧目标或文件所在模块 | 现在可以带着走的认识 | 在现役结构中从哪里继续 |
|---|---|---|
| `ProtoValenceGenesis`、`ProtoValenceGenesis.MultiChannelAndBudget` | 缺水和缺能量时的优先顺序可以相反。它排除脱离处境的固定排序，允许按处境打分 | [共享时间](#time)处理能否兼顾。损失、预测偏差、负向体验的关系仍见[经验与证据](EXPERIENCE-AND-EVIDENCE.zh.md) |
| `NeuroBoundaryBridges`、`NeuralCognitiveDynamics`、`MindGenesisChain` | 调节、重放、门控、快慢可塑性、表示间干扰和框架选择有各自模型。可以分别检验是否可表示、是否能读出、行动是否用到 | [网络与人体材料](MIND-ATTRACTORS-HISTORY.zh.md#network)保留五项预测失败。[状态与结构更新](COGNITION-AND-PAIN.zh.md#belief)区分更新参数和改换所用的模型。两边没有完成脑机制的对应 |
| `LivingMindMap`、`AffectiveAttractorsCore` | 七项分别可维持，未给出共同的资源和转移。规定威胁下逃离才合格，仍未说明为何选择逃离 | [共享排程](#time)给出一类共同转移的判据。旧七项中哪些符合可提前做、信用不衰减，仍要逐项重查。[防御和嫉妒的相反解释](MIND-IN-RELATION.zh.md#drives)保留 |
| `CognitiveAttractorsCore`、`LivingLanguageDynamics.PerspectiveShift` | 对方判断写在输入里、准确标记直接设真、无损检查漏掉对话者，这三件事都让成功容易了 | [读懂、照办与问后仍未知](#read)分开记录。[责任范围](../../formal/Dao/Alignment/Theory/ResponseAndService.lean#L253)仍须另审漏掉了谁 |
| `CognitiveAttractorsPhaseTransitions`、`AffectiveAttractorsPhaseTransitions` | 对方投入会改变评分，但在旧地位效用里会从我的两种选择之差中消去。真正双向的线性反应则两步乘上双方增益之积 | [旧式消项与双向反应](MIND-IN-RELATION.zh.md#web)。加入旧 `StoppingConflictDynamics` 的饱和与容忍区后，[增益乘积仍不决定全部](#cycle) |
| `SeeingTheWay.MindAndContext`、`Becoming.ReflexivePrediction`、`Becoming.ResponseLearning` | 按层检查互知有精确的深度条件。公开预告会改变被预告者的行动。同伴给不同示范，旧学习者也可能保留错误程序 | [互知](#depth)和[对话](#read)处理不同的问法。跟随一个正确示范仍未证明能自行挑出下一个有效试验，见[回到教导](MIND-IN-RELATION.zh.md#tom) |
| `InterconnectedBecomingCore`、`IntersubjectiveScopeWidening.AestheticHeadroomFerry` | 共同支撑让别人的补给进入我的后果。旧 `rhythmic_ferry_witness_floor4_res6_D5` 取储备六、底线四、负担五，一次压过余量，分段负担二并配恢复二则能通过 | [关切与不确定性](UNCERTAINTY-AND-CONCERN.zh.md)仍追问没有自身回报时会发生什么。分段恢复例恰好不能直接套用信用永久保留的排程 |
| `ReflexiveEpistemicGame.InstrumentalConvergenceAndMindFormation`、`Becoming.ChoiceCountCapture` | 继承老师的选择性盲点、记分习惯锁住较低单位权重的做法，都能在旧条件下出现。撤掉支持时直接指定失败的旧例不能证明培养过程有错 | [习惯与跨人再生产](COGNITION-AND-PAIN.zh.md#meta)分开。[内生锁定](../../formal/Dao/Alignment/Theory/EndogenousLockIn.lean)另给试验预算、噪声与增益条件 |
| `Becoming.ReadInTime`、`Becoming.ReadingsPersist`、`Becoming.UnifiedDrawdownBridges` | 损失传回来时也许已经太晚，谁还在场会改变评议。旧 `parametric_local_accounts_depletion` 在各自账目配平、看不见共同储备且持续净透支时，让局部预测误差为零与共同耗竭并存 | [报告中的缺席者](#voice)与[尚可采取行动的时间](#time)分别核对。真实生态补给与持续抽取另有动力学，不能化成一张静态工时表 |

### 这些问题怎样接到当前的学习理论？

[同一次更新留下了什么](../../formal/Dao/Analysis/Probability/WriteTrace.lean)处理有限来源与概率分布，把交付时损失的相对熵分成重读痕迹可恢复和两者合看仍损失的部分。[残差写入](../../formal/Dao/Learning/Neural/ResidualReadout.lean)另外问，精确相加保留的差异能否在允许的动作和步数内读出来。两者说明为什么「内部还有差别」离「我能及时问到」还有距离。它们的测度和动作条件没有自动装入本页二值对话。

[先存什么，何时选题](REDISCOVERING-CONCEPTS.zh.md#memory)给这段距离一个可手算的例子。两位原件，明天才知道要答哪一位。听完问题还能查一位，提前摘要可以是零位。必须在听题前选好查哪里，摘要要一位，并另存查回的结果。再也不能看原件，摘要要两位。把后来者的读取权、原件保留和用时都写明，才能比较三种记忆负担。这里的时限检验接手的是已经选定的问法。

[托盘的两次失败](REDISCOVERING-CONCEPTS.zh.md#feedback)则把两种解释放到了同一次行动。前两件活都是失败，最后送到眼前的盘也相同，早先拿到的盘却可以不同，第三件实际使用的工具随之分开。要说对方形成了新的读法，就该找出这种只看眼下结果会答错的时刻，并检查更简单的[重放办法](../../formal/Dao/Alignment/Theory/TrayFeedback.lean)能走多远。

### 这次又找回的几处原始反例

除了前面的五环，这里有四组值得留下的细节。下列旧件按源码复读，未在本轮逐一编译。路径从[旧工作区](#check)起算。

**知道、愿意和做得到。** `history/connected/pretraining/sources/AcquiredEvaluation.lean` 第 59–81、193–205、446–456、485–491 行，`EvaluationWitness.lean` 第 57–101、128–145 行。连续三次可靠的自身负回执把 \(n\) 从 0 推到 4、6、7。缺回执时计次而不改 \(n\)。两边学到的数、所掌握的做法和当时的能量相同。一边把这个数用于帮助的选择，两次行动使另一方储备从 40 到 50 再到 60。另一边把这条影响滤掉，仍为 40。还有一条路径已经选择帮助，撤掉行动许可也没有送到。

最重要的旧反证是 `trace_capacity` 和 `conventional_same_on_capacity`。从规定的起点沿容许经历总有 \(n\le7\)，在整个范围内 \(64<10n\) 恰好等价于 \(n=7\)。查表就会作出完全相同的帮助判断。这里换过部件，资料和读法仍在。模型内可以看出哪条连接影响了结果，仅凭这些行动却分不清判断是怎么形成的。它与[四次联结的另一旧构造](MIND-ATTRACTORS-HISTORY.zh.md#learn)分属不同实验。现役[同一条件规则也能解释多次改选](../../formal/Dao/Alignment/Theory/SignalAuditAndEnds.lean#L299)给出另一条限制。

**一张回执上的零。** `history/connected/sources/RecipientArchive.lean` 第 259–281 行和同目录 `RecipientReasons.lean` 第 18–32、101–120、147–151 行。未收到、版本不合、原始回执位为零，都不能说明实际行动恰与要求相反。只有收到有效回执，才比较实际与所求。若确知不同且只有二选一，才能推出另一边。这个区分已进入前文的对话规则。还多出一步，整份记录冲突与记录留下两个解释也分开了。

**退出有两种相反的后果。** `institutional-dynamics/InstitutionalDynamics/ExitVsVoiceFeedback.lean` 第 139–162、220–230、297–306 行。在固定退出额、储备从 \(R\) 起、每期净减 \(d>0\) 的条件下，首次不高于阈值 \(H\) 的时刻是 \(\lceil\max(R-H,0)/d\rceil\)。`ResponseTriggered` 只表示储备碰到了阈值。五环少一个人让争议变少，失去同一个人也可能让组织付出可见的代价。两个旧例没有合用同一条轨迹。即使发现了代价，还要看[当时谁能在期限内采取什么行动](../../formal/Dao/Alignment/Theory/TimelyObservation.lean#L115)。

**人仍有决定权，眼前却只剩一个选项看似合理。** `reflexive-epistemic-game/ReflexiveEpistemicGame/MirrorSteeringCapture.lean` 第 124–146、264–280 行和 `alignment-limits/AlignmentLimits/CoAlignmentAndNonSovereignMirror.lean` 第 524–530 行。模型保留人的权力与价值标记，给出的呈现方式收窄了人的视野，选法随之转向提取。初始四，每期补二、取四，储备依次为四、二、零，第二步就低于底线二。旧证查到第四步。收窄和随后的选法都写在转移里，未解释人为何信服。[现役安全不变量](../../formal/Dao/Alignment/Theory/CoAlignment.lean#L148)只允许维持或退出。把它用于人和 AI 现场，必须另证人看过建议后仍会遵守这项限制。

<a id="open"></a>
## 七　回到善恶与对齐

把「能读到、愿意顾及、能一起做到、还允许人回来纠正」分开以后，一个更深的困难出现了。若一套办法能决定谁留在评议中，能决定何种回执算数，还能决定留给答复的时间，它就可能**通过改变自己受检验的条件而显得越来越好**。五环解释报告为何变少。四格例解释哪些等待会夺走行动机会。二者合在一起提出一个具体的经验问题，尚未证明一套真实制度会靠这条路自我延续。

我仍把[元吸引子的原问](../../history/pieces/foundations-and-logic/theories/meta-attractor/COMMON-ORGANIZATION.zh.md#L49)保留在这里。换掉当事人，保持外来压力与即时收益，只切断上次做法对下次证据、资格或资源的影响。若后来者仍逐次作同样选择，固定规则或持续外因还足以解释。若两边分开了，继续查这份后果是否真的重建了那套选择条件。只发现循环、损伤、改口或长期稳定，都不足以单独跳到这一步。一次有害的举动就值得纠正，无须等它形成元吸引子。愿意让后来者纠正自己的制度也可以得到持续支持。

**这轮推进最远的地方，是从「对方愿意回答时我能理解到哪里」走到了「对方保留拒绝的可能时，我还能承担怎样的保证」。** 让一个人可以不说，同时保留对他的责任，是我们在这里采取的方向。[动力学本身推不出这一取向](../../formal/Dao/Core/Kernel/Boundaries.lean)。痛苦也没有被偷放进一个比较位、一次损失或一个阈值里。它怎样从感受、预测、行动受阻与反复学习中形成，仍须回到[原来的分歧和反例](COGNITION-AND-PAIN.zh.md#ren)。

下一次最能改变判断的材料，是同一段经历里留下的**可拒绝、可独立复查的后续行动与当时可用的机会**。如果公开回答、后续选择和退出都能由不推测他心的比较规则加上时限逐次重现，就收回靠这些成绩认定更深理解的说法。若两次局部条件相同，同一位对话者却只容许某些跨次组合，先修正逐次独立的假设，检查新记忆是否在未参与设计的场合仍有作用。单靠新名字和更多状态，答不了这个问题。

<a id="check"></a>
## 附　让旧定义直接检查迁入的内容

旧版本固定在 `archive/v1-final` 的 `51a1415c67`。按[复原说明](MIND-IN-RELATION.zh.md#sources)得到 `START.zh.md` 所在目录。下文 `G` 指其下的旧 Lean 工作区。前文以旧目标或文件尾路径定位，可在复原目录用 `MANIFEST.tsv` 核对原件。旧编译记录沿用[上一轮的 21 个目标](MIND-IN-RELATION.zh.md#sources)，这次为报告问题另编了 `Becoming.StandpointReports`。只读源码的扩展材料另列，不算进编译数。

这些对读不放进现役导入链。前两条对任意群体、关系、事实和起点成立。接着两条在旧问题的有限标签与 `Q : Type` 问题域上核对。它们都不依赖公理。最后一条只在非负输入和新参数范围内，使用 Mathlib 常见的 `propext`、`Classical.choice` 和 `Quot.sound`。先在各自环境建好所需模块。两边使用同版 Lean 和匹配的 Mathlib。

```sh
page=docs/design/MIND-COMPLETENESS.zh.md
export G="$HOME/.codex/archives/theories-mind-lean-51a1415c67/experiments/integrated-correction/general-framework/generative-basis/lean"
(cd "$G" && lake build +SeeingTheWay.MindAndContext:olean +Becoming.StandpointReports:olean +OverlappingBoundaries.StoppingConflictDynamics:olean)
./formal/lakew build Dao.Alignment.Theory.MutualReading Dao.Alignment.Theory.StandpointReports Dao.Analysis.Dynamics.ReciprocalResponse
for part in shared push; do
  sed -n "/^<!-- $part -->$/,/^<!-- end $part -->$/p" "$page" | sed '1,2d;$d' | sed '$d' |
  (cd formal && ./lakew env sh -c 'LEAN_PATH="$LEAN_PATH:$G/.lake/build/lib/lean" lean -j1 --stdin') || exit 1
done
```

<!-- shared -->
```lean
import SeeingTheWay.MindAndContext
import Becoming.StandpointReports
import Dao.Alignment.Theory.MutualReading
import Dao.Alignment.Theory.StandpointReports

open Dao.Core.Kernel.Unfolding Dao.Core.Kernel.Fixpoint
open Dao.Alignment.Theory.MutualReading «见道»

universe u v
variable {S : Type u} {I : Type v} (obs : I → S → S → Prop) (p : S → Prop)

def views : Process S I := ⟨fun s i t => obs i s t⟩

theorem oldLevel (k : Nat) (s : S) :
    «重测» obs k p s ↔ Level (views obs) p k s := by
  induction k generalizing s with
  | zero => exact ⟨fun h => ⟨h, fun _ _ => True.intro⟩, fun h => h.1⟩
  | succ k ih =>
    constructor
    · intro h
      exact ⟨h.1, fun t ⟨i,e⟩ => (ih t).mp (h.2 i t e)⟩
    · intro h
      exact ⟨h.1, fun i t e => (ih t).mpr (h.2 t ⟨i,e⟩)⟩

theorem oldCommon (s : S) :
    «共见» obs p s ↔ Gfp (guardBoxOp (stepRel (views obs)) p) s :=
  («共见当且仅当全阶重测» obs p s).trans
    ((forall_congr' (fun k => oldLevel obs p k s)).trans (allLevelsIff _ _ _))

open Dao.Alignment.Theory.StandpointReports

theorem oldReports {Q : Type} {n k : Nat} (a : Fin n → Q → Option Bool) :
    Becoming.StandpointReports.Reporting a k ↔
      ∃ group : Fin n → Fin k, Preserved a group := Iff.rfl

theorem oldConflict {Q : Type} {n k : Nat} (a : Fin n → Q → Option Bool)
    (g : Fin n → Fin k) :
    Becoming.StandpointReports.Proper (Becoming.StandpointReports.Conflict a) g ↔
      Proper a g := Iff.rfl

#print axioms oldLevel
#print axioms oldCommon
#print axioms oldReports
#print axioms oldConflict
```
<!-- end shared -->

<!-- push -->
```lean
import OverlappingBoundaries.StoppingConflictDynamics
import Dao.Analysis.Dynamics.ReciprocalResponse
open Dao.Analysis.Dynamics.ReciprocalResponse

theorem oldPush (p : Response) (x : ℝ) (hx : 0 ≤ x) :
    OverlappingBoundaries.zhigePush p.cap p.band p.gain x = p.push x :=
  (p.signedRestriction x hx).symm

#print axioms oldPush
```
<!-- end push -->
