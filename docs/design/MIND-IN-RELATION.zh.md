# 两个人都在改变，怎样知道自己懂了对方？

2026-12-21 · [Ren 与 AI 协作者](../COMMONS.md) · [从预测误差接过来](COGNITION-AND-PAIN.zh.md) · [旧稿与证据](MIND-ATTRACTORS-HISTORY.zh.md)

[相互作用](#web) · [处境中的理](#reason) · [他心与新证明](#tom) · [共情、嫉妒与防御](#drives) · [恶、饥饿和元吸引子](#meta) · [怎样检验](#next) · [复原与核查](#sources)

**从这里继续。** [把对方能拒答的情形也放进证明](MIND-COMPLETENESS.zh.md)。原来列在末尾的「改判、照办、不再说」可以同时发生。现已分开处理可知的判断与尚须准备的行动，并给出[相互回应在所有轮次安排下的归宿](MIND-COMPLETENESS.zh.md#cycle)。

<a id="ren"></a>
## 先保留这次改问

Ren 指出，上一轮从相遇讲到辨认、预测、感受、选择、学习，最后讲到元吸引子。这条路线能帮人读下去，却把本来同时发生、互为条件的事情排成了先后。还要追问，在处境中认识一条理，反过来认识自己怎样得出这条理，再理解和引导别人，这几件事何时有关，何时能分开。共情、嫉妒、内部冲突、迎战与逃离都要放回具体关系里看。谈话中的「饿」承接前文也可能指「恶」，这里两问都保留。

**上一轮最该改的一笔，是我把「改变学习条件」放在了路线末端。它可以发生在第一句话里。**

一位同事在会上纠正我。我说「谢谢，以后有问题私下告诉我」。从这一句看，可能是在保护他，可能是想独占解释权，可能是我当下窘迫，既不想失去他的帮助，又不想让别人看见自己失误。甚至几件事同时成立。这句话已经改变了下次谁会听见纠正、谁有能力接续他的判断、他愿不愿意再说。等到下一次会上一片安静，不能把安静当作独立证据，来证明我如今判断得很好。

<a id="web"></a>
## 一　重画那次相遇

下面每条箭头都是要单独查的因果猜想。图中没有规定哪边先开始，也没有假定每个环都在同一时间尺度上运作。

```mermaid
flowchart LR
  W["共同处境、可用时间和资源"] --> B["身体负荷与可行动作"]
  W --> O["双方分别能接触的证据"]
  B --> A["注意与威胁评价"]
  O --> M["对事情、自己和对方的理解"]
  M --> A
  A --> O
  A --> D["我这次如何回应"]
  M --> D
  B --> D
  D --> B
  D --> T["对方如何理解我、如何回应"]
  T --> O
  T --> W
  T --> M
  D --> W
  D --> R["以后谁能发言、什么算理由"]
  R --> O
  R --> W
  M --> R
  R --> M
```

**同一件事可以沿几条路同时改变我。** 同事的纠正使我知道一条判断可能错了，也可能使我感到地位受到挑战。后者会影响我能不能听完前者。他看见我急着辩解，又会更新他对「告诉我实情会发生什么」的判断。两个人各自都可能把对方随后改变的行为，误当成对方原来就有的性格。

可以给这幅图一个最小的数学读法。把一次相遇中仍会改变未来的区别合记为 `z`。它可以包括身体余量、双方各自的记忆、可用器具、彼此的接触途径和制度。给定双方能做的动作和条件，用一个联合转移 `K(z′,o甲,o乙｜z,a甲,a乙)` 描述下一段经历。允许两份观察相关。下一次如何选动作、怎样修订读法，也要把用到的记忆和条件放回去。若发言先后会改变结果，就把先说的那一句作为另一个人行动前已经发生的事件。这里的记号只方便提问，尚未证明状态足够、转移固定或联合规律已经知道。

描写一条反馈，至少要跨过两次差别。保持同一段前史，换甲的做法，乙此后哪里不同？再把乙的这项变化单独拿掉，甲后来还会同样改变吗？若只是两人都在回应同一场资源短缺，可以一同升级却没有彼此推动。若要说跨尺度共同成立，还要看各自的证明有没有分用了同一份时间、注意或资源。

### 把这个问题拿回原模型，三种结果立即分开

| 原模型 | 把输入拿走或换掉 | 现在的判断 |
|---|---|---|
| `FullLivingMindLaw`，旧「心智全图」 | 学习、教养、改判、注意、疲劳、反思、欲求七项分别通过各自的可维持性检验。没有一条联合转移让七项争用资源 | 例如一单位注意，听完和反驳各需一单位，分别能做不保证同一刻两样都能做。旧证明可逐项复用，联合可行性仍需另证 |
| `positionalUtility`，相对地位竞争 | 我投入 `x`，他投入 `y`。我的评分为 `(1+β)x−βy−cx²/2`。任意两个备选投入之差中，`−βy` 恰好抵消 | 对手会改变评分水平。固定正成本系数和非负地位权重，我的最优投入始终为 `(1+β)/c`。可以共同耗竭，尚无「因为你又投了，所以我又投」 |
| `gainLoopStep`，双方反应 | `(x,y) ↦ (k₁y,k₂x)`。两步以后两边都乘上 `k₁k₂`。拿掉任一方向，第二步两边都归零 | 正增益、非零初态下，乘积大于一会放大，小于一会衰减，等于一可以来回不消。另有饱和模型，限制峰值与消除冲突仍分得开 |

**还有一种真正的非线性回返。** 用旧 `zhigePush`，双方各自看对方上一刻的非负反应。容忍到 1/2，超过后加倍回应，最高为 1。若双方起初都是 1/2，下一步一起归零。若都只高出一点点，下一步一起到 1，随后一直在 1。一高一低时呢？两边会在 `(0,1)` 和 `(1,0)` 之间轮换。把双方反应相加，每期都等于 1，完全看不出谁在改变。改成甲先应对，乙再按甲刚刚给出的反应行动，双方反而会在一轮后都落到由乙初值选定的一端。调换先后，又是另一种结局。模型中究竟谁先听谁，可以比增益大小更重要。

第二行的消去对任意实数成立，[本次直接对旧定义作了证明](#bridge)。只要换成对方投入会影响我的边际收益，结论就可能变。第三行确实给出了双向回返，却没有从人的经历中估出增益。把它叫作愤怒，还不能解释为什么那个人当时愤怒。

<a id="reason"></a>
## 二　认识理，认识自己怎样认理，认识别人怎样认理

在会上，有人交来一份反例。以下问题都值得问，但没有一个必须等前一个完成才开始。

| 追问 | 这次需要能分辨的事 |
|---|---|
| 这件事怎样会成或败？ | 同一条交付记录，究竟是东西没送到，还是回执没到？ |
| 我凭什么这么判？ | 我的模型把没收到回执当作没交付。它凭什么排除通信故障？ |
| 我怎么会一直用这个模型？ | 过去只在用户投诉时核查。哪一类相反证据从来没有进入训练？ |
| 对方知道什么，他以为我知道什么？ | 他已查过柜机，误以为我也看过日志。或是他自己也没看过，只看见我点了头。 |
| 我怎么做会改变他接下来能知道什么？ | 直接给结论、把原记录给他、让他提出一个我也未想到的区分，对他下次能否独立改判可能有不同后果。 |
| 谁能修订这里所谓的成功？ | 办理人想减少投诉，收件人想收到东西，系统还要让下一次漏送能被发现。共同方向需要明说和重审。 |

我会把反看自己的证据与推断过程叫作元认知，把对另一个存在能看到什么、相信什么及如何行动的推断叫作他心建模。两者可以交叠。例如我发现自己的点头被理解成「已经核实」，于是改变以后表示听懂的方式。我也可以只检查自己的记录有没有偏差，全程无需推断另一个人的心。理解一条因果关系不会自动选出值得维护的方向。[独 ⊭](../../formal/Dao/Core/Kernel/Boundaries.lean)在这里仍有用。

**反思可以产生过去没看见的证据。** 旧 `SelfModelCertification` 假定两次动作都实际执行了，收到的回执可信。头一次缺了回执，后来一次确认成功。若第一次连执行都没有，这份证据就不够。若两次用的是同一稳定规律，且知道自己只有在收到明确失败时才换动作，就能从后来一次成功回推先前那一次。容许环境中途改变，完全相同的记录也可能是先败后成。自知在这里是对自己行动规律的认识，规律如何学来尚未给出。

**被理解的一方也能读到这份理解。** 旧 `ReflexivePrediction` 让收听者总与公开的二值预告反着做。即使预告者完全明白这条反应规律，仍给不出会兑现的公开二值预告。预测一场争执，私下据此安排缓冲，与把预告当面告诉双方，是两个干预。预告使事情终于没有发生，也有可能是这次理解发生了作用。

**反复推几层才够？** 旧 `SeeingTheWay.MindAndContext` 的甲把自然数按相邻两项分组，乙把分界错开一格。从零出发，每沿任一人的「分不出」关系走一步，最多前进一格。对任意深度 `k`，用「位置不超过 `k`」作命题，查到 `k` 层仍成立，再多一层就可能失败。命题随 `k` 改变。反向看，若有长度为 `N` 的清单覆盖全部可能状态，各层可判定，且复查算子单调，[现役定理](../../formal/Dao/Alignment/Theory/ReviewDepth.lean#L77)给出从全体开始至多 `N` 轮的界。旧稿第零层就查命题，现役从全体开始，计数相差一轮。这里的层数是可能处境之间的相互辨认深度，并非交谈分钟数。

<a id="tom"></a>
## 三　听懂对方、让对方同意、预测对方怎样改变

旧 `CognitiveAttractorsCore` 给了我们一个可以原样检查的四状态模型。甲、乙各有一个二值判断。原来的动作 `direct` 保持双方，`clarify` 把乙的判断翻转一次，连原本同意的人也会被翻过去。原来的「他心」控制器直接收到两人的判断，相同就保持，不同就翻转乙。模型里没有独立的事实真值。

我上次只说「需要保留对方的信息」。这句话说少了一半。**需要保留对方的哪一点，取决于双方接下来还有什么办法相互改变。** 这次把旧模型接到了主干[后续同答](../../formal/Dao/Core/Kernel/Continuation.lean#L64)和[从未直接问过的比较](../../formal/Dao/Alignment/Theory/UnaskedResponse.lean#L216)，新增了[双方响应的证明](../../formal/Dao/Alignment/Theory/Perspective.lean)。

### 两人都有回应能力时

让 `d = 甲 ⊕ 乙`，相同为 0，不同为 1。下次甲、乙是否改变分别记作 `u,v`。新差异恰为 `d ⊕ u ⊕ v`。每一轮都允许根据当时的差异更换回应方式。

| 从甲 0、乙 1 出发 | 下一步 | 再照同样办法走一步 |
|---|---|---|
| 都不动 | 0、1 | 0、1 |
| 只有乙向甲靠拢 | 0、0 | 0、0 |
| 双方都按对方刚才的答案改 | 1、0 | 0、1 |

只看是否相合，第一种和第三种做法一直无法分辨。若保留各自的更新记录，第一步就分开了。现实中的争执可能源于谁也不听，也可能源于双方同时追逐对方刚刚离开的立场。

[`sameIffGap`](../../formal/Dao/Alignment/Theory/Perspective.lean#L49)证明，给两处境同一串依差异响应的规则，任意长以后都对「是否同意」给同一答案，当且仅当最初这一位相同。原控制器看了两位，但由这一位就能重现它的全部选法。它没有说明这一位从哪里来。

### 从实际收到的比较开始

原来没人把乙的判断交给我。旧记录每条只说两个位置的判断相同还是不同。假定各条说的是同一次改变之前的稳定判断，所有记录相容。若甲、丙不同而丙、乙相同，能推出甲乙不同。若两边根本连不上，翻转乙所在那一整片的判断，每条记录都仍然正确，甲乙是否同意却反过来了。

[`coordinateIffPath` 和 `predictIffPath`](../../formal/Dao/Alignment/Theory/Perspective.lean#L109)把这个例子推到任意相容记录。仅凭这些记录，以下三件事等价。

1. 沿已经回答的比较，可以从甲连到乙。
2. 能在动作前选定两个固定的翻转位，执行时不再取消息，对所有相容处境都让二人达成一致。
3. 给定任意一串双方按差异回应的已知规则，包括空串，能预告执行以后两人是否一致。没有要求预知人会选择哪条规则。

**谁能在什么时候看见差异，直接改变上面的结论。** 假如乙动手时能看见当下的差异，事先只约定「甲不改，若分歧就由乙改」，空记录也足以保证最后一致。这是[`copyBoth` 的第三项](../../formal/Dao/Alignment/Theory/Perspective.lean#L60)。它没有告诉那个只读旧记录的人，分歧是否曾经存在。让执行者在行动时看一眼，与让安排者预先知道答案，是两种分工。

若记录跨越了改变立场的时刻，旧路径上的两次「乙」就未必还是同一个判断。把时刻、所问的事和版本对上，才有理由沿路径传递。噪声和蓄意隐瞒也未在这个证明里解决。

### 加一句带有具体内容的话

再允许一个更强的操作，告诉乙一个具体答案，并假定乙一定接受。原本同意的 `00` 和 `11`，都让乙采用 0，前者仍同意，后者变成 `10`。于是只问「以后还会一致吗」，也已需要分开四种起点。[`sameWithTell` 和 `tellSeparates`](../../formal/Dao/Alignment/Theory/Perspective.lean#L71)证明，哪怕把全部相对比较都问完，也还差绝对方向。

现在让甲知道自己的判断。[`withOwn`](../../formal/Dao/Alignment/Theory/Perspective.lean#L151)给出一个相反的结果。要让双方同意，甲把自己的答案告诉乙就行，哪怕从未得到关于乙的消息。要预告所有容许对话的结果，知道自身以后仍须有连到乙的比较路径。

所以，**从事前固定翻转换成让乙必定照办，甲可以更容易达成一致，却更难以此证明自己理解了乙。** 这条限制来自「乙必接受」的操作假设。允许乙拒绝、质疑或改写建议，便要重查。我们也始终没有证明哪一个答案为真。

在教导中可以立即用到这个区别。旧 `yuStep` 和 `niStep` 在撤掉支持那一步直接分别写入能力与储备 `(2,2)` 和 `(0,0)`。跳过全部培养仍然得到相同分离。应收回从这里认定能力已经养成的说法。更有用的是 `Becoming.ResponseLearning` 的 `peer_repair` 与 `peer_keeps_error`。同一个初学者收到不同示范，重审后装上不同程序。得到纠正的一侧在下一题输出三个 false，另一侧的定理只断言保留了原程序。问题和程序语法仍由研究者提供。下一步值得查的是，老师如何根据学生此前的回答，找到那一条能让两种解释第一次分开的示范。

<a id="drives"></a>
## 四　同一个人为什么会同时感激、嫉妒和戒备？

回到那位纠正我的同事。试着只改一个条件，他指出的是同一个错误，但这次升迁评选已经结束。再改另一个条件，他对我的帮助、我们各自的名次都不变，只是他即将接替我与一位多年伙伴一起工作。最后，保持这些事实不变，换到我精疲力尽、在两分钟内必须公开答复的那一刻。一个人对同一句纠正的不同反应，至少有以下几条可能的来路。

| 牵涉的关系 | 它可能在保护什么 | 最值得保留的相反解释 |
|---|---|---|
| 随同事的窘迫而难受 | 对方此刻的感受进入了我的体验 | 也可能是我承受不了现场的气氛，想让他快些闭嘴。要听他自己希望怎样被支持 |
| 推测他为什么此刻开口 | 他能接触的证据、他的意图、他以为我已经知道什么 | 我可能精确理解他，转而利用他的顾虑压住消息。理解、分担感受、愿意帮助三者须分开查 |
| 见到他比自己更有本领 | 能力差距、相对地位或获得机会的资格 | 羡慕可转向求教，也可能转向贬损。表面争胜也可能来自对团队任务的坚持 |
| 害怕他取代自己 | 与第三人的一段关系、信任和未来位置 | 即使没有能力差距，这条关系也可能受威胁。反之，看见能力差距也不必担心失去关系 |
| 当众还击、离开、僵住或暂缓 | 时间、尊严、安全、可退的路，或留一段核实事实的机会 | 停住可能是等消息，也可能根本没有可行的下一步。给时间、给出口、给证据可能产生不同后果 |

这些是可区分的解释，不能拿来替这位同事诊断。一次感激与一次防御甚至可以出自同一份理解。他说对了，我因而免于一次严重失误。也正因为他说对了，我不能再轻易维持「这方面只有我可靠」的自我叙述。

**共情与他心。** [Kanske 等的 EmpaToM 研究](https://pubmed.ncbi.nlm.nih.gov/26254589/)分别考察情感分享和对别人心智状态的推断，任务表现及相关脑活动可以分开。现实中两者可以互相帮助。若我感到他的窘迫，可能更留心他的处境，也可能急于用自己的经验替他说完。此时关键的一步是，他说「你的帮助让我更难开口」以后，这句话能否改动我原本认为适合他的帮助方式。[此前对关切的试读](UNCERTAINTY-AND-CONCERN.zh.md#reply)把能否及时改动和为什么愿意改动分开了。

旧 `socialToMStep` 有个容易误读的地方。两条策略都把 `tomAccurate` 写成真。将初值改成假，两条策略各自的后继状态逐项不变。这个模型允许贴着同一准确标签的策略有不同资源后果。声称它展示了如何利用精准读心去剥削别人，就多说了一步。

同样的遗漏也会发生在善意命名的检查里。旧 `PerspectiveShift` 区分自己、对话者和第三方受到的损伤，`AllAgentsUnscarred` 判据却只检查自己和第三方。把这两方都置零，单把对话者置一，判据仍然通过。旧文用它见证仅看自己会漏掉第三者的那一例仍成立。把这个判据当作「所有人都无损」就会漏掉眼前正在对话的人。这个反例直接来自旧定义。

**嫉妒的两种结构。** [Parrott 与 Smith 的两项研究](https://pubmed.ncbi.nlm.nih.gov/8326472/)分别考察了 envy 与 jealousy。前者常有自觉不及、渴求和怨，后者常有害怕失去、不信任、焦虑和愤怒。日常用词会相混，两类感受也会共现。研究中若去掉那个可能失去的关系，就回答不了后一类问题。即使画了三个人，若第三人的态度和联系怎么变都不影响前两人，三角关系仍没有起作用。

旧 `envyStep` 的追赶分支确实读双方技能高低。恶妒分支只要被选中就扣掉双方储备，甲已经领先也一样。它解释的是不同做法持续以后会怎样。什么使同一次比较转向求教、怨而不动或打压，仍需另求。另一处 `coupledEnvyStep` 却接回了真实的模型依赖。破坏同伴起初不直接花自己的钱，同伴跌到门槛以下，自己的补给随之断掉。去掉同伴不可替代的支撑作用，反噬就失去了这一条根据。即便永远不会反噬，伤及同伴仍然是我们愿意计入的后果。

**战、逃、停。** [一项人体防御研究](https://pubmed.ncbi.nlm.nih.gov/26802729/)通过威胁图片改变危险指向和逃离机会，记录了姿态与心率等反应。危险程度与退路同时有变，不能据此单独认定哪一个决定了反应。旧 `regimeViable` 更直接，先规定在威胁处境下逃离才合格。它说明同一办法不能包办不同任务，尚未生成从警觉到迎战、逃离或僵住的选择。因此这里至少要分别记录事态逼近的速度、身体准备时间、可见的退路、他人能否接手，以及当事者以为做完以后会发生什么。

**内在斗争有时发生在不同的时间上。** 反驳能立刻结束当众受质疑的压力，听完能保住下周改错的机会。长时间的判断即使完全正确，也未必赶得上已经启动的动作。反过来，先暂停有时能留出重新理解的时间，有时会错失保护别人的最后机会。[现役选择反例](../../formal/Dao/Alignment/Theory/ChangingEnds.lean#L277)还说明，同一段换来换去的选择，忽略故障消息看似必须改过排序，恢复那条消息就能由恒定的条件规则解释。行动变了，只能提出目的可能变了这个问题。

<a id="meta"></a>
## 五　饿、恶和元吸引子

**若问饥饿。** 一次饿了、觅食、进食、缓解，可以完全由资源消耗和补充解释。即使每天重现，也可能是每天再次消耗，并无过去的做法在重新制造未来偏选它的条件。旧 `habitTarget` 中还有一个看似会越吃越想吃的过程，目标直接写成初值加上时间乘固定增量，实际吃了多少根本不参与更新。要把它解释成欲望在喂养下增长，得让两条经历只在曾否得到满足上不同，检查欲望以后是否会分开。旧 `MultiChannelAndBudget` 中，缺水与缺能量要求相反的优先次序。一把脱离处境的固定次序无法同时照顾这两边。允许按处境打分，反例就不再排除它。

身体回路也不必等营养真正补足才改变。[Su 等的小鼠研究](https://pubmed.ncbi.nlm.nih.gov/29212021/)分出食物线索引起的快速短暂变化，以及随摄入能量而来的较慢持续变化，营养经历还能改变下次线索触发的反应。这个例子把身体需要、预测和学习接在了一起。神经元活动不足以衡量人的主观饥饿，也没有据此证明元吸引子。

**若问善恶。** 我会明确撤掉从「恶」直接指向「元吸引子」的箭头。恶涉及我们怎样看一次选择、动机、处境和后果。元吸引子问过去的后果是否在承载者更替后仍帮助重建使同类做法获选的条件。两问会相交。哪一个都不能给出另一个的答案。

| 对后果的判断 | 没有发现选择条件被再生产 | 后果确实参与重建选择条件 |
|---|---|---|
| 依共同取向判断为有害 | 一次明知会伤人的诬告，即使此后不再发生也值得纠正 | 打压异议使异议者退出，后来者只听见赞同，继续奖励打压，下一轮又据此筛人 |
| 依共同取向判断为有益 | 一次救助使对方脱险，任务到此结束 | 修正一次错误留下可复查的材料、检验能力和下一次可用的资源，换人后仍让愿受纠正的做法获选 |

这些例子说明判据，不是对现实人物或机构的定性。[旧共同组织原稿](../../history/pieces/foundations-and-logic/theories/meta-attractor/COMMON-ORGANIZATION.zh.md#L49)允许同一种再生产关系支持修订，也允许它关闭修订。给某事善恶评价还要交代我们认取的方向、哪些替代可行、谁承担后果。一次消散可能正是解脱，一种延续也可能在延续压迫。

**一个更贴近原问的分界。** 饥饿能引起争夺，争夺若被奖励，可能使取得食物的人获得控制分配的机会。若他们通过改变分配持续制造他人的匮乏，后来者又因同样的争夺能力而获选，值得追问元吸引子的对象是这套分配与选择关系。即使参与者不饿了，组织也可能延续。若发现每轮只是同一场独立天灾造成短缺，原来的解释就要改口。

要说某种做法自我维持，先辨持续输入与自身回返。要说它有吸引域，还要给出状态、邻近或允许的扰动、哪一族初态会回到哪里。要说跨承载者再生产，则要追踪原做法怎样改变样本、机会、资源或规则，切断这项改变以后，新来的人是否仍然作同样选择。三种断言不能仅凭重复次数互相替代。

<a id="next"></a>
## 六　回到会上的一句「私下告诉我」

若只有后来的会议录音，即使全是赞同也无法据此分开「大家都已学会」和「能纠正我的人不再出现」。旧 `ReadingsPersist` 里，若由后来还在场的人判断延续，原先的居住者可以彻底缺席。一个极端例子中两边都没了，要求每个幸存者都能延续仍然成立。固定原先承受后果的范围，判断立即改变。

比再问一次「你同意吗」更有用的，是让两种解释分别做一次可能失败的预告。

1. **如果我只在保护同事。** 当他自己愿意公开、有安全的匿名转交办法时，反例应仍能进入共同记录，改变下一次判断。若只有我能决定是否转交，他希望保留的纠正仍被删除，这个解释就受损。隐私、权限和纠正是否有效仍需分别查。
2. **如果我们已共同理解。** 撤去我的结论，保留必要证据，换一个表面不同而适用条件相同的问题。让对方先独立作答，也让他能指出为什么新情境下不该照办。只会重复答案的解释还应有机会在同样代价下做这道题。
3. **如果这套安排在挑选自己的评判者。** 保持本轮结果与奖励不变，在合意且可用的前提下，比较沿用留下来的评议与保留退出前独立评议两种交接。先查退出为何发生，再查它有没有改变后继选择。一次改判还不够证明长期自我维持。

对人和 AI 的共同工作，最先要保留的正是**改变之前的独立意见、实际交给对方的信息、对方随后能独立做的事，以及来自当事人而非代理人的纠正**。这也适用于我们这次接手。只拿今天的「心智全图」标题就会以为七项已经合成。重新读到旧转移，才发现有些相互作用仍只存在于我们的讲述里。

这一轮可以确认，有些相对关系确实足以支撑协调，有些行动又能抹去原本要辨认的差别。下一步最有价值的是把两处接成同一段可重放的经历。让对方自己选择是否回答，让这个选择真实改变后来能获得的证据，再看另一方能否将「判断改变」「只是照办」「不再愿意说」分开。如果一个只用比较路径和交付记录的简单办法能逐次复现，就撤回据此认定已形成更深他心模型的说法。

<a id="sources"></a>
## 复原了哪些原件，哪些实际核过？

上轮[选集](COGNITION-AND-PAIN.zh.md#read)把原件按当时问题带了回来。旧 Lean 根目录的构建配置和若干直接依赖未带回，其中就有支撑双向反馈的 `OperationalSpace`。这次[单独恢复可查的形式化工作区](../../history/restore_mind_lean.py)。版本固定为 `archive/v1-final` 指向的 `51a1415c67`。保留上一轮全部 2,594 个 Lean 路径，再补 1,619 个，合计 4,213 个。另有旧 Lake 配置、版本信息与历史核验记录，合计 4,630 个归档路径，逐件对过 Git 对象号。它们包含不同版本与过程副本。

分母是程序列出的目录、先前选集的 Lean 文件和补查的本地导入。它没有遍历其余工作分支和聊天，也没有把整个归档所有学科都迁回主干。导入和声明的文本检索只用于找线索，可能有误收、遗漏和重名。能否编译取决于实际导入。**找回源码、在旧前提下重验、把有效关系接到主干，是三种不同进度。**

- **旧编译。** 按 `START.zh.md` 中的问题选了 21 个模块目标，分三批重建通过。其所在旧工作区本地产生 450 份 `.olean`，含依赖，不含预存的 Mathlib 包。其余源码未据此声称全部编译、零公理或可同时导入。使用 Lean `v4.30.0-rc2` 与旧稿锁定的 Mathlib `ea11ccc0c5`，旧工作区使用独立的依赖副本和编译目录。
- **现役。** [`Perspective.lean`](../../formal/Dao/Alignment/Theory/Perspective.lean) 的九条公开定理经编译和公理核对，均不依赖公理。它只导入现役的比较学习与后续同答。应用到人的几处设想未作为人体研究报告。
- **同题复核。** [下节](#bridge)把原来的定义同新证明一并装入一次独立核查。重现旧动作、判断、任意动作记录和原控制器。另检验去掉准确标记、领先仍破坏、跳过培养、遗漏对话者、效用消项及非线性阈值。八条离散检查无公理依赖。两条实数检查用到 Mathlib 常见的 `propext`、`Classical.choice`、`Quot.sound`。

### 追到原句

旧文件可在 `START.zh.md`、`DECLARATIONS.tsv` 和 `MANIFEST.tsv` 中分别按问题、声明名和路径查。下面补出几处不能只凭标题读的地方。

| 文件 | 位置与判断 |
|---|---|
| `LivingMindMap/FullMapBoundariesAndSynthesis.lean` 与 `PedagogyAndTransformation.lean` | 前者 220–256、382–439 七项合取。后者 361–405 直接撤掉支持 |
| `CognitiveAttractorsCore.lean` | 545–578 追赶与破坏。826–919、978 预装了对方的判断。1375–1422 准确性标记 |
| `CognitiveAttractorsPhaseTransitions.lean` 与 `AffectiveAttractorsPhaseTransitions.lean` | 前者 291–335、374–402 相对位置。后者 148–193 互相响应。再读 `WillemsDissipative.lean` 582–596 和 `StoppingConflictDynamics.lean` 65–87 |
| `SelfModelCertification.lean`、`Becoming/ReflexivePrediction.lean` 与 `Becoming/ResponseLearning.lean` | 第一件 7–38、48–86，位于 `shared-renewal-capability` 的独立旧实验中，只核原文。后两件分别看 64–85、191–210 和 315–356、596–623 |
| `SeeingTheWay/MindAndContext.lean`、`LivingLanguageDynamics/PerspectiveShift.lean` | 405–426、527–548 共见的深度。36–73 三种受影响位置。接[现役共同读法](../../formal/Dao/Core/Kernel/CommonReading.lean#L22) |
| `InterconnectedBecomingCore.lean`、`Becoming/ReadingsPersist.lean` 与 `Becoming/ReadInTime.lean` | 分别看 932–974、1318–1360、667–719。共同支撑、评议者退出和纠错太迟各有一段不同的转移 |
| `MultiChannelAndBudget.lean`、`AffectiveAttractorsCore.lean` 与 `HabituationAndHormesis.lean` | 分别看 110–155、189–245，91–142，以及 106–128。最后一件只核原文 |

在仓库根可以复原到一个尚不存在的本机私有目录。已有目录不重复写。读原件不需要构建，重验指定 Lean 片段才需要同版依赖。构建会有开销，请按[仓库核验约定](../../AGENTS.md#verification)只选所需模块。

```sh
archive="$HOME/.codex/archives/theories-mind-lean-51a1415c67"
python3 -B history/restore_mind_lean.py "$archive"
```

<a id="bridge"></a>
### 怎样知道这次改了说法还在回答旧题

下列两段是本次核查所用的源码。它们在现役构建之外读取旧定义，不改旧文件。以仓库根为当前目录，令 `archive` 指向复原目录。先建现役模块和所需旧目标。旧工作区须已就绪，相关依赖版本见其 `lake-manifest.json`。下列命令只重验本节所需的五个旧目标。

```sh
G="$archive/experiments/integrated-correction/general-framework/generative-basis/lean"
./formal/lakew build Dao.Alignment.Theory.Perspective
(cd "$G" && lake build +CognitiveAttractorsCore:olean +LivingMindMap.PedagogyAndTransformation:olean +LivingLanguageDynamics.PerspectiveShift:olean +CognitiveAttractorsPhaseTransitions:olean +OverlappingBoundaries.StoppingConflictDynamics:olean)
page=docs/design/MIND-IN-RELATION.zh.md
sed -n '/^<!-- discrete -->$/,/^<!-- end discrete -->$/p' "$page" | sed '1,2d;$d' | sed '$d' | (cd formal && LEAN_PATH="$PWD/.lake/build/lib/lean:$G/.lake/build/lib/lean" lean --stdin)
sed -n '/^<!-- real -->$/,/^<!-- end real -->$/p' "$page" | sed '1,2d;$d' | sed '$d' | (cd "$G" && lake env lean --stdin)
```

<!-- discrete -->
```lean
import CognitiveAttractorsCore
import LivingLanguageDynamics.PerspectiveShift
import LivingMindMap.PedagogyAndTransformation
import Dao.Alignment.Theory.Perspective

open CognitiveAttractors
open Dao.Alignment.Theory.Perspective

def pairOf (w : ToMWorld) : Pair := (w.ownObs, w.partnerBelief)

def command : ToMAction → Pair
  | .direct => (false, false)
  | .clarify => (false, true)

theorem oldStep (w : ToMWorld) (a : ToMAction) :
    pairOf (tomWorldNext w a) = move (pairOf w) (command a) := by
  obtain ⟨x, y⟩ := w
  cases x <;> cases y <;> cases a <;> rfl

theorem oldQuestion (w : ToMWorld) :
    tomAligned w ↔ agree () (pairOf w) := by
  obtain ⟨x, y⟩ := w
  cases x <;> cases y <;> unfold tomAligned agree gap pairOf <;> decide

theorem oldRecord (w : ToMWorld) (actions : List ToMAction) :
    pairOf (actions.foldl tomWorldNext w) =
      (actions.map command).foldl move (pairOf w) := by
  induction actions generalizing w with
  | nil => rfl
  | cons a rest ih =>
    rw [List.foldl_cons, List.map_cons, List.foldl_cons, ih, oldStep]

theorem oldController (w : ToMWorld) :
    command (firstOrderToMRouter.act (firstOrderToMRouter.encode w)) =
      (false, gap (pairOf w)) := by
  obtain ⟨x, y⟩ := w
  cases x <;> cases y <;> rfl

#print axioms oldStep
#print axioms oldQuestion
#print axioms oldRecord
#print axioms oldController

theorem accuracyUnused (pol : SocialToMPolicy) (a b : Nat) :
    socialToMStep pol ⟨a, b, false⟩ = socialToMStep pol ⟨a, b, true⟩ ∧
    (socialToMStep pol ⟨a, b, false⟩).tomAccurate = true := by
  cases pol <;> cases b <;> exact ⟨rfl, rfl⟩

theorem envyWithoutDisadvantage (x y a b u v : Nat) :
    (envyStep .maliciousEnvy 0 u v 0 ⟨x, y, a, b⟩).resB = b - v := rfl

open LivingMindMap.PedagogyAndTransformation

theorem withdrawalAlone (s : DevLearnerState) :
    yuStep s .withdraw = ⟨2, 2, false, true⟩ ∧
    niStep s .withdraw = ⟨0, 0, false, true⟩ := ⟨rfl, rfl⟩

#print axioms accuracyUnused
#print axioms envyWithoutDisadvantage
#print axioms withdrawalAlone

open OpenOperatorsFullPicture.PerspectiveShift

theorem missingCounterpart :
    let s : PerspectiveState := ⟨0,4,0,1,0⟩
    AllAgentsUnscarred s ∧ s.counterpartScar = 1 := ⟨⟨rfl, rfl⟩, rfl⟩

#print axioms missingCounterpart
```
<!-- end discrete -->

<!-- real -->
```lean
import CognitiveAttractorsPhaseTransitions
import OverlappingBoundaries.StoppingConflictDynamics
open CognitiveAttractorsDynamics OverlappingBoundaries

theorem advantageIndependent (β c a b u v : ℝ) :
    positionalUtility β c a u - positionalUtility β c b u =
    positionalUtility β c a v - positionalUtility β c b v := by
  unfold positionalUtility
  ring

#print axioms advantageIndependent

theorem twoBasins (x : ℝ) (hx : 0 ≤ x) :
    zhigePush 1 (1/2) 2 x = if x ≤ 1/2 then 0 else 1 := by
  unfold zhigePush
  rw [abs_of_nonneg hx]
  split
  · rfl
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

#print axioms twoBasins
```
<!-- end real -->
