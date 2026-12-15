# 同样把 U 带回来，以后谁还能回来？

[下一问 · 接触还在，谁能发起它？](../encounter/README.zh.md)

2026-12-15 · [从上次的邀请接手](../invitations/README.zh.md) · [接触的来历与局限](CONTACTS.zh.md) · [一般证明](#general) · [核验](#check) · [Ren 与 AI 合作者](../../../../../docs/COMMONS.md)

**谁先得到一次作用的机会，有时会改变另一位此后还能不能出现。即使两次作用都做了，两次之后所有在场者也完全一样。** 我们找到了这样的历史，又只改动一处消耗规则，让原先互斥的两种未来一起成为可能。

下面的字母是具体可复合的操作，同一个字母只表示同一种操作。仍用[原来的规则](../composites/Catalysis.lean)。两位在场且交换次序会改变结果时，按一定次序作用。若其产物不在场就加入，已在场就撤去。因而同样让 J 与 M 接触一次，可能让 U 回来，也可能让它消失。

<a id="history"></a>
## 生成者离开了，谁会发信？

从 X、Y、C 三位和空白的关系起步，接回[原来 51 次尝试](PastIncidences.lean)，再经[17 次接触](TwoIncomingEdges.lean)。其中两次生成了 A 和 P。每个都分别可由两种不同的相互作用生成。四段历史从头到尾**每一步的在场集合**都相同，实际接触过谁却不同。此时 C、Y 已离开。J 与 M 有了接触的可能，一直没有收到启动信号。

从这个共同处境出发，只发生下列之一。

- T 与 X 作用，U 离开。A 与 U 间的一条关系随之断开，A 有机会向 M 传信。此时 J 与 M 接触能补回 U。
- T 与 W 作用，B 离开。P 与 B 间的一条关系断开，P 有机会向 M 传信。此时 J 与 M 一动会再失去 U。

我们临时取“立即行动或不动之后，U 仍在场”为判断标准。三种处置在这里给出不同预期。

1. **把消息合在一起。** 两边都是一条消息，同一方向，同一接收者。连 J、M 当下各自直接连着的关系都一样。只读这些，允许任意共同的既往记忆，任何确定的更新和选择都不能两次做对。见[旧控制器在现场的应用](ControllerAtTheFork.lean)及两次实际撤去的 [decision](TwoWithdrawals.lean)。
2. **认出是哪条关系传来的。** 传信处和接收处都能作指定的复合计算。接收者把准备做的事会生成什么，同来信的来源核对。四段历史下都会在 U 离开时动，在 B 离开时停。这里带来的好处只及当下，B 并没有因此回来。
3. **只在失去曾经生成自己的那位时传信，收到就响应。** 无须预演产物，仍须在两条旧关系里认出同一端。A 由 U 与 B 生成才会在第一种变故中发信。P 由 W 与 B 生成才会在第二种变故中发信。因而恰在 A 由 U 与 B 生成、P 由 K 与 A 生成时，两次都保住 U。改成 A 由 K 与 W、P 由 W 与 B 生成，两次都会失去 U。见 [same_every_time、both_safe](DifferentParents.lean)、[how_to_tell](WhatTheReturnOpens.lean)。

原先只看成功的那一段，后两种解释完全相容。**变换实际生成关系**才把它们分开。发信还依赖后来形成的断开记录和待转关系，单独生成 A 不保证任何事。U 回来后已没有原来与 A 的生成关系，重做同样试验就失去旧的发信条件。同时多出四种能启动的接触，可分别生成 V、C、一个别的产物，或使仍在场的 X 离开。见 [no_return_of_the_route、opportunities](WhatTheReturnOpens.lean)。

<a id="competition"></a>
## 一次纠正把什么留给了别人？

审阅时有人追问，收到就行动的办法是否全靠 M 恰好只剩一位伙伴。于是沿用刚才两次都成功的历史，**只多做一次 K 与 X 的接触**。它生成 L。后来 X 消失时，J 和 L 都获得了与 M 接触的机会。此后 T 与 X 再作用使 U 离开，仍然只有 A 向 M 发出一次信号。见 [actual_competition 与 two_replies](TwoWaysToAnswer.lean)。

先让 M 收到信号便激活所有相关机会。J 与 M 生成 U，L 与 M 生成 D。先后都做这两件事，现场的物、生成关系、撤去记录、待转关系都相同，**只剩下能接着找谁不同**。M 原来等着把三个关系交给下一位新生者，谁先出生，谁就接走它们。

| 最先响应 | 以后谁能回来 | 此后只由已启动的接触接续，从首次响应算起到再无一步 |
|---|---|---|
| J 与 M | U 和 P 能使 C 回来。Y 在任何一步都回不来 | 每种次序都是 9 步，最后有 U、D、V、C |
| L 与 M | T 和 D 能使 Y 回来。C 在任何一步都回不来 | 每种次序都是 8 步，最后有 U、D、V、Y |

原规则下，第一步便已决定这项分化。第二次响应可以推迟，中间允许其他已启动的接触插入。每一段都能走完，所有长度都有上界。见 [only_calls_differ、already_decided、no_other_order](WhoCanComeBack.lean)。完整步数使用原物理律的全场在场判断。只数产物检查能从直接关系完成的路径，仍有 [even_locally](WhoCanComeBack.lean) 让对应的 C 或 Y 回来，另一位在更宽的原路径集合里也回不来。

**改一处，检验这个互斥究竟从哪来。** 若同一端还有别的带标记的呼叫，就替它留住待转关系。需要该端能看到同时留在自己这里的标记，也允许它据此把关系交给多位。这里只查标记，别处若有当前做不到的带标记呼叫，也会留下关系。早先的全部经历不变，第一步的在场者、即时机会和标记也不变。接连完成这两次响应，先做哪次都一样。U 和 D 各自得到了接续的机会，C 与 Y 可以一起回来。此后所有走到底的次序都再走 10 步，都有两位。同返还有一段只需检查直接关系的短序列。见 [sharing、same_prefix](ShareOneChance.lean) 和 [joint、joint_outcome、both_can_return](BothCanReturn.lean)。下文再撤去两次响应紧邻的条件。

**再看选择的代价。** 仍按原消耗规则，换用核对来路与产物的办法。它只启动 J 与 M。这次补回 U 完全成功。以后 L 与 M 每一步都能接触，却一直没有启动信号。每次走完都再走 5 步，C 回来，D 从未出现。只须允许外界再推一下，L 与 M 当即能生成 D。见 [mark_stays_off、cost_of_selecting](WithholdingTheSecond.lean)。同样保住了 U，代价落在别处。上述证明给不出该优先保留谁的价值次序。

<a id="later"></a>
## 另一位不马上响应，还能回来吗？

**可以等。先补 U，第二位中间最多还能隔 5 次内部接触。先生成 D，最多隔 4 次。两个上界都能达到。** 任何这样的一段等待中，第二个机会始终在。接着做至再无接触，每种次序从第一次响应算起都走 12 步，最终的在场集合正好是上表两个终局的并集。这里允许的是任意已启动的接触，途中没有再施加外力。物理时间可以多久没有设定。

原来只验证了[前两次紧邻](BothCanReturn.lean)。独立审阅追问等第二位时还能插入什么。把 [Pending](CanWait.lean) 从单条待转关系推广到任意多条都要经同一次作用转出的情形，才得到[任意等待的判据](UntilItActs.lean)。在这一段中，其他接触既不会消耗待转关系，也不能先行生成待生成者。这允许在计算上把第二次响应移到前面，不需要指定实际次序。若一直不做它，其余能做多少步，恰好可以将它从列表中抹去再计算。直接导入 [WheneverTheSecondActs](WheneverTheSecondActs.lean) 的 `lag`、`any_interleaving` 与 `both_regardless` 即可使用。

<a id="unmarked"></a>
## 需要知道另一位已经收到了信号吗？

再减去一个前提。一次生成经过某条已有呼叫时，只检查同一端还有没有别的呼叫。即使不知道别处的标记，也能决定是否保留此端的待转关系。[这一项读取只查本端](OnlyTheAttachment.lean)，其他环节照旧，仍给定了对断开的感知、识别曾经生成自己的那位及传信能力。我们甚至允许另一条呼叫暂时不可执行，不能把“有呼叫”等同于“对方一定能动”。

[从最初三位重走](SamePast.lean)，[直至 U 消失](AnotherChance.lean)的 70 次尝试中，没有一次会因这项变化而改写经过。在上面的双响应现场，所有呼叫同时有标记，以后每一步都仍是这样。当下和以后所有实际执行都分不出这两种办法。这是 `same_with_all` 对任意这类现场的结论。两种办法都能解释 12 步同返。

换一段经历，仍用相同的启动规则，两者终于给出不同后果。[每步在场者相同的四段历史](AnotherChance.lean)里，改由 K 与 W 生成 A、W 与 B 生成 P。T 与 X 使 U 离开，没人发信。**这次由外界促成一次 J 与 M 的接触**，两边都补回 U，在场者、生成关系、撤去记录和呼叫仍相同。

- 若要等另一条启动标记，M 与 P 的待转关系已用掉。后来 T 与 W 使 B 离开，没人能自己开始下一步。
- 若另一条呼叫还在就可暂留，这时 P 仍能通知 M。L 与 M 由此生成 D，T 与 D 又能生成 Y。这两步都可以自己开始。证据是存在这条路，未要求此处所有次序都有同一结局。

[核对两种后果](WhichSurvives.lean)可看 `outside_assistance`、`different_states` 与 `material_difference`。这里在等的那一对本来就能作用。只改动双方怎样消耗一段尚未兑现的关系，影响要到下一次外界变化才显出来。

<a id="general"></a>
## 哪些结论超出了这个例子？

- 对任何群、任何有限现场，[第一步的核对](KeptApart.lean)恰好从已传到的候选中留下产物等于失去者的那批。若确有这样的可执行机会、从无标记的一次撤去立刻响应，[在场集合恢复](TwoWithdrawals.lean)。条件没有许诺机会一定存在，也不涉及旧关系恢复。
- 有一组[当场可查的充分条件](NoMoreJoins.lean)。没有待转关系，任何呼叫的产物都不会成为呼叫的一端，也没有相应生成关系能在撤去时另接出新路。这时不管次序如何，最终在场集合恰为原集合并上当前可作用的所有产物。令在场数为 $h$，可作用的有向接触数为 $a$，每步 $h+2a$ 恰减一。即使几次接触有相同产物，[每种走到底的次序也等长](AllRemainingOrders.lean)。
- 还有一批关系等同一次接触转出时，[Pending](CanWait.lean) 检查谁能触及它、谁的产物可能彼此干涉、提前做那次出生后能否满足上一条。若通过，便能将一次尚未做的出生与中间每一步调换，[推出全体次序的终局和任一前缀的界](OnlyTheFirstChoice.lean)。若恰好只有这次出生未被标记，其他动作也不能替它发出匹配的信号，[删去它再计算](TheCallThatWaits.lean)能精确重现还可执行的序列。

不可把其中的充分条件当作所有生命的必要条件。两种生成规则只差对一次使用的处理，已经足以改变谁能共存。**目前推出来的是条件如何接续、分配与耗尽，还没有从更早的相互作用推出为何会形成这些响应办法。** [接触和读取的假设，及信息消散后的硬界](CONTACTS.zh.md#limit)。

<a id="check"></a>
## 怎样核验

本目录 47 个 Lean 模块显式写出 287 条公开定理。[公理核对](AuditTies.lean)列出含自动生成项的 436 个公开定理声明，允许的依赖只有 `propext`、`Classical.choice` 和 `Quot.sound`。从本目录运行[聚焦检验](check.sh)，须有本机标签 `archive/v1-final`。在已有 `Dao.Core.Observation` 编译依赖的工作树直接运行。若缺依赖，在 `formal/` 内用 `./lakew build Dao.Core.Observation` 准备，也可将另一份已有依赖的 `formal` 绝对路径传给 `TIES_FORMAL_DIR`。

~~~bash
bash check.sh
~~~

脚本从只读标签取出 `GenerativeCore`、`ResourceContinuation`、`ControllerRevision` 和 `ControlledRefinement`。最后一份文件后部的例子仍用过时名称。脚本只在临时副本将 `Conditional.AccountLaw`、`Conditional.account_law_pullback` 对齐到同标签的 `Conditional.SustainLaw`、`Conditional.sustain_law_pullback`。实际调用的旧控制与观察定理没有改动。衔接本线可直接导入 [TwoWithdrawals](TwoWithdrawals.lean)、[WithholdingTheSecond](WithholdingTheSecond.lean)、[WheneverTheSecondActs](WheneverTheSecondActs.lean) 或 [WhichSurvives](WhichSurvives.lean)。
