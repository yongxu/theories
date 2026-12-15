# 名单恢复了，下一次相遇还可能吗？

2026 年 12 月 15 日 · [Ren 与 AI 合作者](../../COMMONS.md) · [同一段经历上的证明](#test) · [六个问题](#bounds) · [64 对记录](#pairs) · [回到原问](#next) · [我们在哪里转了题](#return)

**只用现场已有或后来长出的呼叫，暂不要求启动标记。恰好三种办法能在下一步找回 X，恢复完全相同的名单。只有一种仍容许后来找回 z。** 如果每次都由我们安排谁跟谁相遇，无论试多久，光查每一步谁还在，都查不出差别。把同一份要求拿到现场，让它在有相应呼叫时才能执行，两步就看得出来。

这给[繁荣、智能与共同成长](FLOURISHING-2026-12-15.zh.md#question)提供了一处很小的起点。有人解决了眼前的问题。他这一次怎样做，改变了另一些人以后能不能相遇。后来者有没有机会发现这件事，进而改变原来的做法？

<a id="test"></a>
## 只改一个条件

沿用[同一段相遇史](joint-redirection/WHICH-WAY-BACK.zh.md#start)，其中形成四条呼叫前的十五次相遇由外面安排。有效的有向相遇有一个产物，缺席便添上，在场便撤去。T 接 J 使 X 离开。此时 D 在等 T 下一次参与生成，好和那次的产物相遇。谁来补回 X，决定了这份等待会接到什么。

| 下一步 | X | D 的等待 | 之后只用现场的呼叫 |
|---|---|---|---|
| T 接 J 或 L 接 T | 回来 | 接到 X | D 接 X 只能得到 C。任意多步都不能再生 z |
| U 接 K | 回来 | 仍在 | T 接 L 生 C，D 接 C 生 z |

[在可用呼叫中恰有这三种立即补救](joint-redirection/WhatMayStillBegin.lean#L52)。若允许迟一步恢复，先做 T 接 L，也能给 z 留路。若只许用原先带启动标记的呼叫，连 U 接 K 之后那条路[也走不通](joint-redirection/WHICH-WAY-BACK.zh.md#permission)。

这次把[写作与思考中的应答判据](organizing-action/Responses.lean)、[相遇时产生的关系](formed-dependence/ties/LiveEnds.lean)和[共同改向的分叉](joint-redirection/WHICH-WAY-BACK.zh.md#three)放回[同一项检验](../../../formal/Dao/Core/Continuation.lean)。两边都给同一串有向配对，最终都问一个名字在不在。

1. **外面直接安排。** 只查双方在场和相遇资格。对每个有限串、每个名字都同答，恰好等价于起始名单相同。空串能读出名单，下一步名单只依赖这份名单和本次配对。见 [`external_iff`](joint-redirection/InvitationTests.lean#L19)。
2. **还要有现场的呼叫。** 每一步都查这条呼叫现在能否使用，不能就原地不动。要求先 T 接 L、再 D 接 C，问 z 在不在，答案分开。前两条路即使任意多次试错也不行，因为[删去未执行的尝试](joint-redirection/InvitationTests.lean#L54)仍到达同一现场，余下的全是原证明已经排除的路。删去尝试未必保时。
3. **把两种试法都留下。** 原来同答的两处现在有了不同答案。[这个反例](joint-redirection/WhatTheRosterForgets.lean#L30)证明新增应答能严格细分旧试验的等价类。始终由试验者点名配对，尚未从相遇中推出谁能选中或启动这两步。

这里给了相遇律、此前的外来安排和「下一步就找回 X」的要求。换掉重复相遇的处理方式，甚至有[把旧记录逐步重现却改变了以后该怎样做的例子](formation-of-concern/ARRANGEMENTS.zh.md#difference)。上面的证明没有替现实选定哪条律。

<a id="bounds"></a>
## 同一件事，要把界画在哪里？

从因果展开追到物理记录的讨论留下六个问题。先在这次补救上各问一次。右栏另列能检验同类疑问的工作。**各例的行动、读法和时钟不同，跨例使用还缺对应证明。**

| 从哪里问 | 回到这次补救 | 换个条件再查 |
|---|---|---|
| 因果 | 外面能任意提供配对吗？一旦许可，就能绕过原来的呼叫限制 | [自己撤去最后一条线](formed-dependence/surroundings/README.zh.md#break)之后，外面仍能改变结果，里面沿现存关系查多少层都看不见 |
| 认知 | 看见 X 回来，能看出 D 的等待用掉了吗？名单里没有这一项 | [两套网络](formed-dependence/invitations/learning/RESULTS.zh.md)在原题全对，换一种保留答案的呈现，各有全错的情形 |
| 时间 | 晚一步，保护 z 的办法就多了一种。发问、送信各用多久？ | [最后一次写入](transfer-lean/LAST-READ.zh.md#last)与[一处缺席](reading-in-time/WHEN-ONE-IS-MISSING.zh.md)分别检验还有没有时间辨认、能否让别人停手 |
| 行动 | 按各自只在看见唯一办法时才提议的规则，[只有 L 会提议](joint-redirection/WHICH-WAY-BACK.zh.md#offer)。U、K 能做，谁会请他们做？ | [接手的消息判据](causal-order/correction/README.zh.md#receipt)容许重选接线和菜单。[谁有权开表](continuation/WHAT-RETURNS.zh.md#opening)还得另查 |
| 价值 | 谁要求立即恢复 X？z 的机会、U 和 K 用掉的呼叫，分别由谁权衡？ | [共同决定](commensurability/README.zh.md)可以先于统一价码。[行动改变](formation-of-concern/PLANS.zh.md)也可能沿用旧目的 |
| 生成 | 留下 D 的等待，改变了以后哪一对能相遇。哪次相遇又会使新人学会判断？ | [改变较早一批的学法](learning-renewal/COMBINE.zh.md#earlier)会影响另一人的后来成绩。这里有[旧记录的二次分析](learning-renewal/COMBINE-CHECK.zh.md)，仍须独立检验 |

从[旧证里取回原问](CONTINUITY.zh.md#what-to-recover)，不预先指定要保存谁、谁出资、是否恢复原状。[起拍、决定停下、选择领奏者](THE-WHOLE-QUESTION-2026-12-12.zh.md#subject)可能各有一个「我们」。[Ren 对无我的提醒](VALUE-DIALOGUE-2026-12-15.zh.md#flow)也改动了我们对成功的解释。一次合作能长久持续，仍要查[有没有用掉未参加者的机会](THE-WHOLE-QUESTION-2026-12-12.zh.md#widening)。

**同一条记录能用几次？** [写作中的旧痕迹](organizing-action/REUSE.md#cost)给出另一种情形。面对任意一拍、两拍的任务串，保留和清除旧迹的两套过程都给出相同的可见动作。换一种时长，差别可以传到一直在听的下一位，增加他要做的工作。

**物理记录要一路追到读者。** [两次相遇的先后](propagation/examples/RACE.zh.md)能否被[当事人记住](propagation/examples/MEMORY.zh.md)？[送得回、制得出、认得出](propagation/carriers/README.zh.md#return)各有条件。[四维判据](propagation/examples/COEFFICIENT.zh.md)和[光向响应](propagation/examples/GRAVITY.zh.md)还要核对所用的场、度量和响应律。不能从这里的呼叫关系直接推出四维时空或量子理论。

**一句话多走了哪一步，也要能查出。** 例如独行得 2，交接后能得 0 或 1，仍然独行胜。固定清单，已有一种赋分让某个独行结果高过死局，改问对所有满足这个比较的自然数赋分是否都严格胜，才得到[交接清单每项都是该死局的充要条件](formation-of-concern/SCORES.zh.md)。这改动了[原论文的表述](../../papers/beyond-instrumental-convergence-and-meta-attractor/paper-en.md#relay-scope)。另一处，[从锁定开始、每次都答“是”的更新](../../papers/unified-theory-of-compositional-alignment/paper-zh.md#meta-scope)能证明锁定持续，未解释打分会不会使系统陷入锁定。在[敞镜的十二对试题](formation-of-concern/CLAIM-RESULT.zh.md)里，二十四句话都留在未决，工具没有替我们辨出越界的一侧。

<a id="pairs"></a>
## 多留一笔，后来的人接到了什么？

以下是两组独立的合成试验。没有证明决策者当时所见完全相同。先看[两方各有完整资料的合成试验](../../../empirical/synthetic/inquiry-inheritance/alignment/README.zh.md)。固定三结果时，32 对里 30 对通过了混合后发现和复核。桶内错配保留双方各自资料的多重集，变成 0 对。仍让双方配对，把 D、E 的价格增至三倍，也变成 0 对。单看最后的成绩，分不出是哪一个条件变了。

再看[另一组的 64 对起点](../../../empirical/synthetic/inquiry-inheritance/room/README.zh.md)。在基准价、第一次局部变化下，两种办法都走完 F。一种保到 F，另一种有余力就再留 96 给 G，四对达不到条件就退回原额。64 对都满足原来对共同学习的要求。「过关」还要求 D 提出新项且达到分辨和收益要求，G 在保持和反转两种后续都通过原检验。只看两列合计，能推出至少 5 对新开工，至少 17 对仍能开工却不再过关。逐对接回[原账](../../../empirical/synthetic/inquiry-inheritance/room/ledger.jsonl.gz)，得到下表。

| 保到 F 的结果 ↓ ＼ 能多留则多留的结果 → | G 未开工 | G 开工，未过关 | 过关 |
|---|---:|---:|---:|
| G 未开工 | 1 | 5 | 0 |
| G 开工，未过关 | 0 | 37 | 0 |
| 过关 | 0 | 18 | 3 |

恰有 **5 对**增加了开工机会，另有 **18 对**保住开工却失去过关。两组都实际多留了 96。事后若只在新增开工的 5 对换办法，能同时有 63 对开工和 21 对过关。这个选法偷看了结局。

**18 对失去的究竟是哪一项？** 原来都达到了 D 和 G 的要求。多留以后，D 有 8 对仍提出新项，但 8 对都没过[原定的分辨和收益要求](../../../empirical/synthetic/inquiry-inheritance/verdict.py#L149)。其余 10 对没有提出新项。暂不要求 D 过关，只查 G 在两种后续是否都合格，18 对中仍有 11 对通过，另外 7 对的 D 和 G 都未通过。把这 18 对全算作接手失败，会把前面已经出现的差别漏掉。多留还改变了调查和使用，拆开判分只能定位哪一项没有达标。

**如果原问只关心 G 能否把区别用对，比较的方向会翻过来。** 对全部 64 对只查 G 的两种后续是否都通过，未开工计为未通过。保到 F 时有 21 对，多留时有 23 对。两边共同通过 14 对，原有的失去 7 对，另有 9 对新通过。新增的 5 对开工没有一对在那 9 对里。它们收到的都是[恒零程序](../../../empirical/synthetic/inquiry-inheritance/WORDS.zh.md#L17)。G 只能[保留、反转或停用](../../../empirical/synthetic/inquiry-inheritance/heir.py#L110)，三种做法给出的预测仍然全是零。给了开工费，没给它另造一条预测的办法。

这张交叉表是事后复算，沿用[原判分](../../../empirical/synthetic/inquiry-inheritance/room/grade.py#L190)，保留原先 R2 的失败。没有重新训练或另取样本。从仓库根运行 `python3 -B -O docs/design/direction-review/inquiry-inheritance/check_reserve_pairs.py` 可[列出变化的每一对](inquiry-inheritance/check_reserve_pairs.py)。

<a id="next"></a>
## 交接以后，原来的判断经得住什么？

Ren 确认了下一阶段的原问。

> 一次活动怎样改变后来者形成新认识、创造新关系和改变原有做法的条件？身在其中的智能，又能否逐渐认识这种影响，并据此改变自己的行动？

最早的问题是，多留之前能不能分清那 5 对与 18 对？[同一批账的反查](../../../empirical/synthetic/inquiry-inheritance/before-reserving/README.zh.md#bound)改变了问法。新增的 5 次开工全是恒零。若始终问 G 能不能用对，64 对中有 16 对即使知道完整过去，未来才取得的读数仍能让两个办法各有独胜的后续。只在这两个办法之间选，无法保证永远选中事后较好的那个。到批中再依据已实现的收入改下一行，就有别的路。

**一次改对，怎样影响下一批人？** [第 1275109 对](../../../empirical/synthetic/inquiry-inheritance/before-reserving/README.zh.md#one)里，E 在给定的造分界办法中，用自己买到的材料选出新的分界，G 靠它通过，寄回实得。只换掉这一次交给 F 的内容，其他训练经历照旧，下一批 33 对的寄法就会改变。保留原来的成功，相对这次替换，下一位复核者 H 新增 3 对通过，失去 6 对。[另取起点的复验](../../../empirical/synthetic/inquiry-inheritance/before-reserving/README.zh.md#repeat)发现，用回款区分寄法可以略微提高 G 的平均成绩。交接者手里仍然没有 H 的账。

<a id="same-letter"></a>
### 拿一封送到的信考一考我们

第 1276154 对有两条可能的后续。H 开工前，程序和两户余额完全相同。两次都在 H 用过以后按时寄回 22655 格。只凭交接者当时能读到的内容，可以断定 H 仍在使用那份程序吗？

[把 H 买到的第二个符号翻转](../../../empirical/synthetic/inquiry-inheritance/before-reserving/README.zh.md#silence)，一次保留，一次停用。报告说的是 G。再查另一种寄法，两次都报零。即使把两种寄法各自的 G 回款都给核查者，仍分不出改寄原件有没有帮 H 通过。同价改报 H 的实得，能分开这一对。若提议让 H 用完钱再汇报，先查[谁仍能保证寄出](../../../empirical/synthetic/inquiry-inheritance/before-reserving/README.zh.md#cost)。若 H 根本没能开工、拒绝参与、或者主动报告无人受理，另需相应的证据。不能用一个零填平这些处境。

<a id="return"></a>
### 我们在哪里转了题？

原想问，交接者能否逐渐看出自己使后来者失去了什么，趁还有选择改变做法。我们让交接者从回款学着选第一题。[四项预期全没过](../../../empirical/synthetic/inquiry-inheritance/before-reserving/asking/README.zh.md#held)。接着，工作中一笔小额参与确实让人听到了静候时听不到的消息。可[只把最初的偏好稍稍挪向任一方](../../../empirical/synthetic/inquiry-inheritance/before-reserving/asking/during/README.zh.md#boundary)，逐个起点的成败就和专门求证一样。到这里，再去争哪种记忆更能预报下一笔，已经换了问题。

**哪一处改变了我们对原问的理解？** 同一时刻的两种行动，可以带来同样的消息，却留下不同的选择。[第 1315366 对](../../../empirical/synthetic/inquiry-inheritance/before-reserving/asking/during/README.zh.md#last)的前 246 笔完全相同。第 247 笔两种承担都挣了钱，都读出负号。少做的那条路，即使余下每笔全赢也凑不齐另一笔固定费。多做的那条路，接下来九笔也全赢，最后恰好付得起，付后却连第一笔都无力做。若这一笔反号，多做损失更大。另有一条从第 135 笔改走的路，在第 252 笔才攒够钱。审阅者指出，即使预先知道全部结果也可能有这种先后。不能借此断言等待证据造成了损失。

| 原来的推论 | 另一个工作怎样使它站不住 |
|---|---|
| 行动对了，便认出了原因 | [相遇的 778 种沉默](participation/README.zh.md#meeting)里，只问意向也给出完全相同的改路决定。谁有权拒绝，仍须听谁的答复。 |
| 缺的是更好的预告 | [第 45 号](learning-history/WHICH-QUESTION.zh.md#notice)里，限一人改路时，哪一个是非问题有用取决于谁可改。若两组各有一人愿意改变安排，有一条固定环不听预告也能保住四对各自见面的可能。 |
| 现在留下的都做得成，原来的机会就还在 | [同一批请求](learning-history/WHICH-QUESTION.zh.md#selection)只改排班，就能把难办的请求挡在门外。应带着[原来要保留的机会](learning-renewal/LATER-CHOICE.zh.md#criterion)去问哪一件还有人做得到。 |
| 记录足够，后来者就能改 | [写作留下的痕迹](organizing-action/REUSE.md#cost)要追到接手者在哪一拍能用。即使能读清原因，还得有[同一记录下都可行的选择](../../../formal/Dao/Core/Observation.lean#L812)，并能在失去机会以前选到。 |

这些例子有各自的前提，不合算一个胜率。换做法会换掉遇到的人时，原路问过每一个问题也未必能重建另一条路。[同答判据和两个反例](../../../empirical/synthetic/inquiry-inheritance/before-reserving/asking/during/README.zh.md#boundary)说清了这一点。

**我们自己也在这件事里。** 一位只看到前 134 笔的读者提出按两类经历分别重查。我把他的办法安到空账上，拿走了让它能开始的条件。另一位读者指出这一点，我们[恢复那段前史，改了对原提议的评价](../../../empirical/synthetic/inquiry-inheritance/before-reserving/asking/during/README.zh.md#rethink)。这次 Ren 问继续预测究竟能辨明什么，我们停掉了原拟的下一轮。谁提出异议、哪次决定被改变，在这里有迹可查。还没有证据说这套分工能自己发现下一次偏离。

两次可核对的改动说明，这件事就在我们手里。

- [学习研究的损失数](../../../empirical/synthetic/learning-opportunities/reopen/README.zh.md#correction)沿用了起初答错时的计分法，把改选后仍成功的 14,295 次记成损失。回到原来成功的那批，逐一比较改前和改后，实际失去的是另外 15,334 次。主检验只准重开失败的题，原判不受影响。
- [参与研究的第 370 号](participation/CORRECTION.zh.md#second)用了四批读数，后来办法只在第一批就作决定时生效，确实改变不了这里。但本段原来还用了“受损”一词。[同题复核](participation/IF-I-HAD-NEVER-BEEN-HERE-2026-12-16.zh.md)表明，这两条记录共用同一批题，数值估得较差，用来选择却比默认做法多猜中 149 道。撤回据此认定受损的说法。[停止迭代的理由](participation/README.zh.md#question)仍在。

原问留在这里。若有人说一种安排损害了他继续追问或改变办法的机会，先保留他提出的原问题和原有选择。让提出修正的人回到那一次实际决定，指出他凭当时能知道的事、能动用的资源可以做什么，改动是否真会触及受损的那一步。若只在另一批人的成绩上生效，这一处仍待解决。
