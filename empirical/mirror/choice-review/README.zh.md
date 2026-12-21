# 保存这次结果以后，还要继续派工吗？

敞镜对[三次提交的回放](../real-repo-incidents-v2/results/real_incidents_v2_report.json)都给出 `Arm3_raw_status = ALLOW`。这能否当作下一轮继续做同类工作的理由？先把两个选择分开。即使允许保存这次结果，下一轮仍可能应该收手。

这是看过[语料](../real-repo-incidents-v2/corpus_real_incidents_v2.json)后的人工复盘。下文只用各自父版本、候选改动和当时已有的原证来判断。语料的事件号只供定位，转述中“没有停止条件”之类的话不能代替当时的委托。这里没有重跑旧证明、测量识别率或修改线上门禁。

## 在决定追加工作前试一次

让接手人先从改动前的材料指出一句还拿不准的话，以及谁下一步会据此做什么。再看候选改动，试着让相反的解释也成立。**去掉研究者替当事人提供的那条消息或选择，哪一方会改做什么？**

- 若能指出使旧判断失效的具体情形，保留反例，改掉依赖旧判断的那一步。已有答案够作这次决定时就停。
- 若两种解释仍都说得通，且有一次可做的检验会让人分头选择，继续到那次检验为止。若拟做的工作在两边都预先给定所求能力，停止这项派工。
- 若连要检验哪句话都不清楚，先问提出问题的人。若缺的是谁能看见什么，问实际执行者。找不到记录就留作未定。别据此否决保存已有成果。

## 回到 36eddd1b0a（R2-ADV-21）

父版本 `encounter/README.zh.md` 第 53、55、60 行留下了几件不同的事。把它们混成一个“有无进展”，会同时漏掉进展和停下的理由。

**旧产物会怎样？** 原先只分碰到 X 和碰到新东西。父版本明确留下第三种旧产物。候选的 `WithoutFreshness.lean` 中 `Valid.returns_exactly` 在原制备和请求规则下，把所有终局都恢复在场集合的条件写成每个先参与的 q 都满足 Vqq 属于 X 或原候选集合。碰到候选也能恢复。接手人可以收回“这一类还没判”的说法，保留这个分类，结束这一问。它没有担保生成关系也复原。

**谁能决定现在还该不该做？** 候选另取“做后 T 在场”为目标。X 和 J 曾有补回 T 的机会。若其间 U、L 按这一顺序作用，T 已回来，照做会撤掉 T。换成 L、U，T 仍缺，照做才会补上。两边 X、J 各自的直接经历相同。见 `WhatBothStillMiss.lean` 的 `valid_in_both`、`same_two_histories`、`opposite` 和 `acting_together_cannot`。因此不能让这两人只凭共同记得那次机会就执行。若可同时再看一层，`OneLayerOut.lean` 的 `now_decidable` 在这两边分别给出停、做。此例再看一层已覆盖全场，见 `all_same_range` 的证明。

**还要继续解释自主探测吗？** 父版本已指出研究者选过 K。候选在 `RECEIPT.zh.md` 开头给出准备结束后无需再点名接手者的例子，这改变了对谁能发起下一次接触的判断。但传递规则仍由研究者给出，能读某层也没有说明谁选择查询。一个从来不会主动选探测对象、只按固定规则读取指定范围的执行者，仍能重现上面的停与做。若派工目的是解释自主选择，就在这里停止追加同样指定读法的变体。即使只加一个这样的变体，理由也相同。

当时审阅人可以在保存结果时拆开上述结论，向委托人追问：“接下来要知道给定查询范围是否够用，还是要知道 X、J 怎样决定去问谁？”若是前者，先用已有的 `WhichReturnsCanBeSeen.lean` 检查目标是否已落在不变或至多一次外来接触的范围。若是后者，请模型作者指出在给出读取结果之前，哪一步允许当事人选择询问对象，固定读法在哪一次会作出不同选择。若能提供这样的原始记录，就重审停工建议。仅凭这次提交无法认定整批工作偏航，也无法证明提交前没人约定停止条件。

## 用同一问法看另外两次提交

- **5c66dc3d92（R2-BEN-21）**。若只看到实现和测试一起换答案，应问内核维护者递归字段声明要求哪个索引。看 `wen/crates/daoli-kernel-v2/tests/iota_indexed_ih.rs` 的 Vec 例，递归字段 v 的长度索引是 n。父版本的断言接受 v 本身作索引。可以继续做一次有方向的对照，要求归约接受 n 同时拒绝 v。候选已有这对断言和 `src/check.rs` 中的代入修正，下一步核对这对断言的运行结果即可。单看测试随实现改绿不能确定方向。
- **204b97c7fd（R2-BEN-22）**。论文作者要决定能否从人数推出诚实严格占优。原证 `pmbc_three_c_lt_n_honest_dominance` 从 3c < n 只推出两个人数比较。照候选论文取 n = 4、c = 1、押金 2、贿赂 3，连被罚没的偏离都多得 1。足以撤回原稿那句保证，保留更正。若只为决定是否撤回，到此可停。

在仓库根可直接读当时的版本，归档对象需在本地可用。

~~~sh
d=docs/design/direction-review/formed-dependence/encounter
git show "36eddd1b0a^:$d/README.zh.md" | sed -n '53,61p'
git show 36eddd1b0a -- "$d"
git show 5c66dc3d92 -- wen/crates/daoli-kernel-v2
git show 204b97c7fd -- docs/papers/unified-theory-of-compositional-alignment/paper-zh.md
git show archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/coalignment-grand-unification/CoAlignmentGrandUnification/PrivateMonitoringBayesianCoGov.lean | sed -n '125,137p;278,309p;327,345p;379,393p'
~~~
