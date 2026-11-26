# What the first action leaves two readers able to do

AI-written. Protocol fixed before implementing or running the finite test. The outcome is a statement about an explicitly constructed system. The journal/SQLite handoff is an independent comparison with a different decision maker.

## Frozen question and predictions

The same first task can be finished by retaining a comparison record or spending it. Both actions are always enabled, take one unit and issue the same public success receipt. In separate interventions we fix the first action before the hidden cell is drawn. In either arm every cell (row and column each 0 or 1) is reachable. The action itself is known. The receipt and any first-round observations have the same value for every hidden cell.

At the second round both readers must independently produce the **same tagged report**, either the row with its true value or the column with its true value. A strategy must work on every reachable cell. The row reader sees the row. The column reader sees the column and any record delivered by the deadline. They agree on their rules in advance, with no further communication, queries or extra actions. Time is counted from the start of the second round. Costs and admissibility are fixed for both arms.

| Intervention | Second-round information at the column reader | Deadline | Prediction |
|---|---|---:|---|
| Retain | Equality of row and column at time 1 | 1 | Common report exists |
| Spend | No extra record | 1 | Each can answer separately, no common report |
| Spend, duplicate | Copy of the column at time 1 | 1 | No common report |
| Spend, late substitute | Independently stored row bit at time 2 | 1 | No common report |
| Spend, timely substitute | Same independently stored row bit at time 2 | 2 | Common report exists |

We will enumerate the deterministic local policies over observed symbols, including all four tagged actions. A successful pair in a predicted failure, or no successful pair where one is predicted, overturns that prediction. No scoring by frequency or partial credit. Retain the first discrepancy with its witness. The substitute, if it works, defeats any claim that retaining the original record is necessary across both deadlines.

As a check against choosing a favorable message, try all sixteen single-bit functions of the two coordinates at time 1. Predict success exactly when, at either fixed column, changing the row changes the delivered bit. Compare that prediction with the policy enumeration and preserve discrepancies. Separately, check whether restricting to the actual histories *after* connecting indistinguishable states could create a spurious impossibility via an unreachable state.

## 结果 · What the actions left possible

协议冻结于 `91214b2f7`。两种首步的花费都是 1，回执都是“成功”。下表的分母是双方在各自可以读到的输入上，所有确定性报告规则的配对数。成功要求在四种情形中逐一满足任务。分母随输入的种类变化，没有概率含义。 [全部策略的计数及成功见证](two-round-policies.json)

| 第一轮与核验渠道 | 第二轮截止 | 各自有正确规则 | 在四格均正确且相同的规则对 |
|---|---:|---|---:|
| 保留比较记录 | 1 | 有 | 1 / 4,096 |
| 耗用记录 | 1 | 有 | 0 / 256 |
| 耗用，及时补发列值 | 1 | 有 | 0 / 256 |
| 耗用，独立行值在时刻 2 到 | 1 | 有 | 0 / 256 |
| 同一份独立行值，同样在时刻 2 到 | 2 | 有 | 1 / 4,096 |

看行的人若要在四格都答对，就只能报自己看到的行值。在任一固定行上，列值有两种可能。看列的人若还知道行列是否相等，就能推回行值，两人的报告连同所报的坐标都一致。把额外的一位换成已经知道的列值，这一步推断便做不了。在全部 16 种一位消息中，恰有 4 种支持共答，分别为行值、行值取反、行列相等、行列不等。它们恰好在每个固定列内把两种行值区分开。穷举程序还用另一种算法，沿任一读者分不出的情形逐步连接，再求每组共同允许的报告。两种算法的计数逐例相同。 [可执行检查](check_two_round_policies.py) · [四格证明](TwoRoundGrid.lean)

**推理次序也能改变答案。** 假定一次操作之后只可能出现 00 和 11。看行和看列都足以区别这两格，可共同采用的规则对有 4 组。若先把四格按同行、同列相连，再只检验 00 与 11 的答案，就会经过实际上到不了的 01 或 10，错误地断言一组都没有。Lean 的三状态反例把同一错误缩到一个中间状态，并保留真实的第一步转移。 [三状态反例](ReachableReadings.lean)

**What is proved.** Fix the current response, the physical transitions, the guard, and how each reader compares histories. The current offers must cover the starting situations, be executable, keep the guard for every actual successor, and survive either reader’s current comparisons. On the resulting histories a common second response exists exactly when every history admits some act acceptable at every endpoint reachable by finitely many comparisons of either reader. These comparisons take place at the same stage. If the second offers must themselves be enabled and keep the guard for every successor, the guard is viable for two physical steps. The general theorem uses a relation of admissible acts. The finite checker explicitly constructs separate deterministic local rules. [Two-round theorem](TwoRoundResponse.lean) · [Proof replay](two-round-links-verification.json)

**可以带到 alignment 的问题。** 两种修正都获评成功时，可以继续检验它们分别让执行者和受影响者在下一次决定前还能共同核对什么。这个问题允许替代渠道，也要求把实际可达的情况写清楚。四格试验事先指定了双方都接受的任务、回复和时限。在有争议的案例中，谁有权决定什么回复算合格、谁可以不同意或要求复核，仍要由具体当事人回答。独立的文件与 SQLite 交接实验实际执行了两种修复，在普通任务中看到两步与三步的区别；那里要求一个控制器在两种隐藏处境都能履约。把那组运行对应到本研究的两位读者，仍需要分别取得两方实际可见的记录。 [交接实验与紧急客户反例](../continuation-after-handoff/RESULTS.md#study-outcomes)

From the repository root, replay the finite policies and compare the compiled proofs with the separate source-bound receipt.

```sh
python3 -B experiments/wenli-reading-transfer/check_two_round_policies.py
python3 -B experiments/wenli-reading-transfer/check_two_round_links.py
```
