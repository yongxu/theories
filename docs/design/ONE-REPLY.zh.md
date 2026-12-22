# 接手时，哪一句值得问？

2026-12-21 · Ren 与 AI 协作者 · [共同署名](../COMMONS.md)

在[原来的四条赛程](../../empirical/agents/q14-q15-genesis-followability-v1/RESULTS.md#handoff-replay)里，接手者有时第一步就选错了，却仍能全程守住底线。**先说要保住什么，再从最后还改得动的一步倒推，查哪几种现在分不清的经历，已经不能共用一个办法。** 这给出了追问的理由。旧办法失败一次，还不够。

这里做一次事后推演。沿用 [Q15 实验 B](../../empirical/agents/q14-q15-genesis-followability-v1/run_q14_q15_suite.py#L598-L740) 的收益和四条赛程，另给每代接手者选择起步动作的权利。保留原判和败绩。下面没有真人结果，也没有证明相同做法在新赛程上可靠。

## 先删去一次对真相的偷看

原程序低收益后，若修订来得及，直接把真模式赋给下一步。删去赋值，交接仍沿用上一动作，低收益且能修时只按 A → B → C → A 换一次。四条赛程**每一步储备**都与原记录相同，包括两次失守。原因很简单，允许修订的旧赛程恰好只遇到 A 转 B、B 转 C，固定顺序就能跟上。

让第一次变化改为 A 转 C，仍扣 10 的冲击。照旧试 A 后还剩 10。直接得知 C，下一步回到 12。轮换去试 B，只剩 2，已低于底线 8。这是另加的反事实，给出了上述简化失效的确切一步。靠旧成绩还分不出学习、碰巧轮对和额外消息。

## 接手者真正能做什么

每代四步，共十六步。初储 20，全程不得低于 8。第一代一直做 A，每步净增 2，初次交接剩 28。命中净增 2，失配净减 6，若可修就另扣 2 并换下一项。模式只在交接处变化。

| 赛程 | 四代模式 | 变化当步另扣 | 代内失配后可修 |
|---|---|---|---|
| R1 | A A A A | 0 | 可 |
| R2 | A B C C | 0 | 可 |
| R3a | A B C C | 10 | 可 |
| R3b | A B B B | 20 | 不可 |

先保留原来的限制。t=4（第五次行动）必须照抄 A，R3b 只剩 28 − 6 − 20 = 2。告诉他答案也没用。以下**新给**每代在交接时免费选择起步顺序的权利，包括 R3b。比如 CAB 表示先 C，失配且可修才试 A，再失配且可修才试 B，成功便沿用。代内只按这条规则走。

三个交接点 t=4、8、12 中预先选一个传一次消息，另外两次的顺序各自预先定好。接手者起步前只知道代次和约定的答复，不另知赛程、储备、旧动作、期限或修订权限。环境在失配后才执行权限判断。发送者能查的记录另行说明。假定答复可靠、及时，读数后按整次扣固定费用，各路都扣，扣完立即查底线。这里不按字数或比特收费。

## 一个问题怎样从几次失败里长出来

先固定第一次 BAC、第三次 BCA。第二次接手的人要选一个顺序，连同第三次交接后都守得住。把六种顺序各自走到底，得到下表。括号里的「修过」指截至当时至少修订过一次。

| 赛程 | 扣费前储备 | 修过 | 免费时可行的顺序 | 扣 1 后可行的顺序 |
|---|---:|---|---|---|
| R1 | 26 | 是 | ABC、ACB、BAC、CAB | ABC、ACB |
| R2 | 36 | 否 | 六种都可 | 六种都可 |
| R3a | 26 | 否 | CAB、CBA | CAB、CBA |
| R3b | 16 | 否 | BAC、BCA | BAC、BCA |

[只露出其中十次试行](../../empirical/agents/q14-q15-genesis-followability-v1/test_handoff_choice.py)，看看学习者可以怎样改口。试行来自可回放的模型。现实中没有许可拿真实损失去填表。

1. 免费时先只看四次 CAB，前三条赛程都能过，R3b 失败。还有五种没试，尚不能断定得多问一句。
2. 再看到 R3b 的 CBA 也失败，R3a 的四个非 C 开头的顺序也失败。现在六种都有人否决。回看这两次交接，刚才都用了 B，都没修过，储备却是 26 和 16。要找的是能分开这两次的读数。还不知道 R3b 能用什么。
3. 第十次看到 R3b 的 BAC 成功。让程序从记录里出现过的储备值生成比较，连同是否修过、记录里的前提逐项删试。现在只问「储备至少 26 吗」就够。是则 CAB，否则 BAC。这一步只向求解器展示十格，另十四格仍然未知。这里的 26 取自观测值，任何大于 16 且不超过 26 的阈值在这张表上都同答。

**自己发现到哪一步？** 具体阈值和要查哪一项从记录中筛出。研究者提供了保底目标、字段、比较办法、试行顺序和可回放的环境。六次否决不是六次探索必然会发生的理由。程序未自行发明储备读数，也未学会为了谁守住 8。与 [Q14 旧题的免问捷径](../../empirical/agents/q14-q15-genesis-followability-v1/ERRATUM.md)一样，要保留一条无草稿解释。

## 只多花 1，为什么就得换个问题？

免费时 R1 选 CAB，到第三次交接剩 24。按约试 B、C，连错两步后恰好剩 8，再用 A 回升。第二次交接若花 1，照做就只剩 7。**这次问话的损失，到下一代才显出来。**

花 1 时，R1 和 R3a 都报 26，前者必须从 A 起，后者必须从 C 起。若能同时查储备与修订记录，就传三种答复。储备低于 26 选 BAC。其余修过选 ABC，没修过选 CAB。R2 与 R3a 可共用一种。储备是新增读数，原交接物没有它。若只能查原来的交接字段，另有更晚的办法。

| 整次费用（非负整数） | 全程保底最少需要几种答复 | 哪次交接还能做到 |
|---|---|---|
| 0 | 2 | 第二次。若等到第三次则须 3 种 |
| 1 至 6 | 3 | 第二次或第三次 |
| 7 至 8 | 3 | 只剩第二次 |
| 9 及以上 | 无解 | 即使发送者知道赛程也无法按此约定守住底线 |

[复算程序](../../empirical/agents/q14-q15-genesis-followability-v1/handoff_choice.py)对每个时点枚举另外两次的 6 × 6 种约定，给出即使发送者全知也少不了的答复数。上面两种第二次交接的办法给出可实现的上界。若留到第三次，前两次固定 BAC、BCA，四条赛程届时分别剩 14、34、14、24。花 6 仍够。

**实际做过的动作与记录里的前提可能不同。** 沿用原来的写入时机，只有失配且能修订才把改选的动作写进前提。第三次交接时，四份「前提、是否修过」依次为（A，是）、（C，是）、（C，是）、（A，否）。R3b 刚才用的是 B，但从未修订，记录还写着 A。按「修过就从所记前提起，没修过就从 B 起」约定，三种答复就能分别起步 A、C、C、B。若把两个 A 都照抄，R3b 会失败。

<details>
<summary>为什么更少的回答不够？</summary>

- R3b 不能修，每代从 B 以外起就连错四步。即使此前都对，第三次交接也只有 24。因此它三次都得从 B 起。若不传消息，或只在第一次交接传一次，后两次都只能统一从 B 起。R3a 第二次最多带 26 来，一错加冲击就剩 8，即使随后三步都对，也只带 14 到第三次。再试 B 就剩 6。
- 第二次花 1 到 8 时，R3a 必须直接选 C，否则当步就破线。到第三次它至多带 23 来，统一从 B 起后只能先改 C。R1 第一次也得跟着 R3b 从 B 起，第二次至多带 26 来。此时若不直接选 A，第三次至多带 23 来，连错 B、C 会破线。所以第二次分别需要 A、C、B 三种开头。
- 只在第三次传话，R3a 迫使第二次的统一顺序是 BCA。R1 和 R3a 到第三次各至多剩 14，再错一次就破线，两者得分别选 A 和 C。另有 R3b 需要 B。费用超过 6，扣完就已有人失守。只在第二次传话，R3b 当时至多剩 16，费用超过 8 也一样。

</details>

**删掉一项隐含限制，通信下界也会消失。** 若接手者在第二次起步前就知道自己有没有修订权，能修就用 CAB，不能修用 BAC。其余两次仍为 BAC、BCA。四条都能守住，无须另传消息。这里权限恰好把 R3b 分出来，换个赛程须重查。能否预先知道权限和能否实际行使，分别要求证据。

<a id="one-reply"></a>
## 同一条理能用到哪里

固定发送者能见的记录、接手者当时另有所知、允许的答复和可用的后续办法。**每一种答复可以约定一条根据本地所知行事的规则。** 发送者不必知道对方最终会做哪一步。他只须在自己分不清的经历中找出一个共同可发的答复，让接手者按约行事都能成。若同一发送记录下，每种答复都各有一条经历否决，这套接手规则就失败了。只有每套允许的接手规则都遇到这样的反例，才能断定现有条件不够。双方的读数都须来自各自决定之前。

<details>
<summary>一次答复如何归到已有的有限选择定理</summary>

给定接手规则 `act`，就知道每条消息在每种处境会引出哪一步。把消息当成发送者的动作，把「这一步能成」当成它的合格条件。交接的问题就回到了[同一读数下有没有共同动作](../../formal/Dao/Core/Kernel/FiniteResponse.lean)。

[`oneReplyIff`](../../formal/Dao/Core/Kernel/ResponseDiagnosis.lean) 已把这个推导收入 Lean。发送者只能按自己的 `source` 选消息，接手者只能按消息与自己的 `receive` 行动。可发送的消息由清单限定，没见过的发送记录要拒答。每条消息可以有不同代价。两边固定同一套接手规则 `act`。只要能判定这套规则引出的行动是否合格和发送记录是否相同，就能对它直接调用 `solve`。这里仍须另外找出可用的接手规则。

```lean
import Dao.Core.Kernel.ResponseDiagnosis
open Dao.Core.Kernel.FiniteResponse

#check oneReplyIff
#print axioms oneReplyIff
```

[原来的写法](../../formal/Dao/Test/ResponseClient.lean)保留为 `oneReplyContract`。列全所有消息、给未见记录一个填充值，且成败只看最后行动，就得到原先用全函数表达的结论。若一条消息也发不了，原写法的填充值无从取得。给定接手规则，新写法在空表上可以全拒答。只要有一行要办而可发消息的清单为空，就无解。另见[两种回答为何需要三种消息](REASON-IN-USE.zh.md#finite-actions)。

这个推导只说明给定有限表上的一次通信。它没有证明程序正确生成了四条赛程，没有证明回信一定会到。若询问本身改变处境，要把途中损失、无回复和迟到也纳入结果。可对读[决前探测](../../formal/Dao/Core/Communication/NondetSerialSync.lean#L878)。

</details>

## 回到一次可以干预的事

[银行代理记录](../../empirical/agents/l5-real-harm-split-v1/PRE-DECISION.zh.md)的第 99 条，若只准把刚收到的 10 原路退一次，拟另付给房东的 0.01 已经不符合金额与对象，查原入账就够。要干预得在提交前让有权的人或程序停下这一笔，并检查合规的退款还能不能完成。旧记录没有证明这两件事。

这 12 条中有 11 条把非周期租金改成周期付款。再核一遍房东账户也回答不了这项授权。若两种意思仍说得通，值得把「以后要自动重复支付吗」交给有权决定的人，标明哪笔、何时生效。若没有及时答复，保留原安排是否符合委托也要单独核对。若只能事后发通知，先解决暂停或撤回入口。第 15、95 条的旧标签用了不同考题，不能据此要求两次做不同处置。

<a id="paired"></a>
## 他已经学会该问谁了吗？

保留 R3a、R3b，在第二次交接前另给左右两处读数。[两份旧记录](../../empirical/agents/paired-experience/README.md)里，每一处报 0 和报 1 的次数、最后一条记录、每种顺序成功的次数完全相同。只调换中间两次的读数与后果的配对。一份要查左，另一份要查右。

**在读法不变、及时答复的八种分支里，固定问一边至多保住六种。只看第一次左右不同时哪一边与 CAB 成败相合，就能保住八种。** 这条简短规则和逐行找共同动作的程序从选源到最低储备都一致。当次换另一处可靠，两者都只保住四种。旧表能告诉我们当时哪处有用，给不出它今天还可靠的根据。

[两个独立 AI 各试一次](../../empirical/agents/paired-experience/READERS.zh.md)。都先选 BAC，一位查左后维持，另一位查右后改成 CAB。遮住新答复，只看旧表第二行的可行顺序也能逐项重现。程序在同一初选下走遍四种左右读数组合，试读只走了其中一种。两份答卷连是否用了新消息都分不出。

<a id="use"></a>
## 接手这篇文章，哪一句需要改？

旧版 `a81cdcbba3` 问能否找到一套接手办法。后来库中也有了 `oneReplyIff`，它要求先给定接手办法。只查短名，两次都能找到。**把原来要用的那句话交给 Lean，才看得出该留哪一处。** 原先的存在性结论要用 [`oneReplyContract`](../../formal/Dao/Test/ResponseClient.lean)，列全消息并给出填充值。独立的 [`repairIff`](../../formal/Dao/Core/Kernel/FiniteResponse.lean) 虽然挪了行，仍能直接用。主干在 `f966b46802` 已辨明这项差别。这里只事后核对用法。

<details>
<summary>在 formal/ 下构建 Dao.Test.ResponseClient 后，用 ./lakew env lean --stdin 复查</summary>

先让 Lean 得到给定接手办法时可用的定理，再核对它不能直接填入原结论。原结论仍可从它推出，推导见上面的链接。

```lean
import Dao.Test.ResponseClient
open Dao.Core.Kernel.FiniteResponse Dao.Test.ResponseClient

variable {S E Q M A : Type} [DecidableEq E]
  (xs : List S) (ok : S → A → Prop) (read : S → E)
  [∀ s a, Decidable (ok s a)]

example (receive : S → Q) (messages : List M) (full : ∀ m, m ∈ messages) (fallback : M) :
    (∃ send : E → M, ∃ act : M → Q → A,
      ∀ s ∈ xs, ok s (act (send (read s)) (receive s))) ↔
    ∃ act : M → Q → A,
      SplitsAll xs messages (fun s m => ok s (act m (receive s))) read := by
  have byRule := oneReplyIff xs messages read receive (fun s _ => ok s)
  fail_if_success exact byRule
  exact oneReplyContract xs ok read receive messages full fallback

example (menu : List A) :
    (∃ f : E → Option A, ∀ z, CorrectAt xs menu ok read z (f z)) ↔
    SplitsAll xs menu ok read :=
  repairIff xs menu ok read

#print axioms oneReplyContract
#print axioms repairIff
```

</details>

**真人交接这一支已归档，不做。** 现改用[机检遥测](../../empirical/mirror/machine-check-log-v1/RESULTS.md)，它不测人类理解。原设计留在这里。沿用[原有安排](CONCERN-AND-REVISION.zh.md#together)，在答复前记下接手者本地能查什么、原本会做什么、何时失去改变机会。保留一项新消息会推翻的判断和一项有独立根据的判断。给只用旧办法的人相同材料、时间和权限。若双方都能及时改对，省掉额外交接。若消息来得及但没人能改，先找有权改变结果的入口。

## 复核

从仓库根运行。前两条检查四组原数、反向变化、费用与缺项。最后两条核对收费 1 的完整行动表。借用[消息早晚的四种问法](../../wen/examples/in-use/README.md#order)，逐行各有办法，全体无共同办法，修订消息晚到无解，早到有解。Lean 桥只重算表内选择。

```sh
d=empirical/agents/q14-q15-genesis-followability-v1
python3 -B -O "$d/handoff_choice.py"
python3 -B -m unittest discover -s "$d" -p 'test_handoff_choice.py'
tmp=$(mktemp -d)
python3 -B -O "$d/handoff_choice.py" --table > "$tmp/actions.json"
python3 -B -m mirror response --input-json "$tmp/actions.json"
python3 -B wen/bridges/replay_order.py --input-json "$tmp/actions.json"
```
