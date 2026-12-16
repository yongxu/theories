# 能回补，还是库存大？

**眼前能多做一次，可能因为原来存得多，也可能因为每使用一次又补了回来。** 两者在当前试验上可以毫无差别。何时有办法分清？若判断会改变接下来要做的事，有限记录究竟支持哪一步？

[一般定理](DIAGRAMS.zh.md) · [回到生生之问](../ALIGNMENT-2026-12-14.zh.md#question) · [亲自核验](#check)

<a id="law"></a>
## 先让两者从同一处形成

从库存和每次回补量都为零出发。两者取自然数。每次存入让库存增加一，安装一次让此后每次回补量增加一。一次使用须有存量，消耗一单位，同时得到回补。空库存仍可存入。没有库存时能不能直接使用，与补入一单位以后会怎样，是两个问题。

[局部变化律](RenewalLaw.lean#L32)给定了这三种操作。[先存再装](RenewalLaw.lean#L70)从空白到达每一对数值，[同一条生成经历的产出唯一](RenewalLaw.lean#L77)。下面允许任意选取这样形成的来源，可以重名、缺项、无限多。操作的来源、能否实际复测、现实过程能否采用这条变化律，仍须另行查明。

把甲换成乙，原有可行试验全都仍可行，[当且仅当](UseLine.lean#L155)三件事都成立。

1. 甲有库存，乙也有。
2. 甲能回补，乙也能。
3. 若乙不会回补，它的库存至少与甲一样多。

必要性用直接连续使用和先存再连续使用这两种试验即可。[充分性](RenewalLaw.lean#L128)从每一步传到全部可行后续，包括有共享节点的图。[不补入而一直使用](UseLine.lean#L128)要求初始存量和回补量都为正。[先存一次再做下去](RenewalLimit.lean#L26)只要求回补量为正。这里回补一份和十份在可行性上同答。若问产量，须另作检验。

<a id="patterns"></a>
## 有限试验能看见哪些区别

在任意一批来源上，给出希望通过的非空集合。要让某一整张图恰好在这些来源上能做成，唯一的条件是[通过者被可替代它的来源换掉以后仍通过](RenewalColumns.lean#L44)。这是因为[一群来源共同推出的一项用途，总有其中一个已经足以推出](RenewalColumns.lean#L25)。若还要求试验有限，[另需且只需](RenewalColumns.lean#L89)被排除的那些**不会回补的来源**有共同库存上限。会回补的来源可以任意多，库存可以任意大。

一个关键不对称来自[有限试验的用量界](RenewalLaw.lean#L178)。任取一张能在某处完成的有限图。只要另一来源的库存够大，不管它能否回补，都能通过这项试验。界取决于这张图。

<a id="record"></a>
## 三个容易混淆的问题

| 问题 | 这条律下的精确答案 |
|---|---|
| 能预先选好一份有限试验清单，解释将来所有选项间的记录吗？ | [恰在所有纯消耗来源的库存有共同上限时](RenewalProfile.lean#L100)。 |
| 看见整份记录后再找理由，容许无限多个目标，每项试验必须有限。能保住所有全图解释吗？ | [恰在有上述上限，或全体都不会回补时](RenewalProfile.lean#L137)。[每个目标只准用一种试验也相同](RenewalColumns.lean#L139)。 |
| 每次只拿到试验成败，能否通过有限轮追问，判断这一个来源有没有回补能力？ | [恰在有上述上限，或所有能回补者都暂时没有库存时](RenewalEvidence.lean#L172)。这里允许根据失败作判断。 |

[第一处差别](RenewalLimit.lean#L63)由任意大的纯库存给出。事前无固定清单，事后仍能按需要检验到足够深。

[第二处差别](RenewalLimit.lean#L72)从空库存的两个来源开始。甲安装过一次，乙没有。先记甲入选、乙明确落选。再让乙相对于每种其他纯库存入选，不标对方落选。要有同一套解释，甲须有一种所有纯库存都做不到的事。先存一次，此后一直使用，恰好如此。每段有限记录只牵涉有限几种库存，[各自都找得到有限试验](RenewalLimit.lean#L46)。整份记录一旦包含无上限的纯库存，[没有有限试验能排除它们全部](RenewalLimit.lean#L50)，允许多种实现也无济于事。

这也解释了为何[每个目标只用单项试验](RenewalColumns.lean#L109)在这里够用，[允许无限后续时也一样](RenewalColumns.lean#L50)。一般情形须另查[共同用途的条件](DIAGRAMS.zh.md#single)。若把多种可达实物合在一个选项下，仍可由[有限代表与共同用途](RenewalColumns.lean#L135)推回片段和全体的关系。

<a id="mixed"></a>
## 同一个选项能拿出不同产物时

一次试验选定一件产物做到底，下次试验可以另选。旧的两条结论分开了。

**把可替代性只算到选项不够。** 甲有一单位库存但无回补，乙没有库存但能回补，第三项可任选甲或乙。第三项的全部用途没有一项单独接得住。因此只让第三项通过，符合选项的替代顺序。但一次试验若能通过，总得由甲或乙做成，无法只让第三项通过。[这三个选项里的每件实物都可形成](MixedUse.lean#L78)，[反例不依赖无穷库存](MixedUse.lean#L87)。

**准确判据仍在产物上。** 要实现指定的选项成败分布，须能在全部可形成的数值对中找出一组实物，恰让每个应通过的选项都能供应其中至少一件，每个应失败的选项都一件也拿不出。[全图](MixedUse.lean#L206)要求这组实物对可替代性向上封闭。[有限试验](MixedUse.lean#L223)还要求在这组实物非空时，全体数值对里组外的纯库存有共同上限。[空集可以让刚形成的空库存立即使用](MixedUse.lean#L197)，试验总失败。

若只问允许多种实现的目标能否改成单项试验，[全图](MixedUse.lean#L54)和[有限图](MixedUse.lean#L61)都仍然可以。某一件产物能做成某一项试验，先找产物或先找试验，结果一样。[这一步与每项供应有多少可能的产物无关](MixedUse.lean#L20)。所以混合后[共同用途仍有单项前提](CommonUse.lean#L34)。上面的反例说明，还需要查能否由一件实物承担多种用途。

[所有记录能否由全图改用有限图](MixedUse.lean#L139)，要逐一看每件能供应的实物 v。把所有拿不出 v 的合格替代品的选项放在一起，它们可拿出的每件产物的库存必须有共同上限。上限可以随 v 改变。这也是充分条件。

[极端情形只要一行](MixedUse.lean#L152)。甲供应能回补的空库存，乙每次可以另选一个任意大的纯库存。甲入选，乙明确落选。甲能在存入一次后一直使用，乙没有任何一个纯库存能做到。可每换一张有限图，乙就能换一件足够大的库存。这时[乙连有限个代表都没有](MixedUse.lean#L168)，正好说明[从全图缩到有限片段](DIAGRAMS.zh.md#scope)为什么得看供给条件。

<a id="answers"></a>
## 追问可不可以补回缺的那一点

只在**同一来源可重现**时讨论。一次问整张有限图能否完成，只收一个成败位，保留失败。没有许诺能在现实中算出任意图的答案，试验轮数也没有折算为操作数、耗时或代价。

- 如果有一项正在回补的来源既有库存也有回补量，且纯库存没有共同上限，[任意策略在它身上走出的任意有限段问答](RenewalEvidence.lean#L46)，某个纯库存来源都能原样给出。这里由生成律推出[有限记录分裂](RenewalEvidence.lean#L56)，再用[核心定理](../../../../formal/Dao/Core/FiniteLog.lean#L96)得到[每个不误报的警报在该轮必有漏报](RenewalEvidence.lean#L62)。漏过的来源可以随轮数改变。
- 如果所有能回补者都暂时没有库存，可以先问能否立即使用，再从原状另问存一单位后能否连用两次。**第一次失败、第二次成功**恰好检出这种潜在能力。任意大的纯库存加上一个空库存但有回补能力的来源，[恰需两问](RenewalEvidence.lean#L199)。这个例子说明两问能辨认与一项正向试验能把所有纯库存排除是两件事。
- [零问](RenewalEvidence.lean#L76)要求范围内答案相同。[一问的完整判据](RenewalEvidence.lean#L113)还包括有库存上限时的直接构造。若每个实际来源都在某一有限轮后能凭记录判准，[两个预先选好的问题就足够](RenewalEvidence.lean#L181)。这个上界只及本律的回补判断。

知道能回补，还不知道继续使用会挤掉什么。要判断是否应继续，还要看改变实际发生在哪里、影响了谁，以及这次取证有没有耗掉改向的机会。[共同改向线](../joint-redirection/README.zh.md#joined)在另有接触和日程的模型里处理后一问。这里没有假定延续任何一个来源天然更好。

<a id="check"></a>
## 亲自核验

把下面保存成 `CheckDiagrams.lean`，从仓库根运行 `docs/design/direction-review/transfer-lean/check.sh --diagrams CheckDiagrams.lean`。省去文件名只查本线。脚本从同一工作树重编依赖，核验逐条公理报告，并调用公共检查器。证明用到 Lean 标准公理。

```lean
import RenewalEvidence
import MixedUse

open RenewalLaw RenewalProfile RenewalEvidence

def candidates : Option Nat → State := latent

example : DecidesAt candidates 2 ∧ ¬ DecidesAt candidates 1 :=
  ⟨sharp.2.2.1, sharp.2.1⟩

example : ¬ Eventually (id : State → State) := by
  intro done
  rcases finiteIff.mp ⟨_,eventuallyIff.mp done⟩ with ⟨k,h⟩ | asleep
  · exact Nat.not_succ_le_self k (h (k+1,0) rfl)
  · exact Nat.one_ne_zero (asleep (1,1) (Nat.zero_lt_succ _))

#guard next .store (0,1) == (1,1)
#guard next .use (1,1) == (1,1)
#guard next .use (1,0) == (0,0)
#check RecordCompletion.comparisons
#check CommonBasis.universal
#check RenewalLimit.allStates
#check RenewalColumns.finite
#check RenewalEvidence.eventuallyIff
#check MixedUse.exact
#check MixedUse.mixed
```
