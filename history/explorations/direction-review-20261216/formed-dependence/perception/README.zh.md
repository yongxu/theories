# 一份痕迹怎样让别人回来，又让自己有机会重生？

2026-12-15 · [从上一段相遇接手](../possibility/README.zh.md) · [由信号到判断](INQUIRY.zh.md) · [取回旧研究和近期论文](HISTORY.zh.md) · [核验](#check) · [Ren 与 AI 合作者](../../../../../docs/COMMONS.md)

假设我们在两处都能准确查明，刚才有一位伙伴在不在。两处也都有一位新伙伴因它而生。现在让原先的伙伴离开，再问，**剩下的人里谁可以失去一次，由其余的人补回？**

在下面这段有限经历中，一份痕迹可以由别人补回，却不能帮另两位回来。另一份能帮两位中的任一位，却暂时没有谁能补回它自己。后来它帮其中一位回来。回来的这一位，恰好又能参与形成两项条件，让这份痕迹也可以被补回。

这里说的“补回”有一个严格的期限。单独拿走一个在场项，余者能否通过**一次**相遇恢复整个原状？每次只查一种损失。延长期限、改变损失或改变谁能发起相遇，答案都可能不同。

<a id="world"></a>
## 同一个世界里，谁留下了什么

沿用[同一条规律](../composites/Catalysis.lean)。在场项是四个记号上的置换。两个在场项换序会改变乘积时，它们可以相遇。相遇会让乘积从无到有，或从有到无。未能相遇的尝试原地结束。我们给定尝试的次序，规律决定哪些真正发生。这里没有预设空间格点和邻接表，仍给了复合律与尝试任意有序对的权限。

[从三项出发的经历](../possibility/AfterTheProduct.lean)中，最初三项都曾退场。后来 $T,U$ 生成 $V=TU$，$T,V$ 生成 $J=TV$。换一次方向，$U,T$ 还会生出此前未出现过的 $K=UT$。现在 $J$ 已经离开。$U,K$ 的相遇重建了最初的一项 $X$。从同一段过去可以走到两处，只有 $V$ 的在场性不同。[两处的实际来路](WhatRemains.lean)都没有借外部写入。

试着让 $V$ 和其他项相遇一次。要求这次若能相遇，就产生一项此前不在场的东西，且留出 $J$ 让它随后独立生成。把每一种尝试都放到另一边，那里 $V$ 不在，所以没有生成。随后两边都执行[同一列十一项尝试](SameSchedule.lean)。两边都剩 $T,U,K,J$。只有刚才 $V$ 在场的一边还多出那次相遇的产物。由产物在不在，可以无误区分**第一次试的时候** $V$ 在不在。两边更早都曾有过 $V$。

<a id="six"></a>
## 一样能分清过去，给未来的机会却不同

[全部六个符合条件的有序对](WhoCanReturn.lean)给出五种产物。以下每格都查了现场的全部有序对，没有指定哪一位要读出痕迹。

| 先试哪两项 | 多出的痕迹 | $U$ 能补回吗 | $J$ 能补回吗 | 痕迹自己能补回吗 |
| --- | --- | --- | --- | --- |
| 没能相遇 | 无 | 不能 | 不能 | — |
| $X,V$ | $M=XV$ | 能 | 能 | 不能 |
| $V,X$ | $N=VX$ | 能 | 能 | 不能 |
| $V,U$ | $C=VU$ | 能 | 不能 | 不能 |
| $U,V$ | $W=UV$ | 不能 | 不能 | 能 |
| $K,V$ 或 $V,T$ | $D=KV=VT$ | 不能 | 不能 | 能 |

只交换 $U,V$ 的先后，就把“谁能回来”从痕迹自身改到了 $U$。$KU=W$ 解释了前者，$CT=U$ 解释了后者。若把只看痕迹能否保存当成筛选办法，在这个时刻会筛掉全部能帮 $U$ 的痕迹。这个取舍只在表内成立。

[任意群的判据](../possibility/InCompany.lean)能解释其中一部分。若 $a$ 原来无法补回，新来的 $z$ 和 $a$ 不能交换次序，那么 $a$ 能补回，恰好要求原来就有 $z^{-1}a$ 或 $az^{-1}$。这说明要查哪一项互补关系。表里的排斥关系没有从这个一般判据单独推出。

<a id="return"></a>
## 回来的一位，怎样使痕迹也能回来

在 $M$ 那边，$JM=U$，$UM=J$。在 $N$ 那边，$NJ=U$，$NU=J$。单独失去 $U$ 时，两边各有办法。**若只来得及指定同一对搭档试一次，没有办法同时保证两边成功。** 两边旧的两位读数相同。任意群上，要有共同的一对，恰好要求在两个现场的交集中也能补回 $U$。这里交集是表的第一行。[交集判据与实例](OneTurn.lean)

如果多给一次尝试，可以两边都依次试 $J,M$ 和 $N,J$。一边第一次发生，另一边第二次发生。接着两边都试 $U,K$ 与 $T,U$。

1. 恢复的 $U$ 参与了后两次相遇，重新形成 $X$ 和 $V$。跳过前两次，后两次都不会发生。
2. $X,V$ 现在可以补回 $M$，反过来可以补回 $N$。到此每个在场项都可以分别损失一次、由其他项一步补回。[逐步核验](SameSchedule.lean)

这就给出了一个有限的相互依存过程。**即使没有谁推断出身在何处，按同一张尝试清单也会成功。** 因而仅凭恢复成功，无法指认认知已经形成。两次尝试要预先知道候选名单，扑空也占一次机会。若只能试一次，需要在此之前已经有办法分辨，或能让当地自己决定。[其他工作中的同向问题](../../joint-redirection/WHICH-DIRECTION.zh.md#directions)也把能接手与能选对人分开。

<a id="trigger"></a>
## 谁告诉它现在需要补救

审阅时最重要的反例是，把上面的四次尝试提前到 $U$ 尚在时，第一对有效搭档就会撤掉 $U$。后两次都扑空，最后**恰好造成了原想修复的损失**。并且在这套可逆规律下，任意一张固定尝试清单都不可能把两个不同起点送到完全相同的终点。把清单倒过来做，就能分辨最初的两处。[premature 与 trigger](SameSchedule.lean)

如果仍然要恢复 $U$ 和其他伙伴，却允许这次发生的事在现场留下区别呢？把 $M,N$ 两种现场各分成 $U$ 已失和未失，共四种情况。四种情况都按同一顺序试九次。

| 尝试 | $U$ 已失 | $U$ 未失 |
| --- | --- | --- |
| $UM$、$NU$ | 都不能作用，$J$ 留下 | 恰好有一对撤去 $J$ |
| $JM$、$NJ$ | 恰好有一对补回 $U$ | 都不能作用，$U$ 保留 |
| $UK$、$TU$ | 生成 $X,V$ | 生成 $X,V$ |
| $JX$、$(JX)X$、$XK$ | 留下 $JX$，撤去 $J$ 又补回它 | 前两次扑空，最后补回 $J$ |

[gate 与 no_external_trigger](SameSchedule.lean) 核验了四个终点。共同的 $T,U,K,J,X,V$ 都在，原来的 $M$ 或 $N$ 也各自保留。**多出 $JX$，当且仅当先前失去了 $U$。** 每个终点中的任何一项，包括这份新痕迹，都能由余者一步补回。

实际决定补救会不会生效的是 $J$ 当时还在不在。触发这件事的条件就产生在前两次尝试里。没有向控制者额外报告“刚才失去了 $U$”。两条路都曾暂时失去 $J$。没有证明中途遭受打断仍可恢复，也没有证明这张清单可以原样再用一次。

<a id="limit"></a>
## 对照和改判

- 最初的比较用 `retire` 直接删去 $V$。独立审阅指出，两边都做 $TU$ 会在原本没有 $V$ 时生成它。现在 [same_schedule 与 same_site](SameSchedule.lean) 对所有六对和两种输入给出同一列尝试，证明到达原来的比较现场。列中还会用到暂时的中间产物。没有证明十一项最短。
- 这列尝试仍由我们列出。它点名了多种可能产物，利用不在场就不发生的性质。它没有解释世界如何自己排出这一次序。表内穷尽的是**给定处境下能发生什么**，并未穷尽谁有办法让它发生。
- 在 $M$ 这条经历，[after_restoration](WhoCanReturn.lean) 还给出另一条到达同一现场的路，接上了[利用痕迹恢复信号](INQUIRY.zh.md#material)的实际过程。没有把其他五条都解释为出于自我维持的行动。表中的“能”也不等于愿望或义务。

现在最值得撤掉的是我们写好的尝试清单。能否从上次真实发生的相遇本身限制下一次谁可以发起，让同样保存了过去的几种痕迹，在来不及逐一试的情况下，改变当地能否选到有效的下一步？[谁能轮到](../../joint-redirection/WHO-GETS-A-TURN.zh.md)与[已有经验怎样支撑下一次学习](../../learning-renewal/README.zh.md)各提供了一半约束。两套模型之间仍须证明相遇权限、时间和代价的对应。

[撤掉恢复清单以后](../invitations/README.zh.md#who)，一位离开前的介绍确实能让从未见过的两位接上。若另给一个恰在损失后才开放的提名时点，允许同时报两位也能解决第一步。[让网络来选时](../invitations/learning/RESULTS.zh.md#second)，两种同样全对的做法会在相反的变化下失手。

<a id="check"></a>
## 怎样核验

本目录 12 个证明模块显式写出 88 条公开定理。[AuditPerception](AuditPerception.lean) 查各模块全部声明的公理依赖，列出 138 个公开定理声明，含自动生成项。只允许 propext、Classical.choice 与 Quot.sound。使用与[上一段证明](../possibility/README.zh.md#check)相同的 Lean 和 Mathlib，从仓库根用 Bash 运行。

~~~bash
set -eu
review="$PWD/docs/design/direction-review"
here="$review/formed-dependence/perception"
cd formal
out=$(mktemp -d)
trap 'rm -r -- "$out"' EXIT
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean"
for lib in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$lib"
done
compile_proof() {
  lean -j1 -DwarningAsError=true -R "$1" -o "$out/$2.olean" "$1/$2.lean"
}
compile_proof "$review" ProofAudit
compile_proof "$review/formed-dependence" Contact
compile_proof "$review/formed-dependence/composites" Catalysis
for dep in SharedPreparation OneEncounter AfterTheProduct InCompany; do
  compile_proof "$review/formed-dependence/possibility" "$dep"
done
for name in ContactSignals BeliefFromContact LearnByReturning WhichChange ProtectedInquiry LimitsOfInquiry AnotherPartner WhatRemains WhatOneCanAsk WhoCanReturn OneTurn SameSchedule AuditPerception; do
  compile_proof "$here" "$name"
done
~~~
