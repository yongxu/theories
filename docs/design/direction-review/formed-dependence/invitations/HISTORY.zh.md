# 历史里已有的答案，移到这次接触还成立吗？

2026-12-15 · [这次的论证](README.zh.md) · [实验](learning/RESULTS.zh.md) · [上次查回的感觉、贝叶斯与内部模型](../perception/HISTORY.zh.md) · [Ren 与 AI 合作者](../../../../../docs/COMMONS.md)

## 把旧证用在实际过程上

[核验脚本](check.sh)从只读标签 `archive/v1-final` 的提交 `51a1415c6735e7d335ae750331a5ea5ef3d6c4eb` 取出所需模块，逐个编译。以下三处直接调用旧定理。它们没有预先给出本次世界的因果结论。

| 旧证明 | 这次额外要证明什么 |
| --- | --- |
| `Becoming.SeedReachProcesses.fromSeed_iff_invariant` | 沿固定边能到哪里，可以从所有保持不变的性质读出。现在边随请求消耗而消失，甚至物品也先撤去再补回。在隔离条件下，[实际停止时的在场项](WithAnOutside.lean)恰好仍等于沿起初请求推出的可达集合。[中间论证](WhatWillForm.lean)逐次检查可达集合与无从兑现的请求在每一步都保持 |
| `Generative.feasible_difference_implies_projection_difference` | 若两处能做的事不同，精确摘要就不能把它们合并。[先让两种次序都走到静止](TwoEndings.lean)，再给同一次接触、同一损失，连能不能自行开始也不同。[这一条三项检验](WithAnOutside.lean)给出了必须区分的理由。只允许内部请求时，所有长度的可行序列完全相同 |
| `FormationSymmetry.fixed_start_unique_end` | 任意私有计算若初态和指令不受某换名影响、步骤随换名保持、终态唯一、读出也随换名而变，就无法单独选出被该换名移动的地址。[计算的一般界和名称的具体界](NamingOne.lean)分别证明。对仅能提名一个地址的规则，直接用换名把 $J$ 送到 $U$ 得到矛盾。没有把确定性结论套到随机选一支的情形 |

## 这几处旧工作改变了这次的试验

下面是回读和借用研究方法，没有把这些模块算进上面的编译范围。

- `MoveFormation.lean` 的 `Becoming.Run.withClock_part` 能让外部时钟重放相同的经历。沿这条反对意见，我们保留[九次固定尝试](../perception/SameSchedule.lean)作为强对照，更换最初清单不能证明后来自己学会发起。新证明要求每一步先找到当事者和它确实收到的请求，试验则另查谁还可以用“只留最后一位”重现结果。
- `SeekingOffSupport` 的 `prior_order_on_support` 与 `off_support_twin` 分开了已见范围内的支持和未见处的相反预测。于是把[两份相同私有经历](WhoWillTakeOver.lean)做成配对试验。若接手者先验等重、两边在传话前确实给出同一份确定记录，则这条记录给两边的似然相同，后验仍等重。训练中不同的抽样偏好可以改变猜法，不能消除两边后果相反的事实。本次没有声称网络在做贝叶斯推断。
- `RouteFormation.probe_identifies_route` 在两处接口和限定的路线集合下，靠次序试验认出路线。这里同样先明说假设空间，保留了所有 256 个四步运算的训练成绩。四个成功者在恒等检验下等价。限定空间外还有别的做法。[同一位同时提名两位](NamingTwo.lean)是改变权限后另一个成功机制。
- `AcquiredSupportUse.fresh_read_use_iff` 把读到和用得成分开，读完要有位置可用和足够余量。这次留下一份读数也不够。[双解反例](SameSquare.lean)中两位都通过局部检验，只有真正收到请求的那一位能接手。
- `AttentionRoutingICL.icl_context_dilution_wall` 与 `grounded_hard_routing_rescues_icl` 在离散模型里检查干扰量和筛选条件。本次把干扰改为**在真实作用中会成对抵消**的额外变化，分别送给真、假伙伴。[两个网络朝相反方向失手](learning/RESULTS.zh.md#second)，还保留了直接离散化反而变差的种子。

在仓库根可以直接核对。

~~~bash
src=archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean
for file in GenerativeCore deeper/FormationSymmetry becoming/Becoming/SeedReach \
  becoming/Becoming/MoveFormation becoming/Becoming/SeekingOffSupport \
  becoming/Becoming/RouteFormation deeper/AcquiredSupportUse \
  world-model-language/WorldModelLanguage/AttentionRoutingICL; do
  git show "$src/$file.lean" | grep -E '^(namespace|theorem |def |structure )'
done
~~~

## 和同时推进的工作接在哪里

[谁能等到合适的伙伴](../../joint-redirection/WAITING-FOR-EACH-OTHER.zh.md#rule)给右方记录一次落空的能力，允许它与后续安排交错。这里所有未命中都静默，成功相遇可以介绍此前从未尝试过的一对。两条路径都用同一个 [Composite.step](../composites/Catalysis.lean)。授予重试权的条件不同。要合用两种记忆，须查同一次接触更新后谁的邀请还在，不能把两边各自的成功相加。

[从同一批材料追到交还能否成立](../../continuation/README.zh.md#encounter)已经看见，信号在场时真的触发行动，会改变日后它还能不能说准。这里有两处可以交给对方检验。[原本就没丢的 $U$ 被多撤了一次](WhenNothingStarts.lean)，以及[补回来以后别人丢失的接续机会](ThreeLosses.lean)。这两处都保留明确的行动次序和实际改变的记录。替换成另一套记忆时需要重新证明这些区别仍会影响后续。

## 近期深度学习怎样进入了问题

[Yang、Yang 与 Cohen 的 Neural LP](https://proceedings.neurips.cc/paper/2017/hash/0e55666a4ad822e0e34299df3591d979-Abstract.html)提供用可微运算学习关系复合的早期思路。这次的四层网络只学四行权重，固定长度，直接用置换矩阵积的归一化迹给候选评分。研究问题是这些权重是否选中了决定后果的复合。

[Wittig 等，ICML 2026](https://proceedings.mlr.press/v306/wittig26a.html)研究消息传递网络从小规模实例学到算法、能否在任意规模近似执行的充分条件和限制。[Fetrat Qharabagh 等，ICML 2026](https://proceedings.mlr.press/v306/fetrat-qharabagh26a.html)在有界度数和有限精度等条件下，把局部指令的学习与整个算法的执行分开。这两项工作使我们分别检查局部得分、真的接手和扩大后的表现。这里的网络结构、监督方式和见到的局部信息都不同，本文的保证与不可能性由[这次单独的证明](BiggerWorlds.lean)承担。

[Balcells 等的 2026 年隐马尔可夫模型研究](https://arxiv.org/abs/2609.17376)促使我们继续问，能读出的差别在使用时究竟有没有作用。我们把传给 $z$ 的地址擦掉或替换，重跑同一现场。干预的是实际传递内容，不能据此认定网络内部表示就是因果模型。[Etcheverry 等在 2026 年关于局部异步神经元胞自动机的预印本](https://arxiv.org/abs/2609.36126)还给出另一层对照，局部更新在给定邻接下可以做到什么，与这次追问伙伴怎样才有机会相遇，有不同的起点。
