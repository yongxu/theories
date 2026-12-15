# 回查旧证，怎样把“会调节”和“理解了原因”分开

[共同形成的过程](README.zh.md#trigger) · [动作、记录和信念](INQUIRY.zh.md#prediction)

## 已经有过的答案

旧研究覆盖了这条路上几乎每个单独的问题。下面取回的是证明的前提和结论。没有把归档项目整体移植或重新编译。

| 原问 | 只读标签 `archive/v1-final` 中的出处 | 能接回什么，还缺什么 |
| --- | --- | --- |
| 外界怎样进入内部 | `Blanket.lean` 的 `Blanketed.agent_through_sensory` 与 `BlanketCouplings.lean` | 给定感觉、行动、内部、外部之间的依赖限制，可以追踪影响经过何处。画出这条边界仍不足以产生一个会辨认的主体 |
| 自己选择实验，能纠正错误吗 | `LumpedSeeking.lean` 的 `posterior_ratio_kept`、`seek_tied` | 每个可做实验下两种解释都有相同似然，按过去资料选择实验也不能把它们分开。这里更早追问，哪些实验现在才做得成 |
| 贝叶斯更新何时可靠 | `PosteriorConcentration.lean` 的 `posterior_tail_tends_to_zero` | 有限假设、真者先验为正、与其余正权重候选可区分，独立同分布下后验偏离真者的概率趋零。行动改变下一次能试什么，这项独立同分布结果不能直接套用 |
| 怎样形成能调节的内部模型 | `LearnedInternalModel.lean` 的 `learned_internal_model`、`learned_regulates` | 已知线性递推的阶数上界 $d$，精确的前 $2d$ 个样本可用于检验。没有界时延迟脉冲能骗过有限前缀，调节还要闭环非共振等条件 |
| 一份回报能否既修改预测又支持下一次 | `GenerativeEpisode.lean` 的 `joint_relations_include_revision_and_support` | 同一实际回执参与写入与续期。捕获、阶段和更新规则仍已安装 |
| 神经网络怎样承载这些差别 | `WorldModelBridge.lean` 的 `intCoherentDict_lifts_to_real_coherent` | 有限整数特征字典可以在条件下转到实值空间。表征可以实现，还需要展示学习如何产生它，以及行动有没有用上它 |

从仓库根按下列顺序核对原文。

~~~bash
set -eu
src=archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean
for p in becoming/Becoming/Blanket becoming/Becoming/BlanketCouplings \
  becoming/Becoming/LumpedSeeking probabilistic-learning/ProbabilisticLearning/PosteriorConcentration \
  internal-model/LearnedInternalModel learning/construction/prediction/GenerativeEpisode \
  neural-cognitive-dynamics/NeuralCognitiveDynamics/WorldModelBridge; do
  git show "$src/$p.lean" | grep -E '^(theorem |def |structure |namespace )'
done
~~~

## 同期工作的交点

[四份回执](../../LEARNING-FROM-CONTACT-2026-12-12.zh.md)已经把感知接到下一次判断。[学习怎样养回下一次学习](../../learning-renewal/README.zh.md)还对照了保留抄写费用却禁止记录指导查找的结果，第七次断了。这里有一个相反方向的检验。即便没有学习，只要事先排好尝试，也可以在四种输入上恢复同一批伙伴。所以下次要查，若撤去预排的候选名单，过去形成的区别还能否让新的选择发生。

[因果读出](../../../../../formal/Dao/Learning/CausalReadout.lean)在容许的干预族下检查读数是否始终接近。本文的[四类与八类](WhatOneCanAsk.lean)是可手查的精确比较。它们针对两种不同的行动集合。没有证明一般系统的最小表示需要三位。[Transformer 结构的旧分析](../../../../../formal/Dao/Learning/RelationalGenesis.lean)也有残差保留和收缩耗尽的比较。不能从这些结构定理直接推出实际网络会利用哪一位。

<a id="papers"></a>
## 近期深度学习提供了哪些检验办法

- [Balcells 等，NeurIPS 2026](https://arxiv.org/abs/2609.17376) 用 40 个经挑选的隐马尔可夫模型生成输入，在六个开源语言模型中从残差流线性读出隐状态后验，并干预相应子空间检查对预测的作用。放回这里，即使读得出先前的损失，也还要在形成痕迹后、使用之前干预它，检验行动是否依赖它。
- [Warrier 等，ICML 2026](https://proceedings.mlr.press/v306/warrier26a.html) 的 WorldTest 在 43 个交互环境中安排 129 个任务，包含可达性与干预后果。本文可直接给出一组区分题。对旧动作的任意长有限预测都对，新增一次 $UM$ 或改问谁能补回，就可能答错。
- [Thakkar 等，2026 年 9 月预印本](https://arxiv.org/abs/2609.02046) 在 MuJoCo 桌面推动中分开预测哪些物体改变以及改变量。预测改善没有自动带来规划成功。这里用异或描述翻转是我们给的归纳偏置。应保留[同样符合四行的另一种解释](INQUIRY.zh.md#test)，并在保护条件撤去后重新检验。

[旧的 Qwen2.5-1.5B-Instruct 三种子实验](../../../../../empirical/llm/rlvr-anti-self-locking/RESULTS.md)也值得保留。四条预注册假设仅一条通过，三条被否决。它检验的是训练与探索指标，给不了这里所需的因果证据。本次只做数学推导，没有新增神经网络实验。

## 下一次怎样让结论可能失败

先把给定名单的九次恢复当作强对照。让两个机制看到相同局部历史，给同样的尝试次数和中断机会。改变未用来设计机制的搭档组合，把旧名单不能覆盖的情形提前留出。若固定顺序也能复现所有成功，就不能据此把成功归于认知。如果只有利用历史的机制能在截止前选中可用搭档，还要分别擦掉、替换痕迹，区分改变的是实际相遇机会、读到的内容，还是内部预测。三者目前没有被同一次消融分开。

这是后续检验的建议。若转为实测，读新数据前另行预注册，并保留失败条件和全部结果。
