# 从机器学习回到学习本身

[Ren 确认学习主线](DIALOGUE-2026-12-15.zh.md#confirmed) · [与其他主线怎样一起推进](TOGETHER.zh.md) · [成绩上升了，谁从成绩单上消失了？](WHICH-QUESTION.zh.md)

2026 年 12 月 15 日 · [Ren 与 AI 合作者](../../../COMMONS.md) · [原问](../FLOURISHING-DIALOGUE-2026-12-15.zh.md#confirmed) · [六次训练](#xor) · [旧证入口](#archive) · [下一次检验](#next)

一位学习者昨天答对，今天做错了。可能是原来碰巧猜中，可能是把已经找到的区别丢了，也可能区别还在，读它的办法变了。假如他昨天的决定还改变了今天能见到的材料，连纠正这个错误的机会都可能一起消失。

**先把同一段经历追过四个时刻。哪一次开始能分辨，后来还有没有保住，决定时有没有用上，用过以后谁还能重新学？** 这把神经网络的训练、一个人学习和多人共同研究放在同一组问题下。各自靠什么机制做到，需要分别举证。

从这次盘点接着做的[十二组新训练与共同检验](../../../../empirical/synthetic/learning-opportunities/README.zh.md)已有结果。可以[试换一种读法](../../../../empirical/synthetic/learning-opportunities/lab/index.html)，再回到[为什么要收回一次失败的解释](../../../../empirical/synthetic/learning-opportunities/advice/README.zh.md#ceiling)。

<a id="xor"></a>
## 一　四次都没学会吗？

翻回 [EMP1-E2 的六笔记录](../../../../empirical/synthetic/emp1-e2-grokking-parity3-gpu/results/e2_gpu_report.json)。两层 Transformer 学习 16 位里指定三位的异或。每次训练固定 2048 个训练输入和 2048 个验证输入。[程序](../../../../empirical/synthetic/emp1-e2-grokking-parity3-gpu/modal_e2_gpu.py#L176)每千步评估一次，记录首次达到 85% 的步数和最后一步的准确率。

| 种子 | 首次记录到至少 85% | 第 50,000 步 |
|---|---:|---:|
| 50301 | 1,000 | 49.22% |
| 50302 | 4,000 | 100% |
| 50303 | 7,000 | 100% |
| 50304 | 未记录到 | 51.03% |
| 50305 | 1,000 | 51.07% |
| 50306 | 未记录到 | 49.66% |

**最早过线的两次，最后都回到了接近随机的水平。** 旧文把末次接近随机的四次合写成一直困在那里。那会使我们只去解释怎样越过门槛。这里还有另一问，为什么越过以后没有保持到最后？其余两次在采样点未见达标，采样点之间仍未定。只存首次和末次，查不出何时回落、是否又曾恢复，更不能据此认定某种内部机制。验证集反复使用，未另取新测试集。

[原判分](../../../../empirical/synthetic/emp1-e2-grokking-parity3-gpu/RESULTS.md)保留。E2b_H1 用末次均值 0.6683，低于 0.85，失败。E2b_H2 通过，须按[实际输入](../../../../empirical/synthetic/emp1-e2-grokking-parity3-gpu/modal_e2_gpu.py#L209)解释。准确率低于 60% 时，用原始 16 位和截距做最小二乘预测。同一种子里的样本和拟合输入没换，隐藏层没有进入这项拟合。越过 85% 后若再低于 60%，也会被计入。它能作为输入基线，无法说明网络在跃迁前后能否读出这个区别。

### 同一份实验里，主任务全对时丢了什么？

E2c 的六对训练都把模 59 的加法学到末次全对。另问相加后是奇是偶，一组末次平均 0.5243，另一组 1.0000。查看[第 4,000 步以后的损失](../../../../empirical/synthetic/emp1-e2-grokking-parity3-gpu/modal_e2_gpu.py#L263)，前者同时撤掉辅助监督并额外惩罚辅助头的权重，后者继续监督且不加这项惩罚。原差值 **0.4757** 成立。凭这两组还分不开撤掉监督、惩罚输出头和内部表征改变的作用。

这里能直接推得一个小反例。输入 (0,0) 与 (1,58) 的和模 59 都是 0，和的奇偶却相反。**只把主任务的正确类别交给后来者，再聪明的读者也无法保证恢复奇偶。** 这条限制针对给出的类别。分数、隐藏状态和原输入各自可能多带了信息。把两组的主体分别冻结，给同样数量的新样本重学一个读出头，才开始区分原先读不出和重新也学不回。

<a id="map"></a>
## 二　把旧研究按它能回答的事接回来

| 追问 | 能取回什么 | 仍缺的那一步 |
|---|---|---|
| 什么经历值得主动去取得 | [从相遇中学习](../LEARNING-FROM-CONTACT-2026-12-12.zh.md)、[哪次试错还承担得起](../YI-AND-LEARNING-2026-12-13.zh.md)、[不能重置的学习](../learning-seed/README.zh.md) | 给定操作、确定回应和反应类上界时有构造。走错一条路，世界从此全暗，反而最容易预测。要把预测得准与保住可探索的差异分开。 |
| 反馈线路自己能否改变 | [旧装置怎样重建更新办法](../LEARNING-TO-KEEP-LEARNING-2026-12-13.zh.md#updater)、[复查一次先问什么](../learned-review/README.zh.md) | 已有行动所得续养更新部件的构造。备选重建法由作者给出，一种固定做法的均值更高。新问法从何处产生？ |
| 为什么网络能实现某种读法 | [残差与归一化](../../../../formal/Dao/Learning/ResidualAndNorm.lean)、[注意力和上下文学习](../../../../formal/Dao/Learning/AttentionAndICL.lean)、[叠加与低秩更新](../../../../formal/Dao/Learning/SuperpositionAndLoRA.lean) | 构造两层复制头、指定线性注意力等同一次梯度更新、LoRA 切向秩至多 2r，各有条件。仍需从训练历史解释为什么这一次出现了这种结构，并与另一种同样答对的结构分开。 |
| 训练何时稳定、何时改变 | [多特征值稳定边缘](../../../MULTI-EIGENVALUE-EOS-TUBE.zh.md)、[局部实验](../../../../empirical/synthetic/multi-eig-eos-tube-lab/RESULTS.md)、[压缩与泛化](../../../../formal/Dao/Learning/CompressionAndGrokking.lean) | 七项过六项。A4 中二维逃逸 12/12，单轴严格收缩门槛只有 5/12，整项仍败。局部稳定条件不能直接从随机初始化推出何时学会或保持。 |
| 判断在哪里失去 | [TR2 四个模型检查点](../../../../empirical/llm/tr2-stage-b-modal/RESULTS.md)、[双模型微调](../../../../empirical/synthetic/emp1-e1-shallow-refusal-vs-rewrite/RESULTS.md)、[两轮表征干预](../../../../empirical/llm/shared-latent-anchored-erasure-v2/RESULTS.md) | TR2 的 Qwen 基座 F1 中 1600 例输出分数都改变，贪心选择只变 14 例。E1 能线性读出的信号未带来预期的行为回返。后续锚定对照有改善，能力保持和几何预测仍败。内部可读、实际使用、改变后能否保住其他能力，要分别检验。 |
| 奖励怎样改变探索与环境 | [GRPO 第一轮](../../../../empirical/llm/rlvr-anti-self-locking/RESULTS.md)、[换用基座的第二轮](../../../../empirical/llm/rlvr-anti-self-locking-v2/RESULTS.md)、[两种模型在合成渔场中训练](../../../../empirical/llm/la4-stage-b-llm-modal/RESULTS.md) | 第二轮三个配对种子的域内 token 熵全升，MATH-500 的 pass@8 全降，均值 0.5500 到 0.5171。渔场里加入 KL 约束的改善也没在两族都越过门槛。要问新探索能否产生旧策略没有的辨别机会。 |
| 所学能否传下去 | [付费学概念](../../../../empirical/synthetic/paid-concepts/README.zh.md)、[共同重学](../../../../empirical/synthetic/shared-relearning/README.zh.md)、[保留旧程序还是另问](../learning-renewal/COMBINE-CHECK.zh.md)、[下一次学习由谁供给](../learning-renewal/README.zh.md) | 负担一轮调查、用对旧结论、发现旧结论已失效、把新方法交给下一位，可能分别成败。要让后来的收入和损失真的改变下一轮可用的材料。 |
| 新本领怎样改变他人的学习 | [两类网络的反例](../formed-dependence/invitations/learning/RESULTS.zh.md#second)、[64 对交接](../WHAT-REMAINS-POSSIBLE-2026-12-15.zh.md#pairs)、[后来者的纠错机会](../flourishing/README.zh.md#case) | 两类网络首轮各三种子在 352 个单解题全对。第二轮 48 个世界各两种方向，保持正确地址，分别有一种改动让一类网络在 96 个情形全错。训练时仍有研究者逐候选提供成败。要去掉这些未走分支的答案。 |
| 认知、价值和人能否照此解释 | [人类条件学习与瞳孔数据](../../../../empirical/ecological/emp1-e3-neuro-public-blind/RESULTS.md)、[后续未判](../../../../empirical/ecological/emp1-e3-v3-reconsolidation/RESULTS.md)、[同一行动的不同解释](../formation-of-concern/PLANS.zh.md)、[人和 AI](../FLOURISHING-2026-12-15.zh.md#practice) | 原盲测 0/5，另一次因无法唯一指定读数而未判。模拟的人机协作、真人数据、真实语言模型测量和价值判断各自保留原有依据。 |

[旧主干审阅](../../formal-spine-review/reports/06-learning.md)针对当时的七个模块。今天[总入口](../../../../formal/Dao/Learning.lean)列十个。[因果读出](../../../../formal/Dao/Learning/CausalReadout.lean)、[写入与余量](../../../../formal/Dao/Learning/SurgicalReadout.lean)、[从四次损失函数计算平坦度](../../../../formal/Dao/Learning/QuarticFlatness.lean)已经接回了几处当时缺的推导。但[压缩桥接中的那条定理](../../../../formal/Dao/Learning/CompressionBridge.lean#L247)仍以分组 q、代表和解码为输入，证明在所给条件下干扰项趋零。若原问就是训练为何发现 q，还要解释这个输入。

[智能与神经网络](../../../papers/what-is-intelligence-and-why-neural-networks-work/paper-zh.md)与[注意力与压缩](../../../papers/nature-of-attention-and-compression/paper-zh.md)留下了更广的假说。读「必要」时要逐条还原允许的架构、信息、误差和时间。一个受限算子做不到、另一个能做，不能排除第三种实现。

<a id="archive"></a>
## 三　怎样把切仓前的研究取回来

10 月 9 日 Ren 追问形成、保持和实际使用怎样接起来，10 月 12 日又把神经网络、认知和归纳放回同一问。12 月 9 日明确提出统计机器人学和 Transformer 的基础，还要求从关系的形成去追为什么能如此。原始提问留在只读标签里。以下目录按可接回的问题选取，并未把每个旧文件都视作可直接编入当前内核的定理。

在仓库根运行下面的命令。旧版标签对应提交 `51a1415c6735e7d335ae750331a5ea5ef3d6c4eb`，不必切换工作树。

```bash
src=archive/v1-final:sources/15-codex-theory-conversations
git show "${src}/2026-10-09-learning-recursive-selection.md"
git show "${src}/2026-10-12-learning-wisdom-root-and-induction.md"
git show "${src}/2026-12-09-dlf1-transformer-dl-robotics-frontiers-swarm.md"
git show "${src}/2026-12-09-trg1-transformer-relational-genesis-swarm.md"
git show archive/v1-final:theories/becoming/history/COGNITION-LEARNING-AND-EVOLUTION.zh.md
git show archive/v1-final:theories/becoming/history/SUCCESSOR-LEARNING.md
git show archive/v1-final:theories/becoming/history/ETHICAL-LEARNING.zh.md
root=archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean
git ls-tree -r --name-only "${root}/statistical-learning-bounds"
git show "${root}/statistical-learning-bounds/StatisticalLearningBounds/BanditBlindness.lean"
git show "${root}/robust-internal-model-stability/RobustInternalModelStability/StatisticalRoboticsBridge.lean"
git show archive/v1-final:experiments/dl-frontiers-robotics-lab/RESULTS.md
git show archive/v1-final:experiments/human-ai-colearning-lab/RESULTS.md
```

| 上面 root 下的目录 | 现在优先取回什么 | 为什么会改变这一轮 |
|---|---|---|
| `statistical-learning-bounds/StatisticalLearningBounds`（28 个 Lean 文件） | `BanditBlindness`、`UniformStability`、`PACBayes`、`InformationTheoreticCMI`、`OnlineRLVRAndMuPGeometry` | 只看实际选过的路，哪些解释永远分不开？换一条反馈能使多少后继选择变化？先核对固定样本、独立性、分布、步长和损失前提。 |
| `neural-cognitive-dynamics/NeuralCognitiveDynamics`（9 个 Lean 文件） | `DualTimescalePlasticity`、`WorldModelBridge`、`CoTUnfoldingAndMemoryDuality` | 改短时状态、改参数、改外部记忆，可能暂时做出同一选择。撤走各自载体后，哪种区别仍起作用？ |
| `probabilistic-learning`、`internal-model`、`robust-internal-model-stability` | 后验、专家加权、跟踪与扰动、控制障碍函数和 KL 控制 | 估计的误差怎样传到执行？旧的深度学习与统计机器人学实验八项过六项，RoPE 严格单调和 MPPI 温度比较均败。给定目标的数学最优与实际执行成绩要分开。 |
| `learning`、`inquiry-root`、`human-ai-colearning` | 选择器形成、预测过程、模型修订和共同学习 | 接手者知道的是答案、重建答案的方法，还是发现前人出错的办法？人机共同学习旧模拟六项过四项，不能当成真人试验。 |

[从旧证明接到新相遇的现成先例](../formed-dependence/invitations/HISTORY.zh.md)说明需要多走哪一步。先列出旧证的允许动作，再证明新现场能提供这些动作及记录，最后保留可能推翻适用性的例子。按声明同名、目录相似或论文引用来统计理论覆盖率，都会遗漏改名或混入未满足的条件。

<a id="next"></a>
## 四　下一次先检验谁在学习

我建议接在[后来者能否纠错](../flourishing/README.zh.md#evidence)上。先留一个有明确期限的选择，让这次选择真正改变下次收到的反馈。把上游学习者、交接规则、接收者、回信路线分别替换一次。哪一处被换掉才失去新能力？

1. **把成功的时间保留下来。** 记录首次、持续区间、干扰后、交接后、撤掉原助手后的表现。检查同一批输入之外的新样本。E2b 已经说明仅留末次会丢掉一种失败。
2. **先让便宜的解释有机会赢。** 同一行动菜单、费用和期限下，比较固定规则、只读地址、只看是否收到回信、使用实际内容、打乱去处。让接手者从空记录独立重学一次。若固定顺环已能包办，先解释为何这个安排可行。
3. **追一次动作怎样改变以后的样本。** 固定外部变化，换一个当时做得到的行动，检查后来者本来能发出的异议是否因此送不到。缺信、没钱寄、实际收入为零和明确拒绝分别记。保留同成本主动试探，不能让研究者替行动者读未选路线。
4. **检验对影响的认识。** 在没见过的接法里让相同的沉默分别来自外部中断和自己的选择。事前预测不同补救的后果，允许不动和双方都能接受的简单方案。若一个共同办法已足够，成功本身就不能证明学会了区分原因。
5. **回到人和 AI。** 给接手者同等阅读时间，分别交结论、原证、附失败条件的解释。请他在一处前提变化和一处前提保留时各做一次判断。他的反驳能否进入下一稿并让第三人少走一次弯路？真人和模型分开记录。

这会把学习研究真正带回[生生之问](../THE-WHOLE-QUESTION-2026-12-12.zh.md#subject)。原任务消失以后，留下的区别还可能帮助别处开始。若旧答案妨碍了新发现，也要有人能检验它、放下它，并承担这样做的代价。

## 复算与范围

```bash
python3 -B -O docs/design/direction-review/learning-history/check_records.py
```

[复算程序](check_records.py)核对 E2 的协议和程序摘要，按种子重读 E2b、E2c 与 RLVR 第二轮的固定报告。这份历史盘点只复查当时的记录，属于事后解释。后续训练另立方案，不改变原判，也不把三个配对种子当作普遍结论。[中英文总表](../../../../empirical/TESTS.md)补入遗漏的测量、训练和重放条目。TR2 Stage B 沿用原冻结行，更新到执行结果。它的四个检查点通过的是测量条件。完整分项和适用范围以各原件为准。
