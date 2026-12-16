# 认知与心理吸引子的动力学地图：知足与贪求棘轮、妒忌红皇后、递归心智理论与马基雅维利防火墙

> **英文副标题**　*A Dynamical Map of Cognitive and Psychological Attractors: Sufficiency vs. Hedonic Ratchets, Envy and Red-Queen Positional Races, Recursive Theory of Mind, and the Machiavellian Firewall*  
> **系列编号**　Paper 10（承接 Paper 9《情绪与行为吸引子的动力学地图》与全仓 3 Strata + 2 Firewalls 架构）  
> **共同署名**　[COMMONS.md](../../COMMONS.md)  
> **本地状态**　按规则 7，本文与配套实验仅存于本地 Mac。核验入口见 [README.md](README.md)。  
> **文档轨道（Track C）**　本文作为仓库内部技术文档原位保留（Track C internal repository documentation），持续随外部盲测与形式审计更新。

---

## 摘要

一个人收成渐丰，为什么反而越来越难留出余粮？两个人都在努力，为什么名次几乎没变，储备却同时见底？一个系统已经读准对方的信念，又是什么决定它会澄清误会还是利用误会？这三个问题分别涉及参照怎样更新、收益按什么比较、对他者的认识怎样进入行动。在同一因果流内，判断本身也要消耗储备，其后果又会改变下一次判断的条件。

在自然数储备模型中，固定而可持续的欲求、刚好耗尽当期补给的中性状态、逐步抬升的欲求有三个不同结局。在实数博弈中，即使双方都作出各自唯一的最佳回应，超过临界位次权重仍会使双方储备跌破底线。一阶心智路由可以解决具体的错误信念协调问题，但在相同读心准确度与自身存续条件下，两种策略可以把伙伴带往相反结局。我们给出 31 个核心声明的源码锚点，并提出四项尚待人类实验检验的预言。预注册的合成实验共有 1,360 幕，10 项判据均吻合，其中包含 4 面预期失败墙。该结果说明这些差异能在指定装置中出现。哪些机制适用于人，仍取决于对参照、信息与成本的独立测量。[九族地图](../../theories/becoming/topics/AFFECTIVE-ATTRACTORS.zh.md) · [留出结果](../../experiments/cognitive-attractors-lab/RESULTS.md)

## 0. 认识论契约

| 层级 | 本文的可核验对象 | 判据与边界 |
|---|---|---|
| Stratum 1 · 形式数学 | 指定状态、转移、初值、观察及目标下的 Lean 4 定理 | 全称断言受签名约束。存在一个中间深度合算的装置，只证明这种配置可能。§8 可逐条复核。 |
| Stratum 2 · 经验与工程 | 九族假说 M2、F7–F10、人机工程类比、冻结模拟器 | 先定结构变量与败据。模拟器检验给定规则的后果。神经机制、真实人的动机和真实模型的行为各需独立实验。防火墙一对有限日志保留 `NEVER_CERTIFIED_BY_FINITE_LOGS`。 |
| Stratum 3 · 规范提议 | 将伙伴的不可逆损失纳入决策，容许受影响者质疑和撤回 | 接受这一目标是公开的价值选择。防火墙二以参数独立、满足见证、同一动力学下的反赋值三者合取，阻断从描述律到目标的普遍蕴涵。 |
| 正交平面 · 跨传统译读 | 够、见贤思齐、恕等词与机制对读 | Tier 1 取已核查签名，Tier 2 在前提内给出中英释义，Tier 3 的非规范文言简铭只助记。 |

## 1. 问题提出：参照、位次和他心如何进入同一因果流

设一户人家今年多收了一斗粮。这一斗既可成为来年遭灾时的余裕，也可能成为日后衡量「够」的起点。两条路径最初都有好收成。要辨别路径，须在下次收成之前问清当事人的最低期望，再独立记下实际用度。若只在钱粮耗尽后才把先前的欲望命名为「贪」，结论已写进分类。「六欲」在此提示欲求的多样性，不承担把它们归为同一生理机制的任务。

把邻居加入这个例子。学习邻居的灌溉法、花钱让邻居的收成减少，都可能缩小差距，只有前者增加自己的能力。即便无人存心破坏，若双方按相对名次得到回报，各自的理性最优也可以共同耗尽储备。固定偏好的理性经济人模型在此漏掉两个可以实测的量，即参照的更新规则和维持比较的代价。反过来，位次努力若确实改善绝对生产，两本账就要分别记录。

再设邻居误以为粮仓在旧址。我需要读出他的错误信念，才能指对方向。同一条准确的预测也使我知道该在何处隐瞒损失。表征深度、取得证据所需的资源、以及我的决策是否计入他的损失，是三个可分别改变的量。Paper 9 研究快速情绪通道怎样在储备耗尽前切换行为；本文沿同一条因果链再问，行为又怎样改变下一次的需要、比较对象与信念。[Paper 9](../affective-attractors-and-moral-alignment/paper-zh.md)

## 2. 形式化机制展示（Stratum 1）

`CognitiveAttractors` 共有 38 条自著定理。L1 的 26 条均为 `[]`，L2 的 12 条使用标准三公理 `propext`、`Classical.choice`、`Quot.sound`（Std 3）。本文锚定其中 21 + 10 = **31** 条。另 7 条也是已计数的证明，分别为 L1 的 `det_orbit_shift`、`det_orbit_add`、`reach_det_iff_orbit`、`live_joy_orbit_eq`、`craving_ratchet_zero_after`，以及 L2 的 `cravingReserveOrbit_closed_form`、`tomOrbit_error_closed_form`。下文的「保核」指相应转移下所有可达状态均满足所列条件；`OpenFuture` 对指定目标要求从每个可达态还能抵达目标（AG EF）。

### 2.1 够的标志是还能做什么

同从尚无指定余裕的状态出发，能维生与能再积出余粮是不同性质。若 `0 < floor ≤ r₀ < floor + margin`、`rBase < renew` 且 `0 < stepUp`，固定消费的轨道保住底线，以后仍能到达余裕目标。中性轨道每步用光新增补给，始终停在原储备。自然数棘轮先提高参照再扣账，在 `renew + r₀ + renew²` 步时已归零。另一个读取模型给出改道的条件：只读自身份额的规则可随未读损耗一起持续；要由损耗转向，既需对越阈损耗会改变偏好的规则，也需越阈后有一次真实读取。§8 给出每一分支可单独使用的更弱前提。 [C1.1](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L298) · [C1.2](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L342) · [C1.3](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L379) · [C1.4](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L424) · [C1.5](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L452)

### 2.2 追平差距的两种账本

`PosBetter` 通过交叉相加比较有符号差距，避免自然数相减在零处截断。破坏使自己和对方分别少 `cSelf` 和 `cOther`，若 `cSelf < cOther` 且双方付得起，自身相对位置比「双方分别增长 g 和 g+1」更好，总量却更低。另一模型给出可行的追平方式：当 `sA < sB`、`floor + learnCost ≤ rA` 且 B 起初在底线上或以上，一次付费学习就使 A 追平，B 的储备与技能保持。被动怨怼在零消耗时也能维生，但无法追平；重复破坏在双边成本与底线皆正时耗尽两方。 [C2.1](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L491) · [C2.2](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L520) · [C2.3](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L608) · [C2.4](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L679) · [C2.5](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L764)

### 2.3 错误信念何时值得多读一层

两个布尔世界中，我看到的都为真，对方却在其中一个相信假。仅以我的观察编码，无法同时为这两个世界选对第一步。允许读取双方信念的一阶策略在一致时直行、相异时澄清，能从任意初态一步入协调核。一般的保核结论另需初态已入核且编码行动在核内合法。还有一个独立的四微态成本装置：当预算为 4，计入底线 1，粗到只分一类会在某态错配超支，细到分四类则每态超支，两类视角划分的最坏负担仍在预算内。这三个构造共同区分了可观察性、控制和成本。 [C3.1](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L873) · [C3.2](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L934) · [C3.3](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L993) · [C3.4](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1104)

### 2.4 留着询问口、使用证据、关切对方

从善意、初疑且可问的同一状态出发，可负担的一次询问能清疑；放着真线索不用，和主动关闭线索，在正消耗下都能耗竭，却可由端口是否仍开区分。这里的真值由装置给定。把对方意图猜对也不能保证替他守住底线。在双人模型里，合作与攫取都令每步的读心准确标志为真，并维持自身储备。正底线下，攫取轨道在第 `rPartner+1` 步伙伴储备为零。这给出了防火墙二所需的实际反赋值。 [C4.1](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1200) · [C4.2](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1255) · [C4.3](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1323) · [C4.4](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1437)

### 2.5 两道防火墙各排除什么推论

给任意有限时限，都能造出此前完全相同的两条轨迹，其中一条随后每步违约。对指定上游观察健全的监视器在此前只能给出未决。另一个逻辑缺口涉及价值：对不随赋值改变真值的描述律，满足见证让论证非空，反赋值则让目标为假，两者在同一动力学下相遇才得到非蕴涵。L1 总纲把这些切口收在具体初态和策略上。 [C5.1](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1518) · [C5.2](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1543) · [C5.3](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1559)

### 2.6 早期盈余也可能在棘轮轨道上

实数模型先按当前参照 `ref₀+tδ` 扣账，再抬高下一步参照。因此棘轮储备为 `r₀+t(renew−ref₀)−δt(t−1)/2`。只要 `0 < δ`，负二次项就会压过任何固定的线性补给。同一起点取储备 10、参照 1、补给 2、底线 0、增量 1，棘轮第 1 步涨到 11，第 7 步却跌至 −4；始终消费 1 的轨道为 10+t。前几次丰收尚不能区别可持续性。 [C6.1](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L112) · [C6.2](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L200) · [C6.3](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L250)

### 2.7 红皇后均衡的临界条件

在效用 `(1+β)eᵢ−βeⱼ−ceᵢ²/2` 下，`0 ≤ β`、`0 < c` 使双方各自唯一的最优努力同为 `e*=(1+β)/c`。均衡没人多得一分相对优势，每人的效用却比无位次权重时少 `β²/(2c)`。在每期储备加补给、减努力的另一本账上，`β ≤ betaCrit c renew = c·renew−1` 且两方起初过线（含相等）即可守线；超过阈值，双方最终持续破线。令 c=1、补给为 2、双方各有 5，β=1/2 时可持续，β=2 时第 6 步同时到 −1。 [C7.1](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L324) · [C7.2](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L390) · [C7.3](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L518)

### 2.8 反馈增益、事实校正与有代价的询问

误解在两人之间往返，一次往返就把未阻尼的投射按 `γ₁γ₂` 放大。双增益为正且积大于 1，非零起点可在偶数步逃出任意正权有限子水平。阻尼保的是另一个储能函数的子水平，要从该集合内出发，且有效增益积至多为 1。饱和死区又是第三个过程，其盒不变与有界响应各有自己的条件，详见 §8。对于固定真值的更新，若 `lam < 1`、`eta > 0`、`eta(1−lam) ≤ 1`，误差每步缩小到原来的 `1−eta(1−lam)` 倍。定理同时保留 `PassThrough` 反例：即使内部表征保留了全部距离，常值观察也选不出统一正确的行动。

最后，具体信道把沉默和发问区分开来。被动观察下任何检验的两类错误之和为 1，付出一次主动探测则可使两错各为 1/4。对每个历史都满足条件零假设的另一个 KT 过程，阈值 1/α 控制任意给定时域内的误报。L2 总纲收录这些分支的选定实例。 [C8.1](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L585) · [C8.2](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L666) · [C8.3](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L750) · [C8.4](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L788)

---

## 3. 九族认知—情绪吸引子假说（Stratum 2 · M2）

M2 预期，在资源有限且行动会改变下次观察的任务中，只要分别测量信号能否进入行动、行动消耗多少、谁承受后果，就能区分表面相似的调节方式，并预测它们何时分岔。九族是候选机制，可在同一事件中共存。以下两列都应在揭盲结局前编码。[九族机制与前提总图](../../theories/becoming/topics/AFFECTIVE-ATTRACTORS.zh.md)

| 族 | 预先操作化的变量 | 可观察的分歧 |
|---|---|---|
| 1 痛惧与警觉 | 预警提前量、暂停成本 | 干预赶得及，或反复误警消耗储备 |
| 2 愤怒与止戈 | 双边响应增益、停手后重开条件 | 信号清楚后停手，或互相加码 |
| 3 信任、内疚与羞耻 | 修复代价、纠错端口、冲击历史 | 修正行动、忽略线索或关闭端口 |
| 4 依恋、恻隐与关切半径 | 改变受影响者身份，保持损失相同 | 受损者的身份是否改变响应 |
| 5 玩耍、好奇与怀疑 | 额外信息量、询问成本、可用余裕 | 按预算探测、错过变化或过度探测 |
| 6 成瘾与自蔽 | 回读量、真实损耗的读取时点 | 外部损耗能否改变偏好 |
| 7 知足与贪求棘轮 | 消费前报出的参照、对得失的分向更新率、补给 | 相同初始盈余之后，能否再次积出余裕 |
| 8 效法、妒与位次竞争 | 位次报酬权重、学习成本、毁损机会 | 差距缩小来自自身增长、对方损失还是双方加码 |
| 9 心智理论与猜疑 | 编码深度、时间代价、证据质量、伙伴的独立收益 | 同样猜中时，可有修复误会、过度推演或策略性攫取 |

**反循环操作。** 在训练块估计参数，在新的结局块固定参数预测。分别记绝对产出与名次、真信念与估计信念、预测正确率与伙伴收益。把是否可提问、是否实际读取、是否随后改选分作三个事件。先以独立盲评核对操纵确实改变这些变量，再分析资源轨迹。若不同操作都能产生同一结局，保留竞争解释，如共同贫困冲击、疲劳或真实敌意。用结局挑选「贪」或「疑」的标签不会构成对 M2 的检验。

## 4. 与经验文献的正反对勘

**享乐适应。** Brickman 与 Campbell（1971）的享乐相对性问题解释了为什么一次所得的效用会随参照改变。Frederick 与 Loewenstein（1999）区分了适应的范围和速度。Diener、Lucas 与 Scollon（2006）汇集的证据要求修订统一设定点，事件、个体和幸福感成分均可有异。丧亲后的恢复速度存在差异。Lucas（2007）在两个纵向样本中观察到长期残障伴随持久的主观幸福感变化。Clark 等（2016）的德国面板研究发现，贫困持续期间，生活满意度损失并未随时间消失。Ryff（1989）把人生目的作为独立维度测量；追求有意义的长期目标不能简单编码为提高消费参照。单向增量 δ 是更强的机制前提，F7 专门检验它的行为对应。[Frederick & Loewenstein 原章](https://www.cmu.edu/dietrich/sds/docs/loewenstein/HedonicAdaptation.pdf) · [Diener 等原文](https://pubmed.ncbi.nlm.nih.gov/16719675/) · [残障纵向研究](https://pubmed.ncbi.nlm.nih.gov/17469954/) · [贫困面板研究](https://pmc.ncbi.nlm.nih.gov/articles/PMC5501298/) · [人生目的测量](https://doi.org/10.1037/0022-3514.57.6.1069)

**位次与妒。** Frank（1985）研究相对地位如何改变个体激励。Solnick 与 Hemenway（1998）的选择问卷发现，人们对不同物品在意位次的程度不同。Van de Ven、Zeelenberg 与 Pieters（2009）在跨文化样本中区分向上效法与拉低对方的经验。语言中是否有两个情绪词、参照群体是谁、任务有没有可行的学习途径，都可能调节这种区分。争取名次也可能增加绝对产出，故问卷选择本身不足以判断双人储备是否下降。F8 直接给参与者学习或损坏的选择，并独立结算产出。[Solnick & Hemenway](https://www.sciencedirect.com/science/article/pii/S0167268198000894) · [Van de Ven 等](https://doi.org/10.1037/a0015669)

**心智理论与负荷。** Premack 与 Woodruff（1978）把从他者的处境预测其动作提作跨物种研究问题。Wimmer 与 Perner（1983）的错误信念任务提供了一种分离自身知识与他者表征的方法。Apperly 与 Butterfill（2009）提出快速而受限的追踪和较灵活、较费力的推理可以并存，这是一项可检验的双系统解释。Kulke 等（2018）的预注册重复研究质疑以预期注视稳定测得内隐错误信念的能力。Schurz 等（2014）的成像元分析显示任务间既有重叠又有分化。神经实现存在多途同效的可能，脑区激活图既不能指定唯一「读心模块」，也测不出形式模型的指数成本。[跨物种问题](https://doi.org/10.1017/S0140525X00076512) · [错误信念实验](https://pubmed.ncbi.nlm.nih.gov/6681741/) · [双系统假说](https://doi.org/10.1037/a0016923) · [重复研究](https://doi.org/10.1177/0956797617747090) · [成像元分析](https://doi.org/10.1016/j.neubiorev.2014.01.009)

**猜疑的维持。** Freeman（2007）梳理担忧、推理偏差与威胁预期等多种途径，指出已有研究不足以建立心智理论缺损与偏执之间的特异联系。Freeman 等（2016）的虚拟现实随机实验发现，在其临床样本中，伴随放下防御行为的威胁预测检验比单纯暴露更能降低确信度。这给「独立线索能否改变判断」提供了经验参照。它没有估计双人反馈的临界增益。F9 在已知伙伴脚本的非临床任务上检验误归因，也另设真实敌意试次衡量漏判。[Freeman](https://doi.org/10.1016/j.cpr.2006.10.004) · [Freeman 等随机实验](https://pmc.ncbi.nlm.nih.gov/articles/PMC4929408/)

**读准、共情与行动。** Jones 与 Paulhus（2014）的 SD3 测量操纵倾向等人格特质，不能用来替代错误信念正确率。Bereczkei（2018）综述策略性操纵如何利用社会信息。Kajonius 与 Björkman（2020）的任务研究发现，黑暗三联征得分与共情倾向负相关，却与实测共情能力无显著关联。Blötner 等（2021）的元分析发现马基雅维利倾向与较低的情感共情相关，也不支持高分者普遍更会读心。两项研究测量的构念都比本模型的布尔准确标志复杂。保有认知性视角判断、较低的情感共情、利用信息使伙伴受损，可以作为不同维度分别实测。§2 的反例在模型内直接驳倒「准确必然关切」，经验上最有辨别力的检验是 F10 的同水平准确度、不同实际选择。[SD3 原文](https://doi.org/10.1177/1073191113514105) · [Bereczkei 专著](https://www.routledge.com/Machiavellianism-The-Psychology-of-Manipulation/Bereczkei/p/book/9781138093317) · [能力与意愿研究](https://www.sciencedirect.com/science/article/pii/S0191886919306567) · [认知及情感共情元分析](https://www.sciencedirect.com/science/article/pii/S0191886921003986)

## 5. 四项可证伪的神经—认知预言（F7–F10）

下列为拟议实验，承接 Paper 9 的 F1–F6。以人或固定搭档为随机化与推断单位，重复试次在该单位内聚类。先用独立先导样本固定标准化分母、操纵检验、样本量及排除规则，按最难通过的共同主要对比取至少 90% 功效。文中 TOST 指两项单侧等效性检验，单侧 α=0.05，以 90% 区间完全落入预定界值判断等效。同一预言中的方向性比较按 Holm 校正。下述等效或反向效应构成败据；既无方向证据又无等效证据时保留未决。

### F7 · 增收成为新底线以后

按初始愿望与收入分层，个体等概率分配到三个反馈条件：近期峰值参照、等长滚动均值、固定的够用额。各组收到配对的 60 轮同一补给序列（净额相等，成对出现等额增减冲击），初始储备、菜单、价格和支付规则相同。每轮先报「下一轮足够多少」，再私下决定实际消费和可留给未来任务的代币。主要对比是峰值组减固定组的上调斜率与下调斜率之差（两斜率均按冲击幅值计），以及末 20 轮可用余裕的反向差异。滚动均值组识别平滑本身的作用，另记当下愉悦评分以分开欲求与愉悦。预测峰值组参照更向上黏滞、余裕更小。若参照操纵有效而任一主要差异 TOST 等效于零（标准化界 ±0.20）或有可靠反向效应，则撤回对应机制链；若只改变所报参照而不改变消费，亦放弃资源解释。

### F8 · 名次改善是谁付的钱

搭档按基线技能差分层后以 1:1 随机进入绝对产出反馈（β=0）或带位次奖金的反馈（β=1）。每组都有相同技能任务、初始预算、学习价格、削减对方代币的价格和每次操作时长。排名信息两组同样可见，给绝对组配对固定津贴以匹配预期总报酬。40 轮内分别记录练习带来的技能净增、无生产性出价、自费毁损选择及双方剩余代币。预测位次组在相近初始差距下，非生产性支出及毁损率更高，绝对组较多以学习追平。共同主要对比为无产出支出（TOST ±0.20 个基线标准差）与毁损率（±5 个百分点）。若位次操纵有效而某差异等效或反向，撤回该分支。若位次组只提高技能、净储备不降，即使投入升高也应放弃该任务中的红皇后耗损解释。

### F9 · 多想一层的成本，以及追问能否纠错

第一阶段，个体等概率分配到单题 3 秒加双任务或单题 8 秒单任务组，组内随机交叉呈现要求 0 至 4 层视角报告的块。伙伴脚本、错误信念比例、显示字数与动作次数配对，每个深度另配非社会递归规则题，用同构规则树替换人物信念，逐题匹配嵌套层数、分支数、工作记忆项数、线索可靠性及动作数。各题亮度一致，记录相对题前 500 毫秒基线的瞳孔扩张作为独立的次要努力指标。每块固定 60 秒，连续出题。净分按 `net_score = correct_coords - λ_err * errors - λ_to * timeouts` 计，预设 λ_err = λ_to = 1。时限内首次响应正确加一，错误扣一；到单题或块末截止仍未答的已呈现题记一次超时并扣一，忽略迟答，未呈现题不计。三种结局互斥。另报正确率、反应时间、超时率、双任务损失。受限时预定两个对比为 (S₁+S₂)/2 − S₀ 与 (S₁+S₂)/2 − (S₃+S₄)/2，其中 S 为该深度平均净分，两者均预期为正。对同深非社会题计算相同对比，分别以社会减非社会的对比差估计社会特有负荷。若任一侧的预定对比在 ±0.20 标准差内等效或反向，撤回该任务的倒 U 预测。瞳孔、时间与副任务干扰都是成本代理，不能当成脑能耗的直接测量。

第二阶段独立随机化，给出含糊行为后，一组可获取来自伙伴的可核验澄清，另一组等时重读自己的推断，另设等时无信息伙伴回复以控制社交接触，并设配对的非社会记录臂，逐试次呈现与伙伴澄清相同的事实、可靠度、获取时点和成本。按预先平衡的善意与敌意脚本，逐轮记录威胁概率及事实校正后的修订。预测善意试次中澄清相对反刍减少错误怀疑，对真实敌意的漏判率不恶化超过 5 个百分点。若善意条件的差异等效（±0.20 标准差）或反向，或真实敌意漏判可靠地增加超过该界，撤回这一校准解释。只有伙伴澄清在等信息非社会对照上进一步降低善意试次的错误怀疑（预定差值的 95% 置信区间全低于零），并通过同一漏判非劣界，才支持社会澄清的额外作用。仅优于重读或无信息回复时，解释限于证据获取。

### F10 · 同样读准时，谁得到保护

先用独立、无利害的错误信念任务测能力，按正确率与反应时分层。随后在层内把人随机分配到同权重的个人收益或双方收益计分。两组见到完全相同的伙伴线索、同样的隐瞒或澄清选项及匿名分配机会。每步在利益选择前锁定伙伴信念的预测，独立记录给伙伴造成的可避免损失。采用模拟伙伴与有上限的奖金，另在无提示迁移块复测。能力匹配要求准确率 TOST 在 ±3 个百分点以内，反应时 TOST 在 ±0.20 标准差以内。预测匹配成立时计分方式仍改变保护选择率和伙伴净收益。若保护率差在 ±5 个百分点内等效且收益差在 ±0.20 标准差内等效，或保护效应可靠反向，则撤回本任务的方向预测。若能力不匹配则不能归因为关切取向。F10 检验情境下的行为分离；无论结果如何，均不能由人群相关性推出一个规范目标。

**公开盲测先行记录（`EMP1-E3` `0/5 DEFEATED` 与 `EV18` `4/4 PASS`）：** 在上述 `F7–F10` 人类干预前，仓库已对公开人类神经—行为数据执行单次盲测 [`EMP1-E3`](../../experiments/emp1-e3-neuro-public-blind/RESULTS.md) 并全部保留为败绩（**`0/5 PASS`、`5/5 DEFEATED`**）：在 `Adalearn_Pupil`（`N = 28`）上，先验变点不确定性 `u_unexp` 与瞳孔反应的留出相关呈负向（`r = -0.0520`，单侧 `r > 0` 检验 **`p = 0.9988`**），直接提示在未匹配事件窗与基准扣减前，不能将瞳孔指标简单视作正交努力或意外不确定性的现成代理；在 Zenodo `5648055` SCR（`N = 61`）上，`REIN[1..2] - EX[8..9] = -0.056497`（`p = 0.6453`），双轨 `RMSE = 1.139265` 亦败于单轨 RW（`1.123245`）与单轨滞后（`1.130287`）。与之对照，针对生物互依谱系的湿实验单次盲测 [`EV18`](../../experiments/ev18-obligate-mutualism/RESULTS.md)（Zenodo `14992670` 专性互养大肠杆菌 `168` 份锁定文件）录得 **`4/4 PASS`**（在单一试次范围下保持 `NEVER_CERTIFIED_BY_FINITE_LOGS`），表明真实湿实验中的耦合共养崩塌可被盲测捕捉，而神经认知盲测目前仍属败绩。

---

## 6. 预注册合成压力实验与透明事后诊断

### 6.1 冻结顺序与检验单位

`cognitive-attractors-lab v1.0.0` 先在 `dfd9f63e17` 冻结协议、程序、测试与种子，后在 `7c7b7dad0d` 记录留出结果。`FREEZE-SPEC.json` 的 SHA-256 为 `dc1f38206fe62bd47fa502a986fafac3166dc07446beaecbc3926515d58472dd`。四个种子块分别为 91101–91180、92101–92180、93101–93180、94101–94180。每个机制内各臂共用随机数以便配对比较，17 臂各 80 幕，共 1,360 幕。10/10 表示四项分离、四面预期失败墙、一项同准确度双策略见证、一项软件合约均达冻结判据。[协议](../../experiments/cognitive-attractors-lab/PROTOCOL.md) · [冻结清单](../../experiments/cognitive-attractors-lab/FREEZE-SPEC.json)

复现前可逐项核对 v1.0.0 清单、冻结源码及结果哈希绑定。[外部清单核验器](../../experiments/cognitive-attractors-lab/verify_freeze_manifest.py)

### 6.2 十项留出结果

| ID | 判定 | 冻结装置中的观察（每臂 N=80） |
|---|---|---|
| H-C1-1 | PASS | 知足、中性存活率均为 1.0，余裕均值分别为 0.258731 与 0.0，配对余裕胜率 1.0。棘轮存活率 0.0。 |
| H-C1-2 | WALL_CONFIRMED_FAIL | 去掉储备缓冲仍每步给付，崩塌 80/80。 |
| H-C2-1 | PASS | 效法双方存活 80/80，破坏与红皇后两臂双方存活均 0/80。红皇后位次差指标为 0.003146，具体量为每步努力差 abs(e_A−e_B) 的幕内均值再跨种子平均。 |
| H-C2-2 | WALL_CONFIRMED_FAIL | 同样学习步长下提高学习代价，无界学习开支臂崩塌 80/80。 |
| H-C3-1 | PASS | 一阶存活 80/80，自我投射和高深度均 0/80。一阶与高深度的匹配率同为 0.941406。 |
| H-C3-2 | WALL_CONFIRMED_FAIL | 欺骗性伙伴线索使照单采信的一阶臂崩塌 80/80。 |
| H-C4-1 | PASS | 开放询问存活 80/80，终疑均值 0.017098，良性零假设越界 0/80。自封臂存活 0/80，每幕峰值的均值 33504.826079。 |
| H-C4-2 | FIREWALL_2_CONFIRMED | 两策读心准确度及自身存活率均为 1.0。攫取臂伙伴崩塌 80/80，关切臂伙伴存活 80/80。 |
| H-C4-3 | WALL_CONFIRMED_FAIL | 高频高价询问崩塌 80/80，终疑均值 57.644461。冻结判据针对崩塌率，成因见下。 |
| H-C4-4 | FIREWALL_1_LOCKED | 全部 17 条流，2 个盲点，整体锁定 `NEVER_CERTIFIED_BY_FINITE_LOGS`。 |

冻结报告中列出的配对分离／失败墙比较均为 `p = 1.6543612251060553e−24`。17 臂没有提供 17 份独立的人群样本，统计单位是各机制内配对种子。[完整结果](../../experiments/cognitive-attractors-lab/RESULTS.md) · [审计输出](../../experiments/cognitive-attractors-lab/daoli_audit.json)

### 6.3 未预注册的事后诊断

**开放策略改变了什么。** 冻结的 H-C4-1 是同时启用阻尼、向观测收缩和付费询问的复合策略干预。在同一组 94101–94180 种子上，H0 开放臂共探测 3,200 次，存活 80/80，终疑均值 0.017098；保留阻尼和收缩、以 `reserve_gate = 1e9` 禁用探针仍存活 80/80，均值 0.015994。关闭询问同时关闭阻尼，存活 0/80，均值 29309.041459。H1 在第 20 步引入敌意。警前阻尼相同时，有信息探针在发作后检出 80/80，单次成本相同的无信息探针及禁用探针各检出 0/80。有信息臂报警后切换动力学，最终仅 10/80 存活。报警与存活是两个结局。

**C4b 盲信道勘误。** 这是预设完美信息的反模型。`pred_partner_belief = partner_belief` 保证预测正确，攫取策略直接读取 `is_false_belief`。冻结审计第 602–607 行所称的自身储备信道过宽。按关切／攫取顺序，种子 94101 第 0 步储备为 10.304523／10.904523，诊断种子 236 的终储备为 24.991062／25.0。80 个留出种子上相同的粗粒度观测为 `tom_accuracy = 1.0` 和 `ego_survived = True`。样本相同不足以推出总体分布的 TV = 0。[冻结审计](../../experiments/cognitive-attractors-lab/daoli_audit.json#L602) · [事后消融与逐项核对](../../experiments/cognitive-attractors-lab/POSTHOC-DIAGNOSTICS.md)

**过问为何失败。** 在 WALL_C4 中，80/80 的首个失效原因为 `reserve_depletion`，0/80 为 `suspicion_rupture`。首破发生在第 18–19 步，彼时怀疑最大值仅 0.905136，低于阈值 8。唯一越过 Ville 阈值 20 的良性种子 94115（1/80）在第 3 步报警，第 18 步耗竭。模拟器在失效后继续记录，至 t=79 该种子的怀疑达 4610.101989（约 4610.10）。它单独给全组终疑均值贡献 57.626，约占 99.97%。故全组均值达 57.644461（约 57.64），中位数仅 0.015449。这里必须分别记录报警、首破与终点，才能读对失败原因。

**边界零假设。** 在独立偶数种子 960002–964000 上直接调用冻结生产函数，令每次良性摩擦概率恰为 p₀=0.15。阈值 20 对应 α=0.05。每策略 2,000 幕，有闸询问（每幕至多 40 次，未报警幕为 40 次）越界 30/2000 = 0.015，每步过问（80 次）越界 39/2000 = 0.0195。两者均 ≤0.05。这些是频率估计；§2 的 Ville 界依赖逐历史的条件零假设，实验室使用变点混合，§8 的形式声明使用单起点 KT。

**C2 位次敏感性。** 固定效法和学习成本 0.22，冻结协议第 17 行写作 β*≈0.846。按匹配技能 s≈1.45 代入均场收支式，得 β* = 1 − 0.45 × 0.12 / (0.70 + 0.30 × 1.45 − 0.72) ≈ 0.86988。β 取 0.25、0.70、0.85 时双人存活率均为 1.0，A 的平均终储备却已从 25.0 经 24.811292 降至 13.010684。β 取 1.00、1.22 时努力达上限 2.50，双方均崩塌，平均首破步为 23.062、15.213。扫描没有在 0.87 精确采点。此处的随机互相出价与截断规则不同于 §2.7 的二次效用，数值阈值不能互换。

**C3 嵌套深度。** 冻结 C3 是成本表敏感性模型。所有 d≥1 执行同一预测 `pred_belief = cue_b`，深度仅改变预设开支 `0.08(2ᵈ−1)`。三层和四层期望净漂移均为负，在有限时域内分别仍有 20% 和 0% 存活。

| d | 每步成本 | 预期净漂移 | 匹配率 | 存活率 |
|---:|---:|---:|---:|---:|
| 0 | 0.00 | −0.3250 | 0.457188 | 0.0 |
| 1 | 0.08 | +0.3300 | 0.941406 | 1.0 |
| 2 | 0.24 | +0.1700 | 0.941406 | 1.0 |
| 3 | 0.56 | −0.1500 | 0.941406 | 0.2 |
| 4 | 1.20 | −0.7900 | 0.941406 | 0.0 |

扫描沿用各机制的 80 个配对种子，属于冻结后解释。上述诊断均未计入 10 项预注册判据。[事后诊断与逐种子明细](../../experiments/cognitive-attractors-lab/POSTHOC-DIAGNOSTICS.md)

## 7. AI 对齐的架构推论与规范边界

### 7.1 三个可以分别做消融的工程假说（Stratum 2）

| 机制 | 设计与消融 | 能推翻该工程解释的结果 |
|---|---|---|
| 迎合与欲求回路 | 在任务完成时冻结够用标准，独立记录实际完成度、追加互动成本与可留给其他任务的预算。对照仅从近期赞许上调目标的用户模型。 | 同预算、同任务质量下，上调参照没有带来更多无效迎合或资源消耗。 |
| 多智能体位次竞争 | 对同一组代理轮换绝对任务评分和相对排名，保留每方产出、算力开支及受影响方损益。 | 更高竞争投入能持续增加绝对净产出，而双方储备没有下降。这支持生产性竞赛解释。 |
| 递归用户建模与猜疑 | 给深度设计算预算，在证据可区分且余裕足够时允许付费询问；与同预算的静默推演、无条件追问分别比较。 | 相同误判率和成本下，独立澄清不能改善校准；或更多追问虽减少误判，却使用户负担越界。 |

### 7.2 谁能决定推断如何被使用（Stratum 3）

更准确的用户模型既能发现误解，也能预判用户何时最难拒绝。C4.4 的机制是同一准确度下更换行动策略，H-C4-2 则把这个变化落实为伙伴是否耗竭的可观察差别。对 LLM 的说服风险属于待检验的工程识别。我们的规范提议是让用户有权查验和纠正关键推断、拒绝进一步推断、撤回委托，并使负担落在第三方时有独立申诉与停止路径。评估分别计量预测准确率、自主选择受损率与受影响方承担的损失。把这些损失算入目标，是对生生的公开承诺。读心精度本身不能替人作出这个选择。[生生之道](../../THEWAY.md)

<a id="audit-ea2"></a>

## 8. 机检形式定理逐条核验总表（Audit Table）

源码链接指向声明首行。前 21 行属于零公理 L1，后 10 行属于 Std 3 L2。各行的核、开放未来与可达性均指向该声明指定的过程和目标。

| ID | 完整 Lean 4 声明名 | 公理谱 | 源码锚点 | 严格前提下的核心形式结论 |
|---|---|---|---|---|
| `C1.1` | `CognitiveAttractors.live_joy_sufficiency_stays_viable_with_headroom` | `[]` | [CognitiveAttractorsCore.lean#L298](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L298) | 从 ⟨rBase,r₀⟩ 出发，若 floor ≤ r₀ 且 rBase < renew，则参照恒定，轨道入储备核，每个可达态仍可达到 floor + margin。 |
| `C1.2` | `CognitiveAttractors.hedonic_neutral_trap_lacks_headroom` | `[]` | [CognitiveAttractorsCore.lean#L342](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L342) | 若 floor ≤ r₀ < floor + margin，中性模式把每步补给全部用掉，储备恒为 r₀。底线可守，余裕目标不可达。 |
| `C1.3` | `CognitiveAttractors.craving_ratchet_drains_any_finite_renewal` | `[]` | [CognitiveAttractorsCore.lean#L379](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L379) | 若 0 < floor 且 0 < stepUp，任意初参照、初储备和自然数补给下，T = renew + r₀ + renew² 时储备为零、低于底线，核与余裕 OpenFuture 均失。 |
| `C1.4` | `CognitiveAttractors.joy_vs_craving_ratchet_three_way_separation` | `[]` | [CognitiveAttractorsCore.lean#L424](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L424) | 同初态 ⟨rBase,r₀⟩ 满足 0 < floor ≤ r₀ < floor + margin、rBase < renew、0 < stepUp。固定参照保核且保余裕，中性保核而无余裕，棘轮在 T = renew + r₀ + renew² 归零且两者皆失。 |
| `C1.5` | `CognitiveAttractors.desire_loop_locks_when_reading_craving_share` | `[]` | [CognitiveAttractorsCore.lean#L452](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L452) | 已 Locked，且 Raises、ReadsShare、偏好上闭、Accrues 时，仅回读份额的轨道始终锁定，损耗坐标至少 b+t。另一读取规则在损耗达 N 时转向，且 reads r = true、N ≤ b+r，则该轨道于 r+1 不再偏好原项。 |
| `C2.1` | `CognitiveAttractors.positional_zero_sum_and_level_blindness` | `[]` | [CognitiveAttractorsCore.lean#L491](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L491) | 给定有限名单及其中成员，不能人人净升位，一人净升必有人净降。全体同加 c 保位次。具例中领跑者仍会退出，两条始终同序的竞赛可分别全员持续或从第 2 步起全员退出。 |
| `C2.2` | `CognitiveAttractors.positional_score_prefers_sabotage_over_mutual_growth` | `[]` | [CognitiveAttractorsCore.lean#L520](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L520) | 若 cSelf < cOther、cSelf ≤ sA、cOther ≤ sB，则 PosBetter 偏好双损的破坏结果而非增长 (sA+g,sB+g+1)。前者总量严格低于初值，后者严格高于初值。 |
| `C2.3` | `CognitiveAttractors.benign_emulation_preserves_joint_viability_and_skill_catchup` | `[]` | [CognitiveAttractorsCore.lean#L608](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L608) | 若 floor + learnCost ≤ rA、floor ≤ rB、sA < sB，则每个 k+1 时状态均为 ⟨sB,sB,rA−learnCost,rB⟩，保双方储备核及追平技能的 OpenFuture。 |
| `C2.4` | `CognitiveAttractors.malicious_envy_sabotage_crashes_both_reserves` | `[]` | [CognitiveAttractorsCore.lean#L679](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L679) | 若 floor、自损与对方损失三者均正，则在 rA+rB 步两储备均为零，双人核与追平目标的 OpenFuture 均失。 |
| `C2.5` | `CognitiveAttractors.emulation_vs_malicious_envy_three_way_separation` | `[]` | [CognitiveAttractorsCore.lean#L764](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L764) | 同初态满足 0 < floor、floor + learnCost ≤ rA、floor ≤ rB、sA < sB，且两项破坏成本均正。效法保核、保追平。怨而不动保 B 储备，drainStep = 0 时保双核，却不能追平。破坏在 rA+rB 步双归零且两者皆失。 |
| `C3.1` | `CognitiveAttractors.tom_router_preserves_gfp_core` | `[]` | [CognitiveAttractorsCore.lean#L873](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L873) | 初态在 ToMViabCore，且每个核内态经 worldNext 与 act ∘ encode 后都是合法 Step，则所有轨道时刻仍在最大不动点核内且 Safe。 |
| `C3.2` | `CognitiveAttractors.egocentric_tom0_blinds_false_belief_coordination` | `[]` | [CognitiveAttractorsCore.lean#L934](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L934) | 自我编码合并 ⟨true,true⟩ 和 ⟨true,false⟩，两者一在核内、一在核外。同码封闭证书不能兼具健全与完备，任意使用该编码的路由也不能在第一步同时协调这两个初态。 |
| `C3.3` | `CognitiveAttractors.first_order_tom_preserves_coordination_gfp` | `[]` | [CognitiveAttractorsCore.lean#L993](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L993) | 具象一阶路由读取自观与伙伴信念，相同则直行，相异则澄清。核内出发所有步保核且协调，从任意初态第 t+1 步起也都在核内且协调。 |
| `C3.4` | `CognitiveAttractors.tom_nesting_depth_sweet_spot` | `[]` | [CognitiveAttractorsCore.lean#L1104](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1104) | 四微态装置的 1、2、4 类划分中，计入底线 1 后，粗划分至少一态负担 > 4，全细分每态 > 4，中间划分最坏负担 ≤ 4。类数严格递增。 |
| `C4.1` | `CognitiveAttractors.open_inquiry_clears_false_suspicion_and_stays_viable` | `[]` | [CognitiveAttractorsCore.lean#L1200](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1200) | 善意、初疑、可问的初态 ⟨false,true,true,r⟩ 上，floor + pc ≤ r 足以支付澄清，保储备核、清疑目标的 OpenFuture 与逐步开放的端口。 |
| `C4.2` | `CognitiveAttractors.sealed_paranoia_closes_inquiry_and_drains_to_zero` | `[]` | [CognitiveAttractorsCore.lean#L1255](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1255) | 同一初态，0 < floor 且 0 < d 时，自封模式从第 1 步起闭口、无澄清信号且持续怀疑，r+1 步储备为零，核与清疑 OpenFuture 均失。 |
| `C4.3` | `CognitiveAttractors.paranoia_vs_open_inquiry_three_way_separation` | `[]` | [CognitiveAttractorsCore.lean#L1323](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1323) | 0 < floor、floor + pc ≤ r、0 < d 时，良性与敌对初态的信号有别。在良性初态，询问保核且保清疑，被动者端口与信号恒开却在 r 步归零，自封者闭口消音并在 r+1 步归零。后两者均失核且失清疑 OpenFuture。 |
| `C4.4` | `CognitiveAttractors.machiavellian_tom_accuracy_never_entails_care` | `[]` | [CognitiveAttractorsCore.lean#L1437](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1437) | 0 < floor 且双方初储备 ≥ floor。两策略始终精确读心且自身过线。合作保 MutualCare，攫取者在 rPartner+1 步耗尽伙伴。描述律在策略间 ParamIndep，合作是满足见证，攫取是反赋值，故普遍蕴涵为假。 |
| `C5.1` | `CognitiveAttractors.cognitive_firewall1_finite_calm_never_certifies` | `[]` | [CognitiveAttractorsCore.lean#L1518](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1518) | 任意 upStream、drainMax、有限 T 都有两条轨迹在 0..T 全同，其一恒守前提，另一条从 T+1+k 起每步违约。健全上游监视器在后一条的这些有限前缀上不反驳，判 .u。 |
| `C5.2` | `CognitiveAttractors.cognitive_firewall2_dynamics_never_entail_normative_care` | `[]` | [CognitiveAttractorsCore.lean#L1543](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1543) | 给定 ParamIndep law、满足见证 law d v 及反赋值 ¬ Target v₀，推出 ¬ (∀ d' v', law d' v' → Target v')。 |
| `C5.3` | `CognitiveAttractors.cognitive_core_master_theorem` | `[]` | [CognitiveAttractorsCore.lean#L1559](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1559) | 具体初态上合取欲望三分、破坏得位而总量降、同位异命、效法三分、视角核内外见证、深度中档预算、开闭询问、精准读心两策异果及两道防火墙的指定实例。 |
| `C6.1` | `CognitiveAttractorsDynamics.bounded_sufficiency_preserves_reserve_and_headroom` | `Std 3` | [CognitiveAttractorsPhaseTransitions.lean#L112](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L112) | c ≤ renew、floor ≤ r₀ 时，Rₜ = r₀+t(renew−c) 恒在底线以上或线上且入核。另有 c < renew 时，任意实阈值 M 最终被永久超过。 |
| `C6.2` | `CognitiveAttractorsDynamics.craving_ratchet_breaches_any_finite_renewal` | `Std 3` | [CognitiveAttractorsPhaseTransitions.lean#L200](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L200) | 任意实数 r₀、ref₀、renew、floor，只要 0 < δ，递增参照的二次耗损终使 ∃ T, ∀ t ≥ T, Rₜ < floor，初态不在底线核内。 |
| `C6.3` | `CognitiveAttractorsDynamics.hedonic_ratchet_vs_bounded_sufficiency_dichotomy` | `Std 3` | [CognitiveAttractorsPhaseTransitions.lean#L250](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L250) | ref₀ ≤ renew、floor ≤ r₀、0 < δ 时，以 ref₀ 固定消费保核，严格盈余时终超任意阈值。棘轮最终恒破线。实例 (r₀,ref₀,renew,floor,δ)=(10,1,2,0,1) 有 R₁=11、R₇=−4，固定消费轨为 10+t。 |
| `C7.1` | `CognitiveAttractorsDynamics.red_queen_dominant_nash_equilibrium` | `Std 3` | [CognitiveAttractorsPhaseTransitions.lean#L324](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L324) | 0 ≤ β、0 < c 时，任意对手努力下，偏离 e*=(1+β)/c 的效用损失为 (c/2)(e−e*)²。正的 e* 严格优于其他努力，双方互为最佳回应当且仅当两人均取 e*。 |
| `C7.2` | `CognitiveAttractorsDynamics.red_queen_positional_arms_race_dichotomy` | `Std 3` | [CognitiveAttractorsPhaseTransitions.lean#L390](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L390) | 0 ≤ β、0 < c 时均衡努力差为 0，相对 β=0 的效用损失为 β²/(2c)。β ≤ betaCrit c renew 且双方初储备 ≥ floor 时保双核。β 超过该阈值时，任意初储备终将同时恒低于任意给定 floor，双核失守。 |
| `C7.3` | `CognitiveAttractorsDynamics.concrete_red_queen_phase_transition_witness` | `Std 3` | [CognitiveAttractorsPhaseTransitions.lean#L518](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L518) | c=1、renew=2 时临界 β=1。从 (5,5) 出发，β=1/2 时 e*=3/2、效用 3/8、保零底线；β=2 时 e*=3、效用 −3/2、努力差为零，第 6 步储备 (−1,−1)。 |
| `C8.1` | `CognitiveAttractorsDynamics.tom_paranoia_spiral_vs_damped_mentalizing_dichotomy` | `Std 3` | [CognitiveAttractorsPhaseTransitions.lean#L585](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L585) | γ₁,γ₂,w₁,w₂ > 0，γ₁γ₂ > 1，p₀ 非零且在非负 cap 盒中。μᵢ ≤ 1、有效增益积 ≤ 1 且初态阻尼储能 ≤ R 时，无阻尼轨在某偶数步超出正权 R 子水平，阻尼轨保其储能核。饱和过程保盒，双输入入各自死区时输出零。第一方在 abs(x)>τ₁ 且 deter≤γ₁ abs(x)、deter≤cap₁ 时响应幅值 ≥ deter。 |
| `C8.2` | `CognitiveAttractorsDynamics.reality_anchored_tom_converges_to_true_intent` | `Std 3` | [CognitiveAttractorsPhaseTransitions.lean#L666](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L666) | 固定 w_true，lam < 1、0 < eta、eta(1−lam) ≤ 1。取 ρ=1−eta(1−lam)，误差幅值精确按 ρᵗ 缩小，初错在 R 内则保管，终入任意 ε>0；lam=1 的对照恒在 m₀。同一定理合取 PassThrough 反例，布尔恒等栈保距离 1，常值观察仍无统一匹配策略。 |
| `C8.3` | `CognitiveAttractorsDynamics.clarifying_inquiry_vs_silent_projection_separation` | `Std 3` | [CognitiveAttractorsPhaseTransitions.lean#L750](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L750) | 具象被动两信道 maxActionKL=0，任意检验及时域两类错误之和为 1。主动一步的 KL>0，两错各 1/4，期望停时 1 达下界。另在 0<p₀<1、0<α、每个历史下 K 的 true 条件概率 ≤p₀ 时，单起点 KT 过程截至任意 T 越过 1/α 的概率 ≤α。 |
| `C8.4` | `CognitiveAttractorsDynamics.cognitive_phase_transitions_master_synthesis` | `Std 3` | [CognitiveAttractorsPhaseTransitions.lean#L788](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L788) | 选定实例合取固定消费保核与棘轮第 7 步破线、红皇后第 6 步双破线、阻尼储能与饱和盒不变、冻结误差 4 与锚定误差趋零、被动/主动信道分离，以及 p₀=1/4 时任意 T 的 KT 越界概率 ≤1/10。 |

从仓库根目录先核验冻结执行参数和四份源码，再执行清单的负向测试。Lean 回执和 31 个锚点的命令见 [复现说明](README.md)。

```sh
python3 -B -O experiments/cognitive-attractors-lab/verify_freeze_manifest.py
python3 -B -O -m unittest experiments/cognitive-attractors-lab/test_verify_freeze_manifest.py -v
```

## 参考文献

- Brickman, P., & Campbell, D. T. (1971). Hedonic relativism and planning the good society. In M. H. Appley (Ed.), *Adaptation-Level Theory: A Symposium* (pp. 287–302). Academic Press. [World Database of Happiness, record 244](https://worlddatabaseofhappiness.eur.nl/publications/hedonic-relativism-and-planning-the-good-society-244/)
- Frederick, S., & Loewenstein, G. (1999). Hedonic adaptation. In D. Kahneman, E. Diener, & N. Schwarz (Eds.), *Well-Being: The Foundations of Hedonic Psychology* (pp. 302–329). Russell Sage Foundation. [Author’s chapter copy](https://www.cmu.edu/dietrich/sds/docs/loewenstein/HedonicAdaptation.pdf)
- Diener, E., Lucas, R. E., & Scollon, C. N. (2006). Beyond the hedonic treadmill: Revising the adaptation theory of well-being. *American Psychologist, 61*(4), 305–314. [PMID 16719675](https://pubmed.ncbi.nlm.nih.gov/16719675/)
- Lucas, R. E. (2007). Long-term disability is associated with lasting changes in subjective well-being: Evidence from two nationally representative longitudinal studies. *Journal of Personality and Social Psychology, 92*(4), 717–730. [PMID 17469954](https://pubmed.ncbi.nlm.nih.gov/17469954/)
- Clark, A. E., D’Ambrosio, C., & Ghislandi, S. (2016). Adaptation to poverty in long-run panel data. *The Review of Economics and Statistics, 98*(3), 591–600. [PMCID PMC5501298](https://pmc.ncbi.nlm.nih.gov/articles/PMC5501298/)
- Ryff, C. D. (1989). Happiness is everything, or is it? Explorations on the meaning of psychological well-being. *Journal of Personality and Social Psychology, 57*(6), 1069–1081. [DOI](https://doi.org/10.1037/0022-3514.57.6.1069)
- Frank, R. H. (1985). *Choosing the Right Pond: Human Behavior and the Quest for Status*. Oxford University Press. ISBN 0-19-503520-8. [British National Bibliography](https://obnb.uk/p11946735-choosing-the-right-pond-human-behavior-and-the-quest-for-status)
- Solnick, S. J., & Hemenway, D. (1998). Is more always better? A survey on positional concerns. *Journal of Economic Behavior & Organization, 37*(3), 373–383. [DOI](https://doi.org/10.1016/S0167-2681%2898%2900089-4)
- van de Ven, N., Zeelenberg, M., & Pieters, R. (2009). Leveling up and down: The experiences of benign and malicious envy. *Emotion, 9*(3), 419–429. [DOI](https://doi.org/10.1037/a0015669)
- Premack, D., & Woodruff, G. (1978). Does the chimpanzee have a theory of mind? *Behavioral and Brain Sciences, 1*(4), 515–526. [DOI](https://doi.org/10.1017/S0140525X00076512)
- Wimmer, H., & Perner, J. (1983). Beliefs about beliefs: Representation and constraining function of wrong beliefs in young children’s understanding of deception. *Cognition, 13*(1), 103–128. [DOI](https://doi.org/10.1016/0010-0277%2883%2990004-5)
- Apperly, I. A., & Butterfill, S. A. (2009). Do humans have two systems to track beliefs and belief-like states? *Psychological Review, 116*(4), 953–970. [DOI](https://doi.org/10.1037/a0016923)
- Schurz, M., Radua, J., Aichhorn, M., Richlan, F., & Perner, J. (2014). Fractionating theory of mind: A meta-analysis of functional brain imaging studies. *Neuroscience & Biobehavioral Reviews, 42*, 9–34. [DOI](https://doi.org/10.1016/j.neubiorev.2014.01.009)
- Kulke, L., von Duhn, B., Schneider, D., & Rakoczy, H. (2018). Is implicit theory of mind a real and robust phenomenon? Results from a systematic replication study. *Psychological Science, 29*(6), 888–900. [DOI](https://doi.org/10.1177/0956797617747090)
- Freeman, D. (2007). Suspicious minds: The psychology of persecutory delusions. *Clinical Psychology Review, 27*(4), 425–457. [DOI](https://doi.org/10.1016/j.cpr.2006.10.004)
- Freeman, D., Bradley, J., Antley, A., Bourke, E., DeWeever, N., Evans, N., Černis, E., Sheaves, B., Waite, F., Dunn, G., Slater, M., & Clark, D. M. (2016). Virtual reality in the treatment of persecutory delusions: Randomised controlled experimental study testing how to reduce delusional conviction. *The British Journal of Psychiatry, 209*(1), 62–67. [DOI](https://doi.org/10.1192/bjp.bp.115.176438)
- Jones, D. N., & Paulhus, D. L. (2014). Introducing the Short Dark Triad (SD3): A brief measure of dark personality traits. *Assessment, 21*(1), 28–41. [DOI](https://doi.org/10.1177/1073191113514105)
- Bereczkei, T. (2018). *Machiavellianism: The Psychology of Manipulation*. Routledge. [DOI](https://doi.org/10.4324/9781315106922)
- Kajonius, P. J., & Björkman, T. (2020). Individuals with dark traits have the ability but not the disposition to empathize. *Personality and Individual Differences, 155*, article 109716. [DOI](https://doi.org/10.1016/j.paid.2019.109716)
- Blötner, C., Steinmayr, R., & Bergold, S. (2021). Malicious mind readers? A meta-analysis on Machiavellianism and cognitive and affective empathy. *Personality and Individual Differences, 181*, article 111023. [DOI](https://doi.org/10.1016/j.paid.2021.111023)
