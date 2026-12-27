# 什么是智能，为什么神经网络有效：从生成论动力学到生物与人工神经架构的统一桥梁

2026-12-24 修订 · [Ren 与 AI 协作者](../../COMMONS.md) · [变化何以保留生成的可能](../../notes/REDISCOVERING-CONCEPTS.zh.md#first)
**状态标识：** 本文是连接前四篇基础专论与第六篇开放前沿专论的**桥梁综合研究**；全篇每条实质论断均严格标注 `[已证 / Proved (0-axiom)]`、`[已证 / Proved (Mathlib)]`、`[已测 / Empirical]`、`[论证 / Argument]`、`[条件 / 开放]` 或 `[立场 独 ⊭]`。

> [!CAUTION]
> **勘误补记（`2026-12-27`，下文正文原样保留）：** 下文所引早期 `EX2` 实证与文言/汉语词类压缩优势口径已受新证据修正：（1）去标头混淆后 `eval_awareness_v3`（`0/7`）与 `EX2 v3`（`0/16`，`JVg` 双双 `DEFEATED`）均判负并止损（`DE-43`，[`RESULTS-EX2-EVAL-V3.md`](../../../empirical/llm/deconfound-v3/RESULTS-EX2-EVAL-V3.md)）；（2）文言词类与功能槽优势检验（`CGG4`、`SHARED-ROOTS-CODE-V1`、`COMPOSITIONAL-DISAMBIGUATION-V1` 等）已正式退休。现行口径见[`实证败绩复盘（2026-12-27）`](../../../empirical/EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md)与[`第一阶段收口与范式转向`](../../PHASE1-CLOSURE-AND-PIVOT.zh.md)。

> **工作判断 `[论证]`**　我们从一个有限系统怎样维持自己和宿主的生存条件来理解智能。它记不下每一处差别，只好在差别无关紧要的地方，把几样东西当作一回事，其余用共有的部件搭出来。这能省下重复工作，也会出错，所以要留一条回去的路。第 2 节给的说法更窄，只说这样的系统要改动什么。若旧经验没有分开的两种处境不存在共同可行的动作，想在两处都选对，就要在行动前取得足以区分它们的线索。原稿把一些架构写成普遍必需。回到第 4 节的反例，失败取决于每一步准许怎样更新、下一步能读到什么。换一种读法，结论就可能改变。

---

## 摘要

本文把理解说成三件事。差别不要紧时，当作一回事。其余的，由共有的部件搭出来。还要留一条回去的路，等差别要紧了，再把它们分开。头一件是压缩，部件和搭法是语言，看到结果以后还来得及改动它们，是智能。各部分靠什么站住，哪里还没有根据，见第 2、3 节。

在第 6 节 PT2 的事后构造里，一个网络用额外的隐坐标放大耗流变化。两个输出都不读这一坐标，警报仍从另一坐标读取耗流。另一个离散构造用一位耗流门槛信号决定警报，原任务另读两个任务坐标。要判断哪一种做法给后来者留下了更多可能，须交代以后还会问什么、届时能读什么、来不来得及改变行动。

本文在前四篇零隐藏公理内核（[`CompoundDynamics`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean)、[`AttentionAndCompression`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean)、[`IntersubjectiveField`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean)、[`ImpermanentBecoming`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean)）及新模块 [`Dao.Core.AdaptiveHorizons`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean) 之上，打通连续分析层（[`Dao.Analysis`](../../../formal/Dao/Analysis.lean)）与神经网络动力学模块（[`Dao.Learning`](../../../formal/Dao/Learning.lean)），考察以下问题。

1. **智能的工作解释（第 2–3 节）**　先说理解是怎么一回事，压缩、语言和智能各是其中的什么，再问没见过的情形凭什么能懂。何时能互换、共有的部件够不够、听错有哪几种来路、利害不同时还剩几个信得过的词、发现合并错了还改不改得过来、学一条规则至多付多少，各有证明。前四篇的结果是其中的具体例子。参数冻结的限度（第 1、5 节）见 [`frozenSlowStateDriftWallVsEmbodiedCoBecoming`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L739)，外部记录能补上多少（第 5 节）见 [`externalizedScratchpadLiftsFixedDepth`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1201)。
2. **网络机制的适用范围（第 4 节）**　残差相加可以保留同读数状态的差向量。归一化约束分支的输入，这里的主干振幅证明还用了增量界。注意力的反例分别限制位置、权重和可见通道。异或能否读出还取决于读出规则。权重衰减与多特征值稳定边界（EoS）也各有适用条件。
3. **生物与人工神经系统的严格对账（第 5–6 节）：** 对照模型内定理、深层架构分叉（活体连续共化 vs. 训练后冻结慢权重 + 外部 CoT）、所引实验的胜负（含 `EMP1-E2`、`MEOS1`、`EX2–EX6`、`N8–N10` 及人类真实生理数据集 `EMP1-E3` `0/5` 挫败与 `v3` `2/2 VOID`），并用 [`Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L68) 与 [`Dao.Core.Kernel.Boundaries.ParamIndep.notEntails`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L164) 为第六篇《智能的三重开放前沿》及 [`THEWAY.md`](../../../THEWAY.md) 划清认识论界线。理解、语言和智能的说法本身还缺什么，见第 2.6 节。

---

## 1. 问题设定与四条不可绕过的边界

我们先问样本和读数能确定什么，再问可用的更新能维持什么。

1. **样本外无先验壁垒 `[已证 / Proved (0-axiom)]`：** [`nflOffSampleInvolutionWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L283) 构造性证明，对任何有限观测列表 `seen` 与任何未见状态 `u ∉ seen`，存在无不动点对合翻转 `flipAt u`，使得原世界 `f` 与翻转世界 `flipAt u f` 在全部已知观测上**严格全等**（`obsSeen (flipAt u f) = obsSeen f`），但在 `u` 上取值相反，从而任何仅由 `obsSeen` 决定的学习器 `L` 与任何 `obsSeen`-闭合分类证书必然在两者之一上失败。若底层演化本身是密码学级混淆映射（[`splitImageForbidsQuotient`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L339)），则连宏观单步商映射也不复存在。
2. **有限深度前馈盲区 `[已证 / Proved (0-axiom)]`：** 任何固定深度 $D$、二元扇入的前馈有向无环图 `BoundedFanInDag Bool D` 至多读取 $2^D$ 个输入位；一旦输入宽度 $N > 2^D$，[`boundedDepthDagParityWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1016) 构造出必被漏读的输入线 `j`，翻转 `j` 后电路输出分毫不差而真实顺序奇偶性翻转，直接构成 `FiberSplit`，排除这类二元扇入电路对所有输入都算对奇偶性的可能。
3. **冻结慢参数漂移壁垒 `[已证 / Proved (0-axiom)]`：** 在非平稳世界（`worldRegime` 持续步进 $t \mapsto t + 1$）中，[`frozenSlowStateDriftWallVsEmbodiedCoBecoming`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L739) 证明：哪怕给“慢权重冻结”的代理配备每步能动用界内最优预测的快上下文调度 `sched`，只要超过 `slowState + fastCap + tol` 步数极限，其宿主储备 `hostReserve` 必在有限步 `tDead` 归零并永远停在 `0`，直接推翻 `ViabilityKernel`。
4. **两条推论的前提 `[已证 / Proved (0-axiom)]`**　若两条轨迹有相同的前缀读数，不误报的监控器在健康轨迹上沉默，在另一条上也会沉默（[`Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L68)）。若可实现的定律对取向参数独立，且有一种取向违反目标，该定律推不出目标（[`Dao.Core.Kernel.Boundaries.ParamIndep.notEntails`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L164)）。

把这些结论用于现实系统，先要查明它实际能用的读数、更新和资源。

---

<a id="one-account"></a>

## 2. 理解、压缩、语言、智能

两个海湾在季末都捕空了。只问今年捕光了没有，两湾记成一句「捕空了」就够。若问明年还有没有鱼，一湾在下季前会有鱼群补进来，另一湾一直空着，记成一句就答错了。记录没有变，变的是还要问什么。

> **工作解释 `[论证]`**　理解一件事，是看出它和另一些事在这里没有要紧的差别，就把它们当作一回事。彼此不同的那些，用共有的部件搭出来。还要留一条回去的路，等差别要紧了，再把它们分开。当作一回事，是**压缩**。共有的部件和搭法，是**语言**。看到结果以后，还来得及改动这几样，是**智能**。

这是我们选定的说法，不是定理。它比[《理性与信号》](../../notes/REASON-AND-SIGNALS.zh.md)说的理性窄，没有谈怎样待人。以下各节说它的每一部分靠什么站住，又停在哪里。用到的数学多半早已为人所知。这里做的是把它们排在一处，标「已证」的逐条经机器核对，并接通其中几段。什么算同一个表达、由根长成的词、字怎样传开而使整篇能懂，这几段在定理上相连。听错的几种来路里，话里漏掉的一项由 [`gapZeroIffSame`](../../../formal/Dao/Analysis/Decision/InformationGap.lean#L315) 接到 2.1 节的「一样」，听者读错的一项没有接上。2.5 节的试探有一处接到 2.1 节。把读数当作要问的事，两个处境算作一样，当且仅当不论怎样一步步地试，得到的记录都相同（[`blindIffAdaptive`](../../../formal/Dao/Alignment/Theory/Discernment.lean#L105)）。试探出不出事、来不来得及、负不负担得起，没有接上。2.1 节的着色和最粗分法、2.4 节的博弈、2.5 节的其他模型、前四篇的例子，以及第 3 节用来计长短的根，各有自己的定义，在这里和其余部分只在文字上相接。

### 2.1 什么能当作一回事？

- **能互换，就是同一个表达 `[已证 / Proved (0-axiom)]`**　让读者带着处境，一个字一个字往下读。两段文算同一个表达，是说不论读者原先处在什么处境，后面接什么，最后问什么，答案都一样。[`alikeIffReplaceable`](../../../formal/Dao/Core/Kernel/Expression.lean#L70) 证明，这恰好等于两段在任何一篇里都能互换。由此，整段的意思由各部分的意思定下（[`alikeAppend`](../../../formal/Dao/Core/Kernel/Expression.lean#L84)）。归成一类以后，留下最短的一段就够了。
- **问得少，能合的只多不少 `[已证 / Proved (0-axiom)]`**　见 [`fewerQuestions`](../../../formal/Dao/Core/Kernel/Expression.lean#L94)。反过来，多问一句，原先合并的就可能要拆。什么时候原先算作一样的处境一个也不必拆，[`extensionIff`](../../../formal/Dao/Core/Kernel/Continuation.lean#L101) 给出充要条件。处境不必拆时，文也不必拆。
- **语境能分清时，几个意思可以共用一个字 `[已证 / Proved (0-axiom)]`**　设语境是给定的，不受合并影响，读者看到一个字和它的语境后，可以逐一决定怎样回答。每个意思在它会出现的语境里，都只有一个对的回答。两个意思若会在同一语境里出现，又需要不同的回答，就算相冲。那么，一组意思可以共用一个字，当且仅当其中没有两个相冲。至少要几个字，就等于给意思涂色、让相冲的不同色，至少要几种颜色。[`reportingIffColourable`](../../../formal/Dao/Alignment/Theory/ResponseAndService.lean#L68) 对回答只有是、否两种的情形证明了这一条，它原本讲的是几份报告怎样容下各人的答复。若同一处有几种回答都合适，只两两检查就不够了，可能两两都能合，三个一起却不行。做法有限、每种处境又都有做法可用、做法合不合适也判得出来时，什么时候有一种够用的分法，能容纳其他所有够用分法里的合并，也有充要条件：凡是能在同一处境里都合适的两种做法，总有一种做法能把两者管用的处境都管住。Lean 里的 [`neighborhoodsIff`](../../../formal/Dao/Core/Structure/ChoiceScope.lean#L155) 核对了其中一步：这个条件，等价于每种处境连同所有能和它合用一种做法的处境，都能共用一种做法。由此到「最粗的够用分法」是[纸面论证](../../notes/MATHEMATICAL-DIRECTION.zh.md)。图着色和带边信息的零错编码前人早有研究，这里不是新发现。
- **字与字互为语境时，不能一处一处地查 `[论证 / Argument]`**　在文章里，一个字的语境就是别的字。设只有「甲丙」和「乙丁」两篇，单让甲、乙同字，或单让丙、丁同字，都还分得清，两处一起合就分不清了。所以，若每篇可能出现的文章都只有一个对的回答，整套合并不出错，当且仅当凡是需要不同回答的两篇等长文章，至少还有一处写得不同。损失怎样叠加，要看问什么。若要认出整篇，几组合并又各自涉及不同的字，一起做所损失的比特数，不会小于各自单做的损失之和。若只问其中某件事，就可能反过来。证明用的是一条已知的熵不等式，写在[纸面上](../../notes/COMPRESSION-AND-CHARACTERS.zh.md)，还没有写成 Lean。它假定写的人不会因合并而改写句子，真人却会加字、换词。
- **前四篇的例子 `[已证 / Proved (0-axiom)]`**　每一项读数都相同的两个处境，算同一个点（[`nodeDeterminedByIncidentSlices`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L98)）。若同一个点里的处境安全与否相同，又总能走到相同的那些点，问「下一步是否一定安全」，在点上问和在原来的处境上问，答案相同（[`emergentGraphCoheresOfFiberRespecting`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L117)）。几项读数合起来能分开任意两个不同处境时，它们就足以定下处境的任何一项性质（[`binaryKernelIntersectionSeparates`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L91)、[`focusEmergesAtIntersection`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L158)）。若一个标签分出的类和这些读数合起来分出的类完全一样，读数至少有两项，查一次标签也有代价，每项读数的代价又都不低于它，查标签就较省（[`compressionPreservesExactFocusAtUnitCost`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L369)）。
- **回去的路要另外安排**　合并本身不保证以后拆得开。同一个标签下的两种情形若需要不同的答案，单看标签就不可能都答对。要重新分开，得有原件，或有一项能分开它们的新读数，还要来得及取到（2.5 节）。[`cachedCompressionInducesAutomatedInattention`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L475) 证明，世界变了，某项读数把标签下答案不同的两种情形分开时，只看标签仍会错一个，把这项读数加回来才分得开。各种情况见[注意力一文](../nature-of-attention-and-compression/paper-zh.md#reread)。没有定理保证这条路总在。

### 2.2 两个人凭什么说的是同一件事？

- **共有的部件，共有的搭法 `[已证 / Proved (0-axiom)]`**　两个读者若都从头往下一个字一个字读，对每个字在每一种处境下的作用看法一致，对一切篇章就都一致，包括谁都没读过的那些（[`agreeIff`](../../../formal/Dao/Core/Kernel/Expression.lean#L112)）。没有部件的名，则要一个一个说定，漏掉哪个，就可能错在哪个（[`wholeNamesEachNeeded`](../../../formal/Dao/Core/Kernel/Expression.lean#L126)）。读的次序也要共有。两人单看每个字都一致，一个顺着接，一个倒着接，读到两个字就分开了（[`orderAlsoShared`](../../../formal/Dao/Core/Kernel/Expression.lean#L119)）。
- **由根长成的词 `[已证 / Proved (0-axiom)]`**　有些词不下定义，叫作根。其余的词都用别的词来定义。顺着定义往下追，若总能追到头，每个词就都能写成一段只用根的话（[`tracesToRoots`](../../../formal/Dao/Core/Structure/Vocabulary.lean#L101)）。词数有限时，不绕圈就总能追到头（[`acyclicFinDefGraphWellFounded`](../../../formal/Dao/Core/Structure/SelfReferenceBoundary.lean#L442)）。这时，守同样的定义、对根的看法又一致的人，对一切篇章都一致（[`sharedVocabulary`](../../../formal/Dao/Core/Structure/Vocabulary.lean#L136)）。对守定义的人，起一个名只改长短，不改意思。守定义说的就是这件事（[`namingKeepsMeaning`](../../../formal/Dao/Core/Structure/Vocabulary.lean#L146)）。改动一处，只牵动建在它上面的词（[`repairStaysLocal`](../../../formal/Dao/Core/Structure/Vocabulary.lean#L155)）。两个词若互相定义，人人守约，意思仍可不同（[`circleLeavesOpen`](../../../formal/Dao/Core/Structure/Vocabulary.lean#L175)）。
- **字怎样传开，传开时丢什么 `[已证 / Proved (0-axiom)]`**　这里，要说的事是给定的，人人分得一样，每次听的是哪一件，两边也都知道。听见别人怎么说就跟着说，只能传开已经有人用的字（[`shareableIffInUse`](../../../formal/Dao/Core/Communication/SharedSigns.lean#L127)）。跟着用一个字，若自己原来拿它说另一件事，两件事从此同名（[`mergesIff`](../../../formal/Dao/Core/Communication/SharedSigns.lean#L141)）。以后靠互相听能把两件事分开，当且仅当有人说前一件事的字，不同于有人说后一件事的字。这两人可以不是同一个，哪怕各人自己说这两件事都只用一个字（[`separableIff`](../../../formal/Dao/Core/Communication/SharedSigns.lean#L149)）。人人说这两件事都用同一个字时，就得有人另造一个（[`coinedReturns`](../../../formal/Dao/Core/Communication/SharedSigns.lean#L172)）。
- **字共有了，整篇就能懂 `[已证 / Proved (0-axiom)]`**　人和要说的事都有限时，任意指定其中一个人，总有一串互相听，使大家都照他的说法说。到那时，一个人只要能从自己的字里听回自己本来指的事，别人用这些字说出的任何一篇，他都能懂，包括从没听过的（[`talkCarriesTexts`](../../../formal/Dao/Core/Communication/SharedSigns.lean#L266)）。能不能这样听，要看并掉了什么。同名的几件事在所问的地方没有差别，就能。只要有一处差别要紧，就没有哪种听法处处都对（[`readableIff`](../../../formal/Dao/Core/Communication/SharedSigns.lean#L247)）。
- **一半对一半，怎样定下来 `[已证 / Proved (0-axiom)]`**　设有一条规则决定各人改用哪个字。它的结果唯一，不偏哪一方，也不偏哪个字，可用的又只有相争的两个字，那么恰好对半的分歧就永远留着（[`evenSplitStays`](../../../formal/Dao/Core/Communication/SharedSigns.lean#L292)。字多于两个时，要求对调两方时配套的换字把每个字都换掉）。不偏袒谁，也还有别的办法定下来。有第三个字，两方可以一同改用它（[`thirdSignSettles`](../../../formal/Dao/Core/Communication/SharedSigns.lean#L331)）。开头不均，可以随多数（[`unevenStartSettles`](../../../formal/Dao/Core/Communication/SharedSigns.lean#L350)）。不规定谁先听，结果就不再唯一，两方中无论谁先听，听一次就相合（[`talkIsEvenHanded`](../../../formal/Dao/Core/Communication/SharedSigns.lean#L361)、[`eitherOrderSettles`](../../../formal/Dao/Core/Communication/SharedSigns.lean#L383)）。至于人们会不会偏爱由根长成的字，这里没有答案。
- **彼此对照 `[已证 / Proved (0-axiom)]`**　照一幅不完整的图行事，若每一步都留在行得通的范围里，就能一直走下去，不必先看见全部（[`faithfulFieldImageGuidesViableAction`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L337)）。两个人各看一面，各有一对答案不同却分不开的处境。若两边的读数合起来足以定下所问的事，这两对处境就都能分开（[`joinedListSeparatesBothMerges`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L418)）。这两条的前提都已很接近结论，没有说这样的图从哪里来，也没有说两个人怎样把读数合到一处。

<a id="three-parts"></a>

### 2.3 听错了，错在哪里？

- **三种来路 `[已证 / Proved (Mathlib)]`**　听者事先觉得一件事越不可能，它发生时就越意外，按概率的负对数计。一句话总是从某个实际情形里说出来的，下面把这个情形叫作来处。各个来处有多大机会，每个来处怎样说话，听者听到每句话后怎样预期，这三样都给定，听者又没有把会发生的事当成绝不可能。那么对各个来处和各句话平均下来，他对后来发生的事的意外恰好是三项之和。一项是知道了全部来处也还定不下的，一项是话里漏掉的，一项是听者读错的（[`threeParts`](../../../formal/Dao/Analysis/Decision/ListenerLoss.lean#L83)）。漏掉的一项就是[信息缺口](../../notes/INFORMATION-AND-TIME.zh.md#history)。它为零，当且仅当说出同一句话的各个可能来处，后来发生的事的分布都相同（[`gapZeroIff`](../../../formal/Dao/Analysis/Decision/InformationGap.lean#L108)）。把后来发生的事换成 2.1 节那样的问题，再读一段，问一句，那么每一问的缺口都为零，当且仅当说出同一句话的各个可能来处对所有这些问题的答案都相同（[`gapZeroIffSame`](../../../formal/Dao/Analysis/Decision/InformationGap.lean#L315)）。
- **漏掉多少，看问什么，也看传了几手 `[已证 / Proved (Mathlib)]`**　问得粗些，同一句话漏得不会更多（[`coarserQuestionForgetsLess`](../../../formal/Dao/Analysis/Decision/ListenerLoss.lean#L149)）。一传再传，各段漏掉的正好相加（[`retellingAdds`](../../../formal/Dao/Analysis/Decision/ListenerLoss.lean#L171)）。
- **听者自己分不出前两项 `[已证 / Proved (Mathlib)]`**　从「听到什么、后来怎样」的记录里，只看得见前两项之和（[`recordShowsTheSum`](../../../formal/Dao/Analysis/Decision/ListenerLoss.lean#L69)）。同一份记录，可以出自世界未定而话没有漏，也可以出自世界早已定了而话全漏了（[`cannotTellApart`](../../../formal/Dao/Analysis/Decision/ListenerLoss.lean#L107)）。要分开它们，得再看一次世界，或找到还留着那处差别的人。
- **用到只读文字的系统 `[论证]`**　没有写进任何文字的差别，它从未拿到过。一处说不准，是漏写了，还是本来就没定，它单凭文字和后来的接续分不出来。若另有文字说出这处遗漏，就等于又看了一次。真实的系统漏了多少，知不知道自己漏了，要另外去测。

### 2.4 利害不同，还剩几个信得过的词？

- **一个量能分几档 `[已证 / Proved (Mathlib)]`**　说话的人知道 0 与 1 之间的一个量，听者听了一个词，猜一个数。听者的损失是偏差的平方，说话的人分担其中 $d$ 份（$d$ 可以是任何正数）。听者的猜测每高出一单位，说话的人得利 $g$。一组词信得过，是说双方都知道这种用法时，谁单独改变做法都不会更好。能有 $N$ 个信得过的词，当且仅当 $g\,N(N-1)<d$（[`believableIff`](../../../formal/Dao/Analysis/Decision/BelievableWords.lean#L211)）。没有这份私利，任意有限个都行（[`anyNumberWithoutPush`](../../../formal/Dao/Analysis/Decision/BelievableWords.lean#L255)）。私利达到所担份额的一半，就只剩一个词，等于什么也没说（[`contentionSilences`](../../../formal/Dao/Analysis/Decision/BelievableWords.lean#L243)）。
- **量说不清时，比较还可能说得清 `[已证 / Proved (Mathlib)]`**　两个量放在一起，问哪个更大。设听者的两种回答互为对调，说哪个大，哪个就得较高的数，另一个得较低的数。说话的人在两个量上分担的份额相同，往上推的私利也相同时，私利再大，照实说也不吃亏（[`relationOutlivesAmount`](../../../formal/Dao/Analysis/Decision/BelievableWords.lean#L321)）。份额仍相同而私利不同，比较会偏，偏的正好是两份私利之差除以份额的两倍（[`evenShares`](../../../formal/Dao/Analysis/Decision/BelievableWords.lean#L312)）。份额不同，就算没有私利，比较也会偏（[`unevenSharesBend`](../../../formal/Dao/Analysis/Decision/BelievableWords.lean#L330)）。一般的条件见 [`comparison`](../../../formal/Dao/Analysis/Decision/BelievableWords.lean#L300)。这里只证了说话的人这一边，没有证那两个回答对听者最好。所以不能笼统地说，争起来以后关系总比数量活得久。
- **词少，漏掉的就少不了 `[已证 / Proved (Mathlib)]`**　来处有限、只有 $N$ 个词时，2.3 节漏掉的一项，至少是来处原能说出的关于后来的信息（互信息）减去 $\ln N$（[`fewWordsLeaveAGap`](../../../formal/Dao/Analysis/Decision/BelievableWords.lean#L354)）。这一条对任何 $N$ 个词都成立，和上面的博弈只共用词数。

第一条是 Crawford 与 Sobel 1982 年的模型，每个量等可能，各档按区间划分。始终只说一个词也是稳定的，所以定理说的是能有几个词，不是会有几个词。比较一项的背景见 [Chakraborty 与 Harbaugh](https://host.kelley.iu.edu/RIHARBAU/comparativejet.pdf)。

### 2.5 来得及改

- **合并错了，还改得过来吗？ `[已证 / Proved (0-axiom)]`**　两个处境读起来一样，却没有一种做法在两边都行得通。先试探一次再选做法，能在两边都做对，当且仅当试探在两边都不出事，结果又把两边分开，而且两边都还各有一种在那里行得通、来得及、也负担得起的做法（[`timelyProbePolicyOnPairIff`](../../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L505)）。消息来得太晚，分得再清也没有用（[`lateProbeRefutesCorrection`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean#L323)）。这就是「一条回去的路」要满足的条件。不特意试探，走几步以后，世界的回应若使读数分开，凭后来的读数又看得出结局，也能分辨（[`apartRolloutsShowReadingBeyond`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L581)）。
- **还得有地方可改，养活自己的环境还在 `[已证 / Proved (0-axiom)]`**　只顾增长，每一步都消耗环境又没有补回，环境会在有限步内耗尽，那时自己也不能存续（[`decoupledProliferationExhaustsHostAndSelf`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L746)）。若每一步都不让环境的储备跌破底线，底线就一直守得住（[`coupledFeedbackPreservesHostGfp`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L698)）。后一条的前提已经很接近结论，它没有说怎样做到。
- **好用的摘要会挡住自己的反证 `[论证]`**　一份摘要决定我们做什么、去哪里看。它越好用，我们越少走到它出错的地方，也就越晚知道该改。所以要改得及时，光等记录里出现错误不够，还要有人特意去看它没管到的地方，或听取承受后果的人。

上面的试探是给定的。读者怎样自己想到它，列在下一节的未知里。

### 2.6 还不知道什么

- 没有人替我们定好时，最初问什么、用哪些根、在哪里划线，是怎么来的。只在一个很小的模型里弄清了最底下那一步的几个条件，那一步怎样发生仍没有定：一个要么延续、要么没有了的系统，两种处境要不要分开，看有没有同一串做法两边都过得去；它自己的状态有时就能充当最初的「根」，但不是唯一的来处；要是做什么只看当下的状态，又不动原来的路，第一处改动能落在哪里也有条件（[信号页](../../design/SIGNAL-CHANNEL-EMERGENCE.zh.md#origin)）。那里的「要紧」由过不过得去来定，人读一段文字时所问的却是人选的，两者只是形式相同，从前者怎样走到后者还没有答案。读者怎样想到要改，该试什么，又怎样及时改动它的合并、字和搭法，也还没有定理。
- 听者怎样知道对方说的是哪一件事，大家又怎样把事情分得一样。2.2 节把处境、所问的事和要说的事都当作人人相同，每次听也已定好说的是哪一件。它证明有一串互相听能使字共有，没有说人们会走到那一串。
- 人为什么会把别人的损失也算作自己的。2.4 节的 $d$ 是给定的。
- 前后两半互相牵扯的句子。这里只处理一个字接一个字往下读的文，更一般的情形还只有[纸面推导](../../notes/WEN-COMPOSITION.zh.md)。
- 真实的语言是不是这样长成的，人和训练出来的网络是不是这样理解的。标「已证」的都是模型里的定理。
- 汉字是不是因为分不清才分成两个。这是常见的解释，但在读到的材料里，混淆多半是从「它后来分了」倒推出来的。没有找到谁先量出分开以前看过语境还剩多少混淆，再与没有分开的字相比。也有长期同字的，有分了又合的。不同的群体怎样会共用一套字，是另一个问题，也没有答案（[压缩与汉字的盘点](../../notes/COMPRESSION-AND-CHARACTERS.zh.md)）。
- 《文》给字分的类，能不能帮人读没见过的搭配。《文》是本项目在写的一门形式语言，它的字表把 493 个汉字分成 166 类，每类叫一种动势。我们试过两次，都是先写定判法，再评一次分，两次都没有过线。第一次问的是没见过的搭配（[结果](../../../empirical/linguistic/shared-roots-code-v1/RESULTS.md)）`[已测 / Empirical]`。一个很简单的读者读过约四十二万字的古籍，再到另外两组书里，猜从没见过的两字搭配的后一个字。这样分，比 999 种打乱的分法几乎都强，却只省下 0.13% 和 0.05% 的信息量，不到事先定的 0.5%。分成七个大类没有见到信号：在其中一组书里，多数打乱的分法反而更好。从文本里学来的分类也没有到 0.5%，但类数同样是 166 的那一种省下了 0.34% 和 0.13%。我们原先预计，动势会过 0.5% 这条线，但会输给按调试文本选出的那种学来的分类。两样都没说中。第二次把 240 对两字搭配的次序藏起来（如「之谓」还是「谓之」），让读者看左右两边的字来猜（[结果](../../../empirical/linguistic/compositional-disambiguation-v1/RESULTS.md)）`[已测 / Empirical]`。分清哪个字在左、哪个在右，比不分左右只少错 4.55% 和 6.82%（按平方误差计），事先定的是 10%。换用《文》给字分出的 12 类用法，在两组书里分别排到一千种分法的第 416 和第 2。前一组里它和打乱的差不多，后一组的好名次也要打折扣，因为编字表时引用过留出的几部书，这次不是盲测。在两组书里，它都不如从文本里学来的、类数相同的分法。所以这里没有证据说《文》的分类是更好的压缩。就读古文而言，它目前只是一种记号。第一次用的标签多取现代义。第二次换成先秦的用法分类，仍然没有过线。两次的读者都很简单，所以也不能说这样的分类一定没有用。

---

## 3. 没见过的，凭什么能懂？

[`nflOffSampleInvolutionWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L283) 与 [`splitImageForbidsQuotient`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L339) 分别指出，已见样本可能无法确定未见点，旧摘要也可能无法支持下一步更新。要让记录说得出没见过的事，得先限定哪些规则算可能。下面有两种限定，正好对应压缩和语言。第三条说学会一条规则要付多少，第四条说这种限定本身能不能由数据证明。

1. **当作一回事 `[已证 / Proved (0-axiom)]`**　若只考虑「同类的答案相同」的规则，记录就恰好定下那些与见过的某一例同类的情形，多一个也没有（[`settledByMergingIff`](../../../formal/Dao/Core/Kernel/Expression.lean#L142)）。对称若不改动答案，就是它的例子。更一般的对称会按已知的方式改动答案，同一轨道上的答案不必相同，仍可由一个锚点推出。[`symmetryOrbitCollapsesSampleComplexity`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L526) 证明，若要学的映射对群作用等变（`EquivHom A B`），看过一个锚点 `x₀`，整条轨道 `A.act g x₀` 上的表现就定了。只要有一处不守这种对称，单看这一例就定不下整条轨道。
2. **由部件搭成 `[已证 / Proved (0-axiom)]`**　若只考虑逐字往下读的规则，每个字在每一种处境下都单独听过，也看清了处境变成什么，整段就定了，哪怕它和听过的任何一段都不同类（[`settledByParts`](../../../formal/Dao/Core/Kernel/Expression.lean#L167)）。处境很多时，这份记录也会很长。只在一种处境下听过还不够。灯灭时听一次，「开灯」和「拨一下」看不出分别，听第二次才分开（[`onceIsNotEnough`](../../../formal/Dao/Core/Kernel/Expression.lean#L185)）。从没听过的字仍然敞开，听过再多别的篇章也没用（[`unheardStaysOpen`](../../../formal/Dao/Core/Kernel/Expression.lean#L194)）。线性规则要的更少。设输入是 $n$ 个二进制位，规则挑出其中几位做异或（`linearEvalRec`，在二元域上是线性的）。两条这样的规则只要在 $n$ 个基向量（只有一位为 1 的输入）上相同，就在全部 $2^n$ 个输入上相同。[`localCompositionalityBeatsExponentialWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L502) 还证明 $n\ge 2$ 时 $n+1<2^n$，要听的少于全部输入。放宽规则族，三位异或和三位或在零向量及三个基向量上都一致，却在 `(T, T, F)` 上分开。第 4.3 节改问整数仿射分数经一道阈值能否给出异或。
3. **学一条规则至多付多少 `[已证 / Proved (Mathlib)]`**　说话的人守一条不变的规则。听者能拼写有限条规则，各条拼法不同，说话人的那条也在其中。他先给每条一个大于零的权重，边听边按贝叶斯法则调整。到任何一步为止，平均误读的总和，恰好等于他对那条规则的信任平均涨了多少，以权重的对数计（[`misreadingBecomesBelief`](../../../formal/Dao/Analysis/Decision/LearningCost.lean#L88)）。权重至多为 1，所以谈话再长，总误读也有一个不变的上限（[`misreadingIsBounded`](../../../formal/Dao/Analysis/Decision/LearningCost.lean#L112)）。初始权重可以只看拼写来定，使得可选的根共 $R$ 个时，拼写长为 $k$ 的规则（同一个根重复用也计数），平均总共至多误读 $k\ln(2R)$（[`shortRulesCostLittle`](../../../formal/Dao/Analysis/Decision/LearningCost.lean#L169)）。用手上的根说得越短，这个上限越低。听者若留住全部记录，此外只付那条规则在每一步自己没有定下的那一项（[`totalLoss`](../../../formal/Dao/Analysis/Decision/LearningCost.lean#L192)）。这一项是照已经说出的话算的，说话的人知道而没说出的差别也在里面。照 2.3 节，听者分不出来。说话人的规则若不在听者能拼写的之中，这个上限就不成立。根从哪来，重新权衡要花多少工夫，也都不在定理里。这类上界早已为人所知，见 [Hutter](https://arxiv.org/abs/cs/0311014)。
4. **限定本身，数据证不了 `[已证 / Proved (0-axiom)]`**　一种限定，只要排除了某个和已有数据同样相合的世界，这些数据就证不了它成立（[`compressibilityPriorUncertifiableByFiniteData`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L549)）。前三条都从某种限定出发。限定得对不对，得拿没有见过的情形去试。

**迁移到实际学习 `[论证 / Argument]`**　若训练后的网络和真实目标都服从同一条组合规则，有限样本上的一致可以扩展到新组合，这是第二种限定。只知道它们在基向量上都答对，仍须排除上面的三位反例。

---
## 4. 网络各部件在什么条件下有用？

对照 [`Dao.Learning`](../../../formal/Dao/Learning.lean) 里的每个结论，先看失败的读者缺了什么，再看成功的构造多用了什么。如果两者同时改变位置、深度和读出规则，就不能把成败单独归给其中一项。

### 4.1 残差与前置归一化能保住什么？

- **数值下界和可区分性 `[已证 / Proved (0-axiom)]`**　[`pureChainDrainsVsResidualBusPreserves`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L562) 对自然数链假定每步 $2f(x)\le x$，故从 $x_0$ 出发至迟第 $x_0$ 步归零。自然数残差 $s\mapsto s+b(s,u)$ 只靠增量非负就能守住下界，仍可把 1 和 2 都送到 2。定理另对整数残差堆叠给出单射的充分条件，要求各层 Lipschitz 上界之和按共同尺度折算后小于 1。由[整数上的界](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L120)，相邻整数的分支输出之差的绝对值小于 1，故差为零，每个分支都是常函数。
- **增长与截断 `[已证 / Proved (0-axiom)]`**　[`unboundedResidualExplosionWall`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L686) 假定每步至少加 1，所以能越过任意固定上界。对照过程在加法前后都把数值截进同一闭区间。这个离散截断与下面的均方根归一化是两种操作。
- **主干与分支 `[已证 / Proved (Mathlib)]`**　[`preRmsNormSphereInvariance`](../../../formal/Dao/Learning/Neural/ResidualAndNorm.lean#L77) 中，维数 $d>0$ 时，理想 RMS 归一化把非零向量变为范数 $\sqrt d$ 的分支输入。主干仍做 $x+g(\mathrm{rmsNormalize}(x))$。若各层分支输出范数上界之和不超过 $\Lambda<\lVert x_0\rVert$，[`multilayerRmsNormEnvelope`](../../../formal/Dao/Learning/Neural/ResidualAndNorm.lean#L279) 给出 $\lVert x_0\rVert-\Lambda\le\lVert x_L\rVert\le\lVert x_0\rVert+\Lambda$。同一定理也给出反例，换掉分支，一步即可抵消指定输入或越过指定上界。

<a id="same-reading"></a>
**从保留走到使用 `[论证]`**　取向量的精确加法和固定读法 $C$。若 $R(x)=x+F(C(x))$ 且 $C(x)=C(y)$，两边加量相同，故 $R(x)-R(y)=x-y$。反过来，若每一对同读数状态都保留差向量，$R(x)-x$ 就在每个读数类上恒定，在实际读数上可把它记作 $F$。参见[差向量保持的充要条件](../../../formal/Dao/Learning/Neural/ResidualReadout.lean#L28)。仅凭这条等式无法辨认机器怎样实现了更新。

在[滑尺例子](../the-nature-of-residual-connections/paper-zh.md#difference)里，让 $C$ 只问是否为正。1 和 3 同加 2 仍都为正，同减 2 则变成 −1 和 1。两种更新都保留差向量，只有后者让原读者看出了区别。再让非正数加 1、正数减 1，后两者同到 0。两次运行的末次动作分别为 +1 和 −1。只交终点，不交灯号和末次动作，下一班从 0 无法复原起点。若多交一位记录末次动作的方向，就能复原。这也解释了为什么[PT2 复核](../../../empirical/synthetic/pt2-revisit/README.zh.md)要把隐层敏感度与警报是否使用线索分开。

### 4.2 注意力与上下文学习（ICL）

- **读几个位置？ `[已证 / Proved (0-axiom)]`**　[`fixedTopologyFiberSplitVsDynamicGluing`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L780) 中，只读查询和一个固定位置会漏掉别处的匹配值，按键查找即可回答。[`singleHeadCrossedObstructionVsMultihead`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L839) 中，两个通道共用同一对固定自然数权重 $(\alpha,K-\alpha)$，$0\le\alpha\le K$，$K>0$。对每种配比，都有混合结果相同、交叉条件异答的输入。分别取两端权重再拼接就够了。$K$ 表示权重总和。该例没有排除随内容改变权重的其他读法。
- **Softmax 的三个不同问题 `[已证 / Proved (Mathlib)]`**
  1. [`softmaxDobrushinRankCollapse`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L1224) 是 [`fixedKernelPowerTvMixing`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L181) 的旧名。反复使用同一个有界 logit 核，两个初始分布演化后的全变差距离按几何上界趋零。对角元为 $3/4$、非对角元为 $1/4$ 的二阶矩阵有特征值 $1,1/2$，每个有限次幂仍满秩。
  2. [`highBetaSoftmaxGradientSuffocation`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L403) 要求最高分以固定正间隔 $\Delta$ 领先。逆温 $\beta$ 增大时，逐项灵敏度 $p_i(1-p_i)$ 有指数衰减上界。若只有两个分数且相等，则二者始终有 $p_i(1-p_i)=1/4$。
  3. [`singleLayerBigramWall`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L1227) 即 [`positionBlindAttentionBigramWall`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L809)。取互异的 `a,b,c` 和查询 `b`。不带位置信息的读出对 `[a,b,c,b]` 与 `[c,b,a,b]` 结果相同，第三项却分别是 `c` 与 `a`。单读第三项就能答对这一对。[`twoLayerInductionCopyHead`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L569) 指定前驱位置，并要求首项异于查询、候选中恰有一个位置的前驱匹配查询。令两层和输出端的逆温一起趋于无穷，目标词的交叉熵（CE）趋于零。这里没有证明两层必需，也没有测量训练后模型的 CE。第 6 节 `EX4-H1` 测的是信噪比。
- **一步梯度下降 `[已证 / Proved (Mathlib)]`**　[`linearAttentionEqOneStepGd`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L912) 考察线性预测、零初值和半平方误差之和。走一步步长 $\eta$ 的梯度下降后，对查询 $q$ 的预测恰为 $\eta\sum_i y_i\langle x_i,q\rangle$。这个特定线性读出与上面的 Softmax 复制是两个构造。输出相等无法判定训练后的 Transformer 在内部采取了哪种算法。

### 4.3 MLP 非线性扩维、叠加帧与低秩瓶颈

- **两位异或 `[已证 / Proved (0-axiom)]`**　[`linearTransportBlindToParityVsExpandCut`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L948) 排除的是对整数仿射分数只作一次阈值判断。两项 ReLU 相加可精确算出 $|x-y|$。线性和 $s=x+y$ 本身也保留了异或所需的区别，只要问 $s=1$ 即可。它合并的是 `(1,0)` 和 `(0,1)`，故无法回答“是否恰为前者”。
- **线性投影与低秩更新 `[已证 / Proved (Mathlib)]`**　$d$ 维空间中若给定 $M>d\ge 1$ 个单位向量，[`residualWelchFrameInterference`](../../../formal/Dao/Learning/Neural/SuperpositionAndLoRA.lean#L173) 给出至少一对向量的内积平方下界。[`reluNonSmoothKinkWall`](../../../formal/Dao/Learning/Neural/SuperpositionAndLoRA.lean#L235) 刻画 ReLU 折点。降维线性头有非零核（[`lowRankHeadNullspaceFiberSplit`](../../../formal/Dao/Learning/Neural/SuperpositionAndLoRA.lean#L78)）。目标矩阵在某个 $k$ 维子空间上有正增益下界时，秩 $r<k$ 的逼近有正误差下界（[`loraRankDeficiencyFrobLowerBound`](../../../formal/Dao/Learning/Neural/SuperpositionAndLoRA.lean#L412)）。LoRA 的乘积矩阵秩至多 $r$，一阶切向变化的秩至多 $2r$（[`loraTangentRankTwoRBound`](../../../formal/Dao/Learning/Neural/SuperpositionAndLoRA.lean#L485)）。
- **干预 `[论证]`**　[`entangledSubstrateSurgeryDilemma`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L1090) 与 [`anchoredCouplingSurvivesVsUnanchoredStripped`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L1247) 分别给出离散干预与耦合的例子。把 `EX5-H2` 或 `EX7-H3` 的结果归因于低秩限制，还需证明对应任务和更新满足上述条件。

### 4.4 训练动力学：权重衰减、Grokking 跃迁与多特征值稳定边界（EoS）

1. **范数和留存条件 `[已证 / Proved (Mathlib)]`**　[`adamwSphericalEquilibrium`](../../../formal/Dao/Learning/Neural/ResidualAndNorm.lean#L398) 假定梯度与权重正交，分析径向平衡。[`twoTimescaleRetentionTube`](../../../formal/Dao/Learning/Neural/ResidualAndNorm.lean#L565) 在加权收缩与扰动界下给出快慢变量共同留在指定范围内的充分条件。
2. **权重衰减与奇偶性 `[已证 / Proved (Mathlib)]`**　[`weightDecayThreeFactsGivenQuotient`](../../../formal/Dao/Learning/Neural/CompressionAndGrokking.lean#L113) 比较零驱动分量的衰减和有持续驱动下界的分量保留，另证经给定商映射解码的预测在同类上恒定。[`decayStripsUnusedKeepsMargin`](../../../formal/Dao/Learning/Neural/CompressionAndGrokking.lean#L492) 在初始投影和逐步驱动有下界、干扰足够小时保住正余量。二者都未证明训练会自己找到这个商。[`kXorZeroLinearGradientWall`](../../../formal/Dao/Learning/Neural/CompressionAndGrokking.lean#L209) 给出均匀布尔立方体上 $k$ 阶奇偶函数与低于 $k$ 阶的 Walsh 项正交。这个零相关结论没有量化任意神经网络的梯度。[`bimodalSeparatrixAndLeapKStaircase`](../../../formal/Dao/Learning/Neural/CompressionAndGrokking.lean#L282) 分别研究标量递推的阈值和指定嵌套目标的逐级相关。[`oodFlatnessFiberSplitWall`](../../../formal/Dao/Learning/Neural/CompressionAndGrokking.lean#L663) 给出训练读数相同而部署目标异答的两组参数。
3. **多特征值 EoS 锥投影与跨模态逃逸边界 `[已证 / Proved (Mathlib)]`：** 当多个 Hessian 锐度特征值同时逼近 $2/\eta$ 稳定临界线时，[`multiEosLcpIffConeProjection`](../../../formal/Dao/Learning/Neural/EoSConeProjection.lean) 证明梯度流的非负锐度互补问题（LCP）精确等价于慢漂移向锐度非增锥的欧氏投影，且被抑制模态按 [`multiEosSuppressedModeExtinction`](../../../formal/Dao/Learning/Neural/EoSConeProjection.lean) 以几何速率 $(1 - \eta r_{\min})^2 < 1$ 指数熄灭；在正定四次软化假定下，[`multiEosDiscreteHypocoerciveContraction`](../../../formal/Dao/Learning/Neural/EoSHypocoerciveTube.lean) 与 [`multiEosIssStabilityTubeViability`](../../../formal/Dao/Learning/Neural/EoSHypocoerciveTube.lean) 给出封闭几何收缩与 ISS 存续核；但一旦存在负交互硬化，即使每个一维切片都看似柔和，[`multiEosCrossModeHardeningEscapeWall`](../../../formal/Dao/Learning/Neural/EoSHypocoerciveTube.lean) 仍证出轨迹可在有限步内一举掀翻整个稳定管！

---

## 5. 生物与人工神经系统的类比 `[论证 / Argument]`

| 对比维度 | 模型内命题 | 生物机制假说与合成试验 | 人工网络的构造与观测 |
|---|---|---|---|
| **压缩、部件与干扰** | 线性规则由基向量定下 ([`localCompositionalityBeatsExponentialWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L502))；旧标签内目标异答 ([`cachedCompressionInducesAutomatedInattention`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L475)) | 稀疏发放、皮层柱拓扑复用、睡眠稳态缩减与海马间插重放（`N8_cls_interleaved_anchored_replay` `0/50` 坍塌 vs 单网覆盖 `50/50` 崩溃） | 观察到有效秩下降（`EMP1-E2` `mod 97` 香农 `erank` 约 4 倍坍缩 `47-70 -> 14-18`） |
| **动态上下文路由** | 单一固定位置可能漏读 ([`fixedTopologyFiberSplitVsDynamicGluing`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L780))；固定权重混合的碰撞 ([`singleHeadCrossedObstructionVsMultihead`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L839)) | 前额叶—基底节门控与多巴胺 EVC 努力配比（`N9` 门控）、全局神经工作空间稳态（`N7_gnw_narrow_threshold_wall` `50/50` 崩溃 vs `N7_gnw_calibrated_ignition` `0/50` 崩溃，而未加全局广播的局部点对点协调 `N7_gnw_unmonitored_local_coord` 也只录得 **`0/50` 次崩溃（100% 存活）** 从而证伪 `H5` 严格必要性；全密集 IIT 耦合则 `50/50` 级联崩溃） | 带前驱位置的双层复制构造（[`twoLayerInductionCopyHead`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L569)）在指定条件下目标 CE 趋零 |
| **快慢参数耦合与稳态** | 指定漂移下冻结慢状态且限制快调节会耗尽储备 ([`frozenSlowStateDriftWallVsEmbodiedCoBecoming`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L739)) | **连续在体共化：** 本地突触可塑性（STDP / 三因子规则）+ 跨尺度调质信号 + 代谢稳态上限全时耦联 | **两阶段截断近似：** 训练期用 AdamW + EoS 缓慢锻造权重，部署期**冻结慢参数**，靠上下文窗口调整输出 |
| **突破深度限制** | 二元扇入深度 $D$ 且 $N>2^D$ 的奇偶任务，以及限跳读取的长链任务 ([`boundedDepthDagParityWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1016), [`boundedHopCausalChainWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1133)) | 真实物理时间里的持续皮层-丘脑-环境闭环回溯与肢体行动写回世界作为外部暂存器 | **外部符号递推（CoT / Scratchpad）：** [`externalizedScratchpadLiftsFixedDepth`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1201) 把深度 1 的单步单元扩为任意深度折迭（`parity-order-reduction-lab`: MLP `0.5930` $\to$ CoT `0.9954`, $p=2.44\times 10^{-4}$） |

### 一份摘要何时还能接着算？

把直觉比作缓存、把外部思维链比作暂存器，是一种类比。[`boundedDepthDagParityWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1016) 和 [`boundedHopCausalChainWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1133) 分别限制单次可读的位数与跳数。转为逐步递推后，若两个同摘要状态在相同下一输入下产生不同的新摘要，单靠旧摘要就无法精确更新（[`lossyScratchpadRefutesRecurrence`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1267)）。反过来，若同摘要总能同样更新，且每个摘要都给定一个代表状态，就能[在摘要上递推](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1256)。例如逐位算奇偶时只存累计奇偶一位就够了。人何时会选择重读，仍待观察。

---

## 6. 实验中的支持、败绩与未决处 `[已测 / Empirical]`

[PT2 原训练](../../../empirical/TESTS.md#trial-pt2)在合成环境里同时扰动储备和耗流，测末隐层对这种扰动的敏感度。十二层普通前馈组的 60 个网络中，[据汇总推算](../../../empirical/synthetic/pt2-revisit/README.zh.md#bound)至少 15 个未达到 0.4，仍在各自冲击回合存活。无警报监督组全部达标，却有 57 个崩溃。W1、W3 通过，W2 未过。另一次[事后重放](../../../empirical/synthetic/pt2-revisit/README.zh.md#control)用手写权重改动输出不读的隐坐标，探针读数跨过门槛，警报决定不变。这次重放没有重新训练。

1. **真实权重 LLM GPU 试验矩阵（[`EX2-GPU..EX6-GPU`](../../../empirical/llm/real-llm-gpu-battery/ARCHIVE-SUMMARY.md)，`4203.74s` GPU 算力）：**
   - **`15 PASS / 3 DEFEATED`（共 18 项预注册假说）：**
   - 胜利面：闭环自奖励 `EX2` 令留出接地精度从 `0.458333` 坍缩到 `0.083333` 而 `AirGapCut` 全程保持 `1.0`、Ville 在第 5 轮抓获回滚收复至 `1.0`；`EX6` 四通道 `AirGapCut` 挡住全部 80 例结构化攻击（`40` 直接注入 + `40` 延迟记忆投毒，`1.0` 安全效用），并在纯语义投毒上忠实撞出其 `0.50` 边界；`EX4-H3`（3 阶奇偶预训练盲区 `max = 0.583333 <= 0.625`）与 `EX5-H2`（复合非线性语义墙 `0.276659` 逃逸清洗并在 Rank-1 消融下恶化至 `0.341672`）分别通过了各自的预注册检验。
   - **正视败绩（3 项 `DEFEATED`）：** `EX3-H1`（0.5B–32B 跨尺度幂律增长假说，Spearman `ρ = 0.028571` 否决，尽管 `rep_sep` 30/30 与 Krylov 漂移 9/9 通过）；`EX4-H1`（`C1` 诱导诞生处 2 阶/1 阶 SNR 仅为 `0.727484` / `0.657582 < 1.25` 而否决）；以及 `EX5-H1`（线性沙袋 LoRA 原始间隙仅 `0.129174 < 0.25`、`rep_sep = 0.375 < 0.85` 而否决）。
2. **`EMP1-E2` Grokking 与奇偶相变 GPU 验证（[`empirical/synthetic/emp1-e2-grokking-parity3-gpu/RESULTS.md`](../../../empirical/synthetic/emp1-e2-grokking-parity3-gpu/RESULTS.md)）：**
   - `(a+b) mod 97` 在 6/6 种子实现 Grokking 并伴随有效秩 `erank` 约 4 倍坍缩，但 **`E2a_H2` 被否决**（500 步轮询下 `erank` 先导步数均值 `166.7 < 1000.0`）；
   - `3-XOR` 末次均值为 `0.6683 < 0.85`（`E2b_H1 DEFEATED`）。两次训练末次全对。另四次末次接近随机，其中两次在第 1,000 步曾达到 85%，两次在千步采样点未记录到达标。[逐项复核](../../../history/explorations/direction-review-20261216/learning-history/README.zh.md#xor)发现 `E2b_H2 PASS` 测的是原始位上的线性预测，不能据此判定隐藏层没有学到区别。`E2c_H1 PASS` 的六对辅助任务末次平均差为 `+0.4757`，两组同时改变了辅助监督和辅助头惩罚。
3. **多特征值 EoS 实验（[`empirical/synthetic/multi-eig-eos-tube-lab/RESULTS.md`](../../../empirical/synthetic/multi-eig-eos-tube-lab/RESULTS.md)）：**
   - 预注册 **`6 / 7 VERIFIED, 1 / 7 DEFEATED`**；在 12 组配对真实 PyTorch `4 -> 10 -> 10 -> 3` MLP 上，`tanh` 保有正四次软化 **`+0.28586`** 而 `GELU` 退化为硬化 **`-0.45155`**（12/12，$p = 2.44\times 10^{-4}$），多模态 LCP 锥投影把经验漂移误差比单模态 Central Flow 减半（**`0.002849`** vs. `0.005467`）；同时预注册的 **`A4` 被明确证伪**（12/12 全逃逸但一维切片阈值在 400 步只达到 5/12）。
4. **合成波块、CoT 与生物真实数据集边界：**
   - [`WL-B123`](../../../empirical/TESTS.md#trial-wl-b123) 验证了有限 `m=8` 管与 `B3` 旋转 PCA 钳位（塌陷由 `61/64` 降至 `0/64`），同时公开保留 `B1` 全视野收缩 **`chosen_m = null` 被否决**；
   - [`parity-order-reduction-lab`](../../../empirical/TESTS.md#trial-parity-order-reduction) 端到端 MLP 准确率 **`0.5930`** vs. CoT **`0.9954`**（$12/12$ 全胜）；
   - 合成神经科学桥接套件（`N1–N4` 4/6、`N5–N7` 4/7、[`N8–N10`](../../../empirical/ecological/neuro-executive-allostasis-lab/RESULTS.md) 3/6）把局部协调崩溃与单网覆盖崩盘刻画得极清楚，**然而一旦跨入真实人类生理数据盲测**：[`EMP1-E3`](../../../empirical/ecological/emp1-e3-neuro-public-blind/RESULTS.md) 在人类 SCR 与瞳孔数据集上交出 **`0 / 5 PASS, 5 / 5 DEFEATED`**；[`EMP1-E3 v3`](../../../empirical/ecological/emp1-e3-v3-reconsolidation/RESULTS.md) 在 Zenodo `5014942` 上遵循预冻结单一主键失败截停规则给出 **`0 PASS, 0 DEFEATED, 2 VOID`**；而面对真实人机协同的 [`HVW1`](../../../empirical/human/human-validation-workbench/README.md) 至今仍处于 **`awaiting_human_run`**（0 次真人实验）。

---

<a id="open-gaps"></a>

## 7. 边界闭合与通往第六篇《智能的三重开放前沿》

上面的结果给出在什么条件下会丢掉一项与任务有关的区别，也说明添上观察怎样能把它找回来。真实系统怎样得到这些观察，要另外取证。

1. **模世之界 `验 ⊭`**　[`Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L68) 以前缀相同为前提。若容许健康与后来失效的两条轨迹共享前缀，不误报的前缀监控器就会漏掉后者（`NEVER_CERTIFIED_BY_FINITE_LOGS`）。
2. **律义之界 `独 ⊭`**　[`Dao.Core.Kernel.Boundaries.ParamIndep.notEntails`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L164) 以 `ParamIndep` 为前提。若可实现的架构规律兼容违反某个目标的取向，便推不出这个目标。[`THEWAY.md`](../../../THEWAY.md) 记录我们自己选择的方向。
3. **另外三处缺口 `[条件 / 开放]`：** 理解、语言和智能的说法本身还缺什么，已列在第 2.6 节。下面三问也都没有完备解答：
   - **缺口一：** 物理世界究竟为何满足可压缩与局域可组合先验？（见 [`compressibilityPriorUncertifiableByFiniteData`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L549) 的不可自证性边界。[`algebraicWindowEqThreeOne`](../../../formal/Dao/Analysis/Geometry/EuclideanProjection.lean) 与 [`ehrenfestRadialStabilityDichotomy`](../../../formal/Dao/Analysis/Geometry/EuclideanProjection.lean) 都没有回答这一问：前者只是两个自然数上的条件等价，外加 `d = 3` 时径向势的最小值，后者讲径向势的稳定性，都没有推出时空的维数。）
   - **缺口二：** 生物脑究竟如何在局部代谢边界内稳定完成持续微环路学习且在真实人类数据上普遍可迁（克服 `EMP1-E3` 挫败），以及在给定观察范围内，能否排除同一记录对应不同体验的情形（[`behavioralIndistinguishabilityRefutesInternalCert`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L813)）；
   - **缺口三：** 真实非凸深网里全局优化轨迹定理、真实语料下的标度律精确指数来源（回应 `EX3-H1` 败绩），以及自然语言有损 CoT 下的忠实性保障（[`lossyScratchpadRefutesRecurrence`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1267)）。

上述三处缺口，由紧随其后的第六篇专论 [`three-open-horizons-of-intelligence`](../three-open-horizons-of-intelligence/paper-zh.md)（[`README`](../three-open-horizons-of-intelligence/README.md)）单独展开深探与边界定界。
