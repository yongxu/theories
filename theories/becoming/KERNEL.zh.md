# 形式数学核

<a id="形式数学最小核最小双核与建设性综合层"></a>

[English](KERNEL.md) · [首页](../../README.zh.md) · **形式数学核** · [规范地图](CANONICAL-MAP.zh.md) · [对齐基础](ALIGNMENT-FOUNDATION.zh.md) · [人工审计指南](HUMAN-AUDIT-GUIDE.zh.md) · [检验](../../TESTS.zh.md)

*2026 年 11 月 30 日版，通读约需 71–93 分钟。*

把几个过程接起来，或换一个尺度看，哪些性质还能保留？假设一个信号经过两步处理。如果每一步都不会拉大两个可能输入之间的距离，那么把两步接起来，也不会拉大这个距离。这条结构定理只用到了大小关系的传递性。数学核的操作部分进一步证明哪些信道满足这个前提。保正且保持归一化的线性信道不会增大两个态之间的基距离。在有限概率分布上，得到的是总变差距离不增。对有限维量子态，若信道由一组有限的 Kraus 算子给出，则经过信道后迹距离不增。[组合律证明](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Enriched.lean) · [信道定理证明](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean)

换尺度时也可以问，哪些目标仍然可达？若微观路径都能投影，且每条商空间路径都能从每个代表元提升，则每段历史之后哪些宏观目标仍然可达（AG EF），在两个尺度上完全一致。在四状态模型 W3 中，预算内的观测可精确回答这些查询。[可负担分辨率下的开放未来](#可负担分辨率下的开放未来)

| 部分或构造 | Lean 包／入口 | 模块数 | 声明 / 定理 | 公理配置 | 数学职能 |
|---|---|---:|---:|---|---|
| **结构定理**（Core Kernel I） | [`Becoming.Kernel.*`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean) | `5` 锚定文件（位于 `16` 模块 `L0-kernel` 层内） | `213` / `145` | **`0` 公理**（仅 `Init`） | 10 原子关系模态、耗散、富化度量、对角化与有限计数内核（`L0`/`L1`） |
| **操作数学**（Core Kernel II） | [`OperationalSpace`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace.lean) | `12` | `507` / `350` | 标准 `3` 公理（`Classical.choice`、`Quot.sound`、`propext`） | 无矩阵基范空间、`θ ∈ (0, ∞]` Donsker–Varadhan、Willems 环路网络、任意有限维混合态 Barnum 充要条件与 `L2`/`L3` 姊妹模型 |
| **构造层 #25** | [`ConstructiveSynthesis`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis.lean) | `11`（`7` 支柱、`3` 个连接模块、根模块） | `644` / `434` | 支柱 3：**`0` 公理** `[]`；其余：标准 `3` 公理 | 部分观测综合、APS 重复博弈、反思时钟与 `AG EF`、Ville、指数型越障概率上界、Wald–Chernoff 下界、非平稳 SGD |
| **构造层 #21** | [GenerativeViability](../../experiments/integrated-correction/general-framework/generative-basis/lean/generative-viability/generative-viability-verification.json) | `8` | `635` / `327` | L1 手写证明 `[]` | 观测纤维内最坏支出与接口维持成本 |
| **构造层 #22** | [ScaleIrreducibility](../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-irreducibility/scale-irreducibility-verification.json) | `5` | `164` / `115` | L1 手写证明 `[]` | 精确摘要与有界误差解码 |
| **构造层 #23** | [OpenOntology](../../experiments/integrated-correction/general-framework/generative-basis/lean/open-ontology/open-ontology-verification.json) | `6` | `337` / `174` | L1 手写证明 `[]` | 有类型的交接、凝聚与轨迹提升 |
| **构造层 #26** | [OpenConcern](../../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/concern-emergence-verification.json) | `7` | `386` / `176` | L1 手写证明 `[]` | 保留伤害差异的商与可负担分辨率下的开放未来 |

---

<a id="核是带着跨区域案例的诸定律"></a>

## 1. 数学核：一种共同的语言，以及它贯穿整个账本的诸定律

*2026 年 11 月 30 日（KP 行）。Ren 读过本节，说可以合入（[他的原话](../../sources/15-codex-theory-conversations/2026-11-30-the-kernel-page-read-land-it.md)）。本节代他作出的两项选择，凭这句话而成立：诸定律在其证明所在之处点名；尚无案例的陈述就照实说明。*

数学核不是一个文件夹，而是一份很短的定律清单：每条定律在账本的几个区域（认识、地图、意义、根、集体、生命、方法）中都有案例，并且都用同一种共同语言陈述。当用到它的定理分布在几个区域、而它本身又不是清单上另一条定律的案例时，一条定律便属于数学核（[11 月 29 日接受的检验](../../sources/15-codex-theory-conversations/2026-11-29-the-kernel-is-laws-with-cases.md)）。别处的某个定义若经展开、或经一条已证明的等价，被表明是数学核中某个概念的实例，这就是一次*识认*：只陈述一次，不省去任何证明。算术与列表引理属于基础库；需要某种全知原则（LPO、WLPO、Markov）才能得到的结论，是核心包零公理规则的边界，不是数学核的定律。

这份清单接续[方法篇 §7（英文）](chapters/08-METHOD.md#shared-laws-and-connectivity)中的五条共律，它们在[根篇（英文）](chapters/01-ROOT.md#r-shared-laws-on-the-grammar)中以文法陈述：闭包、平衡、有限运行、归并、扩大，各是下表的一行。清单另外加入：最大的存续区域、一族的透支、两条历程保持相关、锁定、防火墙、对角化。§7 还把中心声明放在[一个根的边缘](chapters/08-METHOD.md#r-one-root-to-its-edge)上，平衡位于这一边缘，因为文法能表示它，却不借助数量就无法陈述它；这一放置尚未针对本清单重做。

本节背后的数字（对每条定律：经证明项到达它的定理，以及这些定理所在的模块与区域）由[研究文件夹](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/kernel-page-2026-11-30/README.md)中的 [`kernel_table.py`](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/kernel-page-2026-11-30/kernel_table.py) 从证明调用打印生成；本页不手写任何数字。

### 1.1 语言

共同的语言是关系的文法：一个关系（`«际»`）、它的闭包（`«所闭»`）、在它之下封闭的谓词（`«闭»`）以及所及者（`«及»`）。所及沿映射而保持：一个映射若把一个关系的每一步都带到另一个关系的一步，就把前者所及带到后者所及（`«保之及»`）。所及随关系增大而增大，是它在恒等映射处的情形（`«及之单调»`）；在一个对应之下双向保持所及（`«及之对应»`）、一条线的像（`Web.line_image`），以及成员的回路读作其整体的回路、沿整体之塔上行、在整体自身的流中（`WhatLasts.LoopInTime.whole`、`WholeLoopInTime.up`、`WholeLoopInTime.flow`），都是对它的调用。并非每条定律都已到达这一文法。按[方法篇 §7](chapters/08-METHOD.md#r-one-root-to-its-edge) 的规则放在根的边缘上，下列定律（每条取一条定理）中，一条本身就是文法定律，四条与之相连，两条在陈述中带有平衡，而判者、防火墙、对角化与截止分界在那里尚无位置（研究文件夹中的边缘计数）。在内核文件中，只有模态与不动点的几座桥到达文法（`closed_closure`、`gfp_guardBoxOp_iff_within_closure`、`closed_iff_grammar_closed`、`box_iff_grammar_held`、`contextEq_is_grammar_class`）；耗散、距离、对角化与计数这几个文件没有通往文法的桥。账本在两种很少相遇的载体上读这一文法：一是带有运行与轨迹的进程（`Frame.Run`、`Trace`、`Reach`、`Invariant`；`Invariant` 就是进程各步上的 `«闭»`，见 `Frame.invariant_iff_closedUnder`），二是网上随时间变化的水平与流（`Flow.Balances`、存量、有序标度中的数量）。`Kernel.Modal` 的 `Box` 经展开就是文法的“逆向所承”，它的 `Closed` 经一条已证明的等价就是 `«闭»`。迭代是 `Recurrence.Law.orbit`。沿证明与定义追下去，11 月 29 日提案的十三条定律（每条一条定理）中有八条经过“在一个关系之下封闭”（`«闭»`，或经 `closed_iff_grammar_closed` 的内核 `Closed`），其他任何概念为至多六条所共有；对角化、鸽笼与截止分界与其余各条毫无共有之处（研究文件夹中的一个草稿列举器，经一位独立读者读过）。此后，鸽笼的回路形式及其在时间中的读法，都以这一文法陈述（`«及»`、`«所闭»`）。

两种载体由两座桥相连，各对应一种前提：一个平衡的世界是交换之律（exchange）的一次运行（`World.balancedRun`），它承载每一步都成立的定律；把时间读作状态，则承载前提自某一步起或在某一段上成立的定律。一个在草稿中编译的适配检查把三条定律以识认方式搬过去，一条以证明方式搬过去（研究文件夹中的载体检查）；它尚未合入。另一个同样在草稿中的适配检查经展开表明：沿一个可判定、自反且传递的关系存续的谓词，既是非扩张定律在两值上的情形（真值上的 `IsScaleDPI`），也是存储定律在零流量下的情形；带流量的中性对定律到达不了真值，因为真值不可相消（一个既幂等又可消的加法是平凡的）。两者都是识认。

### 1.2 诸定律

每条定律都给出其前提、陈述它的定理，以及其他区域中经证明项到达它的案例。一条定律有几个陈述时，先列最一般的那个。

| 我们研究什么 | 定律 | 在哪里证明 | 贯穿账本的案例（经证明项） |
|---|---|---|---|
| 什么持续存在 | **沿所及而存续。** 一个在关系之下封闭、在 x 处成立的谓词，在从 x 所及的一切处都成立。 | `«闭之及»`（`GrammarLaws`）；在进程上 `Invariant.reach`（`Frame`）；在轨迹上 `Kernel.Modal.postFixed_trace_preserved` | 存续核跨尺度的传递（`lax_kernel_of_certificate` 调用 `Invariant.reach`，链与水平封闭都经它到达） |
| 什么持续存在 | **存续区域是最大的。** 一个落在守卫之内、每一步都保持的集合，包含于守卫永不失败的那些状态之集；这个集合本身也在守卫之内并被保持。它是一步的最大不动点（`Gfp`）。 | `Viability.Certificate.kernel`；`Kernel.Modal.gfp_greatest`、`gfp_step_viability`；在有限列表上 `PredicateIteration.iter_largest` | `Viability.kernel_iff_gfp`；控制核，即存在某个动作使每个后继都安全的最大区域，其证书与策略相同，以及只经一个关系读取的策略下的控制（`ControlKernel`、`ObservedControl`）；在有限列表上，经列表形式 `PredicateIteration.iter_largest`，有列表迭代（`Iteration.iter_iff_gfp`，它陈述与 `Gfp` 相等，由列表形式证明）与 `GuardHorizon.viable_iff_closed`；一旦失败、锁定或噤声成立就无法再修订者（`Soundness.ReRevisable.not_of_*`）；文法的 `«生生»` 在更新之步上展开为 `Gfp`，它的核 `«核»`，即一个类中该关系保持不变的最大对称关系（`«根»`），是关系上的同一条定律（两者都是识认） |
| 什么在消耗 | **一段之上的平衡。** 若一段中每一步的新水平加上流出者等于旧水平加上流入者，则在整段上求和后同样成立；以及它的 ≤ 形式。 | `Prelude.balance_over_stretch_on`、`le_over_stretch`；任意数量上只计损失的形式 `Amounts.losses_within`；运行形式 `Kernel.DissipativeOpen.nat_stretch_balance` 由 `le_over_stretch` 证明 | 网上的存量与流（`Flow.accumulates_on`）以及建立在其上的诸读法 |
| 什么在消耗 | **有界单调的量会停下**，分两半，尚无证明把它们连起来。*下降：* 有序标度中自 T 起从不上升、在某类步上每步至少失去 ε、且 m·ε 不在其 T 时水平之内的量，该类步不会无尽地重现。*秩的稳定：* 若每一步要么某个条件成立，要么一个有见证的整数秩上升一，而秩以 N 为界，则从秩为 c 处起，在 N − c 步之内该条件在某一步成立。 | 下降：`Amounts.rests`，其整数情形 `Renewal.falls_not_recurring`；秩：`Kernel.Enriched.witnessed_rank_stabilizes`，`monotone_chain_stabilizes_within`、`BoundedRankChain.stabilizes` 与 `antitone_chain_stabilizes` 现在都是对它的调用 | 下降：耗竭、耗散与封闭变化的不重现诸定律；秩：`Refinement`、`RenewalBound.renewal_within_rank_bound`、`Undecided`、`Training`、`ReflexivePrediction`、`LoopReturn` |
| 任何事物怎样消耗维系它者 | **一族的透支。** 在平衡之下，每个给予成员的在场者都受支持，并要求某个成员的需求至少为 m：若在前 n 步中、存量仍满足 m 的每一步，一族的摄取都不少于其补充加上一个短缺量，且起始存量低于 n 乘短缺量再加 m，则自第 T + n 步起，一个只在受支持时才活跃的形成，凡要求某成员达 m 或以上之处，都不再活跃。 | `Flow.family_deficit_while_met_ends`、`family_deficit_while_met_below`（`Continuation`）；它的第一个情形是十月的形式，每步都有超额、短缺为一 | `family_excess_ends`，并经由它：由部分构成的整体、一个群、整体之内的一个谱系、局部设定点的持有者（按 [11 月 23 日的连接笔记](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/connections-across-the-parts-2026-11-23/NOTE.md)共九个模块）；每步都有赤字（`UnifiedDrawdown` 的 `Flow.family_deficit_ends_within`）；只在门槛满足时才需要的赤字，单一条件（`SelectionHorizon.deficit_while_met_ends`）；一份耗尽证书（drained-by；每个在场的给予者都在门槛处要求该条件，且在截止时刻之前、条件达到门槛的每一步，所指一类的提取都超出全部给予至少一个正的损失），在一个平衡、只有活动者给予、活动需要支持的流上，使条件自其截止时刻起低于门槛（`WhatLasts.DrawGate.DrainedBy.below`） |
| 有界的选择在哪里失明 | **经一个摘要读取者，无法分开摘要所合并者**，分两半，尚无证明把它们连起来。*判断：* 经摘要的判断，在摘要合并之处读数相同；在可判定的纤维上是完全的：从摘要到答案（答案可为任意类型、可只在载体的一部分上）的解码器存在，当且仅当摘要相同的状态答案相同。*反驳：* 在一个关系下相同、一个有某性质一个没有的两个状态，驳倒在该关系之下封闭的任何证书同时既可靠又完备。两半都是必要性的陈述，这或许正是二者看来能连起来的原因。 | 判断：`Kernel.Modal.merged_reads_alike`、`judge_alike_on`；完全形式 `exactSummary_iff_fibers`（`fiberDecode_exact_iff` 加 `merged_reads_alike`）；反驳：`Kernel.Modal.agree_refutes_closed_cert`；对一条步律，分开证明的有 `Mechanism.carries_law_iff`、`Learning.goAlike_iff_lumped`、`ProjectedLaws.reduced_law_exists_iff`；在文法上，归并 `«像定后当且仅当同行»` | 判断的必要形式：`Readout`、`Courses`、`PartialReadout`、`MoveFormation`、`Laws`、`Learnable`、`Parting`、`RuleHandoff`；完全形式：`Granularity`、`IdentificationRuns`、`Presentations`；解码器：`Learning`、`Regrouping`（打印还找到另外十五个到达判断一半的模块，列在研究文件夹中）；反驳：看不见不耦合进来者的选择（`Web.not_tracks_of_alike_couplings`），被读数分开的停止规则（`Measure.split_stop`）；步律形式：无法授权自己所读者的自我认可（`Soundness.capture_selfEndorsement_cannot_authorize`，经 `goAlike_iff_lumped`） |
| 有界的选择在哪里失明 | **在差异所及之外，两条历程保持相关。** 两次运行在某一视界之前保持相关，只要每一对步都保持该关系，且在两次运行迄今相关之处其动作也相关；在流上，水平在一组可随时间缩小的条件上保持相关，对任何“加上相同数量仍保持”的关系皆然。 | `related_until`、`Flow.levels_related_until`（`LevelsRelated`） | 在一个对耦合封闭的区域中相同（`Flow.alike_within_closed`），在截止时刻之前、在源头已扩散到的范围之外相同（`TimedResponse.levels_alike_before`），在一个条件的下游之外相同（`apart_only_downstream`），以及保持一个固定差额（`held_while`） |
| 自我强化的竞赛为何锁定 | **锁定会保持。** 对于一个在被偏好的规则下不降低份额的选择、一个对份额单调的读法、以及向上封闭的偏好，锁定区域（施行中的规则被偏好，且不高于对当前份额的读数）在每一次转换下都封闭，无论读或不读；所以一旦锁定，运行在此后每一步都保持锁定。 | 封闭：`RuleCapture.turn_locked`；沿运行保持：`locked_stays`、`locked_not_below`，它们是步调运行上的*沿所及而存续*（`PaceCore` 中的 `Pace.stays_turned`，经 `Invariant.reach`） | 在计数上，其他者的份额低于每个界，当且仅当起点所读的规则严格偏好（`SelectionHorizon.locked_threshold_exceeds_iff`）；被锁定的储备耗尽（`LockedReserve.course_drains`） |
| 一条定律不能裁定什么 | **防火墙。** 一个不随参数变化、并在某处成立的陈述，不蕴涵关于该参数、而该参数某个取值使之不成立的任何目标。 | `Kernel.Modal.Closed.not_entails`、`ParamIndep.not_entails` | 核心包中每一个名为 `*not_entails` 的定理都到达它，其中包括诸构造性包的防火墙行 |
| 一族不能就其自身说什么 | **对角化。** 对于一个移动每个值的映射，一个两位之族的对角线经该映射平移后，不为该族的任何成员所说出。 | `Kernel.Diagonal.gap_unsaid` | `Becoming.Diagonal` 的展开，并经由它，一族就其自身所作的诸主张 |
| 比较历程 | **扩大。** 扩大（一条历程容纳另一条所容纳的并且多出）是非自反、单向且传递的；在延续条件下它就是保有并增添；在一个有限列表上，它恰好是每一个给每个所列之物大于零权重的加法计权都排得更高者。 | 在文法上 `«广不可逆»`、`«广之传递»`；`Weighting.widens_iff_every_positive` | 意义、地图诸区域与方法诸校准中的排序；表格检验中发现的、没有自己一行而反复出现的结果诸次序，是它的邻居，尚未表明是它的案例 |
| 有限重现 | **鸽笼。** 一个序列的前 n + 1 个值落在长度为 n 的列表中，则在其中重复；一列互不相同之物一一对应地匹配进另一列，则不比后者长。它的回路形式：对一个列表上的任何关系，每个成员在列表中都有前驱，当且仅当每个成员都从列表内的一个回路可及。在时间中读：若在一段时程中，自其第 w 步起的每一步，每个已列成员都在之前的 w 步之一有一个已列前驱，则在这段时程中至少第 length · w 步的任一步 t，每个已列成员都是一个回路的终点，或可从这样一个回路的终点到达；该回路在较晚的一步回到某个已列成员，开始于 t 之前至多 length · w 步，并结束于 t 或之前。把成员分组到一个覆盖它们的列表上，前提得以保持，所以对各组同样成立，以组数代替成员数。 | `Prelude.revisits_within`、`length_le_of_matched`；它们的整数与函数情形 `Kernel.FiniteCounting.nat_pigeonhole_bounded`、`no_injective_into_shorter_list`；回路形式 `FiniteCycles.hasPredecessors_iff_reached_from_cycle`；在时间中读，`FiniteCycles.returns_in_time`（由 `revisits_within` 构成，不用可判定的相等）；沿一种分组，`PredecessorsWithin.regroup`；无重复地列出的组不多于成员（`groups_length_le`，是对 `length_le_of_matched` 的调用） | 有限运行的重现、存量之内的构形、计数的码、辨识的界；阶段永不重复之历程的读数：一个读法，若其沿历程的值都在一个列表之中，则在长度为该列表长度加一的每个窗口内，都把两个不同的阶段读成相同（`Law.blind_from_every_step`）；在一条永不回返的历程上，读入一个已列空间的任何有限一族读法，都把某两个不同的阶段同时读成相同（`Law.family_blind_on_open_course`）；经由回路形式，回返的行为（`Flow.exists_reachReturns`）与持续的供给回路（`WhatLasts.lasting_composition_plural_loop`）；在时间中，其案例目前都在生命区域：一个在供给之下封闭的列表，若其成员在时程的每一步都消耗一个所要求的、在那里平衡、且在任何 w 步中下降少于 w 的条件，则在每 length · w 步之内闭合供给回路（`WhatLasts.lasting_composition_loops_in_time`）；分组为整体时，仅凭成员的前提就有整体的回路（`wholes_loops_in_time`）；不用平衡、提取或容量：一个在供给之下封闭的列表，若其成员始终要求各自的条件、且每个成员在每 w 步之内都被给予，则其前驱都在 w 步之内（`predecessorsWithin_of_fed`），所以在每个窗口长度上，要么某个成员在 w 步中未被供给，要么时间中的回路闭合，这一点在有限多个成员、窗口、步与给予者上判定（`unfed_or_renewed`）；在每个成员的条件都平衡、且每一步都被提取之处，对任一水平 M，要么这样的回路在每 length · (M + 1) 步之内闭合，要么某个成员的条件在 t 之前的 length · (M + 1) 步中连续 M + 1 步未被给予，并在其间下降至少 M + 1（`renew_or_store`） |

按陈述读来是案例、但经证明项并不到达该定律的，此处不列；研究文件夹列出了它们（其中包括：只在其归并块持有一个已读点之处才超出记录而固定的拟合 `FreeMass.errs_only_where_free`；以及在自己的对角线上每一步都错的确定性预测者 `VotedElimination.two_constant_wall`）。

两行旁边各有证人，表明其陈述所不能给出者：不能去掉的前提或界、需要成员分开的提升、互不排斥的两边；以及一个构造。*透支*：在每个在场的给予者都在门槛处要求该条件之处，一个窗口，若在条件达到门槛的每一步，某一类的提取都超出全部给予至少一个正的损失，只要长到这样的损失足以把水平带到门槛之下，就构成该类在该损失下的一份耗尽证书（`DrawGate.drainedBy_of_drawn_down`，证书的构造，本身不经证明项到达本定律）。门控不能去掉：一个平衡的流，只有活动者给予、活动需要支持，其中有一个不要求该条件却给予它的更新者；它在一步的窗口上满足 `DrawGate.drainedBy_of_drawn_down` 除门控（给予者须在门槛处要求该条件）之外的每个前提，也满足 `DrainedBy.below` 除证书之外的每个前提，却在每个偶数步都回到门槛（`WhatLasts.renewed_without_gating`）。*时间中的鸽笼*：在一个容量之下（w = cap + 1），交换一次的两个形成在比 length · w 少一步的时程中满足各前提，却没有时间中的回路（`WhatLasts.exchange_once_without_loop_in_time`）；任意大小、补充轮转的 k 个整体也是如此（`rotation_wholes_without_loop_in_time`）。在没有两个成员共属一个整体之处，整体的回路提升为成员的回路（`WholeLoopInTime.lift`）；在成员被合并之处则未必（`exchange_once_whole_loop`：两个成员合为一个整体时，整体在时间中有回路，而没有成员的回路）。`unfed_or_renewed` 的每一边都可在另一边不成立时成立（`fed_and_renewing`、`unfed_without_renewing`）；尚未证明二者互斥。

`AGENTS.md` 中那句话有两个分句，尚无清单这样强度的定律：

- **转向何时来得太迟。** `DeadlineCore.NoReturnAt.recoverable_iff`（在 n 处可恢复，当且仅当 n 在无可挽回之点之前）在三个模块中有案例，另有几个模块各自论证同一个分界。按检验，它目前是一条区域性定律。
- **开放系统怎样跨尺度组合。** 存续核跨尺度的传递（`lax_kernel_of_certificate`）经证明项是*沿所及而存续*的一个案例，每一种组合形状都调用它：纵向经链定律，横向经开放组件的封闭，嵌套经隐藏（§2.3）。它自己的部分，即被吸收的余裕（α Δ + ε ≤ Δ），是 `lax_kernel_of_certificate` 的一个前提，在每一种形状中都由 `Viability.OrderedScale.iterMap_le_of_absorb` 消去；对乘积与封装而言，由各部分的增益给出组合体增益的界，在树所计算的内层偏移条件之下，对它们组成的任意有限树是同一个归纳（`SealTree.gain_le`）。

### 1.3 候选

候选是 11 月 29–30 日诸行提出的、或在某个内核文件中陈述的定律，其跨区域的案例在主线上尚未经证明项表明。逐一点名，使之成为一项决定，而不是遗漏。

| 候选 | 怎样才成为数学核的定律 |
|---|---|
| **耗散性在中性网络上汇合**：一个由耗散部分组成、连接中性的网络，本身是一个耗散部分（`Kernel.DissipativeOpen.Network.pooled_le`、`neutral_of_links`） | 已在核心包通过 `Flow.BalancesOn.over` 与 `Flow.Balances.over` 提升（`S1-TRAIN` 上跨越 `7` 个区域、`87` 个模块、`828` 条依赖），与 `coupledPair_le`、`Amounts.network_sublevel_closed` 及操作层五条 Willems 定理汇合（§2.2） |
| **历程上的权重：独立抽取相乘，大多数历程显出其权重**（`ConditionalWeights.mass_meetsEach`、`whole_courses`、`mass_product`；`Typicality.typical`、`concentrated`） | 已合入主线并跨区域成案（`Typicality.concentrated` 跨越 `4` 个区域、`9` 个模块；`Typicality.typical` 跨越 `3` 个区域、`7` 个模块） |
| **有限的记录能驳倒或证实，却永不认证在每个尾部上成立者** | 已作为防火墙 1 提升入核心包（`Becoming.FinitePrefixFirewall`，统一 `PremiseRecognition`、`Parting`、`Learning` 与 `Renewable` 至 `Kernel.Modal`） |
| **带有终结框架的自指**（Löb 定理，与对角化并列） | 已合入 `Becoming.LobFrame` / `Becoming.LobDerivability`，并在文法、可证性与相互读取的主体间成案 |
| **局部读法粘合成一个全局读法，当且仅当没有任何一组约束加起来构成矛盾**（`Contextual.glues_iff_agree` 与 `Gluing` 的奇偶定律） | 已于主线 `Becoming.LinearGluing` / `Becoming.FieldElimination` 推广至任意交换群与离散域（并在其下导出奇偶定律），以及冲突图 `k` 着色形式 |
| **沿运行保持的对称** | 其案例重述已合入的定律，且比它们更长：一次识认 |
| **反排序定律**（`Kernel.Enriched.total_refutes_crossed_relations`、`total_safe_iff_nested`）、**`VSimulation`**、**`gfp_step_viability_iff_cert`** | 已陈述，在另一区域中没有案例：反排序定律只在一个包中被调用（`ScaleIrreducibility` 的两处重述），RA 行的探查者在别处没有找到真正的实例；`VSimulation` 与 `gfp_step_viability_iff_cert` 没有调用者；一个在草稿中编译、尚未合入的检查表明：文法的常 `«有常»` 是忽略半径时的 `VSimulation`（单纯的自模拟）的一个情形，它不省去任何证明（研究文件夹中的适配检查） |

上述定律都在其证明所在之处点名。没有任何一条被移入 `Becoming.Kernel.*`：把 `Prelude` 或 `Continuation` 中的定理改名移进内核文件只是搬迁，既不缩短证明，也不连接两个结果。

11 月 29–30 日诸行各用自己的话所作的回答，以及它们带来的、尚在未合入主线的载荷分支上的案例，见[研究文件夹](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/kernel-page-2026-11-30/README.md)（英文）。

---

<a id="1-最小双核架构"></a>

## 2. 诸定律在哪里证明

<a id="11-core-kernel-i--十原子-0-公理关系与组合基底becomingkernel"></a>

### 2.1 关系与组合的结构定理

以下十项基本构造分布在 `Becoming.Kernel.*`（Core Kernel I）的五个锚点文件中。它们所在的闭合层共 16 个模块，只用 Lean 自带的基础库 `Init` 和仓库内的定义。读者因此可以独立于 Mathlib 检查这些关系规律。公理依赖另行核验，各项证明的公理清单均为空。五个文件除相互引用外，还用到 `Becoming.Prelude`、`Becoming.CoreHelpers`、`Becoming.GrammarLaws` 和 `GenerativeCore`。

内核文件中哪些定理被 `Becoming/Kernel/` 之外的证明直接调用，由研究文件夹的 `kernel_table.py` 从证明调用打印计数（§1）；这个数字随每次合入而变，本页不手写。这些调用涉及：闭包与分解定理（第 1–2 项）、参数独立性（第 3 项）、不动点（第 4 项：`gfp_step_viability` 与 `gfp_fixed` 给出 `Viability.kernel_iff_gfp` 与 `kernel_step_iff`，`gfp_guardBoxOp_iff_within_closure` 给出 `held_iff_iter`）、轨迹定理与网络定理（第 5 项：`Stock.trace_balance` 与 `trace_falls` 是 `DiscreteDissipative.trace_paired_le` 的特例）、非扩张映射、`iterMap` 与 `ScaleTube`（第 6 项）、秩的稳定（第 8 项）、对角化（第 9 项：`Becoming.Diagonal` 的展开就是内核的展开），以及存量、鸽笼与 `(2, 3)` 冲突引理（第 10 项）。在核心包里，内核之外没有任何证明调用 `BoundaryCone`、`VSimulation`、交叉语境诸定理（第 7 项）、互素相位引理、`Network.pooled_le` 或双组件诸定理。其他包的情况按源码读出：`ScaleIrreducibility` 调用交叉语境诸定理，§2.2 的 Willems 定理中有五条是对 `Network.pooled_le` 与上述组件定理的调用；第 4 节的信念博弈不动点建立在 Mathlib 的 `OrderHom.gfp` 上，并与内核的 `Gfp` 等同（`mem_winningBelief_iff_gfp`）；该包的回执在 Mathlib 的三条标准公理下核验了这一连接。

1. **关系模态方框、对偶菱形与闭包（`Modal.lean`）：**
   $$\mathrm{Box}_R(P)(x) :\equiv \forall y,\; R(x, y) \to P(y), \qquad \mathrm{Diamond}_R(P)(x) :\equiv \exists y,\; R(x, y) \wedge P(y), \qquad \mathrm{Closed}_R(P) :\equiv \forall x,\; P(x) \to \mathrm{Box}_R(P)(x).$$
   统一单步过程不变性（`closed_iff_process_invariant`）、后不动点闭包（`closed_iff_postFixed`）、关系单调性（`box_mono`、`diamond_mono`、`box_antitone_rel`、`diamond_mono_rel`、`closed_antitone_rel`）及方框/菱形对偶（`box_not_diamond_not`）。
2. **不可分辨总线与语境摘要分解（`Modal.lean`）：** 类型化映射 `AdmissibleMap`、闭证书精确等价（`factorizing_cert_iff_closed`）、分裂反驳（`agree_refutes_closed_cert`、`respecting_reads_alike`、`closed_not_entails_of_respecting`）、严格拓宽分离（`widening_refines_separates`）以及 `0` 公理语境摘要分解（`exactSummary_iff_fibers`、`exactSummary_iff_closed_fibers`）。
3. **参数独立性防火墙（`Modal.lean`）：** 将 `ParamIndep law`（`∀ d v v', law d v → law d v'`）等同于同动力学对上的模态闭包（`paramIndep_iff_closed`），推出 `Closed.not_entails`、`ParamIndep.cannot_entail`、`ParamIndep.cannot_entail_dep`、紧全局充要刻画（`entails_iff_universal`、`entails_iff_universal_at_dep`）及辅助前提无关性（`not_strictly_weaker`）。
4. **非直谓 Knaster–Tarski 最大与最小不动点 `Gfp` / `Lfp`（`Modal.lean`）：** `Gfp F x := ∃ K, PostFixed F K ∧ K x`、对偶 `Lfp F x := ∀ K, PreFixed F K → K x`、`gfp_fixed` / `lfp_fixed`（对任意单调算子 `F`）、方框/菱形不动点对偶（`lfp_box_not_gfp_diamond`、`lfp_force_not_gfp_avoid`）及单步存续特化 `gfp_step_viability`：
   $$\mathrm{Gfp}(\mathrm{guardBoxOp}(\mathrm{procStepRel}\;P, \mathrm{guard}))(s) \iff \forall t,\; (\exists \mathit{as},\; \mathrm{Trace}\;P\;s\;\mathit{as}\;t) \to \mathrm{guard}(t).$$
   > *量词精确注记：* `Modal.Gfp (guardBoxOp ...)` 刻画一切有限可达迹上的全称安全性，因而空真地包含**满足守卫的死锁态**（无出边的 `guard` 状态）。无死锁进展性由第 4 节 `PartialObs.AdmissibleAct` 另行强制。
5. **预序加法耗散与环路耦合（`DissipativeOpen.lean`）：** 在具备右消去律 `RightCancellative M` 的 `OrderedScale V`（预序含单位单调加法标度，无需减法、负数或结合律）上，Eckmann–Hilton 定理刻画四项互换（`interchange_iff_comm_assoc`）；定义关系耗散组件 `DiscreteDissipative`（`storage x' + supply u (out x u) ≤ storage x + draw u (out x u)`）。在成对中性（`draw ≤ supply`）下证得子水平闭集（`neutral_pair_invariant`）、永恒 `Gfp` 证书（`neutral_pair_gfp_viability`）、区间平衡（`nat_stretch_balance` 及载体多态 `stretch_paired_le`），以及任意互换标度上的环路耦合不变性（`coupledScalePair`、`weightedCoupledScalePair`、`cyclic_scale_pair_dissipative_invariant`）与 `Nat` 值二组件耦合（`coupledPair`、`weightedCoupledPair`、`cyclic_pair_dissipative_invariant` 与非空真证人 `cyclic_pair_nonvacuous_witness`）。
6. **`V`-富化拟度量、DPI、`BoundaryCone` 与 `VSimulation`（`Enriched.lean`）：** 有向拟度量 `QuasiDist M S`、非扩张 `IsScaleDPI`（`dpi_scale_id`、`dpi_scale_comp`、`dpi_scale_iter`）、认证 `Modal.Gfp` 的关系边界锥 `BoundaryCone` 与确定性管道 `ScaleTube`，以及具备范畴律（`refl`、`compOfDom`、`compSameGain`、`compAdd`）、多步迹模拟 `trace_sim` 与吸收半径迁移 `absorbing_radius_transfer` 的松弛模拟 `VSimulation`。
7. **交叉语境反排序母定理（`Enriched.lean`）：** 四行母定理 `total_refutes_crossed_relations`（任何全关系均不能跨一对交叉语境一致保活）、精确嵌套刻画 `total_safe_iff_nested`、单调标量坍缩 `monotone_scalar_collapse` 与克隆支配 `monotone_aggregator_clone_dominates`。
8. **有界秩链稳定化（`Enriched.lean`）：** 余裕归纳稳定化 `monotone_chain_stabilizes_within`、`BoundedRankChain.stabilizes_within_slack`、`BoundedRankChain.stabilizes`、`BoundedRankChain.stabilizes_pred`（`1 ≤ rank 0`）、严格上升长度上界 `strict_ascent_length_le` 与降链对偶 `antitone_chain_stabilizes`。
   > *量词精确注记：* `BoundedRankChain.stabilizes_within_slack` 仅保证在 `N - rank 0` 步内出现**至少一次相邻相等** `∃ k ≤ N - rank 0, rank k = rank (k + 1)`（当 `1 ≤ rank 0` 时 `≤ N - 1`）；若无额外的持久性／闭包假设，并不蕴涵对一切 `m ≥ k` 恒定不变。
9. **Lawvere 笛卡尔对角化与开放展开（`Diagonal.lean`）：** `Says`、`gap`、`Moves`、`gap_unsaid`、`fixed_of_complete`、`claims_incomplete`、`complete_iff_alike`（需显式见证 `a₀ : A`、`b₀ : B` 与 `[DecidableEq B]`）以及永不闭合的展开序列 `Unfolds`（`Unfolds.gap_new`、`Unfolds.gaps_differ`、`Unfolds.never_returns` 及构造性证人 `unfolding_unfolds`）。
10. **有限鸽笼与模相位排布算术（`FiniteCounting.lean`）：** 无可判定性假设的奇偶折半存量耗竭（`stock_unheld`、`indexed_stock_unheld`）、`card_lower_bound_of_pairwise_sep`、`nat_pigeonhole_bounded`、`0` 公理有限满射（`surjective_of_inj_on_lt`）、带燃料欧氏最大公因数与 Bézout 恒等式（`euclidGcd`、`bezout_euclidGcd`、`BezoutCoprime`、`dvd_of_bezoutCoprime_mul`）、一般互素相位命中定理（`coprime_phase_hit`）、风车 `(2, 3, M)` 冲突障碍（`no_two_three_collision`）及任意窗内模碰撞（`coprime_phase_hits_overlap_from`、`no_disjoint_periodic_two_three`）。

<a id="12-core-kernel-ii--操作基范空间与统一周期表operationalspace"></a>

### 2.2 态、测量与信道的操作数学

`OperationalSpace`（Core Kernel II）为态、测量与信道提供共同的数学描述。它从结构层导入 `Becoming.Frame` 与 `Becoming.Viability`；`WillemsDissipative` 在本项目内只导入这两个模块。`Base` 为陈述防火墙还导入 `Becoming.Significance`，`DonskerVaradhan` 导入 `GenerativeViability.Core`，`ClassicalL2` 导入 `ObservationalFidelity` 与 `Becoming.HandoffOptionEntry`（用于把选择权价值损失与基范数精确接合），`QuantumL3` 导入 `QuantumOperatorLayer`。其他包用到它的 Donsker–Varadhan 模块、Willems 网络与收缩管；基范几何与四项经典性谓词，目前只在 `OperationalSpace` 和 `UniversalKernel` 内部使用。导入检查保证 `OperationalSpace.Base` 和 `OperationalSpace.Classicality` 独立于 `QuantumOperatorLayer` 与 `UniversalKernel`。

- **内蕴基范数与五行通用 DPI（`Base.lean`）：** `BaseNormSpace V` 将凸生成正锥 `Pos` 与正锥非负线性单位泛函 `unit : V →ₗ[ℝ] ℝ` 配对，定义
  $$\|x\|_{\mathrm{base}} := \inf\{\,\mathrm{unit}(p) + \mathrm{unit}(q) \mid p, q \in \mathrm{Pos},\; x = p - q\,\}, \qquad d_{\mathrm{base}}(x, y) := \tfrac{1}{2}\|x - y\|_{\mathrm{base}},$$
  直接嵌入 `0` 公理 `Becoming.Viability.QuasiDist`。任一保正保单位线性映射 `Φ : OperationalChannel B₁ B₂` 均在五行内满足 `baseNorm (Φ.map x) ≤ baseNorm x`（`OperationalChannel.baseNorm_dpi`）与 `baseDist (Φ ρ) (Φ σ) ≤ baseDist ρ σ`（`baseDist_dpi`），无需谱分解或 Cholesky 绕道即直接推出 `L2` 马尔可夫核全变差 DPI（`l2_kernel_tv_dpi_via_baseNorm`）与 `L3` CPTP 迹距离 DPI（`l3_kraus_traceDist_dpi_via_baseNorm`）。与同一参考态的凸混合（`0 ≤ lam ≤ 1`）按 `(1 - lam)` 压缩 `baseDist`（`baseDist_mixState_le`）。基范数分离性（`baseNorm x = 0 → x = 0`）严格强于正锥严格正性：`strict_pos_not_implies_separated` 在 `ℝ × ℝ` 上构造反例 `nonSeparatedCounterexample`，其 `unit` 在 `Pos \ {0}` 上严格为正却满足 `baseNorm (1, 0) = 0`。
- **单参数 `θ ∈ (0, ∞)` Donsker–Varadhan 变分对偶与 `θ → +∞` 极限（`DonskerVaradhan.lean`）：** 在有限支集 `S : Finset U`、满支集先验 `IsFullSupportPrior S π`、实值损失 `ℓ : U → ℝ` 与有限 `θ > 0` 上，令 $\Lambda_\theta(\ell) := \frac{1}{\theta}\log\sum_{u \in S} \pi(u) e^{\theta \ell(u)}$ 且 $\mathrm{DV}_\theta(q) := \sum_{u \in S} q(u)\ell(u) - \frac{1}{\theta} D_{\mathrm{KL}}(q \mathbin{\|} \pi)$。对整个单纯形 `IsSimplexDist S q`（明确包含边界零权重 `q u = 0`），`dv_gap_eq_kl` 证得精确恒等式与夹逼界（下界假设存在取最大点 `u* ∈ S`）：
  $$\Lambda_\theta(\ell) - \mathrm{DV}_\theta(q) = \tfrac{1}{\theta} D_{\mathrm{KL}}(q \mathbin{\|} \pi_\theta), \qquad \max_{u \in S}\ell(u) + \frac{\log \pi(u^*)}{\theta} \le \Lambda_\theta(\ell) \le \max_{u \in S}\ell(u).$$
  单调插值（`riskSensitiveValue_mono_theta`、在 `S` 上偏离 `tiltedLaw` 呈严格缺口 `dvObjective_eq_riskSensitiveValue_iff`、具体严格分离证人 `interpolation_strict_witness`）统一三个端点：
  - `θ → 0⁺`：先验期望 `∑ u ∈ S, π u * ℓ u`（`tendsto_riskSensitiveValue_zero_right`）；
  - `θ = 1`：在正似然与 `ℓ = log lik` 下，经 `-dvObjective` 精确还原贝叶斯变分自由能、经 `-riskSensitiveValue` 精确还原惊奇度（`dv_at_one_recovers_freeEnergy`）；
  - `θ → +∞`：精确收敛至最坏情形上确界 `S.sup' hNe ℓ`（`tendsto_riskSensitiveValue_atTop`），并在非空有限动作列表、非空纤维、有限自然数消耗与接口代价下精确还原 `L1` 极小极大负荷 `GenerativeViability.totalBurden`（`dv_atTop_min_act_recovers_totalBurden`）。
  - **Legendre–Fenchel 变分对偶（`ProbabilityCore/DonskerVaradhan.lean`）：** 对满支集分布 `π, q`，证得 $D_{\mathrm{KL}}(q \mathbin{\|} \pi) = \sup_\ell \bigl(\mathbb{E}_q[\ell] - \log \mathbb{E}_\pi[e^\ell]\bigr)$（`dv_legendre_le`、`klDiv_legendre_isLUB`、`klDiv_legendre_sSup`），并在 $\ell^*(u) = \log(q(u)/\pi(u))$ 处精确达到等号（`dv_legendre_attained`）。
- **Willems 耗散环路网络、`n` 节点 M-矩阵小增益与指数衰减（`WillemsDissipative.lean`）：** 关系耗散组件 `RelDissipative`（`storage x' - storage x ≤ supplyRate u (out x u)`）可经 `CyclicNetwork.toRelDissipative` 在有限反馈网络上组合。以实数作为内核有序标度（`realScale`），组件即内核组件，网络即内核网络，其中五条定理是对内核定理的调用：三条单组件定理分别调用 `DiscreteDissipative.storage_step_le`、`neutral_pair_invariant` 与 `DiscreteDissipative.storage_trace_le`，网络的加权单步不等式调用 `Network.pooled_le`，网络的单步定理则是单组件定理用于合成后的网络。取非负组件权重。若所有接线允许的状态与输入的加权总供给均 ≤ 0，每个允许步就保持加权储能上界。若初态属于某个子水平集，且该集包含于守卫范围，`sublevel_certifies_kernel` 保证所有有限步可达状态（含初态）满足守卫。给定始于该初态的无穷轨线，`run_stays_viable` 将此结论用于每一时刻。对二组件二次交叉反馈（`0 ≤ γ₁, γ₂`，`supplyRate ≤ γᵢ² u² - y²`），严格正权重 $\lambda_2(\gamma_1, \gamma_2) := (1 + \gamma_1^2)/(1 + \gamma_2^2)$（其分母在 $\gamma_2 = 0$ 处仍严格为正）给出精确代数消去恒等式
  $$(\gamma_1^2 y_2^2 - y_1^2) + \lambda_2(\gamma_1, \gamma_2)(\gamma_2^2 y_1^2 - y_2^2) = -\frac{1 - (\gamma_1\gamma_2)^2}{1 + \gamma_2^2}(y_1^2 + y_2^2),$$
  在 `γ₁ * γ₂ ≤ 1` 时认证永恒 `Viability.Kernel`（`quadratic_small_gain_certifies_kernel`）；并配对具体 `gainComp` 环路在**任意** `γ₁, γ₂ > 0, γ₁ * γ₂ > 1`、非零初态与正储能权重下的参数化逃逸证人（`small_gain_gt_one_escapes_parametric`，具体 `(2, 1)` 证人 `small_gain_gt_one_escapes`）与离散 `Nat` 储备桥（`reserve_headroom_is_willems`，在 `draw ≤ res + renewal` 下 `V(res) = -(res : ℝ)`）。对一般有限 `n` 节点网络，证得 M-矩阵小增益定理（`nNode_mMatrix_supply_le`、`nNodeSmallGainNetwork`、`nNode_small_gain_certifies_kernel`，在 $v \ge 0$ 且 $\sum_i v_i G_{ij} \le v_j$ 下）；在线性耗散（`supplyRate ≤ -γ * storage`，`γ ≤ 1`）下证得沿轨线的指数衰减 `(1 - γ)^n * storage (r.state 0)`（`RelDissipative.storage_exp_decay_run`、`CyclicNetwork.totalStorage_exp_decay_run`）。
- **经典性、姊妹模型与精确还原（`Classicality.lean`、`PureMarginalFactorization.lean`、`Models/{ClassicalL2,QuantumL3}.lean`）：** 在基底无关定理（基范数 DPI、`ContractiveTube`、Willems 环路网络与小增益、通用 Helstrom 界 `abs_effect_diff_le_baseDist`、通用信息—扰动联系 `incompatible_implies_instrument_disturbs`、第 5 节所述的防火墙 2）之外，四项无矩阵 **Tier +1** 谓词用来比较有限分布与指定的量子态、效应和仪器。`l3_commutative_recovers_l2` 将 `L2` 等距嵌入对角密度态（这是单向嵌入，分布之间的总变差距离等于对应密度态之间的迹距离）。沿给定基完全退相干，其像恰为嵌入的有限分布。两个输出态的迹距离等于两个输入态在该基下的测量分布之间的总变差距离（[`pinch_range` 与 `pinch_traceDist`](results/records/dephasing-image-and-effect-compatibility.md)）。

| Tier +1 谓词 | 模型 A：经典 `L2`（`ClassicalL2.lean`） | 模型 B：量子 `L3`（`QuantumL3.lean`） | 精确适用范围与边界说明 |
|---|---|---|---|
| **1. 效应与有限结果 POVM 联合相容性**（`JointEffectCompatible`、`JointPOVMCompatible`） | **普遍成立**：二元效应（`l2_all_effects_joint_compatible`）与任意有限结果 POVM（`l2_all_povms_joint_compatible`） | **在 Pauli `Z, X` 上破裂**（`l3_pauli_not_joint_effect_compatible`：联合表即四个半正定矩阵组成的表，`jointEffectCompatible_iff_psd_table`，而这样的表不存在，`pauli_xz_no_joint_povm`） | 无矩阵一般有限结果 `FinitePOVM` 与 `JointPOVMCompatible`（`binaryEffectCompatible_iff_jointPOVMCompatible`、`jointPOVMCompatible_of_nonDisturbing_instrument`） |
| **2. 非扰动仪器**（`InstrumentNonDisturbing`） | **对经典投影读出成立**（`l2_projective_instrument_nondisturbing`，即 `classicalReadoutInstrument obs`） | **在 `pauliZLudersInstrument` 上破裂**（`l3_pauliZ_instrument_disturbs`；`plusState` 的 `X` 效应由 `1` 降至 `1/2`） | 仅针对*投影读出*仪器，**不涵盖**任意改写状态的经典仪器 |
| **3. Bell–CHSH 局域性与量子 Tsirelson 上界**（`CHSHBounded`，`\|CHSH\| ≤ 2`；`tsirelson_chsh_bound`，`\|CHSH\| ≤ 2√2`） | **对一切态成立**（`l2_bipartite_chsh_bounded`，Dirac 乘积态凸组合） | **在 `QuantumSeparable` 上成立；全局破裂并紧受限于量子 Tsirelson 上界 `2√2`**（`l3_chsh_separable_vs_entangled`、`tsirelson_chsh_bound`、`tsirelson_chsh_tight`） | 对一切模型已证的上界是 `≤ 4`（`chsh_le_four`）；在 `QuantumOperatorLayer/BellBlindness.lean` 中，SOS 恒等式 `tsirelson_sos_identity` 对一切有限维密度态及对易/Kronecker 厄米对合可观测量证得普遍量子上界 `\|CHSH\| ≤ 2√2`（`tsirelson_commuting_bound`、`tsirelson_chsh_bound`），且由 `bellPhiPlus` 精确达到（`bell_chsh_eq_two_sqrt_two`、`tsirelson_chsh_tight`） |
| **4. 态广播性**（`StateBroadcastable`） | 对角复制可广播任意经典态 | 任意有限维混合态对的完整 Barnum 充要条件：两密度矩阵可共同广播当且仅当它们对易（`CommutingBroadcast.lean` 中 `quantum_broadcastable_iff_commute`） | 必要性 `commute_of_broadcastable` / `no_broadcasting_noncommuting` 排除任意不对易混合态对的广播；充分性在共同本征基中构造广播 Kraus 信道。 |
| **向下还原与局域暗耗** | 精确 `ℓ¹` 范数与 `tvDist`（`classical_baseNorm_eq_l1`、`classical_baseDist_eq_tvDist`） | 换位子暗耗盲区与子代数拓宽修复（`commutant_drain_blind_to_local`、`widening_subalgebra_heals_blindness`） | 对角嵌入 `diagEmbedChannel` 等距还原 `L2`（`l3_commutative_recovers_l2`：`baseNorm` 与 `traceDist = tvDist`） |

`UniversalKernel` 的四个矩阵层谓词由证明项与上表四项相接：对效应矩阵，`JointPOVMCompatiblePair` 即 `JointEffectCompatible`（`jointPOVMCompatiblePair_iff_jointEffectCompatible`）；`ProjectiveNonDisturbing` 给出 Lüders 仪器 `ludersInstrument` 的 `InstrumentNonDisturbing`（`instrumentNonDisturbing_of_projectiveNonDisturbing`）；`CHSHBounded` 给出 `UniversalBellLocality`，只有这一方向，因后者只固定一组设置（`universalBellLocality_of_chshBounded`，经 `chshBounded_involutions`）；`UniversalBroadcastable` 即对一切态的 `StateBroadcastable`（`stateBroadcastable_iff_universalBroadcastable`）。因此其 Pauli-`Z` 扰动、可分态 Bell 界与量子比特不可克隆（`l3_no_cloning_zeroQubit_plusState`，`no_cloning_of_product_dist_expansion` 的一例）都是上表各格的调用；其 Pauli 联合测量破裂仍立于 `pauli_xz_no_joint_povm`，第 1 行的格调用它。

<a id="13-跨尺度的组合"></a>

### 2.3 跨尺度的组合

仅依赖 `Init` 的核心中有四项结果，分别把 `Viability.Kernel` 从粗尺度带到细尺度、带过各部分的组合、带过升级。它们都由 `Becoming.Viability` 的证书推出。

- **从粗到细（`lax_kernel_of_certificate`）。** 设有从细过程到粗过程的松弛模拟 `LaxSim`（投影 `π`、严格递增的采样 `σ`、边界余裕 `(α, ε)`、采样间偏移余裕 `(β, η)`），粗过程有证书，半径 `Δ` 满足 `α Δ + ε ≤ Δ`，并且凡与某个满足粗守卫的粗状态相距不超过 `β Δ + η` 的细状态都满足细守卫。那么，只要起点处于第一个采样时段且其投影在证书集合内，由它可达的每个状态都满足细守卫。`LaxSim.comp` 把两个模拟合成一个，边界余裕为 `ε₂ + μ₂(Δ₁)`，前提是两者的时段相容、`π₂` 有单调模 `μ₂`，且 `α₁ Δ₁ + ε₁ ≤ Δ₁`。[记录（英文）](results/records/lax-multi-scale-viability.md)
- **共用基底的各部分（`composeContract`、`composeList_viable`）。** 接口契约可以组合：对外取用上限与静默预算相加，响应滞后取最大值。按这些和与最大值写出的余裕条件，对任意有限个组件给出闭环的存续核。[记录（英文）](results/records/open-interface-composition-and-replacement.md)
- **两个相互耦合的部分（`PolyComposition.coupled_closed_lax_kernel`）。** 给定基底以及两个取用它的组件各自的松弛模拟（采样步长有界）、耦合粗过程的证书、合成增益的小增益吸收条件 `α Δ + ε ≤ Δ`，以及底线余裕，即得耦合闭环系统的存续核。[记录（英文）](results/records/polynomial-dynamic-interfaces-and-coupled-laxity.md)
- **升级（`epochChain_viability_kernel`）。** 只要第一个时期有证书和余裕，无论经过多少次由闸门把关的升级，系统都守住第一个时期的底线和当前时期的守卫。升级可以更换状态空间、接口、传感器和包络；每道闸门要求新时期有证书、底线不降，并在当前储备下留有余裕；基底规律保持不变。[记录（英文）](results/records/open-ended-epoch-handoff.md)

另有两条定理推广了上述结果。沿一族细化、由任意多个收缩型松弛环节组成的链，其累积的边界余裕与偏移余裕可由各环节的数据写成闭式；只要有一个半径在最粗一层的增益下吸收这份累积余裕，并且守卫在累积偏移余裕之内仍然成立，第 0 层的证书就在任意深度给出存续核（`LaxSim.chain_eps`、`LaxSim.chain_eta`、`lax_kernel_of_chain_certificate`）。这一条件是充分而非必要的，所给余量也不声称可达。在一个有两个环节的模为 `d ↦ 2 d` 的加倍实例中，模的复合改变了累积余裕；若把每个复合模都当作恒等映射，所认证的余量会被一个可达状态越出，因此恒等映射在那里不是模（`WitnessChain.identity_not_modulus`）；该实例的证书给出 `206`，高于塔自身的存续核按同样读法给出的 `160`（`WitnessChain.fours_kernel`、`WitnessChain.fours_direct`）。[记录（英文）](results/records/lax-multi-scale-viability.md) 共用一个基底的两个开放松弛模拟，其乘积仍是开放松弛模拟（`OpenSubLaxSim.compose`）。因此，上面的两部分定理就是同一条开放组件封闭定理（`closed_lax_kernel`）作用于这个乘积；共用一个基底的 N 个部分，在由各部分模的和与最大值写成的同一个条件下封闭（`composeList_closed_lax_kernel`）。它的三部分实例只说明定理适用，并不说明定理必需。[记录（英文）](results/records/polynomial-dynamic-interfaces-and-coupled-laxity.md)

一个自带隐藏基底、经 `OpenComponent.hide` 封装的集群，仍是外层基底上的一个开放组件（`OpenSubLaxSim.hide`）。由乘积与封装组成的任意有限树，与任何外层组件组合后，只要满足一个吸收条件、一个外层偏移界，并且每次封装各有一个偏移界，就封闭为一个底线存续核（`SealTree.gain_le`、`sealTree_closed_lax_kernel`）；它在深度 2 的特例，在一个吸收条件和两个偏移界（外层与内层）之下，对外层与隐藏层一并封闭（`PolyComposition.hide_closed_lax_kernel`）。封装可以只按集群在隐藏位点上的取用向隐藏基底计费（`OpenSubLaxSim.hideWith`、`SealTree.sealWith`），`hide` 与 `SealTree.seal` 是按整个取用模计费的特例；外界也可以在隐藏位点上取用（`OpenSubLaxSim.hideEnv`）。在一个两单元的证人中，深度 2 的存续核使外层水平保持在 189 或以上、隐藏层水平保持在 174 或以上，把隐藏相位权重从 2 提高到 30 后，对每个 `Δ ≤ 17` 和任意 `ρ`，深度 2 的吸收条件都失效（`sealed_pair_lax_kernel`、`heavy_phase_absorb_fails`）；一个嵌套实例在每次封装只按被封装位点计费时，对每个 `n` 都在半径 20 让 `n + 1` 层单元的每一层保持在 `181` 及以上（`NestedCellsWitness.nest_lax_kernel`），而按整个取用模计费时，自 2 个单元起在半径 38 及以下处处失效（`whole_hidden_absorb_fails`）。

步长上界为 2 或更大时，从块起点度量的偏移使每个闭合的余量里都含有一个被完全取用的基底步（`StridedLaxComposition`）；沿块内路径度量时（`PathLaxSim`、`closed_path_lax_kernel_with`，取常值块起点路径时，`path_lax_kernel_of_certificate` 给出 `lax_kernel_of_certificate`，`closed_path_lax_kernel_with` 给出 `closed_lax_kernel_with`），一个耦合实例在步长 2 处闭合。它的模拟就是步长 1 的模拟按两步一块读出（`SubstrateLaxSim.coarsenPath`、`OpenSubLaxSim.coarsenPath`），每个部分把松弛放在偏移最大值之内时，它在半径 7 处认证 191，与步长 1 相同（`three_part_stride_two_lax_kernel`、`three_part_stride_one_seven`）；半径小于 7 时两个条件都不成立。宏观为确定且处处可行之步的单位步长模拟，按块读出后，恰在它自身闭合的半径处闭合（`LaxSim.coarsen_certifiesAt_iff`）。将单位步长的基底与开放组件按相同长度分块读出时，若闭合松弛量超过各自单位步长松弛量的差都至多为 1，则对任意漂移 `δ`，粗化后在半径 `Δ` 处吸收，当且仅当耦合输入取 `Δ + δ` 时单位步长的界成立（`coarsened_closing_absorb_iff_drift`）。对共用块长为 `n + 1` 的采样时刻表、且各自满足接口契约的非空组件列表，若每个组件的路径数据都以其粗化公式为上界，经漂移调整的单位步长界就推出步长上界为 `n + 1` 时的粗化吸收。反过来，若每个组件都有相应的下界，且闭合松弛量超过基底及每个成员各自单位步长松弛量的差都至多为 1，则在任意步长上界下都能从粗化后的吸收推出该单位步长界（`composeList_coarsened_closed_absorb_unit`、`composeList_coarsened_closing_absorb_iff`）。一个成员的松弛差达到 2 时，逐件粗化后可以吸收，而单位步长的界失效（`SlackGapWitness.parts_first_strict_at_gap_two`）。

一个固定步决定宏观转移，并保持一个不随时间变化的宏观时期谓词。若各组件和隐藏基底满足相应的固定步与封装前提，这些性质就随乘积与封装传递（`OpenSubLaxSim.HeldStep.compose`、`OpenSubLaxSim.HeldStep.hideEnv`、`OpenSubLaxSim.HeldStep.hideWith`）。在外层基底满足粗化前提时，对每个正块长，封装对在半径 11 处对漂移 0 至 8 均吸收，在漂移 9 时失效；其树界在半径 11 处对所有不小于 13 的外层半径均已失效（`SealedStrideWitness.sealed_pair_drift_closing`）。漂移为零时，无泄漏的嵌套实例在每一深度和每个正块长都于半径 20 处吸收（`NestedStrideWitness.nest_coarse_closing`）。

两个路径模拟可纵向组合，条件是：在每个上层块的起点，下层读数都能重启；中间层的时期相容；上层投影有单调模；下层边界在 `Δ₁` 处吸收；并且从下层路径点的投影到合成路径在相应细层时刻的点，其有向误差至多比上层路径误差大 `ρ`（`PathLaxSim.compTransport`，取常值路径且 `ρ = 0` 即得 `LaxSim.comp`）。给定宏观证书、吸收条件 `α Δ + ε ≤ Δ`，并且沿满足宏观守卫的状态所生成的块内路径有 `β Δ + η` 的细层守卫余量，则从各认证块起点在块内可达的状态构成细层证书（`PathLaxSim.blockSet_certificate`）。若起点属于首个细层时期，且其读数同时属于初始宏观时期和证书集合，就得到 `path_lax_kernel_of_certificate`。在单位步长下，这个集合就是所认证的集合本身（`unit_stride_certificate`），因此对单个实例而言，该定理给出的底线就是一个可由搜索直接找到的不变集的底线。对共用一份证书的一族成员，“必需”是一个可以不成立的命题（`LaxSim.FamilyNeeded`）：对单位步长、时期共同且有统一证书的非空族，若允许任意细层集合，则不成立（`unit_stride_not_needed`），但在步长 2 处一族成员可以需要它，而合并律可能耗尽（`SwitchedDrainWitness`）；只在块起点切换成员，就保住了一份带共同界的证书所保住的东西（`LaxSim.dwell_lax_kernel`；对共用一条宏观路径的路径模拟为 `PathLaxSim.dwell_lax_kernel`），而在那一族上，切换不系于块起点的最短停留对每一个停留长度都会失去守卫（`aligned_not_duration`）；一份合并菜单宏观过程的证书，保住每一个只在块起点子网格上切换的控制器（`LaxCausalAbs.aligned_kernel`）。[记录（英文）](results/records/polynomial-dynamic-interfaces-and-coupled-laxity.md) · [记录（英文）](results/records/lax-multi-scale-viability.md)

给定正块长，若处处有定义的确定性宏观步是固定步按块长的迭代，且块内路径是该固定步按偏移量的迭代，存在某个边界半径使路径闭合，当且仅当存在半径 `D`，使从起点出发的每条细层轨迹的读数在相应时刻距初始轨道不超过 `D`，且凡读数距该轨道上任一点不超过 `D` 的细层状态都满足守卫。这个判据与正块长无关（`iterCertifies_iff_tube`、`iterCertifies_stride_iff`）。对松弛闭合，每个严格递增的采样时刻表都有一个重启判据。宏观过程由关系给定时，闭合存在，当且仅当存在单调增益 `α、β`、松弛量 `ε、η` 与半径 `Δ`，对所有 `r` 有 `β r ≥ r` 且 `α Δ + ε ≤ Δ`，并且存在一个包含每个可达块起点读数、对重启封闭的族，而守卫在从初始读数可达的每个宏观状态周围 `β Δ + η` 以内成立（`laxCertifies_iff_blockRestartClosed`）。在单位步长下，关系型宏观过程在给定半径 `Δ` 处闭合，当且仅当守卫在从初始读数可达的每个宏观状态周围 `Δ` 以内成立，且存在满足 `γ Δ ≤ Δ` 的单调增益 `γ`，使每条从起点出发的细层轨迹的长度与终点读数所成的有序对，都属于增益为 `(γ, id)`、两项松弛量均为零的单位步长重启算子的最大不动点（`unitCertifiesAt_iff_restartGfp`）。若宏观步是处处有定义的确定函数，族的条件等价于沿重启轨道对整块和块内较短轨迹分别给出界，守卫余量则沿初始轨道取定（`laxCertifies_iff_blockCross`）。在单位步长下，闭合存在，当且仅当某个单调增益连同松弛量在 `Δ` 处吸收、一步交叉重启界成立，且守卫在初始轨道周围 `Δ` 以内成立。细层有终止状态时，此判据仍然成立（`unitCertifiesAt_iff_crossRestart`）。对 `SwitchedDrainWitness` 的成员 `true`，步长 2 对 `swapQ` 的二次迭代给出认证（`stride_needed_for_swap_step`）；凡宏观转移与 `swapQ` 一致的过程，都不能在单位步长下给出松弛闭合（`swap_unit_never_closes`）。在 `PhaseWitness` 中，步长 2 对 `stepR` 闭合；凡二次迭代把初始读数 40 送到 41 的单位步，都不能给出单位步长松弛闭合；常值底线步 39 则在单位步长下闭合（`PhaseWitness.root_unit_never_closes`、`PhaseWitness.stride_needed_for_macro`）。松弛闭合的存在性是否随步长单调变化，以及能否用无需递归选择后继的轨迹判据刻画分支宏观过程的闭合，仍是待解问题。在这个单位步长的分支实例中，半径为零时存在闭合，却不存在一组增益、松弛量与半径，使所有重启轨迹的界、边界吸收条件和可达集守卫余量同时成立（`BranchWitness.choice_needed`）。在三部分实例中，步长为 2、半径为 7 时，先闭合再粗化的系统满足吸收条件（`three_part_close_coarsen_seven`），而先逐件粗化再闭合在漂移 120 时不满足吸收条件（`uniform_drift_absorb_fails`）。在正漂移下，哪些附加前提能恢复等价性，仍待解决。

耦合开放组件催化扩展（`Becoming.CatalyticOpenComposition`）进一步将 `N` 部 `listOpenNetwork` 的催化块回归闭合成 `Viability.Kernel` / `Gfp` 与 `PathLaxSim`，并给出对称步幅 1 与步幅 2 的严格分离（`coupled_open_stride_two_strict_separation`）。无索引增长目录的 `Site`/`cap` 发现（`Becoming.OpenSiteCapDiscovery`）构造无穷存续细化链（`endogenous_open_catalog_viable_chain`），逃逸任意固定有限状态上界，并伴随针对固定有限探测目录的防火墙 1 与对角化壁。

---

<a id="2-最小双核模块速查表"></a>

## 3. 数学核模块速查表

| 模块 | 声明 / 定理 | 公理 | 核心定理与精确前提 | 紧边界壁／范围注记 |
|---|---:|---:|---|---|
| [`Becoming/Kernel/Modal.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean) | `69` / `52` | `0` | `agree_refutes_closed_cert`、`widening_refines_separates`、`exactSummary_iff_fibers`、`Closed.not_entails`、`ParamIndep.cannot_entail_dep`、`gfp_fixed`、`gfp_step_viability` | `Gfp` 刻画有限迹安全性，包含满足守卫的死锁态（不含活性） |
| [`Becoming/Kernel/DissipativeOpen.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/DissipativeOpen.lean) | `55` / `27` | `0` | `neutral_pair_invariant`、`neutral_pair_gfp_viability`、`nat_stretch_balance`、`cyclic_pair_dissipative_invariant`（`draw₁+draw₂ ≤ supply₁+supply₂`） | 需 `RightCancellative M`（在 `Nat` 上消去）；非空真证人 `cyclic_pair_nonvacuous_witness` |
| [`Becoming/Kernel/Enriched.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Enriched.lean) | `48` / `31` | `0` | `dpi_scale_comp`、`BoundaryCone.certifies_gfp`、`VSimulation.absorbing_radius_transfer`、`total_refutes_crossed_relations`、`monotone_scalar_collapse`、`BoundedRankChain.stabilizes_within_slack`、`antitone_chain_stabilizes` | `stabilizes_within_slack` 仅保证 `≤ N - rank 0` 步内出现一次相邻相等，无持久性前提时不保证永久恒定 |
| [`Becoming/Kernel/Diagonal.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Diagonal.lean) | `23` / `18` | `0` | `gap_unsaid`、`fixed_of_complete`、`claims_incomplete`、`complete_iff_alike`、`Unfolds.gaps_differ`、`Unfolds.never_returns`、`unfolding_unfolds` | 与有限计数严格解耦；`complete_iff_alike` 需 `[DecidableEq B]` |
| [`Becoming/Kernel/FiniteCounting.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/FiniteCounting.lean) | `18` / `17` | `0` | `stock_unheld`、`card_lower_bound_of_pairwise_sep`、`nat_pigeonhole_bounded`、`no_two_three_collision`、`coprime_phase_hits_overlap_from`、`no_disjoint_periodic_two_three` | `stock_unheld` 采用无可判定性奇偶折半；`(2, 3)` 周期在任意 `[T, T+6)` 窗内必碰撞 |
| [`OperationalSpace/Base.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean) | `66` / `38` | 标准 `3` | `OperationalChannel.baseNorm_dpi`、`baseDist_dpi`、`baseDist_mixState_le`、`ContractiveTube.certifies_kernel`、`metaethical_firewall_universal` | `strict_pos_not_implies_separated`（`ℝ × ℝ` 反例 `nonSeparatedCounterexample`）；保正保单位信道满足 DPI |
| [`OperationalSpace/Classicality.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Classicality.lean) | `50` / `31` | 标准 `3` | `abs_effect_diff_le_baseDist`、`jointEffectCompatible_of_nonDisturbing_binary`、`incompatible_implies_instrument_disturbs`、`chsh_le_two_of_separable`、`no_broadcasting_of_dist_expansion` | 全无矩阵；通用界 `chsh_le_four`；`no_broadcasting_of_dist_expansion` 需 `UniqueProductMarginal` |
| [`OperationalSpace/DonskerVaradhan.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/DonskerVaradhan.lean) | `38` / `32` | 标准 `3` | `dv_gap_eq_kl`、`donsker_varadhan_sSup`、`riskSensitiveValue_mono_theta`、`tendsto_riskSensitiveValue_zero_right`、`dv_at_one_recovers_freeEnergy`、`tendsto_riskSensitiveValue_atTop`、`dv_atTop_min_act_recovers_totalBurden` | 有限支集 `Finset U` 与 `IsFullSupportPrior S π`；`θ ∈ (0, ∞]`；偏离 `tiltedLaw` 呈严格缺口（`interpolation_strict_witness`） |
| [`OperationalSpace/WillemsDissipative.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/WillemsDissipative.lean) | `69` / `40` | 标准 `3` | `CyclicNetwork.sublevel_certifies_kernel`、`CyclicNetwork.toRelDissipative`、`quadratic_small_gain_certifies_kernel`（`γ₁*γ₂ ≤ 1`）、`reserve_headroom_is_willems` | `small_gain_gt_one_escapes_parametric` 对一切 `γ₁, γ₂ > 0, γ₁*γ₂ > 1` 逃逸任意有限正权子水平集 |
| [`OperationalSpace/PureMarginalFactorization.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/PureMarginalFactorization.lean) | `70` / `54` | 标准 `3` | `pure_both_marginals_eq_prod`, `l3_no_faithful_qubit_pair_broadcasting` | 交换权重所得的满秩态若经广播后保留两个边缘态，线性就迫使零态与加态也能同时广播。 |
| [`OperationalSpace/CommutingBroadcast.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/CommutingBroadcast.lean) | `66` / `58` | 标准 `3` | `commute_of_broadcastable`、`no_broadcasting_noncommuting`、`quantum_broadcastable_iff_commute`、`commuting_density_joint_basis`、`commuting_density_broadcastable` | 任意有限维 Barnum 充要条件：必要性经分块对角夹挤与不可克隆证出；充分性在共同正交本征基中构造广播器。 |
| [`OperationalSpace/Models/ClassicalL2.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Models/ClassicalL2.lean) | `40` / `23` | 标准 `3` | `classical_baseNorm_eq_l1`、`classical_isSeparated`、`l2_kernel_tv_dpi_via_baseNorm` 及全部四项 `l2_*` Tier +1 定理 | `l2_projective_instrument_nondisturbing` 专指经典投影读出 `classicalReadoutInstrument obs` |
| [`OperationalSpace/Models/QuantumL3.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Models/QuantumL3.lean) | `75` / `52` | 标准 `3` | `quantum_baseNorm_eq_traceNormSplit`、`quantum_isSeparated`、`l3_kraus_traceDist_dpi_via_baseNorm`、`jointEffectCompatible_iff_psd_table`、`ludersInstrument`、`chshBounded_involutions`、`l3_no_cloning_zeroQubit_plusState`、全部四项 `l3_*` Tier +1 破裂、`l3_commutative_recovers_l2` | 初等厄米 Riesz 对偶 `rieszHerm`；`bellPhiPlus` 达到 `2√2`；`diagEmbedChannel` 等距 |

---

## 4. 七支柱建设性与随机综合层（`ConstructiveSynthesis`）

七大支柱（[`ConstructiveSynthesis`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis.lean)）给出建设性策略综合、博弈均衡提取、反思时序阈值与定量随机保证，每一支柱均配对紧性证人或不可行壁：

| # | 支柱模块 | 声明 / 定理 | 公理 | 核心建设性定理与精确前提 | 紧阈值／不可行壁与范围注记 |
|---|---|---:|---:|---|---|
| 1 | [`PartialObsSynthesis.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/PartialObsSynthesis.lean) | `117` / `63` | 标准 `3` | `winningBelief_iff_exists_safe_obs_policy`（`B₀ ∈ WinningBelief G ↔ ∃ π : ObsPolicy Obs Act, SafeFrom G B₀ π`）、`≤ 2^\|X\|` 步可计算有限综合 `finite_exec_synthesis`、组合无阻塞 `coupled_partial_obs_nonblocking_viability` | 无死锁条件 `AdmissibleAct` 排除死锁（`deadlock_state_not_winning`）；探测余裕充要条件 `probe_resolution_reserve_iff`（`floor + probeDraw ≤ res`）；共享母线耦合壁 `coupledBus_ignoring_coupling_fails`（底线为 3，己方探测耗 2，另一方也耗 2，储备 5 足以单独探测，两方同时取用须有 7） |
| 2 | [`APSSelfGeneration.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/APSSelfGeneration.lean) | `85` / `51` | 标准 `3` | 单步偏离原理 `one_shot_deviation_principle`（对抗任意多期单边偏离）、`mem_selfGenSet_iff_ppe`（`SelfGenSet G 1 ↔` PPE）、`mem_selfGenSet_iff_coalition_ppe`、三人 `k=2` `GuardedCommons3Spec` | 紧二人 `(δ, γ)` 阈值 `coop_in_selfGenSet_iff`（`(1-δ)*g ≤ δ*(1-γ)` 即 `δ ≥ g/(g + 1 - γ)`，阈值下一切 PPE 均满足 `v₀+v₁ < 2`）；全背叛在任意容许 `δ` 下恒属二人 `k=1` 自生集（`always_defect_in_selfGenSet`），并在达阈及以上**与全面合作并存**（`coexistence_preserves_not_entails`）。仅限纯阶段策略、公开信号与单期联盟 IC |
| 3 | [`ReflectiveCaptureAndOpenFuture.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFuture.lean) | `141` / `86` | **`0`（`[]`）** | 规则有记忆单调锁定 `StatefulReadsShare`（`stateful_locked_stays`，修复 `ReadsShare` 的无记忆退化）、可撤回交接保持 `AG EF` 开放可达性 `openFuture_preserved_under_revocable_handoff` | 主动自致盲改写 `active_self_blinding_rewrite_witness`、Lawvere 反思盲点 `lawvere_reflective_blind_spot`、紧竞争时钟充要条件 `reflective_competing_clocks_iff`（`τ_detect + τ_switch < min τ_deplete (min τ_lockout τ_self_blind)`，等号平局壁 `reflective_clocks_boundary_sharpness`）、不可逆耦合破坏 `openFuture_lost_under_irreversible_coupling`；`OpenFuture` 严格强于允许死陷阱的静态安全（`openFuture_strictly_stronger_than_safety`），但不强于任意安全（`openFuture_not_stronger_than_arbitrary_safety`）；防火墙 2 `openFuture_firewall_concrete_witness` |
| 4 | [`VilleSupermartingale.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/VilleSupermartingale.lean) | `58` / `46` | 标准 `3` | `ville_inequality_live`（`treeProb K (crossed M thresh) [] T ≤ M [] / thresh`，即 `P(∃ t ≤ T, M_t ≥ thresh) ≤ E[M_0]/thresh`）、`ville_inequality_additive_slack`（未越界加性余裕 `ε ≥ 0` 时 `≤ (M [] + T*ε) / thresh`）、`anytime_ville_inequality`（`M [] ≤ 1` 时对任意 `T : ℕ` 在 `1/α` 处 `≤ α`）、`kt_jeffreys_eprocess_anytime_valid` | 精确紧性 `anytime_ville_inequality_sharp`（对一切 `α ∈ (0, 1)` 在 `T = 1` 取等）；复合原假设 KT/Jeffreys e-过程认证 `(K h).w true ≤ p₀` 下的**二元 `{false, true}` 观测分支** |
| 5 | [`ExponentialBarrierCrossing.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/ExponentialBarrierCrossing.lean) | `31` / `26` | 标准 `3` | Cramér–Lundberg 型的指数上鞅越障概率上界 `crossing_le_exp`：在 `ExpSupermartingaleBarrier` 且 `β > 0` 下，`V` 在任意视界 `T` 内到达 `U` 的概率 `≤ exp(-β*(U - V []))`；`crossing_le_exp_of_dvObjective`（经 `DonskerVaradhan`：满支集，且在每段未越界历史上，DV 目标对单纯形上的一切分布均非正）；`crossing_le_of_additive_slack`（单步泄漏 `ε ≥ 0` 时为 `(1 + T*ε*exp(-β*V []))*exp(-β*(U - V []))`） | Cramér 倾斜下的 ±1 游走实例 `biasedWalk_crossing_le_ratio_pow`（`0 < p < 1/2` 时 `≤ (p/(1-p))^k`），这一游走的漂移背离势垒。上界对一切视界成立，且在 `U > V []` 时 `< 1`，所以以概率 1 越过 `U` 的常返势阱不满足这一前提。加性余裕界尚无 `ε > 0` 的实例（`ε = 0` 时它由势垒前提推出，见 `exp_additive_slack_from_exp_barrier`），也没有证明任何关于逃逸时间的命题 |
| 6 | [`WaldChernoffDetection.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetection.lean) | `83` / `60` | 标准 `3` | `adaptive_kl_chain_rule`、`binary_kl_dpi`；`passive_blindness_vs_active_probe_separation` 中的单步主动探测（`Bern(1/4)` 对 `Bern(3/4)`，两类错误率均为 `1/4`，`expectedStop = 1`）使下界取等；在原假设 `(K h).w true ≤ e` 下，KT/Jeffreys e-过程在任意视界内误报的概率 `≤ α`（`calibrated_private_probe_wald_ville_bridge`，`0 < e < 1/2`，`α > 0`） | 逆定理 `wald_chernoff_lower_bound`：任何自适应序贯检验都满足 `binaryKL (1-βBar) αBar / maxActionKL P₁ P₀ ≤ expectedStop P₁ test [] T`（有限观测集、非空有限动作集、到 `T` 必须停止、`ActionAbsCont P₁ P₀`、实际错误率满足 `α_T ≤ αBar` 和 `β_T ≤ βBar` 且 `αBar+βBar ≤ 1`、`0 < maxActionKL`）；零最大 KL 致盲 `zero_maxActionKL_forces_blindness`（在 `ActionAbsCont P₁ P₀` 下，若 `maxActionKL P₁ P₀ = 0`，则 `α_T + β_T = 1`）；随机竞争时钟壁 `stochastic_competing_clocks_impossibility` 约束的是 `expectedStop P₁ test [] T + τ_switch`（这是期望意义上的界，个别轨迹仍可能更早停止）。尚未证明：除上述单步探测外，构造出的检验的期望停时上界；备择假设下 e-过程的检测延迟界 |
| 7 | [`NonStationarySGDTracking.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/NonStationarySGDTracking.lean) | `72` / `59` | 标准 `3` | 星形（单点）`μ`-`L` 共强制性 `IsMuLCocoercive`（`0 < μ ≤ L`，弱于全局光滑强凸性）、全区间 `0 < η < 2/L` 紧压缩 `contractRate μ L η < 1`、永恒 `Viability.Kernel` `moving_target_asymptotic_radius_certifies_kernel`（`(η*b_noise + δ_drift)/(1-q) ≤ R`，初值位于球内）、单步与多步迭代零均值 RMS 球不变性（`stochastic_rms_ball_invariant`、`stochastic_rms_multistep_recursion`、`stochastic_rms_multistep_ball_invariant`，对一切 `T : ℕ`） | 紧 `η > 2/L` 几何发散壁 `sgd_overshoot_diverges_wall`（在 `quad1DGrad L wStar` 上对任意 `w₀ ≠ wStar` 发散）；漂移上限单步逃逸壁 `drift_exceeds_tracking_ball_wall`（只要 `R < q*R + η*b_noise + δ_drift`）。需星形共强制与有限支集噪声 |

### 定量阈值汇总

- **信念博弈稳定化与探测余裕（`PartialObs`）：** 在有限类型、可判定守卫与步进、完备动作列表及保底动作下，可计算有限状态不动点至多 $2^{|X|}$ 步收敛；在 `probeGame` 从 `probeInitBelief` 出发时，存续成立当且仅当 $\mathrm{floor} + \mathrm{probeDraw} \le \mathrm{res}$。
- **重复博弈合作阈值（`APS`）：** 在 $0 < g \le l$、信号相关泄漏 $\gamma \in [0, 1)$ 的二人受护公共资源博弈中，完全合作属于 `SelfGenSet G 1` 当且仅当 $(1 - \delta) g \le \delta (1 - \gamma)$（取等即足），而全背叛 $(0, 0)$ 始终留在 `SelfGenSet G 1` 中。
- **反思与随机竞争时钟（`ReflectiveCapture`、`WaldChernoff`）：** 存在单一可靠因果策略对全体容许耗竭环境成功当且仅当 $\tau_{\mathrm{detect}} + \tau_{\mathrm{switch}} < \min(\tau_{\mathrm{deplete}}, \tau_{\mathrm{lockout}}, \tau_{\mathrm{self\_blind}})$。随机情形要求有限观测集、非空有限动作集，以及逐动作绝对连续性（对每个动作，都有 $P_1(\cdot \mid a) \ll P_0(\cdot \mid a)$）。检验最迟在有限时限 $T$ 停止。记 $N_T$ 为截至检验停止时已采集的观测次数，最多为 $T$。若实际误报率和漏报率分别不超过 $\bar\alpha$ 和 $\bar\beta$，且 $\bar\alpha + \bar\beta \le 1$、$0 < \max_a D_{\mathrm{KL}}$，则 $\mathbb{E}_{P_1}[N_T]$ 满足 Wald–Chernoff 下界。若 $\bar\alpha + \bar\beta < 1$，则该下界严格为正，此时要同时满足这些错误率上限并在期望意义上赶在耗竭期限之前完成检验和切换（$\mathbb{E}_{P_1}[N_T] + \tau_{\mathrm{switch}} < \tau_{\mathrm{deplete}}$），必须满足
  $$\frac{d_{\mathrm{KL}}(1 - \bar\beta \mathbin{\|} \bar\alpha)}{\max_{a} D_{\mathrm{KL}}(P_1(\cdot \mid a) \mathbin{\|} P_0(\cdot \mid a))} + \tau_{\mathrm{switch}} < \tau_{\mathrm{deplete}}.$$
- **任意时刻有效上鞅、加性余裕 Ville 与指数型越障概率（`Ville`、`BarrierCrossing`）：** 对任意有限观测树 $K$、视界 $T \in \mathbb{N}$、阈值 $\tau > 0$ 与非负上鞅 $M$，有 $\mathbb{P}(\exists t \le T,\; M_t \ge \tau) \le M_0 / \tau$（`ville_inequality_live`）；在未越界加性余裕 $\varepsilon \ge 0$ 下有 $\mathbb{P}(\exists t \le T,\; M_t \ge \tau) \le (M_0 + T\varepsilon) / \tau$（`ville_inequality_additive_slack`）；若所有未越界历史满足 $\sum_o K(h)(o) e^{\beta(V(o::h) - V(h))} \le 1$（$\beta > 0$），则 $\mathbb{P}(\exists t \le T,\; V_t \ge U) \le e^{-\beta(U - V_0)}$。
- **非平稳星形共强制追踪（`SGDTracking`）：** 在星形 $\mu$-$L$ 共强制条件（$0 < \mu \le L$，$\|g(w) - \frac{L+\mu}{2}(w - w^*)\|_2 \le \frac{L-\mu}{2}\|w - w^*\|_2$）下，压缩率 $q(\mu, L, \eta) := \max(|1 - \eta\mu|, |1 - \eta L|) < 1$ 对全部 $0 < \eta < 2/L$ 成立（一维二次函数 `quad1DGrad L wStar` 在 $\eta > 2/L$ 且 $w_0 \ne w^*$ 时几何发散），给出逐轨追踪球 $R \ge (\eta b_{\mathrm{noise}} + \delta_{\mathrm{drift}})/(1 - q)$、单步零均值 RMS 递推 $\sqrt{\mathbb{E}\|e_{t+1}\|_2^2} \le \sqrt{q^2 \|e_t\|_2^2 + \eta^2 \sigma^2} + \delta_{\mathrm{drift}}$，以及对一切视界 $T \in \mathbb{N}$ 的多步迭代 RMS 追踪球不变性 $\sqrt{\mathbb{E}\|w_T - w^*_T\|_2^2} \le R$（`stochastic_rms_multistep_recursion`、`stochastic_rms_multistep_ball_invariant`）。

---

### 可负担分辨率下的开放未来

`OpenConcern.CrossLayerCondensation.openFuture_condensation_iff` 在 `MicroConstant` 条件下逐动作提升与投影路径。对沿凝聚映射拉回的宏观目标族，第三支柱的 AG EF 在两个方向上都成立。在 W3 中，底线为 1、储备为 5 时，联合支出与接口维持成本迫使每种可负担的观测恰好区分三个伤害块。保留伤害差异的分划达到此预算。储备约束迫使观测区分 FF 与 FT。直接查看这两态构成的闭轨道可见，两者的可达状态相同，故开放未来查询的答案相同。例如，闭环转移保持第一位不变，所以“第一位为真”这一目标恰好从第一位为真的状态始终可达。模态纤维分解与零容差指示函数定理，进而为每个这样的开放未来查询给出精确的实值解码器。`OpenConcern.CrossLayerCondensation.w3_affordable_observation_decodes_open_futures` 把三件事并作一条定理：对每个宏观目标族，W3 的凝聚过程有开放未来，当且仅当闭环微观过程对其提升族有开放未来；保留伤害差异的观测在储备之内；凡在储备之内的观测，都以零误差概括这些开放未来。[Lean 证明](../../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/OpenConcern/CrossLayerCondensation.lean)

### 协同交接、测量误差与连续流

- 分量交接将状态按坐标回投，并保留每个实体的分量标记。将各分量的拉回组合起来的一个充分条件是，每个局部伤害动作都能延伸为目标接线允许的联合端口取值。每项切换支出计一次。增益从 (1/2, 2) 同步换到 (2, 1/2) 时，两种模式各有自己的不变子水平集。若先改第一项，混合模式 (2, 2) 一步就能使原储能从 1 升至 16。 [NetworkHandoffs.lean](../../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/OpenConcern/NetworkHandoffs.lean)
- 各实体的补给份额由外部给定且非负。仪表误差至多为 ε 时，支出 + 读数 ≤ 源储备 + 补给份额 + ε。误差为零，读数才保证等于实际储备。此时补给为零可还原精确拉回，若支出也为零，两种类型等价。每一步的误差只乘以后续各步的放大系数，所得乘积界可取等。读数高出底线至少一个误差界，即可认证真实底线。 [MeasuredHandoffs.lean](../../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/OpenConcern/MeasuredHandoffs.lean) 连续时间中，若各储能导数不超过其供给率，且非负权重下的总供给非正，则加权总储能在该区间不增。仿射比较优势的复制子方程有局部解。若群体比例始于 [0,1]，则在解存在的时间段内始终留在该区间，双稳态阈值两侧分别单调下降和上升。 [ReplicatorThresholds.lean](../../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/OpenConcern/ReplicatorThresholds.lean)
- 对 W3 的每个微观初态，以 3/4 概率按策略更新、以 1/4 概率停留。三个伤害块的分布等于 Kraus 演化后的测量分布，也等于二阶塔中三个中心投影的迹，第四扇区概率为零。FT 投影的迹给出抵达 FT 态的概率。在那里若选 A 会伤及少数方，实际策略选 C。从 FF 与 FT 出发，该概率分别为 3/4 与 1/4，合并两者便无法精确解码。 [CrossLayerCondensation.lean](../../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/OpenConcern/CrossLayerCondensation.lean)
- 在方法篇 §12 的有限模型中，W3 的闭环路径可返回起点，两个动作的伤害读数唯一确定后继宏观块。全称比较与 Hoare 比较在单一结果上相同，在结果集合 {0,4} 与 {3} 上给出不同判断。 [HarmAwareCondensation.lean](../../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/OpenConcern/HarmAwareCondensation.lean) · [L2 阶段定理索引](../../_process/LEAN-ELEGANT-L2-RESULT.md)

## 5. 两道形式防火墙

形式数学核及其构造性包中的定理，在各自列明的前提下成立。下面两项结果界定了这些证明可以推出什么。

1. **防火墙 1 — 经验对应边界（规则 2：有限通过迹永不证成永恒前提）：**
   - [`Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PremiseRecognition.lean)：对任意有限视界 `T`、`drainMax` 与上游流参数，存在两条在 `0..T` 上完全重合的受控对象轨迹 `trGood` 与 `trBad`（因而一切可靠的上游或端口监视器在 `0..T` 上均返回相同的未决裁断 `.u`），其中 `trGood` 永恒满足 `conePlantPremise`，而 `trBad` 在 `T` 之后违反该前提；并伴随对全部上游监视器不可见的空间纤维分裂。
   - *数学后果：* 可靠的确定性证伪（`.f`）否定观测轨迹上的目标前提，而 Ville e-过程在原假设成立的条件下将误报率限制于 `≤ α`（在原假设下仍可能误报）；二者皆不从有限通过前缀证明现实系统永恒满足平稳转移律、星形共强制性、满支集先验或小增益不等式（经验模型对应位于防火墙 1 之外的第 2 层）。
2. **防火墙 2 — 参数／评价独立性（`not_entails`）：**
   - [`Becoming.Kernel.Modal.Closed.not_entails`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean)、`ParamIndep.cannot_entail`、`ParamIndep.cannot_entail_dep`、[`Becoming.EvaluativeIndependence.Independent.cannot_entail_dep`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/EvaluativeIndependence.lean)、[`OperationalSpace.metaethical_firewall_universal`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean)、[`ConstructiveSynthesis.APS.coexistence_preserves_not_entails`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/APSSelfGeneration.lean) 及 [`ConstructiveSynthesis.ReflectiveCapture.openFuture_firewall_concrete_witness`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFuture.lean)。以上是同一条定理。后三项把它用于不带评价参数的陈述，证明中只用到该陈述在某一处成立（重复博弈一项中，这一处就是两个均衡都属于自生集；开放未来一项中，是 `OpenFuture` 在某一状态成立，关于保护义务的一支还用到目标族非空），不再用到模型的其他性质。`metaethical_firewall_universal` 的第二个合取支，原样交还其证人结构中的字段 `¬ Unrestricted adverseEval`。
   - *形式陈述：* 对任意满足 `ParamIndep law`（`∀ d v v', law d v → law d v'`）的 `law : D → V → Prop`、任意可满足证人 `law d v` 及**同一动力学 `d`** 下的反参数 `v₀`（满足 `¬ Target d v₀`）：
     $$\neg\,(\forall d'\, v',\; \mathrm{law}(d', v') \to \mathrm{Target}(d', v')).$$
     三项前提——参数独立性、可满足性与同 `d` 反参数存在性——均由显式反模型证明缺一不可（`independent_necessary_countermodel`、`counterparameter_necessary_countermodel`、`witness_necessary_countermodel`）。纯动力学不变性、均衡共存或 `AG EF` 可达性定理绝不蕴涵在满足该定律之同动力学 `d` 上存在反参数 `v₀` 的评价谓词。

---

## 6. 独立核验与分离的非数学分层

核验使用 `leanprover/lean4:v4.30.0-rc2`。操作数学包与 `ConstructiveSynthesis` 中用到 Mathlib 的各支柱固定使用修订版 `ea11ccc0c5c7c4c562742e918fe2e0b2814a58aa`。结构部分与第三支柱只用 `Init` 和仓库内的模块，公理依赖清单为空。

Core Kernel I 核验器（`becoming/check_becoming.py`）采用显式检查，在 Python 优化模式下仍会执行（裸 `assert` 数为零）。Core Kernel II、ConstructiveSynthesis 及其篡改套件也在 `-O` 下运行。以下命令从仓库根目录核查定理签名、公理、导入边界与证明依赖。

```bash
# 1. Core Kernel II 及其规则 9 和篡改测试
python3 -B tools/research/gate.py hold -- \
  python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/check_operational_space.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest \
  experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/test_operational_space_tampers.py -v

# 2. ConstructiveSynthesis 及其篡改测试
python3 -B tools/research/gate.py hold -- \
  python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/check_constructive_synthesis.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest \
  experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/test_constructive_synthesis_tampers.py -v

# 3. Core Kernel I（Becoming.Kernel.*：5 文件，213 声明 / 145 定理，纯 Init 0 公理）与 0 公理核心脊柱
(cd experiments/integrated-correction/general-framework/generative-basis/lean && \
  for f in Modal DissipativeOpen Enriched Diagonal FiniteCounting; do \
    lake env lean becoming/Becoming/Kernel/$f.lean; \
  done)
python3 -B tools/research/gate.py hold -- \
  env BECOMING_FRESH=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/becoming/check_becoming.py
```

机器可读核验回执：[`operational-space-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/operational-space-verification.json) 与 [`constructive-synthesis-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/constructive-synthesis-verification.json)。

**分离的非数学分层与仓库登记册：**
- **应用对齐工程与可执行运行时审计：** [ALIGNMENT-FOUNDATION.zh.md](ALIGNMENT-FOUNDATION.zh.md) 与 60 分钟外部审计路径 [HUMAN-AUDIT-GUIDE.zh.md](HUMAN-AUDIT-GUIDE.zh.md)。
- **经验检验与证伪壁垒账簿：** [TESTS.zh.md](../../TESTS.zh.md)（与通过检验并列保留全部失败的经验预测与压力测试极限）。
- **全仓权威总账与扩展模块图谱：** [CANONICAL-MAP.zh.md](CANONICAL-MAP.zh.md)。
- **跨过防火墙 2 的独立评价／规范分层（英文）：** [THEWAY.md](../../THEWAY.md)。
