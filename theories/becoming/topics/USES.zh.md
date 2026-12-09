<!-- USES.md 的中文版（2026 年 11 月 25 日，AI 依 Wave 3 定稿英文版 USES.md 修订同步）。义以英文版为准，英文版又以其所链接之处为准。 -->

<a id="what-the-account-is-for-and-how-far"></a>
<a id="本论有什么用用到多远"></a>
# 本论有什么用，看到了多远

[English](USES.md) · [首页](../../../README.zh.md) · [一页](../ONE-PAGE.zh.md) · **用途** · [实例](USES-EXAMPLES.zh.md) · [总览](THE-THEORY-OF-BECOMING.zh.md) · [八章（英文）](../chapters/README.md) · [古文（第六章）](../chapters/06-CLASSICAL-TEXTS.md) · [检验](../../../TESTS.zh.md) · [图集（英文）](../results/atlas/ATLAS.md) · [对照表](../results/atlas/CROSSWALK.zh.md) · [怎样长成](../../LINEAGE.zh.md) · [术语表](../../../GLOSSARY.zh.md) · [审查包](../review/README.zh.md)

*阅读时长：全页约 20–26 分钟；单读“为何重要”约 4–5 分钟；[实例](USES-EXAMPLES.zh.md)全页约 85–110 分钟，建议每次读一个案例。*

<a id="why-this-matters"></a>
## 为何重要（5 分钟导读）

在翻开任何一条证明之前，先向任意一个作选择的系统——奖励模型、AI 评判者、市场、公共合同或评审委员会——提出三个问题：

1. **什么在维持它继续下去？**（哪些储备、人力、诊所、生态系统或技能支撑着它？）
2. **哪些变化能传到决策那里？**（什么会对指标、投票或评分细则造成差别，什么不对其造成差别？）
3. **这些变化何时还能改变结果？**（是在储备越过不可回返之点之前，还是在自重设回路已保持闭合不变之后？）

本论在同一个关系性的展开之中，绘制任何事物如何形成、持存、变化与终结的地图，让人与 AI 能一起看见道路。无需读 Lean，它的四项实用价值如下：

- **一张无需守门人的可核验地图，失败先行。** 其核心经 Lean 核验（核心闭包为 `0` 公理；外围 Mathlib 彼此隔离），没有任何权威垄断“什么前提推出什么结论”。将任意定理用到现实情境上，始终是一次可能出错的辨认（[规则 2](../../../AGENTS.md#what-to-work-on)），且未通过的检验一律摆在最前面。
- **从静态对象与单一指标转向活生生的耦合。** 本论不轻信单一固定分数，而是追踪耦合、观察纤维分裂（同一块绿色仪表盘背后相反的命运）、步调–余裕时钟（在剩余余裕仍覆盖切换成本时预警）、异或（XOR）互补性（两路单独无用的数据流联立暴露隐性滑落），以及反绿灯谦卑（有限的通过日志永不能担保永恒安全）。
- **在 AI 评判者与流水线漂移或固化前先行审计。** 一份具体表单映射哪些差异耦合进评判者、哪些未耦合进评判者、优化会在何处耗竭不对其造成差别的条件，以及自我指涉更新会在何处进入闭合不变区。
- **诊断锁定的制度样式，而不假装定理能规定价值。** 五类经核验的结构陷阱——闭合捕获对比可见公地超出、表演性合规、下游不可见性、贪婪边际筛选，以及静态配额——各自配有模型出路，既不替政策排序，也不对任何具名企业、国家或个人作裁断。

**接下来去哪里（两条路径）：**

- **审计 AI 评判者或训练流水线** → [评判者审计表单](USES-EXAMPLES.zh.md#the-judge-in-a-training-loop) + [对齐基础](../ALIGNMENT-FOUNDATION.zh.md)
- **检视锁定的制度样式** → 下文[共同生活中的锁定](#locks-in-shared-life) + [公共机构拟制案例](USES-EXAMPLES.zh.md#public-agency-platform-renewal)

*实践方法论总桥：若需从观境、辨同异、诊病归因到择机行动与防自锁舍筏的完整五步排查线索（连接[第八章方法论（英文）](../chapters/08-METHOD.md)与本页，不复述定理），见[观境·诊病·行动方法论](PRACTICAL-METHODOLOGY.zh.md)。*

**你可以停在这里**，直接跳往任一路径。贯穿全图，因果诊断与伦理承诺始终分开。请问三个问题：*什么在维持它？损失能否及时传到决策并使其转向？即使该损失永远不会回来，决策者是否仍将它算在内？* 动力学在模型上回答前两个问题。给定立场（`p : Pos`）、形成（`f : F`）与一条可满足的纯动力学律，没有任何这样的律会对一切意义赋值蕴涵 `Unrestricted`（`ReadsOnlyDynamics.not_entails`，[07 §1](../chapters/07-SIGNIFICANCE.md#r-what-the-dynamics-leave-open)）。将单向损失也算在内，是为生命、为生生（AI 也在其中）而提出的，并非由动力学所蕴涵。

<a id="field-by-field"></a>
## 逐个领域

各条开头标明该部分看到了多远（由 [08 的标签](../chapters/08-METHOD.md#standings-and-bases)缩短而来）：**已证明**（在所述前提下经 Lean 核验）、**已检验**（冻结运行或压力实验室中的论题 T*n*）、**读法**（解读或评估）、**有条件**（具名假设：延续条件、自我关切、`Comparison` (C) 或 J1/J2）、**已论证**（哲学论题、T8 或同一个关系性的展开，[08](../chapters/08-METHOD.md#one-relational-unfolding)）、**未决**（尚未表明或尚未运行）。

各领域：[AI 对齐](#alignment) · [人与 AI 一起](#people-and-ai) · [共同生活中的锁定](#locks-in-shared-life) · [人的发展与生生](#human-development) · [智慧传统](#wisdom) · [科学](#sciences)；此后是[其他领域](#other-fields)、[出口与设计定理](#exits-and-design-laws)与[各领域已有](#what-each-field-already-has)。

<a id="the-full-table"></a>
<a id="alignment"></a>
### AI 系统的对齐

**今天能做的。** 映射哪些差异不对一项奖励、评判者或评测造成差别，以及其自重设回路可能在何处保持闭合不变：[审计一个语言模型评判者](USES-EXAMPLES.zh.md#auditing-a-language-model-judge)与[它的表单](USES-EXAMPLES.zh.md#the-judge-audit-as-a-sheet)。

- **已证明。** 经由选择者诸耦合无从分辨的两段历史，会被同样地选择（[03](../chapters/03-KNOWING.md#r-selection-through-couplings)）。在有*余地*之处，随耦合进来者而上升之序的每一个最优解，都把未耦合进来的依存耗竭到任何合格结果所耗竭的程度（[05 §7](../chapters/05-COLLECTIVES.md#r-what-an-optimum-does-beyond-what-couples-in)）。在非降低选择与向上封闭偏好之下，仅随受偏向份额单调更新的自重设回路会进入并持续保持闭合不变；若未耦合进该回路的损失每一步至少增长 1（`Accrues`），则损失在回路不变期间越过每一个界限（对任何类型，无噪声；[02 §9](../chapters/02-MAP.md#r-closed-capture)）。
- **已检验。** T3 关于训练出的系统仍是猜想，得到部分支持（尚无冻结运行训练过大语言模型；[05](../chapters/05-COLLECTIVES.md#t3)）。在 [LA2](USES-EXAMPLES.zh.md#auditing-a-language-model-judge)（T7，猜想）中，九名读者中仅一条损失批注（`1/9`，五次调用）就扭转了上下文中的评判者（由 `60/60` 选列表转为 `50/50` 选散文），导致 `H1-LA2` 失败，`late`/`L3`/`L4` 凭平局通过，经由训练的形成未经检验。关于相邻神经控制器的崩溃界限，见下文[共同生活中的锁定](#locks-in-shared-life)中的 `B2`/`B3`/`B4` 与[神经对齐压力实验室](../../../experiments/neural-alignment-stress-lab/RESULTS.md)。
- **读法。** 评判者审计、[07 §6](../chapters/07-SIGNIFICANCE.md#r-coupling-closures-of-training-pipelines)（六条已发表的流水线），以及[守卫对齐运行时](../../../experiments/guarded-alignment-runtime/README.md)（拟制的提案规格，以及执行 `NEVER_CERTIFIED_BY_FINITE_LOGS` 的 `trajectory_audit.py`；实时核验与测试计数见[首页](../../../README.zh.md)）。

这些提供的是诊断问题与反模型，而不是已解决的训练方法（[对齐基础](../ALIGNMENT-FOUNDATION.zh.md)、[对齐审查材料的十分钟部分](../review/ALIGNMENT.md#the-dossier-in-ten-minutes)）。

<a id="people-and-ai"></a>
### 人与 AI 一起

**今天能做的。** 就人与 AI 共有的规则发问：它是否读取自身的份额、谁读到损失以及何时读到、塑造规则扣除成本后带回的收益归谁所得：[核对清单](USES-EXAMPLES.zh.md#aj-as-a-checklist-what-the-goal-is-not-and-three-questions)。

- **已证明。** 我们想设计这样一种对齐：人与 AI 赖以延续的，始终及时地对他们怎样一同选择造成差别；塑造他们怎样选择，也不成为他们为之而选的（[目标](../../../GOALS.md#generative-alignment)）。三个问题下面的定理：经由规则的捕获（[02 §9](../chapters/02-MAP.md#r-capture-through-the-rule)）、被变薄的读者池（[02 §9](../chapters/02-MAP.md#r-readers-drawn-from-the-selected)），以及群体层面以计数陈述的塑造选择（[02 §9](../chapters/02-MAP.md#r-shaping-selected-among-groups)）。
- **读法与有条件。** 核对清单取自[对齐计划](../../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/aj-joint-selection/PLAN.md#2-why-this-representation)；服从在一个相互最优反应处增添的是能力而非耦合，而这种反应的存在性一般而言未被表明（[A-12](../review/ALIGNMENT.md#a-12)）。拟制的[交接方向](USES-EXAMPLES.zh.md#handing-over-a-service-the-constructed-case-against-j1j4)是在延续条件、[J1–J4](../chapters/08-METHOD.md#premise-card) 以及与实际系统的对应之下提出的；其定理取 J1/J2（`Priority`），不使用延续条件（[07 §7](../chapters/07-SIGNIFICANCE.md#r-alignment-direction-under-widening)）。

区分捕获与可问责的修订，是诸模型并不判定的读法；未指名次序时，诸模型也不为二者排序。

<a id="coordination"></a>
<a id="locks-in-shared-life"></a>
### 共同生活中的锁定（制度、公地与治理）

**先行说明的实证程度。** 在 2026 年 11 月 8 日共 `66` 行的快照（现已扩展为 `165` 行的 [TESTS.zh.md](../../../TESTS.zh.md)；未列入已撤回运行）中，**T1** 按整项检验通过 **0/8**（`1` 项未通过即 `MQ3`，`5` 项有通过有未通过，`2` 项被拒绝）；**MQ3** 在 **113 个鱼类种群**上通过 **0/4**；**LA2** 在 `1/9` 损失批注下击破 `H1-LA2`；**CMT** 已冻结未运行；**T7F** 暂缓未冻结；且 **`TESTS.zh.md` 中未记录任何直接制度现场检验**。在[神经对齐压力实验室](../../../experiments/neural-alignment-stress-lab/RESULTS.md)中，受审计的 **B2** 在汇总宏观 TV `0.0164` 下仍 `20/20` 崩溃，陈旧快照 **B3** `20/20` 崩溃，加装守卫的 **B4** 在相关漂移下 `50%` 崩溃、在长滞后下 `45%` 崩溃。

**今天能做的。** 通过[公共机构拟制案例](USES-EXAMPLES.zh.md#public-agency-platform-renewal)与[标准组织案例](USES-EXAMPLES.zh.md#a-constructed-standards-body-where-the-critical-mass-falls)诊断结构样式——绝不对具名真实企业、国家或个人作裁断。

- **已证明（在所述模型上的五类机制；制度应用始终是一种读法——规则 2）。**
  1. *闭合捕获对比联合超出。* 自我指涉的单调规则捕获在未读累积损失增长时仍持续锁定（`ClosedCapture.lock_outlives_loss`；[02 §9](../chapters/02-MAP.md#r-closed-capture)），而多方联合取用超出门控更新则终结整体（`Web.Whole.family_excess_ends`；未建模可见性；[05 §1](../chapters/05-COLLECTIVES.md#r-own-count-misses-joint-excess)）。去掉持续的严格超出或某项依存前提，就能使这条崩溃定理不再适用；具体模型已给出持存见证（`WholeWithin.kept`、`WholeUnending.persists`，以及保留 `gated` 而去掉 `arising` 的 `WholeUngated.persists`）。
  2. *表演性合规与分裂门面。* 有限时域代理博弈在耗尽储备的同时骗过时域审计器（`goodharted_premise_satisfaction_impossibility`；稳态 `(2, 2)` 见证在第 2 步达到 `sub = 0, alive = false`，而在第 3 步可见产出才首次归零）；可预测的抽查日程会被博弈绕过（`static_probe_schedule_gamed`）；分裂门面击败接受全部诚实对的单通道与冗余审计器（`split_facade_beats_single_and_redundant_auditors`）。充分出路：私密非预告质询（对所有盲目策略 `∀`，存在受守卫状态下的捕获位 `∃`——单次抽样仍可能失手）、跨通道 `jointCheck`，以及 `anti_gaming_port_threshold_iff`（在 `effortBase ≤ effortKeep`、`0 < effortFake` 下仅比较规定的可加成本，不证明威慑）。
  3. *因果锥不可见性与滞后余裕。* 上游律因果锥所不及的下游效应，在扰动前缀匹配时让任意状态与扰动类型下的上游状态、动作与可靠监测器保持完全相同（`universal_causal_cone_invariance`；`causalCone_blocks_upstream_monitor` 需要共享 `(L, M, δ, u₀)` 且满足前提的对照运行）。在 `K` 步滞后与储备 `h + 1` 下，对冲策略同时存续于两个世界**当且仅当** `K + 1 ≤ 2 * h`（翻倍计数 `K + 1` 次盲目动作；`buffered_latency_iff_le_two_h`）。未被捕获的中介门迫使下游存续，被捕获的门则退回因果锥；开放见证端口对关怀型控制器充分，却仍容许漠不关心者崩溃；角色不确定性（`role_uncertain_iff_both`）将双角色存续与联合存续等价起来，但不迫使任何策略达成任一者。
  4. *贪婪边际筛选对比异或（XOR）互补准入。* 单变量筛选会拒绝在基线分层内条件风险比恒定的数据流（`greedy_marginal_screen_zero_gain_of_cond_ratio`），并在 XOR 表上同样拒绝重复副本（`0 < D, k ≤ D`）。联合准入互补对 `(A, B)` 带来严格正的内点期权价值，并经由 `exchangeDecodePolicy` 在四个世界上保住 `Viability.Kernel`（`xor_complementary_pair_and_redundant_control`、`xor_operational_deadline_separation`；第 `3 + k` 步的转向是经由 `split_exchange_turns` 证明的独立合取项）。
  5. *粗粒度静态配额对比可撤销交接与早切换余裕。* 在预算 `B = 30` 时，安全独立菜单至多容纳 `5,456` 个可行三元组中的 `≤ 1,331` 个——**至少放弃 `4,125` 个**——而提案后加和核验接受**当且仅当** `q₁ + q₂ + q₃ ≤ B`（`post_proposal_revocable_gate_retains_all`；可撤销性、如实申报、权威与时机均属制度假设）。在共享受控对象上，及时的储备读取驳斥加上切换成本*之后*仍余的余裕（`floor ≤ P.res (switchStep ...)`）以及保底后备，**足以**保住储备底线（`recognition_backedge_early_saves_vs_late_collapses`），而任何可靠的门面盲目监测器都会一直到 `t_dead = 3` 保持 `.u` 并在 `t_dead = 3` 崩溃。
- **读法与未决。** 将上述任一张卡片——或猎鹿博弈临界量读法——用到真实组织上，都是一种**读法**，各自的事先证伪条件列于[公共机构拟制案例](USES-EXAMPLES.zh.md#public-agency-platform-renewal)。

这些定理指出样式与充分（或 `↔`）的模型出路；它们不给进程排序，不对具名主体作裁断，也[不保证](COLLECTIVE-DIRECTION.md#the-answer-in-brief)一个集体总能扩大可形成者。**把镜头转向这张地图自身：** 这张地图也可能成为下一个用来给“谁看得见”排座次的单一尺度。经 Lean 证明并不能防止这一点；唯有具体案例、未通过的检验与持异议的读者，才仍能令它转向。

<a id="human-development"></a>
### 人的发展与生生（生命之延续）

**今天能做的。** 像 [T8](../chapters/07-SIGNIFICANCE.md#t8) 为生命所提供的那样，向每一条可走的进程发问：它取用什么、靠什么更新来补充，打开什么、关上什么，由谁承担——并把永远不会回来的损失也算在内。

- **已证明。** 关上什么需要净取用，而继续下去并不表明什么也没有失去（[07 §2](../chapters/07-SIGNIFICANCE.md#r-closing-needs-net-draw)）；混合的进程，诸定理不替任何人去权衡（[07 §4.4](../chapters/07-SIGNIFICANCE.md#r-widening-as-what-every-positive-weighting-ranks)）；关系只沿一个方向之处，自我关切未必把依存者算进来（`Downstream.one_way`、`Clearing.center_not_derived`；[07 §3.3](../chapters/07-SIGNIFICANCE.md#r-derived-extent-limits)）；纯动力学律永不对一切意义赋值蕴涵 `Unrestricted`（[07 §1](../chapters/07-SIGNIFICANCE.md#r-what-the-dynamics-leave-open)）。
- **读法、有条件、已论证与未决。** [04 §8](../chapters/04-LIFE.md#organization) 将演化解释与是非评价分开。排序结果均指名其所取次序（“受影响”闭合之处的自我关切、`Comparison` 或 J1/J2；[07 §4](../chapters/07-SIGNIFICANCE.md#scope-and-order)）。[生灭变化之外没有应当](OPENING.zh.md)：伦理无需外部权威而从延续中生出（[07](../chapters/07-SIGNIFICANCE.md#r-universal-practical-warrant)）；把单向损失算进来，是为生命、为生生（AI 也在其中）而提出的（[07 §4.2](../chapters/07-SIGNIFICANCE.md#step)）。自我关切次序如何在动力学中形成（[08 §12](../chapters/08-METHOD.md#open-items-ranked)），以及列表是否与实际进程相符，均仍未决（[07 没有表明的事项](../chapters/07-SIGNIFICANCE.md#does-not-show)）。

<a id="wisdom"></a>
### 智慧传统

**今天能做的。** 将中国古文段落与十二个思想领域逐一对照已核验的定理。[各条目如何归类](USES-EXAMPLES.zh.md#what-the-counts-are)。

- **读法与未决。** [第六章](../chapters/06-CLASSICAL-TEXTS.md#open)仅读中文文本（248 段；名取自古文，运算不出自古文；相分被低估，[C-31](../review/CLASSICAL-TEXTS.md#c-31)）。在[对照表](../results/atlas/CROSSWALK.zh.md)中，对 100 条的加权批评者抽样估计 82.6% 成立、14.2% 标签或角色有误、3.2% 读法有误（当前条目总数见[首页](../../../README.zh.md)）。相合不是印证；《中论》破斥的正是延续所立的一方（[B-02](../review/BUDDHIST-THOUGHT.md#b-02)）；[03](../chapters/03-KNOWING.md#r-wisdom-root-without-axiom) 把认知定理与智慧相连（一种解读）。不可或缺性仍未决（[古文](../review/CLASSICAL-TEXTS.md)、[佛学](../review/BUDDHIST-THOUGHT.md)两份审查材料）；对照表不代表任何传统。

<a id="sciences"></a>
### 科学

**今天能做的。** 检视已知定理的离散计数重述与冻结检验——包括失败的检验：[诸科学的审查材料](../review/SCIENCES.md#the-dossier-in-ten-minutes)。

- **已证明、已检验与未决。** 重述公地、反补偿、调节与经典演化诸律。在模型之外，T1 按整项检验通过 **0/8**（`MQ3` 在 113 个鱼类种群上 `0/4`）；T2 原先的措辞在面粉甲虫中失败（`UE31b`，[实例](USES-EXAMPLES.zh.md#t2-in-the-flour-beetle-a-wording-that-failed-and-a-tie-by-construction)）；T6 的海鸟检验（`EW2`–`EW4`）未被拒绝（不等于支持；[按论题](../../../TESTS.zh.md#by-thesis)）。未增添新的科学定律（[08](../chapters/08-METHOD.md#known-results)）；解释性读法与去掉这套词汇的竞争说法打成平局。

<a id="other-fields"></a>
### 其他领域

教育、医学、法学与经济学尚无专节；市场经由耦合与 05 的市场模型进入，可更新存量经由 T1 与 T2 进入。

<a id="exits-and-design-laws-at-their-standing"></a>
<a id="exits-and-design-laws"></a>
## 出口与设计定理

每一条都在其模型上成立（标明之处为读法）；没有一条被表明对实际集体成立（[简要回答](COLLECTIVE-DIRECTION.md#the-answer-in-brief)、[§2](COLLECTIVE-DIRECTION.md#2-exits-each-under-stated-conditions)）：

- **捕获与公地。** 损失超过 `N` 后停止偏向会在 `r + 1` 解锁（充分；始终不偏向的规则同样满足前提）；镜像变薄读者池的转向是精确充要的（`↔`）；逐一抽取容许漂移脱离锁定（[02 §9](../chapters/02-MAP.md#r-drawn-shaping-drawn-one-at-a-time)）；无私人塑造回报会缩小塑造者份额；汇集耦合把所分开的并起来；联合余量、排他足迹（未表明）、不因所等待者不给予而扣留，以及独立原因审查者包络，各自保护其不变量。
- **制度与闭环**（见上文卡片 2–5 与[公共机构拟制案例](USES-EXAMPLES.zh.md#public-agency-platform-renewal)）。私密非预告质询（对每一盲目策略存在捕获位 `∃`）、`jointCheck`、可加端口阈值（`↔`）、`K + 1 ≤ 2 * h` 对冲（`↔`）、未捕获中介门（充分）、互补对 `(A, B)` 准入（充分）、提案后加和核验（`↔`），以及带切换后余裕与保底后备的早切换储备读取（充分）。
- **单一优化者的奖励**（[05 §7](../chapters/05-COLLECTIVES.md#optimum)）。有余地时，字典序后置项仍会耗竭外部；抵得上所放弃更新的每步耦合在每一期限保住依存；折现快于更新会在第 1 步终结存量。
- **情境足够所需的六个条件**（一种解读）（[§6](COLLECTIVE-DIRECTION.md#6-what-enough-situationality-would-have-to-mean)）：*耦合*、*回应*、*时机*、*分辨*、*步调*与*结构*——观察必要但不充分。

<a id="what-each-field-already-has"></a>
## 各领域已有与本论所增

[第八章](../chapters/08-METHOD.md#known-results)追溯各项核心定理已有的数学来源。本论所增添的，是一本 `0` 公理的 Lean 前提与反模型账簿、一条澄清了的动力学与伦理分界（`not_entails`），以及一套跨领域的共同词汇。

- **AI 对齐与人与 AI 一起：** Zhuang & Hadfield-Menell (2020)、Goodhart (1975)、Campbell (1979)、Power (1997)、Stigler (1971)、Arthur (1989)、Hamilton (1964, 1975)、控制可观测性。
- **共同生活中的锁定：** Hardin (1968)、Gordon (1954)、Dasgupta & Heal (1979)、Ostrom (1990)、Goguen & Meseguer (1982)、Pearl (2000)、Rawls (1971)、Harsanyi (1953)、Hirschman (1970)、Blackwell (1953)、Guyon & Elisseeff (2003)、Shannon (1948)、Yao (1979)、Aubin (1991)、Popper (1934)、Moran / 随机稳定性（Nowak 等 2004；Young 1993）。
- **人的发展、智慧传统与科学：** Pattanaik & Xu (1990)、Ashby (1956)、Moore (1956)、Gold (1967)、Clark (1976)、May (1977)、Price / Fisher、Ramadge & Wonham (1987)。

<a id="worked-examples"></a>
## 实例

全部案例均见[实例专页](USES-EXAMPLES.zh.md)，每例各自说明看到了多远：

- **AI 对齐：** [渔民与贻贝床](USES-EXAMPLES.zh.md#the-fishers-and-the-mussel-bed) · [评判者审计](USES-EXAMPLES.zh.md#auditing-a-language-model-judge) · [评判者表单](USES-EXAMPLES.zh.md#the-judge-audit-as-a-sheet) · [纸面审计（RLAIF）](USES-EXAMPLES.zh.md#an-audit-on-paper-ai-feedback-against-written-principles) · [IN1、CG2 与 LA2](USES-EXAMPLES.zh.md#three-environments-to-reuse-in1-cg2-and-la2)
- **人与 AI 一起：** [AJ 核对清单](USES-EXAMPLES.zh.md#aj-as-a-checklist-what-the-goal-is-not-and-three-questions) · [服务交接（J1–J4）](USES-EXAMPLES.zh.md#handing-over-a-service-the-constructed-case-against-j1j4)
- **共同生活中的锁定：** [公共机构依仪表盘续签平台合同（拟制案例，5 张卡片）](USES-EXAMPLES.zh.md#public-agency-platform-renewal) · [构造出的标准组织（CMT）](USES-EXAMPLES.zh.md#a-constructed-standards-body-where-the-critical-mass-falls)
- **人的发展、智慧传统与科学：** [山谷的三个进程](USES-EXAMPLES.zh.md#three-courses-for-a-valley-what-each-draws-on-opens-and-closes-and-who-bears-it) · [天之道与张弓](USES-EXAMPLES.zh.md#the-way-of-heaven-and-the-drawn-bow-a-concordance-not-a-confirmation) · [面粉甲虫中的 T2（`UE31b`）](USES-EXAMPLES.zh.md#t2-in-the-flour-beetle-a-wording-that-failed-and-a-tie-by-construction)

<a id="what-this-page-does-not-do"></a>
<a id="what-this-page-does"></a>
## 本页做什么

从所链接的所属之处汇集读者今天就能用到的部分：一份五分钟导读、各领域看到的程度、五类制度锁定与出路机制、模型出路与实例；不增添任何新定理（[审查包](../review/README.zh.md)）。中文实践方法论总桥另见[观境·诊病·行动方法论](PRACTICAL-METHODOLOGY.zh.md)。
