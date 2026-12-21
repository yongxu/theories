# 形式数学核

<a id="形式数学最小核最小双核与建设性综合层"></a>
<a id="1-最小双核架构"></a>

[English](KERNEL.md) · [首页](../README.md) · [全景总览](README.md) · **形式数学核** · [形式主干总图](../formal/README.md) · [自动模块总表](../formal/INDEX.md) · [对齐总账](LOOP.md) · [历史组件](../history/README.md) · [检验](../empirical/TESTS.zh.md)

> 顺着一座水池，看一眼水位能知道什么，哪些情况让原来的判断失效，又要加哪一条前提才敢把判断交给别人。模块和公理范围见[自动索引](../formal/INDEX.md)，构建见[使用说明](../formal/README.md)。链接能带你到证明，读的时候还得核对每一句里的「谁」「何时」和「所有」。

---

<a id="ch1-one-unit"></a>
## 1. 从一个单元开始

池面看上去正在退水。明天会干吗？

在[这座水池](../formal/Dao/Core/Models/LosableUnit.lean)里，高水位和低水位来回交替，都显示「稳定」。另有两种状态，都显示「水位下降」。`ebb` 能回到低水位，也能直接干涸。`lull` 却只有一步，回到高水位。干涸时显示「已空」，从此没有下一步。

把故事写成 [`Triple`](../formal/Dao/Core/Kernel/Unit.lean)，只需说清三件事。

- **过程** `P.step s a t` 说在状态 `s` 采取动作 `a` 可能到达 `t`。同一个动作可以有几种结果。
- **观察窗** `q s` 给出此刻的读数。外层过程 `outer` 允许一个读数走到另一个读数，只要底下有一对状态能这样走。
- **守卫** `G s` 写明要守住什么。这里要求池中还有水。要一直走下去，另需 `CanStep P s`，即至少有一步可走。两者合起来叫 `liveGuard`。

我们要找的「身」`body` 是满足活守卫、沿每个可能的步都留在其中、换成同读数的任一状态也仍在其中的最大区域。交出一个起点和它属于身的证明，才得到 `ZiCore`。水池的身恰好是高、低两个状态。`lull` 自己永远有水，却与可能干涸的 `ebb` 同读，因此进不了身。

**如果只告诉你读数，你能重放哪些轨迹？** 要求**对每个微观起点、每串有限动作和每个终读数**，外层能这样走，当且仅当底下从这个起点出发也能按同一串动作走到这个读数。[`projectionExactIff`](../formal/Dao/Core/Kernel/Unfolding.lean) 把它化为两件事。每一步都能投影，每个外层步都能从起点读数的每个代表提升。`outer` 的构造已经给了投影。后一项正是 [`liftIffExactStep`](../formal/Dao/Core/Kernel/Unit.lean) 里的 `FiberLift`，在单元上叫 `AsWhole`。从 `lull` 出发，一步到「稳定」两边都行，一步到「已空」却只有外层允许。比较两条给定运行时，[`runsRelated`](../formal/Dao/Core/Kernel/Unfolding.lean) 则从相关起点、动作配合与单步保持推出逐时对应。

**如果只问身在哪里，还需要重放所有轨迹吗？** 假定 `G s ↔ g (q s)`。令 `K` 是所有能沿外层每条有限轨迹一直守住 `g` 且总有下一步的读数。[`Triple.outerExactIff`](../formal/Dao/Core/Kernel/Unit.lean) 给出恰好的条件。

> 对每个 `s`，`s` 属于身当且仅当 `q s` 属于 `K`。这件事成立，当且仅当对每个被 `K` 收下的读数，底下每个状态都确实能走一步。

从身推向外层只要守卫能向外传，见 `bodyToOuter`。反过来，`K` 拉回的区域天然沿步保持、在同读数下闭合，只需底下各状态至少有一步可走，动作和落点可以不同。旧入口 `bodyIffOuter` 从 `AsWhole` 推出它。

原池没有 `AsWhole`，内外仍对得上。再把 `lull → high` 换成 `ebb → lull`。现在退水时连「还能不能走」都看不出来。可是退水早因可能干涸就被 `K` 排除了，稳定循环仍在。五个状态沿边正走或反走仍连成一片。这个变体由 [`exactDespiteHiddenStop`](../formal/Dao/Core/Models/LosableUnit.lean) 验证。若一个自环和一个死状态共用外层**收下**的读数，就会误判，见 [`observedLiveNotJointLive`](../formal/Dao/Core/Kernel/JointKernel.lean)。

---

<a id="ch2-closure-principle"></a>
<a id="quotient-blindness"></a>
## 2. 读数合并了什么

[`Closed R P`](../formal/Dao/Core/Kernel/Observation.lean) 要求从 `R x y` 与 `P x` 推出 `P y`。若 `R` 是「读数相同」，两边可以互换。回到原池，问从这里出发，无论怎样走，池中是否始终有水。`lull` 与 `ebb` 读数相同，前者始终有水，后者可以干涸。这一对就是 `FiberSplit`，足以排除任何只凭当下读数、既可靠又完整的判断。一般的有向关系只给单向约束。

- **补消息。** [`FiniteReading.solve`](../formal/Dao/Core/Kernel/FiniteReading.lean) 在所列行上为真假问题给出一对同读异答的行，或一套逐行答对、对未见读数不作答的程序。`extraIff` 说明额外消息恰须分开哪些对。试着[补上作者漏掉的一行](design/REASON-IN-USE.zh.md#try)。
- **继续推演。** 给定确定的更新 `next` 和为每个读数选好代表的截面，存在直接更新读数的函数，当且仅当同读数遇同一动作后仍同读。见 [`realizedQuotientExistsIff`](../formal/Dao/Core/Kernel/Observation.lean)。若两种更新都不读另一分量，`unreadCourse` 还要相同初始份额、规则和读取时序，才推出份额和规则始终相同。
- **追问成功的代价。** [`leastOfRoom`](../formal/Dao/Core/Kernel/Observation.lean) 假设被计入的各项全不降且至少一项上升就算更优。若任一其余项还能取得更低的可行值，就有上述改进可做（`Room`）。这时没有更优可行替代的结果，在每个其余项上都已低到不能再低。`lockedStays` 另需规则预序、`Raises`、`ReadsShare`、偏好向上封闭及锁定已经发生，才能推出锁定保持。
- **验 ⊭。** 固定容许轨迹和时刻。若此刻前缀相同，后来一条安全、一条不安全，从不误报的警报就会漏过这一条坏轨迹。在安全性对双重否定稳定时，[`exactRange`](../formal/Dao/Core/Kernel/FiniteLog.lean) 给出精确前缀证书存在的充要条件，即没有这样的分裂。此处证书是 `Q → Prop`，可执行警报还需另行构造。

一串读数从第 0 项取到第 `T` 项，两头都算。`streamPrefixEqOfAgree` 与 `agreeOfStreamPrefix` 把逐项同读和前缀相等接起来。[有期限的监控器](../formal/Dao/Core/Dissipation/Deadlines.lean)在每个较早时刻都用同一个 `soundAlarmPassesMate`。若读数一直与合格的运行相同，监控器就得保持沉默。`noGreenLightFromAgreement` 给这份沉默的判词是「未定」。

<a id="information"></a>

**读数相同还能差多少？** [有限情形的证明](../formal/Dao/Analysis/Decision/InformationGap.lean)把同答接到概率上。固定先验，给定来源后分别独立产生消息和待问结果。同一消息下所有正概率来源给出相同的结果分布，当且仅当消息保住了关于结果的全部互信息，也当且仅当任意两项按结果计酬的选择都不损失最优收益。逐一拿有限后续的答案来问，消息确定、来源满支撑时，就回到 `ExactSummary`。删掉满支撑，概率为零的来源可能在精确同答里仍然要紧。

**读到以后还能改变什么？** [接下来可用的证据](../formal/Dao/Analysis/Decision/FutureEvidence.lean)把选择放在下一次取样之前。固定两种解释、完整记录和交接方法，后来者少收到的平均对数证据可分成选实验时的损失和交接时的损失。只看末端分布分不出两者，见 [`sameDelivery` 的含义与保存反例](design/INFORMATION-AND-TIME.zh.md#integration)。

<a id="param-indep-not-entails"></a>

**独 ⊭。** 保持动力学 `d`，换一个评价参数 `v`。若律在此成立且换参后仍成立，而另一参数使目标失败，这条律就推不出目标。目标也依赖 `d` 时，反例要落在同一个 `d` 上。见 [`paramIndepIffClosed` 与 `ParamIndep.notEntailsDep`](../formal/Dao/Core/Kernel/Boundaries.lean)。

---

<a id="ch3-genesis-persistence"></a>
<a id="dissipative-open"></a>
## 3. 一步怎样推到以后

要证明池水不会干，不用列出每个明天。找一片含有起点的区域，证明里面都有水，且走任一步都留在其中。高、低两态组成的环就是这样的证书。

[`Fixpoint`](../formal/Dao/Core/Kernel/Fixpoint.lean) 把这种论证写成不动点。`Box R K x` 表示每个 `R` 后继都在 `K` 里。对保序算子 `F`，`Gfp F` 收下某个满足 `K ⊆ F K` 的区域中的点，`Lfp F` 收下所有满足 `F K ⊆ K` 的区域共有的点。这里无需假定状态有限。

- 取 `F K x = G x ∧ Box R K x`，让 `R` 忘掉动作标签只看一步可达。`gfpStepViability` 和 `kernelIffGfp` 给出 `ViabilityKernel P G`。沿任意有限轨迹，包括空轨迹，终点都满足 `G`。死状态也可能满足它。要求能继续走，要像第一章那样把进展写进守卫。
- 若 `g T` 属于 `Lfp (Box R)`，[`lfpBoxNonrecurrent`](../formal/Dao/Core/Kernel/Fixpoint.lean) 排除这样一种重现，从每个 `N ≥ T` 出发，`g N` 都能沿 `R` 到达序列中某个更晚的项。定理甚至排除把每次存在放在双重否定下的版本。要把它用在耗用上，先说明哪一种减少算一次，见[第六章](#ch6-larger-units)。

**核验覆盖到哪里？** [正式驱动](../formal/Dao/Test/Axioms.lean) 按声明的所属模块调用[共享审计](../formal/Dao/Test/Audit.lean)。[策略](../formal/layers.toml)指定的严格层要求空公理集，生成的 `.injEq` 也没有豁免。[隔离构建](../formal/core-isolated/lakefile.toml)另查无 Mathlib 依赖。[独立内核回执](../empirical/mirror/nanoda-receipts-v1/README.md)只对应列出的模块和快照。形式推导之外，还要由人检查眼前的问题是否写对了。

---

<a id="ch4-one-operator"></a>
## 4. 同一条闭性原理可以做哪些事

把必须保持的关系记作 `R`，把容许区域记作 `T`。在 `T` 内找一个沿 `R` 封闭的最大区域，就是 [`BestSound R T`](../formal/Dao/Core/Kernel/Fixpoint.lean)。下面的 `step` 忘掉动作标签，`Ker q` 表示读数相同。

| 沿什么关系保持 | 必须留在哪里 | 得到什么 |
|---|---|---|
| `step` | 守卫 `G` | [`ViabilityKernel P G`](../formal/Dao/Core/Kernel/Fixpoint.lean) |
| `Ker q` | `ViabilityKernel P G` | [`KnowsAlways P q G`](../formal/Dao/Core/Kernel/JointKernel.lean) |
| `step` | `KnowsAlways P q G` | 每次走完都还知道能一直守住 |
| `step ∪ Ker q` | `G` | [`JointKernel P q G`](../formal/Dao/Core/Kernel/JointKernel.lean) |
| `step ∪ Ker q` | `G ∧ CanStep P` | [`Triple.body`](../formal/Dao/Core/Kernel/Unit.lean) |
| 一对状态接受相同输入，各按确定的更新走一步 | 当下对所有指定问题同答 | [`Continuation.Same`](../formal/Dao/Core/Kernel/Continuation.lean) |

最后一行把一对状态当作一个点。`sameIffBestSound` 让我们从「所有有限后续都同答」回到「当前同答且同步一步还能保持」。在[投票交接](../formal/Dao/Alignment/Governance/VoteHandoff.lean)中，先收甲或乙各一票，当下都不足两票。同添乙票，前者够票，后者重复。同答到现在，不能保证同答到下一封信。

---

<a id="ch5-knowing-keeping-acting"></a>
## 5. 知道、保持与行动

固定一个过程、观察窗和守卫。按[`fourLevels`](../formal/Dao/Core/Kernel/JointKernel.lean)，往下读，每一行都比前一行多一项要求。

| 在起点问 | 所在区域 |
|---|---|
| 从这里出发，守卫一直成立吗 | `ViabilityKernel P G` |
| 只看当前读数，能断定这一点吗 | `KnowsAlways P q G` |
| 每到一个实际可达状态，只看当时读数，还能断定吗 | `ViabilityKernel P (KnowsAlways P q G)` |
| 若实际步与任意同读数换位可以反复交错，仍能守住吗 | `JointKernel P q G` |

上一行未必给得出下一行。[`sixSeparates`](../formal/Dao/Core/Kernel/JointKernel.lean) 在同一个有限模型中分开三处相邻的判断。在[原池的 `poolLevels`](../formal/Dao/Core/Models/LosableUnit.lean) 中，守卫取 `liveGuard`，既要有水又要能继续走。`lull` 符合第一行却不符合第二行，后三行在原池里恰好相等。对**所有**可由读数给出的守卫，存续核都沿同读数闭合，当且仅当 `ReachLift` 成立，见 `reachLiftIffReadableKernelsClosed`。固定一个守卫时，只需检查它自己的核，见 `jointKernelExactIff`。

**能到达，谁能选到？** [`Can`](../formal/Dao/Core/Kernel/Guarantee.lean) 要先选一个可用动作，然后它的每个可能结果都得合格。`transfersIff` 刻画了在这里定义的正性语言中，哪些条件能让所有最大不动点保证传给另一系统。[双向匹配仍会失败的例子](../formal/Dao/Core/Communication/CrossModelResourceControl.lean)中，成功和陷阱成了同一动作的两个结果。沿每条路径另找见证，不能代替事先选定动作。若选择还受当时所知限制，要再证明同读数时如何选，见[接力](../formal/Dao/Core/Kernel/Handoff.lean)和[共同读出](../formal/Dao/Core/Kernel/CommonReading.lean)。

**读数够不够选一个动作？** 三扇门，每次封一扇。任意两种情形都能找到一扇共同开着的门，三种放在一起却没有。从表里给每个候选动作各挑一条否决它的记录，合成一组反例。若表有限、行动条件可判定、信号可判等，凭信号选得出可行动作，当且仅当每组反例里至少有两行信号不同。替换读数时须看全表。保留原读数再加消息时，只剩原来同读的反例要拆开。见 [`repairIff` 和 `sharp`](../formal/Dao/Core/Kernel/FiniteResponse.lean) 与[哪一次才要追问](design/REASON-IN-USE.zh.md#finite-actions)。

**什么时候还来得及？** [小湖](../formal/Dao/Core/Models/LandedCatch.lean)第二网后还剩一对亲鱼，收船却要再损失一尾。要留下那一对，最晚第一网后就得收船。换一个过程，需重新核对[干预和耗用的时序](../formal/Dao/Core/Dissipation/Deadlines.lean)。

---

<a id="ch6-larger-units"></a>
## 6. 放到一起以后，哪些保证还能带过去

**读数能更新，干预以后呢？** 把修改机制的操作也列出来。给定读数截面，[`surgicalQuotientExistsIff`](../formal/Dao/Core/Structure/SurgicalIntervention.lean) 需要指定干预下的同读数一致性和写入隔离。[`minimalCausalQuotientUniversal`](../formal/Dao/Core/Structure/CausalCompression.lean) 要先给出恰好实现因果等价的映射并证明写入隔离。换了容许的干预或所问的后果，要重查这个映射。

**两段路如何接起来？** 在[跨模型迁移](../formal/Dao/Core/Communication/CrossModelTransfer.lean)中，固定另一侧起点。每走一步，都保持「另一侧有个从该起点可达、与此刻对应的状态」。[`Invariant.reach`](../formal/Dao/Core/Kernel/Unfolding.lean) 就把这句话沿整条路传下去。[限域与计时版本](../formal/Dao/Core/Communication/CrossModelResourceControl.lean) 还得保持容许域，按实际匹配的同一动作计时。[允许近似时](../formal/Dao/Core/Dissipation/QuasiMetric.lean)，`VSimulation.compAdd` 要求两段增益逐点非负。传递存续还须初态配对在半径之内，增益把半径守住，守卫能在这个半径内传递。

**每两处都能商量好，能拼成同一份安排吗？** [`mobiusTricycleLocallyValidNoGlobal`](../formal/Dao/Core/Structure/HorizonAtlas.lean) 里，每对都可另选相容的局部解。但绕一圈回到起点，要求同一个值成为回路变换的不动点，这里一个也没有。[`ziComposeEmergesMacroZi`](../formal/Dao/Core/Structure/CoupledWeb.lean) 把全局截面当作前提，还要宏观读数有截面、更新与守卫尊重同读数、每个准许步总耗不超过总补、严格升层和初值达到底线。这样才得到宏观相干与初态存续。能把所有状态排成一个总预序，使得往高处走在任何处境里都不丢掉原有的生存机会，当且仅当各状态能存活的处境集合两两按包含关系嵌套。见 [`totalSafeIffNested`](../formal/Dao/Core/Structure/OrderAndCycles.lean)。

**储量每步都在降，哪天见底？** 每次剩下一半，可以一直为正。[`orderedScaleTimesLfp`](../formal/Dao/Core/Dissipation/OrderedScale.lean) 给出另一种可证的限制。零是下界，且某个有限倍的 `ε` 已不在起始预算以内，那么储量不增时，至少耗去 `ε` 的步不能无尽重复。它没有给出触底日期。共用储备时，同一对用量各自单取都能保底，合取却可能越线，见 [`concurrentDrainBreachesFloor`](../formal/Dao/Core/Dissipation/ReservePool.lean)。改成串行也要满足 `serialSchedulePreservesFloor` 的条件。

**后来者能问一个旧词表没写出的新问题吗？** 把问题和输入都用同一个集合 `A` 编号，旧表 `ψ : A → A → Prop` 的第 `a` 行回答第 `a` 个问题。令新问题在 `x` 上的答案是 `¬ ψ x x`。若第 `a` 行就是它，代入 `a`，便得 `ψ a a ↔ ¬ ψ a a`，矛盾。这是 [`claimsGap`](../formal/Dao/Core/Kernel/Openness.lean)，一般形式 `gapUnsaid` 允许用任意没有不动点的操作替换否定。每次保留原有表达并补入此前的缺口，`Unfolds.neverReturns` 才排除退回原范围。这个构造没有替读者找出现场究竟漏了什么。

---

<a id="ch7-independent-inputs"></a>
<a id="2-dual-core-module-reference"></a>
## 7. 什么仍须独立给出

水位表还能显示「稳定」，取水人却可能已经换了。容许谁取多少水，哪种损失算作失败，谁能喊停？[我们愿意承担的方向](../THEWAY.md) 给出取舍的依据。具体权利和实际代价要与当事人核对。哪些经历在现实中可能出现，回到[实测、反例和撤回记录](../empirical/TESTS.zh.md)查。下面三层分别提供可借用的结论。

**分析。** [信念综合](../formal/Dao/Analysis/Decision/BeliefSynthesis.lean) 把起始可能状态集可胜，等价地写成存在一套只按观察历史选动作的规则，在所有相容经历上守住条件且有下一步。`winningBeliefJointKernelBridge` 把它接回联合核。要实际算出动作，`finiteExecSynthesis` 还需要有限载体、相应的可判定条件、穷尽动作的列表和后备动作。[`anytimeVilleInequality`](../formal/Dao/Analysis/Decision/SequentialDetection.lean) 给的是任一给定有限期限内的界。[总变差与信息量](../formal/Dao/Analysis/Probability/Divergences.lean)也要分开读。`tvDistDpi` 经单形上的基范数收缩得到。`klDivDpi` 另要 `AbsCont p q`，`donskerVaradhanBound` 要 `AbsCont q π` 和正的 `β`。

**学习。** 从[离散关系的形成](../formal/Dao/Learning/Discrete/RelationalGenesis.lean)到[神经表征的限制](../formal/Dao/Learning/Neural/CompressionAndGrokking.lean)，每个结论都依赖具体更新规则。[`EoSHypocoerciveTube`](../formal/Dao/Learning/Neural/EoSHypocoerciveTube.lean) 研究的是替代映射。把结果用在训练系统之前，要交代两者如何对应。现有跨层调用可从 [`Mechanistic`](../formal/Dao/Alignment/Bridges/Mechanistic.lean) 追起。

**对齐。** [旧刹车](../formal/Dao/Alignment/Theory/BrakeReview.lean)在正门槛下，启用后不能靠表决撤销。有一条到期恢复路径，也有一直开启的运行。[另一套治理执行器](../formal/Dao/Alignment/Governance/VoteHandoff.lean)要按会期和席位追问谁还能投。换到[代际交接](design/q14-q15-genesis-and-followability.zh.md#handoff-order)，看得见当前模式，仍可能看不见此刻是否该修订。

到程序这一端，[`runtimePassRefinesKernelViability`](../formal/Dao/Alignment/Runtime/AuditGuard.lean) 要求起点放行，且沿每一步保持放行，所得安全性限于 `AuditSafe ∘ obs`。[`verifiedVerdictWasm_zero_imports`](../formal/Dao/Alignment/Runtime/VerdictWasmModule.lean) 断言发出的字节能解出节号列表，其中没有导入节 `2`。[消费这些字节的例子](../formal/Dao/Test.lean) 还分别要求解码还原和零浮点扫描通过。隔离的[历史证据桥](../formal/Dao/Alignment/OssCommitSplitBridge.lean)保留在 `DaoQuarantined`。

再回到池边。如果你看到过这张图里没有的一步，把它补上。哪一条证明还适用，哪一个旧判断已经错了，谁还来得及改？也可以换到[两块门牌，补一条能让别人重放的记录](design/REASON-IN-USE.zh.md#try)。

---

### 读数一样，差别去了哪里？

在[同读数保差](../formal/Dao/Learning/Neural/ResidualReadout.lean)里，要求同一读数下的差向量逐对原样保留，恰好得到按读数写入增量的表示。换成有限分布，能从额外记录取回多少 KL，见 [WriteTrace](../formal/Dao/Analysis/Probability/WriteTrace.lean)。再问「当事人能否选到该读的那一项」就得交代[何时知道题目](../formal/Dao/Analysis/Decision/DelayedQuestion.lean)和[谁知道搭档的起点](../formal/Dao/Alignment/Theory/LearnedReading.lean)。四个结果在[交班的尺度上](design/REDISCOVERING-CONCEPTS.zh.md#findings)相遇。

<a id="appendix-pillars"></a>
## 附录　四柱检索索引与术语对照

四柱（`P1`–`P4`）用来检索定理。为什么放弃把动力学正交分解为四柱的主张，见[早期审阅](design/formal-spine-review/SPINE-REVIEW.zh.md)。

| 检索柱 | 关注问题 | 核心入口 |
|---|---|---|
| **`P1` 观与盲** | 摘要合并何时致盲、有限日志与参数纤维边界 | [`Observation`](../formal/Dao/Core/Kernel/Observation.lean) · [`FiniteLog`](../formal/Dao/Core/Kernel/FiniteLog.lean) · [`Boundaries`](../formal/Dao/Core/Kernel/Boundaries.lean) · [`SurgicalIntervention`](../formal/Dao/Core/Structure/SurgicalIntervention.lean) |
| **`P2` 存与耗** | 存续核 `Gfp`、耗散预算与干预死线 | [`Fixpoint`](../formal/Dao/Core/Kernel/Fixpoint.lean) · [`JointKernel`](../formal/Dao/Core/Kernel/JointKernel.lean) · [`OrderedScale`](../formal/Dao/Core/Dissipation/OrderedScale.lean) · [`Deadlines`](../formal/Dao/Core/Dissipation/Deadlines.lean) |
| **`P3` 合与阻** | 跨语境反排序、局部一致与全局粘合阻障 | [`OrderAndCycles`](../formal/Dao/Core/Structure/OrderAndCycles.lean) · [`HorizonAtlas`](../formal/Dao/Core/Structure/HorizonAtlas.lean) · [`CoupledWeb`](../formal/Dao/Core/Structure/CoupledWeb.lean) · [`ReservePool`](../formal/Dao/Core/Dissipation/ReservePool.lean) |
| **`P4` 展与开** | 对角化不可尽言、开放位点不静默升级 | [`Openness`](../formal/Dao/Core/Kernel/Openness.lean) · [`CausalCompression`](../formal/Dao/Core/Structure/CausalCompression.lean) · [`CoAlignment`](../formal/Dao/Alignment/Theory/CoAlignment.lean) |

### 术语对照

`Triple` / `ZiCore`（观测单元 / 「子」）· `Closed`（关系封闭）· `FiberSplit`（纤维分裂）· `BestSound`（最大可靠封闭核）· `ViabilityKernel`（存续核）· `KnowsAlways`（当前确知始终安全）· `JointKernel`（联合存续可读核）· `验 ⊭`（同前缀异安危时不能精确认证）· `独 ⊭`（同一动力学容许冲突取向时，单凭它不能决定取舍）。
