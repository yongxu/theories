# 对"这张图"与六层形状的独立审阅

> 2026-12-12，独立读者报告，原样保存。读者：Codex Astra（gpt-6.2-astra，high 档，只读）。任务书要求它来攻，不要附和。被审的是 [`../THE-PICTURE-2026-12-12.zh.md`](../THE-PICTURE-2026-12-12.zh.md)。

---

**A．“理就是能说的话里的子”作为充要定义是假的。** 固定一条判断、它的读者和允许的后续使用，可以问这条判断的有效性是否构成一个可读不变量。这给出一种真正的子。它推不出相邻判断能粘合、引用分层，也会排除已经正确结束且无后继的证明。

**B．多窗的数学成立到“联合读数更细或相等”为止。** 把所有读数装进一个元组，就得到一扇信息完全相同的窗。因此窗的数目连“同”与“多”都区分不了。和谐的数学要从谁能在何时据何信息采取何种行动开始。归档中的三种体制是按标签写入转移律的三个见证。

**C．“零件已有，关键桥仍缺”成立，碎裂清单要改。** `main` 上有从十二字段 `Zi` 到 `Triple` 的映射，有从宏观网到两者的构造，有账本逐字段相等的定理，也有被称为重复的原语之间的等价证明。284、5、11/22 是旧快照的正确读数。用它们说明今天有三份互不相连的子，会把已完成的工作再安排一次。

**D．六层可作阅读次序，不宜作证明的依赖次序。** 我会保留薄单元，在旁边明确列出图册、干预、历史策略、资源、引用层级这些各自需要的结构。尤其要给“怎样选择或生成下一扇窗”留一个有输入、输出和失败条件的位置。定义数、格式数、证明可达率都可能满分，而这个问题仍原封未动。

**E．现在值得写一份小清单，先限制为一条可败的接缝。** 首条用现成的《文》条目“闭蕴破证”。封成同一个面，究竟保住了陈述、依赖集合，还是连证明怎么使用前提都保住了？仓库已有两份同面的证明，足以当场推翻其中最强的一种说法。让这次输赢决定下一行收什么，比先给全库分层更有价值。

**F．两人共同低估的是“谁有权决定哪些差别算数”。** 同样长的视野、同样多的信息、同一份总储量，可以对应完全不同的行动权与损失分配。把 `THEWAY` 缩成“视野取多长”，会删掉现有文本中不能由动力学推出的承诺。类似地，一个系统能长期维持一句话，也没有因此获得那句话关于世界的真值。

以下“读到”指核对了文本、声明和相关证明体，“推断”指我的数学判断或反模型。仓库基线是 `main@8e3648b65f`，新稿按工作区未跟踪文件全文读取。旧依赖统计取自保存的审阅，不冒充本次重测。全程只读，未运行 Lean、cargo、构建或测试，全量检验亦未运行。

## A．把“能说的话”写成一个单元，会得到什么

**读到。** `Triple` 的身可以逐字展开为

\[
s\in\operatorname{body}(T)\quad\Longleftrightarrow\quad
\forall t,\quad s\,(\mathrm{step}\cup\ker q)^*\,t
\ \Longrightarrow\ G(t)\land\mathrm{CanStep}_{P}(t).
\]

可走性用原过程 \(P\) 判断，不能借同纤维的跳跃充数。`ZiCore` 还要给出这样的一个点。身可以横跨许多纤维，处在身里也不保证相同读数在同一动作下有相同的可见后继，后者另叫 `AsWhole`。所以“从外面看是一个”若指身的成员资格可读，成立；若指一根纤维、一个读数或一台封闭的外部机器，就已经多说了。旧 `Zi.ViableBasin` 只用步与守卫，连窗都没用。[Unit.lean 第 40–90 行](<repo-root>/formal/Dao/Core/Unit.lean:40) · [JointKernel.lean 第 42–80 行](<repo-root>/formal/Dao/Core/JointKernel.lean:42) · [ScaleUnit.lean 第 160–193 行](<repo-root>/formal/Dao/Core/ScaleUnit.lean:160)

**一项可以落到现有对象上的定义〔推断〕。** 先固定要保持的判断 \(J=(\Gamma,p,C)\) 和一类合法的后续使用。取状态 \(s\) 为一次具体使用所处的库版本、条目、选定的证明根及其对 \(\Gamma\) 的实例化。过程的动作可取导入、用良型代换实例化、在允许的扩库后重用。窗 \(q(s)\) 是该读者实际取得的公开面、条目标识和公开的实例参数。守卫 \(G_J(s)\) 是在该状态独立复查时，所引证明确实给出运输到此处的那个 \(C\)，并满足已声明的证据要求。这样各项都有对应物。《文》的 telescope 存前提和结论，证明体和回执绑定到 root，公开引用通过 face 和 item。若要谈关于世界的真，还须给 \(\Gamma,C\) 一个模型及满足关系；核的回执只回答判断能否导出。[telescope.rs 第 50–92 行](<repo-root>/wen/crates/daoli-wen-dong/src/telescope.rs:50) · [types.rs 第 5–34 行](<repo-root>/wen/crates/daoli-wen-ti/src/types.rs:5) · [proofs.rs 第 40–95 行](<repo-root>/wen/crates/daoli-wen-dong/src/proofs.rs:40)

最近的真命题于是很短。给定一组使用状态 \(K\)，证明它们都有效且仍可用，对每个允许的后继封闭，对读者无法区分的替换也封闭，则 \(K\subseteq T.\mathrm{body}\)。再给 \(s\in K\) 就得到 `ZiCore`。这正是 `bodyLargest`。它识别的是**一条判断在这个使用制度下可以持续、公开保证的范围**。若先把状态限制为“一切都已验过的对象”，或把四面全塞进 `guard`，得到的则只是让核保持预先输入的条件。[Unit.lean 第 68–79 行](<repo-root>/formal/Dao/Core/Unit.lean:68)

有三个可以分别击败原等号的模型。

1. **身相同，粘合和分层不同。** 取一个状态 `⋆`、一个自环、恒等窗、恒真守卫。`⋆` 在身里。外挂一个有截面的平凡图册，或换成库里的莫比乌斯三环，`Triple` 的每一位都不变，整体截面却从有变无。独立地，把引用层级从低引高的严格不等式换成同级，身也不变。这恰好击中旧定义。salvage 的 `SystemReasonSpec` 允许窗作用在 `Inner`，步作用在另一个 `S`，再独立给 atlas 和两个自然数；`IsSystemReasonable` 的定义体就是四个命题的合取。库也展示了何时粘合**真的**能改变身：必须让局部许可决定本状态实际可走的动作。[ScaleUnit.lean 第 1022 行](<repo-root>/formal/Dao/Core/ScaleUnit.lean:1022) · [MacroUnit.lean 第 130–138 行](<repo-root>/formal/Dao/Core/MacroUnit.lean:130) · `refs/salvage/20261210-pre-v1-0300`，`…/lean/wen-li/WenLi/OperatorFiber.lean` 第 209–262 行。
2. **真证明可以停机。** 若“路”就是证明检查或规约的步骤，一个闭证明在最后一步成功，此时没有下一步。其终态满足“已经证得 \(C\)”，却违反 `CanStep`。给终态添自环可以模拟反复读取，改变的是所研究的过程。反过来，若过程是反复引用，能一直引用的真值条件已经来自检查器及其语义可靠性。证明完成、证明可重用和世界持续满足结论，是三个不同的命题。[LivingUnit.lean 第 60–67 行](<repo-root>/formal/Dao/Core/LivingUnit.lean:60) · [ONE-WEN 第 26–42 行](<repo-root>/docs/design/wen-unification/ONE-WEN.zh.md:26)
3. **局部的种子不足以证明全域可读。** 给一个好状态自己的读数和自环，再在它到不了的另一根纤维放两个守卫值相反的自环状态。好状态仍在身里，守卫却不能经这扇窗全域解码。若“经过每一扇窗都没并掉”是逐层全域条件，就要逐层指定载体与结论的运输，证明 \(C_i\leftrightarrow C_{i+1}\circ q_i\)。库里已有静态两层版本及其满射前提。动力学还更微妙：中层不能形成精确的象，顶层仍可能把那处差异吸收，得到精确的象。[Observation.lean 第 321–337 行](<repo-root>/formal/Dao/Core/Observation.lean:321) · [ScaleUnit.lean 第 681、718 行](<repo-root>/formal/Dao/Core/ScaleUnit.lean:681)

**“只有成、展”还缺一个生成性陈述。** 要谈完备性，得先独立规定可生成的判断、初始材料和推导规则，并说明代换、切消或引理应用如何实现。只会对既有读数做后处理的封装，永远分不开原来同读数的一对。能分开的新探针必须能接触旧读数之外的东西。库里的 `DynamicFiberSplit` 的确要求交进 `probe` **以及**它对目标正确的证明。另有一个用词分叉值得现在就定下来：既有 C9 的“展”是打开已封的条目、读回下层轨迹；新稿的“展”是取得更细的新观察。取回曾保存的证明和发明能区分两个世界的测量，输入条件不同。统一生成定理或两种展的等价桥，**not found in what was read**。[Openness.lean 第 578、665 行](<repo-root>/formal/Dao/Core/Openness.lean:578) · [C9 的原定义](<repo-root>/docs/design/wen-unification/KERNEL-0-PLAN.zh.md:87) · [新稿第 84–91 行](<repo-root>/docs/design/direction-review/THE-PICTURE-2026-12-12.zh.md:84)

## B．和的命题应当让谁赢、在什么时候赢

**读到。** 对同一载体上同时可取得的读数，\(\ker\langle q_i\rangle=\bigcap_i\ker q_i\)。重复一扇窗时交集不变。要严格变细，须给一对原来同读、现在异读的状态；要对共享底座有用，还须这对状态在目标上异值。`intersubjectiveJointMirrorRestoresSharedBase` 把联合纤维上 `SharedBase` 封闭列为假设，证明借它分开两个已给见证，最后一个合取直接返回这个假设。`isolatedSilosFailSharedBase` 的结论是两位读者各自没有精确证书，陈述中没有一次抽取资源的动作。另一个漂亮的 iff 表明存在跨语境保活的**总预序**恰当各状态的存活语境剖面嵌套；其中没有价格、效率最优或“必然杀死一方”。[IntersubjectiveField.lean 第 397–444 行](<repo-root>/formal/Dao/Core/IntersubjectiveField.lean:397) · [二位布尔见证，第 448 行](<repo-root>/formal/Dao/Core/IntersubjectiveField.lean:448) · [Composition.lean 第 333–362 行](<repo-root>/formal/Dao/Core/Composition.lean:333)

**两个反例〔推断〕。** 把两个传感器的输出串成一个有序对，物理系统、可解码命题和可实行策略都可以完全不变，按窗数却从“多”变成“同”。再取两个互不通信的行动者，各自看到自己必须按下的按钮，各自按对，公共储备恒定。没有回路，仍可无限安全运行。把目标换成两人都必须按出对方的私有位，联合元组依然无盲区，同一通信结构却不能完成任务。**信息合在某处足够**和**持有行动权的人及时知道该做什么**之间的距离，就是这里应当研究的量。

**归档证到了哪里。** `archive/v1-final` 的 `…/lean/harmony-aesthetics/HarmonyAesthetics/HarmonyCore.lean` 第 472–505 行先枚举 `luan/tong/he`，再按标签让储备每步减一、把多样性设为一、或把多样性至少设为二并打开 `openBit`。后面的轨迹归纳是有效的，但没有从网络参数推出标签。相邻的 `HarmonyPhaseTransitions.lean` 第 105–149 行证明具体双声部耦合维持**总储量上界**，也不能直接充作共享储备保持**下界**。`EntrainmentAndCraftPhase.lean` 第 36–48 行证明仿射相位差递推的闭式，声明允许 \(\Delta=0\)。这三个结论没有共用一个消息、动作和收支过程。现有合成实验也留下了分界：静态嵌套环境中两者存活率同为 1，`Tong` 效用较高；极端过载时 `Toothed_He` 存活率为 0。它是合成模型上的负结果，值得带入清单。[PEW1 结果第 7–15 行](<repo-root>/empirical/synthetic/polyphonic-ecosystem-and-walls-lab/RESULTS.md:7)

**一个足够小、但会输的定理〔提案〕。** 固定有限世界集、一个不可逆的决定时刻、一名有行动权的接收者及一个候选通信协议。令 \(h(w)\) 是**决定前实际送达**的本地历史，\(A(w)\) 是在世界 \(w\) 中能达到指定目标且全程守住资源底线的动作集，计入协议每一步的费用。一次决定有如下精确判据：

\[
\exists\pi\ \forall w,\ \pi(h(w))\in A(w)
\quad\Longleftrightarrow\quad
\forall r\in\operatorname{im}h,\quad
\bigcap_{w:h(w)=r} A(w)\ne\varnothing .
\]

有限可枚举时，右向左只须在每格选一个共同动作。实验一个机制的办法是固定世界、目标和资源更新，只改变消息何时到、花多少；从更新律算出两边，并展示决策边界。及时且便宜的一位使原来不相容的动作要求变得可实现；迟一拍没有改变决定时的信息格；太贵则让本来可行的动作失去余量。如果多个人分别行动，必须求**同一族**本地策略 \(\pi_i(h_i)\) 使联合动作在每个世界都可行，用全知接收者的元组替代它们会给出错误的充分条件。

一次决定的 iff 是信息集上的一致选择。多步单控制者版本属于不完全信息安全博弈的知识集构造，分散行动属于团队决策。`main` 自己已有历史策略与安全获胜信念的 iff，还有渔场在第一网与第二网送达一位信息的正反对照。宏观网另有 `PooledBudget` 和 `LocalStepsGlue`，量化的是本状态的可行动作，尚没有消息到达史。可争取的贡献是**在同一个去中心化机制中算出可达到的时延—资源界，并给出两侧的失败见证**。这个整合定理，**not found in what was read**。[Synthesis.lean 第 1943、2154 行](<repo-root>/formal/Dao/Analysis/Synthesis.lean:1943) · [LandedCatch.lean 第 417 行](<repo-root>/formal/Dao/Core/LandedCatch.lean:417) · [MacroUnit.lean 第 224–248 行](<repo-root>/formal/Dao/Core/MacroUnit.lean:224) · [Chatterjee 等，不完全信息博弈](https://arxiv.org/abs/0706.2619) · [分散信息下的团队决策](https://doi.org/10.1137/14096534X)

## C．补记中逐项需要更正的地方

| 新稿的诊断 | 对照 `main` 的结果 |
|---|---|
| 三份互不相连的子；149 行、2,279 行、十二忘九 | **行数和字段数对，关系叙述错。** 149 和 2,279 是文件长度。`ofZi Z := ⟨Z.toProcess,Z.horizon,Z.guard⟩` 就是遗忘映射；同文件还证明旧 basin 等于这三个字段中过程、守卫的时间核，并给出旧 basin 有点而联合核为空的例。`FramedWeb` 直接扩展 `CoupledZiWeb`，既构造 `gluedZi` 又构造 `triple W g`，`webMacroBody` 证明身下降，`exchangeCore` 给出字面上的种子。把这些对象合并成同一记录，反而会藏掉这个反例。[Unit.lean 第 101–138 行](<repo-root>/formal/Dao/Core/Unit.lean:101) · [MacroUnit.lean 第 115、156、188 行](<repo-root>/formal/Dao/Core/MacroUnit.lean:115) · [同文件第 362 行](<repo-root>/formal/Dao/Core/MacroUnit.lean:362) |
| 可达性 5+、商动力学 4、写隔离 3、账本 2，彼此无等价 | **旧审阅统计的是表示家族。** `closureStepIffReach` 已接通两种反身可达；`WriteReach` 与 `EdgeReach` 则都要求至少一条边，对无边单点不能直接认作反身可达。全局动作商的 iff 直接调用 `realizedQuotientExistsIff`，`DynamicXiang` 的反向也实际调用它。写隔离有实质类型差异：干预和被动步比较、和原状态比较、两个动作的读写足迹不相交，是不同的契约。账本已有 `macroLedgerIsPooled`，把步、储、供、取四项逐一以 `rfl` 对上。[JointKernel.lean 第 599 行](<repo-root>/formal/Dao/Core/JointKernel.lean:599) · [Observation.lean 第 716 行](<repo-root>/formal/Dao/Core/Observation.lean:716) · [Composition.lean 第 581 行](<repo-root>/formal/Dao/Core/Composition.lean:581) · [SurgicalIntervention.lean 第 69、109 行](<repo-root>/formal/Dao/Core/SurgicalIntervention.lean:69) · [ScaleUnit.lean 第 462 行](<repo-root>/formal/Dao/Core/ScaleUnit.lean:462) · [MacroUnit.lean 第 461 行](<repo-root>/formal/Dao/Core/MacroUnit.lean:461) |
| 284 个分量，只有 5 个跨模块，11/22 没上层使用 | **作为“审阅时”的历史引文准确。** 同一张表还有 784 次跨模块定理引用，最大分量含 1,290 条；五是跨模块的**分量数**。今天 `formal/Dao/Core/` 下有 32 个 `.lean` 文件。晚间复核的 144 条公开陈述中，证明接核由 11 条增至 15 条；这是另一个分母。今天的全图分量数，**not found in what was read**。[初审统计第 35–49 行](<repo-root>/docs/design/formal-spine-review/SPINE-REVIEW.zh.md:35) · [晚间统计第 148–168 行](<repo-root>/docs/design/formal-spine-review/rank13-classification.zh.md:148) |
| 理、字没有对象 | **对完整的拟议语义成立，对已有表示说重了。** `ParentLawEntry` 是目录元数据；原生《文》有带签名、隐藏证明体、面、根和层级的实际律条目。`DynamicXiang` 已经正好打包投影、微观步、约化步和交换律；`PartialOp` 另打包有前置条件的提议；引擎有 `FullGlyphDelta`。把这些解释接到**同一个字的实际运行与所声称保留的谓词**的桥，**not found in what was read**。读法和实现的差距也有两套分母：路线表记原生 541 条律中 539 条纯理经双核，旧展开器 256 条中 82 条保真、174 条已标未形式化。[原生“闭蕴破证”第 144 行](<repo-root>/wen/wen-native/01_c1_four_laws.wenz:144) · [ParentLawEntry](<repo-root>/formal/Dao/Core/SituationOperator.lean:890) · [DynamicXiang](<repo-root>/formal/Dao/Core/ScaleUnit.lean:449) · [PartialOp](<repo-root>/formal/Dao/Core/CoproductAndCovering.lean:965) · [FullGlyphDelta](<repo-root>/wen/crates/daoli-seed/src/sealed_slab.rs:914) · [路线表第 28–33 行](<repo-root>/docs/design/wen-unification/ROUTE.zh.md:28) |
| 成没有，展有 | **各有半件，且半件不同。** `Yun::close` 实际把工作区封成候选单元；Lean 的 `CompositeSeal` 已能证明碰撞时不可恢复。任意有限迹封成可重用宏步、且替换后保住指定判断的一般语义定理，**not found in what was read**。展则已有从给定可靠探针构造新阶段的证明。把上述 `close` 称为一般定理，或把给定探针称为发现探针，都不成立。[yun.rs 第 74 行](<repo-root>/wen/crates/daoli-wen-ti/src/yun.rs:74) · [CompoundDynamics.lean 第 429–446 行](<repo-root>/formal/Dao/Core/CompoundDynamics.lean:429) · [Openness.lean 第 665 行](<repo-root>/formal/Dao/Core/Openness.lean:665) |
| M1–M14 多数未做；生命、和、退化、智慧散在五六处 | **十四个编号对，“未做”得拆成原猜想、修正版、专项和副本清理。** M1、M2 原有；M3 已有带容许类及稳定性条件的精确范围，副本没有一并清掉；M5 已落为 `localExactKernelIff`；M7 落的是随时间变的包络；M14 有专项桥，旧陈述仍有差距。现在还有 `LivingUnit`、`LosableUnit`、宿主耗竭、历史策略及 Analysis 的小增益结果。总纲里“含起点且一直运行的子尚待落库”也已过时。“完整智慧环”与这些结果之间的证明，**not found in what was read**。[M1–M14 原表](<repo-root>/docs/design/formal-spine-review/SPINE-REVIEW.zh.md:169) · [实际落库记录](<repo-root>/docs/design/formal-spine-review/SPINE-REVIEW.zh.md:873) · [M7 与手术商专项](<repo-root>/docs/design/formal-spine-review/rank13-classification.zh.md:152) · [水池的子](<repo-root>/formal/Dao/Core/LosableUnit.lean:234) · [宿主耗竭](<repo-root>/formal/Dao/Core/ImpermanentBecoming.lean:734) · [小增益](<repo-root>/formal/Dao/Analysis/Operational.lean:1073) |

还有一处会直接影响是否从 salvage 移植。`SeedMachine.lean` 的信息不增定理排除了联合观察窗、手术干预、经验帧及若干换窗操作，并要求前后解释相容。它给出受限语言片段上的数据处理律。它不能替现有 Rust 引擎的每个字证明 delta 对纤维变化的描述正确。现实现的一条路径根据显式分裂标记、细化标记和块数给极性；两个块数相同的划分仍可能互不细化。例如四个状态由“按第一位分块”换成“按第二位分块”，一个区别消失，另一个区别出现。这个例子适合查格式能表达什么；单从这段分支不能断言该输入在完整引擎中一定可达。[ops/mod.rs 第 1010–1032 行](<repo-root>/wen/crates/daoli-seed/src/ops/mod.rs:1010) · `refs/salvage/20261210-pre-v1-0300`，`…/lean/wen-li/WenLi/SeedMachine.lean` 第 1098–1119、1195 行。

## D．六层中最该改的是依赖方向

我会保留原来的第 0 层为薄的 `Process + window + guard`，让每条定理只索取自己使用的数据。资源结论索取有单位的账户和收支律，粘合索取覆盖、限制和局部许可，干预索取写入语义，策略索取可见历史和行动权，对角论证索取能编码什么、在哪一层解释的条件。**聚焦的交集恒等式**应上移到观察母律；**小增益**留在有定量结构的理论中；**和**是这些结构作用于同一决策的应用。给每个纯观察对象填零账本，虽然可以把定义数减到一，却无法说明哪条结论真的依赖资源。[ScaleUnit 的账本约束](<repo-root>/formal/Dao/Core/ScaleUnit.lean:160) · [宏观网三个各异的前提](<repo-root>/formal/Dao/Core/MacroUnit.lean:217)

在原第 2、3 层之间要补的是**接口和解释**。封一条证明之前已经要知道什么是境、结论和可引用的签名；声称封装不损失，要说明对哪个读者、哪类查询或替换不损失。反过来，判定两条理能否串接，要给出前一条输出如何满足后一条前提的代换，必要时还要给出资源相加和作用域条件。先有这些带类型的边，才谈由成、展构造什么。《文》可以横贯数层，前提是写下的句子、检查目标、执行步与所说的状态变换有可比较的解释。`ONE-WEN` 自己已明确区分前提语境、世界状态和观察窗，甚至区分当前纤维与沿历史得到的信念。新图抹去这些区别，较已有设计倒退了一步。[ONE-WEN 第 54–67 行](<repo-root>/docs/design/wen-unification/ONE-WEN.zh.md:54) · [同稿关于信念和期限](<repo-root>/docs/design/wen-unification/ONE-WEN.zh.md:177)

生成还需要一个能独立失败的问题：给定可取得的观察、可实行的干预、搜索资源与期限，系统能否找到一个足以改变行动的探针或宏观窗？预先交进可靠探针、宏观窗、全局许可或好制度，再证明它们的后果，正是 9–10 日把原问题移到等号左边的做法。经验辨认也要能反过来否决第 4 层所选的窗、底线和时间尺度，否则每遇败例都可以事后改“境”。[TURNS 第 59–78 行](<repo-root>/docs/design/direction-review/TURNS-2026-12-12.zh.md:59) · [较早全景已提出的局域、耗散与干预约束](<repo-root>/docs/design/operator-fiber-full-picture/FULL-PICTURE.zh.md:61)

**五项计数各能查什么。** 单元份数和概念份数能找重复，不能判断两个表示是否忠实。每字一个 Lean 对象能查词表覆盖，一个没有语义的枚举也能满分。一种记录格式能查交换便利性，统一删掉证明根也能满分。第 4 层到母律的证明路径最有用，它能揭穿“这里调用了母律”这类具体的假说，但附带一个无关合取也能造出路径。强检查应当比较**同一个原子结论**在干预前后的值，要求从本例的数据推出母律的关键前提，并给出反向传输失败的见证。若两个结论各靠各的前提，把它们合写后哪怕每个前提都有反模型，也没有证明机制相连。12 月 11 日的审阅已实际辨过这两类误判。[新稿的五项检查](<repo-root>/docs/design/direction-review/THE-PICTURE-2026-12-12.zh.md:118) · [SPINE §9.6](<repo-root>/docs/design/formal-spine-review/SPINE-REVIEW.zh.md:497)

## E．第一张清单应该允许第一行就输

每行只需写清六件事：**原问题；带量词的候选陈述；现成声明及版本；输入中已经给了什么；桥实际保留什么；哪一个具体结果会让这一行撤回。** “复用”“改证为特例”“只存在遗忘映射”“归档反例”“待证”“已有反例”要能成为不同结论。归档的 `HarmonyCore` 可以立即作为“按定义分型”的对照保存；salvage 的四面合取可以作为独立性对照保存。两者都无需先恢复为母律。

**第一行我选“闭蕴破证”的封装。** 固定两份已写好的证明 \(p_A,p_B\)，事先指定三个读数。源码里的预期是：

| 封装后问什么 | 同一个面是否够用 | 已有的判错材料 |
|---|---|---|
| 公开陈述是否相同 | 这一对相同 | 同 face、不同 root |
| 各合取支最终用到的前提集合是否相同 | 这一对相同；推广到任意同面证明仍待证 | 两份证明的 `all` 集合相同 |
| 前提是直接使用还是经过共享子证明，回执属于哪根 | **面不够** | 使用位置不同；交换根后证据应被拒绝 |

这些是我**读到的夹具与断言**，没有运行。它给新图一条很好的分界：成可以对“公开说了什么”保真，同时对“怎么证的”有损；按根开还可以取回所存的路。若一种格式把二者都标为“完整保留”，已有见证会让它输。若只保住第一行，却宣称完成了“证、懂、说”三者的封装，也会输。既有计划 1.4 和 5.2 已要求同一记录能重放问答与执行，并接受“只能作讲法”的结果，可以接着用。[同面双根，第 67–100 行](<repo-root>/wen/crates/daoli-wen-dong/tests/two_roots_one_face.rs:67) · [各支依赖与换根拒绝，第 114–151 行](<repo-root>/wen/crates/daoli-wen-dong/tests/two_roots_one_face.rs:114) · [KERNEL-0-PLAN 第 114 行](<repo-root>/docs/design/wen-unification/KERNEL-0-PLAN.zh.md:114)

## F．“对整体好”的反例，比再添一个层次重要

形式稿第 55 行说，离开核是不可逆的，核外状态终将越线。**这个量词错了。** 取状态 \(s\) 有两个后继：一个安全吸收态，一个破线态。\(s\) 在全称存续核外，选安全后继却可以永不破线，还能进入核。库里的 `noExit` 证明的是从核内沿同一过程的步始终在核内。真正的“太晚”要说可用行动及其所有后继，或像渔场那样，证明此后已没有一条对两种历史都有效的策略。同理，快变量的吸引域和慢变量的核往往在不同空间；要断言前者落在后者之外，须先给一个联合状态空间、投影、容许起点和运行时间，才能比较两个集合。[FORMAL-SHAPE 第 53–59、83–95 行](<repo-root>/docs/design/direction-review/FORMAL-SHAPE-2026-12-12.zh.md:53) · [MarginTransfer.noExit](<repo-root>/formal/Dao/Core/MarginTransfer.lean:59) · [LandedCatch 的策略量词](<repo-root>/formal/Dao/Core/LandedCatch.lean:210)

最后固定同一段无限视野。把两人的储备从 \((1,1)\) 变为 \((2,0)\)，守“总储备至少二”的单元始终安全，守“每人至少一”的单元当步失败。再精确的联合窗也只会把这件事看得更清楚。它不能决定谁可替第二个人同意这次交换。`THEWAY` 明写了不可逆代价由谁承担、不支配以及个人能动性。这里应允许项目得到一个重要而尖锐的结论：**在明确了谁的线、谁的读数和谁的行动之后，可以推导出相容的范围，也可以证明这个范围为空。** 若六层图预先要求每个处境最终都落在一个共同的“和”里，它就失去了表达后一种发现的能力。[THEWAY 第 11–17、44–47 行](<repo-root>/THEWAY.md:11)
