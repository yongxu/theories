# 形式数学核

<a id="形式数学最小核最小双核与建设性综合层"></a>
<a id="1-最小双核架构"></a>

[English](KERNEL.md) · [首页](../README.md) · [全景总览](README.md) · **形式数学核** · [形式主干总图](../formal/README.md) · [自动模块总表](../formal/INDEX.md) · [对齐总账](LOOP.md) · [历史组件](../history/README.md) · [检验](../empirical/TESTS.zh.md)

> 这是一部十章的自足数学专论，沿一条经 Lean 4 核验的**条件性**形式主干展开：从一座水池的读数出发，走过不动点、同一条算子与它在有人选择时的样子、眼下成立的事从何而来、把区域从一个系统带回另一个系统的映射、信念过滤与时限、跨尺度递归闭合、多智能体粘合阻障、精确—近似—随机态射塔、作为保守扩展的开放修订，最后落到对齐实例、经典数学对应与诚实边界。它**不是**包罗万象的理论，也**不**声称已解决现实对齐问题；每一条定理都只在显式前提成立时生效，前提是否符合现场须另行核验（`验 ⊭`、`独 ⊭`）。模块与公理范围见[自动索引](../formal/INDEX.md)，构建见[使用说明](../formal/README.md)。

---

<a id="ch1-one-unit"></a>
## 1. 从一个单元开始

池面看上去正在退水。明天会干吗？

在[这座水池](../formal/Dao/Core/Models/LosableUnit.lean)里，高水位和低水位来回交替，都显示「稳定」。另有两种状态，都显示「水位下降」。`ebb` 能回到低水位，也能直接干涸。`lull` 却只有一步，回到高水位。干涸时显示「已空」，从此没有下一步。

把故事写成 [`Triple`](../formal/Dao/Core/Kernel/Unit.lean)，只需说清三件事：

- **过程** `P.step s a t` 说在状态 `s` 采取动作 `a` 可能到达 `t`。同一个动作可以有几种结果。
- **观察窗** `q s` 给出此刻的读数。外层过程 `outer` 允许一个读数走到另一个读数，只要底下有一对状态能这样走。
- **守卫** `G s` 写明要守住什么。这里要求池中还有水。要一直走下去，另需 `CanStep P s`，即至少有一步可走。两者合起来叫 `liveGuard`。

我们要找的「身」`body` 是满足活守卫、沿每个可能的步都留在其中、换成同读数的任一状态也仍在其中的最大区域。交出一个起点和它属于身的证明，才得到 `ZiCore`。水池的身恰好是高、低两个状态。`lull` 自己永远有水，却与可能干涸的 `ebb` 同读，因此进不了身。

**只看读数，能重放哪些轨迹？** 要求对每个微观起点、每串有限动作和每个终读数，外层能这样走，当且仅当底下从这个起点出发也能按同一串动作走到这个读数。[`projectionExactIff`](../formal/Dao/Core/Kernel/Unfolding.lean) 把它化为两件事：每一步都能投影，且每个外层步都能从起点读数的每个代表提升。`outer` 的构造已给出投影；后一项正是 [`liftIffExactStep`](../formal/Dao/Core/Kernel/Unit.lean) 中的 `FiberLift`，在单元上叫 `AsWhole`。从 `lull` 出发，一步到「稳定」两边都行，一步到「已空」却只有外层允许。比较两段给定的经过时，[`relatedUntil`](../formal/Dao/Core/Kernel/Unfolding.lean) 则说：起点对得上，每一步都保持这种对应，到此为止都对得上时动作也配合，那么直到最后一步都对得上。怎样算对得上，可以随步数而变。

**如果只问身在哪里，还必须重放所有轨迹吗？** 假定 `G s ↔ g (q s)`。令 `K` 是所有能沿外层每条有限轨迹一直守住 `g` 且总有下一步的读数。[`Triple.outerExactIff`](../formal/Dao/Core/Kernel/Unit.lean) 给出恰好的充要条件：

> 对每个 `s`，`s` 属于身当且仅当 `q s` 属于 `K`。这成立，当且仅当对每个被 `K` 收下的读数，底下每个状态都确实能走一步。

从身推向外层只需守卫能向外传（`bodyToOuter`）；反过来，`K` 拉回的区域天然沿步保持、在同读数下闭合，只需底下各状态至少有一步可走，动作和落点可以不同。旧入口 `bodyIffOuter` 从更强的 `AsWhole` 推出它。

原池失败于 `AsWhole`，却仍满足 `outerExactIff`。再把 `lull → high` 换成 `ebb → lull`：现在退水时连「还能不能走」都看不出来，可退水早因可能干涸被 `K` 排除了，稳定循环仍在，五个状态忽略边方向后仍连成一片。这个变体由 [`exactDespiteHiddenStop`](../formal/Dao/Core/Models/LosableUnit.lean) 验证。反过来，若一个自环和一个死状态共用外层**收下**的读数，就会误判，见 [`observedLiveNotJointLive`](../formal/Dao/Core/Kernel/JointKernel.lean)。

---

<a id="ch2-closure-principle"></a>
<a id="quotient-blindness"></a>
## 2. 读数合并了什么

[`Closed R P`](../formal/Dao/Core/Kernel/Observation.lean) 要求从 `R x y` 与 `P x` 推出 `P y`。若 `R` 是「读数相同」，两边可以互换。回到原池，问从这里出发是否无论怎样走池中始终有水：`lull` 与 `ebb` 读数相同，前者始终有水，后者可以干涸。这一对构成 `FiberSplit`，足以排除任何只凭当下读数、既可靠又完整的判断。一般的有向关系只给单向约束。

- **补消息。** [`FiniteReading.solve`](../formal/Dao/Core/Kernel/FiniteReading.lean) 在所列行上为真假问题给出一对同读异答的行，或一套逐行答对、对未见读数不作答的程序。`extraIff` 说明额外消息恰须分开哪些对。试着[补上作者漏掉的一行](notes/REASON-IN-USE.zh.md#try)。
- **继续推演。** 给定确定的更新 `next` 和为每个读数选好代表的截面，存在直接更新读数的商函数，当且仅当同读数遇同一动作后仍同读（[`realizedQuotientExistsIff`](../formal/Dao/Core/Kernel/Observation.lean)）。若两种更新都不读另一分量，`unreadCourse` 另需相同初始份额、规则与读取时序，才推出两者始终相同。
- **追问成功的代价。** [`leastOfRoom`](../formal/Dao/Core/Kernel/Observation.lean) 假设被计入的各项全不降且至少一项上升就算更优。若任一其余项还能取得更低的可行值就有上述改进（`Room`），那么没有更优可行替代的结果，在每个其余项上都已低到不能再低。`lockedStays` 另需规则预序、`Raises`、`ReadsShare`、偏好向上封闭及锁定已经发生，才能推出锁定保持。
- **验 ⊭（有限日志）。** 固定容许轨迹类与时刻。若此刻前缀相同，此后一条安全、一条不安全，从不误报的警报就会漏过坏轨迹。在安全性对双重否定稳定时，[`exactRange`](../formal/Dao/Core/Kernel/FiniteLog.lean) 给出精确前缀证书存在的充要条件——即没有这样的分裂（`splitPassesBad`）。此处证书是 `Q → Prop`，可执行警报还需另行构造。
- **不设截止期的可修订猜测（[`FiniteLog`](../formal/Dao/Core/Kernel/FiniteLog.lean) §5–6）。** 若放宽为允许在无截止期下反复修正读前缀的猜测（`EventuallyCorrect`），把「从不报警」（`NeverAlarm`）改成「最终不再报警」（`EventuallyQuiet`）仍会触发对角反例：对任何猜测规则，[`defeatsGuessOfOppositeTails`](../formal/Dao/Core/Kernel/FiniteLog.lean) / [`eventuallyQuietDefeatsGuess`](../formal/Dao/Core/Kernel/FiniteLog.lean) 都能构造一条让它永远无法最终稳定答对的流（仅靠「至今静默」`quietSoFar` 对所有流都最终答对则隐含受限排中律 `LPO`，见 `quietSoFarCorrectIff`）。[`eventuallyCorrectIffRefutable`](../formal/Dao/Core/Kernel/FiniteLog.lean) 进一步给出建设性的精确充要刻画：在容许流类 `D` 上存在一条可修订规则对每条流最终答对，当且仅当存在一套可持久驳回的双边编号前缀测试（`PermanentRejection`），使正确答数的某条假设永远不被驳回、而错误答数的每条假设都在有限步内被驳回（`SeparatesAnswers`）——无需假定 `P` 可判定，也无需知道最后一次改错的时刻上界。

一串读数从第 0 项取到第 `T` 项，两头都算。[`streamPrefixEqOfAgree` / `agreeOfStreamPrefix`](../formal/Dao/Core/Kernel/FiniteLog.lean) 把逐项同读和前缀相等接起来。[有期限的监控器](../formal/Dao/Core/Dissipation/Deadlines.lean)在每个较早时刻都用 `soundAlarmPassesMate`；只要读数一直与合格运行相同，警报就必须沉默，[`noGreenLightFromAgreement`](../formal/Dao/Core/Dissipation/Deadlines.lean) 给这份沉默的判词是「未定」。

<a id="information"></a>

**读数相同还能差多少？** [有限情形的信息缺口](../formal/Dao/Analysis/Decision/InformationGap.lean)把同答接到概率上：固定先验，给定来源后独立产生消息与待问结果。同一消息下所有正概率来源给出相同结果分布，当且仅当消息保住了关于结果的全部互信息，也当且仅当任意两项按结果计酬的选择都不损失最优收益。逐一拿有限后续的答案来问，且消息确定、来源满支撑时，回到 `ExactSummary`；删去满支撑，零概率来源在精确同答里仍可能要紧。[未来证据](../formal/Dao/Analysis/Decision/FutureEvidence.lean)进一步把选择放在下一次取样之前：固定两种解释、完整记录和交接方法，后来者少收到的平均对数证据可拆成选实验的损失与交接的损失，只看末端分布分不出两者（见 [`sameDelivery` 与保存反例](notes/INFORMATION-AND-TIME.zh.md#integration)）。

**同一组检验，换到文字这一边。** 上面问两个处境何时不必分开，[`alikeIffReplaceable`](../formal/Dao/Core/Kernel/Expression.lean#L70) 问两段文何时不必分开。不论读者处在什么处境、后面接什么都同答，恰好等于在任何一篇里都能互换。顺着定义往下追若总能追到根，都从头往下一个字一个字读、守同样的定义、对根的看法又一致的读者，对一切篇章都一致（[`sharedVocabulary`](../formal/Dao/Core/Structure/Vocabulary.lean#L136)）。加上概率，只要听者没有把会发生的事当成绝不可能，他的平均意外就恰好分成世界未定、话里漏掉、听者读错三项（[`threeParts`](../formal/Dao/Analysis/Decision/ListenerLoss.lean#L83)）。这几件事合起来怎样说明理解、压缩、语言和智能，见[《什么是智能》第 2 节](papers/what-is-intelligence-and-why-neural-networks-work/paper-zh.md#one-account)。

<a id="param-indep-not-entails"></a>

**独 ⊭（律义之界）。** 保持动力学 `d`，换一个评价参数 `v`。若律在此成立且换参后仍成立，而另一参数使目标失败，这条律就推不出目标。目标也依赖 `d` 时，反例须落在同一个 `d` 上。见 [`paramIndepIffClosed` 与 `ParamIndep.notEntailsDep`](../formal/Dao/Core/Kernel/Boundaries.lean)。

---

<a id="ch3-genesis-persistence"></a>
<a id="dissipative-open"></a>
## 3. 一步怎样推到以后

要证明池水不会干，不必列出每个明天。找一片含起点的区域，证明里面都有水，且任一步都留在其中。高、低两态组成的环就是这样的证书。

[`Fixpoint`](../formal/Dao/Core/Kernel/Fixpoint.lean) 把这一论证写成不动点：`Box R K x` 表示每个 `R` 后继都在 `K` 里。对保序算子 `F`，`Gfp F` 收下某个满足 `K ⊆ F K` 的区域中的点，`Lfp F` 收下所有满足 `F K ⊆ K` 的区域共有的点，无需假定状态有限。

- 取 `F K x = G x ∧ Box R K x`，令 `R` 忘掉动作标签只看一步可达。`gfpStepViability` 与 `kernelIffGfp` 给出 `ViabilityKernel P G`：沿任意有限轨迹（含空轨迹），终点都满足 `G`。死状态也可能满足它；若要求持续可走，须像第一章那样把 `CanStep` 写进守卫。
- 若 `g T` 属于 `Lfp (Box R)`，[`lfpBoxNonrecurrent`](../formal/Dao/Core/Kernel/Fixpoint.lean) 排除如下重现：从每个 `N ≥ T` 出发，`g N` 都能沿 `R` 到达序列中某个更晚的项（甚至排除每项存在套在双重否定下的版本）。用到耗用上时，须先说明哪一种减少算一步（见[第六章](#ch6-larger-units)）。

**同一条闭性算子 `BestSound`。** 给定须保持的关系 `R` 与容许区域 `T`，[`BestSound R T`](../formal/Dao/Core/Kernel/Fixpoint.lean) 是在 `T` 内沿 `R` 封闭的最大区域。下列六个常用对象都是它的特例。其中关于一个单元的四个，由[第四章](#ch4-one-operator)的 `oneOperator` 合成一条定理：

| 沿什么关系保持 | 必须留在哪里 | 得到什么 |
|---|---|---|
| `step`（忘动作标签） | 守卫 `G` | [`ViabilityKernel P G`](../formal/Dao/Core/Kernel/Fixpoint.lean) |
| `Ker q`（读数相同） | `ViabilityKernel P G` | [`KnowsAlways P q G`](../formal/Dao/Core/Kernel/JointKernel.lean) |
| `step` | `KnowsAlways P q G` | 每次走完仍确知能一直守住 |
| `step ∪ Ker q` | `G` | [`JointKernel P q G`](../formal/Dao/Core/Kernel/JointKernel.lean) |
| `step ∪ Ker q` | `G ∧ CanStep P` | [`Triple.body`](../formal/Dao/Core/Kernel/Unit.lean) |
| 一对状态同输入同步走一步 | 当下对指定问题同答 | [`Continuation.Same`](../formal/Dao/Core/Kernel/Continuation.lean) |

最后一行把一对状态当作一个点。`sameIffBestSound` 将「所有有限后续都同答」化回「当下同答且同步一步仍能保持」。在[投票交接](../formal/Dao/Alignment/Governance/VoteHandoff.lean)中，先收甲或乙各一票，当下都不足两票；同添乙票，前者够票，后者重复——同答到现在，不保证同答到下一封信。

**公理与隔离核验范围。** [正式驱动](../formal/Dao/Test/Axioms.lean) 按声明所属模块调用[共享审计](../formal/Dao/Test/Audit.lean)。[策略文件](../formal/layers.toml)指定的严格层要求空公理集 `#[]`，生成的 `.injEq` 亦无豁免。[隔离构建](../formal/core-isolated/lakefile.toml)另查无 Mathlib 依赖。第二内核 `nanoda_bin` 回执——[v1](../empirical/mirror/nanoda-receipts-v1/README.md)（`10/10`，`41,449` decls）、[v2](../empirical/mirror/nanoda-receipts-v2/README.md)（`15/15`，`8,771` decls，`perm=[]`；跨 v1+v2 共 `24` 个唯一 Dao 模块）、[v3](../empirical/mirror/nanoda-receipts-v3/README.md)（对齐[模块总表](../formal/INDEX.md#summary)与 [`strict_module_receipts.json`](../empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json)：共 <!-- auto:nanoda_v3_total -->305<!-- /auto:nanoda_v3_total --> 条回执条目，<!-- auto:nanoda_v3_verified -->301<!-- /auto:nanoda_v3_verified --> `VERIFIED` + <!-- auto:nanoda_v3_import_only -->4<!-- /auto:nanoda_v3_import_only --> `IMPORT_ONLY`，覆盖全部 <!-- auto:strict_zero_ax -->274<!-- /auto:strict_zero_ax --> 个严格零公理模块〔<!-- auto:nanoda_v3_strict_verified -->271<!-- /auto:nanoda_v3_strict_verified --> `VERIFIED` + <!-- auto:nanoda_v3_strict_import_only -->3<!-- /auto:nanoda_v3_strict_import_only --> `IMPORT_ONLY`〕与全部 <!-- auto:spine_count -->83<!-- /auto:spine_count --> 个活跃 `spine` 模块〔<!-- auto:nanoda_v3_spine_verified -->79<!-- /auto:nanoda_v3_spine_verified --> `VERIFIED` + <!-- auto:nanoda_v3_spine_import_only -->4<!-- /auto:nanoda_v3_spine_import_only --> `IMPORT_ONLY`〕；当前有效/过期标记及严格/Mathlib 明细见[模块总表](../formal/INDEX.md#summary)；每条回执连同传递导入绑定，改动模块或其依赖即令相应回执过期，未列入的 Mathlib 扩展模块无回执）及独立的 [Wen/`GeneralCorpus` 第四核回执](../wen/bridges/general/nanoda_fourth_kernel_receipt.json)（<!-- auto:fourth_receipt_targets -->4<!-- /auto:fourth_receipt_targets --> 个目标，<!-- auto:fourth_receipt_decls -->20,511<!-- /auto:fourth_receipt_decls --> decls，其中 <!-- auto:fourth_receipt_current -->4<!-- /auto:fourth_receipt_current --> 个目标的源文件仍是核验时的那一份；`GeneralCorpus` 以 `wencone_theorem_roots` 模式核验，只覆盖一部分自有声明）——仅覆盖所列模块与快照的证明对象可靠性；形式推导之外，仍须由人核对问题是否写对了。

---

<a id="ch4-one-operator"></a>
## 4. 同一条算子

一个单元是一个过程、一扇窗和一道守卫。对它可以问的事里，有四件其实是同一件事：**在守卫里，取沿某种关系封闭的最大区域。** [`oneOperator`](../formal/Dao/Core/Kernel/OneOperator.lean) 把这四种问法写在一条定理里。

- 关系取「走一步」：守卫在哪里一直成立？得到 `ViabilityKernel`。
- 关系取「读数相同」，在上一个区域里取：读的人在哪里能断定它一直成立？得到 `KnowsAlways`。
- 两种关系都要：不论走一步，还是换成读数相同的另一个状态，这样反复下去，守卫在哪里都成立？得到 `JointKernel`。这比「以后每一步都断定得了」要求更多（见[第五章](#ch5-knowing-keeping-acting)）。
- 两种关系都要，而且每一处都还走得动：得到单元的 `body`。

四者一般并不相等。[第一章](#ch1-one-unit)的水池里，`lull` 永远不会干，但它的读数和会干的 `ebb` 一样，看表的人断定不了。所以「一直成立」不等于「断定得了」。`sixSeparates` 分开了「断定得了」与 `JointKernel`。守得住却走不动的状态可能在 `JointKernel` 里，却绝不在 `body` 里。

<a id="with-a-choice"></a>
**如果有人在选呢？** 上面四问都没有人作选择：不论采取哪个动作，守卫都得成立。现在让一个只看得见当前读数的人来选动作，再由世界来定结果。[`CanKeep`](../formal/Dao/Core/Kernel/OneOperator.lean) 是只凭读数总能放心选的最大区域。区域里遇到的每个读数下，守卫在所有读数相同的状态上都成立，有同一个动作在这些状态上都可用，而且无论结果是哪一个，下一步仍在这个区域里。所以「总能」也算上了每个同读数的状态接下来可能走到的地方，不只是实际走过的那条路。它也是一个最大不动点，只是每一步多了一次「存在一个动作」。

把所有动作并成一个，就没有什么可选了。[`bodyIffNoChoice`](../formal/Dao/Core/Kernel/OneOperator.lean) 证明，这时 `CanKeep` 恰好就是单元的 `body`。所以 `body` 是同一个问题在没有选择时的样子。

四个小例子说明这些概念在哪里分开：

| 例子 | 看到什么 |
|---|---|
| `choiceMatters` | 一个动作守得住，另一个会失守。能选的人有把握守住，这个状态却不在 `body` 里 |
| `seeingMatters` | 两个地方各有一个安全的动作，却是相反的两个。分不清身在何处的人，说不出哪个安全 |
| `keptWithoutKnowing` | 在其中一处，有人一直重复那个对的动作，守卫其实守住了。但读数仍没有告诉他这样做是安全的，所以这一处不在 `CanKeep` 里 |
| `safeWithoutChoice` | 怎么走都安全，两个同读数的状态却没有共同可用的动作。两处都在 `body` 里，却都不在 `CanKeep` 里：没有哪一个动作两处都用得上 |

最后一个例子也说明，从 `body` 推到「选得出」需要一条前提：`body` 里出现的每个读数下，有同一个动作在所有读数相同的状态上都可用。这条前提恰好充要（`bodyInCanKeepIff`）。

**这条算子说不了什么。** 过程、窗、守卫和动作都是给定的；它不解释一种看法、一件要守的事或一个能做的动作从何而来。它也没有说，状态在 `CanKeep` 之外就一定失守，`keptWithoutKnowing` 就是没有失守的一例。这里的人不带记忆，只凭眼前的读数选。记得来路的人不会更差，还可能做得更好：先看见记号、过后才选的时候，记得那个记号就够，只看眼前的读数不够（[`rememberingCanHelp`](../formal/Dao/Analysis/Decision/BeliefSynthesis.lean)）。从一个状态做某个动作得到一个结果，若凡是和这个结果看起来一样的状态，也都能从某个和出发状态读数相同的状态做同一个动作得来，而且每个动作都如此，记得就不多添什么（`rememberingAddsNothing`）。这说的是起初只知道眼前读数的人，起初就知道得更多的人仍可能做得更好。另见[第五章](#ch5-knowing-keeping-acting)的信念过滤。`CanKeep` 说的是存在一个好动作，没有给出怎样找到它。几个单元能不能合成一个（[第六章](#ch6-larger-units)），一套词汇能不能算说完（[第五章](#ch5-knowing-keeping-acting)），也都不是它的特例，各有自己的前提。

<a id="looking-back"></a>
### 这里成立的，是从哪里来的

算子往前看：从这里起，什么能一直成立。[`Link`](../formal/Dao/Core/Kernel/Link.lean) 往回看，要的东西也更少：一件事，它可能成立的那些地方，每个地方要读哪些地方，以及怎样才算在那里开始。一个地方可以是某一刻的一个部件，词汇里的一个词，也可以是一段经过里的一处。它只假定一点：这件事在哪里成立，要么是从那里开始的，要么那里所读的某个地方也成立。由此推出：

- 往回看若只碰得到有限多种地方，那么要么它开始的地方不远，往回追的步数少于种数；要么沿某条路往回追，会两次碰到同一种地方（`lateOrRound`）。
- 往回看若总有尽头，凡是成立的，往回追都追得到它开始的地方（`originOfEnds`）。若那些什么都不读的地方本来就有某样性质，其余每个地方又只要所读的地方全都有、自己也就有，那么处处都有（`carried`）。地方有限时，有尽头恰好等于没有哪个地方绕几步又读到自己（`endsIffNoRound`）。
- 也可能根本没有来处：同一件事在两个地方成立，各自只由对方来交代。在这件事成立的地方里，找不到来处的，恰好是落在守卫里沿一种关系封闭的最大区域中的那些：仍是同一个算子，只是这种关系改为往回看（`noOriginIff`）。

已有几条结果落在它上面。一个词，顺着定义往下查若总有尽头，那么只要尽头那些不再定义的词意思定了，它的意思也就定了，别处的词怎样互相绕圈都不碍事（[`wellFoundedUniqueOnCone`](../formal/Dao/Core/Structure/OpenCarrierDynamics.lean)）。词汇有限，又个个都靠别的词来定义，就必有词绕回来定义自己（[`totalFinDefGraphHasCycle`](../formal/Dao/Core/Structure/SelfReferenceBoundary.lean)）。部件会用坏的整体里，做法若只有有限多种，足够晚的任何一次行动，沿着「谁造出了它的帮手」一路往回找，要么找到一种不要帮手的做法，要么两次碰到同一种做法（[`helpedInCircle`](../formal/Dao/Core/SelfKeeping/Renewal.lean)）。有一类东西，部件只有有限多个，别处的变化只会引出更多变化。丢掉的部分回来了，也留住了，别处却可能还留着变化。往回追，每一处留下来的变化都追得到两样之一：绕得回来的一圈连线，一个部件自己撑住自己也算一圈；或是某个部件，别处什么都没变，它也会变（[`heldByRound`](../formal/Dao/Core/SelfKeeping/ComingBack.lean)）。Lean 里还为运行时写下了一道检查，查的是一串快照，每一份记着哪个节点写得到哪个节点；目前没有找到这里有哪个程序在用它。它沿这些边只走和节点一样多的步数，这已经够了：一串快照若通过，到每一份快照为止，被查的策略到过的地方，不论隔着多少条边，都在那一份快照的护盾之外；护盾，就是不许它碰到的那些节点。两份快照之间发生了什么，快照同真正在跑的系统合不合，它都不查（[`checkedTraceKeepsOut`](../formal/Dao/Alignment/Runtime/AuditGuard.lean)）。

**差别。** 拿两段经过来比，「它们在某处不同」就是这样一件事，所以上面几条都用得上（[`Differences`](../formal/Dao/Core/Communication/Differences.lean)）。先画出每个地方要读哪些地方：

| 问 | 答 |
|---|---|
| 差别从哪里来？ | 顺着连线，来自这张图没有交代的地方：要么是开头，要么是某处不同，而它所读的刚才全都相同。图画得更细，来处可能跟着变（`comesFrom`） |
| 是什么让它留着？ | 任意划一道界，围住有限多个地方。界内的差别往回追，步数不超过界内地方的数目，就会发现它要么在界内绕了一圈，要么从界外进来，要么是界内新出现的（`heldOrFed`）。地方总共有限、做的事又相同时，只有绕得回来的路才能让同一处永远不同（`lastsIff`） |
| 一个地方显出什么，由什么定？ | 走了几步，就看开头时恰好隔着几条连线的那些地方显出了什么，再看哪些行动做了之后，剩下的步数刚好够沿连线传到这里（`settledBy`） |
| 图上隔开了，说明什么？ | 顺着连线，隔多少处都算，若从某些地方怎样也到不了这里，那边无论做什么，这里显出的都同原来会显出的一样；它自己仍可能变。若到得了，就造得出一个照这张图画的系统，那边做的事真的会在这里显出来（`cutIff`、`actShows`）。运行时规格里有一道检查，只查一张固定的图隔没隔开，和上面查一串快照的那道不是一回事。它若通过，凡是照图行事的宿主，都是前一句说的那样。它若不通过，说的只是后一句：造得出这样一个系统，不是说眼前的宿主就会这样（[`cutVerdictMeans`](../formal/Dao/Alignment/Runtime/VerdictKernel.lean)） |
| 看见了，还来得及做什么吗？ | 差别先得被看见；看见的当时或以后所做的事，还要送得到；而且就在它送到的那一刻，要守的东西正系于这个差别。这只要数图上路的长短，记性再好也绕不过（`inTimeIff`） |

`comesFrom` 和 `heldOrFed` 对任意两段经过都成立。其余几条要求下一步显出什么全由图上所画的和所做的事来定，所以不包括偶然；`inTimeIff` 还要求每种行动随时都做得了。图上有路，不等于差别真会送到，因为几条路可能互相抵消：`cutIff`、`lastsIff` 和 `inTimeIff` 说的是照这张图能造出怎样的系统、没有这些路就怎样也造不出来，不是说眼前这一个会怎样。可是没有这些路就怎样也做不到的，眼前这一个也做不到。图上隔开了，那边做的事就传不过来（`cutKeeps`）。来不来得及也一样：若没有哪一串事先定好的动作两种开头都守得住，在一种开头下守得住的那串，换到另一种下至少也做得了，那么没有这几条路，凭看见的去做就守不住两边；只是在这里，看见的差别和要守的东西所系的差别，可以不是同一处（`mustBeInTime`）。连线、看得见的地方和值得守的东西当初怎么来的，这里同样没有回答。

往回追，随便哪张图都行。可是要让图和所做的事把下一步的样子定下来，就不能随便画。若状态恰好就是各处的样子，又可以任意搭配，一张图少不得什么，就由那个系统自己定：甲处单独变一变，若能让乙处接下来显得不同，从甲到乙的连线就少不得；行动若能让某处接下来显得不同，图上就得标明行动碰得到那一处（`followsIff`）。几处若不能单独改动，就可能有两张图都说得通，却没有一条相同的连线（`eitherAccounts`）。

<a id="morphism-bus"></a>
### 把区域从一个系统带回另一个系统的映射

`DynHom` 把一个系统映进另一个系统。只要像在后者里守得住，原来的状态在前者里就守得住。

早期库里，过程、单元、信念过滤、载体扩张、模块干预与多种「可达」各自成型，缺少一条公共枢纽。现在 [`UnifiedDynamicsBus`](../formal/Dao/Core/Structure/UnifiedDynamicsBus.lean) 与严格零公理的 [`SpineBus`](../formal/Dao/Core/Structure/SpineBus.lean) 用 `DynSys`/`DynHom` 接起过程、单元、信念过滤、载体扩张与模块干预。接得并不完全：写隔离、纤维提升以及下文多数可达性等价都陈述在 `DynSys` 之外，这里也没有定理沿 `DynHom` 传递写隔离。

**基座：`DynSys` 与 `DynHom`。** [`DynSys`](../formal/Dao/Core/Structure/UnifiedDynamicsBus.lean) 打包 `(proc, obs, guard)`；态射 `DynHom D₁ D₂` 携带状态映射 `onState`、读数映射 `onObs`、前向步模拟 `StepForward`、观察交换 `obsComm` 与守卫拉回 `guardPull`。核心结论直接通用：

- 单位与复合（`DynHom.id`、`DynHom.comp`）；
- 存续核与最大不动点的逆向传递（`dynHomTransfersViability`、`dynHomTransfersGfp`）；
- `FiberSplit` 与有限前缀分裂的保持或反射（`dynHomPushesFiberSplitToTarget`、`dynHomReflectsFiberSplit`、`dynHomPreservesPrefixSplit`）；
- 丢弃 `guardPull` 或 `StepForward` 的尖锐反例（`dynHomDropGuardPullbackFailsViability`、`dynHomDropStepForwardFailsViability`）；
- 不可逆幺半群作用（`MonoidAction`、`MonoidReach`）与离散流（`DiscreteFlow`）的接入——与群作用的对称轨道（`TransformDynamicsBridge`）严格分开。

**[`SpineBus`](../formal/Dao/Core/Structure/SpineBus.lean) 的五项统一：**

1. **`Unit.Triple` 与 `JointKernel`：** `tripleToDynSys` 携带 `liveGuard = guard ∧ CanStep`。`dynHomWithJumps` 把任意 `DynHom` 抬升至带纤维跳步的 `withJumps` 系统，从而 `dynHomTransfersJointKernel` 逆向传递联合核，`tripleBodyIffDynSysJointKernel` 把 `Triple.body` 等价于 `stepRel ∨ DynSys.Ker` 上的 `BestSound`，`tripleBodyExactDynSysViabilityIff` 给出它与原始 `ViabilityKernel` 重合的充要条件。反例：`tripleBodyDropCanStepWitness` 与 `dynHomJointKernelDropObsCommWitness`。
2. **`BeliefFilter.ObsStep` 与 `FiberLift`：** `obsStepToDynSys`、`obsRunIffDynSysObsTrace` 与 `beliefAlongIffDynSysObsTrace` 把信念运行译成 `DynSys` 观察轨迹；`beliefDynSys` 与 `obsStepBeliefMatchesDynSys` 把 `WinningBelief` 等价为信念空间上的 `ViabilityKernel`；`jointFiberLiftIffBeliefFiberLift` 与 `tripleAsWholeIffBeliefFiberLift` 证实两侧同名的 `FiberLift` 语义一致。反例：`winningBeliefNotImpliesStateViabilityWitness` 表明闭环信念可胜推不出开环状态存续。反向也不成立：`WinningBelief` 还要求所选动作在信念中的每个状态都走得动，而安全的死状态也属于 `ViabilityKernel`（`stateViabilityNotImpliesWinningDeadStateWitness`）；即使每个状态都走得动，两个相容状态也可能没有共同可用的动作（`stateViabilityNotImpliesWinningNoCommonActionWitness`）。所以两者互不蕴含。若策略在起始信念上可行，并在存续核内、观察相同的每个信念上都可行，状态存续便能推出信念可胜（`stateViabilityAdmissibleImpliesWinningBelief`；只证充分，未称必要）。
3. **`CarrierExpansion` 双向态射：** `carrierExpansionToDynHom` 给出前向 `DynHom`（反向传递 `D₂ → D₁`）；`carrierExpansionRangeToSourceDynHom` 在 `NoEscape`、`stepReflect`、回缩 `ret` 与 `GuardPush` 下给出值域上的反向 `DynHom`（前向传递 `D₁ → D₂`）；无需回缩时 `carrierExpansionNoEscapePreservesViability` 仍可由 `NoEscape` 与 `GuardPush` 前向传递存续。前向的反例：`dropNoEscapeBreaksViabilityTransfer`、`dropGuardPushBreaksForwardTransfer`；反向的反例：`dropGuardPullbackBreaksViabilityTransfer`、`dropStepForwardBreaksViabilityTransfer`。
4. **`ModularSystem` 与写隔离统一：** `modularSystemToDynSys` 把被动步与获准外科覆盖统一为 `Option (Idx × Mech)` 动作。若一个状态映射与被动步及每个获准覆盖都交换、与观察交换并能拉回守卫，`modularMapToDynHom` 便把它变成两个此类系统之间的 `DynHom`；它对通道不置一词。写隔离本身并不陈述在 `DynSys` 上，只有 `modularDynSysPreservesChannel` 在那里把它用作假设。`ziWriteIsolatedImpliesPassiveIdAndModular` 证明在 `stepOf` 逐点外延及 `∀ i, I₀ (sys i)` 下，`ZiWriteIsolated` 蕴含被动保持与 `ModularWriteIsolated`（反例 `modularWriteIsolatedNotZiWithoutPassivePres` 说明无被动保持时逆不成立）。`ziWriteIsolatedIffAirGapPreserves` 与 `modularWriteIsolatedIffAirGapPreserves` 复用了 [`DynamicWriteGraph`](../formal/Dao/Core/Structure/DynamicWriteGraph.lean) 的 `notWriteClosureIffNonemptyAirGapCut`；反例 `dropTransitivityBreaksAirGapIffWitness` 说明三通道非传递 `causalScope` 会破坏该等价。
5. **四路可达性统一：** 针对 [只读主干审计](design/formal-spine-review/SPINE-AUDIT-2026-12-22.zh.md) 指出的平行 `Reach` 重复，`relClosureIffReachProcess`、`dynSysReachIffRelClosure`、`monoidReachIffRelClosure` 与 `discreteFlowReachIffRelClosure` 将 `Unfolding.Reach`、`Fixpoint.relClosure`、`MonoidReach` 与 `DiscreteFlow` 拉齐；`relClosureIffEqOrWriteReach`、`depReachIffEdgeReach` 与 `depReachIffWriteReach` 则把自反传递闭包与正步长的 `WriteReach` / `EdgeReach` / `DepReach` 精确分开（反例：`writeReachNotReflexiveWitness`）。其中陈述在 `DynSys` 上的是 `dynSysReachIffRelClosure` 与 `eqOrWriteReachIffDynSysReach`（由写图的边构成的 `DynSys` 上，`Reach` 就是 `a = b ∨ WriteReach G a b`）。

---

<a id="ch5-knowing-keeping-acting"></a>
## 5. 信息、信念过滤、时限与开放性

**知道、保持与行动的四层阶梯。** 固定过程、观察窗与守卫。[`JointKernel.fourLevels`](../formal/Dao/Core/Kernel/JointKernel.lean) 列出逐层收紧的四个区域：

| 在起点问 | 所在区域 |
|---|---|
| 从这里出发，守卫一直成立吗 | `ViabilityKernel P G` |
| 只看当前读数，能断定这一点吗 | `KnowsAlways P q G` |
| 每到一个实际可达状态，只看当时读数，还能断定吗 | `ViabilityKernel P (KnowsAlways P q G)` |
| 若实际步与任意同读数换位反复交错，仍能守住吗 | `JointKernel P q G` |

[`sixSeparates`](../formal/Dao/Core/Kernel/JointKernel.lean) 在同一个有限模型里分开三处相邻判断。在原池 `poolLevels`（取 `liveGuard`）中，`lull` 属第一行却不属第二行，后三行恰好相等。`reachLiftIffReadableKernelsClosed` 说明对**所有**可读守卫都有 `ViabilityKernel` 沿同读数闭合，当且仅当 `ReachLift`；固定单个守卫时只需检查它自己的核（`jointKernelExactIff`）。

**信念过滤与无损历史。** [`BeliefFilter`](../formal/Dao/Core/Kernel/BeliefFilter.lean) 在无选择公理（`#[]`）下刻画部分可观系统：

- `beliefNext`、`beliefAlong`、`memBeliefAlongIffObsRun` 与伽罗瓦伴随 `beliefForwardPostSubIffPre` 追踪当前相容状态集。
- `historyLosslessIff` 给出「只记当前读数不丢信息」的判据；`fiberLiftNotRevFiberComm` 与 `revFiberCommNotFiberLift` 证明它与前向 `FiberLift` 互不蕴含。`historyDropBreaksSafetyWitness` 展示「先揭示 0/1 再决策」的例子：带历史策略必胜，一切无记忆策略必败。
- `WinningBelief`（基于 `Fixpoint.Gfp`）给出无需选择公理的显式安全策略证书（`winningBeliefGfpSafe`、`safePolicyIffWinningBelief`）。
- `coarsestProbeMinimal` 与 `coarsestProbeSeparatesSplit` 刻画最粗的可分探针。

**能到达，谁能选到？** [`Can`](../formal/Dao/Core/Kernel/Guarantee.lean) 要求先选定一个可用动作，且它的每个可能结果都合格；`transfersIff` 刻画正性语言中全部最大不动点保证可迁移的条件。在[反例](../formal/Dao/Core/Communication/CrossModelResourceControl.lean)中，成功与陷阱成了同一动作的两个结果——逐路径找见证不能替代事先选定动作。选择受限于所知时，见[接力](../formal/Dao/Core/Kernel/Handoff.lean)与[共同读出](../formal/Dao/Core/Kernel/CommonReading.lean)。

**读数够不够选一个动作？** 三扇门，每次封一扇：任意两种情形都有一扇共同开着的门，三种合在一起却没有。给每个候选动作挑一条否决记录，合成一组反例。在有限表、可判定条件与可判等信号下，凭信号能选出可行动作，当且仅当每组反例里至少有两行信号不同；追加消息时，只剩原先同读的反例需要拆开。见 [`FiniteResponse`](../formal/Dao/Core/Kernel/FiniteResponse.lean) 的 `repairIff`、`sharp` 与[哪一次才要追问](notes/REASON-IN-USE.zh.md#finite-actions)。

**什么时候还来得及？** [小湖](../formal/Dao/Core/Models/LandedCatch.lean)第二网后还剩一对亲鱼，收船却要再损失一尾；要留下那一对，最晚第一网后就得收船。[`Deadlines`](../formal/Dao/Core/Dissipation/Deadlines.lean) 用 `CutAt.turnInTimeIff`、`CutAt.lateTurnFails`、`NoReturnAt.recoverableIff` 刻画单调耗用下的最晚回头时刻，并在 `monitorVerdictNeverTrue` 与 `monitorPlantEarlySavesVsBlindCollapse` 中连接前缀监控与早停控制；另见 [`BeliefFilter.deadlineIrreversibleWitness`](../formal/Dao/Core/Kernel/BeliefFilter.lean)；看见和行动各要几步才到时，见第 4 章的 [`mustBeInTime`](#looking-back)。

**开放性与自指边界。** 任何固定词表都无法穷尽自己：
- [`Openness`](../formal/Dao/Core/Kernel/Openness.lean) 中，把问题与输入同用 `A` 编号，旧表 `ψ : A → A → Prop` 的第 `a` 行回答第 `a` 问；新问题 `x ↦ ¬ ψ x x` 若等于第 `a` 行便得 `ψ a a ↔ ¬ ψ a a`（`claimsGap`）。一般形式 `gapUnsaid` 允许用任意无不动点操作替代否定。沿保留旧表达并不断补入前次缺口的展开链，`Unfolds.neverReturns` 排除退回原范围。
- [`SelfReferenceBoundary`](../formal/Dao/Core/Structure/SelfReferenceBoundary.lean) 形式化定义依赖图 `DefGraph`：依赖图良基（`WellFoundedDef`）且能判定哪些项是原语时，原语的任一赋值都能扩成满足局部定义的估值（`wellFoundedExistsValuation`），而两个满足定义、在原语上一致的估值处处一致（`wellFoundedUniqueValuation`）；但有限非空图若无未定义原语必成环（`totalFinDefGraphHasCycle`），无环必留原语（`acyclicFinDefGraphHasPrimitive`）。`noTotalSelfTruthPredicate` 证明对否定封闭的代码空间无法内部算出自身的对角真值谓词。这一构造并不替读者找出现场究竟漏了什么。

---

<a id="ch6-larger-units"></a>
## 6. 跨尺度递归闭合与多智能体粘合

**先看组合旧工具：干预与近似迁移。** 给定读数截面，[`surgicalQuotientExistsIff`](../formal/Dao/Core/Structure/SurgicalIntervention.lean) 要求指定干预下的同读数一致性与写入隔离；[`minimalCausalQuotientUniversal`](../formal/Dao/Core/Structure/CausalCompression.lean) 需先交出实现因果等价并满足写入隔离的映射。跨模型连接路径见 [`CrossModelTransfer`](../formal/Dao/Core/Communication/CrossModelTransfer.lean)（`extension` 模块）与 [`Invariant.reach`](../formal/Dao/Core/Kernel/Unfolding.lean)；近似模拟 [`QuasiMetric`](../formal/Dao/Core/Dissipation/QuasiMetric.lean) 的 `VSimulation.compAdd` 要求两段增益非负，且初态在半径内、守卫在半径内可传。储量方面，[`orderedScaleTimesLfp`](../formal/Dao/Core/Dissipation/OrderedScale.lean) 说明若零是下界且某有限倍的 `ε` 超出起始预算，单次至少耗 `ε` 的步在储量不增时不能无尽重复（但无触底日期）；共用储备时，各自保底的两笔取用合取仍可能越线（[`concurrentDrainBreachesFloor`](../formal/Dao/Core/Dissipation/ReservePool.lean)）。状态能排成在任何处境下往高处走都不丢生存机会的总预序，当且仅当各状态可存活处境集合两两嵌套（[`totalSafeIffNested`](../formal/Dao/Core/Structure/OrderAndCycles.lean)）。

**储量休眠界、滞后共灭与建设性边界：[`ReserveDuration`](../formal/Dao/Core/Structure/ReserveDuration.lean)。** 与上面不给触底日期的 `orderedScaleTimesLfp` 相对，本模块在 `Web`/`Flow` 记录与局部平衡（`Flow.Balances`、`balancesOnAccumulates`）上刻画由储量托住的活动（`Web.Carries`，零储量恰好回到 `Dependent`；持有的条件可经 `Flow.carriesOfHeld` 与 `Web.redirectDependent` 充当储量）。在不再受支持、活动可判定且储量有上界 `k` 时，任意后来时段内的活跃次数不超过 `k`（`Web.Carries.lastsWithin`；不可判定时 `activeNotRecurring` 仍排除任意晚的复现）。显式期限须另加休眠期亦衰减的 `Decays`：`endsWithinOn` 与沿 `Embodied` 依赖链的滞后共灭 `Carries.chainEnds` 给出有限步上界；再加「归零停活后不再重起」的显式终局前提 `final`，[`Web.lateReturnFindsNone`](../formal/Dao/Core/Structure/ReserveDuration.lean) 推出支持迟到后永远不再复燃（终局性是假设，并非单从平衡推出）。不假定 `Decays` 时，若每个不可支持的持储构造（带可判定活动）都有某个不再活跃的时刻，则推出有限全知原则 `LPO`（[`Web.lpoOfEnding`](../formal/Dao/Core/Structure/ReserveDuration.lean)，由 `Once` 见证；不带 `Decays` 的链共灭 `chainEndsOfEm` 须显式传入经典排中律 `em` 且不给步数界）。

**已记录的互养回路、多部合一与递增取用：[`RecordedFeeding`](../formal/Dao/Core/Structure/RecordedFeeding.lean)。** 在 `Web`/`Flow` 的已记录平衡时段上：
- **内部互养回路与精确时限：** 在喂养封闭列表 `members`（`FedClosed`）中，若每个成员在平衡时段内对所依赖条件的消耗超出期初储量，且不回补自己所耗的同一条件（`noReturn`），则每个成员都从内部互异成员间的喂养回路可达（`lastingCompositionPluralLoop`）。若每个被耗条件的储量始终不超过 `cap` 且每步均有正个体消耗，则非空封闭列表在至多 `members.length * (cap + 1)` 步内必闭合一条严格按时间递增的喂养回路（`loopInTimeWithinCapacity`，无需可判等；`Rotation.loopsNotSooner` 与 `loopAtTheBound` 证该界对任意正长度与 `cap` 精确可达）。
- **多部合一：** 对非空、逐时刻喂养封闭（`FedClosedAt`）且带 `[DecidableEq]` 的名册，在每部分都跨部依赖（`DependsAcross`）的前提下，窗内强连通互养（`LiveAsOne`）当且仅当每个非空真子集在窗内都收到来自外部的喂养（`liveAsOneIffCrossings`；另给 `boundaryMarginIff`、`netImportIff` 与 `liveAsOneOfShortSides`）。
- **无补递增取用：** 在全局平衡、无补给（`unfed`）且每步取用严格超过此前累计取用（`drawnBefore < taken`）的时段内，每次取用前仍有超过期初一半的储量留存（[`halfStands`](../formal/Dao/Core/Structure/RecordedFeeding.lean)），维持 `n` 步至少需 `2 ^ n - 1` 期初储量（`doublingNeeds`）。`halfStands` 既不假定也不证明耗尽（耗尽仅在见证 `DoublingDraw.halfThenNone` 中出现）。

**跨尺度递归闭合：[`RecursiveUnit`](../formal/Dao/Core/Structure/RecursiveUnit.lean)。** 旧 [`CoupledWeb.ziComposeEmergesMacroZi`](../formal/Dao/Core/Structure/CoupledWeb.lean) 将全局截面作为前提，而 [`RecursiveUnit`](../formal/Dao/Core/Structure/RecursiveUnit.lean) 把合成做成**同宇宙自态射**：

- `ScaleUnit S A O R` 打包过程、观察、有序尺度账本（`OrderedScale R`）、守卫与上守恒（下守恒是另立的谓词 `Retentive`）；`tripleToScaleUnit`、`ziToScaleUnit`、`framedWebToScaleUnit` 把旧接口无损接入。
- **`composeScaleUnits`（零宇宙抬升）：** 给定 `FramedCoupling` 与 `MacroLedgerCoherence`，直接把一组耦合单元合成为 `ScaleUnit H Act H R`——当 `MicroS, MicroO, JointS, H` 同处宇宙 `u` 时，输入与输出落在同一类型实例 `ScaleUnit.{u, v, u, q}` 上。`composeScaleUnitsRetentive` 说明每次合成的结果都是 `Retentive`，`towerRetentive` 把它推到任意有限层，条件是每一层都另行给出 `FramedCoupling` 与 `MacroLedgerCoherence`。能这样逐层传下去的只有上下两条守恒（上守恒是每个 `ScaleUnit` 自带的字段）与底线的可靠性；下面的存续核等价只对单层证明，其前提须逐层重新核验。
- **进展仍是前提：** `macroProgressFromSites` 假定在底线之上，每片都有一个由其站点自身 `proc.step` 实现、且在重叠处一致的联合动作（`SiteDrivenGlue.localSteps`），再把它们粘合成 `Offers` 与宏观 `CanStep`。与早期 `MacroUnit` 相比，不必再逐片假定 `allowed`；但在其余字段下，`localSteps` 与单步进展等价（`localStepsIffProgressAt`），仅凭各站点各自能走一步并不够（`dropLocalStepsGlueCountermodel` 里各站点始终能走）。在 `ExactHorizon`、`PooledBudget`、`LocalStepsGlue` 与 `MacroLedgerCoherence` 之下，`macroScaleUnitKernelIff` 与 `macroScaleUnitBodyIff`（以及以 `SiteDrivenGlue` 代替 `LocalStepsGlue` 的 `macroScaleUnitKernelIffOfSites`）给出单个耦合的联合状态与其读数之间存续核、`Triple.body` 的精确等价。
- **三层嵌套见证：** `threeLevelNestedScaleClosure` 把**同一个** `composeScaleUnits` 算子连用两次（Micro → Meso → Macro：4 个微观储库 → 2 个中观枢纽 → 1 个宏观单元），两层都采用有损观察（`(2,1) ~ (1,2) ↦ 3` 与 `(3,2) ~ (2,3) ↦ 5`）、非常值守卫，并各给出一个 `hold` 动作：单点预算失败，合池后仍在底线上。这个见证的限度也很清楚。存续核等价只在 Meso → Macro 一层实例化：Micro → Meso 的耦合不满足 `PooledBudget`，`give` 合池耗 2、补 1（`microPooledBudgetFails`）。微观与中观单元单独看时存续核都为空（`microKernelEmpty`、`mesoKernelEmpty`），因为 `give` 总能把它们耗尽。顶层只提供 `hold`，所以宏观单元在每个正读数上只是自环（`macroStepIff`）；它的联合状态是一对中观读数，不是四个微观储库的四元组。
- **四条独立删前提反例：** 每次只删一项前提，保留其余三项并证 `MacroKernelIff` 失效——`dropExactHorizonCountermodel`（隐藏步分裂纤维）、`dropPooledBudgetCountermodel`（无补耗尽）、`dropLocalStepsGlueCountermodel`（Möbius 三环扭转）、`dropMacroLedgerCoherenceCountermodel`（宏观底线失配）。

**多智能体粘合主干：[`HypergraphGluing`](../formal/Dao/Core/Structure/HypergraphGluing.lean) 与 [`GluingObstruction`](../formal/Dao/Core/Structure/GluingObstruction.lean)。** [`HypergraphGluing`](../formal/Dao/Core/Structure/HypergraphGluing.lean) 将下述树与确定性环结果推广到超图、群丛与奇偶约束系统：
- **带运行交性质（RIP）的连接树：** `joinTreeOfferIff` 用 `JointChoice.joinIff` 刻画全局可解性与可加预算；`acyclicOverlapGluesGlobalOfJoinTree` 将 `GluingObstruction.acyclicOverlapGluesGlobal` 收为特例。
- **非确定性关系环：** `relCycleGluesIffDiag` 证明有限关系环存在全局截面，当且仅当限制在各顶点域内的复合关系存在对角不动点，推广确定性 `GluingObstruction.cycleGluesIffHolonomyFixpoint`。
- **主 `G`-丛：** `principalBundleGluesIffCyclesTrivial` 证明在带显式根生成树、全定义域自由群作用的有限连通图上，全局截面存在当且仅当每条基本圈的和乐为单位元（兼容阿贝尔与非阿贝尔群）。
- **GF(2) 奇偶超图与参数化负边界：** `parityGluesIffNoContradiction` 刻画布尔奇偶超图可满足性（无子集求和为零掩码且奇校验）；`kConsistentParityUnsat` 与 `k4TseitinThreeConsistentUnsat` 分别给出任意 `k` 的 `k`-一致奇偶环不可满足族与 `K₄` 三元 Tseitin 反例。

[`GluingObstruction`](../formal/Dao/Core/Structure/GluingObstruction.lean) 把局部选择与两两相容写成 `OverlapSystem`，经 `pairwiseCompatAtlasIff` / `globalSectionAtlasIff` 接回 [`HorizonAtlas`](../formal/Dao/Core/Structure/HorizonAtlas.lean)，并经 `localPolicySolvableIffStaticRect` 与秩 0 静态矩形因子化 `StaticRectOn` 接通。

- **树形充分性：** [`acyclicOverlapGlues`](../formal/Dao/Core/Structure/GluingObstruction.lean)（Freuder 1982）在有根树序 `FiniteTreeOrder` 下，只要根域非空、每条父→子边可串行扩展，便构造出落在各顶点域内、且沿每条父→子边相容的赋值（`TreeGlobalSection`，零选择公理）。树外的约束不在检查之列，因此这还不是 `GlobalSection`。`acyclicOverlapGluesGlobal` 另加前提 `SupportedOnTree` 才得到 `GlobalSection`：在各顶点域上，自身相容、沿树边的相容关系对称，且不同又不相邻的顶点之间没有约束。`droppingRootNonemptyBreaksGluing`、`droppingParentLtBreaksTreeConclusion` 与 `droppingSerialExtBreaksGluing` 各破坏树定理的一项前提，结论随即失败；`xorFin3DropsOnlyOff` 只删去 `SupportedOnTree` 的树外一条。`treeSectionWithoutGlobalSection` 保留全部前提，树上的结论也仍成立，说明的是多一条闭合边就可能排除 `GlobalSection`。
- **环路与和乐不动点：** `cycleGluesIffHolonomyFixpoint` 证明确定性有限环存在全局解，当且仅当绕环复合变换存在一个**全部中间迭代都留在顶点域内**的不动点（删去域内保持即失败，见 `holonomyFixpointWithoutDomainStayInsufficient`）。
- **三方 XOR 与 Möbius 扭转：** `threePartyXorCycleObstruction` 展示三名 `Bool` 代理两两不等的环：任意 2/3 子集都有解，三方合在一起无解；经奇偶规范映射恰好落回 [`mobiusTricycleLocallyValidNoGlobal`](../formal/Dao/Core/Structure/HorizonAtlas.lean)。
- **不对称可见性（`§10`）：** `asymmetricVisibilityIntersectionWitness` 形式化 [数学方向 §10](notes/MATHEMATICAL-DIRECTION.zh.md) 的 4 情境双代理表：共同可见时 2 条消息可成；向代理 2 隐藏后，2 条消息失败、3 条消息在 `a2 ∈ {0, 1}` 下皆可；若先按情境取交再分组，则会产生假阳性。
- **1-bit 修复判据：** 复用 [`FiniteResponse`](../formal/Dao/Core/Kernel/FiniteResponse.lean)，`oneBitRepairsTableIff` 与 `binaryBitRestoresIff` 精确刻画何时额外共享 1 比特，便能使有限应答表有一条正确且无阻塞的应答规则。这几条说的是有限应答表，不是 `OverlapSystem` 或 `GlobalSection`：上面的 XOR 三角没有联合解，所以任何共享比特都修不好它（`noBitRepairsXor`）。`k3NoSingleBitRepair` 证明，对「每个状态只接受自己那个动作」的三状态表，1 比特不够；这里的 $K_3$ 是该表的冲突图，不是 XOR 三角。

**开放接口契约、水平组合与运行中单次替换：[`OpenInterfaceContracts`](../formal/Dao/Core/Structure/OpenInterfaceContracts.lean)。** 与 `RecursiveUnit` 的多层尺度闭合相对，本模块给分离私有/边界端口的开放部件（`OpenComponent`）配以假定—保证契约（`InterfaceContract`），支持水平拼接（`OpenComponent.compose`、`composeContract`）及在单调耦合边界基质（`Rises`）上的闭环验证：
- **纯安全闭环与旧接口：** 在环境取用有界、观察测得跌破预警线、警报通道在沉默上限内可靠触发、适配后预算守住底线 `x_crit` 且预警与初始余量成立时，[`closeContractKernel`](../formal/Dao/Core/Structure/OpenInterfaceContracts.lean)（及水平组合版 `composeCloseInterchange`）推出永久 `ViabilityKernel`；异构部件按 `ContractRefines` 替换保持安全（`replaceContractViable`、`replaceLeftViable`），两阶段 `ReconfigProcess` 允许至多一次合规则的运行中单向替换（`rewriteStepViable`）。但这些旧结论只有无进展要求的全称安全，不保证非死锁，也不证目标态存在。
- **非阻塞进展与死锁尖锐反例：** 新增显式非阻塞许可 `NonBlockingAdm`（`envReq` 非空，且对每个所需环境 `env` 都存在 `jointAdm env` 与被所有观测容忍的扰动 `d`）推出处处 `CanStep`（`nonBlockingImpliesCanStep`）。`ContractRefinesLive` 在 `ContractRefines` 上补充 `tol_preserved`（故保持 `NonBlockingAdm`，见 `ContractRefinesLive.preservesNonBlocking`）。据此，[`closeContractLive`](../formal/Dao/Core/Structure/OpenInterfaceContracts.lean)、[`replaceContractLive`](../formal/Dao/Core/Structure/OpenInterfaceContracts.lean) 与带显式目标态存在性前提 `hTarget` 的 [`rewriteStepLive`](../formal/Dao/Core/Structure/OpenInterfaceContracts.lean) 同时推出 `ViabilityKernel` 与全程可达 `CanStep`（`rewriteStepLive` 还证阶段一可达态均存在 `.reconfig s'` 迁移）。反之，[`replaceContractDropsTolDeadlocks`](../formal/Dao/Core/Structure/OpenInterfaceContracts.lean) 给出尖锐反例：仅满足裸 `ContractRefines`（丢掉 `tol_preserved`）的替换仍通过 `ViabilityKernel`，却使 `∀ st, ¬ CanStep Pdead st`（完全死锁）。
- **同权限纯观测扩宽分离：** 保留旧对比见证 `widenInterfaceHealsBlindness`（其两侧取用权限不同，不单独孤立观测效应）；新增 [`widenInterfacePureObsSeparation`](../formal/Dao/Core/Structure/OpenInterfaceContracts.lean) 在**完全相同的** `pureObsProc`（由单调 `gSub _ e := if e () ≤ 5 then 0 else 1` 经 `coupledStep` 构造，已证 `Rises`）、相同 `Bool` 动作集（`false ↦ draw 0`、`true ↦ draw 1`）与相同守卫 `pureObsGuard x := 4 ≤ x ∧ x ≤ 7` 下分离纯观测：`obsNarrow _ := ()` 与带同一守卫位的 `obsNarrowWithGuard x := inGuardBool x` 在 `4` 和 `7` 处均失败于 `OneOperator.CanKeep`，而 `obsWide x := (Nat.blt x 6, inGuardBool x)` 在 `4` 和 `7` 处均通过 `CanKeep`（因 `OneOperator.CanKeep` 要求同纤维内所有状态都满足守卫，裸 `obsPlainBlt x := Nat.blt x 6` 在 `Nat` 上因包含 `0` 与 `8` 而失败，见 `PureObsWitness.pureObsPlainBltFails`）。
- **诚实边界：** `replaceContractLive` 仍只证充分、未称必要；`rewriteStepLive` 仍只允许至多一次单向替换且需要调用方提供 `NonBlockingAdm` 与 `hTarget`；形式证明不自动保证现实系统满足这些假设（`验 ⊭`、`独 ⊭`）。

---

<a id="ch7-morphism-tower"></a>
## 7. 精确 ↔ 近似 ↔ 随机态射塔

真实系统少有零误差的商映射。[`MorphismTower`](../formal/Dao/Analysis/Quotients/MorphismTower.lean) 在有限马尔可夫核（`[Fintype]`，标准 Mathlib 公理，零 `sorryAx`）上把秩 0 精确关系核与秩 1 定量近似核接进同一座三层态射塔：

```text
DetDynSys / DynHom  ──►  ApproxDynHom(ε)  ──►  StochDynHom(ε)
```

- **复合误差与紧致性：** `StochDynHom.id` 的误差为 `0`；`StochDynHom.comp` 利用总变差三角不等式与确定性前推数据处理不等式 `tvDistPushMapLe`，给出复合误差 **`ε₁ + ε₂`**（`compTightnessWitness` 在 `Fin 3` 上证明该上界精确可达）。
- **多层粗粒化与 `T · Σε` 滚动界：** `StochChain.fold` 将任意有限条误差为 `ε₁, …, εₖ` 的近似态射折叠为单条误差 `εs.sum` 的 `StochDynHom`。`multiLevelRolloutTvBound`、`multiLevelActionSeqTvBound`、`multiLevelMarkovPolicyTvBound`、`multiLevelStochMarkovPolicyTvBound` 与自适应历史策略版 `multiLevelAdaptiveHistoryTvBound` 均给出 `T` 步总变差上界 **`≤ T * εs.sum`**；各跳皆为 `0` 时由 `multiLevelChainRecoversExactZero` 精确归零。
- **轨迹级守卫余量与死线前移：** 利用变分界 `absEventProbSubLeTv`：
  - [`approxGuardMarginBound`](../formal/Dao/Analysis/Quotients/MorphismTower.lean)：对只读历史之宏观像的策略，若宏观轨迹全时满足守卫的概率 `≥ δ`，且每步经 `guardPull` 拉回，则微观轨迹全时守卫概率 **`≥ δ - T * ε`**，违例概率 **`≤ (1 - δ) + T * ε`**。
  - [`approxDeadlineShift`](../formal/Dao/Analysis/Quotients/MorphismTower.lean)：给定允许松弛 `η ≥ 0`，当 `ε > 0` 且 `T ≤ η / ε` 时，微观保卫率保持 `≥ δ - η`（`ε = 0` 时上一条已给出 `≥ δ`）。
  - **精确触顶与越界见证：** `guardMarginCrossingWitness`（`δ = 1/2, ε = 1/2, T = 1`）精确达到 `0 = δ - T * ε`；`guardDeadlineCrossedWitness`（`δ = 1, ε = 1/4, η = 1/2`）中 `T = 2` 保有 `9/16 ≥ 1/2`，到 `T = 3` 即跌破至 `27/64 < 1/2`。
- **`ε = 0` 恢复了什么，没恢复什么：**
  - `dynHomToApproxZero` / `dynHomToStochZero` 另需前提 `hActPres`，即状态映射与同一动作下的步交换：`DynHom.stepForward` 允许目标以别的动作回应，`IsEpsApproxQuotient` 不允许；
  - `stochZeroToDynHom` / `stochZeroRecoversExactQuotient` 对两个确定性系统恢复步的交换、`DynHom`，以及 `ViabilityKernel` 与 `JointKernel` 的逆向传递；
  - `approxFiberSplitSeparation`（`0 < η` 排除误差 `< η / 2` 的宏观证书）谈的是定量分裂 `QuantObsFiberSplit`；它在 Dirac 情形 `η = 1` 时就是 `Observation.FiberSplit`，并接到 `FiniteLog.splitPassesBad`（`stochZeroRecoversFiberSplit`；它只取一个观察映射与一个布尔谓词，不含态射，也不含 `ε`）。沿 `StochDynHom`，`stochDynHomPushesFiberSplit` 在任意 `ε` 下都把 `FiberSplit` 推到目标系统，只用到 `obsComm`；
  - `supportPushKernelMatchesBeliefNext` 与 `stochZeroSupportCommutes` 把支撑集传播接回 `BeliefFilter.beliefNext`。`stochZeroRecoversHistoryLossless` 只是在单个系统的支撑上读出 `historyLosslessIff`；即使 `ε = 0`，历史无损也不沿 `StochDynHom` 传递（`stochZeroNotTransfersHistoryLossless`）；
  - `stochZeroRecoversSurgicalQuotient` 接回 `SurgicalIntervention.ModularSurgicalQuotient`。
- **尖锐反例：** `halfTvBreaksFunctionalQuotient`（`2 * T * ε = 1` 撕裂外科纤维）、`dropGuardPullBreaksGuardTransfer`、`dropObsCommBreaksFiberSplitTransfer`、`posEpsBreaksSupportPreservation`（说明 `ε = 0` 对支撑集等价缺一不可）、`stochMicroPeekingBreaksMacroBound`（微观偷看信息打破宏观界）。

---

<a id="ch8-open-revision"></a>
## 8. 内生耦合修订与保守扩展特例

**主干：[`CoupledEndogenousRevision`](../formal/Dao/Core/Structure/CoupledEndogenousRevision.lean)。** 修订模型的主入口将学习者与世界耦合，不再依赖外部给定的后继快照 `st₂` 或 `World → Bool` 预言机：
- **内生更新与非保守补丁：** `localUpdate : Local → Obs → Local` 仅经 `(loc, obs world')` 更新（`coupledStep`）；`PatchTransition` 仅在 `Unchanged` 内保持并反射旧转移，允许在 `Unchanged` 外删改旧转移。`openRevisionStepAsPatch`（及 `openRevisionStepAsPatch_recovers`）将下述 `OpenRevisionStep` 精确收回为 `Unchanged := fun _ => True` 的保守特例，`nonemptyPatchAndNoCarrierExpansion` 构造了无需 `CarrierExpansion` 的有限补丁。
- **可执行后果分裂与不可分辨性：** `ObservedConsequenceSplit` 用可执行交互词 `word : List Act` 取代 `World → Bool` 探针，证明诱导的观察迹与 `Continuation.Same` 不可分辨性（`endogenousIndistinguishability`）。
- **自我封闭风险与消融反模型：** `coupledSkipIff`、`flipRequiresConsequenceObservation` 与主定理 `disagreementOnlySealsException` 说明：在仅靠分歧触发的系统中，若没有覆盖 `x` 的独立后果观察 `some (q, b)` 出现在 `coupledObsTrace`，`x` 就被钉死在旧规则 `base x` 上。同一有限载体上，`fullRecoverySys` 可恢复并稳定于 `false`，而切断错误反馈线（`cutErrorFeedbackSys`）或切断自观察/本地状态保持线（`cutSelfObsSys`）均破坏恢复。
- **已知缺口：** 把 `DynamicWriteGraph` 的能力图演化真正耦合进内生修订主干仍属开放工作。

**保守扩展特例：[`OpenRevision`](../formal/Dao/Core/Structure/OpenRevision.lean)（严格 `#[]` 零公理）。** 把五件事（状态载体、观察词表、写权限图、定义与问题表）并列打包进快照 `RevisionState` 与修订步 `OpenRevisionStep`，对应 `PatchTransition` 中 `Unchanged := fun _ => True` 的特例，并遵守明确的**反重言纪律**。过程、观察、守卫与问题表共用同一载体与嵌入；除此之外，模型没有规定各部分如何相互影响，总定理 `openRevisionPreserves` 是五条分别证明的事实的合取。

这里的修订是保守扩展。旧状态之间的转移一条不增、一条不减（`openRevisionKeepsOldSteps`，来自 `stepPres` 与 `stepReflect`）；加上 `NoEscape`，从旧状态出发的轨迹走不出旧状态的范围，旧状态之间的轨迹也恰是原来那些（`conservativeExtensionTraceIff`）。后继状态是模型的输入，旧状态里没有什么产生它或选出它。因此，改正旧行为，以及由系统自己选出这次修订，都不在模型之内。所举的例子也很有限：`openRevisionBoolUnfoldingWitness` 的链上只有问题表在变，`movingWriteGraphStep` 里只有写图在变。

### 假设 vs. 推导 vs. 明确未回答

| 类别 | 具体内容 |
|---|---|
| **显式假设（Assumed）** | ① 带 `stepPres` 与 `stepReflect` 的 `CarrierExpansion`（每个修订步自带），以及 `NoEscape r.exp`（嵌入值域不泄漏出界）；② `GuardPush`（旧守卫判断在嵌入态上保持）；③ `VocabStep`（存在粗化映射 `coarsen : O₂ → O₁` 使 `obs₁ = coarsen ∘ obs₂ ∘ emb`）；④ `NonRetroactiveCone`（旧 `DefGraph` 良基、可判定原语、依赖锥内边与 `DefSpec` 一致、两侧局部满足且**锥内原语不重绑定**）；⑤ **操作性** `Reach ocapNoPullProcess st₁.writeCfg st₂.writeCfg` 步进纪律（含 `policyTainted` 持久、检查 `¬ policyTainted src`、派生节点 `policySpawn` 带污点；冻结锚点值另需 `ocapPolicyInternalProcess`），从 `DynWellFormed` 且锚点已分配、未受污染的初态出发；⑥ `r.qRetain`（旧问题行在新载体上仍可表示）；⑦ 仅 `openRevisionDiagonalOpenness` 另需：各代共用同一载体且嵌入为恒等（`hEmbId`，过程因而代代相同，见 `openRevisionChainFixesProcess`），并且每一代问题表都补入上一代的对角缺口（`hChase`）；后者是假设，不是推出来的。 |
| **真正推导（Derived）** | ① `openRevisionPreservesCone`：密封依赖锥 `DepCone` 上全节点估值不变（锥外仍可自由改写）；② `openRevisionTransfersViability` 与 `openRevisionBeliefTraceCompat`：`ViabilityKernel`、`Gfp` 及与 `coarsen` 相容的信念轨迹守卫迁移；③ `openRevisionPreservesDistinction` 与 `openRevisionPreservesClosedAndSummary`：既有区分、`Closed` 与 `ExactSummary` 不丢失；④ `openRevisionNonCapture` 与 `openRevisionFrozenAnchorInvariance`：**由 `ocapNoPullProcess` 与 `notWriteClosureIffNonemptyAirGapCut` 推出** `¬ WriteClosure` 与 `Nonempty (AirGapCut ...)`——**绝不在后态上直接假定 `AirGapPreserved`**。这是对规则的安全不变量归纳：步进规则本身禁止向闭包外的目标推边、禁止从受污染源拉边，也没有给已分配节点授予写权限的操作（`ocapNoPullStepKeepsOldWriteAuthority`）；证明的是这些规则合起来够用，不是任意自我修订都不会被捕获；⑤ `openRevisionDiagonalOpenness`（例子见 `openRevisionBoolUnfoldingWitness`）：沿满足 ⑥ 与 ⑦ 的链得到对角开放性（`neverReturns`），所以不适用于载体增大的链。问题保留本身就是前提 ⑥。 |
| **明确未回答（NOT Answered）** | 条件性保持只说明「**若**上述护栏成立，哪些结构不变量得以存续」。它**不**证明任何现实软件、机构或运行时满足 `NoEscape`、`VocabStep`、`NonRetroactiveCone` 或 `ocapNoPullProcess`；更**不**解释现实中的后来者**凭什么发现**模型之外的错误并主动改向（`验 ⊭`），也**不**裁定该保留哪套守卫、词表或锚点（`独 ⊭`）。 |

此外，`openRevisionComp` 与 `OpenRevisionGuards.comp` 证明修订步与护栏可沿链复合（`noEscapeComp`、`guardPushComp`、`VocabStep.comp`、`NonRetroactiveCone.comp`）。

### 扩展之后，还能不能只凭读数放心地选？

上面传下去的是「怎么走都守得住」。只凭眼前读数去选动作的人，要问的是另一件事：原来凭读数就能放心地选，系统扩展之后还能吗？[`keptAfterExtension`](../formal/Dao/Core/Structure/ChoiceAfterExtension.lean) 给出两个条件：原来分得开的旧处境，新窗口仍然分得开；新来的处境，没有一个读起来像原先选得放心的旧处境。这里允许新增动作，也允许新动作通往新处境。另有两件事是假定的：旧动作在旧处境里的结果照旧；原来守卫成立的旧处境，扩展之后守卫仍然成立。

第二个条件很容易漏掉。[`lookalikeTakesTheChoice`](../formal/Dao/Core/Structure/ChoiceAfterExtension.lean) 里，旧处境守得住，新处境也守得住，只是要用相反的动作。分得清时两处都能选对，看成一样时两处都没有放心的选择。可见新处境本身不必危险。只要它读起来像旧的，两处又没有同一个安全的动作，选择就丢了；若有一个动作，在读数相同的每一处都安全，而且只通往仍然选得放心的处境，就什么也没丢。对一个已经定下、仍分得开旧处境的新窗口，若想不论新处境里会发生什么都保住选择，第二个条件恰好充要（`keptWhateverIsAddedIff`）。

丢掉的是「读数能告诉我这样做安全」，不是守卫本身。若原有一套做法守得住旧处境，新读数下也还认得出它在那里该做哪个动作，照做仍然守得住（`oldRuleStillKeeps`），只是单看读数已经不知道自己是不是还在旧处境里。

同一个问题放进一个对齐的模型：[`SuccessorReading`](../formal/Dao/Alignment/Theory/HandoffReading.lean) 沿用 `GenerationalHandoff` 的交接模型，参数须满足 `FollowableHarmony`（其中包括：余量付得起一次修订，运作所得多于所耗），看实际历史走得到的所有状态。第一次交接之前，公开报告够人放心地选，但这里保得住的选法只有继续运作：一旦交接，报告就不够了；第一次交接之后，它在哪个状态都不够，因为它没有写明「眼下是否有一次修订该做」（`reportEnoughIff`）。一份读数处处够用，当且仅当它总能显示这一点（`enoughEverywhereIff`），所以在原报告上补这一位就够了。

这个模型里没有哪一步会让守卫失守（`bodyEverywhere`）。接手的人缺的，是知道眼下哪个动作做得成：有修订待做时只能修订，没有时偏偏不能修订。修订前后报告相同、又没有共同可用的动作，早先已经证过（`harmonyArtifactHidesRevision`）；一次性恢复需要的也正是这一位（`OnlineHandoff.recoveryIffReadsPending`）。这里换成每一步都只凭读数选，答案仍是它。这只说给定模型里的报告，不说现实机构的报告也缺这一位。

### 门控变更、自我背书与可再修订标准

上文 `OpenRevision` 不涵盖改正旧行为或失效标准的修复。[`StandardSoundness`](../formal/Dao/Core/Structure/StandardSoundness.lean)（`#[]` 零公理）把门控变更、自我背书限制与可再修订性接回现役核与[第五章](#ch5-knowing-keeping-acting)的 `Deadlines`：
- **门控变更：** 当非允许步保持某量或性质（`KeptBy`、`PreservedByAt`、`ReflectedBy`）时，沿轨迹的变化或离开可定位到一次允许步（`changeLocated` 需值域 `[DecidableEq]`，`leavingPassesAllowed` 需允许谓词可判定）；对一切过程要求命题门控的起源律，恰好等价于双重否定消除（`originOfPropositionsIff`）。
- **自我背书与组合：** 当标准生成 `form` 与评判 `eval` 都只读同一视图 `view` 时，自我背书不能可靠授权在同视图另一构造上失败的目标（`selfEndorsementCannotAuthorizeOfReads`，并经 `Boundaries.ParamIndep` 与 `Observation.Unread` 给出 `selfEndorsementTrivial` 与 `captureSelfEndorsementCannotAuthorize`）；反面见证 `selfEndorsementSoundWitness` 说明当目标本身读取标准时，自我背书仍可精确。可靠标准在并池、细化、粗化损失与委托链下组合（`soundForPool`、`soundForRefine`、`soundForLostCoarser`、`soundForChain`、`exactChainClosed`）。
- **可再修订性与及时修复：** `ReRevisableBy` 要求只有允许步能改动标准（`KeptByAt`），且每个可恢复的失败态都有修复轨迹。在步封闭区域内若无允许步可走（`SilentBy`），任何可恢复的失败态即推翻可再修订性（[`ReRevisableBy.notOfSilenced`](../formal/Dao/Core/Structure/StandardSoundness.lean)；单/多行动者与规则捕获版本见 `ReRevisable.notOfSilenced`、`ReRevisableAmong`、`notOfRuleCapture`，后者显式要求规则序自反且传递）；尖锐见证说明静默阻障缺不了 `only` 前提（`silencedNeedsOnly`），且处处可修未必收束（`reRevisableNeverSettles`：每态仍可达失败，但并非每条无限运行必遇失败）。在固定过去、允许改写未来的过程 `courseProcess` 上，给定可再修订性与不可回头点 `NoReturnAt`，失败态存在保住目标的修复当且仅当修复在不可回头点之前启动，完成可落在修订后轨迹的更晚时刻（[`ReRevisableBy.repairsInTime`](../formal/Dao/Core/Structure/StandardSoundness.lean)）。这些条件为何是标准正当性所必需，在这里只作论证、未经证明；正当性仍须从外部给出（`独 ⊭`）。

### 五条删前提尖锐反例

每条反例都保留「其余保持」一栏所列护栏，只破坏所指的一项。第四行放宽的推边规则同时改了两个子句：对目标的检查与污点更新。这里没有针对 `qRetain`、`DynWellFormed` 或锚点未受污染这几项前提的反例；`GuardPush` 的反例见 `SpineBus.dropGuardPushBreaksForwardTransfer`：

| 反例定理 | 被删前提 | 其余保持 | 崩坏后果 |
|---|---|---|---|
| `dropNoEscapeBreaksRevision` | `NoEscape` | `GuardPush`、`VocabStep`、`NonRetroactiveCone`、`AirGapCut` | 旧态在 `ViabilityKernel` 内，嵌入后跌出 |
| `dropVocabRefinementHidesSplit` | `VocabStep` | `NoEscape`、`GuardPush`、`NonRetroactiveCone`、`AirGapCut` | `Bool → Unit` 粗化抹掉旧区分，造出 `FiberSplit` |
| `dropDepConeSilentlyRebinds` | `noPrimRebind`（锥内） | 两侧 `SatisfiesDefSpecOn` 及全部其他护栏 | 密封命题静默从 `5` 翻为 `4` |
| `dropOcapNoPullCapturesAnchor` | `ocapNoPullProcess`（改为允许 `relaxedPushAddEdgeStep`） | `NoEscape`、`GuardPush`、`VocabStep`、`NonRetroactiveCone` | `.anchor` 被卷入 `WriteClosure`，一切 `AirGapCut` 破灭，合法 `policyPut` 可改写为 `1` |
| `dropOcapDeputyCapturesAnchor` | `externalAddEdge` 上的 `¬ policyTainted src`（混乱代理） | `NoEscape`、`GuardPush`、`VocabStep`、`NonRetroactiveCone` | `.anchor` 被捕获，随后合法 `copyEdge .ai .anchor` 改写为 `1` |

### 相遇闭包、多方沉淀与尺度相对性

在无预设目标函数的多系统相遇与开放组合中，[`EncounterSediment`](../formal/Dao/Core/Structure/EncounterSediment.lean) 沿 `Continuation.Same`、`Fixpoint.BestSound`、`OneOperator.CanKeep` 与 `Boundaries.ParamIndep` 划出四层精确能力界与不可能性墙：

1. **端口守恒与行为结合律坍缩：** 固定端口双向耦合不细化全端口同余（`portCouplingPreservesAllCongruence`）。在从初始种子 `G₀` 累积生成的分段相遇闭包 `StageSame n` 上，只要相遇运算模 `StageSame 0` 满足行为结合律，一切高阶阶段皆坍缩回第 0 阶（[`behavioralAssocCollapsesStages`](../formal/Dao/Core/Structure/EncounterSediment.lean)；字面结合律 `assocCollapsesStages` 为 2 行推论，3 态见证 `nonLiteralBehavioralAssocCollapseWitness` 证明字面结合律过强）；反之，单种子非结合 3 行运算 `towerMeet` 生成无穷严格细化塔（`nonAssocInfiniteTowerWitness`），同时也构成算术组合垃圾发生器。
2. **多方因子重置的容错持久界与铁墙 I：** 以多方乘积上的规范坐标重置 `wipeK` 与单态同步恢复定义 `FactorSediment := BestSound (seqRel (wipeK k blank) (pairRel recover)) (factorGuard ...)`。凡相异坐标可被长度 `≤ k` 列表覆盖者一轮归零（`hammingSupportLowerBound`），清除瞬态、孤立死时钟、非耦合锁存器与 `≤ k` 回音室；3 态鞍点 `saddleRefutesTransitivity` 表明它本质是吸引盆分离 apartness 而非等价商，在子集 `K` 上余传递时其否定才成等价关系（`cotransitiveMakesQuotient`，可判定下充要 `cotransitiveIffQuotientDecidable`）。但容错持久性对任意字母表的 `(2k+1)`-份多数表决复制哈希完全盲目（`replicatedHashPassesFactorSediment`），而裸相遇系统内的自滤算子则撞上 `Lfp`/`Gfp` 两难（`selfFilterLfpGfpDilemma`：`Gfp` 放行孤立寄生团伙，`Lfp` 在吸收种子下坍缩回 `Ker obs`）。
3. **全主体重置与精确外部锚定：** 对封闭主体擦除全部坐标令一切内部 `FactorSediment` 区分归零（`totalResetEliminatesAllInternalDistinctions`）；在耦合载体 `A × E` 上，主体区分跨全主体重置可恢复当且仅当当前主体分离且外部载体锚定（[`totalResetRecoveryIffExternalAnchor`](../formal/Dao/Core/Structure/EncounterSediment.lean)，并蕴含 `e₁ ≠ e₂`；见 `externalAnchorWitness`）。
4. **动态外部寄生同构墙与尺度相对性：** 即使同时送出主客切割与全主体重置，只要可变主体 `A` 耦合到动力学对称的双外部伙伴 `E₁, E₂`（`DualExteriorSys.SymmetricExterior`），`swapExt` 即为精确过程自同构，保持转移、`CanStep`、`CanKeep`、全主体重置与等变 `Gfp`/`Lfp`，迫使一切自同构不变的无目标判据对 `E₁` 与 `E₂` 一视同仁（[`externalParasiteIsomorphismWall`](../formal/Dao/Core/Structure/EncounterSediment.lean)；2-bit 见证 `parasiteTwoBitWitness` 中两者皆深度耦合生死且扛住全主体重置）。外扩尺度可借跨环境对照（`crossEnvControlWitness`）或独立第三方伙伴 `E₃` 的开放/排他锁死（`thirdPartnerOpennessWitness`）打破局部寄生同构（`scaleExpansionBreaksLocalParasite`）；但在任意封闭尺度 `A_L` 上，共延对称寄生锁都会原样复现同构墙，并经 `Boundaries.ParamIndep.entailsIffUniversal` 归回 `独 ⊭`（`scaleClosureRegressWall`）。

本模块标定的是无目标相遇与沉淀的能力边界与同构不可能性墙，**不**宣称闭合原 `Q14` 正半边（「无预设目标下自发长出有意义新区分」）。

---

<a id="ch9-alignment-sharpness"></a>
## 9. 对齐实例与前提独立性总览

以下四个严格零公理（`#[]`）模块将主干直接实例化到对齐问题上：

- **[`CompatCore`](../formal/Dao/Alignment/Theory/CompatCore.lean)（上半部骨架）：** 不可重置的义务死线 `dueFloor`（`waitRestorePerpetualDeprivationSeparation` 分离允许永久 `wait` 拖延的滚动恢复与强制到期履约）；三层建设性失守阻障 `L_all → L_adv → ¬ V`（`notViableToLosingAdvImpliesWEM` / `Markov` 说明逆向需要经典逻辑）；先冻结常选菜单再取观察的自由度塔 `F_k^obs`、`F_∞^obs`（`menuFreezingRegressionCounterexample`）；动态持续兼容核 `PersistentCompat`（`W_R`）与 `landedCatchSurveyRestoresPersistentCompat`；去中心化矩形兼容性 `rectangularCompatibilityIff`。
- **[`VortexAndRepair`](../formal/Dao/Alignment/Theory/VortexAndRepair.lean)（下半部动态引擎）：** 引擎 A 以 `eventualLossIffWriteClosure`（无锁初态 `L_0 = ∅` 时为 `eventualLossUnlockedIff`）及其对偶 `durableSurvivalIffAirGapCut` 刻画最终失守，前提是负担单调不减、每次增加都有来源（`causalAttribution`）、持续受压必再增加（`pressureProgress`）；并给出一个写定的四步护栏回路，其中每一步最终都失守（`guardLoopLossWitness`），另证零异议不能作证（`guardZeroDissentCannotCertify`）；引擎 B 以修复后的系统已有 `AirGapCut` 为前提（在此模型中与永久存续等价），得出 `durableRepairPreventsRecapture`，并与仅重置状态的再落陷阱（`stateOnlyResetGetsRecaptured`）对比；它没有说明修复怎样造出这道割；引擎 C 给出公平匹配停止 `uniformStoppingIff`、`landedCatchConservationSeparation`（强制最大化把新增余量 `3` 压到 `0`）与冲击鲁棒性代价 `BestSafeShock`。
- **[`CompatBoundary`](../formal/Dao/Alignment/Theory/CompatBoundary.lean)（跨半部统一边界）：** 统一约化 `persistentCompatReductions`（`W_∅ ↔ V^obs`、对权利反单调、`W_O ↔ F_∞^obs`）；有限必选违约轨迹与不可避免损失证伪（`requiredTraceRefutesCompatibility`、`unavoidableLossRefutesCompatibility`）；`voluntaryRepairRestoresCompatibility`：每条受护通道的 `AirGapCut`，连同上限一致与各时刻的负载对应，只保证受护负载不越上限；由此足以守住底线（`hFloorOfGuarded`）、修复后区域每步都有不离开该区域的共同动作、该区域对所需权利封闭，都是另立的假设；仅差一条反馈边的双通道反事实 `twoChanCounterfactualSeparation`；`uniformStoppingCompatibilityIff`、`shockMovesDecisionBeforeSurvey` 与 `erosionRefutesTimelyCorrection`。
- **[`CostlyGenerativity`](../formal/Dao/Alignment/Theory/CostlyGenerativity.lean)（稀缺预算、零错通道与昂贵存续）：** `BudgetedOptions` 证明全子集前提下预算可加（`jointBudgetFeasibleIff`；`scarcityJointInfeasibleWitness` 说明各自可承受的任务合取可能超出联合预算），而删去全子集前提（`envRestrictionBreaksKeepsAndTransfer`，该定理不含预算）破坏 `KeepingOptions.keepsIff` 与 `transferIff`；`ChannelDominance` 证明确定性零错最坏情形下四路等价（`zeroErrorDominanceEquiv`，非贝叶斯 Blackwell），给出 `Fin n` 上三态穷尽划分（`regimesExhaustiveFin`）并接通 `独 ⊭`（`regimeCIsOughtBoundary`）；`CostlyPluralism` 证明在「单文化遇 `.shift` 突变即死」的**显式模型假设**以及 `BothAlive s₀`、`1 ≤ P.gPlur` 前提下，所有因果历史依赖策略的存续充要阈值恰好是 `baseCost + upkeep ≤ yield`（`universalSustainabilityIff`），并接通 `calmPrefixBlindness` 与 `pluralismIsOughtBoundary`。

**相关治理与运行时端点：** [旧刹车](../formal/Dao/Alignment/Theory/BrakeReview.lean)在正门槛下启用后无法靠表决撤销（靠到期恢复，但存在永久开启运行）；[投票交接](../formal/Dao/Alignment/Governance/VoteHandoff.lean)依赖会期与席位；[运行时审计守卫](../formal/Dao/Alignment/Runtime/AuditGuard.lean)（`runtimePassRefinesKernelViability`）将安全限定在 `AuditSafe ∘ obs`；[零导入 Wasm 模块](../formal/Dao/Alignment/Runtime/VerdictWasmModule.lean)（`verifiedVerdictWasm_zero_imports`）验证解码不含导入节 `2`（[消费测试](../formal/Dao/Test.lean)另查回环与零浮点）；历史证据桥 [`OssCommitSplitBridge`](../formal/Dao/Alignment/Quarantined/OssCommitSplitBridge.lean) 隔离在 `DaoQuarantined`。

### 代表性旗舰定理 vs. 删前提反例速览

| 旗舰定理 | 关键前提或条件 | 它不成立时的反例 |
|---|---|---|
| `Triple.outerExactIff`（Ch 1） | 被 `K` 收下的读数下各状态可走一步 | `observedLiveNotJointLive` |
| `SpineBus.dynHomTransfersJointKernel`（Ch 4） | `obsComm` + `StepForward` + `guardPull` | `dynHomJointKernelDropObsCommWitness` |
| `SpineBus.tripleBodyIffDynSysJointKernel`（Ch 4） | `liveGuard` 含 `CanStep` | `tripleBodyDropCanStepWitness` |
| `SpineBus.ziWriteIsolatedIffAirGapPreserves`（Ch 4） | 传递 `causalScope` | `dropTransitivityBreaksAirGapIffWitness` |
| `RecursiveUnit.macroScaleUnitKernelIff`（Ch 6） | `ExactHorizon`、`PooledBudget`、`LocalStepsGlue`、`MacroLedgerCoherence` | `dropExactHorizonCountermodel` 等 4 个独立反例 |
| `HypergraphGluing.joinTreeOfferIff` / `relCycleGluesIffDiag` / `principalBundleGluesIffCyclesTrivial` / `parityGluesIffNoContradiction`（Ch 6） | RIP 连接树 / 限制在域内的复合关系 / 显式生成树 + 全域自由群作用 / 无零掩码奇校验子集 | `kConsistentParityUnsat`、`k4TseitinThreeConsistentUnsat` |
| `GluingObstruction.acyclicOverlapGlues`（Ch 6；只管树边） | 根域非空 + 父先于子 + 边可串行扩展 | `droppingRootNonemptyBreaksGluing`、`droppingParentLtBreaksTreeConclusion`、`droppingSerialExtBreaksGluing` |
| `GluingObstruction.acyclicOverlapGluesGlobal`（Ch 6） | 以上各项 + `SupportedOnTree`（`HypergraphGluing` 特例） | `xorFin3DropsOnlyOff`（仅树外一条） |
| `GluingObstruction.cycleGluesIffHolonomyFixpoint`（Ch 6） | 中间迭代留在顶点域内（`relCycleGluesIffDiag` 的确定性特例） | `holonomyFixpointWithoutDomainStayInsufficient` |
| `MorphismTower.approxGuardMarginBound`（Ch 7） | `guardPull` | `dropGuardPullBreaksGuardTransfer` |
| `MorphismTower.approxDeadlineShift`（Ch 7） | `T ≤ η / ε` | `guardDeadlineCrossedWitness` |
| `MorphismTower.stochZeroSupportCommutes`（Ch 7） | `ε = 0`（精确商） | `posEpsBreaksSupportPreservation` |
| `CoupledEndogenousRevision.disagreementOnlySealsException`（Ch 8；主干） | `localUpdate` 仅读 `(loc, obs world')`；`OpenRevision` 为 `Unchanged := fun _ => True` 保守特例 | `cutErrorFeedbackSys`、`cutSelfObsSys`（对比 `fullRecoverySys`） |
| `OpenRevision.*`（Ch 8；保守特例） | `NoEscape`、`VocabStep`、`noPrimRebind`、`ocapNoPullProcess`（含 `¬ policyTainted src`） | 第 8 章所列 5 条尖锐反例 |
| `CostlyGenerativity.BudgetedOptions.jointBudgetFeasibleIff`（Ch 9） | 考虑一切供给子集；联合预算 `B` 够付 `essentialCost + extraCost` | `SpineSharpness.restrictedEnvBreaksJointBudgetWitness`（只考虑部分供给）；`scarcityJointInfeasibleWitness`（`B` 不够：两项任务各自付得起，合起来付不起） |

凡定理是「当且仅当」的，表中条件可能就是等价式的一侧或其中一部分；这时反例说明的是该条件不成立会失去什么。

覆盖各主干模块的较长对照矩阵见 [`formal/Dao/Test/SpineSharpness.lean`](../formal/Dao/Test/SpineSharpness.lean)，由 [`Dao.Test`](../formal/Dao/Test.lean) 导入。它逐行写明证据与旗舰定理的关系：是删去了某项前提，是等价式中不可少的一侧，还是仅为对照、实例或推论，或是独立成立的见证；有的行还没有反例。若某项前提没有任何一行写明被删去，它的必要性就还没有在那里得到证明。旗舰定理的陈述都完整写出，所以削弱其中一条会使编译失败；多数见证只按名字引用，见证的陈述改了并不会报错。[`Dao.Test.Axioms`](../formal/Dao/Test/Axioms.lean) 跳过 `Dao.Test.*` 模块，因此该文件末尾自带公理检查。

---

<a id="ch10-counterparts-boundaries"></a>
<a id="ch7-independent-inputs"></a>
<a id="2-dual-core-module-reference"></a>
## 10. 经典数学对应与诚实边界

### 经典数学对应（不虚报新颖性）

本主干的实质贡献在于把标准数学构造以严格零公理（核心层 `#[]`）与显式删前提反例组织到可机检的对齐接口中，而非发明新的纯数学分支：

| 主干概念 / 模块 | 经典数学对应 |
|---|---|
| `DynSys`、`DynHom`、`withJumps`、`Continuation.Same` | 余代数（coalgebra）与互模拟 / 观察精化（bisimulation） |
| `ExactHorizon`、`realizedQuotientExistsIff`、`StochDynHom 0` | Kemeny–Snell 马尔可夫核可集总性（lumpability）与精确商 |
| `BestSound`、`Gfp` | 最大不动点（Tarski） |
| `Link.carried`、`Link.originOfEnds`、`Link.noOriginIff`、`Link.lateOrRound` | 良基归纳（前两条）、它的对偶，以及鸽笼原理。`Differences.comesFrom` 就是把 `Link.originOfEnds` 用在两段经过上，`Differences.heldOrFed` 就是把 `Link.lateOrRound` 用在两段经过上 |
| `Differences.settledBy`、`Differences.cutKeeps`、`Differences.forgets`、`Differences.inTimeIff` | 各部分都是已知的：非干扰；没有反馈的有限系统只取决于最近几次输入；看见和行动都要花时间的控制 |
| `ViabilityKernel`、`JointKernel`、`Triple.body` | 不变核（invariance kernel）：**每一条**轨迹都留在守卫里。后两者的轨迹还可以在读数相同的状态之间跳换，`body` 的守卫还要求走得动。`ViabilityKernel` 名字里虽有 viability，它不是 Aubin 的存活性核 |
| 读数能分清每个状态时的 `CanKeep`（`canKeepSeeingAll`）；`CompatCore.Viable` | 稳健的（有保证的）存活性核：每一步都有一个动作，它的**所有**结果都仍留在这个核里。每个动作只有一个结果时，它就是 Aubin 的存活性核。结果不止一个时，Aubin 只要求**某个**后继留下，对应 `CompatCore.Avoidable` |
| 一般的 `CanKeep` | 在读数上进行的安全博弈，一个动作要在同读数的每个状态都可用才许选。赢了它，就足以赢下部分观察的安全博弈（`canKeepWinning`），反过来不必（`rememberingCanHelp`） |
| `acyclicOverlapGlues`、`cycleGluesIffHolonomyFixpoint`、`HorizonAtlas` | Freuder (1982) 树形 CSP 无回溯一致性与 Čech 0-上链 / 离散和乐（holonomy） |
| `InformationGap`、`zeroErrorDominanceEquiv`、`asymmetricVisibilityIntersectionWitness` | Blackwell (1953) 信息比较（`zeroErrorDominanceEquiv` 是确定性零错版，`InformationGap` 带概率，有限情形的原定理见 `Blackwell.dominatesIff`）与 Witsenhausen (1976) 混淆图 / 非经典信息结构 |
| `StochDynHom.comp`、`StochChain.fold`、`tvDistDpi` | Dobrushin 收缩与总变差数据处理不等式（TV DPI） |
| `Openness.claimsGap`、`SelfReferenceBoundary.noTotalSelfTruthPredicate` | Cantor / Lawvere / Tarski 对角化不可定义性 |
| `ocapNoPullProcess`、`AirGapCut`、`ModularWriteIsolated` | 对象能力（object-capability）非干扰、污点单调性与有向图割集 |

### 诚实边界与已知未统一清单

**形式证明之外仍须独立给出：** 水位表还能显示「稳定」，取水人却可能已经换了。谁有权取多少水、哪种损失算失败、谁能喊停，由[我们愿意承担的方向](../THEWAY.md)与当事人的实际处境决定；现实中哪些轨迹真的可能发生，回到[实测、反例与撤回记录](../empirical/TESTS.zh.md)查。

- **模块定性与已知未统一项（详见[只读主干审计快照](design/formal-spine-review/SPINE-AUDIT-2026-12-22.zh.md)与[孤岛及服务器发布门禁收口档案](design/formal-spine-review/ISLANDS-AND-RELEASE-CLOSURE.zh.md)）：**
  - **已分类登记的独立 Rank-1 领域分析模块**：在 <!-- auto:analysis_total -->98<!-- /auto:analysis_total --> 个 `Dao.Analysis.*` 叶/子模块中，<!-- auto:analysis_connected -->80<!-- /auto:analysis_connected --> 个传递连通至 `Dao.Core.*`，其余 **<!-- auto:analysis_standalone -->18<!-- /auto:analysis_standalone --> 个独立分析模块**（`Decision` 3 个：`DelayedQuestion`、`ReadBudget`、`TimelyReply`；`Dynamics` 11 个：`EligibilitySNR`、`FeedbackWeight`、`FieldNoether`、`LieAlgebraDynamics`、`NoetherConservation`、`PhaseResponse`、`RecentInput`、`ReciprocalResponse`、`SymmetryFlowBridge`、`SymplecticPoisson`、`WalkFeedback`；`Geometry` 3 个：`RenouNetwork`、`ReturnDimension`、`SignalDimension`；`Logic` 1 个：`AczelUniverse`）均已归类为 `extension`（零 `spine` 挂靠），并由 `formal/layers.toml` `[policy].standalone_analysis_modules` 与 `check_architecture.py` 双向强锁。其中 `Geometry` 3 个已被核心连通桥模块下游导入，`Logic.AczelUniverse` 已被核心连通的 `XingConsistency` 下游导入（用于在 `PureLiEnvWf 5` + `PureLiSigWf 5` 前提下证明 `XingDesc*` 特定界定的纯 `WallMask.li`〔不含 `fix`〕受限 `Sort 0..5` 片段的相对一致性，含 `WallMask.yun` 混墙零污染、宇宙多态 `cast.{0..3}` 见证，以及覆盖 15/15 `wenCoreDescEnv` 旗舰归纳族的直接核验器定理 `SmallEnvSig2`）；其余 14 个为连续物理、实数定量或 Bellman/延迟决策扩展，刻意不强行硬接回秩 0 核心（防假连接与借声望）。
  - **已落实的 `layers.toml` 收紧与平行原语收敛状态**：主干审计曾建议降级的 9 个叶模块已全部落为 `extension`。现行 `Dao.Core.Spine` 已进一步收紧：提升 `Differences` 与 `JointChoice` 为 `spine`；将 `AdaptiveSerialSync`、`CrossModelTransfer`、`LocalRegeneration`、`NondetSerialSync`、`OperatorGenesis`、`ProbeCycle`、`RepairEvidence`、`Segments`、`SerialStream` 与 `CoupledWeb` 移为 `Dao.Core` 下的 `extension`；8 个 `SelfKeeping` 模块独立迁入 `Dao/Core/SelfKeeping/{SelfKeeping,ComingBack,GoingOn,Upkeep,Renewal,Rebuilding,MutualMaking,RunningDown}.lean`；`SignalDecoderDuality` 更名为 `SignalCapacityAndWires`。6 类平行原语家族（`Reach`/传递闭包、转移系统打包、商的存在性、写隔离/非干扰、裁决/结果类型、迭代算子）中，[`SpineBus`](../formal/Dao/Core/Structure/SpineBus.lean) 已在 §§1–5 收束可达性、转移打包与部分写隔离，并于 **§6 合并统一裁决格 `CanonVerdict`**（`allow ≤ openLocus ≤ obstruct`、`CanonVerdict.join` 与 6 个核心裁决适配器；对齐侧再经 [`VerdictAdapters`](../formal/Dao/Alignment/Runtime/VerdictAdapters.lean) 与 [`Dao.Alignment.Spine.ofContestationStatus`](../formal/Dao/Alignment/Spine.lean) 接入），于 **§§7–9** 补齐商存在性、剩余写隔离桥梁及迭代算子统一。仍留作边界外未合并的仅为跨目录/extension 原语（如 `NondetSerialSync.NoisyQuotientSyncedOn`、`CausalPoset.FramedAction`、`MacroUnit.FramedWeb`、`SerialStream.outerFramesPreserved`）。
- **其余层级各自带有独立前提：**
  - **分析层：** [信念综合](../formal/Dao/Analysis/Decision/BeliefSynthesis.lean)的 `finiteExecSynthesis` 另需有限载体、可判定性与穷尽动作表；[`anytimeVilleInequality`](../formal/Dao/Analysis/Decision/SequentialDetection.lean) 只给有限期限内的界；[散度](../formal/Dao/Analysis/Probability/Divergences.lean)里 `klDivDpi` 需 `AbsCont p q`，`donskerVaradhanBound` 另需 `AbsCont q π` 与 `β > 0`。
  - **学习层：** 从[离散关系模型丢失什么](../formal/Dao/Learning/Discrete/RelationalGenesis.lean)（`extension` 扩展模块，已从 `spine` 移出）到[神经表征限制](../formal/Dao/Learning/Neural/CompressionAndGrokking.lean)都依赖具体更新规则；[`EoSHypocoerciveTube`](../formal/Dao/Learning/Neural/EoSHypocoerciveTube.lean) 研究冻结的替代映射（`extension`），跨层调用可从 [`Mechanistic`](../formal/Dao/Alignment/Bridges/Mechanistic.lean) 追起。
  - **交班尺度上的四个交汇点：** [同读数保差](../formal/Dao/Learning/Neural/ResidualReadout.lean)、[WriteTrace](../formal/Dao/Analysis/Probability/WriteTrace.lean)、[DelayedQuestion](../formal/Dao/Analysis/Decision/DelayedQuestion.lean) 与 [LearnedReading](../formal/Dao/Alignment/Theory/TrayFeedback.lean) 在[概念重发现笔记](notes/REDISCOVERING-CONCEPTS.zh.md#findings)里相遇；代际交接见[生成与可跟随性](design/q14-q15-genesis-and-followability.zh.md#handoff-order)。

### 归档边界与历史区分速记（只读指向）

下列归档锚点不迁入现役主干，仅作边界补正与只读索引，均受其各自模型假设约束：

- **补正仅按未来端口同答的 `Continuation` 读法（`organizing-action`）：**
  - **事后追问截止期：** 见 [`FUTURES.md`](../history/explorations/direction-review-20261216/organizing-action/FUTURES.md#L102)——固定对立策略、终端口可观、且在写后才选定截止期时，恰需 `n+1` 个可区分记号（事前选定截止期只需 1 位）；
  - **进行中活动相位隐匿：** 见 [`TAKING-OVER.md`](../history/branches/organizing-action-20261216/docs/design/direction-review/organizing-action/feedback/TAKING-OVER.md#L19)——完全相同的接收器状态仍可掩盖正在进行的输入生成过程之不同相位。
- **三条只读归档学习边界（严守原证范围）：**
  - `FiniteSampleNonlinearDiscovery`（`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/finite-sample-nonlinear-discovery/FiniteSampleNonlinearDiscovery/ExponentialDegreeAndDriftWall.lean`）：构造的带噪超立方体两点族在固定余量与非平凡误差下给出指数样本下界（一般阶梯解释尚未证）；
  - `CoTUnfoldingAndMemoryDuality`（`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/CoTUnfoldingAndMemoryDuality.lean`）与 [`AttentionTrainingAndICL`](../history/pieces/learning-and-ml/lean/statistical-learning-bounds/StatisticalLearningBounds/AttentionTrainingAndICL.lean)：分别给出模型特定的不可分辨性与定权前缀敏感性，均不证明已部署模型中不忠实推理的普遍发生率；
  - [`VCRademacher`](../history/pieces/learning-and-ml/lean/statistical-learning-bounds/StatisticalLearningBounds/VCRademacher.lean) → `Becoming.FreeMass`：归档假设下的**单向**打散桥（非 `↔` 双向等价，逆向需另证）。
- **`Q14` 保持开放：** 无预设菜单、电路或探针下的自主区分生成仍无正面解答；上述只读锚点仅标定已知边界，不替代正面解答。

回到池边：如果你看见这张图里漏掉的一步，把它补上——哪条定理还适用，哪个旧判断已经失效，谁还来得及改？也可以换到[两块门牌，补一条别人能重放的记录](notes/REASON-IN-USE.zh.md#try)。

---

<a id="appendix-pillars"></a>
## 附录　四柱检索索引与术语对照

四柱（`P1`–`P4`）仅作定理检索索引；为什么放弃「动力学可正交分解为四柱」的主张，见[早期主干审阅](design/formal-spine-review/SPINE-REVIEW.zh.md)。

| 检索柱 | 关注问题 | 核心入口 |
|---|---|---|
| **`P1` 观与盲** | 摘要合并何时致盲、有限日志与参数纤维边界 | [`Observation`](../formal/Dao/Core/Kernel/Observation.lean) · [`FiniteLog`](../formal/Dao/Core/Kernel/FiniteLog.lean) · [`Boundaries`](../formal/Dao/Core/Kernel/Boundaries.lean) · [`SurgicalIntervention`](../formal/Dao/Core/Structure/SurgicalIntervention.lean) · [`MorphismTower`](../formal/Dao/Analysis/Quotients/MorphismTower.lean) |
| **`P2` 存与耗** | 存续核 `Gfp`、信念过滤、耗散预算与干预死线 | [`Fixpoint`](../formal/Dao/Core/Kernel/Fixpoint.lean) · [`JointKernel`](../formal/Dao/Core/Kernel/JointKernel.lean) · [`BeliefFilter`](../formal/Dao/Core/Kernel/BeliefFilter.lean) · [`OrderedScale`](../formal/Dao/Core/Dissipation/OrderedScale.lean) · [`Deadlines`](../formal/Dao/Core/Dissipation/Deadlines.lean) · [`ReserveDuration`](../formal/Dao/Core/Structure/ReserveDuration.lean) |
| **`P3` 合与阻** | 跨尺度递归闭合、局部一致与全局粘合阻障 | [`RecursiveUnit`](../formal/Dao/Core/Structure/RecursiveUnit.lean) · [`HypergraphGluing`](../formal/Dao/Core/Structure/HypergraphGluing.lean) · [`GluingObstruction`](../formal/Dao/Core/Structure/GluingObstruction.lean) · [`OrderAndCycles`](../formal/Dao/Core/Structure/OrderAndCycles.lean) · [`HorizonAtlas`](../formal/Dao/Core/Structure/HorizonAtlas.lean) · [`CoupledWeb`](../formal/Dao/Core/Structure/CoupledWeb.lean) · [`ReservePool`](../formal/Dao/Core/Dissipation/ReservePool.lean) · [`RecordedFeeding`](../formal/Dao/Core/Structure/RecordedFeeding.lean) · [`OpenInterfaceContracts`](../formal/Dao/Core/Structure/OpenInterfaceContracts.lean) |
| **`P4` 展与开** | 对角化不可尽言、自指边界与开放修订 | [`Openness`](../formal/Dao/Core/Kernel/Openness.lean) · [`SelfReferenceBoundary`](../formal/Dao/Core/Structure/SelfReferenceBoundary.lean) · [`CoupledEndogenousRevision`](../formal/Dao/Core/Structure/CoupledEndogenousRevision.lean) · [`OpenRevision`](../formal/Dao/Core/Structure/OpenRevision.lean) · [`SpineBus`](../formal/Dao/Core/Structure/SpineBus.lean) · [`CausalCompression`](../formal/Dao/Core/Structure/CausalCompression.lean) · [`StandardSoundness`](../formal/Dao/Core/Structure/StandardSoundness.lean) · [`EncounterSediment`](../formal/Dao/Core/Structure/EncounterSediment.lean) |

### 术语对照

`Triple` / `ZiCore`（观测单元 / 「子」）· `Closed`（关系封闭）· `FiberSplit`（纤维分裂）· `BestSound`（最大可靠封闭核）· `ViabilityKernel`（存续核）· `KnowsAlways`（当前确知始终安全）· `JointKernel`（联合存续可读核）· `DynSys` / `DynHom`（统一动力学系统 / 态射）· `ScaleUnit`（跨尺度递归单元）· `OverlapSystem`（局部重叠系统）· `StochDynHom(ε)`（`ε`-近似随机态射）· `AirGapCut`（防捕获气隙割集）· `DepCone`（定义依赖锥）· `验 ⊭`（同前缀异安危时不能精确认证）· `独 ⊭`（同一动力学容许冲突取向时，单凭它不能决定取舍）。
