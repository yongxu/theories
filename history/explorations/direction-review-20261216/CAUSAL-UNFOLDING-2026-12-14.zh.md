# 从一步变化，何时能恢复事件和必要先后？

2026-12-14　[研究入口](README.md) · [当前综合](ROADMAP-2026-12-12.zh.md#synthesis) · [上一次的因果对象草案](CAUSAL-OBJECT-2026-12-12.zh.md)

单次记录按时间排开总是一条线，只能告诉我们哪一步写在前面。要说事件 $e$ 是 $f$ 的必要前提，得看所有可达状态，凡发生 $f$ 都已有 $e$。这里连 $e$、$f$ 都不预先编号，先问何时能从一步变化本身认出它们。当且仅当可达部分的一步和可达关系满足下文四条条件时，原状态与一步能如实表示为有限事件累积。

[若连状态和一步也未给定](causal-order/history/README.zh.md#start)，可先看上游如何从原始经历上的反复提问导出状态类、可达序与最小一步。[若连直接问题也没有](causal-order/formation/README.zh.md#start)，可再往上游看局部多输入组合如何仅凭能否形成生出区别。

<a id="ren"></a>
## Ren 确认的方向

> 我对因果的理解是它的模型 - 至少应该是个dag，但是现在你的模型和交换，建立在一个一维的line上面，至少从我的感觉来说。你可以研究一下 给我个回复吗

我们讨论了怎样从局部相互作用推出事件依赖，以及一次相遇怎样改变后来的相遇条件。Ren 随后确认了这个方向。

> 我也认为应该这样做下去，请先记下来，然后探索如何具体执行和推进，给我一个计划

审视早期局部模型后，Ren 要求回到普遍数学结构。

> 不要从具体例子的证明，直接就延伸至普遍，思考也不要在这些小例子上，求真，用数学，形式化的方法，建立在普遍之下，而不是这种还原过的例子从新拿过来影响我们普遍规律的证明

先前工作偷借了动作和次数，又把应用里的干预当成一般方向。现在直接检验原关系的充要条件，旧证据移入下游[条件应用记录](revisable-learning/APPLICATIONS.zh.md#start)，不能凭成功个案挑选一般假设。

往更上游追问状态和一步本身从何而来时，Ren 进一步明确了这一方法。

> 从原问出发，寻找一般结构，证明成立条件与边界，再让具体情形成为它的推论

<a id="start"></a>
## 一步变化何时能读作事件累积？

[序结构基础](causal-order/OrderBasis.lean)只输入状态集 $S$、起点 `root` 与无标签一步 $x \to y$，允许无穷与回路，记 $x \le y$ 为零步或有限步可达。[可达子系统](causal-order/Reachable.lean)取从起点实际可达的部分 `D.active`，保留全部可达关系与出发的一步。

要保留原状态的区别和每个原始一步。只要从起点能走到非空回路（包括自环），每步只增一件事就必然失真。不可达处的回路不影响判定。若两种机制有完全相同的起点、终点，输入的一步关系已经无法区分它们。下文所说的 DAG 只取其传递闭包给出的严格偏序 `CausalEventNet`，直接箭头的选取可以不同。必要先后并不能直接解释干预的效果。

[表示定义](causal-order/Presentation.lean)在事件域 $E$ 上给出严格偏序 $\prec$ 与读数 `seen`（`Presentation`），要求每件事必在某态出现、起点为空、每态有限且向下封闭（含 $q$ 必含一切 $p \prec q$）、事件集决定状态、已实现集内任一下闭子集仍可实现，且 $x \to y$ 恰等价于 $y$ 比 $x$ 多出一件新事。

有些事件即使各自能发生，也不能同时出现在同一状态里。这种限制可以涉及任意多件事。状态间的可达关系能否由事件集的包含关系刻画，要由上述要求推出。每件事连同全部前提构成包含它的最小配置。若还要求把具有两组互不可比的极小前提的发生认作同一事件，就超出了这种表示的范围。全部有限下闭集都可实现时称全表示 `Full`。

在 `D.active` 上，[可达子系统](causal-order/Reachable.lean)的 `active_laws_iff_presentation` 与[重构主定理](causal-order/Reconstruction.lean)的 `laws_iff_presentation` 证出，有限累积表示存在当且仅当可达部分的一步和可达关系满足下面四条条件。全部状态量词，特别是第三条的 $a, b, w$，都在实际可达部分，且不假定过去有限。

- **反对称**——若 $x \le y$ 且 $y \le x$，则 $x = y$。
- **最小共同未来**——有共同未来的 $x, y$ 必有最小共同未来 $x \vee y$。
- **并的分解式**——若 $w \le x \vee y$，则存在可达态 $a \le x, b \le y$ 使 $w = a \vee b$。
- **一步严格覆盖**——每步 $x \to y$ 严格前进，中间无第三态。

## 四条条件为何充要？

正向先沿根可达归纳，证每个可达态的过去有限（[序结构基础](causal-order/OrderBasis.lean)的 `past`）。设 $a$ 过去有限，跨过一步 $a \to b$。对不在 $a$ 下的 $u, v \le b$，覆盖性迫使 $b = a \vee v$，分解 $u \le a \vee v$ 得 $u = c \vee d$（$c \le a, d \le v$）。故 $u, v$ 在 $a$ 下前身相同即 $u \le v$，对称得 $u = v$，旧过去分开全部新过去。

取非根的并不可约元作事件（不能拆成两更小态之并），以 $e \le x$ 读出现、严格可达作 $\prec$。由过去有限，非根态并不可约等价于有唯一最大真前身。分解式使其成为并素元，$p \le x \vee y$ 当且仅当 $p \le x$ 或 $p \le y$。若 $x \not\le y$，有限差集 $\{q \le x \mid q \not\le y\}$ 的极小元必并不可约，因两真部分若都 $\le y$ 则并也 $\le y$。事件集由此区分状态并定出可达序。

对 $x$ 内任一下闭子集 $U$，取事件全在 $U$ 内的极大态 $z \le x$。若缺 $e \in U$，由并素性与下闭性，$z \vee e$ 仍在 $U$ 内而矛盾，即实现 $U$。对一步 $a \to b$，在[重构主定理](causal-order/Reconstruction.lean)里结合 $b = a \vee e$ 与[序结构基础](causal-order/OrderBasis.lean)的覆盖即一步引理 `Cover.step`，推出一步恰添一件新事。

反向由任意表示出发，在[表示定义](causal-order/Presentation.lean)中若 $x$ 的事件全在 $y$ 中，逐个补进极小缺事件（`fill`）得可达即包含与反对称。在共同未来内取并得最小共同未来，将 $w$ 分别与 $x, y$ 取交得分解式，单步添一件即得严格覆盖。

单态以下有限过去即有限分配格，见 [Birkhoff 有限分配格表示，定理 IV.12](https://www.math.colostate.edu/~hulpke/lectures/m502/fa20.pdf#page=54)。带一致性约束的事件与完整素元见 [Winskel《Event Structures》§1.3 的定义和定理 1.3.4–1.3.7](https://www.cl.cam.ac.uk/~gw104/Winskel1987_Chapter_EventStructures.pdf#page=11)。此处只处理有限经历与原一步，未作全域完备化。

## 何时能换序、认出同事件，又何时成线？

相邻两步 $x \to y \to u$ 与 $x \to z \to u$（$y \ne z$）围成方块，对边为 $(x \to y, z \to u)$ 与 $(x \to z, y \to u)$，共用前后状态使换序合法。四条条件下，同源不同两步只要能汇合，就有唯一这样的 $u = y \vee z$（[交换与汇合](causal-order/Exchange.lean)的 `square_iff`）。若所有同源分叉皆可汇合，方块能沿有限路径逐步交换，无须假设停机，只靠偏序即可，这等价于存在 `Full` 表示（[可达子系统](causal-order/Reachable.lean)的 `laws_forkBounded_iff_full`）。

[可用性刻画](causal-order/Availability.lean)的 `P.next_iff` 证出，任意表示里 $e$ 当下可做当且仅当它未发生、前驱齐备，且当前态有某后续容得下 $e$。`Full` 时最后一项自动成立。

[事件身份](causal-order/Identity.lean)证出必要先后 $e \prec f$ 当且仅当 $e \ne f$ 且凡见 $f$ 皆已见 $e$（`prec_iff_all`），保每个状态读数的重命名双射唯一且保持偏序（`unique_renaming`）。

[方块事件](causal-order/SquareEvents.lean)又把同一事件等价刻画为方块对边等价闭包 `SameStep`（`sameStep_iff_seen`）。反向因每件 $e$ 有自最大真前身 $m$ 出发的最早一步 $m \to \text{origin}(e)$，任何添 $e$ 的一步 $a \to b$ 皆有 $m \le a$，沿有限路径在上界 $b$ 内逐方块横移即可连通。对边识别可对照 [Chalopin 与 Chepoi 的定理 6 及其后构造](https://drops.dagstuhl.de/storage/00lipics/lipics-vol080-icalp2017/LIPIcs.ICALP.2017.101/LIPIcs.ICALP.2017.101.pdf#page=6)，但此处允许任意联合不相容，不同于二元冲突中值图。

给定终点 $x$，两件事能在到达 $x$ 的某条路径上相邻换序，当且仅当它们都在 $x$ 中且互不可比（[`exchange_iff`](causal-order/SquareEvents.lean)）。两件事互不可比，仍有可能无法共存。

[路径换序](causal-order/Paths.lean)的 `paths_connected` 只用前面四条条件，就证明同起同终的任意两条有限路径都能通过相邻合法换序连起来。这里无须所有分叉都能汇合，也没有断言单凭换序就能推出四条条件。

**一条记录到底选了什么？** 固定 $x \le t$，[线性扩张定理](causal-order/Linearization.lean) `linearization_iff` 证明，从 $x$ 走到 $t$ 能读出的事件序列，恰是 $t$ 比 $x$ 多出的事件的全部线性扩张。每件事只排一次，所有必要前提排在它之前。反过来，这样排列的第一件事，其前提已在 $x$ 中，且 $t$ 见证了它能与当前事件共存。由 [`advance_within`](causal-order/Presentation.lean) 可实际走出这一步，对余下序列归纳即可。

整个过程何时才真是一条线？[事件身份](causal-order/Identity.lean)的 `linear_iff` 证明，**状态间的可达关系是全序，当且仅当事件的先后是全序**。此时还能推出 `Full`。

## 换状态或映系统时，事件怎样变？

[历史树](causal-order/HistoryTree.lean)已证，任意过程都可改为记录全体过去的历史树，投回原状态保留每一步，每个后续选择唯一提升。它总有允许不相容的表示，却恰在原过程每个可达点至多一个一步后继时才有 `Full`（`history_full_iff`）。即使原来能汇合，分开的记录也不再汇合。它换了状态，不能用来证明原状态可表示。

两端均满足主判据时，[事件映射](causal-order/EventMap.lean)考察把每个原始一步送成一步的状态映射 $g$。存在唯一对应使各处新增的同一事件始终映到同一目标事件，当且仅当 $g$ 不合并任何**可汇合的同源不同一步**的两个落点（`cornersSeparated_iff_exists_unique_carries`）。若还保起点，逐态事件集就是对应下的像。这里无需单射或满射，也不声称能消去一步，或所有物理机制都可识别。

<a id="counts"></a>
## 事先按动作和次数编号会怎样？

若事先把事件定为动作与次数，三问各有充要判据。记 $W$ 为[词语言分离](revisable-learning/ProcessLanguage.lean)的 `WordPersistent`（同目标次数下其余动作不少于前串时，前串可接则后串可接）与[过程序判据](revisable-learning/ProcessOrder.lean)的 `MeetClosed`（两可行经历次数逐项取小仍可达）同时成立。

| 要回答的问题 | 充要条件 |
|---|---|
| 只刻画可行串（`Feasible` 与 `Spells`） | $W$ |
| 判准真实末态许可（`Frontier`） | $W$ 加 `Uniform`（同串各末态启用相同动作） |
| 按次数逐轨迹跟踪原实际状态与一步的 `Full` 表示 | $W$ 加 `Faithful`（两经历终点相等当且仅当各动作次数相等） |

[发生计数桥](causal-order/labeled/Occurrences.lean)只取真实可能发生的动作与次数 `Occ` 并逐轨迹计数（`Tracks`）。[带标记的对应](causal-order/labeled/Comparison.lean)证出 `Faithful` 推出 `Uniform`，第三层即 `full_occurrences_iff_spells_and_faithful`。即便非 `Full`，只要保持每段实际轨迹的计数，序即 `Necessary`（`prec_iff_necessary`）。计数并非任意无标签表示的要求。

[校验脚本](causal-order/check.py)默认运行 `python3 -B docs/design/direction-review/causal-order/check.py`，只查一般层，外部只依赖 `Init` 与 `CausalEventNet` 所在模块。加 `--labels` 另查通用标号与对应，加 `--history` 另查上游历史提问与导出层，均查编译产物直接依赖，不导入应用。

<a id="plan"></a>
## 连状态和一步也还没给定，能从哪里开始？

这一层不再预先给定状态与一步，但仍给定原始经历空间 $H$、当前直接读数，以及把后果目标变回当前问题的局部规则。沿直接读数与局部规则反复提问，就会强迫出不可合并的历史区别，最粗同答等价总存在。旧证 [Continuation](../../../formal/Dao/Core/Continuation.lean) 里的确定性有限后续同答，如今成为它的推论。

取定允许接续的局部规则。若这些规则都不肯定空目标，[全部符合局部肯定的图](causal-order/history/README.zh.md#family)合在一起，就能精确回答哪些后果可以导出。每张图各能到达目标里的某一类时，能否找到目标里同一个类，让每张图都能到达？对所有可问目标、所有出发点都做得到，恰好就能[只用一张图](causal-order/history/README.zh.md#graph)。要得到有根 DAG，还须从起点能触及全部状态，并由可达回答区分不同状态。[最小一步的存在](causal-order/history/README.zh.md#step)另需任意可比两态间都有有限覆盖链。若直接读数处处不变，只问允许零步的可达性，连第一个区别也生不出来。

此外也已分清，知道各处各有办法，和[凭同一读数就能选出共同办法](causal-order/history/ANSWERS.zh.md#act)是两回事。若还要求保持原始换序，互不相容的合并方案会让[最粗合格商未必存在](causal-order/history/QUOTIENTS.zh.md#coarsest)。若进一步撤去预设的直接读数与外部问题，则要退到局部组合本身，只以能否形成后续来分辨过去。

给定局部多输入关系，以“可否形成”为判准，可将直接问题留空，并以同一局部关系生成的可形成材料填入单孔框架，接回上述无原子问题的历史询问（[无原子问题的接续](causal-order/formation/README.zh.md#order)，`same_iff_equiv`）。在每次组合的输入有限时，同一活动存在两组各自能形成的输入，其中一组在全部取值下都合不成、另一组有实现，充要于存在两段各自可形成、在单孔接续中不可相互替换的过去（`incompatible_iff_distinction_of_finitePorts`），也充要于存在唯一的首次可用深度 $d$（`incompatible_iff_firstSplit`），证明借有限位置逐个替换隔离首个转败端口，反向沿分离路径回溯首次一成一败的局部组合。若首次分化落在第 $d > 0$ 层，第 $d - 1$ 层全由较早产物构成的该活动输入结果一致，对第 $d$ 层给出相反结果的组合反复把新输入换回较早产物直至不可再减，必能选出一件新产物，在同一背景、同一位置上换成第 $d - 1$ 层的任何较早产物都会翻转成败，见[新材料的作用](causal-order/formation/DEPTH.zh.md#first)（`critical_frame_of_firstSplit`）。若该局部关系对可形成输入总能产出结果，这一判准在可形成过去之间便不作区分。

若同一次产出被多处共用，分支后又有汇合的可能，各引用端须共同取到同一实现值，固定局部关系下何时能换掉一个共用来源见[何时能换掉一个来源](causal-order/formation/REPLACEMENT.zh.md#start)。反过来，若只知道全部组合树的可形成答案而未固定底层局部关系，一张有根可展开依赖图在同宇宙全部相容局部关系下必然可行，充要于其根展开可形成且图中无共享（`forall_feasible_iff`），单知树形答案会漏掉共享约束，见[只知树形答案漏掉的共享](causal-order/formation/SHARING.zh.md#graph)。这一上游推导仍借用了活动种类、输入位置、独立取材或预先指定的共用关系及局部规律，尚未推出读者、关切或实际历史中的因果归责。

<a id="landing"></a>
## 既有例证与独立研究入口

此前在给定动作、局部分送、接触移动与外给读法下的有条件例证，已移入[既有条件应用](revisable-learning/APPLICATIONS.zh.md#landing)，各结论只在各自前提内成立。

[另一条独立的可逆相遇研究](formed-dependence/README.zh.md)从可逆操作群与单对象变换出发，独立分析相遇留下的差别。全体始终在场并可反做时最终可达集合不变，其余成员退场后，原本互不改变的两端能否继续相互影响，恰等价于单让一端经其余原操作或逆变换后已与另一端不对易，并在置换表示上对应量子开关减端的非零读数（[退场的界限](formed-dependence/Departure.lean#L86) · [接回量子开关的读数](formed-dependence/After.lean#L10)），独立于主线。
