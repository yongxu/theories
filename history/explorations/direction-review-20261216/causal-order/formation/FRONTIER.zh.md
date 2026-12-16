<a id="start"></a>
# 一次发生留下什么仍管用的区别？

给定一张按先后依赖连成的发生图与局部允许律 $R$，在允许重选过去合法赋值的前提下考察哪些后续仍可形成时，一段闭合过去结束后继续约束后续的，只有仍被外面直接读取的源节点所带的联合取值。由此引出四个相连的问题。这段过去留下怎样的最小联合记录（其作为下游可行性最粗不变量的结论还需满足可探条件 `CanProbe`），新增发生后怎样只靠旧记录推进，下一批就绪节点何时能共同发生，以及局部规律满足什么条件时，所有实际切口都可无损丢弃跨节点关联。关于单步变化怎样从可行过去辨认，另见[怎样从可行过去认出一步](OPENINGS.zh.md#step)。

<a id="cut"></a>
## 闭合过去、前沿供给与联合记录

固定同一宇宙中的活动集 $S$、端口族 $P_a$、值域 $V$ 与局部允许关系 $R_a \subseteq V^{P_a} \times V$，允许非确定与空输出，不预分状态或读数。发生图 $D$ 给出节点集 $N$、占位节点 `root`、活动 `op`、前驱映射 `src` 与直接前驱关系 `D.Earlier`。

选一段前提闭合的过去 $A \subseteq N$（`D.Closed A`），即 $A$ 中每节点的直接前驱仍在 $A$ 内。[前沿供给](Frontier.lean)只保留 $A$ 中仍被外面直接读取的源节点，记前沿 $\partial A = D.\mathrm{Frontier}\ A$。每个源节点只占一位，外面多次读取同一节点时共用同值。定义在 $\{n \mid A\ n\}$ 上的合法 $R$ 赋值限制到 $\partial A$ 给出一个元组，全体构成真实供给 $X_A = D.\mathrm{atCut}\ h_A\ R$。

空过去 $A = \emptyset$ 的前沿为空，即便 $V$ 空也唯一容许空元组（`empty_atCut`）。全图 $A = N$ 的前沿亦为空，$X_N$ 非空恰等价于整图可行 `D.Feasible R`（`full_atCut`）。即便没有外露节点，也须区分过去不可行（$X_A = \emptyset$）与至少存在一次实现。

以同宇宙一切以 $\partial A$ 为命名端口的良基下游图（含未汇合支路与不可达侧支）作检验，下游可行 `MayFeed` 要求存在 $x \in X_A$ 使钉定该元组后的整张下游图可行。在[联合供给](JointSupply.lean)中令联合记录为 $J_A = \operatorname{jointLower}_R(X_A)$。由 `jointLower_iff`，$x \in J_A$ 充要于存在单个 $y \in X_A$ 与单条局部前向模拟 `Simulates R R B` 满足 $\forall j \in \partial A,\ B(x_j, y_j)$。在可探条件 $\mathrm{CanProbe}\ R\ (\partial A)$ 下（$\partial A$ 非空或 $R$ 有成功零输入步），$J_A$ 是下游 `MayFeed` 的最粗不变量，见[联合替换的局部判据](JOINT-VALUES.zh.md#local)与[遗忘判据](JOINT-VALUES.zh.md#forget)。

<a id="update"></a>
## 沿切口扩展的一步更新

设 `D.Earlier` 良基，$A \subsetneq B$ 为闭合过去，取 $r \in B \setminus A$ 作占位根。[前沿供给](Frontier.lean)将 $\partial A$ 置为零端口命名输入，与 $B \setminus A$ 合成增量层图 `D.layer`，把每个新增节点的直接前驱分别连向 $\partial A$ 或 $B \setminus A$ 内，并由 `D.taps` 在 $\partial A \sqcup (B \setminus A)$ 中标出新前沿 $\partial B$。节点回投原图保直接前驱，故增量层良基（`layer_wf`）。定理 `update_atCut` 给出只依赖旧记录的更新方程

$$
J_B = \operatorname{jointLower}_R\bigl((D.\mathrm{layer}).\mathrm{route}\ (D.\mathrm{taps})\ R\ J_A\bigr).
$$

推导分两步。先由 `route_atCut`（无需良基性）把真实供给 $X_A$ 经增量层前传恰好还原 $X_B$。正向将 $A$ 上本地运行与匹配 $\partial A$ 的层运行拼接为 $B$ 上运行，因 $B \setminus A$ 读入 $A$ 的每条边皆经 $\partial A$，拼接后逐点合法。反向将 $B$ 上运行限制到 $A$ 并投影到增量层。再借 `layer_wf` 用[联合供给](JointSupply.lean)的 `Diagram.route_exact`，见证 $x \in J_A$ 的同一条模拟经 `Simulates.lift_run` 抬升整层运行并保持输出口相关（`Diagram.route_keeps`），故将 $X_A$ 换作 $J_A$ 仍得同一输出闭包，且方程本身无需可探条件。两步合并即得上式。

该更新不要求所有节点从 `root` 可达，允许 $B \setminus A$ 无穷。沿闭合切口任意分段、换序，凡有限次合成到达同一 $B$ 均得同一记录 $J_B$，这里不额外宣称逐点极限可代替无穷步。原图 $D$ 整体不必可行，增量层中不流向 $\partial B$ 的侧支同样约束层运行。

<a id="demand"></a>
## 下一批就绪节点的共同可行条件

称 $n$ 在闭合切口 $A$ 就绪（`D.Ready A n`），指 $n \notin A$ 且其全部直接前驱在 $A$ 内（因而在 $\partial A$ 上）。对任意就绪集 $U$，$A \cup U$ 仍闭合（`ready_closed`）。若 $x \in V^{\partial A}$ 使 $R$ 在 $n$ 至少允许一输出，记 `D.Admits R x n`。[切口需求](CutDemand.lean)的 `add_set_iff` 证得（无需图良基）

$$
(\exists y,\ X_{A \cup U}(y)) \iff \exists x \in J_A,\ \forall n \in U,\ D.\mathrm{Admits}\ R\ x\ n,
$$

取 $U = \{n\}$ 即单节点判据 `add_one_iff`。

量词次序 $\exists x \in J_A\ \forall n \in U$ 不可颠倒，各节点分别可行未必兼容同一过去。而未必实际可达的 $x \in J_A$ 仍管用，正因整个 $U$ 共用同一个 $x$。依 `jointLower_iff`，存在单个真实元组 $y \in X_A$（来自 $A$ 上某次运行 $f$）与单条模拟 $B$ 逐位将 $x$ 映到 $y$。由 `admits_of_simulates`，$B$ 把全部 $n \in U$ 的共同需求一并交予该 $y$，随后逐个在 $R$ 下为每个 $n \in U$ 选定合法输出并与 $f$ 拼接，便得 $A \cup U$ 上的合法运行。此判据只断定存在某次合法运行，不对某次已锁定的具体过去赋值作延拓承诺。另见[新发生带来的变化](OPENINGS.zh.md#change)。

<a id="selection"></a>
## 全体实际切口无损遗忘的局部判据

从固定 $X$ 的[遗忘判据](JOINT-VALUES.zh.md#forget)转向固定局部律 $R$，[切口选择](CutSelection.lean)记 `SafeCuts R` 为，对一切良基图 $D$ 及前沿非空的闭合切口 $A$，将 $X_A$ 换作边缘重组积 $\operatorname{recombine}(X_A)$ 在一切良基下游图上保持 `MayFeed`。限定前沿非空是因空前沿的重组积恒含空元组，会混同过去可行与否。每个不同源节点在 $\partial A$ 只出现一次，虽允许下游重复读取同一端口，但不涵盖同一节点反复独立重选。

定理 `safeCuts_iff_mixable` 证得 `SafeCuts R` 充要于[运行混合](RunSelection.lean)的 `Mixable R`，即对每张同宇宙良基图 $D$ 与赋值 $z \colon N \to V$，只要每个 $z(n)$ 各自出自 $D$ 的某次完整 $R$ 运行，就存在单条自模拟 `Simulates R R B` 与单次 $R$ 运行 $g$ 使 $\forall n,\ B(z(n), g(n))$。

同一条件 `Mixable R` 也刻画了整图可行上游上的观测遗忘。在[切口选择](CutSelection.lean)中，对良基上游图 $U$ 与输出选择 $\mathrm{out} \colon I \to N$，记 `U.observed R out` 为 $U$ 的全体完整 $R$ 运行沿 $\mathrm{out}$ 读出的联合元组。定理 `mixable_iff_observed` 证明，即便只问一切整图可行（`U.Feasible R`）的任意良基上游 $U$、非空且单射的输出选择 $\mathrm{out}$ 以及同宇宙任意良基下游 $E$，将 `U.observed R out` 换作边缘重组积总保持 `MayFeed`，依然恰好等价于 `Mixable R`。要求 $\mathrm{out}$ 单射与前沿定义一致，每个不同上游源节点在接口上只占一位，下游图仍可反复读取同一接口位并共用同值，若允许多个接口位重复指向同一节点，边缘重组积便会对同一上游节点作彼此独立的多次抽样，超出了单次切口跨节点关联的范围。正向由 `Mixable.forget_observed` 给出，对 $\mathrm{out}$ 像内各节点取实现相应边缘值的运行（单射性保证同一节点无冲突），其余未观测节点借用 $I$ 中某点对应的运行补齐，再施以 `Mixable R` 与 `forget_iff`。反向直接对节点集 $N$ 上的任意良基图 $U$ 取全体节点 $I = N$ 与恒等映射 $\mathrm{out} = \mathrm{id}$，借占位根 `U.root` 见证 $N$ 非空并由实现 $z(\mathrm{root})$ 的运行见证 `U.Feasible R`，经 `forget_iff` 立得 `Mixable R`。

回到 `safeCuts_iff_mixable`，充分方向取前沿一点为根把 $D$ 限制到良基子图 $A$，以单射的前沿嵌入施用 `Mixable.forget_observed` 即毕。必要方向分两情形。若无活动带端口，各节点互不约束，取 $g = z$ 与 `Eq` 即可。若有活动 $a$ 带端口 $k \in P_a$，则把良基上游图 $U$ 扩充到 $N \sqcup N$，为每个原节点 $n$ 挂接应用 $a$ 且各口连向 $n$ 的后继节点，使原图全体节点暴露在左半切口的非空前沿上，后继不必可行。施以 `SafeCuts R` 与 `forget_iff` 即得覆盖 $z$ 的运行与自模拟。

更进一步，对任意同宇宙指标集 $K$，令 `picked R K` 在 $K \times (K \to V)$ 上并行运行 $K$ 份 $R$（`parallelLaw`），每节点携整列值 $u$ 与可自由挑选的下标 $k \in K$，记 `Resolves R B K` 为存在从 `picked R K` 到 $R$ 的前向模拟 $C$ 且 $C((k, u), w) \implies B(u(k), w)$。合并 `safeCuts_iff_mixable` 与 `mixable_iff` 得消去图量化的并行模拟判据 `safeCuts_iff`

$$
\mathrm{SafeCuts}\ R \iff \exists B,\ \mathrm{Simulates}\ R\ R\ B \land \forall K,\ \mathrm{Resolves}\ R\ B\ K.
$$

第一步 `mixable_iff_each` 借[目录图](Catalogue.lean)的 `simulation_under_iff` 将 `Mixable R` 化为 $\forall K\ \exists B$ 形式。正向分两种情形。若 `picked R K` 存在良基生成证据，则将其完整目录图上的典范运行送入 `Mixable R` 得相应 $B$ 与 $C$。若 `picked R K` 没有任何可实现证据，则由 `simulation_under_iff` 的基准分支取自模拟 `Eq` 与空关系 $C$，因不存在任何合法证据而平凡满足模拟与化解条件。反向对节点集 $N$ 上的图取 $K = N$，并排各见证运行并在节点 $n$ 回选第 $n$ 坐标，沿 $C$ 抬升得单次运行与 $B$。

第二步将 $\forall K\ \exists B$ 升格为单个 $B$ 覆盖全体 $K$。反设每条自模拟 $B$ 皆有失败指标集 $K_B$，作同宇宙内的带标签并集 $J = \sum_B K_B$，并取化解 $J$ 的自模拟 $B_0$。若 $K_{B_0}$ 空，空关系平凡化解之（`resolves_of_empty`），矛盾。若 $K_{B_0}$ 非空，任取定点将嵌入 $K_{B_0} \hookrightarrow J$ 补成把其余分支映到该点的左逆映射，依 `resolves_of_leftInverse` 限制回 $K_{B_0}$ 再得矛盾。

该判据消去对上下游一切图的量化，仍量化同宇宙全部指标集 $K$，本身还不构成有限算法。作为推论，确定律 `Determinate R` 下良基图每节点展开为唯一树且至多构造一值，所有运行逐点一致，取 `Eq` 立得 `Mixable R` 与 `SafeCuts R`（`mixable_of_determinate`、`safeCuts_of_determinate`）。此外，本节的读出映射 `out` 与下游命名输入位置仍作为前提预先给定，用于检验指定来源之间的取值关联，[无标记事件恢复](OPENINGS.zh.md#identity)并未推出这些读取接口。
