<a id="start"></a>
# 值不同，什么时候仍是同一种过去？

两份已发生的过去在具体取值上不同，要保持此后全部可能不变，究竟必须保留多少信息，哪些差异又可以忘掉？接[保持实际旧值](FIRST-GAIN.zh.md#facts)，固定同一宇宙中的活动集 $S$、端口族 $P$、值域 $V$、局部律 $R$，以及节点集 $M$ 上的良基图 $D$（直接输入 $\prec_1$ 良基）。设 $A \subseteq B$ 为前提闭合的历史，$x, y \in V^M$ 是 $A$ 上两份合法旧事实。比较两者之下的后续可能，是在各自维持既成事实的前提下考察未来，不能借比较改写其中任何一份。

一般良基后续图有两类来自过去的入口，固定源索引 $I$ 读入固定取值 $t$，自由入口 $J$ 从旧值池 $X = x(A)$（`Present x A`）中选择。应用到固定后段 $B$ 时，取 $I = \{q \in A \mid \exists m \in B \setminus A,\ q \prec_1 m\}$（[过去转移](PastTransfer.lean)中的 `ReadsIn`）与 $t = x|_I$，由 $B \setminus A$ 经 $I$ 读取 $A$ 的固定旧值。在中间闭合历史 $A \subseteq C \subseteq B$ 上检验图外单步时，目标活动实际可从整个 $C$（包括 $C \setminus A$ 中各点）取输入，既用 $A$ 的旧值也用延展运行在 $C \setminus A$ 产出的值。在[保持实际旧值](FIRST-GAIN.zh.md#facts)里，$I$ 上同值且 $x(A) = y(A)$ 足以令一切中间切口的开启同答。下文先对全类同宇宙良基后续图给出充要判据，再回到固定图与单份延展运行刻画通往 $B$ 的首次新增，最后给出逐点皆可互换时仍发生分岔的签名边界。全类后续图的充要性与单张固定图或单目标的充分性必须分清。

<a id="choices"></a>
## 固定读口与可重选旧值的充要判据

固定源索引 $I$、取值 $t \in V^I$、允许值池 $X \subseteq V$ 及任意同宇宙自由入口 $J$，[可重选旧源](SourceChoices.lean)定义 `WithChoices t X J`，要求供给 $f \in V^{I \sqcup J}$ 满足 $\forall i \in I,\ f(i) = t(i)$ 与 $\forall j \in J,\ f(j) \in X$。全图多次读到同一 $j \in J$ 必共用同值 $f(j)$。当 $X = x(A)$ 来自实际赋值 $x$ 时，`mayFeed_choices_iff` 证得，后续图 $E$ 可由 `WithChoices t (Present x A) J` 供给，充要于为全部 $j \in J$ 各选一个实际旧点 $q(j) \in A$（不要求互异），使 $E$ 在 $t$ 与 $j \mapsto x(q(j))$ 下可行。

记 `TransfersChoices R t X t' Y` 为，对一切同宇宙 $J, N$ 与一切以 $I \sqcup J$ 为输入的良基图 $E$，`MayFeed R (WithChoices t X J) E` 蕴含 `MayFeed R (WithChoices t' Y J) E`，即一边可行则另一边可用合适的 $Y$ 中来源与局部输出使同一张 $E$ 可行。定理 `transfersChoices_iff` 证得

$$
\mathrm{TransfersChoices}\ R\ t\ X\ t'\ Y \iff \exists L \subseteq V \times V,\ \mathrm{Simulates}\ R\ R\ L \land \bigl(\forall i \in I,\ L(t(i), t'(i))\bigr) \land \bigl(\forall v \in X,\ \exists w \in Y,\ L(v, w)\bigr).
$$

局部前向模拟 `Simulates R R L`（见[联合模拟](JOINT-VALUES.zh.md#local)）要求，对一切 $a \in S$、一切满足 $\forall k \in P(a),\ L(f(k), g(k))$ 的 $f, g \in V^{P(a)}$ 及 $v \in V$，只要 $R_a(f, v)$ 成立，就存在 $w \in V$ 使 $R_a(g, w)$ 且 $L(v, w)$。同一条 $L$ 须同时覆盖每个固定口 $(t(i), t'(i))$ 并把 $X$ 中每个值配到 $Y$ 中某值。

充分方向由选择公理为每个 $j \in J$ 选出 $w_j \in Y$ 使 $L(f(j), w_j)$，将同一条 $L$ 经 `keepsInputs_iff` 沿良基图 $E$ 推进即可。必要方向取 $J = \{v \in V \mid v \in X\}$，把 $t$ 与 $X$ 全体值并入单个供给。若 $I \sqcup J$ 非空，借全体良基生成证明的目录图与 `mayFeed_imp_iff`、`jointLower_iff` 即得覆盖全部 $I \sqcup J$ 的单条模拟 $L$，不假定只需有限后续。若 $I$ 与 $X$ 皆空，取相等关系与 `simulates_eq` 即成，整个刻画无须非空或可探前提。双向相互转移精确对应此测试类上的等价，两向可用不同 $L$。该判据针对全类同宇宙良基后续图，不声称对某张固定图或单目标必要。

<a id="through"></a>
## 同一份延展运行与通往后段的首次新增

对固定 $D, A, B$，[过去转移](PastTransfer.lean)令 `TransfersPast D R A B x y` 为 $I = \mathrm{ReadsIn}(D, A, B)$、$t = x|_I$、$t' = y|_I$、$X = x(A)$、$Y = y(A)$ 时的 `TransfersChoices`。设 $x, y$ 均是 $A$ 上合法历史且 `TransfersPast D R A B x y` 成立，`TransfersPast.lift_extension` 证得，对任一延伸 $x|_A$ 的 $B$ 上合法运行 $f$，存在同一份延伸 $y|_A$ 的 $B$ 上运行 $g$（无须逐切口或逐目标另选），同时对所有 $A \subseteq C \subseteq B$ 与所有 $a \in S$ 保持单独可启动性，即 `CanUseValues R a (Present f C)` 推出 `CanUseValues R a (Present g C)`。

证明由 `transfersChoices_iff` 取出单条模拟 $L$。固定 $g|_A = y|_A$ 后，在 $B \setminus A$ 上依 `Simulates.lift_after` 作良基归纳，跨边读口在 $I$ 内逐点满足 $L(f(q), y(q))$，主体内各前驱由归纳假设满足 $L(f(m), g(m))$，从而步步产出 $g(n)$ 并保持 $L(f(n), g(n))$。检验任一 $C$ 上活动 $a$ 时，来自 $A$ 的输入用值池覆盖配到 $y(A)$，来自 $C \setminus A$ 的输入用逐点关系取 $g(m)$，再经一次 $L$ 即得输出。

[通往后段的新增](ThroughGain.lean)把问题收紧。对 $A \subseteq C \subseteq B$，记 `NewThrough D R A x B C` 为存在延伸 $x|_A$ 的 $B$ 上合法运行 $f$ 与某个活动 $a$，使 $a$ 不能由 $x(A)$ 启动却能由 $f(C)$ 启动。只固定 $A$ 上的事实与 $B$ 的结构，$B \setminus A$ 中各点的取值仍可以选。这里只检验图外活动的输入能否凑齐，尚未把活动插入图中，也未检验它与后续的资源冲突。

在每个满足该条件的中间闭合历史中，只要至少有一组见证 $(f,a)$ 的 $a$ 满足[有限取用](FIRST-GAIN.zh.md#basis)，`through_basis` 就给出有限基。这时，`through_iff_contains_first` 证明，一个中间闭合历史 $C$ 有这种新增，当且仅当它包含一份含 $A$、按包含极小且有这种新增的闭合历史 $F$。这样的 $F$ 未必唯一，从 $C$ 向下取 $F$ 时所用的见证 $(f,a)$ 也可与原见证不同。正向由有限基向下取极小。反向自 $F$ 扩到 $C$ 不需有限基，固定更远处的 $B$ 后始终可以沿用同一份 $f$。再把终点移远，这一步就没有保证了。

若 $B$ 有这种新增，`exists_first_through` 给出有新末端的极小 $F$，每组在 $F$ 见证新增的 $(f,a)$ 都在此首次成立。由[极小历史的末端](GainEnds.lean)的 `firstGain_ends`，新末端集有限并连同 $A$ 生成 $F$。将这里的固定运行结论代入[固定接线](GainInputs.lean)的 `FirstGain.fixed_wirings_read_last`，每一份这样的 $(f,a)$ 在 $F$ 上的每种成功接线都必读每个新末端。依 `FirstGain.through_eq_iff`，凡 $A \subseteq C \subsetneq F$ 的闭合历史，若在 $C$ 局部已能启用某种新活动，使它成立的每份局部运行都无法延展至 $B$。若 $x,y$ 满足全类后续上的双向 `TransfersPast`，`through_of_transfers` 证明二者对每个 $C$ 上的这项新增同答。正向保证在 $C$ 能做，反向在 $A$ 保证原来做不到。

<a id="split"></a>
## 逐点皆可互换时，联合过去的精确边界

固定签名 $(S, P)$ 与活动 $a \in S$，[联合过去](JointPast.lean)考察是否存在载体 $V$、律 $R$、良基图 $D$、闭合 $A \subseteq B$ 与两条 $B$ 上合法运行 $x, y$，满足 $x(A) = y(A)$、所有 $q \in A$ 均双向单独可替代 `Relabels R (x q) (y q)` 与 `Relabels R (y q) (x q)`（各点可用不同自模拟）、$a$ 在 $x(B)$ 可启，且保留 $y|_A$ 后即便重选 $B \setminus A$ 仍不可启（`¬ CanUseAfter D R A y a B`）。这些条件合称 `PastSplit`。这里要求 $y$ 本身能跑完 $B$。若只知它在 $A$ 上合法，$B$ 可能根本无法延展，连零输入目标都可能因整段无法延展而被排除。由此无需另设前提，`PastSplit.not_before` 推出 $a$ 在 $x(A)$ 尚不可启。若 $a$ 可由 $x(A)$ 启动，因 $x(A) = y(A)$ 且 $A \subseteq B$，原样使用 $y$ 就能在 $B$ 上启动 $a$，与保留 $y|_A$ 后不可启矛盾。[源边界](SourceBoundary.lean)的 `exists_pastSplit_iff` 给出精确充要边界

$$
\bigl(\exists V,\, R,\, M,\, D,\, A,\, B,\, x,\, y,\ \mathrm{PastSplit}\ D\ R\ a\ A\ B\ x\ y\bigr) \iff \mathrm{Nonempty}(\mathrm{Tree}(P)) \land \exists d \in S,\ d \neq a \land \bigl|P(a) \times P(d)\bigr| \ge 2.
$$

此处 $\bigl|P(a) \times P(d)\bigr| \ge 2$ 即 $a$ 与 $d$ 皆有口且至少一方不少于两口。图 $B$ 可含侧支，端口对仅刻画容量，不声称图中实际存在两条通往 $a$ 的路径。

必要方向给出图中一对节点作为端口容量的见证。`affected_step_of_past_difference` 证明，存在旧点 $q \in A$ 与后来的 $m \in B \setminus A$，使 $x(q) \ne y(q)$，从 $q$ 到 $m$ 有严格依赖路径，且 $d=\operatorname{op}(m)\ne a$ 正好满足上述端口数条件。这一对节点可能落在必须共同满足的旁支上，定理本身没有证明某条特定依赖边是造成分岔的原因。任何 $a$ 节点若已在 $B$ 中出现，$y$ 自身的输入就会使 $a$ 可启。故 $B$ 中没有 $a$ 节点，且 $a$ 必有端口，否则其零输入产出对 $y$ 同样可行。

若跨界读取的旧值全没变，直接拼接两段运行就能启动 $a$。所以总有一步直接读到改变的旧点。若 $a$ 至少两口，该步已有一口，结论成立。若 $a$ 只有一口，反设所有依赖旧值改变的步骤都至多一口。对不依赖改变的部分沿用原值，对依赖改变的每一步沿它唯一的输入口传递可替代关系。由良基归纳可得保留 $y|_A$ 的同一份合法运行，再沿 $a$ 的单个输入传递一次就可启动，矛盾。

反向界限由[反律](SourcePattern.lean)的 `PastWitness.law` 构造。载体 $V$ 含两种原始值 $0, 1$ 与其子集，无端口活动产出任一原始值，$d$ 输出所读原始值的集合，$a$ 仅在输入集合合起来覆盖 $0$ 与 $1$ 时产出。在 $A$ 内置三个独立无端口旧点，两份旧史交换其中两点取 $(0, 1, 0)$ 与 $(0, 0, 1)$，值集同为 $\{0, 1\}$，整体翻转 $0 \leftrightarrow 1$ 配合恒等映射给出每点各自的双向 `Relabels` 见证（`PastWitness.raw_relabels`）。在 $B \setminus A$ 内为 $a$ 的每个端口 $i \in P(a)$ 配一个 $d$ 节点，选定一对端口 $(i_0, k_0) \in P(a) \times P(d)$，令该处读向由 $1$ 变 $0$ 的旧点，其余所有端口对 $(i, k) \neq (i_0, k_0)$ 皆读恒 $0$ 旧点，剩下一个旧点补足值集。因至少有两对，$x$ 下各 $d$ 节点输出的集合合起来覆盖 $0$ 与 $1$ 从而启 $a$（$A$ 处尚无集合值），而 $y$ 下所有 $d$ 节点只读 $0$，固定 $B$ 的内部接线，保留 $y|_A$，无论怎样重选后段的合法取值与目标 $a$ 的接线，都还凑不齐包含 $1$ 的集合。若允许增加中间步骤或改接 $d$，此结论不再由上述证明保证。该反律仅用于证成边界另一侧确能分离，不由此解释普遍生成机制。对一条固定律，若单点可替代关系本身就是模拟（[相干性](JOINT-VALUES.zh.md#local)），`transfersPast_of_coherent` 和 `TransfersPast.use_after` 就已排除上述分岔。这也表明，即便保留全部旧值且逐点可换，仍不能随意拆开各点间的联合对应，可参[整组可换](INPUT-WIDTH.zh.md#joint)。

<a id="branches"></a>
## 分歧在目标的来路，还是在旁支？

在 `PastSplit` 中，`affected_step_of_past_difference` 只把见证落在 $B \setminus A$ 内，尚未区分阻碍究竟发生在目标 $a$ 的来路还是发生在旁支的共同约束。[联合过去](JointPast.lean)的 `PastSplit.at_wiring` 固定 $x$ 在 $B$ 中启动 $a$ 的任一条成功接线 $s : P(a) \to M$（满足 $\forall i \in P(a),\ s(i) \in B$ 与 $\exists w,\ R_a(i \mapsto x(s(i)), w)$），取闭合中间历史 $C = A \cup \bigcup_{i \in P(a)} \operatorname{Cone}_D(s(i))$，其中 $\operatorname{Cone}_D(n)$ 表示满足 $m \preceq n$ 的全体节点 $m$。区域 $C$ 完整保留 $A$ 及进入 $s$ 各口的全部前提锥，满足 $A \subseteq C \subseteq B$。定理按局部条件 `CanUseAfter D R A y a C` 分为互不相交的两支，该条件指保留 $y|_A$ 后存在 $C$ 上合法运行 $g$ 使 $a$ 在 $g(C)$ 上可启，目标接线可在 $C$ 内重新选择。

若局部仍不可行，即 `¬ CanUseAfter D R A y a C`，因 $x|_C$ 已借 $s$ 启动 $a$ 且 $y|_C$ 能在 $C$ 上运行，直接对 $A \subseteq C$ 施用 `affected_step_of_past_difference`，可得 $q \in A$ 与 $m \in C \setminus A$ 满足 $x(q) \neq y(q)$、严格依赖链 $q \prec^+ m$、$\operatorname{op}(m) \neq a$ 以及 $|P(a) \times P(\operatorname{op}(m))| \ge 2$。由于 $m \in C \setminus A$，必有某个端口 $i \in P(a)$ 使 $m \in \operatorname{Cone}_D(s(i))$，见证节点因而落在图中进入 $s$ 某个输入的前提锥内。这只定位了图上的依赖路径，未证明沿这条路径改值就会改变结果。此处的端口积容量界保持不变，目标 $a$ 仍作为图外活动检验，不把 $a$ 当作图中一步。

若局部可行，即 `CanUseAfter D R A y a C`，则对每一份保留 $y|_A$ 且在 $C$ 上使 $a$ 可启的局部运行 $g$，以及每一份保留 $y|_A$ 的 $B$ 上运行 $z$，都存在 $r \in C \setminus A$（从而 $r$ 落在某个 $\operatorname{Cone}_D(s(i))$ 中）与 $k \in B \setminus C$ 满足 $r \prec_1 k$ 且 $g(r) \neq z(r)$，具体节点 $(r, k)$ 依所取的 $(g, z)$ 而定。反设对某对 $(g, z)$ 不存在这样的边界差异，由于 $g$ 与 $z$ 在 $A$ 上同取 $y$，从 $C$ 连向 $B \setminus C$ 的每条直接读取在两份运行下都取同值。此时在 $C$ 上取 $g$、在 $B \setminus C$ 上取 $z$ 即可拼出保留 $y|_A$ 的 $B$ 上合法运行，且 $a$ 仍由 $g(C)$ 启动，与 `¬ CanUseAfter D R A y a B` 矛盾。把差异定位到 $C$ 向 $B \setminus C$ 的边界，只说明两段无法直接拼接，不能据此断言唯一致因。这个二分相对所取的 $s$。局部可行时，所用接线可以与 $s$ 不同，故局部成功仍不能保证原接线在 $y|_A$ 下可用。

对一份已经给定的极小历史，可以把位置说得更准。只要 $B$ 在含 $A$ 的闭合历史中，对固定运行 $x$ 下能启动 $a$ 这件事按包含极小，$C$ 就必等于 $B$。因为 $C$ 闭合且含 $A$，原接线 $s$ 用 $x$ 在 $C$ 中的取值就能启动 $a$。于是保留 $y|_A$ 在 $C$ 上仍不可行，必落在第一种情形。若 $B$ 对保留 $x|_A$ 后允许重选延展的 `CanUseAfter` 已经极小，同一论证对每份成功延展与接线都成立。因此可先由 `affected_step_of_past_difference` 在 $B$ 中取一对见证 $(q,m)$，再任选保留 $x|_A$ 的成功延展与接线，$m$ 总在至少一个输入的前提锥中。

这项推论本身不用有限性。它以同一份 $B$ 既满足分岔条件又具有上述极小性为前提。若把一般的 $B$ 缩小到能让一侧成功的极小历史，另一侧原有的失败可能随旁支一起消失。
