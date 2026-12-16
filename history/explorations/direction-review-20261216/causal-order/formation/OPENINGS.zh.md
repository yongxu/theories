<a id="start"></a>
# 从哪些事情可以接着发生，能认出怎样的因果次序？

一件事发生之后，什么因它才第一次可能开始，原本能接着做的事又为什么有时失去？顺着[事件与交换的原问](../../CAUSAL-UNFOLDING-2026-12-14.zh.md#start)，仅凭哪些过去可以实现以及之后哪些节点可以开始，能认出怎样的依赖次序？在良基候选发生图上，单步推进带来的首次可做关系恰好刻画全部可出现节点上的严格覆盖关系。只要每种活动输入端口有限，有限开启链便能恢复全体严格先决次序，在签名存在良基树时这也是跨全部局部律与良基图普遍恢复的精确边界，见[有限开启链的边界](#limit)。

下文均在固定前提下证明。给定活动种类 $S$、输入端口型 $P(s)$、取值空间 $V$、局部关系律 $R$ 与节点集 $N$ 上的候选发生图 $D$，每个节点 $n$ 带有活动种类 $\operatorname{op}(n)$ 并把各端口 $i \in P(\operatorname{op}(n))$ 连向直接前提 $\operatorname{src}(n, i)$。记 $n \prec_1 k$ 表示存在端口 $i$ 使 $\operatorname{src}(k, i) = n$，并假定 $\prec_1$ 良基。图 $D$ 可分叉重汇、含无关分量，整体也未必可实现。一段过去可行指存在一整份满足 $R$ 的赋值。全文只讨论在这些前提下哪些边能从可实现过去恢复，单次排程、锁定已有取值后的物理干预、未出现节点以及新活动的来历均不在证明之内。

<a id="step"></a>
## 可实现的过去与单步推进

一段可实现的过去是包含全部直接前提且存在共同合法赋值的节点集 $A \subseteq N$，在[切口次序](CutOrder.lean)中记为 `LiveCut`。它是否可实现可由[共同生成的边界](FRONTIER.zh.md#cut)中的联合边界记录非空来判定。

全体可实现过去仅以集合包含 $A \subseteq B$ 排序，以空集 $\varnothing$ 起步。一步推进 $A \to B$ 定义为该偏序中的覆盖关系，即 $A \subsetneq B$ 且两者之间无法严格插入第三段可实现过去。定理 `cut_atom_iff` 证明，在 $\prec_1$ 良基时，$A \to B$ 成立当且仅当存在 $n \notin A$，其全部直接前提都在 $A$ 内且 $B = A \cup \{n\}$。正向从非空差集 $B \setminus A$ 取一个 $\prec_1$ 极小节点 $n$，由 $B$ 向下闭合知 $n$ 的前提全在 $A$ 中，再将 $B$ 的合法赋值限制到 $A \cup \{n\}$ 就得到闭合且可实现的中间切口，覆盖性迫使它等于 $B$。反向显然。

借由 `cut_forall_generates_iff`，这类单节点推进与抽象延拓序的生成关系接通，它们恰好是任何生成该包含序的关系都必含的边。进一步，`cut_reach_iff` 证明有限步从 $A$ 到达 $B$，当且仅当 $A \subseteq B$ 且差集 $B \setminus A$ 有限。正向对步数归纳，反向对覆盖 $B \setminus A$ 的有限列表长度归纳，每步取出极小就绪节点并缩短列表。由此即得 `cut_minimal_iff`，无遗漏的有限路径极小生成关系存在，当且仅当每段可实现的闭合过去本身有限。这里检查的是每个可实现过去自身的大小。每个活动只有有限个输入，仍允许无穷多个互不依赖的发生。

<a id="change"></a>
## 什么刚刚变得可做，什么仍然可做

由此在[下一步的可行性](NextEvent.lean)中定义 `CanStart A n`，表示 $n \notin A$ 且存在一步推进 $A \to B$ 含 $n$。定理 `canStart_iff` 证明，在 $\prec_1$ 良基时，`CanStart A n` 成立当且仅当 $A$ 的联合边界记录中存在取值 $x$ 允许 $n$，即 $n$ 在 $A$ 处前提齐备且局部律 $R$ 在 $x$ 给出的输入下容许至少一个输出。如[记录如何推进](FRONTIER.zh.md#update)所示，这只需查看旧记录，无需预先给定 $B$。这里 `LiveCut` 只固定已发生的节点集，`CanStart A n` 仅对某份共同赋值作存在量化，尚未钉住这次已经实现的赋值。若要保留这份已实现的取值继续，须检查它本身是否满足 `Admits`，见[保留已经发生的事实](SOURCE-CHANGE.zh.md#now)。

从包含序本身看，定理 `canStart_iff_compatible` 表明 `CanStart A n` 等价于 $n$ 在 $A$ 处前提齐备且存在包含 $A$ 的可实现过去 $Y$ 含 $n$。由此立得包含序上的凸性 `canStart_between`。若 $A \subseteq B \subseteq C$ 均为可实现过去，且 `CanStart A n` 与 `CanStart C n` 同成立，则必有 `CanStart B n`。原因在于 $n$ 的前提已在 $A \subseteq B$ 内备齐，而 `CanStart C n` 保证 $n \notin C$（故 $n \notin B$）并给出含 $n$ 的上界 $Y \supseteq C \supseteq B$。在这一固定候选图 $D$ 与局部律 $R$ 下，每个节点只对应同一发生，沿任意一条递增的可实现过去链，一个节点刚变得可做真正意味着它在更早的链节上尚未可做，而可行性一旦在某步丢失，便无法在更大的切口处复得。

设一步推进 $A \to B$ 添入 $n$。定理 `newly_possible_iff` 证明，在 `CanStart B k` 成立时，$k$ 在 $A$ 处尚不能开始，当且仅当 $n$ 是 $k$ 的直接输入来源 $n \prec_1 k$。前提 `CanStart B k` 不可省去，单凭 $n \prec_1 k$ 并不足以使 $k$ 可在 $B$ 开始。当 `CanStart B k` 成立而 $n$ 未直接连向 $k$ 时，$k$ 的直接前提本就全在 $A$ 内，将 $B \cup \{k\}$ 的合法赋值限制到闭合子集 $A \cup \{k\}$ 即得 `CanStart A k`。另一方向则由 $A \cup \{k\}$ 向下闭合立得 $n \in A$，与 $n \notin A$ 矛盾。

若不同节点 $n$ 与 $k$ 原来都可在 $A$ 开始，定理 `still_possible_iff` 证明，添入 $n$ 后 $k$ 仍可在 $B$ 开始，当且仅当 $A$ 的同一份联合边界记录中有组值 $x$ 同时允许 $n$ 与 $k$。此时 $k$ 的前提齐备仍在，按[一组需求](FRONTIER.zh.md#demand)还须检验 $A \cup \{n, k\}$ 能否共同实现，各自有可行记录并不足够，缺失共同记录时添入 $n$ 就会让 $k$ 失去机会。各步量词均只断言存在某份合法赋值，既有取值可在后续推进中重新选定，未必逐次锁定。

这一共同取值条件直接决定两条实际不同的下一步能否补成交换方块。在[共同取值与交换](JointSquare.lean)中，设 $A \to B$ 添入 $n$、$A \to C$ 添入 $k$ 且 $n \neq k$。定理 `square_iff_common` 证明，存在共同的一步后继 $F$ 同时满足 $B \to F$ 与 $C \to F$，当且仅当 $A$ 的联合边界记录中存在同一组旧前沿值 $x \in J_A$ 同时允许 $n$ 与 $k$。直观上看，由 `still_possible_iff`，存在这样的 $x$ 恰等价于 `CanStart B k`，即存在添入 $k$ 的一步推进 $B \to F$，此时 $F = A \cup \{n, k\} = C \cup \{n\}$，而 $n$ 的前提原就都在 $A \subseteq C$ 中且 $n \notin C$，由 `cut_atom_iff` 自动得 $C \to F$。反向则由 $k \in F$ 直接见证 `CanStart B k`。存在该共同记录时，`sameStep_of_common` 随之在切口系统内把 $A \to B$ 与 $C \to F$ 认作方块对边，无需预设全局交换公理。

即使 $n$ 与 $k$ 没有任何共同的直接输入节点（$\forall i\, j,\ \operatorname{src}(n, i) \neq \operatorname{src}(k, j)$），两者在 $A$ 内仍可能共享更早的经历。若此时仍不存在共同后继 $F$，定理 `failed_square_detects_correlation` 证明，$A$ 的前沿 $\partial A$ 必非空，且在切口 $A$ 处拆掉联合取值、把真实供给 $X_A$ 换作边缘重组积 $\operatorname{recombine}(X_A)$ 时，必存在另接在前沿上的某张带命名输入的同宇宙良基下游检验图，它在重组积下误判为可行却在 $X_A$ 下不可行，当前证明未将该见证限定在原图 $D$ 内。证明先由 `canStart_iff` 与前向模拟保允许性分别取出允许 $n$ 与 $k$ 的真实前沿元组 $x, y \in X_A$，借直接输入互不相交，在 $n$ 的直接输入口取 $x$、其余前沿位置取 $y$ 拼出 $z \in \operatorname{recombine}(X_A)$。此 $z$ 同时允许 $n$ 与 $k$，而方块失败经 `square_iff_common` 排除了 $z \in J_A$，由此先迫使 $\partial A$ 非空（否则 $z = x \in X_A \subseteq J_A$），再由[遗忘判据](JOINT-VALUES.zh.md#forget)得到上述误判的良基下游图。作为推论，定理 `square_of_safeCuts` 表明，当局部律 $R$ 满足[全体切口无损遗忘](FRONTIER.zh.md#selection)（`SafeCuts R`）时，凡添入节点无共同直接输入的两条单步总能补成交换方块。上述结论均按可重选过去合法赋值的切口量词成立，这里只给出由交换失败推出存在不可遗忘跨前沿关联的方向，未断言其逆。

<a id="exchange"></a>
## 交换方块与同一步的辨认

回到交换。按照[有限历史的原方块证](../SquareEvents.lean)，两条真实单步之间的 `SameStep` 只由非退化交换方块对边配对的等价闭包定义。无需预设全局可交换公理或共同上界，[切口上的交换方块](CutExchange.lean)中的 `cut_sameStep_iff` 仅借 $\prec_1$ 良基证明，两条真实一步 $A \to B$ 与 $C \to F$ 满足 `SameStep`，当且仅当它们添入同一节点 $n$，且起点对称差 $(A \setminus C) \cup (C \setminus A)$ 有限。

正向对生成规则归纳，每个非退化方块对边必添同一节点，且两起点仅差一点。反向取交集 $I = A \cap C$，它闭合且由限制 $A$ 的赋值实现。因 $n$ 在 $A$ 与 $C$ 均就绪，其全部前提都在 $I$ 中且 $n \notin I$，又因 $I \cup \{n\} \subseteq B$，限制 $B$ 的赋值即得一步 $I \to I \cup \{n\}$。由对称差有限与 `cut_reach_iff` 取 $I$ 到 $A$ 的有限单步链，在 $B$ 内沿链逐次平移 $n$ 的添入，链上每步添入的节点都异于 $n$，限制 $B$ 的赋值即可拼出一串真实交换方块，证得 $I \to I \cup \{n\}$ 与 $A \to B$ 满足 `SameStep`。在 $F$ 内沿 $I$ 到 $C$ 的有限链重复平移即得结论。过去均有限时对称差自动有限，允许无限过去时有限差仍不可省。

<a id="identity"></a>
## 从无标记可达一步系统重构事件身份

前述讨论都借着图 $D$ 的节点名辨认每步添入的对象。若抹去一切节点标记，只留下从空集经有限步可达的可实现切口及其间的无标记单步系统 `(cutOrder D R).steps.active`（见[可达子系统](../Reachable.lean)），能否由这一过渡系统本身重构出事件与先后次序？按[序基础](../OrderBasis.lean)的定义，在所讨论的可达子系统里，可达关系 $\le$ 为偏序，沿此关系把非底且不能真分成两个严格更小状态之并的状态定义为内在事件（`Event`），即满足 $p \neq \mathrm{root}$ 且每当 $p$ 是 $a$ 与 $b$ 的最小上界时必有 $p = a$ 或 $p = b$。事件 $p$ 在状态 $X$ 已出现（`Present X p`）定义为 $p \le X$，内在事件之间的严格次序即为严格可达关系 $p \le q \land p \neq q$。

记严格依赖序 $n < k$ 为 $\prec_1$ 的传递闭包，良基性使其反自反，记 $n$ 的先决锥为 $\operatorname{Cone}(D, n) = \{m \in N \mid m = n \lor m < n\}$。在[切口事件重构](CutEvents.lean)中，记 `SeenNode D R n` 表示节点 $n$ 出现在至少一个从空集有限可达的可实现切口中。由 `root_reach_iff_covered` 知有限可达切口恰为节点集可被有限列表覆盖的可实现切口（`Covered A.holds`），进而定理 `seenNode_iff` 刻画其精确范围，在 $\prec_1$ 良基时，

$$
\mathrm{SeenNode}(D, R, n) \iff \mathrm{Occurs}(D, R, n) \land \mathrm{Covered}(\operatorname{Cone}(D, n)).
$$

凡先决锥无穷的节点均无法从空集经有限步到达，当每活动输入端口有限（`FinitePorts P`）时每个先决锥都有限，定理 `seenNode_iff_of_finitePorts` 将该范围化为全部可出现节点 `Occurs D R n`。

在此基础上，`cutPresentation` 以 `{n // SeenNode D R n}` 和严格依赖序 $<$ 构造了 `(cutOrder D R).steps.active` 的忠实[表征](../Presentation.lean)，立即推出该可达子系统满足内在序公理 `cut_active_laws`。借由[内在事件](../Identity.lean)的重构定理，`cut_event_recovery` 给出从 `{n // SeenNode D R n}` 到无标记系统内在事件集的双射 $f$，它既保持切口出现关系（$n \in X \iff \mathrm{Present}\ X\ f(n)$），又保持严格先决次序（$n < k \iff f(n) \le f(k) \land f(n) \neq f(k)$）。直观上看，每个 `SeenNode` $n$ 对应其最小可达过去 $\operatorname{Cone}(D, n)$，若两段可达切口之并为 $\operatorname{Cone}(D, n)$，必有一段含 $n$，向下闭合即迫使其等于整个 $\operatorname{Cone}(D, n)$，因而该状态恰为并不可约。就交换等价而言，因为可达子系统中所有切口皆有限，经由[有限历史的原方块证](../SquareEvents.lean)的 `sameStep_iff_seen`，定理 `active_cut_sameStep_iff` 证明可达子系统内的两条实际单步满足 `SameStep`，当且仅当它们新添同一 `SeenNode`（即对应同一内在事件），无需再另附 `cut_sameStep_iff` 处理无限切口时所要求的有限对称差条件。

这里的节点命名只用于对照核验重构对象与原图节点之间的对应。重构本身依赖的是从空集有限可达的全部状态与全部一步迁移结构，不能从单份执行日志推出。

<a id="recover"></a>
## 从单步开启认出直接先决

回到包含可能无限切口的全体可实现过去，考察由单步开启本身能恢复出怎样的依赖关系。在[单步开启的恢复](Openings.lean)中，记 $n \leadsto k$ 表示存在一步推进 $A \to B$ 添入 $n$，使 `CanStart B k` 成立而 `CanStart A k` 不成立。只要 $k$ 出现在某段可实现过去中，限制赋值即知 $\operatorname{Cone}(D, k)$ 自身可实现，由此立得 `required_iff_cone`，对可出现的目标 $k$，任一含 $k$ 的可实现过去必含 $n$ 当且仅当 $n \in \operatorname{Cone}(D, k)$。

核心定理 `opens_iff` 证明，在 $\prec_1$ 良基时，$n \leadsto k$ 成立当且仅当 $k$ 可出现在某段可实现过去中，且 $n$ 是 $k$ 在严格序 $<$ 下的覆盖前驱，即 $n < k$ 且无中介节点 $m$ 满足 $n < m < k$。正向由 `newly_possible_iff` 得 $n \prec_1 k$ 及含 $k$ 的可实现过去 $C = A \cup \{n, k\}$，若存在中介 $m$，由闭合与反自反知 $m \in A$，进而 $n \in A$ 矛盾。反向从最小闭合过去 $C = \operatorname{Cone}(D, k)$ 出发，先删极大元 $k$ 得 $B = C \setminus \{k\}$ 使 `CanStart B k` 成立，再由无中介知 $n$ 在 $B$ 中极大，删 $n$ 得 $A = B \setminus \{n\}$，一步 $A \to B$ 添入 $n$，而 `CanStart A k` 因闭合性必推出 $n \in A$ 而失败。

凡涉及先决的恢复一律只面向可出现目标 $k$，所恢复的是严格序 $<$ 的覆盖边，被长路绕过的冗余直连与重复端口均无法由此找回。对一般无限图，覆盖边并不自动构成严格序的生成边集，只有满足下节的恢复条件时，有限条覆盖边才重新生成全部严格序。当每活动端口有限时，结合[开启路径与恢复边界](OpeningPaths.lean)中的 `required_iff_eq_or_opening_path_of_finitePorts`，对可出现的 $k$ 与 $n \neq k$ 有

$$
(\forall A \in \operatorname{LiveCut}(D, R),\; k \in A \Rightarrow n \in A) \iff n \leadsto^+ k
$$

其中 $n \leadsto^+ k$ 表示从 $n$ 到 $k$ 存在一条有限的 $\leadsto$ 路径。此外，取非空值域并给定良基图 $D$，只要求过去包含各自前提，哪怕局部律 $R$ 恒真且完全不区分输入取值，全部闭合过去仍都可实现，图上的先决覆盖关系依然照样出现。这类关系只刻画候选图中的结构先决，本身并不回答刚补入的新结果换成已有来源后下一步还能否形成，见[新来的结果能换成旧有的吗](SOURCE-CHANGE.zh.md#start)。更一般的下游可行性与跨历史换源分别见[联合记录](FRONTIER.zh.md#demand)与[何时换源](REPLACEMENT.zh.md#start)。

<a id="limit"></a>
## 有限开启链恢复全体严格次序的边界

对固定良基图 $D$ 与局部律 $R$，[开启路径与恢复边界](OpeningPaths.lean)中的 `recovers_iff` 阐明精确边界。对一切可出现节点 $k$ 均有 $n \leadsto^+ k \iff n < k$，当且仅当每逢 $k$ 可出现且 $n < k$，都存在 $n \le m < k$ 使 $m$ 为 $k$ 的极大严格前驱。正向取路径末边即可，反向对 $k$ 沿良基序 $<$ 归纳，先取覆盖前驱 $m$ 得 $m \leadsto k$，若 $n < m$ 则由 $m \in \operatorname{Cone}(D, k)$ 知 $m$ 可出现，再接上归纳假设的 $n \leadsto^+ m$。每活动输入端口有限时，每个 $\operatorname{Cone}(D, k)$ 有限，非空集 $\{m \mid n \le m < k\}$ 在 $<$ 下必有极大元，因而必然足够。

若跨同宇宙任意局部律与良基图追问普遍恢复，[普遍恢复的极限](OpeningLimit.lean)中的 `universal_recovers_iff` 证明，普遍恢复成立当且仅当签名存在良基树时每活动端口都有限。空签名或全无零端口活动的签名都不容许非空良基图，恢复空泛成立。一旦存在零端口活动，对任一无穷端口活动 $s$ 可构造反例。以零端口节点 $c_0$ 起头，用 $s$ 逐级将全部端口连向前驱建成严格无穷链 $c_0 < c_1 < \dots$，再添活动为 $s$ 的汇总顶点 $k$，借无穷端口赋予自然数无界编号并连向对应链节点。图仍良基，单值全真律下 $k$ 可出现，却因编号无界，对每个 $c_m$ 总有 $c_m < c_r < k$，顶点 $k$ 没有任何最后一个可补的前驱。该构造只否定普遍性，不推广成每条含无穷输入的规律都失败。

文末回到起点，本篇的推导仍预先给定活动种类、候选接线图与允许共同实现的局部律，所得结论只在给定图上恢复可出现节点的先决关系，不推出实际接线。它也不同于后续同答下有效状态是否构成有向无环图的问题，后者的限度见[有效状态上的图](README.zh.md#order)。
