<a id="start"></a>
# 旧有的结果，是否有一个能替上？

先前某一个旧来源换不上，还不能说明新结果带来了原来没有的机会，因为旧历史里也许另有别处可以顶上。设良基过去图 $U$ 建于节点集 $M$，节点 $n \in M$ 在 $U$ 中极大，删去 $n$ 后的前切口 $A = M \setminus \{n\}$ 非空（由某 $p \in A$ 见证），后切口为 $B = M$。活动 $a$ 按候选接线 $s \in M^{P_a}$ 形成的新节点 $\star$ 尚未加入 $U$，对这份接线在 $B$ 处首次可行而在 $A$ 处尚不能开始。记 $W \subseteq P_a$ 为读 $n$ 的非空端口组，余口接线记作 $b \in A^{P_a}$。每次试验只把 $W$ 统一改接同一个旧点 $q \in A$，记改接接线为 $u_q = s[n \mapsto q]$，多口可重读同一点，共用节点在同一次运行中必须同值。

接续[保留已发生的事实](SOURCE-CHANGE.zh.md#now)的三层口径，固定一次成功运行 $x \in \operatorname{Runs}(U, R)$ 与旧点 $q \in A$，改接成功按只许原赋值 $x$、保留 $n$ 在 $U$ 上重选、删去 $n$ 只在 $A$ 上重选的顺序依次单向蕴含。

在[不可替的开启](Essential.lean)中，普遍不可替（`Essential`）排除只在 $A$ 上重选这一最宽松口径，要求存在良基开启使对一切 $q \in A$ 与一切合法赋值 $y \in \operatorname{Runs}(A, R)$（不同 $q$ 可各自重选），$a$ 按 $y \circ u_q$ 皆无输出。固定运行不可替（`FixedEssential`）只排除只许原赋值 $x$ 这一最严格口径，要求存在开启与成功运行 $x \in \operatorname{Runs}(U, R)$ 使同一次运行下一切 $q \in A$ 皆不能替。`Essential.fixed` 证得 `Essential` 蕴含 `FixedEssential`，反向一般不成立，确定律下 `essential_iff_fixedEssential` 证得二者重合。此外，存在某个 $p \in A$ 失败（见[发生之前已经换不得吗](SOURCE-CHANGE.zh.md#prior)）与存在同一次开启使所有 $q \in A$ 失败不可混同。后者在保留 $n$ 重选与删去 $n$ 仅在 $A$ 上重选之间的差异，也不能沿用该节复制 $n$ 为副本 $n'$ 的构造充当同一见证，因为添入副本后原节点 $n$ 会落入新的旧切口并立刻替上。

这一定义只测把 $W$ 统一改接单个旧点 $q$，既不放开 $W$ 内各口分别选源，也不改动旁口接线 $b$，更不等于 $a$ 此前不能按其它接线发生。它只推出在该成功运行中 $x(n)$ 异于每个旧点 $x(q)$，并不声称出现了全新类别或物质。若进一步要求 $U$ 节点有限覆盖，即得有限普遍不可替（`FiniteEssential`），`finiteEssential_iff_reachable` 将它等价地化为从空切口经有限原子步到达 $A$、添入 $n$ 开启 $a$ 且一切 $q \in A$ 在 $A$ 上皆不可替的见证。

<a id="values"></a>
## 固定取值的判据

锁定运行 $x$ 后，背景端口取值已成定局。对目标 $a$、非空口组 $W \subseteq P_a$ 与背景值组 $b \in V^{P_a}$，记 $\operatorname{Accepts}(a, W, b, v)$ 表示把 $W$ 统一填入 $v$、余口填入 $b$ 时 $a$ 在局部律 $R$ 下有产出。记避用子律 $R_G$ 仅保留输出不满足谓词 $G$ 的局部步（`avoiding`）。[值级判据](EssentialValues.lean)的跨值条件 `ValueCrossing` 断言存在 $(a, W, b)$ 与 $v \in V$ 使 $W$ 非空，且

$$
\forall i \in P_a,\ b(i) \in \operatorname{Reach}(R_G), \qquad v \in \operatorname{Reach}(R), \qquad G(v),
$$

其中 $G(u)$ 即 $\operatorname{Accepts}(a, W, b, u)$。此处先避开一切能用的输出，只由不能用的输出积累背景，$W$ 上的 $b(i)$ 在填值时会被覆盖，仅作保证旧过去非空的占位。

`fixedEssential_iff_valueCrossing` 对任意多值偏律无条件证得 `FixedEssential` 等价于 `ValueCrossing`，确定律下合并前节即得推论 `essential_iff_valueCrossing`。正向取固定运行不可替的开启与运行 $x$，由 `split_wiring` 分出 $W$ 与避开 $n$ 的背景接线 $b_0$，令 $b = x \circ b_0$。因 $n$ 极大，$A$ 向下闭合且由 $p$ 见证非空，把 $x$ 限到 $A$ 上因一切 $q \in A$ 皆不可替而成为避用子律 $R_G$ 的合法运行，展开即得每个 $b(i)$ 在 $R_G$ 下可达，同时 $U$ 展开给出 $x(n)$ 在 $R$ 下可达并满足 $G$。

反向的关键在于先推出来历，避免把一对已给的好坏值说成一次发生。既然 $v \in \operatorname{Reach}(R)$ 满足 $G$，沿其良基生成树归纳，`exists_avoiding_step` 必可取出一步 $R$ 合法生成，由全部在 $R_G$ 下可达的输入产出一个满足 $G$ 的值。随后把避用子律 $R_G$ 的全体良基生成证明合入同一张[普遍目录](Catalogue.lean)图 $T$，每节点固有产值皆避开 $G$，背景 $b$ 与该跨界步的全部输入皆可放回同一旧图 $T$ 之中。在 $T$ 顶添入极大节点 $n$ 执行该步并赋以跨界值，按 $W$ 接 $n$、余口接背景证明即得开启，改接任一旧证明均只供给避开 $G$ 的值。

<a id="barrier"></a>
## 多值偏律下的最大障壁

在任意多值偏律下，旧图重选可能联动改变共用节点的值，单靠固定取值已不够。考虑 $R$ 的全部完整生成证明构成之集 $C$（`Certificate`），每条证明记录产值、末步活动、局部合法性与全部子证明，按子证明连线成普遍目录图 $\mathcal{C}_o$（`catalogue`，指定根 $o \in C$ 只满足图的根项要求，不承担观测或先后角色）。同一子证明在不同证明中共用同一节点。由 `lift_to_catalogue`，任何良基图 $U$ 的 $R$ 运行 $x$ 皆可保活动、保接线、保产值地映入 $\mathcal{C}_o$，故 $\mathcal{C}_o$ 上的同图合法赋值可沿该映射拉回 $U$。正向映射可能合并原图的不同节点，拉回只保住相容于合并的赋值，不保证覆盖原图全部运行。

固定目标 $a$、非空口组 $W \subseteq P_a$ 与全端口背景证书 $b \in C^{P_a}$。尽管填值时不读取 $W$ 上的 $b(i)$，算子仍要求所有端口的 $b(i)$ 皆落入所求非空障壁 $K$ 内。正向构造可取旧点像集中的任意证书在 $W$ 处占位，若任取外部证书，可能使 $K$ 退为空集。记 $\operatorname{RunsOn}_R(S, z)$ 表示赋值 $z \in V^C$ 在节点集 $S \subseteq C$ 上处处满足局部律 $R$。在[最大障壁](Barrier.lean)中，单步算子 $F$（`BarrierStep`）把子集 $Y \subseteq C$ 映为全体满足下式的证书 $c \in C$

$$
\begin{aligned}
c \in F(Y) \iff &\ (\forall i \in P_a,\ b(i) \in Y) \ \land\ (\forall j,\ \operatorname{src}(c, j) \in Y) \\
&\ \land\ \forall z \in V^C,\ \bigl(\operatorname{RunsOn}_R(Y \cup \{c\}, z) \to \neg \operatorname{Accepts}(a, W, z \circ b, z(c))\bigr).
\end{aligned}
$$

即使 $c \notin Y$，第三项仍同时要求 $z$ 在 $Y$ 与 $c$ 自身这一步满足局部律。$Y$ 增大时前两项单调保持，合法赋值 $z$ 只会减少，故 $F$ 单调。取最大不动点 $K = \bigcup \{Y \subseteq C \mid Y \subseteq F(Y)\}$（`Barrier`），`barrier_iff` 与 `barrier_closed` 证得 $K = F(K)$ 且 $K$ 向下闭合。[障壁等价](EssentialBarrier.lean)的主定理 `essential_iff_properBarrier` 证得 `Essential` 充要于存在 $(o, a, W, b)$ 使 $W$ 非空且 $\emptyset \neq K \subsetneq C$（`ProperBarrier`）。

正向由开启 $(U, n, p, a, s)$ 的成功运行 $x$ 出发，分出 $W$ 与背景 $b$（$W$ 处以旧点 $p$ 占位），借 `lift_to_catalogue` 将 $(U, x)$ 映为 $f \in C^M$，取 $o = f(p)$、$fb = f \circ b$ 与旧点像集 $Y = \{f(m) \mid m \neq n\}$。由 $n$ 极大知 $Y$ 含全部 $fb(i)$ 且向下闭合，任何 $Y$ 上合法赋值 $z$ 拉回即得 $A$ 上合法赋值 $z \circ f$，普遍不可替于是给出 $Y \subseteq F(Y)$，故 $f(p) \in Y \subseteq K$。另一方面，目录固有产值 $\pi_1$ 具备全局合法性（`catalogue_runs`），在 $K \cup \{f(n)\}$ 上还原出原运行使 $a$ 成功，从而排除 $f(n) \in K$。反向由 `barrier_boundary` 启动。因 $K$ 非空，$K = F(K)$ 把全部 $b(i)$ 收入 $K$。因 $C \setminus K$ 非空且目录良基（`catalogue_wf`），可取 $K$ 外而直接输入全在 $K$ 内的证书 $c$。既然 $c \notin F(K)$ 而前两项成立，必存在满足 $\operatorname{RunsOn}_R(K \cup \{c\}, z)$ 的赋值 $z$ 使 $a$ 接受 $z(c)$。将目录图限到向下闭合集 $K \cup \{c\}$ 并取 $c$ 为极大节点、$K$ 中任一元为旧点，则 $z$ 见证开启，任何 $K$ 上合法赋值在 $K$ 外补全后仍受不动点条件阻断。

这一判据仅给出给定局部律、共用与可行性语义下的存在条件，不预置外部时间线或观察者。$K$ 可以无限，边界点 $c$ 不必唯一，最大不动点也不保证有限步收敛。在非确定律下，前驱锥以外的旁支若与 $c$ 或背景共用更早输入，其局部律约束可联动筛除其余合法取值，因此必须对整片旧域 $Y$ 联合量化。只有在确定律下，旁支不再筛除取值，[前驱锥判据](BarrierValues.lean)的 `avoidsOnCone_of_barrier` 与 `barrier_iff_avoidsOnCone` 才将 $c \in K$ 退回逐锥判据（`AvoidsOnCone`），并由 `avoidsOnCone_reachable` 重新接回避用可达性。

[障壁等价](EssentialBarrier.lean)进一步将判据推广至带额外自由值集 $X \subseteq V$ 的情形（`EssentialBeyond`），除全部旧点外还禁止任一 $v \in X$ 统一填 $W$ 使 $a$ 成功。最大不动点 $K$ 的定义不变，仅追加对一切 $K$ 上合法赋值 $z$ 与 $v \in X$ 的拒绝条件，即得 `essentialBeyond_iff_properBarrierBeyond`，因正向把 $Y$ 放进 $K$ 后可选赋值只少不多，对 $X$ 的排除自动沿拉回继承。在普通 `Essential` 中，新点 $n$ 仍可能只是晚出现的零输入起点。按末步读取的不同可达输入值种数 $k$ 选取免费值集 $X_k$ 可逐级排除这类情形，取 $k = 0$ 排掉零输入产物，取 $k = 1$ 连多口重读同一可达值的产物也一并排掉，而各输入更早如何生成不受限制，详见[确须哪些输入一起作用](INPUT-WIDTH.zh.md#start)。

<a id="joint"></a>
## 新用处能在单个值上读出来吗？

把前切口 $A$ 上取遍旧点 $q \in A$ 与合法赋值 $y \in \operatorname{Runs}(A, R)$ 所能供给 $a$ 的全部改接输入元组记作 `PriorTuples`。[联合输入差](EssentialInputs.lean)的 `any_prior_iff_jointLower` 无条件证得，至少有一个旧点可替充要于[共同记录](FRONTIER.zh.md#cut)所定义的联合下闭包 `jointLower` 中存在某元组 $g$ 使 $a$ 在 $R$ 下有输出。正向借恒等模拟立得，反向从下闭包取出旧改接元组 $h$ 与逐口关联 $g$、$h$ 的局部前向模拟 $B$，把 $a$ 的成功迁至 $h$ 即得可替。因此，若所有旧点在 $A$ 上重选赋值后皆换不上，推论 `successful_tuple_not_in_prior_lower` 表明使 $a$ 成功的输入元组 $x \circ s$ 必落在该共同下闭包之外，且由 `prior_value_ne_of_same_background`，与 $x$ 在旁口同值的旧运行皆满足 $y(q) \neq x(n)$。

固定一次原接线能让 $a$ 成功的整图运行 $x \in \operatorname{Runs}(U, R)$，若在 $x$ 下将 $n$ 改接给某个旧点 $q$ 失败，且满足单点可替代（`Relabels R (x n) (x q)`），`exists_varying_background` 就给出另一份整图 $U$ 的合法运行 $y \in \operatorname{Runs}(U, R)$（不保证使 $a$ 成功），在至少一个旁口 $s(i) \neq n$ 上异于 $x$。若沿良基图 $U$ 提升该单点模拟所得的整图运行 $y$ 在每个旁口都与 $x$ 同值，该模拟就会逐口关联 $x \circ s$ 与改接元组 $x \circ s[n \mapsto q]$，使 $q$ 在原运行 $x$ 下即可替上，产生矛盾。在普遍不可替的同一次开启下，若局部律为确定律（`Determinate.distinguishesSource`）或满足单点模拟可合并为联合模拟（`Coherent.distinguishesSource`），则在其成功运行 $x$ 中每个旧点 $q \in A$ 都无法单点替代 $x(n)$（`DistinguishesSource`）。这只比较同一次运行 $x$ 内的取值。在普遍不可替下且目标 $a$ 至多有一个输入口时，`not_relabels_of_atMostOnePort` 无需合并条件，进一步跨 $A$ 上任意不同合法赋值 $y$ 排除对 $y(q)$ 的单点替代。

跨一切局部律时，[关系新颖](JointNovelty.lean)的 `universal_distinguishesSource_iff` 证得普遍成立 `DistinguishesSource` 充要于有起点树时每个活动至多一口。反向界由 `exists_joint_novelty` 给出。只要存在叶活动且某活动 $a$ 有两口 $i \neq j$，取有限输出的二值非恒输入律，令至多一口的活动无约束、多口活动恰在输入非常值时容许任意输出。凭恒等与取反模拟，任意两值单点完全互换，每棵树皆可取遍每值。

取单叶 $p$ 为前切口，添入第二片叶 $n$ 仅接 $a$ 的 $i$ 口、余口接 $p$，令 $x(p) \neq x(n)$ 即成功。一旦把 $i$ 改接回 $p$，全部端口被迫共读同一旧点，无论怎样重选赋值都不可能让单点同时取两值供给两口，于是 `FiniteEssential` 仍成立。在这张图里，$p$ 与 $n$ 只是两片独立的零输入叶，彼此还没有相互依赖。该反律仅证明联合接线的差异可以在所有单点均可替时成立，并没有证明相互作用产生了这种差异。要排除零输入提前供给，见[输入宽度](INPUT-WIDTH.zh.md#single)。

<a id="limit"></a>
## 两个量词方向为何不可普遍加强

仅凭某一个旧来源 $p$ 换不上（`RobustChange`），不能普遍推出存在一次开启使所有旧来源都换不上（`Essential` 或 `FixedEssential`）。[量词边界](EssentialLimit.lean)的 `universal_some_to_all_determinate_iff` 与 `universal_some_to_all_iff` 证得，即使限制在确定律范围内，该蕴含跨一切律成立也充要于有起点树时无活动带输入口。

必要性由 `exists_some_not_all` 证得。只要存在起点且有带口活动，取确定二值律令零口活动仅出 $0$、带口活动恰在全 $0$ 输入时输出 $1$。产出的 $1$ 换不上 $0$，故有 `RobustChange`。但若 `FixedEssential` 成立，据 `fixedEssential_iff_valueCrossing` 与 `exists_leaf_step_of_reachableValue`，任何非空避用前切口必含一个零口叶产出 $0$，于是 $0$ 必被目标拒绝，与带口活动唯一接受全 $0$ 输入矛盾。

另一量词方向同样不可普遍加强。`universal_fixed_to_essential_iff` 证得，跨一切局部律普遍有 `FixedEssential` 推 `Essential` 充要于同一条件，即有起点树时无活动带输入口。必要性由 `exists_fixed_not_essential` 证得。在同等签名下取非确定二值律，令所有活动在全 $0$ 输入时任出 $0$ 或 $1$。固定运行中旧点全出 $1$、新点出 $0$ 即得 `FixedEssential`，但允许重选后全图恒赋 $0$ 总让每个旧点替上，连 `RobustChange` 也不成立。两类反例只在跨律层面上否证普遍蕴含，不排除个别固定律上反向成立。
