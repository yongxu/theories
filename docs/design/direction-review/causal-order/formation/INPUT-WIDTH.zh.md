<a id="start"></a>
# 新用处究竟要多少种输入一起作用？

仅仅排除旧图里已有的单个节点，还不能判断后续开启究竟排除了哪一类生成法。晚到的零输入起点或反复读取同一值的多口活动，都可能因先前未出现而看似不可替代。把凡能以至多 $k$ 种可达值作末步输入生成的产物都提前供旧图自由使用，再检验目标能否接通，便可具体排除所有以至多 $k$ 种可达值作末步输入的生成法。

固定签名 $(S, P)$、局部律 $R$ 与节点集 $M$ 上的良基图 $U$，基本记号见[旧点都换不上](ESSENTIAL.zh.md#start)。对自然数 $k$，记 $X_k \subseteq V$（[输入宽度](InputWidth.lean)的 `FewInputValue`）为全体满足下述条件的值 $v \in V$，存在活动 $d \in S$ 与输入赋值 $f \in V^{P_d}$ 使

$$
R_d(f, v) \ \land\ (\forall i \in P_d,\ f(i) \in \operatorname{Reach}(R)) \ \land\ \operatorname{AtMost}_k(f),
$$

其中 $\operatorname{AtMost}_k(f)$（`AtMostInputs`）表示存在长度至多为 $k$ 的列表覆盖 $f$ 的全部取值。集合 $X_k$ 只看最后一次生成用到的不同输入值个数，各输入自身的历史可以任意复杂，也不要求它们曾在当前旧图中同时出现。由 `fewInputValue_zero_iff`，$X_0$ 只排除全部零输入活动直接产出的裸起点，经单个可达值一元传递出的新值仍可落在 $X_0$ 之外。只有 $k \ge 1$ 时，$X_k$ 才收进零输入产物以及任意多口同读同一可达值的产物，排除 $X_k$ 才强制末步至少读取 $k+1$ 种不同输入值，而这些不同来源仍允许共用更早的同一祖先。归类只看产出的值，同一值只要另有至多 $k$ 种可达输入的单步生成法便先交给旧图。

比较时只放宽旧图一端。设极大节点 $n \in M$ 使目标活动 $a$ 按接线 $s \in M^{P_a}$ 首次可行，此接通仅依 $R$ 运行，不用免费值，且前切口 $A = M \setminus \{n\}$ 由某旧点 $p \neq n$ 见证非空。前切口 $A$ 是该次加入 $n$ 之前已有的全部节点，它可包含与 $n$ 没有前驱路径关系的支路，不能把 $A$ 等同于 $n$ 的严格前驱锥。检验 $n$ 之前能否接通时，允许在 $A$ 上任选合法赋值 $y$，共用节点在同一次运行中取同值，并额外提供 $X_k$ 中的自由值。旧端多给自由值只在给定律下做单步反事实排除，既不声称此前走任意多中间步骤也造不出目标，也不说明谁懂得改线。固定原图已实现取值的口径见[保留已发生事实](SOURCE-CHANGE.zh.md#now)。

<a id="single"></a>
## 统一换源与输入宽度边界

先看固定其余接线的统一换源口径。对给定候选池 $X \subseteq V$，[障壁等价](EssentialBarrier.lean)的 `EssentialBeyond R X` 断言，存在良基图 $U$、极大节点 $n$、旧点 $p \neq n$、活动 $a$、非空口组 $W \subseteq P_a$ 与避开 $n$ 的背景接线 $b \in A^{P_a}$，使 $a$ 按 $W$ 读 $n$ 且余口按 $b$ 接入的方式在 $n$ 加入后首次可行，而对 $A$ 上任意合法赋值 $y$、任意旧点 $q \neq n$ 与任意 $v \in X$，将 $W$ 统一换成 $y(q)$ 或 $v$ 后，$a$ 都不能产出。取 $X = X_k$ 即得输入宽度口径，对固定律 $R$，其充要判据为普遍目录上存在排除 $X_k$ 的[最大不动点](ESSENTIAL.zh.md#barrier)真障壁（`essentialBeyond_iff_properBarrierBeyond`）。

在任一见证该开启的运行 $x$ 中，把 $x$ 限到 $A$ 上仍是合法赋值。若 $x(n) \in X_k$ 或对某 $q \neq n$ 有 $x(n) = x(q)$，该值便可统一填上 $W$ 使 $a$ 产出，与阻断矛盾。因此 `new_value_not_extra` 证得 $x(n) \notin X_k$ 且对所有 $q \neq n$ 均有 $x(n) \neq x(q)$。由 $U$ 良基，$n$ 的每个输入值 $x(\operatorname{src}(n, i))$ 皆在 $R$ 下可达。若这些输入值能被至多 $k$ 项覆盖，则 $n$ 自身这一步便把 $x(n)$ 送入 $X_k$，故 `not_few_width` 推出输入值族 $i \mapsto x(\operatorname{src}(n, i))$ 不能被至多 $k$ 项覆盖，经映射复合再推出输入节点族 $i \mapsto \operatorname{src}(n, i)$ 也不能被至多 $k$ 项覆盖，且 $\operatorname{op}(n)$ 超过 $k$ 个端口（`MorePorts`）。

进一步看规模下界，[宽度边界](WidthBoundary.lean)的 `width_size_bound` 与 `width_value_size_bound` 分别证得，任意覆盖 $U$ 全部节点的有限列表至少有 $k+2$ 项，任意覆盖运行 $x$ 全部取值的有限列表也至少有 $k+2$ 项。推导都用到良基性，一方面保证各输入值皆可达，另一方面因前驱关系无自环而使 $n$ 的每个直接输入节点 $\operatorname{src}(n, i)$ 都异于 $n$。从任一覆盖 $U$ 全部节点的列表中删去 $n$，余项仍须覆盖全部直接输入节点，故列表长度至少为 $k+2$。这一节点下界仅需图 $U$ 良基、$x$ 是 $U$ 上的合法运行以及 $x(n) \notin X_k$，无须要求 $n$ 极大。若再满足 $x(n)$ 异于 $n$ 的各直接输入值（对所有 $i \in P_{\operatorname{op}(n)}$ 有 $x(\operatorname{src}(n, i)) \neq x(n)$，在见证开启的运行中已由 `new_value_not_extra` 结合 $\operatorname{src}(n, i) \neq n$ 保证），同样从覆盖运行 $x$ 全部取值的列表中删去 $x(n)$，余项仍须覆盖全部直接输入值，列表长度也至少为 $k+2$。这两个下界都只计节点或取值的个数，均不自动给出两两不可单点互换的 $k+1$ 个行为类。

跨一切载体 $V$ 与局部律 $R$，对任意 $k > 0$，[宽度边界](WidthBoundary.lean)的 `exists_essentialBeyond_width_iff` 证得

$$
\bigl(\exists V,\, \exists R,\ \operatorname{EssentialBeyond}(R, X_k)\bigr) \ \Longleftrightarrow\ \operatorname{Nonempty}(\operatorname{Tree}_P) \ \land\ \exists d \in S,\ \operatorname{MorePorts}_P(d, k).
$$

必要性来自 `EssentialBeyond.needs_more_ports`，充分性取后文构造的 $a = d$ 即可。在 $k = 0$ 处，[起点边界](SeedBoundary.lean)的 `exists_essentialBeyond_seed_iff` 给出精确边界

$$
\bigl(\exists V,\, \exists R,\ \operatorname{EssentialBeyond}(R, X_0)\bigr) \ \Longleftrightarrow\ \operatorname{Nonempty}(\operatorname{Tree}_P) \ \land\ \exists i,\, j \in \Sigma_{s \in S} P_s,\ i \neq j.
$$

若整个签名至多只有一个带标签的输入位，目标 $a$ 只能是这唯一的单口活动，任何被阻断的旧点经它皆无后继，而极大节点 $n$ 的输入仅来自旧点，故 $n$ 无法执行该活动，只能是已归入 $X_0$ 的零输入起点，矛盾。不定律下同一零输入标签虽可在不同发生处产出不同值，而 $X_0$ 收纳其全部可能值，无法借此绕开边界。充分性在两端口同属一活动时由 $k = 1$ 情形经 `EssentialBeyond.antitone` 收缩得到，分属两活动时直接取后文 $k = 0$ 构造。

<a id="joint"></a>
## 真的必须保留这组区别吗？

末步出现超过 $k$ 种不同的具体值，还不能说明这些值真的无法合并到更少种类中。如果存在一个前向模拟，能把这组输入连同其余背景一起送进至多 $k$ 种可达值，那么由此造出的新值就会落入 $X_k$ 产物的替代范围，开启阻断便不再成立。因此，前切口全重选的阻断所排除的，是把新值或其整组输入经同一个模拟送入至多 $k$ 种可达值的单向对应。

为写清方向，记 $v \preceq w$ 表示 `Relabels R v w`（参见[联合模拟](JointSimulation.lean)），意思是存在局部前向模拟 $B$ 使 $B(v, w)$ 成立，等价地在任意良基共用后续里都可将 $v$ 换成 $w$ 并允许其余节点按 $R$ 重新取值。对候选池 $X \subseteq V$，定义其下闭包为

$$
\operatorname{lower}(X) = \{ v \in V \mid \exists w \in X,\ v \preceq w \}.
$$

[自由值下闭](FreeValues.lean)的 `essentialBeyond_iff_lower` 表明，对任意候选池 $X \subseteq V$，允许 $X$ 统一填上 $W$ 与允许整个下闭包 $\operatorname{lower}(X)$ 统一填上 $W$ 得到相同的阻断，即 $\operatorname{EssentialBeyond}(R, X) \iff \operatorname{EssentialBeyond}(R, \operatorname{lower}(X))$。核心引理 `no_free_lower` 用同一个局部前向模拟 $B$ 完成推导。假若 $A$ 上某合法赋值 $y$ 与某 $v \in \operatorname{lower}(X)$（记 $w \in X$ 满足 $B(v, w)$）能让 $a$ 产出，先由 `Simulates.lift_runsOn` 用同一个 $B$ 沿良基前切口 $A$ 把 $y$ 提升为合法赋值 $y'$，满足 $\forall m \in A,\ B(y(m), y'(m))$，同时将 $W$ 上的 $v$ 换为 $w$。

于是 $a$ 的全部输入口连同背景口 $b(i)$ 都逐口满足这同一个 $B$，按前向模拟走过目标步，便得出 $y'$ 与 $w \in X$ 使 $a$ 产出的矛盾。这一论证实质用到前切口 $A$ 上一切合法赋值 $y'$ 都阻断 $X$，若只锁定原运行 $x$ 的取值，便没有把 $y$ 改选为 $y'$ 的依据。由此 `new_value_not_lower` 直接推出，凡见证开启的运行 $x$ 所产新值都满足 $x(n) \notin \operatorname{lower}(X_k)$，即 $x(n)$ 不能被 $X_k$ 中任何值单点替代。

再顺着产生 $x(n)$ 的这一步倒推，设 $n$ 读入的输入元组为 $f(i) = x(\operatorname{src}(n, i))$。此处关注节点 $n$ 的输入，[下游目标的输入](ESSENTIAL.zh.md#joint)则考察下游活动 $a$ 的输入。[有效宽度](EffectiveWidth.lean)的 `no_joint_compression`（由 `new_value_not_lower` 与 `not_jointLower_few` 合成）证得，$f$ 不能落在由一切各分量皆可达、全组至多取 $k$ 种值的元组生成的联合下闭包 `jointLower` 中。

也就是说，不存在单个局部前向模拟 $B$ 与满足 $\forall i \in P_{\operatorname{op}(n)},\ g(i) \in \operatorname{Reach}(R)$ 且 $\operatorname{AtMost}_k(g)$ 的元组 $g$，使对每个端口 $i$ 同时成立 $B(f(i), g(i))$。否则把这同一个模拟 $B$ 作用在 $R_{\operatorname{op}(n)}(f, x(n))$ 这一步上，便产出某值 $w$ 满足 $R_{\operatorname{op}(n)}(g, w)$ 与 $B(x(n), w)$，即 $w \in X_k$ 且 $x(n) \preceq w$，与 $x(n) \notin \operatorname{lower}(X_k)$ 矛盾。

这里排除的是用同一个前向模拟把全部端口一起送入至多 $k$ 种可达值，并不排除各口分别取不同模拟把 $f(i)$ 换成 $g(i)$。若局部律额外满足相干条件 `Coherent`（参见[联合模拟](JointSimulation.lean)），逐口关系 $\forall i,\ f(i) \preceq g(i)$ 可合并为同一个模拟，`Coherent.no_pointwise_compression` 随之对一切满足 $\forall i,\ g(i) \in \operatorname{Reach}(R)$ 与 $\forall i,\ f(i) \preceq g(i)$ 的元组 $g$ 排除 $\operatorname{AtMost}_k(g)$。`Coherent` 在此只用作合并的充分条件，不声称它对单次推论必要。

<a id="free"></a>
## 放开全部接线与联合见证

再放开目标 $a$ 的全部接线，允许每个输入位 $i \in P_a$ 各自挑选一个旧点 $q_i \in A$ 或 $X_k$ 中任意值，所有旧点取自 $A$ 上同一份合法赋值 $y$。[全接线不可启](ActivityBeyond.lean)的 `ActivityBeyond` 取 $X = X_k$ 时断言，存在良基图 $U$、极大节点 $n$、旧点 $p \neq n$ 与接线 $s \in M^{P_a}$，使 $a$ 在 $n$ 加入后按 $s$ 首次可行，而在 $n$ 之前无论 $y$ 如何取值、各口怎样独立重新接线，$a$ 都无法单步启动。

此口径排除了 $a$ 此前一切重新接线的单步启动，仍不排除在 $n$ 之前增设中间步骤。统一换源只是固定旁口并同源替换 $W$ 的特例，故 `ActivityBeyond.essentialBeyond` 证得全接线不可启蕴含前节的统一换源阻断。二者的严格分离见后文 $k > 0$ 且 $a = d$ 的构造，在只有一种有输入的活动时，更不存在任何载体与局部律下的全接线见证。对所有自然数 $k$，[宽度边界](WidthBoundary.lean)的 `exists_activityBeyond_width_iff` 给出跨载体与律的充要条件

$$
\bigl(\exists V,\, \exists R,\ \operatorname{ActivityBeyond}(R, a, X_k)\bigr) \ \Longleftrightarrow\ \operatorname{Nonempty}(\operatorname{Tree}_P) \ \land\ \operatorname{Nonempty}(P_a) \ \land\ \exists d \in S,\ \bigl(d \neq a \ \land\ \operatorname{MorePorts}_P(d, k)\bigr).
$$

必要性由 `ActivityBeyond.necessary` 与 `cannot_start_before_ne` 给出。在成功运行 $x$ 中，极大节点 $n$ 的全部来源均在 $A$ 内。若 $\operatorname{op}(n) = a$，则把 $x$ 限到 $A$ 上并按 $\operatorname{src}(n)$ 接线即可让 $a$ 单步启动，违背全接线不可启。故必有 $d = \operatorname{op}(n) \neq a$，再由 $x(n) \notin X_k$ 与 `not_few_width` 得 $\operatorname{MorePorts}_P(d, k)$，且 $s$ 读到 $n$ 迫使 $P_a$ 非空。

前节 $k > 0$ 与本节全部 $k$ 的充分性，统一由[宽度见证](WidthWitness.lean)的 `exists_width_witness` 证得。只要签名满足起点树非空、$P_a$ 非空与 $\operatorname{MorePorts}_P(d, k)$，先由[有限宽像](FiniteImage.lean)的 `finite_wide_image` 从 $P_d$ 挑出 $k+1$ 个不同端口构成有限集 $N$，其余端口映向其中一点 $q_0 \in N$，所得映射 $f \in N^{P_d}$ 的像不能被至多 $k$ 项覆盖。取载体 $V = \operatorname{Option} N$，含 $k+1$ 个普通值与特殊值 $\bot$。局部律 $R$ 只含两条规则，活动 $d$ 在输入不能被至多 $k$ 项覆盖时可产 $\bot$，任意活动在全口输入 $\bot$ 时可产任意普通值。

零输入活动空真满足后一前提，在非确定律下允许同一零输入标签分别产出全部 $k+1$ 个普通值。过去图 $U$ 以 $M = \operatorname{Option} N$ 为节点集，前切口放 $k+1$ 个该零输入节点，顶上添极大节点 $n$ 执行 $d$ 并按 $f$ 连入，目标 $a$ 全口读 $n$。接通时 $n$ 汇集 $k+1$ 种普通值产出 $\bot$，$a$ 随即可产普通值。

在 $n$ 之前，任何至多 $k$ 种输入的单步都触发不了前一条规则，故 $X_k$ 与前切口全部节点都取不到 $\bot$。因 $P_a$ 非空，旧端凑不出全 $\bot$ 输入，只能尝试前一条规则。当 $d \neq a$ 时该规则不适用于 $a$，全接线口径随之阻断。当 $a = d$ 且 $k > 0$ 时，旧端 $d$ 仍可按原来的多值输入直接启动，只是统一改接把 $a$ 全口换作同一值（至多 $1 \le k$ 种），恰落在 $\operatorname{AtMost}_k(g)$ 的排除范围内。上述充要条件的量词均为存在某个载体 $V$ 与局部律 $R$，且允许零输入产出不同值，不能当作给定局部律 $R$ 的充分判据。

同一个 `exists_width_witness` 见证也恰达到前文的规模下界。该构造满足输出有限（`FiniteOutputs`），$U$ 的节点集与载体 $V$ 各自都可被至多 $k+2$ 项列表覆盖，恰与 `width_size_bound` 和 `width_value_size_bound` 的下界吻合。同时，在 $U$ 的每一份合法运行 $x$ 中，$n$ 各输入口上的值两两单点可替代，即对所有 $i, j \in P_{\operatorname{op}(n)}$ 均有 `Relabels R (x (U.src n i)) (x (U.src n j))`。其见证是交换任意两个普通值、保持 $\bot$ 与其余普通值不动的对合双射，该双射保输入种数且不动 $\bot$，直接诱导一条局部前向模拟，各口所用的交换可以不同。

这里的单点替代只钉住一个给定值，允许其余各点随同一置换重新赋值。它不保证把某一个口原地改成另一个值、其余各口取值不动时，仍然有产出。

因此对所有 $k \ge 1$，$n$ 的每个输入位单独来看都能换成某个相同的已取输入值，整组都换成该值就不再可行，也不能用同一个前向模拟把整组输入送入至多 $k$ 种可达值。这可与[单独的测试](ESSENTIAL.zh.md#joint)中两片独立叶的反律对照，后者分离的是两片独立叶上的逐口替换，此处则在节点 $n$ 的 $k+1$ 种输入之间展示逐口可换与整组不可同换的差别。该反律仅刻画共同模拟与单点替换的数学界限，不构成对多样性起源的解释。

对给定的固定局部律 $R$，在有限取用条件下，针对空池或可由一张图给全且重选也不越出的候选池，全接线口径下已有存在性判据，见[固定律](FIRST-GAIN.zh.md#law)。对 $X_k$ 而言，[只看末步的界限](JOINT-HISTORY.zh.md#last)表明，仅凭单独使用 $X_k$ 无法开启以及目标本身可行并不足够，全接线口径下的完整刻画与障壁判据尚未解决。在允许无限输入的签名上，既不能默认总有离散的首次跨越，也不应把无限端口直接等同于无法离散跃迁。
