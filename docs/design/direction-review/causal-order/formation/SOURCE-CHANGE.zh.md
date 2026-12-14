<a id="start"></a>
# 新来的结果，能换成旧有的吗？

一件事刚补齐最后一个前提，下一步能开始，是有了一个输入就够，还是这一次的结果换不得？设良基过去图 $U$ 经单步切口推进 $A \to B$ 添入节点 $n$，使活动 $a$ 按候选接线 $s$ 构成的新节点 $\star$ 在 $B$ 处首次可开始。这里的首次仅指这次候选接线，既不表示 $a$ 首次出现，也不要求 $n$ 的值全新。取旧切口 $A$ 中节点 $p$，它可与 $n$ 不可比，也可已被 $a$ 的旁口或旧节点读取。现将 $s$ 读 $n$ 的口全改读 $p$，保留 $n$ 与 $U$ 其余部分，每次运行同一节点只取同一值。

若每活动输入端口有限且每组固定输入在局部律 $R$ 下只容有限输出，则跨全部良基过去图与单步开启，对每个旧节点 $p$ 各允许重选一次 $U$ 的合法赋值后总能保住至少一份运行，当且仅当存在对全部可生成活动封闭的可达值集 $X$，即

$$
X \subseteq \operatorname{Reach}(R), \qquad \forall a \in \operatorname{En}(R),\ \forall g \in X^{P_a},\ \exists w \in X,\ R_a(g, w).
$$

其中 $\operatorname{Reach}(R)$ 是全部良基树产出值的并，$\operatorname{En}(R)$ 是可作某棵可行树之根的活动集。封闭只要求选出一个组内输出，不要求含全部输出或 $X$ 有限，无可行起点时 $X$ 可空。其反面只断言存在至少一处开启，其中某个 $p$ 在一切合法运行下皆换不成，不断言处处或对全部 $p$ 失败，何时[所有旧来源都换不上](ESSENTIAL.zh.md#start)见另篇。

<a id="opening"></a>
## 刚可开始与两种换源

固定同宇宙的活动集 $S$、端口型 $P_a$、值域 $V$ 与局部律 $R$。过去图 $U$ 建于同宇宙的节点集 $M$，直接输入关系 $\prec_1$ 良基，不要求单根。运行 $x \in V^M$ 处处满足 $R$，添入按 $s \in M^{P_a}$ 接线执行 $a$ 的节点 $\star$ 得良基延拓 $U^+(a, s)$。

对照[怎样首次开始](OPENINGS.zh.md#change)，[单步开启](OpeningUse.lean)要求在 $U^+(a, s)$ 的切口偏序中存在添入 $n$ 的覆盖推进 $A \to B$，使 $p \in A$、$B$ 恰含全部旧节点，且 $\star$ 在 $B$ 可开始而在 $A$ 尚不能。`opensAfter_iff` 证得，对良基 $U$ 这充要于 $n$ 在 $U$ 中极大（$\forall m,\, \neg(n \prec_1 m)$）、$p \neq n$、$s$ 至少一口读 $n$ 且 $U^+(a, s)$ 可行。正向由 $A$ 向下闭合得极大性，由 $p \in A \not\ni n$ 得 $p \neq n$，由刚可开始得 $n \prec_1 \star$，由 $\star$ 可在 $B$ 开始得整图可行。反向从全图切口依次剥去极大元 $\star$ 与 $n$。

记 $s[n \mapsto p]$ 把读 $n$ 的口改向 $p$，余口不动，改线图记为 $E = U^+(a, s[n \mapsto p])$。在[改接效应](RedirectEffect.lean)中，锁定运行的换源失败（`FixedChange`）指存在良基开启 $(U, n, p, a, s)$ 与 $U$ 的固定合法运行 $x$，使 $a$ 按 $x \circ s$ 有输出而按 $x \circ s[n \mapsto p]$ 无输出。重选仍失败（`RobustChange`）指存在同类开启使 $E$ 重选全部合法运行后仍不可行，显然蕴含前者。按[同一段过去在两种接线下的切口](InputCuts.lean)，$B$ 与改线后保留 $n$ 的旧节点切口 $B'$ 的边界元组皆由 $U$ 的合法运行限制而来，于是 `fixedChange_iff_cut` 将前者化为同一份运行 $x$ 在 $B$ 允许 $\star$ 而在 $B'$ 拒绝 $\star$（不预设观测日志），`robustChange_iff_cut` 将后者化为 $\star$ 在 $B'$ 不可开始。

<a id="now"></a>
## 保留已经发生的事实，此刻还能换吗？

对一次具体开启，旧图 $U$（节点集 $M$）已含极大节点 $n$，目标 $a$ 尚未执行。此处旧点仅指 $A = M \setminus \{n\}$ 中的节点，删去 $n$ 只是为了检验开启之前的反事实。固定旧点 $p \in A$、改接接线 $u = s[n \mapsto p]$、局部律 $R$ 与一次实际合法运行 $x \in \operatorname{Runs}(U, R)$，目标能否接上分出三个层级。最严格一层锁定实际运行 $x$，按[旧节点切口](InputCuts.lean)的 `before_admits_iff`，即检验 $x$ 的前沿取值是否容许新节点。中间一层保留 $n$ 但允许在整张旧图 $U$ 上重选全部取值，对应 `(U.extend a u).Feasible` 与 `canStart_before_iff`。最宽松一层只在 $A = M \setminus \{n\}$ 上重选合法赋值（记全体此类赋值为 $\operatorname{Runs}(A, R)$），连 $n$ 这一步的局部律也不再约束旧点取值，对应[发生前的改接](PriorChange.lean)的 `PriorAvailable`。

$$
\bigl(\exists w,\ R_a(x \circ u, w)\bigr) \ \Longrightarrow\ \bigl(\exists y \in \operatorname{Runs}(U, R),\ \exists w,\ R_a(y \circ u, w)\bigr) \ \Longrightarrow\ \bigl(\exists y \in \operatorname{Runs}(A, R),\ \exists w,\ R_a(y \circ u, w)\bigr).
$$

在 $x \in \operatorname{Runs}(U, R)$ 下，固定 $p$ 的成功性按此顺序单向蕴含（分别取 $y = x$ 与限制到 $A$），两级逆向一般皆不成立，各有反证，也不可断言同一见证对一切旧点同时给出两级分离。第一级逆向（保留 $n$ 重选成功而锁定 $x$ 失败）可由[旧来源边界](EssentialLimit.lean)的 `exists_fixed_not_essential` 见证。只要签名有良基起点与至少一输入位置，就存在非确定律与一次合法成功运行 $x$，锁住 $x$ 则所有旧点都不能替，允许重选过去则每个旧点都能替。证明取仅接受全 $\mathrm{false}$ 输入而输出任选的布尔律，旧点全取 $\mathrm{true}$、$n$ 取 $\mathrm{false}$ 堵死 $x$ 下全部换源，全 $\mathrm{false}$ 赋值虽能重做整张过去图，却改掉了这次成功运行用来比较的旧值。第二级逆向（只在 $A$ 上重选成功而保留 $n$ 重选失败）的充要条件见[两步不能共用一次赋值](#prior)。研究者能在模型里另配赋值，既不说明现实中总能重选，也不等于行动者能回写过去，改线图可行不能当作保留旧事实仍可换源。

反过来，若成功的重选 $y$ 在 $u$ 的每一实际输入源都与 $x$ 同值，则两次局部输入相同，$x$ 也可行。所以每份使改接成功的重选，若本次改接失败，至少改动了接线 $u$ 实际读取的一个旧值。特别在良基图与确定律下，[单步延拓与唯一性](NextWiring.lean)的 `runs_unique_of_determinate` 保证合法运行唯一，故 $y = x$，前两类检验随之重合（跨见证见[改接效应](RedirectEffect.lean)的 `robustChange_iff_fixed`），与第三层的重合见下节，但确定律这一充分条件并不必要。若只固定部分观测，须对与记录相容的赋值另给量词，而这类量词仍只刻画规则相容性，尚不能推出谁能看见、被允许改或来得及改。

同样地，放开整份历史重选时，[极小历史也可能缩短](FIRST-GAIN.zh.md#now)。若在固定事实的极小历史之内，放开整份历史重选便能用某个更小的闭合子历史接通，那么任一成功输入元组中都至少有一个值没有在这个子历史的原赋值中出现。

<a id="prior"></a>
## 发生之前已经换不得吗？

改线图 $E$ 仍保留 $n$。为问 $n$ 发生前改读 $p$ 能否成立，[发生前的改接](PriorChange.lean)定义发生前可改接（`PriorAvailable`），指存在在 $M \setminus \{n\}$ 上满足 $R$ 的赋值 $x$ 使 $a$ 按 $x \circ s[n \mapsto p]$ 有输出。当 $n$ 极大且 $p \neq n$ 时，两项要求皆不读 $x(n)$，同时保留 $U$ 其余全部旧节点、旁支及生成 $n$ 的前驱约束。这里的过去允许旁支，不能说只需单根的纯前驱锥。

[两道切口](RewiredCuts.lean)的 `priorAvailable_cuts` 在 $E$ 中造出覆盖切口对 $A \lessdot B$（$B$ 含全部旧节点，$A$ 删去 $n$），证得发生前可改接等价于 $\star$ 在 $A$ 可开始，$E$ 可行等价于 $\star$ 在 $B$ 可开始。固定开启上，$E$ 可行限制到 $M \setminus \{n\}$ 即得发生前可改接，反向未必成立。`priorAvailable_and_not_redirected_iff_split` 证得二者分离充要于在 $A$ 处 $n$ 与改接后的 $\star$ 各自可开始，却不存在 $A$ 上同一份联合边界取值同时容许二者。这不要求二者有共同直接输入，相关性可经不同直接输入沿 $A$ 内更早共享约束传来。确定律下，`priorAvailable_iff_redirected_of_determinate` 证得二者重合，因 $U^+(a, s)$ 给出的运行 $x_0$ 与向下闭合集 $M \setminus \{n\}$ 上任何合法赋值在该集处处相等。

跨全部良基过去取存在量词时，无须有限性，`robustChange_iff_prior` 证得重选仍失败等价于存在良基开启使发生前改接失败。反向直接限制即得。正向保留整张 $U$，按 $n$ 的活动与接线添入新极大副本 $n'$ 得 $U'$，将 $s$ 读 $n$ 的口改读 $n'$ 得 $s'$，令 $x(n') = x(n)$ 保持开启。关键在于，副本 $n'$ 之前的过去 $U' \setminus \{n'\}$ 恰为整张 $U$，仍保留原节点 $n$ 这个旁支及其生成约束。若副本之前可改接，其赋值限制到 $U$ 即令 $E$ 可行，矛盾。该等价跨见证成立，经副本转换，不保证原 $n$ 之前或对全部 $p$ 失败。

<a id="one"></a>
## 固定一次赋值的单值换源

锁定运行 $x$ 时，改接只在若干口把 $x(n)$ 换为 $x(p)$。[源值缺口](SourceChange.lean)定义单值缺口（`SourceGap`），指存在活动 $a$、可达输入 $f, g \in V^{P_a}$ 与值对 $(v, w)$，使每口满足 $f(i) = g(i)$ 或 $(f(i), g(i)) = (v, w)$，且 $a$ 在 $f$ 成功而在 $g$ 失败。`one_pair_of_finite_pairs` 证得，只要相异口上的有序对落在有限表 $l$ 内，即便 $P_a$ 无穷也可压成单值缺口。对 $l$ 归纳，表空则 $f = g$ 矛盾，对表头 $(v, w)$ 将全部 $(v, w)$ 口改为 $w$ 得 $f'$，成功则归约到表尾，失败则 $(f, f', v, w)$ 即所求。故端口有限或可达值有限时，它退回局部缺口（某活动在两组可达输入上一成一败）。

[从局部律构造](GeneratedChange.lean)的 `fixedChange_iff_sourceGap` 无条件证得锁定运行失败等价于单值缺口。正向展开良基图 $U$ 知 $x$ 处处产出可达值。反向取相异口 $j$ 使 $f(j) = v \neq w = g(j)$，以全部良基生成证明排成目录图 $T$（各证明产值即合法运行），取产出 $f(i)$ 的证明 $c(i)$ 与产出 $w$ 的证明 $p$，复制 $c(j)$ 的末步添入极大节点 $n$ 赋以 $v$，借 `route_pair` 将不变口接 $c(i)$、相异口接 $n$。改接 $n \mapsto p$ 使输入由 $f$ 变为 $g$，而 $n$ 仅复制既有可达值 $v$。有限端口下这与局部缺口重合。

<a id="joint"></a>
## 允许整图重选时的目录分裂

放开旧赋值后，非确定律下共享节点可整体换值，须比较生成证明。记 $\mathcal{C}$ 为全体良基生成证明集 $K$ 构成的普遍目录图（任定一根）。[联合目录](JointChange.lean)的 `robustChange_iff_catalogueSplit` 对任意口数与非确定律证得，重选仍失败充要于存在活动 $a$ 与目录接线 $f, g \in K^{P_a}$，使 $\mathcal{C}^+(a, f)$ 可行、$\mathcal{C}^+(a, g)$ 不可行，且相异口上的证明对仅有有限种。

正向沿 $U$ 的良基依赖递归，把 $U^+(a, s)$ 的运行 $x$ 映成保活动、接线与产值的 $h \in K^M$，取 $f = h \circ s$ 与 $g = h \circ s[n \mapsto p]$，相异口只出现 $(h(n), h(p))$。目录产值见证 $f$ 可行，若 $g$ 有运行 $y$ 则拉回 $y \circ h$ 令 $E$ 可行，矛盾。反向对目录可行性施用 `one_pair_of_finite_pairs` 得单证明对 $(v, w)$ 上的成败翻转 $(F, G)$，在 $\mathcal{C}$ 上复制 $v$ 的末步添入极大节点 $n$ 并借 `route_pair` 接线。令 $x(n) = x(v)$ 保住原延拓可行，改接 $n \mapsto w$ 后若有运行，限制回 $\mathcal{C}$ 即令 $G$ 可行，矛盾。目录全部侧支皆受约束，有限端口下有限证明对自动成立。确定律下运行至多一份，`robustChange_iff_fixed` 使两种换源失败重合，兼有有限端口时 `robustChange_iff_incompatible` 将其化为树级不兼容。

<a id="closure"></a>
## 封闭值集与局部律刻画

[可行接线](EnabledWiring.lean)考察两项图级性质。若每张可行良基图任意接入可生成活动仍可行，称可任意单步延拓。若每张仅用可生成活动的良基图皆可行，称全接线可行。单步延拓无条件排除重选失败，有限端口下 `no_robustChange_iff_allExtensions` 证得二者等价。给定可行良基图 $D$、$a \in \operatorname{En}(R)$ 与接线 $s$，将 $D$ 的运行映入 $\mathcal{C}$ 得 $f$ 并取使 $a$ 成功的目录接线 $c$，由无重选失败知 $f \circ s$ 在 $\mathcal{C}$ 可行，沿 $f$ 拉回即得 $D^+(a, s)$ 可行。

`closedValues_iff_allWirings` 无条件证得封闭值集存在等价于全接线可行。取单点律 $E_R$ 在可生成活动上恒容许单点输出，则 $E_R$ 可行充要于全图活动皆可生成。由前向模拟 `simulation_iff`，可行性传递等价于局部模拟 $B$，单点像与 $\operatorname{Reach}(R)$ 之交即封闭可达值集 $X$，反之亦然。[有限图上的逐步构造](FiniteWiring.lean)由单步延拓逐点拼出有限图，[值集封闭](ValueClosure.lean)再在有限端口与有限输出下借 `feasible_iff_finite_restrictions` 跨向无穷图。有限端口与有限输出沿良基归纳给出每节点的固定有限候选表，有限端口又使每条规则只看有限节点且任意有限批节点与规则皆落入某有限闭合子图，经[局部拼合的紧致条件](COMPACTNESS.zh.md#compact)拼出整图运行，闭合 `closedValues_iff_no_robustChange`。此外，[封闭值集的边界](ClosureBoundary.lean)指出无局部缺口时 $\operatorname{Reach}(R)$ 本身封闭，确定律下树归纳得 `closedValues_iff_no_localGap`。

<a id="sharing"></a>
## 独立形成与共同实现在哪里分开

确定律与有限端口下，重选失败与树级不兼容重合，后者指某可生成活动在一组各自可行的树上无法合成可行树。一旦局部律允许非确定输出，共享图中被多处读取的同一节点在单次运行里仍只取同一值，整图共同实现的失败便可能与独立树上的形成失败分开。

[共用来源的限制](JointFailure.lean)将共同失败定义为存在各节点展开树皆可行但整图无共同运行的良基图，限节点集有限覆盖时称有限共同失败。无条件有 `closedValues_iff_no_failures`

$$
\mathrm{ClosedValues}(R) \iff \neg \mathrm{Incompatible}(R) \land \neg \mathrm{JointFailure}(R).
$$

正向由封闭集 $X$ 沿树归纳排除树级不兼容，由全接线可行排除共同失败。反向由树级相容得自由重组，良基归纳知每张仅用可生成活动之图的展开树皆可行，再由无共同失败得整图可行与封闭值集。在有限端口与有限输出下，`feasible_iff_finite_restrictions` 把共同失败缩至有限闭合子图，合并前节得 `robustChange_iff_failures`

$$
\mathrm{RobustChange}(R) \iff \mathrm{Incompatible}(R) \lor \mathrm{FiniteJointFailure}(R).
$$

这里的或不要求两种失败互斥。

为证非确定律可能出现此冲突，`exists_compatible_robustChange` 借[两处输入的冲突](PortConflict.lean)的 `exists_prior_conflict` 给出构造。只要签名有良基树且有两个不同活动端口位置 $\sigma \neq \tau$（可分属不同活动，无需有限端口），在布尔值域取输出任选、仅要求 $\sigma$ 读 $\mathrm{false}$ 且 $\tau$ 读 $\mathrm{true}$ 的有限输出律。树归纳知全部树皆可产出两值，故树级相容。取零输入活动置 $p$，令 $n$ 的 $\tau$ 读 $p$、目标的 $\sigma$ 读 $n$，$n$ 的其余口共接零输入节点 $q$，目标的其余口共接另一零输入节点 $r$。原接线取 $p = \mathrm{true}$、$n = \mathrm{false}$ 开启。在 $n$ 之前 $p$ 可取 $\mathrm{false}$，发生前可改接成立。保留 $n$ 时 $\tau$ 迫使 $p = \mathrm{true}$ 而改接后 $\sigma$ 迫使 $p = \mathrm{false}$，冲突令改接不可行。各点展开仍可行，这张有限图也就给出了 `FiniteJointFailure` 的见证。此构造同时实现固定开启上的前后分离，仅否证无条件蕴含，不断言所有非确定律皆如此。

<a id="limit"></a>
## 普遍成立的精确边界

固定签名 $P$ 并跨同宇宙一切 $(V, R)$ 追问普遍蕴含。若签名上没有良基树，既无可行起点也无可用的良基过去图。此时没有换源见证，空集已满足封闭条件。下述端口限制都只在有良基树时提出。

[普遍边界](ChangeBoundary.lean)的 `universal_reselection_iff` 证得，跨一切律皆有锁定失败推重选失败充要于有树时无活动带输入口。若有叶 $b$ 与带口活动 $a_0$，布尔律令全部输入口读 $\mathrm{false}$ 而输出任意，叶出两值得锁定失败，全图恒赋 $\mathrm{false}$ 永远合法而排除重选失败。`universal_fixedChange_iff` 与 `universal_robustChange_iff` 证得，跨一切律的局部缺口推锁定失败与跨确定律的局部缺口推重选失败，普遍成立皆充要于有树时端口有限。若某 $a$ 有无穷口，自然数上的确定高度律 `Height.law`（输出严格大于全体输入的最小自然数，无界则无输出）在高度无界有限塔上失败而有局部缺口，但若原输入有严格上界 $n$，单值换值为 $w$ 后 $n + w + 1$ 仍是一个严格上界，故仍有输出，排除单值缺口与锁定失败。

封闭值集边界见[封闭值集的边界](ClosureBoundary.lean)。`universal_closure_finiteOutputs_iff` 证得跨有限输出律皆有无重选失败推封闭值集充要于有树时端口有限，必要性复用确定且有限输出的 `Height.law`。撤去有限输出时，`universal_closure_iff` 证得跨一切律皆有该蕴含充要于有树时无活动带输入口。若有叶 $b$ 与带口 $a_0$，自然数上的 `strictBelow` 令带口活动输出严格小于每口输入的任意自然数、叶输出任意自然数。任一可行图 $U$ 的运行加 $1$ 仍合法，新活动出 $0$ 即成，故可任意单步延拓而无重选失败。但任何封闭集 $X$ 因叶启用必非空，且 $a_0$ 亦启用（叶出 $1$ 可生 $0$），把最小元 $m \in X$ 喂入 $a_0$ 迫使 $X$ 含小于 $m$ 之数，与自然数良基性矛盾。这些反例只否证普遍蕴含，不排除个别律自身有封闭值集。

<a id="finite"></a>
## 何时只需有限旧图作证

要在有限覆盖的良基旧图上见证单步失效，[有限见证](FiniteOpening.lean)给出两组充分条件。有限端口下，`fixedChange_iff_finite_opening` 借含 $n, p$ 与诸 $s(i)$ 的有限闭合子图把锁定失败限到有限图。有限端口与有限输出下，`robustChange_iff_finite_opening` 将重选失败化为存在有限覆盖良基开启使改接延拓不可行，正向由 `feasible_iff_finite_restrictions` 取不可行的有限闭合子图，并入 $n, p$ 与诸 $s(i)$ 的有限闭合前驱锥即可。

[从空历史走来](FinitePrior.lean)再把有限旧图化为空集有限步可达。要求在原接线图 $U^+(a, s)$ 中从空切口经有限步走到前切口 $A$，接着走一步 $A \to B$ 添入 $n$ 并因 $\star$ 可在 $B$ 开始而能到 $U^+(a, s)$ 的完整切口。`reachableOpening_iff` 证得，对良基 $U$ 这充要于 $U$ 有限覆盖且满足单步开启，接回[有限可达切口](OPENINGS.zh.md#identity)。因副本保持有限覆盖，`finiteRobustChange_iff_reachable_prior` 无条件将有限旧图上的改接失效等价于存在该空集可达开启且发生前改接失败的见证，在有限端口与有限输出下即与重选失败闭合。

改线图保留 $n$ 仍不可行只排除其全图切口，不能说改接目标在任意较小的过去都不能开始。跨见证等价经副本转换，不保证原节点 $n$ 或全部备选 $p$ 失败。两组有限性仅充分，不宣称必要，也不给出单份日志可辨认性或统一规模上界。若跨全部局部律追问有限见证、固定开启改接稳定与树级归约的普遍成立条件，对应的精确签名保证见[有限见证的精确边界](FINITE-WITNESS.zh.md#start)，该边界刻画的是签名级跨律保证，并不意味着固定某条局部律时也必须假定有限输出。
