<a id="start"></a>
# 事后足够的记录，能否只靠输入记录递推？

固定局部生成律 $R$ 时，一段过去在一切良基下游图上能否继续，已由[历史记录](FIXED-GRAPH.zh.md#record)中的最粗行完全决定。不借预先指定一步如何归类，这份事后足够的记录能否仅凭直接输入的记录逐步更新，又何时能落在有限状态里？下文先在固定 $R$ 下刻画最粗记录的下闭包、单一共享来源的更新与拼接，以及多口独立组合的显式更新与一般折叠判据。

跨同宇宙一切局部律时，最粗行可递推、显式更新精确，以及[统一有限检验](COMPACTNESS.zh.md#uniform)蕴涵有限状态递推，各自充要于有树时每项活动端口有限。反方向依赖无穷端口下的局部数值高度律，它把[首次备齐层](DEPTH.zh.md#first)化为可形成边界，使全部可形成历史落入同一替代行、失败历史另成一行，却排除任何有限状态的局部递推成败记录。

固定活动种类 $S$、输入位置 $P_a$、产物空间 $V$ 与局部关系 $R_a$。记 $v \preccurlyeq w$ 表示一切以 $v$ 钉值可行的良基开放图改用 $w$ 后仍可行，可由[替换](REPLACEMENT.zh.md#test)中的通用证据图 $K_v$ 刻画。推出这一步用的是存在运行，换源后下游节点可按 $R$ 重选取值。对产物集 $X \subseteq V$，定义下闭包记录

$$
C(X) = \{v \in V \mid \exists w \in X,\ v \preccurlyeq w\}.
$$

[供给更新](SupplyUpdate.lean)的 `transferOn_iff_lower` 证得，对产物集族 $X_x$，在一切良基开放图上由 $y$ 替代 $x$（`TransferOn`）充要于 $C(X_x) \subseteq C(X_y)$。于是 $C(X_x) = C(X_y)$ 充要于两者双向互换，按[局部递推](Incremental.lean)的 `row_eq_iff` 恰等价于同一替代行。最粗仅限区别能力，不要求码空间唯一。全部形成树包含不可形成树，其空产物集同样有记录 $C(\emptyset) = \emptyset$，彼此互换且可被任意历史替代。

<a id="shared"></a>
## 共享单一来源的更新与拼接

单一外部供给的同一次产出，可同时接入良基开放图 $D$ 的任意多个开放口，允许分叉与重汇。即便图内没有节点读取开放口，拼接仍保留上游，整体可行仍须上游给出产物。在[中间层传递](After.lean)中，记 $\operatorname{after}_{D, R}(X)$ 为源值取自 $X$ 时 $D$ 的全部可能根输出。把下游开放图 $E$ 提升为 $E^{\uparrow}$ 再与 $D$ 拼接为 $D \bowtie E^{\uparrow}$，从 $\operatorname{after}_{D, R}(X)$ 续 $E$ 等价于从 $X$ 续拼接图（`mayUse_after_iff`），故任意良基 $D$ 无条件保持 `TransferOn`（`transferOn_after`），不要求确定性、全域性或有限端口。

[共享步进](SharedStep.lean)定义单源共享的记录更新

$$
\operatorname{sharedStep}_{D, R}(A) = C\bigl(\operatorname{after}_{D, R}(A)\bigr).
$$

对任意良基 $D$ 与产物集 $X$，`sharedStep_exact` 证得 $\operatorname{sharedStep}_{D, R}(C(X)) = C(\operatorname{after}_{D, R}(X))$。因为 $C(X)$ 本身按 $\preccurlyeq$ 可被 $X$ 覆盖，`transferOn_after` 将左端压入右端，反向由 $\preccurlyeq$ 自反性即得。拼接两层时，`after_splice` 先无条件给出值集复合等式，接上 `sharedStep_exact` 即得拼接律 `sharedStep_splice`

$$
\operatorname{sharedStep}_{D \bowtie E^{\uparrow}, R}(A) = \operatorname{sharedStep}_{E, R}\bigl(\operatorname{sharedStep}_{D, R}(A)\bigr).
$$

`sharedStep_splice` 仅要求下游 $E$ 良基，且拼接下游全体节点须同时可行。若要从既有真实输入记录 $C(X)$ 出发直接由 $\operatorname{sharedStep}_{D, R}$ 精确求得 $D$ 的输出记录，则还须保证 $D$ 良基（`sharedStep_exact`）。在单点开放图 `openUnit` 上，该步进归结为下闭包本身（`sharedStep_openUnit`）。

将 $D$ 特化为单孔框架 $e$ 的无共享展开图，得[中间层传递](After.lean)的 `transferOn_put`，旁枝 $e.\mathrm{rest}\, i$（$i \neq e.\mathrm{port}$）不必锁定原值，可在各次运行中重选各自产物。沿覆盖全部差异位置的有限端口表逐个替代，[局部递推](Incremental.lean)的 `transferOn_node_of_diff_list` 由此导出有限差异口的同时替换。当有树推出每项活动端口有限时，任意局部律随之满足各位置单向替换保组合替换（`preservesInputs_of_ports`）。

<a id="update"></a>
## 独立输入的显式递推与折叠判据

在组合节点 $(a, f)$ 处，各端口 $i \in P_a$ 独立取得各自历史产出的值，即使每个 $P_a$ 有限，也不要求不同活动共有统一上界。[供给更新](SupplyUpdate.lean)给出仅以活动 $a$ 与端口记录族 $A = (A_i)_{i \in P_a}$ 为参数的显式步进

$$
\operatorname{supplyStep}_{R, a}(A) = \bigcup\bigl\{\, C(\operatorname{Im}_a(B)) \mid \forall i \in P_a,\ B_i \in \mathcal O_R \land C(B_i) \subseteq A_i \,\bigr\}
$$

其中 $\mathcal O_R$ 是[供给](README.zh.md#state)中由 $R$ 正向生成的产物集族 `Offer`。公式对属于 $\mathcal O_R$ 且下闭包落入 $A_i$ 的产物集族 $B$ 量化，因而不假定记录 $A_i$ 里的每个元素都能直接产出。参数虽只取活动与端口记录，但在固定 $R$ 的模型层面，这一规则本身仍依赖全体生成的 `Offer` 以及刻画下闭包 $C$ 的 `Relabels`（遍历全体良基下游图，也等价于[局部前向模拟](JOINT-VALUES.zh.md#local)），它只给出声明式步进刻画，不作有限性或可执行性主张。

该规则按端口包含单调（`supplyStep_mono`），且对任意端口与局部律，自底向上折叠永不漏掉真实记录，总有 $C(\operatorname{Builds}_R(t)) \subseteq \operatorname{foldTree}(\operatorname{supplyStep}_R)(t)$（`supplyStep_sound`、`lower_sub_fold_supply`）。在所有定义于 $V \to \mathrm{Prop}$ 上、按端口包含单调且逐点盖住一切真实输入记录元组的单步规则中，它还是最小上界，任何满足这两条的规则在单步与折叠上都逐点包含 $\operatorname{supplyStep}_R$ 及对应折叠（`supplyStep_least`、`fold_supply_least`）。

折叠何时恰等于 $C(\operatorname{Builds}_R(t))$？定理 `fold_supply_iff` 证得，这充要于 $R$ 满足 `PreservesInputs`，即各端口 $f_i$ 单向可替换为 $g_i$ 时，组合节点 $(a, f)$ 单向可替换为 $(a, g)$。正向用单步单调性把子折叠包含传给节点，反向沿树归纳，由 `PreservesInputs` 将每个满足 $C(B_i) \subseteq C(\operatorname{Builds}_R(f_i))$ 的真实候选族拉回真实下闭包。

这须与一般记录的等码递推条件分开。[逐层折叠](Fold.lean)的 `updates_iff` 证明，记录 $q : \mathrm{Tree}\, P \to Q$ 仅凭输入记录即可逐步更新（`Updates q`），充要于各端口同码 $q(f_i) = q(g_i)$ 推出 $q(a, f) = q(a, g)$。施于最粗行时，它只要求各端口同码互换保合成同码，与要求保单向预序的 `PreservesInputs` 层次不同，双向施用后者由[局部递推](Incremental.lean)的 `rows_update` 推出最粗行可递推。反向构造在可达码组上唯一确定转移，在不可达码组上借经典选择补全且不要求 $Q$ 非空，不作可计算性主张。

<a id="finite"></a>
## 跨局部律的签名边界与有限状态

先看固定局部律 $R$。称 $R$ 有有限状态递推（`FiniteMemory R`），指经典意义下存在有限表覆盖的状态集 $Q$ 与局部转移，使独立树按其自底向上折叠同码时在一切良基开放图上互可替换（等号对称，不可形成树亦在内）。这一定义限于独立树折叠，单源共享图串联由前文的 `sharedStep` 刻画，多源共享不在本组定理之内。由[历史保留](Retention.lean)的 `represented_iff_covered_rows`，最粗行只取有限多个值，充要于存在一张有限表，每个互换类在其中都有代表（`Represented`）。[局部递推](Incremental.lean)的 `represented_of_finiteMemory` 表明任何有限状态折叠都能解码出最粗行并迫使 `Represented`。只要最粗行可局部递推，`finiteMemory_iff` 给出 `FiniteMemory R` 等价于 `Represented`（树空亦真）。单看由统一有限检验推向有限状态递推的方向，`finiteMemory_of_uniform` 只需有树时每项活动端口有限即可推出 `FiniteMemory R`，不要求逐组输入有限输出。在满足 `FinitePorts P` 与 `FiniteOutputs R` 时，接上[统一有限检验](COMPACTNESS.zh.md#uniform)的 `uniformTests_trees_iff`，`finiteMemory_iff_uniform` 证得 `FiniteMemory R` 充要于 `UniformTests R (Builds R)`。

再跨同宇宙一切局部律 $R$ 刻画签名 $P$。[局部递推](Incremental.lean)的三条充要定理证明，每条律的最粗行皆可递推更新（`universal_rows_iff`）、每条律的显式更新 $\operatorname{supplyStep}_R$ 折叠总是精确（`universal_supply_iff`），以及每条律无须逐组有限输出皆有统一有限检验蕴涵有限状态递推（`universal_finiteMemory_iff`），三者各自充要于同一条件，树空间为空时空真，有树时每一活动的输入位置皆有限。此处只谈结构上的局部折叠存在，无可计算性或指定读者主张。

<a id="height"></a>
## 无穷输入下的高度律与反证

当树空间为空时，上节跨律条件均空真。当存在历史树且某活动 $a \in S$ 的端口 $P_a$ 无有限表覆盖时，可从一般条件看出界限。[端口边界](PortBoundary.lean)的 `exists_leaf` 沿良基性由有树给出零输入活动，再由[高度律](Height.lean)的 `leaf_bounded` 得到第 $0$ 层的有界叶树 $t_0$。`Height.law` 在自然数域上定义纯局部律，输入值族 $g : P_a \to \mathbb{N}$ 产出 $w \in \mathbb{N}$ 充要于 $w$ 是严格高于一切 $g(i)$ 的最小自然数

$$
\bigl(\forall i \in P_a,\ g(i) < w\bigr) \land \forall n \in \mathbb{N},\ \bigl(\forall i \in P_a,\ g(i) < n\bigr) \implies w \le n.
$$

空端口产 $0$，无界输入无产出，最小上界唯一故律确定（`determinate`）。沿树归纳证得 `atMost_iff`，树落入[首次备齐层](DEPTH.zh.md#first)第 $n$ 层充要于该数值律产出不大于 $n$ 的值。于是可形成恰等价于高度一致有界 `Bounded`（`possible_iff`），节点 $(a, f)$ 有界充要于全部子树共享同一有限层界（`node_bounded_iff`）。层数只记组合高度，不涉物理时间。

由[高度律](Height.lean)的 `graft_le`，若把某树 $t$ 接入开放树 $s$ 各开放口所得的 `graft t s` 以 $n$ 为高度上界，改代为高度不超过 $m$ 的 $u$ 后，`graft u s` 以 $m + n$ 为高度上界，不假定有限端口。按确定律逐节点展开，任意可形成者都能在全部良基共享图上替代任意历史，所有可形成历史同答并落入同一行（`transfer_of_bounded`、`row_eq_of_bounded`）。在[高度界限](HeightBound.lean)中，`transfer_iff` 与 `uniformTests` 随之给出单向替代退化为成败蕴涵，单张单点开放图 `openUnit` 已可统一判定全体树对。

然而任何可局部递推且同码必同成败的记录 $q$，都不能合并任意两个不同重复深度 $t_m = \operatorname{tower}(a, m, t_0)$ 与 $t_n = \operatorname{tower}(a, n, t_0)$（$m < n$）。令 $d = n - m \ge 1$。若 $q(t_m) = q(t_n)$，在全部端口同置该树并逐次套用 $a$，由 `Updates q` 平移得 $q(t_{m+k}) = q(t_{n+k})$，从而得到无界同码族 $g(k) = m + kd \ge k$ 满足 $q(t_{g(k)}) = q(t_m)$。借经典选择从无限端口 $P_a$ 抽出无界编号 $f : P_a \to \mathbb{N}$（[无限索引](InfiniteIndex.lean)的 `unbounded_index`），把端口 $i$ 填为 $t_{g(f(i))}$ 的组合节点与全端口同填 $t_m$ 的 $t_{m+1}$ 对比。两节点各端口逐位同码，按 `Updates q` 必同码并同成败，但 $t_{m+1}$ 有界而前者各支高度至少为 $f(i)$ 无有限上界，成败相反，矛盾。于是 `tower_injective` 证得 $q$ 区分一切有限深度，`no_finite_update` 排除有限表覆盖可形成历史的码集，`rows_not_updatable` 由最粗行合并 $t_0$ 与 $t_1$ 直接否定其可局部递推。这一反证在无限自然数域上进行且用到经典选择，只作否证普遍性，量词绝不外推至无穷端口下的每条具体规律，也不将单条固定律下的三条性质混为一谈。
