<a id="start"></a>
# 共同经历的联合取值，何时可以逐位拆开？

在发生图的一组固定位置 $I$ 上，一次运行给出一个元组 $x \in V^I$，全部可能运行才给出联合集合 $X \subseteq V^I$。若只记各位置 $i \in I$ 各自出现过的边缘取值并拼成乘积，何时能保留全部下游可行性，何时又会放进原本不可行的下游图？核心答案见[遗忘关联的精确边界](#forget)。只要 $I$ 非空或原律在某零输入活动上有成功输出，边缘积与 $X$ 在一切良基下游图上同答，充要于每个重组元组 $z$ 都能被某个 $y \in X$ 借同一条局部前向模拟 $B$ 逐位覆盖，否则必有具体良基图见证分歧。该判据无需生成律相干，不承诺可计算。集合 $X$ 如何由发生图前推，见[从发生图得到这组输入](FRONTIER.zh.md#start)。

全文固定同一宇宙中的活动集 $S$、端口族 $P_a$、值域 $V$ 与局部关系 $R_a \subseteq V^{P_a} \times V$。图 `Diagram` 带指定节点 `root`，要求直接前驱良基，允许共享、重汇、未汇合支路与断开分量，不假定确定性、非空或有限。一切下游判定均以存在覆盖全图的一整次运行为准，未汇合节点及不可由 `root` 到达的侧支同样须满足局部律，侧支无解即挡住整图，不仅限于输出节点的祖先。开放常值源允许注入任意取值，包括原律未必能生成的值。

<a id="local"></a>
## 局部前向模拟与同时替换

对同签名 $P$ 上值域可不同的局部律 $R$（值域 $V$）与 $T$（值域 $W$），[目录图](Catalogue.lean)定义局部条件 `Simulates R T B`。关系 $B \subseteq V \times W$ 满足该条件，指对一切 $a \in S$、逐口满足 $\forall i \in P_a,\ B(f_i, g_i)$ 的 $f \in V^{P_a}$ 与 $g \in W^{P_a}$ 以及 $v \in V$，只要 $R_a(f, v)$ 成立，就存在 $w \in W$ 使 $T_a(g, w)$ 且 $B(v, w)$。关系 $B$ 可部分定义且多值，涵盖零输入活动，此时输入前提空真，每个零输入原输出 $v$ 须配对某零输入输出 $w$。

定理 `simulation_iff` 证得，存在满足 `Simulates R T B` 的关系 $B$，充要于一切同宇宙良基图凡在 $R$ 下可行皆在 $T$ 下可行。有模拟时，`Simulates.lift_run` 沿前驱良基递归，由 $R$ 运行 $f$ 借经典选择在每节点 $n$ 定下单个 $g(n)$ 使 $T$ 步合法且 $B(f(n), g(n))$，多处读取共用同一值。为从所有图的可行性转移求模拟，按 $R$ 有无良基生成证明分情形。若有证明，任取证明 $o$ 作占位 `root`，将全体证明汇入目录图 `catalogue`（依 `catalogue_wf` 与 `catalogue_feasible` 良基且可行），假设得其上 $T$ 运行 $F$。令 $B(v, w)$ 表示存在 $v$ 的 $R$ 证明 $c$ 使 $F(v, c) = w$。同一值 $v$ 的不同证明在目录图中是不同节点，$F$ 可赋不同值，故同一 $v$ 可配对多个 $w$。遇 $R_a(f, v)$ 且各口满足 $B(f_i, g_i)$ 时，借经典选择为每口取证明 $c_i$ 使 $F(f_i, c_i) = g_i$，拼出 $v$ 的新证明 $c$，目录图在 $c$ 处的合法性即给 $T_a(g, F(v, c))$ 与 $B(v, F(v, c))$。若 $R$ 无良基证明，使 $R_a(f, v)$ 成立的活动必有非空 $P_a$（否则零输入步即可造证明），空关系 $B = \emptyset$ 前提永假，空真满足模拟。

为固定位置 $I$，[联合模拟](JointSimulation.lean)并入 $I$ 索引的零端口命名源得 `NamedPorts P I`，以 `pins R x` 将各源 $i$ 钉定为唯一输出 $x_i$，原活动仍按 $R$。记 `KeepsInputs R T x y` 为一切同宇宙良基 `NamedPorts P I` 图凡在 `pins R x` 下可行皆在 `pins T y` 下可行。施以 `simulation_iff` 即得 `keepsInputs_iff`

$$
\mathrm{KeepsInputs}\ R\ T\ x\ y \iff \exists B,\ \mathrm{Simulates}\ R\ T\ B \land \forall i \in I,\ B(x_i, y_i).
$$

各位置同在一次运行中生效，须共享同一 $B$。取单位置与 $T = R$ 即得单值可替代 `Relabels R`（记 $v \preccurlyeq w$）的刻画 `relabels_iff_simulates`，即存在 `Simulates R R B` 使 $B(v, w)$。

<a id="tuple"></a>
## 联合供给、可探边界与组合前传

对联合供给 $X \subseteq V^I$，[联合供给](JointSupply.lean)记 `MayFeed R X D` 为存在 $x \in X$ 使良基图 $D$ 在 `pins R x` 下可行。定义 $X$ 在 `KeepsInputs R R` 下的下闭包 `jointLower R X`，由 `jointLower_iff` 写作

$$
\operatorname{jointLower}_R(X)(x) \iff \exists y \in X,\ \exists B,\ \mathrm{Simulates}\ R\ R\ B \land \forall i \in I,\ B(x_i, y_i).
$$

此处先选定单个 $y \in X$ 与单条 $B$，再同时覆盖全部位置。

按图检验时，每张良基图表面上可另选不同 $y \in Y$。若每个可由 $X$ 供给的良基图均可由 $Y$ 供给，何时能把逐图选择收束为单个 $y \in Y$？关键在于对每个 $x \in V^I$ 能否造出 `pins R x` 的目录图，而它只需一条零输入证明充当 `root`。条件 `CanProbe R I` 指 $I$ 非空，或原律 $R$ 在某个零输入活动上至少有一种成功输出。两者之一成立时，对任意 $x \in X$ 可用命名位置 $i_0 \in I$ 或该零输入原活动造出 `pins R x` 的证明 $o$（`originCert`），取目录图 $\mathrm{catalogue}\ o$。该图良基且可由 $X$ 供给，按条件亦可由 $Y$ 供给，即存在单个 $y \in Y$ 使它在 `pins R y` 下可行。由 `catalogue_iff` 立得 `KeepsInputs R R x y`，由此导出 `mayFeed_imp_iff`、`mayFeed_iff_subset` 与 `jointLower_eq_iff`，两供给在一切良基下游图上同答充要于拥有相同 `jointLower R` 记录。

定理 `canProbe_iff_exact` 证明，`CanProbe R I` 恰是上述等价对一切 $X, Y \subseteq V^I$ 成立的充要前提。两者皆不满足时，$I$ 为空且 $R$ 无零输入成功输出。因 `Diagram` 有 `root` 排除空图，任何良基图必有前驱极小节点，既无命名源又无零输入可行活动，无良基图在任何 `pins R x` 下可行。全体下游图空真同答，分不清空集 $\emptyset$ 与只含空元组的集合，尽管二者记录不同。

对良基图 $D$ 与采样映射 $\mathrm{out} : J \to N$，`D.route out R X` 收集存在 $x \in X$ 与覆盖整图的 `pins R x` 运行 $f$ 使 $z_j = f(\mathrm{out}\, j)$ 的元组 $z \in V^J$。未汇合节点及 `out` 祖先之外的侧支同样须合法，并允许 $\mathrm{out}$ 重复采样。当 `KeepsInputs R R x y` 成立，见证它的同一条 $B$ 经 `Simulates.lift_run` 将 $f$ 抬升为 `pins R y` 运行 $g$ 并逐点保持 $B(f_n, g_n)$，在各采样口保持 $B(f(\mathrm{out}\, j), g(\mathrm{out}\, j))$，得 `Diagram.route_keeps`。继而 `Diagram.route_exact` 证得

$$
\operatorname{jointLower}_R\bigl(D.\mathrm{route}\ \mathrm{out}\ R\ (\operatorname{jointLower}_R(X))\bigr) = \operatorname{jointLower}_R(D.\mathrm{route}\ \mathrm{out}\ R\ X).
$$

该等式无需 `CanProbe R I` 或 `CanProbe R J`，但输出端不满足 `CanProbe R J` 时，输出记录仍区分空集与空元组单点集，按 `canProbe_iff_exact` 未必最粗。

<a id="product"></a>
## 独立乘积、相干律与端口边界

多输入须区分三类情形，即已钉定值的 `pins R x`、各支路可重选产物的独立历史，以及受共同运行约束的联合供给。相干性 `Coherent R` 只谈已定值，要求逐位 $x_i \preccurlyeq y_i$ 总推出 `KeepsInputs R R x y`。定理 `coherent_iff` 证得它充要于 `Simulates R R (Relabels R)`，正向以全体 $u \preccurlyeq w$ 有序对作索引集即得涵盖 `Relabels R` 的单条模拟。

记 $C(A) = \operatorname{lower}_R(A)$，活动 $a$ 的像记作 $\operatorname{Im}_a(B)$。[联合积与边缘化](JointProduct.lean)给出两则刻画。`coherent_iff_joint_product` 证得 `Coherent R` 充要于任意独立积的联合记录拆成逐位记录之积

$$
\operatorname{jointLower}_R\Bigl(\prod_{i \in I} X_i\Bigr)(x) \iff \forall i \in I,\ C(X_i)(x_i).
$$

`coherent_iff_image` 证得它充要于对任意 $a \in S$ 与 $B_i \subseteq V$ 满足

$$
C\bigl(\operatorname{Im}_a(i \mapsto C(B_i))\bigr) = C(\operatorname{Im}_a(B)).
$$

上式因自反性有 $B_i \subseteq C(B_i)$，右端包含于左端，反向由模拟配合经典选择与传递性即得，两则必要性皆取单点族还原。由此得 `preservesInputs_of_coherent`，相干律对任意端口均满足[供给更新](SupplyUpdate.lean)的 `PreservesInputs R`。因独立历史允许旁枝重选，不相干律亦可满足 `PreservesInputs R`，如有限端口下的任意律。

跨同宇宙一切值域与律，`universal_coherent_iff` 证得全体律相干充要于每项活动至多一口（$\forall a\ (i, j \in P_a),\ i = j$），且无须有树。充分性按空口或单口取单个模拟。必要性对任意 $a$ 与 $i, j \in P_a$，取 $V = P_a$ 与一致律 $R_b(f, v) \iff \forall k \in P_b,\ f(k) = v$，常目标关系 $B(u, y) \iff y = w$ 总为模拟，故一切值对皆有 $v \preccurlyeq w$。若 `Relabels R` 是模拟，将全取 $i$ 的输入（输出 $i$）逐口换为恒等映射 $k \mapsto k$，得输出 $w$ 满足 $\forall k \in P_a,\ k = w$，遂有 $i = w = j$。对照[独立历史递推](UPDATE.zh.md#finite)，每条律的独立历史显式更新皆精确充要于有树时端口有限，已定多口的普遍相干则收紧为至多一口且无须有树。

<a id="forget"></a>
## 遗忘关联的精确边界

回到开篇之问。对联合供给 $X \subseteq V^I$，边缘取值 `marginal X i v` 为 $\exists x \in X,\ x_i = v$，重组积 `recombine X` 为

$$
\operatorname{recombine}(X)(z) \iff \forall i \in I,\ \exists x \in X,\ x_i = z_i.
$$

恒有 $X \subseteq \operatorname{recombine}(X)$，但重组积只汇总各位置分别出现过的取值，不保证共同运行允许每个重组元组。在 `CanProbe R I` 下，定理 `forget_iff` 证得，将 $X$ 换作 $\operatorname{recombine}(X)$ 在一切同宇宙良基图 $D$ 上保持 $\mathrm{MayFeed}\ R\ (\operatorname{recombine}(X))\ D \iff \mathrm{MayFeed}\ R\ X\ D$，充要于

$$
\forall z \in \operatorname{recombine}(X),\ \exists y \in X,\ \exists B,\ \mathrm{Simulates}\ R\ R\ B \land \forall i \in I,\ B(z_i, y_i).
$$

自 $X$ 推向重组积恒成立，另一方向借 `mayFeed_imp_iff` 与 `jointLower_iff` 即化为上式。每个 $z$ 可另选各自的 $y \in X$ 与 $B$，而同一个 $z$ 不能按位置分别选不同的 $y$ 或 $B$。该判据无需 `Coherent R`。律不相干时，若每个重组元组均被某 $y \in X$ 借同一模拟覆盖，边缘化仍无损。律相干时，只要存在重组元组不被单一真实元组覆盖，遗忘关联就会放进原本不可行的下游图。

条件失守时，定理 `forget_loss_witness` 给出具体良基下游图见证分歧。设 $z \in \operatorname{recombine}(X)$ 无任何 $(y, B)$ 同时满足 $y \in X$、`Simulates R R B` 与 $\forall i \in I,\ B(z_i, y_i)$。取 `CanProbe R I` 所给的任一零输入见证（某命名位置 $i_0 \in I$ 或原律 $R$ 的零输入成功活动），在 `pins R z` 下造证明 $o$（`originCert`）并取目录图 $D = \mathrm{catalogue}\ o$。依 `catalogue_wf` 与 `catalogue_feasible`，$D$ 良基且在 `pins R z` 下可行，可由 $\operatorname{recombine}(X)$ 供给。同时 $\neg \mathrm{MayFeed}\ R\ X\ D$，否则某 $y \in X$ 使 $D$ 在 `pins R y` 下可行，经 `catalogue_iff` 与 `keepsInputs_iff` 还原出被排除的 $(y, B)$，矛盾。联合记录等价只说明至少须多记某些跨位关联，不意味着必须照存整个 $X$。
