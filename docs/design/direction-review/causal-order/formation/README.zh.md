<a id="start"></a>
# 换掉一个结果，后来还能不能形成？

在还没有谁来提问、也没有预先指定读数的时候，两个过去的差别，怎样才会影响后来？

先选一个可以追到底的后果。保持其余条件相同，换掉一项已经形成的输入，原来能形成的后续还有没有可能形成？这里连同一输入可能产生的不同结果也一并计入。一次尝试失败，不能说明所有选择都失败。

本文先考虑每次使用都可独立取值的情形。[同一次产出被多处共用](REPLACEMENT.zh.md#start)时，各处须取同一个值，换源的条件会随之改变。

固定一张有根且读到共同来源的良基下游图，即便每棵树都能形成，单孔回答也可能无法判定整图，旁支共享同样重要，见[固定图](FIXED-GRAPH.zh.md#root)。若全图无共享且恰有一处开口，单孔回答跨一切局部关系普遍够用，见[有根判据](RootedFit.lean)的 `fixed_rooted_iff`。否则在允许改选局部关系的前提下，哪怕每棵树都可形成，也可将任意指定的历史集合恰好变成可用来源，见[所有可行集合](FIXED-GRAPH.zh.md#sets)与[历史使用](HistoryUse.lean)的 `rooted_use_sets`。进一步追问固定一条律或固定一张图时哪些历史差异必须保留，见[历史记录](FIXED-GRAPH.zh.md#record)。

一个位置换过以后，怎样确定差别第一次在哪里起作用？沿组合树，可以找[最早备齐的那一层](DEPTH.zh.md#first)。沿依赖图，可找[再缩小便分不出的那一组前提与结果](FIRST-LOSS.zh.md#first)。当替代来源能给出值时，这个极小集合[有至少两个末端](FIRST-LOSS.zh.md#joint)，恰好等价于其中任一节点连同全部前提都能单独实现。各处允许重选来源，整组却没有共同实现。

下文先从局部关系推出可分性，再看[图上的分离何时有有限见证](COMPACTNESS.zh.md#compact)。

给定活动种类 $S$、输入位置 $P_a$、产物空间 $V$ 与局部关系 $R_a(\mathbf v, w)$，允许输入 $\mathbf v \in V^{P_a}$ 不产结果或产多种 $w \in V$。一段过去写作节点形如 $(a, f)$ 的[良基组合树](Assembly.lean) $t$，空 $P_a$ 允许零输入形成。此处仍借用良基性、零输入边界、独立旁枝与这一判准。记 $\operatorname{Builds}_R(t)$ 为 $t$ 自底向上产出的值集，非空称可形成，记作 $L(t)$，天然向子树封闭。

由 $R$ 正向生成[产物集族](Offers.lean) $\mathcal O_R$。对活动 $a$ 与输入集合族 $B = (B_i)_{i \in P_a}$，令 $\operatorname{Im}_a(B) = \{w \in V \mid \exists \mathbf v,\, R_a(\mathbf v, w) \land \forall i \in P_a,\, v_i \in B_i\}$。取满足下述封闭条件的最小族。每当各 $B_i$ 都属于该族，且 $\operatorname{Im}_a(B)$ 非空，就把这个像集纳入其中。零输入时无需先有任何成员。这样得到的 $\mathcal O_R$ 恰为全体可形成树的 $\operatorname{Builds}_R(t)$。

把一次组合的某个位置留空，其余各位置填上固定的历史，便得到一个单孔框架。有限串单孔框架套在 $x$ 上记作 $c[x]$，对一切 $c$ 均有 $L(c[x]) \iff L(c[y])$ 称[单处替换同答](Substitution.lean)，记作 $x \equiv_L y$。定理 `incompatible_iff_distinction_of_finitePorts` 表明，当每个 $P_a$ 有限时，存在可形成的 $x, y$ 使 $x \not\equiv_L y$，当且仅当某活动 $a$ 有输入集合组成的两组 $B, C$，每个 $B_i, C_i$ 都属于 $\mathcal O_R$，满足

$$
\operatorname{Im}_a(B) \neq \emptyset \quad \text{且} \quad \operatorname{Im}_a(C) = \emptyset.
$$

从两组输入取到对应的历史族 $f,g$。把 $f_i$ 逐个换成 $g_i$，总有一步从能形成变为不能形成。在那一步，只有一个位置变了。其余位置给出能分开这两段历史的共同背景，见[首次分离](FirstUse.lean)。反过来，沿任何能分开两段可形成历史的路径向外追踪。两边一旦都失败，此后便无法分开，所以必有一步，在两边输入都能形成时首次出现一成一败。局部律确定时，每个 $B_i \in \mathcal O_R$ 为单点，不兼容退回可达单值局部空缺。成败只看有无可能输出，不声称任意改变都能分辨。

第一次能起作用的区别还带有来路。把零输入形成的历史放在第 $0$ 层，输入最迟在第 $n$ 层备齐的可形成历史放入第 $n+1$ 层，各层累积。按[首次分化与溯源](DEPTH.zh.md#first)中的 [`incompatible_iff_firstImpact`](Impact.lean)，有限输入下，有上述不兼容就有唯一最早的输入备齐层 $d$。当 $d=0$，两个初始来源就能分开。当 $d>0$，可以选到一个刚在第 $d$ 层形成的输入和一个固定背景，在此位置换入任何更早形成的历史都会翻转下一次组合的成败，其余位置也可能需要新材料。

此时，[沿真实依赖链回溯到第零层](DEPTH.zh.md#path)的 `sharp_cut_diagrams_of_firstSplit` 给出该输入回溯到第 $0$ 层的一条完整依赖分支（长为 $d$ 的主链，旁枝仍可分叉）。对每一级 $1 \le k \le d$，该分支去掉前 $k$ 步的后缀自动保持第 $k$ 层内一切历史可形成，再接最后一步才分开该级与一切严格更早历史，在分层旁料下恰需 $d+1-k$ 步，且对这个固定的 $k$ 展开为一张对全体更早历史通用的有限开放检验图（不同 $k$ 可不同）。若只改变可用的旁枝，另见[增添旁料](DEPTH.zh.md#material)。

有一条直接的边界。[全域局部关系](OpenInputs.lean)的 `Diagram.feasible_of_total` 表明，若每个活动在每组值上都能产生某种结果，按依赖良基逐点选值，任何良基图都可行。这一判据完全看不见值上实际差异，更不能由此断定两种变化事事相同。

<a id="state"></a>
## 正向供给、逆向需求与交集判据

从恒真 $\top$ 出发，借 $R$ 与来自 $\mathcal O_R$ 的旁枝向后拉回，生成[逆向需求](Requirements.lean)族 $\mathcal N_R$。对活动 $a$、焦点 $k \in P_a$、旁枝 $B_i \in \mathcal O_R$（$i \neq k$）与需求 $Q \subseteq V$，一步拉回得 $Q'$，满足

$$
Q'(v) \iff \exists \mathbf f \in V^{P_a},\ \exists w \in V,\quad f_k = v \land R_a(\mathbf f, w) \land Q(w) \land \forall i \neq k,\, f_i \in B_i.
$$

沿单孔路径 $c$ 拉回 $\top$ 得剩余需求 $Q_c$，$c[t]$ 可形成当且仅当 $\operatorname{Builds}_R(t)$ 与 $Q_c$ 相交。对任意端口，`equiv_iff_hit` 证得 $t \equiv_L u$ 充要于两者产物集对一切 $Q \in \mathcal N_R$ 相交同真假。单孔路径沿单焦点串起有限步，其余端自由分枝，区别于线性世界线。同一规律下替换来源见[同一条生成律下如何换来源](REPLACEMENT.zh.md#start)，非确定律下多处共享见[固定所有树的成败仍能漏掉什么](SHARING.zh.md#graph)。

<a id="limits"></a>
## 同答何时成为确定局部值？

树级可行集 $L$ 可由某确定律实现，充要于 $L$ 向子树封闭，反向留整树为值，见[组合树](Assembly.lean)。对任意实现 $L$ 的确定律 $R$，同值两树必同答，存在唯一因子映射把 $R$ 的可达值映入商类 $\operatorname{Class}(L)$ 并保可达局部步骤，见[局部实现](Realization.lean)。对向子树封闭的 $L$，`compositional_iff_exists_exact_realization` 证得，各位置可同时替换，即每端 $f_i \equiv_L g_i$ 推得 $(a, f) \equiv_L (a, g)$，充要于存在实现 $L$ 的确定律使可形成树同值当且仅当同答。正向看，合成性足够构造商律。反向看，确定且精确的实现使同答可形成输入产出同值，不可形成时两侧同败，反推合成性。

有限输入足以保证同时替换。[端口边界](PortBoundary.lean)证得，一切向子树封闭族皆可同时替换，充要于树空间非空时端口皆有限，唯一例外是无树。若存在树且某 $a$ 有无穷端口，良基性给出零输入叶 $t_0$，仅许各节点有限处偏离 $t_0$ 的族中，单孔替换使可形成树全同答，而将 $a$ 的输入同时由 $t_0$ 换作 $(a, \text{常 } t_0)$ 即败。此界仅否定无穷端口全称成立，不排除具体规律满足。有限分支对照见[树的 Myhill-Nerode 定理](https://lsv.ens-paris-saclay.fr/~schwoon/enseignement/tata/tata.pdf#page=77)，不声称商类自动有限或该文献覆盖本仓库结果。

<a id="order"></a>
## 回到有效状态的有根无环图

取可形成历史、不设原子问题、只用其余端取自材料池 $A$ 的单孔步骤，接回[历史问题](../history/README.zh.md#states)，见[接续询问](Resumption.lean)。只要 $L$ 向子树封闭，无需有限端口，旧同答与 $A$ 下同答重合，取 $A = L$ 即回 $\equiv_L$。此时良基性使每棵可形成树都能从可形成零输入源经 $L$ 就绪步骤搭出。[形成序](FormationOrder.lean)的 `realizes_dag_self_iff` 证得，有效类存在以 $[o]$ 为根并保一切可问可达后果的有根无环图，充要于 $o$ 可达每个可形成零输入源的类，且彼此可达必同答。此图刻画有效类的单孔可达序，区别于单棵树内连向零输入源的依赖结构。回到事件累积与换序另需[交换与事件](../../CAUSAL-UNFOLDING-2026-12-14.zh.md#start)条件。

对可形成历史，若把后续扩大到一切有限良基图，各开口同取一次的值，只问是否有一种可行，[单孔情形](FIRST-LOSS.zh.md#tree)在有限输入与确定律下已保两边重合。跨一切局部关系，[共享历史](SharedHistory.lean)的 `shared_history_boundary` 证得，存在历史树时，单孔同答与一切有限良基图同答普遍重合，充要于所有活动种类合计至多一个输入位置。结合[有限图分类](REPLACEMENT.zh.md#finite)，单个活动若至少有两个端口，开口直连该活动已有可能两节点分离。若每项至多一个但两种活动各接收输入，分离最少需三个节点（含开放节点），开口并连两项活动即达。上述节点阈值只限跨局部律的存在性。

允许共用来源时，一段过去在各张良基下游图上能否接续，决定了它可以替换谁。若要先选定[有限张有限图](COMPACTNESS.zh.md#uniform)，凭这些答案判定所有历史对的单向替代，[统一检验](UniformTests.lean)的 `uniformTests_iff` 给出合起来充要的两条。双向可换只分出有限类，且每次不能替换都有某张有限图作见证。对每次有限输入、每组输入容许有限个输出的树，后一条自动成立。至于由谁记下这些区别，这个表示定理尚未回答。

还有两问。活动的输入位置与局部关系本身怎样形成？当一个区别已经影响了后续，什么条件使所生的结构能把这个区别保留下来，再用一次？

复核本目录证明可运行[复核脚本](../check.py)。

```sh
python3 -B docs/design/direction-review/causal-order/check.py --formation
```
