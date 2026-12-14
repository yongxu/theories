# 同一来源被用两次，展开还保留什么？

承接[区别怎样形成](README.zh.md#start)，同一产物被多处引用时，展开成树会拆作独立副本，在非确定律下漏掉单值一致约束。固定 $R$ 换来源，连同再汇合情形见[换掉共同来源](REPLACEMENT.zh.md#start)。下文先看独立多支共用一值，再换量词，只知全部树的成败 $L$，对合法生成律不作其余规定。

<a id="joint"></a>
## 单一来源分叉时的共同满足

固定载体 $V$ 与局部律 $R$，由[逆向要求](Requirements.lean)得需求族 $\mathcal{N}_R$，定义 $v \le_R w$ 为对一切 $Q \in \mathcal{N}_R$ 有 $Q(v) \to Q(w)$。记 $\operatorname{Joint}(X, \mathcal{F})$ 为某 $v \in X$ 同时满足 $\mathcal{F} \subseteq \mathcal{N}_R$ 中全部要求。[单源分叉](Reuse.lean)的 `joint_imp_iff_supportsAtLeast` 证明

$$
\left[\forall \mathcal{F} \subseteq \mathcal{N}_R,\ \bigl(\operatorname{Joint}(X, \mathcal{F}) \to \operatorname{Joint}(Y, \mathcal{F})\bigr)\right] \iff \left[\forall v \in X,\ \exists w \in Y,\ v \le_R w\right].
$$

右推左沿预序传递即得。左推右取定 $v \in X$ 与 $\mathcal{F}_v = \{Q \in \mathcal{N}_R \mid Q(v)\}$，由 $v$ 见证 $\operatorname{Joint}(X, \mathcal{F}_v)$ 得某 $w \in Y$ 满足 $\mathcal{F}_v$，即 $v \le_R w$。存在树填槽时，它等价于对全体可行上下文族量化。

考虑以下性质。对每个需求族 $\mathcal{F} \subseteq \mathcal{N}_R$，只要各条需求分别都能从 $X$ 取得满足它的值，就能从 $X$ 取同一个值满足全部需求。这里允许空族，因而该性质也要求 $X$ 非空。此性质成立，充要于 $X$ 在 $\le_R$ 下有最大元（不必唯一）。充分性由最大元接管全部需求，必要性取 $\mathcal{F} = \{Q \in \mathcal{N}_R \mid X \cap Q \neq \emptyset\}$ 读出最大元。确定律下可形成树产值唯一，单次使用与分叉互换重合。共用一次结果与复制后各取结果之别可对照[非确定改写中的两种选择时机](https://drops.dagstuhl.de/storage/00lipics/lipics-vol002-fsttcs2008/LIPIcs.FSTTCS.2008.1764/LIPIcs.FSTTCS.2008.1764.pdf#page=2)。

<a id="graph"></a>
## 有根依赖图与树级支持之界

固定向子树封闭的树级支持 $L$，考察[依赖图](Network.lean) $D = (\mathrm{root}, \mathrm{op}, \mathrm{src})$。每节点 $n \in N$ 带构造符 $\mathrm{op}(n)$ 与按端口索引的前提 $\mathrm{src}(n, i)$。直接前提良基即无无限向后链（强于无有限环），等价于存在唯一展开 $t : N \to \mathrm{Tree}\,P$。每节点皆可从根沿前提追到即称有根，无可达节点有两条不同路径即称无共享。不同节点即使构造符相同、展开相同或偶取同值仍彼此独立，节点被共用与值相同不同。

运行 $v : N \to V$ 逐点满足 $R$，被共用节点在各引用端必取同值，且每节点构造其展开树，故 $D$ 可行推出 $L(t(\mathrm{root}))$。反之，[无共享展开](BranchAssignment.lean)证明，有根可展开图只要无共享（前提映射单射，按深度延伸赋值）或 $R$ 确定，$L(t(\mathrm{root}))$ 即反推 $D$ 可行。

跨同宇宙一切实现 $L$ 的关系，[共享边界](SharedOrigin.lean)表明 $D$ 有律可行充要于 $L(t(\mathrm{root}))$，全律可行充要于 $L(t(\mathrm{root}))$ 且无共享。`exists_same_carrier_builds_split_iff` 更证明，由证明选定载体 $\mathrm{Tree}\,P \times \mathrm{Addr}\,P$（非任给载体），存在两条实现 $L$ 且逐树产物全同的关系使 $D$ 一成一败，充要于 $L(t(\mathrm{root}))$ 且 $D$ 真实共享。两条关系为逻辑构造，勿作物理机制解读。宽松律只验组装树属 $L$ 并记该树，地址标签任意，取 $n \mapsto (t(n), [])$ 即得运行。路由律另要求子标签为父标签前置该步构造符与端口。属 $L$ 的树可将任意根标签无冲突下传，两律逐树产物全同。但在路由律运行中，路径 $p$ 处节点必带标签 $p \mathbin{+\!+} a_0$（$a_0$ 为根标签），若 $p \neq q$ 同达一节点，消去 $a_0$ 得 $p = q$ 矛盾。

<a id="forced"></a>
## 固定支持下的强制推论与整族一致

固定向子树封闭的 $L$ 与同类型宇宙编号的有根可展开图族 $(E_i)_{i \in I}$（可空或无限，根展开皆属 $L$）。跨同宇宙一切实现 $L$ 且使各 $E_i$ 可行的关系，有根可展开图 $D$ 被迫可行，[图间推论](Consequence.lean)的 `forall_feasible_given_iff` 给出充要条件

$$
\bigl(L(t(\mathrm{root}_D)) \land D\text{ 无共享}\bigr) \lor \exists i \in I,\ D \to E_i.
$$

此处 $D \to E_i$ 为[连线同态](Wiring.lean)，保存构造符与有名端口，不必单射也不必保根。方向为 $D \to E_i$，因 $E_i$ 的运行 $v$ 沿映射 $f$ 拉回即得 $D$ 的运行 $v \circ f$。可行性只问 $D$ 有无运行，将根映入 $E_i$ 内部节点照样拉回，仅要求保持根值时才须保根。

充分性分别由无共享定理与拉回给出。必要性用[分块组合](Components.lean)在同宇宙无交并载体上构造一条边界律，并置 $L$ 的路由律与各 $E_i$ 的关联律（仅许可与 $E_i$ 连线相合的步骤）。每步锁在单块内，有根图运行无法跨块。各 $E_i$ 有根且根展开属 $L$，其关联律所造树全属 $L$，总树支持恰为 $L$，各 $E_i$ 凭恒等映射可行。被迫可行的 $D$ 必在此律可行，落入路由块得 $L(t(\mathrm{root}_D))$ 与无共享，落入某 $E_i$ 块即得 $D \to E_i$。

对任意同宇宙有根可展开图族 $(E_i)_{i \in I}$（不预假定根展开属 $L$）与指派 $Y : I \to \mathrm{Prop}$，`exists_realizing_family_iff` 证明存在同宇宙实现 $L$ 的关系使各 $E_i$ 可行当且仅当 $Y(i)$，充要于三项同成。凡 $Y(i)$ 为真者根展开属 $L$，凡根展开属 $L$ 且无共享者 $Y(i)$ 为真，且 $E_i \to E_j$ 与 $Y(j)$ 推出 $Y(i)$。逆向将边界律施于 $\{i \in I \mid Y(i)\}$。以关联表读出同态的思路可对照[Chandra–Merlin 同态定理（定理 2.7）](https://pages.cs.wisc.edu/~paris/cs784-s19/lectures/lecture2.pdf#page=2)，该定理限于有限合取查询，不含固定 $L$ 与无限图。

<a id="identity"></a>
## 跨相容律同答时的图等价分类

对任意两张有根可展开图 $D, E$（不限有限或同展开），[等价分类](Identification.lean)的 `feasible_equiv_over_iff` 证明二者在同宇宙一切实现 $L$ 的关系下恒同可行，充要于三类之一。两图根展开均被 $L$ 禁止，均获 $L$ 许可且皆无共享，或均获 $L$ 许可且同构。证明先以记录整树的确定律核对同属 $L$，再以路由律核对同无共享，若皆有共享，双向施用上节推论得 $D \to E$ 与 $E \to D$。

双向同态强至同构，源于良基有根图的[同构刚性](WiringIdentity.lean)。同态保持前提及其传递闭包，有根图中每节点非根即严格早于根。若自同态 $h$ 将根映至严格早于根处，反复迭代便生无限下降链，违背良基性（良基归纳排除任一节点被自同态映至严格早于自身处），故自同态必固定根。根既固定，保端口约束沿路径逐层锁定全图，自同态必为恒等。若 $f : D \to E$ 与 $g : E \to D$ 皆为同态，复合 $g \circ f$ 与 $f \circ g$ 均为自同态，皆为恒等，故 $f$ 与 $g$ 互为逆。它们也必保根。在良基有根图中，根是严格前提序的唯一最大元。若 $f$ 将 $D$ 的根映入 $E$ 的根的严格前提，由 $g$ 保持前提即得 $D$ 的根严格早于 $g(\mathrm{root}_E)$，与有根性和良基性矛盾，对称地 $g$ 亦保根。保根且保端口的映射由路径唯一确定，因而同构也唯一。展开属 $L$ 且有共享的图由此在相容律下被识别到同构，撤去 $L$ 而跨全部同宇宙律量化，两张有根良基图恒同可行当且仅当同构。这些等价刻画全部局部律空间中的理论边界，不涉及从有限观察反推真实结构。
