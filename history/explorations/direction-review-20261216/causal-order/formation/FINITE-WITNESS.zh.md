<a id="start"></a>
# 改接的失败，总能在有限步内看见吗？

本来能用的旧来源，在新节点出现后为什么会变得不能用？如果有一次改接在所有合法赋值下都失败，是否总能在有限步内看见这样的失败？延续[发生前改接](SOURCE-CHANGE.zh.md#prior)与[有限旧图见证](SOURCE-CHANGE.zh.md#finite)，下文先分析固定局部律上的有限失败结构，再定出跨律成立的精确端口边界。设良基过去图 $U$ 已含极大新节点 $n$，发生前切口为 $A = U \setminus \{n\}$，发生后切口为 $B = U$。执行活动 $a$、按原候选接线 $s$ 连接的目标节点尚待接入，这一接线在 $B$ 处首次可用。活动 $a$ 此前也可能按别的接线发生过。

任取旧节点 $p \in A$（即 $p \neq n$），将 $s$ 读 $n$ 的全部位置改读 $p$ 得接线 $s[n \mapsto p]$，保留 $n$ 并允许整图重选合法赋值。固定单次开启 $(U, n, p, a, s)$ 与给定 $p$ 时，第一个问题对照发生前可改接（`PriorAvailable`）与改线延拓 $U^+(a, s[n \mapsto p])$ 的可行性。第二个问题在固定局部律 $R$ 上跨全部良基开启取存在量词，只要存在某次开启与某个 $p$ 使改线图在一切合法运行下不可行，就满足 `RobustChange R`。与之相对，`FiniteRobustChange R` 要求存在一张有限覆盖的良基旧图见证同类失败。从前者推出后者允许在同一定律上另换见证，不要求原过去图 $U$ 自身有限。

跨全部载体与局部律追问普遍成立条件时，记全部活动输入位置的带标签不交并为 $\Sigma P = \{(a, i) \mid a \in S,\, i \in P_a\}$。合计至多一口指 $\forall \sigma, \tau \in \Sigma P,\, \sigma = \tau$，即至多一个活动带一口，其余活动零输入。每活动有限口（`FinitePorts P`）指每个活动的输入位置集合有限。存在可作起点的零输入活动（即 `Tree P` 非空）时，下表列出四项性质跨律普遍成立的精确端口条件。若没有这样的零输入活动，无良基图可展开，诸蕴含空真。

| 性质（跨全部载体与局部律） | 不限制输出 | 每组输入的输出有限（含非确定） |
| --- | --- | --- |
| 对固定开启与指定旧来源 $p$，发生前能改接则保留 $n$ 后仍能改接 | 合计至多一口 | 合计至多一口 |
| 若某处对某旧来源 $p$ 改接失败（`RobustChange`），则树级不兼容 | 合计至多一口 | 合计至多一口 |
| 若树级不兼容，则某处改接失败，甚至有有限见证 | 每活动有限口 | 每活动有限口 |
| 若某处改接失败，则某处有有限见证 | 合计至多一口 | 每活动有限口 |

<a id="joint"></a>
## 有限图上，失败从哪里来

在追问跨律边界之前，先看固定局部律上的有限见证从哪里来。只要每活动输入端口有限（`FinitePorts P`），无须限制输出规模或假定确定性，对任意固定局部律 $R$ 都有

$$
\mathrm{FiniteRobustChange}(R) \iff \mathrm{Incompatible}(R) \lor \mathrm{FiniteJointFailure}(R).
$$

等式右侧两项可以同时成立。前者指某个能在可行树根出现的活动，面对一组各自可行的输入树却合不成可行树。后者指存在一张有限覆盖的良基图，每个节点展开成的树都各自可行，整张图却没有共同合法赋值。

证明分两步。第一步由[有限延拓](FiniteExtension.lean)的 `no_finiteRobustChange_iff_allFiniteWirings` 给出，在 `FinitePorts P` 下，无有限改接失败等价于每张仅用可生成活动的有限覆盖良基图都可行。若这类有限图全可行，任何有限开启的改线延拓也只用可生成活动，必有合法赋值，反向直接成立。

正向假设无有限改接失败，先证任意可行的有限覆盖良基图 $D$ 都能按任一可生成活动 $a$ 与接线 $s$ 做单步延拓。沿 $D$ 的一次运行把 $D$ 映入良基生成证明组成的普遍目录，同时为 $a$ 的一组可行输入各取一份生成证明。凭每活动有限口，把 $D$ 的像与这批输入证明一起收入目录的某个有限覆盖向下闭合子图 $T_0$。在 $T_0$ 上，可行输入给出的接线成功。若目标接线失败，两套接线只在有限对证明上相异，逐对替换必遇到一次成败翻转，复制该步即得有限改接失败见证，与假设矛盾。于是目标接线在 $T_0$ 上可行，拉回便得 $D^+(a, s)$ 可行。对任意仅用可生成活动的有限良基图沿直接前提逐项加点，即拼出整图运行。

第二步由[有限阻碍](FiniteObstruction.lean)的 `finiteRobustChange_iff_failures` 把上述全接线可行分解为无树级不兼容且无有限共同失败。证明借助与局部律无关的 `tree_diagram` 构造，它把任一形成树 $t$ 实现为单根良基图，在 `FinitePorts P` 下有限覆盖，且在任意局部律下与 $t$ 具有相同输出集。若 $t$ 的全部节点都用 $R$ 的可生成活动，以活动是否可生成定义单值律，则 $t$ 在该律下可行，由输出一致知对应良基图也可行，从而全图只用可生成活动。换回 $R$ 并用第一步的全接线可行即得 $t$ 可行，由此排除 `Incompatible R`。每张各节点展开可行的有限图同样只用可生成活动，故也排除 `FiniteJointFailure R`。

反过来，无不兼容保证仅用可生成活动的有限图各节点展开都可行，无有限共同失败进而保证整图可行。作为推论，在 `FinitePorts P` 下，`Incompatible.finiteRobustChange` 直接由树级不兼容给出有限改接失败，进而推出 `Incompatible.robustChange`。反方向上，[有限见证边界](FiniteWitness.lean)的 `universal_incompatible_to_change_iff` 与 `universal_incompatible_to_finite_iff` 证得，有树时 `FinitePorts P` 也是这两条跨律蕴含的必要条件。必要性沿用[普遍边界](ChangeBoundary.lean)的 `universal_robustChange_iff`，在确定律上 `Incompatible` 与 `LocalGap` 一致，因此结论包含有限输出子族。

<a id="lift"></a>
## 单口签名上的链提升与三项推论

设全签名合计至多一口，对任意局部律 $R$（允许非确定且无穷输出）与任意良基图 $U$，凡带输入的节点都执行唯一带口活动 $a$ 并经唯一端口读取单一前驱。[链提升](ChainLifting.lean)定义接续谓词 `ChainFrom`，$0$ 步恒真，而 $\mathrm{ChainFrom}(R, a, v, k+1)$ 指存在 $w$ 使 $R_a(\mathrm{const}\,v, w)$ 且 $\mathrm{ChainFrom}(R, a, w, k)$。若存在 $d \in \mathbb{N}$ 使旧值 $x$ 做不到 $d$ 步而新值 $y$ 做得到，称 $y$ 严格改善 $x$。倘若 $x$ 能经一步 $a$ 产出 $z$，失败的 $d$ 必为后继 $d'+1$。此时从 $y$ 取一步输出 $z'$ 可再走 $d'$ 步，而 $z$ 不能走 $d'$ 步，故严格改善沿全部后继保持。

给定 $U$ 的运行 $x$ 与 $p$ 处局部合法且严格改善 $x(p)$ 的候选值 $v$，沿直接输入关系 $\prec_1$ 做良基递归，在 $p$ 处改取 $v$、输入未变处沿用 $x$、输入改善处择一合法输出，就得到全局运行 $y$ 使 $y(p) = v$。再对 $p$ 施用良基归纳，证得 `lift_chain_of_one_port`。若可行良基图 $U$ 展开为树族 $t$，且 $t(p)$ 产出容许 $k$ 步接续的值 $v$，便存在 $U$ 的全局运行 $x$ 使 $x(p)$ 也容许 $k$ 步接续。叶节点直接借已有运行取 $v$，带口节点先对前驱 $q$ 提升 $k+1$ 步再走一步得候选值 $w$，若 $x(p)$ 未达 $k$ 步便借严格改善传播。该提升不保证 $p$ 仍取原值 $v$，也不保证提升无穷链。

[单源归约](OneSource.lean)由此得出三项联系。合计至多一口自动蕴含 `FinitePorts P`，取 $k = 1$ 即得核心等价 `constant_extension_iff_of_one_port`，可行良基图延拓 $U^+(a, \mathrm{const}\,p)$ 可行当且仅当独立树 $\mathrm{node}(a, \mathrm{const}\,t(p))$ 可行。第一，在固定开启上 $s[n \mapsto p]$ 全口读 $p$ 且 $n$ 极大，将发生前可改接的赋值限制到 $U \setminus \{n\}$ 即证该独立树可行，回推便得改线图可行（`priorAvailable_iff_redirected_of_one_port`）。第二，在合计至多一口下，改线失败经上述等价迫使独立树不可行，结合上节[有限阻碍](FiniteObstruction.lean)的 `Incompatible.robustChange` 即得 `robustChange_iff_incompatible_of_one_port`，把重选失败归约为树级不兼容。

第三，[单源边界](OneSourceBoundary.lean)在无有限输出限制下把改接失败限到子图。合计至多一口时，`redirected_failure_restrict_of_one_port` 证得任意改接失败的良基开启都可限制到 $U$ 中任意包含 $n$ 与 $p$ 的向下闭合子图，且不要求该子图有限。原运行限制过去仍保持开启，而 $p$ 在闭合子图中仍展开为同一棵树 $t(p)$，故改接仍在原历史与原节点上失败。取包含 $n$ 与 $p$ 的有限向下闭合子图，就得到 `finiteRobustChange_of_one_port`。此外，`no_successor_of_failed_redirect_of_one_port` 指出，同在此签名下，只要改接 $n \mapsto p$ 失败，旧节点 $p$ 在原图 $U$ 中必无后继（$\forall m,\, \neg(p \prec_1 m)$）。若存在旧节点 $m$ 直接读取 $p$，因全签名仅此一口，$m$ 必执行唯一带口活动 $a$ 并全口读 $p$，原图运行在 $m$ 处的输出便直接使改线图可行，导出矛盾。

<a id="conflict"></a>
## 两口即分与量词层级

一旦 `Tree P` 非空且存在两处不同位置 $\sigma \neq \tau \in \Sigma P$，[两处输入冲突](PortConflict.lean)的 `exists_prior_conflict` 与[共同失败](JointFailure.lean)的 `exists_compatible_robustChange` 给出逆向界限，其有限输出布尔构造已见[共同实现冲突](SOURCE-CHANGE.zh.md#sharing)。合并上节，[单源边界](OneSourceBoundary.lean)的 `universal_prior_stability_iff` 与 `universal_incompatible_iff` 证得，跨全部载体与律，固定开启上 `PriorAvailable` 推改线可行，以及 `RobustChange R → Incompatible R`，两项普遍成立都充要于

$$
\mathrm{Nonempty}(\mathrm{Tree}\,P) \to \forall \sigma, \tau \in \Sigma P,\ \sigma = \tau.
$$

`Tree P` 为空时无良基图可展开，两式自动成立。三类性质处于不同量词层级。保留 $n$ 时的改接稳定针对固定开启与给定 $p$，区别于[发生之前](SOURCE-CHANGE.zh.md#prior)经副本转换跨见证成立的 `robustChange_iff_prior`。树级不兼容归约与有无有限见证均在单律上跨见证取存在量词。

上述两处布尔反例本身有限且满足逐点有限输出，因此作为直接推论，把这两项普遍蕴含限制到有限输出律（`FiniteOutputs R`）时，门槛依然落在合计至多一口，仓库中未另设同名形式定理。但这一总体必要条件来自非确定律，不能套用到确定律子族。对确定律而言，固定开启上的 `PriorAvailable` 与改线可行无须任何端口限制就已重合（见[发生之前](SOURCE-CHANGE.zh.md#prior)的 `priorAvailable_iff_redirected_of_determinate`），而 `Incompatible R` 与 `RobustChange R` 的等价在每活动有限口下即可成立（见[目录分裂](SOURCE-CHANGE.zh.md#joint)的 `robustChange_iff_incompatible`）。此外，上述有限布尔反例也不能反驳有限见证。

<a id="finite"></a>
## 无有限输出限制下的有限见证边界

撤去有限输出限制后，[有限见证边界](FiniteWitness.lean)的 `universal_finite_change_iff` 证得，跨全部律总有 `RobustChange R → FiniteRobustChange R`，充要条件仍是 `Tree P` 非空时全签名合计至多一口。必要性由[无有限见证反例](InfinitePast.lean)的 `exists_infinite_only_change` 给出。取 `Tree P` 非空保证的零输入叶活动 $b$ 与任意两处不同位置 $\sigma \neq \tau \in \Sigma P$（不要求同活动或有限口），在 $\mathbb{N} \cup \{\infty\}$ 上定义局部律，令 $\sigma$ 遇有限输入 $z$ 必输出有限数 $m < z$、遇 $\infty$ 输出不限，其余位置都禁入 $\infty$，零输入叶 $b$ 不加约束，可取无穷多个不同值。

该律排除一切有限见证。因[普遍边界](SOURCE-CHANGE.zh.md#limit)的 `strictBelow` 容许任意单步延拓，每张有限覆盖良基图都有自然数运行，嵌入有限部后处处不含 $\infty$ 且在 $\sigma$ 严格递减，改接延拓仍有限且良基，故无 `FiniteRobustChange`。为构造 `RobustChange`，先取辅助叶节点 $q$ 与从 $c_0$ 出发的无穷向前链 $c_0, c_1, \dots$，其中 $c_0$ 与 $q$ 执行叶活动 $b$，每个 $c_{k+1}$ 执行 $\sigma.1$，其 $\sigma.2$ 口读 $c_k$、余口读 $q$。再添入极大零输入叶节点 $n$（同样执行 $b$）构成旧图 $U$，取 $p = c_0$ 与全口读 $n$ 的待接入目标 $\tau.1$。

在这张旧图里，$p$ 与 $n$ 都是零输入叶，从任意 $c_k$ 沿 $\prec_1$ 逆溯都在有限步止于 $c_0$ 或 $q$，任一节点都没有无限前驱。良基性只禁沿 $\prec_1$ 的无穷降链，故 $U$ 严格良基。原接线取 $q = n = 1$、全链 $c_k = \infty$、目标出 $0$（兼顾 $0 < 1$ 与 $1 \neq \infty$）就构成开启。但整张图须给出共同赋值，若 $c_0$ 取有限值，对该值施用强归纳将沿向前链 $c_0 \prec_1 c_1 \prec_1 \cdots$ 不断迫出严格更小的自然数而导出矛盾，故任何合法运行必令 $c_0 = \infty$。改接 $n \mapsto c_0$ 后，位于 $\tau \neq \sigma$ 的口 $\tau.2$ 读入 $\infty$ 而无合法输出，遂得 `RobustChange`。整图共同赋值与零输入叶可取无穷多个不同值两项条件在此缺一不可。

这一例子也说明，每活动有限口下没有有限见证的失败，其无限只排除有限个前驱锥覆盖，未必出现多条分叉，像上文那样仅有一条无限向前链就已足够。[有限前驱锥](FiniteCones.lean)刻画了这一结构。良基且满足 `FinitePorts P` 时，每个节点的前驱锥都有限覆盖（`covered_cone_of_finitePorts`），整张图有限覆盖当且仅当它可被有限个前驱锥覆盖（`covered_iff_finite_cones`）。对单步开启，`reachableOpening_iff_finite_cones` 进一步给出精确充要条件，从空历史有限步可达当且仅当旧图 $U$ 可由有限个前驱锥覆盖。单根条件 `Rooted` 只是其中单根的充分特例（`reachableOpening_of_rooted`），不构成必要条件。反过来，若 `FinitePorts P` 成立且律上没有有限见证（$\neg \mathrm{FiniteRobustChange}(R)$），`no_finite_cones_of_no_finite_change` 证得任何改接失败见证的旧图 $U$ 都不能由有限个前驱锥覆盖，`not_rooted_of_no_finite_change` 随之排除 $U$、$U^+(a, s)$ 与 $U^+(a, s[n \mapsto p])$ 三者的单根性。

进一步，只要 $\neg \mathrm{FiniteRobustChange}(R)$，即便不假定 `FinitePorts P` 或有限输出，`redirected_feasible_on_finite_restriction` 也证得原开启 $U$ 中任意保留 $n, p$ 与全部 $s(i)$ 的有限覆盖向下闭合子图，在改接后都恢复可行。加上 `FinitePorts P` 后，[有限阻碍](FiniteObstruction.lean)的 `redirected_locally_realizable` 给出更强结论，在改线后的整张延拓图 $U^+(a, s[n \mapsto p])$ 上，每个节点的展开树都各自可行，且任意有限前提闭合子集都能共同赋值。单点展开与任意有限局部都没有矛盾，障碍只落在整张无限图的共同实现上。

经[有限见证边界](FiniteWitness.lean)的 `robustChange_imp_finite_iff_reachable_prior`，单律上的有限见证保证等价于任一发生前失败都能导出另一从空历史经有限步到达的发生前失败，允许更换见证。连回[有限使用边界](FiniteUse.lean)的 `finite_use_boundary`，跨律从单孔等价 `Equiv (Possible R) t u` 推出有限共享替换 `FiniteTransfer` 的充要条件也是有树时合计至多一口。消去共同门槛，[有限见证边界](FiniteWitness.lean)的 `universal_reachable_prior_iff_finite_use` 将两项跨律边界对齐，不宣称固定某律逐点等价。

<a id="outputs"></a>
## 加上逐点有限输出后边界如何放宽

限制逐点有限输出（`FiniteOutputs R`，含一切确定律）后，[紧致压缩](SOURCE-CHANGE.zh.md#finite)已证得 `FinitePorts P` 足以给出有限见证。[无界端口反例](UnboundedPorts.lean)的 `universal_finite_change_finiteOutputs_iff` 与确定律版 `universal_finite_change_determinate_iff` 证得，跨律充要条件恰好放宽为

$$
\bigl(\forall V, R,\ \mathrm{FiniteOutputs}(R) \to \mathrm{RobustChange}(R) \to \mathrm{FiniteRobustChange}(R)\bigr)
\iff \bigl(\mathrm{Nonempty}(\mathrm{Tree}\,P) \to \mathrm{FinitePorts}(P)\bigr).
$$

[有限见证边界](FiniteWitness.lean)的 `universal_finite_prior_finiteOutputs_iff` 也据此把有限输出律上空历史可达的发生前失败归结为同一条件。

必要性由[无界端口反例](UnboundedPorts.lean)的 `exists_determinate_infinite_only` 给出。若 `Tree P` 非空且活动 $a$ 无有限端口覆盖，在自然数上改造[普遍边界](SOURCE-CHANGE.zh.md#limit)的 `Height.law`，有界输入仍出最小严格上界，无界且每口严格为正的输入出 $0$，无界含 $0$ 则无输出。两支互斥故此律确定。任一有限覆盖良基图的运行只取有限多个值，必有一致上界 $b$，改接后仍落有界支而恒可行，排除 `FiniteRobustChange`。但叶出 $0$ 及 $a$ 全口填 $k$ 出 $k+1$ 使一切自然数可达。取 $P_a$ 上无界函数 $d$ 令 $f(i) = d(i)+1$ 出 $0$，将单口 $i_0$ 改为 $0$ 后余口仍无界而在 $i_0$ 失正无输出，形成 `SourceGap`，经[单值换源](SOURCE-CHANGE.zh.md#one)与[目录分裂](SOURCE-CHANGE.zh.md#joint)即得 `RobustChange`。

上述跨律边界都是对应律族的精确签名条件，不构成固定单律的必要条件。限定到确定律子族时，同次改接的前后等价无须口数前提，`robustChange_iff_incompatible` 在每活动有限输入下已足够。
