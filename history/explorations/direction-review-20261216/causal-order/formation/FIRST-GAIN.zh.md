<a id="start"></a>
# 哪一步第一次改变了能做的事？

在给定的良基发生图上，先保留已经发生的事实。后来如果多了原来不能做的事，在[有限取用](#basis)条件下，总能找到一份再也缩不小的闭合历史。在这份历史里，每种新增活动的每种成功接法，都要读到所有新末端。它们可以有好几个，彼此没有先后。每个都可以最后加入。

相对[预先接好的步骤](OPENINGS.zh.md#step)，此处放开下一步接线，追问哪一步第一次开启新活动。给定标签 $S$、端口 $P(a)$、值域 $V$、局部律 $R$ 与节点集 $M$ 上的良基图 $D$（直接输入 $\prec_1$ 良基，图可无限），设 $A \subseteq B$ 前提闭合。记 $x \in V^M$ 在 $C$ 的值集为 $x(C) = \{x(m) \mid m \in C\}$。[可达输入](AvailableInputs.lean)称 $a$ 可用 $x(C)$ 启动，即存在接线 $s \in C^{P(a)}$ 与输出 $w$ 使 $R_a(x \circ s, w)$ 成立，共接同点自然同值。

从 $A$ 到 $C$ 有三种问法，即固定 $B$ 上整份运行 $x$、允许每段历史从头重选（`CanUseOn`），或只锁住过去 $x|_A$ 而放开 $C \setminus A$ 延展（`CanUseAfter`）。整段固定时值集只增，锁住 $A$ 时原在 $A$ 可启的活动在每个可延展 $C$ 仍可启。即便 $C$ 总体可行，已发生的 $x|_A$ 也可能无法延展到它。即使可以延展，某个中间阶段新获的机会仍可能依赖一份无法走到 $C$ 的取值。从头重选时，即使 $C$ 有合法运行，原来在 $A$ 上可行的活动也可能因无法共用一份赋值而消失，故[新增活动](NewActivities.lean)用 `HasNew` 专记新增。[首次新增定理](#ends)没有预选某一项活动或它的接线，仍以给定标签、端口、关系律与良基图为前提，不推导活动种类本身。

<a id="facts"></a>
## 从此刻起，哪些过去的差别还管用？

只比较图 $D$ 上前提闭合的历史 $A \subseteq C$，$x$ 在 $A$ 上合法。[保留过去的事实](PastFacts.lean)记 `CanUseAfter` 为存在 $C$ 上合法运行 $y$ 使 $y|_A = x|_A$ 且 $a$ 可用 $y(C)$ 启动（$C = A$ 时由 `canUseAfter_base` 退回 $x(A)$），记两赋值在 $C \setminus A$ 直接读到的 $A$ 内节点同值为 `SameReads`。代数等价本身只需 $A$ 闭合，`canUseAfter_iff` 证得上述开启充要于存在 $C$ 上合法运行 $y$ 与 $x$ 满足 `SameReads` 且 $a$ 可用 $x(A) \cup y(C \setminus A)$ 启动。正向取 $y$，反向在 $A$ 内取 $x$、外取 $y$ 拼出 $z$，$A$ 闭合保 $A$ 内合法，`SameReads` 保 $C \setminus A$ 合法。

固定接线的 $C \setminus A$ 只需 $A$ 上被直接读取的逐点取值，任意接线的目标 $a$ 还可读到整个值集 $x(A)$。反方向见 `changed_past_of_failure`，若重选 $(y, s)$ 在 $C$ 上令 $a$ 成功，而保留 $A$ 事实无论怎样延展或改接皆败，则每组成功 $(y, s)$ 必改写 $C \setminus A$ 从 $A$ 读到的某旧值（这种冲突也可能出在必须同时成立的旁支，未必位于目标的祖先锥上），或令目标直读旧点 $s(i) \in A$ 且 $y(s(i)) \notin x(A)$。这是必要条件，不表示每次改动都致败。

由 `canUseAfter_transfer`，若 $A$ 上合法过去 $x, y$ 满足 `SameReads` 且 $x(A) \subseteq y(A)$，保留 $x$ 可启必推保留 $y$ 可启。若直接读取的各点取值相同且 $x(A)=y(A)$，二者在 $A$、$C$ 及所有中间闭合历史上的新增问题完全同答，但未断言这两项数据最粗。允许固定读点与自由选源并存时，对所有良基后续图还能精确判定[哪些异值也可相互替代](PAST-FACTS.zh.md#choices)。

<a id="basis"></a>
## 有限取用与极小生成的存在

可无限良基图上闭合子集真包含下降未必终止。[可达输入](AvailableInputs.lean)定义有限取用 `HasFiniteUse`，要求每当 $a$ 可用可达值池 $X$ 启动，就有有限覆盖子池 $Y \subseteq X$ 已可启动 $a$（允许重选，不设统一上界），端口或可达值有限皆可推出。良基图闭合历史合法运行的值皆可达，[有限基与必读末端](GainInputs.lean)为 $Y \subseteq x(C)$ 各值在 $C$ 挑一点成有限表 $L$，取先决锥并合得相对闭合包

$$
\operatorname{Hull}(D, A, L) = A \cup \bigcup_{t \in L} \operatorname{Cone}(D, t)
$$

其中 $\operatorname{Cone}(D, t) = \{m \mid m = t \lor m < t\}$，$<$ 为 $\prec_1$ 的传递闭包。$A$ 与单点锥皆可无限，原运行限到此包仍合法并保 $x|_A$，为三种问法皆给出有限基。

[有限生成闭集](FiniteHull.lean)的 `wf_shrinks` 证得，$\prec_1$ 良基且 $A$ 闭合时有限生成闭集间的严格缩小良基。先看两份都不能无限严格缩小的有限生成闭集。其并集下的任一真小闭合包，可按每个生成点属于哪一边拆成两份，至少一边严格缩小。对两边作嵌套良基归纳，便知它们的并也不能无限严格缩小。再沿 $<$ 对单点 $t$ 归纳。真正缩小 $A \cup \operatorname{Cone}(D,t)$ 后必不含 $t$，余下每个生成点都属于 $A$ 或严格早于 $t$。用刚证的有限并性质即可完成归纳。

[首次增益](FirstGain.lean)以 `FirstGain` 记含 $A$ 且满足 $Q$ 的包含极小闭合集，`hasFiniteBasis_iff_firstGain` 沿严格缩小归纳证得，$Q$ 有有限基充要于每个满足 $Q$ 的中间历史皆含有限生成的极小集，无须 $Q$ 单调。

<a id="ends"></a>
## 首次新增活动与必读新末端

[保留过去的新增](ActualGains.lean)的 `exists_first_after` 给出主定理。设 $D$ 良基、$A \subseteq B$ 闭合、$x$ 在 $A$ 上合法，若保留 $A$ 事实后 $B$ 有新增，且每个有新增的中间闭合历史至少有一种新增活动可有限取用，便存在包含极小的首次新增历史 $C \subseteq B$（极小未必最小）且含新末端 $n \notin A$。条件不要求所有新增活动各自皆可有限取用。

由[增益末端](GainEnds.lean)，$C$ 的新末端集 $E$（$C \setminus A$ 中的极大节点）有限覆盖、在 $<$ 下互无前后，且 $C = A \cup \bigcup_{n \in E} \operatorname{Cone}(D, n)$。任何生成 $C$ 的有限表必含 $E$，故 $E$ 是 $C$ 相对 $A$ 的唯一最小生成集。每个 $n \in E$ 都可最后补入，删去 $n$ 后的 $C \setminus \{n\}$ 仍闭合、保留 $A$ 与 $n$ 的直接输入，却失掉全部新增。

由此，`exists_first_after` 对 $C$ 上所有新增活动 $a$（无论 $a$ 自身是否可有限取用）、每份合于 $x|_A$ 的运行 $y$、每种成功接线 $s \in C^{P(a)}$ 及每个新末端 $n \in E$ 证得，必有端口读 $n$，且 $C$ 内无他点与 $n$ 同值（$q \in C$ 且 $y(q) = y(n)$ 必 $q = n$）。若 $s$ 绕过 $n$，或存在 $q \in C \setminus \{n\}$ 使 $y(q) = y(n)$ 并把读 $n$ 的端口逐口重接到 $q$，都在保留 $A$ 事实的 $C \setminus \{n\}$ 上启 $a$，与删去 $n$ 失掉新增矛盾。结论不指定端口、不推广到 $B$ 他支，也不承诺 $y$ 能延到 $B$。若要求这份运行还能走到指定的 $B$，见[能延展的首次新增](PAST-FACTS.zh.md#through)。

平行地，[新增活动](NewActivities.lean)的 `exists_first_new_activities` 在 $A$ 处不可启的各活动皆可有限取用时处理彻底重选，`new_activities_fixed_basis` 处理整段 $x$ 已定。

<a id="now"></a>
## 锁定这次取值与允许重选的分岔

接[保留事实换源](SOURCE-CHANGE.zh.md#now)，比较固定整段与从头另配。设 $x$ 在 $B$ 上合法，且 $a$ 可以从 $x(B)$ 启动，在有限取用下，[嵌套增益](NestedGains.lean)的 `exists_nested_gains` 先取 $x$ 在 $B$ 内的极小切口 $F$，再于 $F$ 内取重选极小切口 $C \subseteq F$，得 $A \subseteq C \subseteq F \subseteq B$。这只保证存在一对嵌套切口，不保证任意两极小切口可比，$A$ 重选即成时可取 $C = A$。

对嵌套对 $C \subseteq F$，`nested_gains_eq_iff` 证得 $C = F$ 充要于 $x$ 在 $C$ 已能启 $a$（反向由 $F$ 极小性得 $F \subseteq C$）。若 $C \subsetneq F$，`absent_input_of_strict_gain` 证得每组成功 $(y, s)$ 必有一口使 $y(s(i)) \notin x(C)$，因全落在 $x(C)$ 便迫使 $C = F$ 矛盾。确定律与良基图下运行唯一，`nested_gains_eq_of_determinate` 随之得 $C = F$。一般非确定律下，另配成功不推出保留事实能改线，也不保证能延到 $B$。

<a id="law"></a>
## 固定活动与固定律的相邻开启判据

固定律 $R$ 与活动 $a$，跨全部良基图追问相邻开启。不给额外输入值（额外值池空而旧过去非空）且前切口可重选的相邻开启记为 `ActivityBeyond R a (fun _ => False)`，要求良基图 $U$、极大节点 $n$、旧点 $p \neq n$ 与读 $n$ 的接线 $s$ 使 $U^+(a, s)$ 可行而 $U \setminus \{n\}$ 无合法运行能启 $a$。锁定单次运行的相邻开启记为 `FixedActivity`（[固定运行的开启](FixedActivity.lean)），要求闭合切口 $C$、极大节点 $n$、非空 $C \setminus \{n\}$ 与运行 $x$ 使 $a$ 可用 $x(C)$ 而不可用 $x(C \setminus \{n\})$。前者蕴含后者，确定律下重合。

在有限取用下，[活动开启判据](ActivityOnset.lean)的 `activityBeyond_empty_iff` 证得不给额外输入值的相邻开启存在充要于 $a$ 总体可生成且存在非空良基图，图本身可行却没有任何合法赋值与接线能启动 $a$，`fixedActivity_iff_rejected_seed` 证得固定运行开启充要于 $a$ 总体可生成且有零输入值 $v$ 使 $a$ 拒绝全 $v$ 元组。必要方向限至非空前切口或沿前驱降至叶节点，充分方向在 `activityBeyond_of_supply` 中将阻断图与证明目录作无跨边并图切取极小增益，或在目录内以被拒零输入单点作基线。并图没有跨边，结论只断言存在某个开启见证，不提供原图嵌入，也不代表给定历史能延至此。

不给额外输入值时，单独添入一个无输入的新节点也可能开启某一步，尚不能断言新值因相互作用而生，须用零输入池或宽度池等排除条件。仍要求 $a$ 可有限取用。若额外值池 $X$ 可由某良基图单份运行一次给全且各运行均不越出 $X$（`RealizesPool R X`，这是充分条件，蕴含 $X$ 非空）时，`activityBeyond_iff_of_realizesPool` 证得相对 $X$ 的相邻开启充要于 $a$ 总体可生成且仅靠 $X$ 无法启动，应用见[祖先锥内的宽度必然性与首次开启](JOINT-HISTORY.zh.md#necessity)。

在指定良基图 $D$ 上提取相邻开启，见[切口到开启](GainOpening.lean)的 `activityBeyond_of_interval` 与 `fixedActivity_of_interval`。相邻开启定义要求前切口非空，故引用区间定理须给非空基线 $A$ 作条件。

<a id="limit"></a>
## 无穷端口下的极限启动与跨律签名界

固定签名 $(S, P)$ 与活动 $a$，仅考察不给额外输入值的两种判据（可重选过去与固定一次运行）。撤去有限取用，跨全部值域 $V$ 与律 $R$ 追问前节由总体可生成与阻断条件推出相邻开启的普遍保证何时成立。[极限启动边界](LimitActivation.lean)的 `universal_activity_onset_iff` 与 `universal_fixed_onset_iff` 给出同一签名界

$$
\mathrm{Nonempty}(\mathrm{Tree}(P)) \implies \mathrm{Covered}(P(a)).
$$

充分性来自端口有限对每条律都推出有限取用，在总体可生成与阻断条件具备时普遍保证相邻开启，有限取用本身不保证每条律皆有开启。要证必要性，设签名有良基树而 $P(a)$ 无限，`exists_limit_only` 以无界输入律否证普遍保证。取无端口叶活动 $b$，将 $P(a)$ 映成无界自然数族，令异于 $a$ 的活动输出任意自然数，而 $a$ 成功充要于输入无界（$\forall k \in \mathbb{N},\; \exists i \in P(a),\; k < g(i)$）。此时 $a$ 总体可生成、拒全 $0$ 元组且在单叶图被阻断，然而成功切口 $C$ 中删去极大节点 $n$ 并把读 $n$ 的口改向旧点 $p \in C \setminus \{n\}$ 后，对任意 $k$ 原接线仍有口值大于 $k + x(n)$ 而必不读 $n$，两种开启皆败。

回到单条既定律 $R$，无穷端口不迫使失败，只要 $a$ 仍满足有限取用且总体可生成与阻断条件成立，离散开启依然可得。追问多步来历中共同输入何时必在某步汇聚，见[整个来历中哪一步需要共同输入](JOINT-HISTORY.zh.md#start)。
