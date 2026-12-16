<a id="start"></a>
# 哪一次共同作用无法省去？

固定签名 $(S, P)$、载体 $V$、局部律 $R$、目标 $a \in S$ 与自然数 $k$，跨一切良基图与合法运行追问，目标 $a$ 的全部输入能否改由每步至多读 $k$ 种不同值的良基历史造出，抑或每次使 $a$ 可行的实现里总有某步读入超 $k$ 种值。此处不固定单张图，也不限制 $a$ 最后一步读入多少种值，只计每步实际读入的不同值种数，与活动种类数无关。

[最后一次生成](INPUT-WIDTH.zh.md#start)中的 $X_k$ 只约束末步输入种数。在[宽度值池](WidthPool.lean)中，限缩 $R$ 得子律 `widthLaw`，对任意 $d, f, v$ 令

$$
(\mathrm{widthLaw}(R, k))_d(f, v) \iff R_d(f, v) \land \mathrm{AtMost}_k(f).
$$

记 $G_k = \mathrm{Reach}(\mathrm{widthLaw}(R, k))$。由 `width_reachable_few` 有 $G_k \subseteq X_k$。当 $k \ge 1$ 时包含可以严格，后文的 $B \in X_k$ 因必先依赖读超 $k$ 种值才造出的 $T$ 而使 $B \notin G_k$。由 `width_reachable_of_seed` 与 `width_zero_iff`，零输入起点皆在每个 $G_k$ 中，且 $G_0 = X_0$。

<a id="sharing"></a>
## 合并同值来源与实现 $G_k$

要把 $G_k$ 装入单张良基图并经受重选，须对齐来源节点数与读入值种数。某点在运行 $x$ 下至多读 $k$ 种值时，同值端口仍可接向不同旧节点，重选赋值后可能分岔而溢出 $G_k$。

[同值合源](SharedValues.lean)的 `Diagram.byValue` 对良基图 $D$ 与固定赋值 $x$，在每点 $m$ 将 $x$ 下同值端口改接到 $m$ 原有的同一直接前驱，得 $D_x$。新来源取自原前驱，保良基性。该改接逐口保留了这次运行 $x$ 的读值，不保证其余运行仍合法，也不表示现实系统能改接连线。无须端口有限，`Diagram.byValue_width_iff` 给出

$$
\mathrm{AtMost}_k(D_x.\mathrm{src}(m)) \iff \mathrm{AtMost}_k(i \mapsto x(D.\mathrm{src}(m, i))).
$$

施于 `widthLaw R k` 的证明目录与规范运行，`width_reachable_iff` 证得，$v \in G_k$ 充要于存在良基图 $U$ 与合法运行 $x$ 使 $x(U.\mathrm{root}) = v$ 且每点至多接入 $k$ 个不同来源。反向由映射复合即得，任意合法运行 $y$ 在每一步读入的值也至多 $k$ 种。$G_k$ 非空时，`width_pool` 给出[开启条件](ActivityOnset.lean)的 $\mathrm{RealizesPool}(R,G_k)$，即有一张良基图，其某次运行能同时给出 $G_k$ 中所有值，而任意合法重选也只会产生 $G_k$ 内的值。这里不要求端口有限或律确定。

<a id="necessity"></a>
## 前驱锥内的宽度必然性与首次开启

[需要宽度](NeedsWidth.lean)的 `NeedsWidth R a k` 断言，对任意良基图 $D$、合法运行 $x$ 与使 $a$ 产出的接线 $s$，存在端口 $i \in P_a$ 与前驱锥 $\mathrm{Cone}_D(s(i))$ 内的节点 $m$（含 $s(i)$），使 $m$ 在 $x$ 下读入超 $k$ 种值。$i$ 与 $m$ 随实现可变，$m$ 未必是末节点，无关支路不计入。这里仅计值是否相同，两个异值仍可能在所有给定的后续中可互换。无须端口有限，`needsWidth_iff` 证得它充要于仅用 $G_k$ 无法启动 $a$。

若仅用 $G_k$ 可启动 $a$，则 $a$ 可生成，由 `enabled_has_seed` 得零输入起点入 $G_k$，在 `widthLaw R k` 目录的规范运行上接线即启动 $a$，而目录无节点超 $k$ 种值，矛盾。反之，若某次成功运行在各实读输入的前驱锥内均至多读 $k$ 种值，由锥向下封闭与良基性，运行限到各锥均满足 `widthLaw R k`，故每个 $x(s(i)) \in G_k$，矛盾。

当 $a$ 不可生成时，`NeedsWidth R a k` 因无成功运行自动为真，故须与 `Enabled (Possible R) a` 并用。按[全接线不可启](ActivityBeyond.lean)，$\mathrm{ActivityBeyond}(R,a,G_k)$ 指存在节点集 $M$ 上的良基图 $U$、极大节点 $n$、旧点 $p \neq n$ 与接线 $s$，加入 $n$ 后 $a$ 不借免费值可启动，而在旧切口 $A = M \setminus \{n\}$ 上免费给 $G_k$ 且各口可独立与同一旧图运行 $y$ 混用时 $a$ 仍不可启动。在[有限取用](FIRST-GAIN.zh.md#basis) `HasFiniteUse R a` 下，`activityBeyond_iff_needsWidth` 证得

$$
\mathrm{ActivityBeyond}(R, a, G_k) \iff \mathrm{Enabled}(\mathrm{Possible}(R), a) \land \mathrm{NeedsWidth}(R, a, k).
$$

正向由 `ActivityBeyond.necessary_onset` 与 `needsWidth_iff` 直推。反向才用 `HasFiniteUse R a` 构造 `ActivityBeyond`，借 `enabled_has_seed` 与 `width_pool` 得 $\mathrm{RealizesPool}(R,G_k)$，再经[首次开启](FIRST-GAIN.zh.md#law)的无跨边并图取闭子图作见证，不保留旧图嵌入。特化到 $k = 0$，由 `activityBeyond_origins_iff` 得 $X_0 = G_0$ 的同一刻画。

<a id="last"></a>
## 仅限末步宽度为何没有同类推论

换作仅限末步宽度的 $X_k$，上述等价不再普遍成立，因 $X_k$ 可能包含必须借助池外值方可生成的值。固定签名 $(S, P)$、目标 $a \in S$ 与 $k$，记 $\mathrm{MorePorts}_P(e, m)$ 表示 $e$ 至少有 $m+1$ 个不同输入口（不能被至多 $m$ 项覆盖）。[末步边界](LastStepBoundary.lean)的 `exists_delayed_input_iff` 证得，存在载体 $V$ 与局部律 $R$ 使 $a$ 满足有限取用、可生成、仅用 $X_k$ 无法启动却不成立 $\mathrm{ActivityBeyond}(R,a,X_k)$，当且仅当

$$
k > 0 \land \mathrm{Nonempty}(\mathrm{Tree}_P) \land \mathrm{MorePorts}_P(a, 1) \land \exists d \neq a,\ \mathrm{MorePorts}_P(d, k).
$$

必要方向逐条推出。$a$ 可生成给出良基树。若 $k = 0$，由 $X_0 = G_0$ 与 `activityBeyond_origins_iff` 得矛盾。由 $G_k \subseteq X_k$ 知仅用 $G_k$ 无法启动 $a$，按前节定理得 $\mathrm{ActivityBeyond}(R,a,G_k)$ 见证图。若 $a$ 至多一口，无法混用 $X_k$ 与旧切口值，有口取 $X_k$ 则全口取 $X_k$ 矛盾，无口取 $X_k$ 则被该见证阻断，因而也阻断 $X_k$，矛盾，故 $a$ 至少两口。

再按 `other_wide_of_no_use`，若每个 $e \neq a$ 至多 $k$ 口，沿任意 $R$ 生成树归纳即知各子树皆在 `widthLaw R k` 下生成，遇 $e = a$ 则其输入已在 $G_k$ 中而矛盾。施于使 $a$ 可生成的树即得仅用 $G_k$ 可启动 $a$，矛盾，故必有 $d \neq a$ 超 $k$ 口。

反向只作边界反例，见[滞后输入](DelayedInput.lean)的 `exists_delayed_input`。令零输入活动产以 $P_d$ 编号的普通值，$d$ 读超 $k$ 种值产 $T$，全口同读 $T$ 产 $B$，$a$ 仅接受值全在 $\{T, B\}$ 且两者共现的输入并产普通值。$a$ 只用两值且至少两口，满足有限取用且可生成。产 $T$ 必读超 $k$ 种值，故 $T \notin X_k$ 且仅用 $X_k$ 无法启动 $a$，而 $k \ge 1$ 使 $B \in X_k$。

任取良基图 $U$、极大节点 $n$、旧点 $p \neq n$ 及使 $a$ 成功的运行 $x$ 与接线 $s$，某口 $j$ 的来源 $s(j)$ 必产 $B$，按律执行 $d$ 且直接输入皆取 $T$。因 $d$ 超 $k$ 口而输入口非空，取 $s(j)$ 的直接前驱 $t$，由 $n$ 极大知 $t \neq n$，$t$ 已在旧切口 $A$ 给出 $T$。在 $A$ 上沿用 $x$，读 $T$ 口接 $t$，读 $B$ 口取免费值 $B \in X_k$，无论 $n$ 产何值，$a$ 在 $n$ 前已可启动，$\mathrm{ActivityBeyond}(R,a,X_k)$ 失败。

该定理只断言存在反例载体与律，同签名下的固定律仍可成立 $\mathrm{ActivityBeyond}(R,a,X_k)$，如[放开全部接线](INPUT-WIDTH.zh.md#free)的构造。对一般额外值池 $X \subseteq V$，固定律下的完整判据尚未给出。
