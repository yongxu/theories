<a id="start"></a>
# 没有结束通知，什么时候可以停？

承接[同一路径的总问](README.zh.md#start)与[重送与行动](RECEIPTS.zh.md#policy)，当故障静默发生、没有结束通知，且已发生事件的旧消息会任意有限重送时，仅靠消息值更新记忆的控制器何时既保安全又能在有限步内停下？下文先在一般因果呈现上给出旧消息回退与必要条件，再在一族完整模型里解出精确判据并给出证明，最后给出推论与边界。

## 一般呈现上的旧消息回退与响应边界

在任意因果呈现 $H$ 上，不预设正确动作表，只要控制器在所有历史与任意有限旧消息重送下都保安全，且不等待外部可选事件就能推进，旧值出现之后能有的记忆，此前仅靠重送就能取得。若单步物理转移从 $x$ 到 $y$ 所发消息早已被 $x$ 处已见事件发出，则 $y$ 处经任意有限重送到达的记忆原本在 $x$ 处可达。若 $y$ 非根、$x$ 是 $y$ 的唯一物理前态，且 $y$ 处所有已见事件的消息都已在 $x$ 处出现，则一切通往 $y$ 的历史所形成的记忆都能退回 $x$，这一全前缀回退依赖唯一物理前态。

由此可得开放动作的必要条件。若动作 $d$ 在 $x$ 处只要可用就必须禁止，却在单步 $q$ 与有限重送后于 $y$ 处可用并被菜单开放，则必居其一，要么 $q$ 是 $d$ 的直接因果前驱而在物理上新开放了 $d$，要么 $d$ 在 $x$ 处本就可用、$q$ 发出未见新消息且所选菜单异于 $x$ 处全部可达记忆所选菜单。落到恢复任务，外部步 $q$ 使性质 $G$ 失效后，每段有限重送后皆有首个修复动作满足物理开放或新消息二分，随后沿主动步在有限步内回到 $G$。

上述结论只是必要条件。某动作此前可用且必须禁止时，旧值不能让它安全启用，但旧值仍能改变原控制器的记忆甚至选择。模型假定新发消息即时必达，只考察非可选物理步接有限重送下的进展，不讨论无限纯重送的进展。

框架定义见[活体服务](LiveService.lean)的 `Burst`、`pulse` 与 `Serves`，旧值拉回与全前缀回退见[先前回放](PriorReplay.lean)的 `Known.shadow` 与 `Before.retreat`，开放二分与首次恢复响应见[收件响应](ReceiptResponse.lean)的 `Novel`、`Serves.opens` 与 `Serves.first_response`。

<a id="criterion"></a>
## 结清树与可停判据

为精确解出可停点，考察一族完整模型。结清树由转移系统 `process` 经内蕴序律重构为因果呈现 $H$，它是一种树，不涵盖全部因果网。运行先发一次 `load` 进入前期态，随后经历 $n$ 次相同的 `load` 步，此后故障静默发生，唯有进入活动态之后才开放 `work` 与 `close`。

活动态已完成的修复步数记为 $k$，验收关系为 $P : \mathbb{N} \to \mathbb{N} \to \mathrm{Prop}$。修复线路 $c : \mathbb{N} \to \mathrm{Option}\,\mathrm{Msg}$ 与 $n$ 无关，每步可发 `none`、旧值或新收件。控制器在继续工作与停机两档间切换，两档始终允许外部步，也不必知道何时故障。一切记忆 $w$ 的信息更新只靠消息值。成功指实际执行 `close` 后满足 $P(n, k)$，失败指末态仍需行动且没有主动步。

步数 $j$ 为线路 $c$ 的标记 $\mathrm{Mark}(c, j)$，零步恒为标记，$i + 1$ 步为标记当且仅当第 $i$ 步发出此前未听过的新消息，即
$$\mathrm{Mark}(c, 0) \iff \top, \qquad \mathrm{Mark}(c, i + 1) \iff \exists m,\ \mathrm{NewAt}(c, i, m).$$
由此写出有限前缀适配与全局单点适配，
$$\mathrm{FiniteFits}(c, P) \iff \forall N \in \mathbb{N},\ \exists j,\ \mathrm{Mark}(c, j) \land \forall n \le N,\ P(n, j),$$
$$\mathrm{OneFits}(c, P) \iff \exists j,\ \mathrm{Mark}(c, j) \land \forall n \in \mathbb{N},\ P(n, j).$$
一般控制器可行当且仅当 $\mathrm{FiniteFits}(c, P)$ 成立，有限状态控制器或首收策略可行皆当且仅当 $\mathrm{OneFits}(c, P)$ 成立。若 $\mathrm{Mark}(c)$ 仅有有限个标记，一般可行性与有限状态可行性重合。需注意 $\mathrm{FiniteFits}(c, P)$ 中的 $j$ 可随 $N$ 变化，不可与全局统一有限前缀或单一全局停点混淆。

树与任务见[结清树](SettlementTree.lean)的 `process`、`laws`、`H`、`Mark`、`NewAt`、`menus`、`good`、`task` 与 `Works`，适配条件见[共同结清](CommonFinish.lean)的 `FiniteFits` 与 `OneFits`，四条判据见[可停判据](StoppingCriterion.lean)的 `possible_iff`、`small_iff`、`first_iff` 与 `finite_marks`。

## 同史必要性与计数充分性

必要性在同一条历史上完成。任给 $N$，经重放可使所有 $n \le N$ 在活动起点都收到 $N + 1$ 次 `load` 而落入同一记忆。控制器看不到 $n$，沿 $n = 0$ 分支不加重放向前推进，活性保证在有限步 $k$ 后停机。其余 $n \le N$ 因 $c$ 与 $n$ 无关而逐步同步，遇非标记步再依唯一前态集体回退至标记步 $j$，迫使全部 $n \le N$ 满足 $P(n, j)$。证明没有假设真实运行必须重放。对首收列表策略，全部 $n$ 在活动起点共享同一收件表，直接推出 $\mathrm{OneFits}(c, P)$，有限状态控制器则经由首收策略模拟同样落入 $\mathrm{OneFits}(c, P)$。

充分性分两种情形。若 $\mathrm{OneFits}(c, P)$ 成立，一位布尔记忆即够，标记在零步时恒停，在 $j + 1$ 步时待第 $j$ 步的新消息到达即永久锁存为停机。若 $\mathrm{FiniteFits}(c, P)$ 成立且对所有 $n$ 均有 $P(n, 0)$，同样零步直接停。否则由某个使 $\neg P(n_0, 0)$ 的 $n_0$ 排除零步，对每个 $N$ 取 $\max(N, n_0)$ 的适配标记，选出覆盖函数 $\mathrm{cap}(N)$ 使第 $\mathrm{cap}(N)$ 步发新消息且对全部 $n \le N$ 满足 $P(n, \mathrm{cap}(N) + 1)$。

计数控制器在收集阶段累加 `load` 次数，重放只增不减，始终保留 $N \ge n$ 的实时上界。见到第一份非 `load` 消息后立即锁定目标标记 $\mathrm{cap}(N)$，若该消息恰为目标步收件便当次结束，否则等待其抵达。收集阶段所闻皆为 `load`，而目标步的新消息必非 `load`，故锁定瞬间必有 $k \le \mathrm{cap}(N)$，目标标记不可能早已错过。终止性由良基词典序保证，收集阶段按 $(1, \mathrm{cap}(0) + 1 - k)$ 下降，等待阶段按 $(0, j + 1 - k)$ 下降，停机态为 $(0, 0)$。

需分清一般存在定理与显式程序。一般充分性以 `Classical.choose` 选出覆盖函数，不保证可计算，而在具体给定 $\mathrm{cap}$ 时便得显式计数程序，如 `strict_gap` 中取 $\mathrm{cap} = \mathrm{id}$。上述定理都没有证明最佳结束时间。旧值回退见[旧收件回退](OldReceipt.lean)的 `retreat` 与 `retreat_mark`，必要性见[共同结清](CommonFinish.lean)的 `closed_ok`、`common_finish`、`loadRun`、`finite_fits`、`first_fits` 与 `finite_memory_fits`，充分性见[标记停机](StopAtMark.lean)的 `one_bit`、[计数到标记](CountToMark.lean)的 `Meter`、`update`、`ready`、`fuel`、`Covers`、`run_counter` 与[可停判据](StoppingCriterion.lean)的 `possible_iff`。

<a id="boundary"></a>
## 推论、边界与有限反驳核验

以下仅为上述判据的推论。对 $P(n, k) \iff n \le k$，一般可行当且仅当新标记无界。此时一般计数选择足够，一位记忆、任意有限状态机与只收首次值的策略都不能胜任。对 $P(n, k) \iff n = k$，即便线路直报工作编号，在 $N = 1$ 处也无单个标记同时满足 $0 = j$ 与 $1 = j$，直接由公式推出无法区分 $n = 0$ 与 $n = 1$。

线路 $c$ 自带步号索引，验收关系 $P$ 与控制权限均由外部预给，参数 $n$ 的知识不是输入，因此不能推出学会故障识别或工作量估计。一般与 $n$ 相关的线路、延迟与无重送环境均须另判。

作为独立有限反驳检验，[有限反驳检验](check_stopping.py)直接以可能实际状态集合做闭包与最大不动点，在 $n \le 2$、$k \le 3$ 且于 $k = 3$ 限止的有限域上，枚举 $64 \times 4096$ 共 $262144$ 组线路与验收表，测得 $64912$ 组可行与 $0$ 处分歧，不能替代一般证明。线性需求与严格分离见[可停判据](StoppingCriterion.lean)的 `demand_iff`、`no_small_demand`、`freshWire` 与 `strict_gap`。
