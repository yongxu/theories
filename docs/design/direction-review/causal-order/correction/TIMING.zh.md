<a id="start"></a>
# 谁的变化算等了一步？

本文延续 [本线主文](README.zh.md#time) 对时间尺度的讨论。因果展开中说一条旁信晚到了一步，究竟是谁的变化算这一步？别处新发生无关事件，与发信事件沿自身严格后继推进一步，对读数的影响截然不同。混同全局步数与因果成熟，就会误判必达通告与旁信道在延迟下的效用。

## 三种尺度、不确定读数与补救目标

同一因果呈现 $H$ 中有三件事须分开。事件自身的先验高度（通往该事件的最长严格前因链长度）随事件出现固定，另计。[链滞后](ChainLag.lean) 的 `Mature` 沿发信事件自身严格后继链在截口 $x$ 内计步，$0$ 步成熟即 $e$ 已在 $x$ 出现，$n+1$ 步成熟要求存在 $f$ 满足 $H.\mathrm{net.prec}\,e\,f$ 且 $f$ 在 $x$ 至少 $n$ 步成熟，忽略无关并发。[读数滞后](ReadingAge.lean) 的 `aged` 以全局步为单位，取距 $x$ 不超过 $n$ 步的前缀截口 $z$，将无关并发一并计入。由 `mature_earlier`，凡距 $x$ 不超过 $n$ 步的前缀 $z$ 必覆盖 $x$ 的全部 $n$ 步成熟事件，故 `aged_chain` 给出蕴含关系，凡 `aged` 容许读数必为 `chainLag` 容许，$n = 0$ 时 `chain_zero` 使 `chainLag` 退回当前精确观测。

观测分两部分。候选动作 $d$ 的自身输入 $I.\mathrm{view}\,d$ 随前因固定而不滞后，旁信道 $C$ 的通告集合随采样截口 $z$ 变化，两类滞后都要求 $z = x$ 或 $d$ 在 $z$ 已物理可用（`Available H d z`）。[不确定读数](UncertainRead.lean) 将多值读数抽象为关系 $R$，要求总性 $\forall x\,e,\,\exists o,\,R\,x\,e\,o$。`Samples` 在每个 $(x, e)$ 上彼此独立地任取一个容许读数，`Robust` 要求单条规则对每个固定样本映射都反应正确，未假设真实物理通道满足按点独立取样。结合总性与无环性，`Robust.upper`、`Robust.move` 与 `Robust.sure` 由上包络 `mayOpen` 与下包络 `mustOpen` 保证可达必动与有限步到达。[稳健控制](RobustControl.lean) 的 `robust_iff` 将稳健规则存在性等价于 `RobustViable`，精确读数下经 `exact_viable_iff` 退回原可行性。

后文补救任务由 [反应控制](ReactiveControl.lean) 的 `Reacts` 与 [单回补救](OneRecovery.lean) 的 `recovery` 刻画。`recovery repair G` 令非 `repair` 事件自由且可选，安全条件禁止在 $G$ 成立时提前触发 `repair`，行动目标要求 $\neg G$ 时即便排除继续的可选外来变化（`active` 子系统），也须主动推进在有限步内回到 $G$，不能借等下一条外来信息。此处未证物理期限、未来全部延拓上的永久安全或无限重送中的进展。

## 强制通告与最小见证切口

因果链滞后 $n$ 下，哪些旁信通告在 $(x, d)$ 的每次容许读数中必现？[强制通告](ForcedNotice.lean) 给出精确集合

$$\mathrm{forced}(I, C, n, x, d, p) \iff \exists e,\ C\,e\,d \land (H.\mathrm{net.prec}\,e\,d \lor \mathrm{Mature}\,H\,x\,n\,e) \land I.\mathrm{view}\,e = p$$

当 `Available H d x` 时，`least_chain` 证明 $(I.\mathrm{view}\,d, \mathrm{forced}\,I\,C\,n\,x\,d)$ 本身是可实现的 `chainLag` 容许读数见证，其通告集含于任何容许 `chainLag` 读数的通告集。因为 $d$ 在 $x$ 就绪，其严格前因全在 $H.\mathrm{seen}\,x$ 内，`mature_seen` 与 `mature_down` 保证 $n$ 步成熟集同样含于 $H.\mathrm{seen}\,x$ 且向下封闭，两者之并经 $H.\mathrm{realize}$ 实现为前缀截口 $z$。在 $z$ 上 $d$ 未发生而前因齐备，沿 $x$ 的后续物理延拓可得 `Available H d z`，此时通告集恰为 `forced`。反之任何容许 `chainLag` 前缀截口必覆盖 $d$ 的严格前因与全部 $n$ 步成熟事件，`forced_iff` 随即确立等价。

## 双时钟严格差与末端退化

在一步滞后上比较两类时钟，差别即现。[读数滞后](ReadingAge.lean) 的 `aged_one` 证得 `aged I C 1` 与一步滞后 `lagged` 重合。[双时钟](TwoClocks.lean) 的 `counted_one` 表明，`Available H d x` 时，报告 $p$ 在全部 `aged I C 1` 读数中必现，当且仅当 `forced I C 1 x d p` 或 `Duplicate` 成立（两不同已见事件经 $C$ 向 $d$ 同发 $p$）。全局退一步最多删去一个在 $H.\mathrm{seen}\,x$ 中极大的事件，两末端同发 $p$ 时仍至少留一。`chainLag` 在步数 $1$ 时容许略过所有未 $1$ 步成熟又非 $d$ 严格前因的可略末端，绝非一定忽略（取 $z = x$ 仍容许）。两者必现通告出现严格差，当且仅当存在 $p$ 满足 `Duplicate` 而不满足 `forced I C 1 x d p`。当 $C$ 可见事件全无严格后继时，`counted_sink` 表明 `aged I C 1` 必现通告恰为 `Duplicate`，`chainLag` 在步数 $1$ 时不再强制任何通告。

这一退化延伸到任意正链滞后 $n+1$。若 $C$ 可见事件全无严格后继，[强制通告](ForcedNotice.lean) 的 `sinks_bare` 表明空通告读数 `bare (I.view d)` 在每个可用 $(x, d)$ 处容许。[缺信退化](UnavailableMail.lean) 的 `without_mail` 指出，只要全部容许读数保留 $I.\mathrm{view}\,d$ 且每个可用动作都容许空通告读数，对任意一般反应任务 $K$，稳健规则存在性都等价于不用旁信的 `WithoutMail`。证明利用按点独立取样包含全局空通告映射，并借 `Reacts.congr` 说明门控只在可用对上起作用，从而由 `sink_iff` 得出末端旁信在任意正链滞后下退回无旁信控制。

## 首次响应的物理开放与旧读数阻断

回到单步失守现场，设非补救步骤 `AddsOne H q x y` 使状态从 $G\,x$ 翻为 $\neg G\,y$。[首次响应](FirstResponse.lean) 的 `new_offer_iff` 固定 $q$ 这一步且前提是 $d$ 在 $y$ 已物理可用，证得 $d$ 在 $x$ 不可用当且仅当 $q$ 是 $d$ 的直接因果前因，仅有直接因果边并不足以保证 $d$ 在 $y$ 可用。在此基础上，`Robust.first_response` 要求总性 $\forall x\,e,\,\exists o,\,R\,x\,e\,o$ 且 $x$ 在 `mayOpen` 下从根可达，证得任何稳健规则在 $y$ 都须以 `mustOpen` 无条件放行首个补救 $d$，并存在 `mustOpen` 与 `active` 组成的有限路径回到 $G$。该首个补救必落入两支之一，要么 $q$ 是 $d$ 的直接因果前因，要么 $d$ 在 $x$ 已物理可用却被 `mayOpen` 关住，且 $x$ 与 $y$ 处 $d$ 的容许读数集不相交（`NoCommon`）。两类条件各有必要范围，补救在 $x$ 已物理可用时必须靠信息区别（`NoCommon`）在 $y$ 首次放行，预先可用补救无法靠信息区分时才须依赖 $q$ 的物理开放。

[响应时机](ResponseTiming.lean) 据此对照即时反馈与一步滞后。即时反馈下，`feedback_first_response` 将预先可用支路细化为 $q$ 经 $C$ 送来新信号 `Fresh`。允许一步滞后 `lagged` 后，任何在 $x$ 已可用的补救在 $y$ 仍可读到 $x$ 处旧读数而破坏 `NoCommon`，于是 `lagged_first_response` 迫使首个补救必为 $q$ 的直接因果后继。若另有 $x$ 从未用过补救（`Unspent H repair x`，保证 $x$ 在 `mayOpen` 下从根可达）且 $y$ 处所有物理可用补救都不是 $q$ 的直接因果后继，`lagged_impossible` 便断定不存在稳健规则。

## 有限滞后的换序界与边界

转到单回互斥补救（`Exclusive H repair` 且仅控制 `repair`），[不确定补救](UncertainRecovery.lean) 的 `protected_iff` 将稳健控制等价于每个未耗尽失守态提供受保护提议 `Protected`，`fixed_recovery_iff` 刻画仅凭 $I.\mathrm{view}$ 的静态单回补救 `FixedRecovery`。当 $C\,d\,e \to \neg H.\mathrm{net.prec}\,d\,e$ 时，[读数滞后](ReadingAge.lean) 的 `bare_by` 证明对每个截口 $x$ 都存在一个有限上界 $n$，同时适用 $x$ 处全部可用提议 $d$，使其都能读到 `bare (I.view d)`。此 $n$ 针对每个 $x$ 给出，非全局统一上界。

在 `Exclusive H repair`、仅控制 `repair` 与 $C\,d\,e \to \neg H.\mathrm{net.prec}\,d\,e$ 下，[延迟极限](DelayLimit.lean) 的 `delay_limit` 给出换序界

$$(\forall n,\ \exists\,\mathrm{rule},\ \mathrm{Robust}\,H\,(\mathrm{recovery}\,\mathrm{repair}\,G)\,(\mathrm{aged}\,I\,C\,n)\,\mathrm{rule}) \iff \mathrm{FixedRecovery}\,I\,\mathrm{repair}\,G$$

即便允许每个有限滞后 $n$ 各自更换规则，只要对所有有限 $n$ 都存在稳健规则，就必已存在不依赖 $C$ 的单一静态规则。证明不假设全局事件或字母表有限，[可提议画像](OfferedProfiles.lean) 的 `offered_profiles` 由有限过去 $H.\mathrm{seen}\,x$ 推知 $x$ 处可用动作画像 $I.\mathrm{view}\,d$ 落在有限集内，再由 `bounded_witness` 将各画像对应的 `bare_by` 上界合并为一个共同有限 $n$。

上述结论各有边界。`delay_limit` 限于单回互斥补救且仅控制 `repair`，不能外推到多回补救，也未假设消息必送或公平等待。$C\,d\,e \to \neg H.\mathrm{net.prec}\,d\,e$ 只排除发信方到收信方的严格因果前因，逆向因果前因同样满足，不能等同于并发。两类时钟只刻画截口处可能读到哪些历史记录，既不测量物理传输速度，也不替代其他研究线中的传播动力学。
