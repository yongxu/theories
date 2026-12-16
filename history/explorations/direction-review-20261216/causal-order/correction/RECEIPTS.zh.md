<a id="start"></a>
# 重复消息究竟还能证明什么？

承接[主文](README.zh.md#start)与[补救时机](TIMING.zh.md#start)。当控制器只靠消息更新记忆、已发生事件的旧消息会任意重送且没有外部时钟宣告重送结束时，只从运行本身与服务要求出发，怎样确定控制器该听哪些消息、哪一步必须行动，又何时可以忘掉旧消息的重复次数？这里需要分开两类设定。第一类不预设目标门控，只按任务规范在多个可行动作中维持自由步放行、单步安全与有限步解除需求。第二类额外要求在每个物理可用提议上精确实现给定门控。末节还将说明，在满足唯一性约束的规范下，第一类在线服务会从运行本身反推出必须执行的门控。

<a id="policy"></a>
## 不预设门控的在线服务与只记首收次序

设物理表示 $H$ 给出状态集 $S$ 上增加单事件的可用步 `AddsOne H d x y` 与可用性 `Available H d x`。路由 $\mathrm{route} : E \to \mathrm{Option}\,M$ 令每步沉默（`none`）或发出一条消息（`some m`）。新发消息即时必达，已见事件（`H.seen`）的旧值可任意重送，也可不重送，外部无交班钟。内部储存 $v \in V$ 只由消息经 `pushAt route step` 更新，动作本身也能触发下一次更新。

在[联合运行](LiveSources.lean)的 `driven` 中，一般供给 $\mathrm{supply} : B \to S \to E \to \mathrm{Prop}$ 允许来源读取物理状态 $x$。若任其读取 `goal` 便可平凡偷答，故[菜单可行性](MenuViability.lean)采用状态无关的 `fixedMenus`（$\mathrm{fixedMenus}\ \mathrm{menu}\ b\ x\ d = \mathrm{menu}\ b\ d$），每种标签 $b \in B$ 固定对应一组事件，同一储存读数 $v$ 在所有隐藏历史下选同一菜单。

全文区分储存、许可与可达。储存指记忆状态 $v \in V$，许可指 `K.allow` 或当前菜单准许的事件，可达指 `driven` 中实际可到达的状态对 $(x, v)$。规范只在可达现场上约束许可，储存则决定哪些物理现场会落到同一读数 $v$ 上共同受检。在[在线服务](LiveService.lean)中，主动步 `pulse` 定义为一步非可选（$\neg K.\mathrm{optional}$）物理步后接任意有限次已见消息重投（`Burst`），既排除止于无限纯重投，也不保证墙钟时间。在线服务 `Serves` 对所有 `driven` 可达对提出三项服务要求，即物理可用的 `K.free` 必被提供（`free`），当前菜单许可的步必满足 `K.allow`（`safe`），以及经有限次 `pulse` 必达 $\neg K.\mathrm{need}$（`progress`）。

何时存在任意记忆上的固定菜单服务 `CanServe`？[菜单判据](MenuCriterion.lean)的 `Serves.pullback` 先将任意控制器拉回原始收件历史 $(\mathrm{List.cons}, [])$，再借[菜单可行性](MenuViability.lean)的 `viable_menus_iff` 得充要判据 `can_serve_iff`。`CanServe` 成立当且仅当原始历史上存在证书 `ViableMenus`，即含初始对且对有限重投 `Burst` 闭合的不变集 $Z \subseteq S \times \mathrm{List}\,M$ 与良基序 $\mathrm{lt}$，使每个读数 $v$ 都存在一个共同的 `Suitable` 菜单 $b$。对所有满足 $Z(x, v)$ 的现场 $x$，`Suitable` 同时要求三事，第一，物理可用的自由步 `K.free` 必被提供，第二，在有需要（`K.need x`）时至少有一项物理可用的非可选动作可供，第三，该菜单许可的每项物理可用步均满足 `K.allow` 并留在 $Z$ 内，且只在由需要（`K.need x`）经非可选步进入仍需要（`K.need y`）的主动步（含随后任意有限重投 `Burst`）上沿 $\mathrm{lt}$ 严格下降。其它菜单亦可能成功，判据只要求同读数现场交出一个共同菜单。

何时可撤掉旧消息重复次数，只记首收次序来决策？[重送轨道](ReplayOrbit.lean)定义有限重送可达 `Echoes`、可回返 `Returns` 与可恢复 `Recoverable`（从任意状态与已录表出发经有限重送可达可回返状态）。`finite_returns` 证明任意有限状态机皆可恢复，`Recoverable.representative` 在重送图上为每个首收列表选出能从任意重送回得来的代表。在[首次策略](FirstPolicy.lean)中，Lean 的首收列表 `learn` 按初次出现次序逆序存于表头。以代表状态模拟单位物理步及任意有限重投，即可把只记首收次序的策略运行翻回原机的一种允许调度。`Serves.to_firsts`、`recoverable_iff` 与 `Serves.finite_first` 由此证明任意可恢复（含有限状态）在线服务控制器均可改为只记首收次序的 `learn` 策略，[菜单判据](MenuCriterion.lean)的 `recoverable_menu_iff` 将其刻画为 `learn` 上存在 `ViableMenus` 证书。

只记首收次序保住服务要求，不保原机全部选择。代表表依赖经典选择，可非构造。消息字母表 $M$ 无限时 `List M` 仍无限，不保证节约内存。可选菜单有限也不等于内部状态有限，详见[何时可以忘掉计数](FINITE.zh.md#start)与[何时可以停](STOPPING.zh.md#start)。作为表示对照，[Brown §1.3](https://arxiv.org/pdf/math/0006145#page=2) 中有限字母的自由左正则带同样以无重复词保留首次出现，但仅作代数表示对照，不能直接推出此处操作语义中的重送模拟。

<a id="exact"></a>
## 精确门控实现与次数上界的边界

若额外要求对每个物理可用提议精确实现给定门控 `goal`（含原本准予的步），问题转为[联合运行](LiveSources.lean)的 `Executes`（见 `executes_iff` 与 `Executes.reach_iff`）。它允许空放行或空过，活性需在 `goal` 满足 `Reacts` 且放行 `K.free` 时由[在线服务](LiveService.lean)的 `Executes.serves` 另外桥接。

[首次决策](FirstDecision.lean)区分不改写记忆的查询 `Knows`（`knows_iff`）与在线行动 `Implements`（在自由步放行下见 `implements_iff`），两者均等价于共享首收列表 `Firsts` 的状态在共同提议上答案一致。[可见变化](VisibleChange.lean)的 `visible_iff` 把全局可分辨性 `Resolved` 化为逐步条件 `Visible`。该条件只约束门控可达历史与门控许可的步，在这些历史与步上，静默或旧消息步不改目标谓词 `want`，同首收历史后同新消息引起同变化，`Resolved.change` 推出翻转 `want` 的受控步必发未见新消息。

对一般来源族 $B$ 的选择 `CanSelect`（[按收件选源](ChoiceByReceipts.lean)），只记首收次序不再总够。[计数收件](CountedReceipts.lean)定义 `Counted H goal route x ls n`，表征首收次序为 `ls` 且真实非静默发送至多 $n$ 次的门控运行（`raise` 仅放宽上界）。反向构造中 `record` 与 `measuring` 以含重送的总收件数作上界。正向证明中[填充收件](PadReceipts.lean)的 `pad`（及 `Counted.partial_pad`、`Counted.pad_fits`）在每次新值后扫全部已有值 $N$ 轮，把同一首收次序与次数上界下的历史压入共同记忆 `pad step init N ls`，不假设原机幂等。

由此[按收件选源](ChoiceByReceipts.lean)的 `Executes.bounded` 与 `can_select_iff` 证明 `CanSelect` 充要于每组同一首收次序与次数上界下的历史都有共同匹配来源。可选来源有限时，`Executes.uniform` 与 `finite_select_iff` 用有限反证消去上界 $n$，退回只记首收次序的 `Firsts`（详见[何时可以忘掉计数](FINITE.zh.md#start)）。二选 `Bool` 情形下，[来源判据](SourceCriterion.lean)的 `selectable_iff` 进一步只需同一首收列表下两两状态（含自身）有共同匹配来源。`Executes.fresh`、`Selectable.change` 与 `Executes.changed` 的前提都是相邻两处匹配来源集合互不相交，此时门控许可的这一步必发未见新消息且实际执行器必切换来源，若相邻两处仍有共同匹配来源，自愿切换并不必发送新消息。

[高度预算](HeightBudget.lean)标出计数上界不可省的边界。对无限菜单族 `allowance H n`（因果高度 $\le n$）与物理可用全放行 `permitAll`，`counting` 证明全事件路由至常值消息 $m$ 并计数总收件即可执行 `permitAll`，该计数只是已见因果高度的单向上界。反之，`finite_capacity`、`bounded_constant` 与 `finite_capacity_iff` 证明有限输出控制器可行当且仅当因果高度全局有界，`firsts_limit` 证明常值路由下仅靠 `learn` 在无界高度上必然失败，因其可达记忆永在 $\{[], [m]\}$ 内。需注意该无限菜单反例有意排除了全部放行的菜单，一旦允许加入一个全部放行的菜单，这一特定差距就会立即消失。

<a id="cost"></a>
## 从在线服务逼出门控、代价下界与同一运行交接

不预设门控的在线服务何时能反过来唯一逼出必须执行的门控？[强制响应](ForcedResponse.lean)的 `ForcedService` 定义了所需规范条件，即每项物理可用且获 `K.allow` 准许的非自由步都确需服务（`K.need`），且同处获准的物理可用非可选步至多对应这一个事件。该条件不预设唯一解或可行动作存在。只有当同时保证在线服务 `Serves` 时，才可经 `ForcedService.admit_iff_allow` 与[强制动作](ForcedMenus.lean)的 `serves_forced_iff` 推出标准门控 `requiredGate H K`，使 `Serves` 等价于 `Reacts H K (requiredGate H K)` 与 `Executes H (requiredGate H K)`（并经 `Serves.executes` 与任意放行自由步的活性门控对齐）。在同一前提下，`forced_menu_iff` 将固定菜单的 `CanServe` 化归为 `requiredGate H K` 满足 `Reacts` 且每组同一首收次序与次数上界下的历史均有共同匹配菜单，`forced_finite_iff` 在菜单族有限时进一步消去次数上界并退回 `Firsts`。对允许多个安全动作的一般规范，这一化归并不成立。

上述桥接落到具体纠错族，无需手写门控即可直接得到结构代价下界。对[强制响应](ForcedResponse.lean)的 `aftercare_forced` 所覆盖的 `dueFor`，[代价](ServedWindow.lean)的 `Serves.window` 与 `Serves.cost` 在 `Reserve`（含全局 `readyR` 与 `readyK`）、`OpenPair` 与 `BeforeRepair` 这些严格前提下，直接从任意固定菜单在线服务推出至少需要 3 个两两不同的动作菜单（指固定菜单标签，不指物理主体）与重放下的至少 7 个两两不同内部状态。具体扩展族上，[三模式](ThreeModes.lean)的 `FullWindow.three_menus` 给出不靠重放的 3 菜单下界，`Expansion.tuned` 与 `Expansion.Background.three_modes` 以三个 `Mode`（`allowA`、`allowB`、`remedy`）配 7 状态 `replay.push` 给出匹配上界，承诺后 `.a`、`.b` 对 `.low` 读出折回不影响结果，因两种承诺此时均不可提议。[强制下界](ForcedBounds.lean)以 `Meets` 沿 `visits` 约束局部安全与非可选推进，经 `Background.meets_iff` 化归为 `operate B v` 的 `Reader` 与 `RepeatsOn` 不变量，`Background.meets_bounds` 与 `Background.meets_sharp` 证明无重送恰需 4 个内部状态（`cyclic`），仅允许 `report` 与 `review`（$q$、$s$）重放也至少需 7 个内部状态（`Expansion.replay`）。[有限发射器](FiniteEmitter.lean)则以可计算函数 `emit` 基于 5 个局部信号值 `Letter` 实现 `update5`（`emit_eq`、`arrivals_exist`、`emit_at`），并经 `receive`、`query` 与 `panel_at` 接入有限面板步进。

上游在线服务与下游交接落在同一运行上。[同一运行](RunningTransfer.lean)的 `Serves.visits_iff` 证明，只要非受控事件均为自由步，重送运行 `repeatRun` 下的 `visits` 与 `driven` 下的 `Running` 在 `(state, memory)` 对上是完全相同的联合可达关系，直接作用在可用提议上，不在上游更换控制器，`Background.serves_meets` 随之将任意 `obligations B` 的在线服务落入 `Meets`。在 `Anchored B` 与 5 值信号条件 `Signals (immediate B.grow.model) update5 v` 下，`Background.serving` 直接证明 7 状态、3 模式的 `replay.push`、`publish v` 与 `select` 构成 `obligations B` 的在线服务 `Serves`。`Background.correct_and_release` 在下游起点可动（`Receipt.Productive L L.root`）且以 `job T` 已见为释放条件时，将同一控制器同时连到上游完整纠错见证 `Redirection` 与下游沿 `publish out` 的切换判据 `Switches`。后者成立当且仅当 `out (job T)` 分别异于四项收件事件（`first`、`second`、`report`、`review`）的输出（四者彼此可重合）且满足 `Receipt.Preserves L replace`，详见[交接](HANDOFF.zh.md#start)。这里有两重边界不可混同，内部收件路由 `route` 与外发读出通道 `publish out` 彼此独立，下游不能凭内部消息学到规则，外发通道另行判定，而且 `Redirection` 见证的是依次经过各阶段的可达运行，每段可达并不意味着 `job T` 在所有运行上必然发生。

物理接线与控制权限仍由外部给出。[物理输入](PhysicalInputs.lean)的 `FullWindow.new_first` 表明在自由步放行且 $r$ 受控时，首次承诺 $a$ 必路由至未见新消息。`Background.mixed_bus` 证明若撤掉屏蔽内部背景事件的接线掩码，把全部事件混上同一匿名即时覆盖总线，则无法 `Implements` 任何 `Backup` 门控（高度 1 的背景锚点已在 `x` 处见过并与首次承诺同信号）。`Background.authority` 证明在初始根处，全部可用事件的准入也不能仅由局部信号值决定（高度 0 的非受控源须放行，同高度修复事件 `fixup T` 须拒绝）。撤掉掩码与受控边界，辨认现场所需区分便随之消失。
