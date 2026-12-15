# 何时可以忘掉计数？

<a id="start"></a>

承接[整体](README.zh.md#start)与[重送与行动](RECEIPTS.zh.md#policy)的回执模型，这里追问一个边界问题。当通道容许旧消息任意有限重送，控制器不依赖预置门控，只需放行自由步、遵守安全约束，并在可选输入停止后沿每条 `pulse`（非可选物理步接任意有限重送）分支有限完成，在什么条件下忘掉计数并不损失这种服务能力？

先看有限状态控制器的刻画。在任意消息字母表 $M$ 下，[有限策略](FinitePolicy.lean)的 `finite_service_iff` 证明，存在有限状态在线服务控制器 `FiniteService`，当且仅当存在有限重编码 $code : M \to F$ 以及仅记录重编码后首收次序的策略 `learn`。向右用有限机 $V$ 的状态变换 $step : M \to (V \to V)$ 给消息分组（因 $V \to V$ 有限而压成有限字母表），向左把无重复日志机 `Log F` 拉回。当 $M$ 本身有限时，`finite_alphabet_iff` 去掉重编码，使有限状态在线服务直接等价于在 `List M` 上沿 `learn` 运行的首收策略。

<a id="proof"></a>

## 无限内存下的有限输出归约

上述等价仍假定原控制器状态有限。更一般的结果由[可达回答](ReachableAnswers.lean)的 `Serves.used_first` 给出。只要消息类型 $M$ 整体有限（`FinitePred (fun _ : M => True)`），且原控制器在受控运行 `driven` 可达的 `(state, memory)` 对上只用到有限多个输出标签（`Used` 有限），那么即使内部记忆 $V$ 与物理历史均无限、重送后永不回环，也仍存在首收服务策略 `Serves H K supply route learn [] f`。

证明第一步清掉不可达记忆上的多余输出。[可达回答](ReachableAnswers.lean)的 `Serves.congr_pick` 表明，只要新选择器在一切可达对上与原选择器一致，在线服务性质 `Serves` 就保持不变。据此把不可达记忆的输出统一改写为初始输出，使输出像有限，再交给[有限回答](FiniteAnswers.lean)的 `Serves.finite_answers`。

无限记忆 $V$ 可能永不回环，不能靠等待状态复原消去计数，故把回环目标放宽到有限颜色并把未来新消息编入颜色。[稳定染色](StableColor.lean)的 `StableAt step ls color v` 表示从 $v$ 沿已收表 `ls` 做任意有限重放（`Echoes`）到达的状态，总能再经有限重放回到与 $v$ 同色。颜色有限时，`stable_exists` 经可达颜色范围极小化证得稳定点必在有限重放内存在，经典选择取出 `normalize`（见 `normalize_spec`）。此后收到 `ls` 中旧消息，`StableAt.again` 保证追加有限旧重放即可恢复颜色与稳定性。

为应对未来新消息，[未来染色](FutureColor.lean)定义递归有限调色盘 `Palette M B n`（映射 `paint`，有限性见 `finite_palette`）。深度 $0$ 记当前输出，深度 $n+1$ 另记对每个 $m \in M$ 走一步并在 `m :: ls` 下正规化后的深度 $n$ 颜色。设覆盖 $M$ 的有限表长 $L$（允许冗余），对无重复表 `ls` 取深度 $L - \mathrm{length}(ls)$。每逢新消息，剩余上界严格减一，递归必止。`paint_answer` 保证同色同输出，`paint_next` 保证深度 $n+1$ 同色经任意一步与正规化后仍保深度 $n$ 同色。

[共终策略](CofinalPolicy.lean)的 `finite_simulation` 递归选取各首收表的代表状态定义首收策略，令 $R(ls, v)$ 要求 $v$ 与代表状态在深度 $L - \mathrm{length}(ls)$ 同色且满足 `StableAt`，构出[回放模拟](ReplaySimulation.lean)的 `Simulates`。其核心条款 `Simulates.more` 保证对无重复表 `ls`、关联记忆 $v$ 与任意消息 $m$，总能在 `step m v` 后补一段仅含 `learn m ls` 的有限旧回放落入关联新状态。旧消息由 `StableAt.again` 补足，新消息由 `normalize` 与 `paint_next` 迁入下一深度稳定点。

借由 `Simulates`，[回放模拟](ReplaySimulation.lean)将服务性质迁回首收侧。`Simulates.lift_reach` 沿受控轨迹归纳，证得首收可达状态满足 `Marked` 且在同物理状态下关联原可达记忆（新步由 `Simulates.more` 补足旧重放，旧重送不改 `learn`），由 `agrees` 继承自由步与安全条件。`Simulates.lift_pulse` 把首收侧每步 `pulse` 映回同物理状态下的原合法 `pulse`（补出重放属 `Burst`）。`Simulates.transfer` 沿原终止见证 `Sure` 归纳，无需求时直接结束，需推进时首收侧有空重送 `pulse` 可走且每步都映回原侧，从而保终止。

## 消去读状态的隐性能力

一般 `supply : B → S → E → Prop` 允许读取物理隐状态 $S$，故[有限策略](FinitePolicy.lean)的等价与单向归约 `Serves.used_first` 只约束回执记忆，未阻止 `supply` 依赖隐状态。改用固定菜单 `fixedMenus menu` 后，菜单只按输出标签 $B$ 放行事件，消去了 `supply` 直接读隐状态的通道。固定菜单仍可区分事件，而哪些事件当下真正可用由物理状态决定。在有限 $M$ 下，[有限回答](FiniteAnswers.lean)的 `finite_output_iff` 对一般 `supply` 证得 `FiniteService` 等价于存在输出像有限的在线服务控制器（可以有无限状态）。改用固定菜单 `fixedMenus menu` 且 $B$ 同样有限时，`finite_menu_iff` 证得 `CanServe` 等价于 `FiniteService`，`finite_viable_iff` 进一步等价于 `(learn, [])` 上存在 `ViableMenus` 证书。

<a id="limits"></a>

## 未证范围与两类反例

以上归约与等价定理均为非算法的存在性结果，只保证 `Serves` 成立，未证明策略唯一性、可计算性（`normalize` 与 `learn` 依赖经典选择与成员判定）、最小状态数、无限纯回放行为、首送延迟上界或墙钟时限。

若把有限消息与有限输出两项限制中的任一项拿掉，上述一般保证都可能失效。以下两类特例都在同一棵结清树上构造，须严格区分。第一类特例是有限输出配无穷消息，见[停止判据](STOPPING.zh.md#criterion)与[停止判据形式化](StoppingCriterion.lean)。在线性需求 $n \le k$ 下，输出为布尔值而 `freshWire` 每步送出新消息。`strict_gap` 结合 `demand_iff` 与 `no_small_demand` 证得计数机 `Meter` 可服务，但既无有限状态控制器（`¬Small`）也无首收策略（`small_iff` 与 `first_iff` 均归于单一完成标记 `OneFits`）。一旦标记集有限，`finite_marks` 使二者重新重合。

第二类特例是单消息配受限的无穷高度菜单，见[供给高度](OfferHeight.lean)、[树高](TreeHeight.lean)与[无界供给](UnboundedOffers.lean)。在结清树呈现 $H$ 上，取互斥终结事件 `finalAction`（`final_exclusive`）与单次选择任务 `takeOne H finalAction`，路由将一切事件压成常值消息 `fun _ => some ()`。菜单族 `ceilingMenu H finalAction n` 放行非终结步并对终结事件施以高度上限 $n$（由[树高](TreeHeight.lean)的 `intrinsic_height` 对应节点秩）。[供给高度](OfferHeight.lean)的 `count_offers` 证得计数机可服务，`finite_offers_iff` 证得有限状态在线服务等价于 `CoveredOffers`，即存在统一高度上界使每个提供终结事件的状态处至少有一个终结选项落在该上界之内，而不要求全部终结选项一致有界。[无界供给](UnboundedOffers.lean)的 `no_uniform_offer` 证得结清树无此上界，`infinite_menu_gap` 由此给出严格分离。该反例依赖 `ceilingMenu` 的人为限制，若补入全放行菜单，单状态机即可服务，反例随之失效。
