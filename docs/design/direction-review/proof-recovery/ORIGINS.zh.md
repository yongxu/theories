# 退场以后，怎样知道真的有谁接手了？

[原证入口与简写](README.zh.md#lookup) · [原模型的交叉检查](OriginCheck.lean) · [一段真的传授](CHANGE.zh.md#departure)

同样写着「交接」，有的旧证明给后继计数加了一，有的让后来者实际学会、完成一次工作，甚至还能指导下一位。今天若想解释一个人走了以后，理解怎样能在别处重新发生，这个区别会改变先取哪一份旧证。

<a id="retire"></a>
## 一次退场，可以记出无穷多次新生

旧稿把两种过程放在一起。第一种，原有外壳存续且锁住，年龄增长，新谱系数不变，`macroSheng` 每步归零。另一种，年龄到了、承受得起，就关掉外壳，两个计数各加一。原稿还比较了两份需求。单算交接，给定的 10 够用。把保留外壳的需求也加在一起，所需量就达到 15。**这是两种需求的算术对照。** 第一种过程本身没检查余量，原件也没有给出一条同时保留和交接的转移。

> `L/unification-frontiers/UnificationFrontiers/MetabolicHistoricityAndRenewal.lean` · `185 dc2_immortalLockProc` · `200 dc2_immortal_shell_blocks_new_lineage` · `237 dc2_gracefulRetireProc` · `254 dc2_graceful_retirement_restores_macro_sheng` · `313 dc2_canonicalSenescentState` · `333 dc2_apoptosis_handoff_beats_immortal_lock_witness` · `570 dc2_canonicalSenescentState_within`

但第 237 行只检查年龄和承受条件。没有检查外壳是否还在，也没有扣减这一步判断用的余量。新的计数是这条转移写进去的。用原定义再走一步，得到下面的经历。

| 从原例走了几步 | 外壳还在 | 年龄 | 余量 | 新谱系数 | `macroSheng` |
|---|---|---|---|---|---|
| 0 | 在 | 5 | 10 | 0 | 0 |
| 1 | 不在 | 5 | 10 | 1 | 1 |
| 2 | 不在 | 5 | 10 | 2 | 2 |
| 任意 n ≥ 1 | 不在 | 5 | 10 | n | n |

本次的 `retirement_repeats` 证明任一这样的退场之后都可以再退场。`retirement_history` 从原稿的起点给出整条无限经历。**能把计数一直写下去，不能据此推出后来者做成了任何一件事。** 这也不是一个“原世界里没有后来者”的证明。这个模型没有追到后来者的活动。

**这些数字能让后来者做成原来做不成的事吗？** 在[⑤ 的独立核对](Retirement.lean)里，`sameOpportunities` 直接用上了 `retirement_repeats`。一条已获准的退场，前、后各走同一个非空的有限动作串。只检验终点去掉两个计数后余下的八项，不管怎样指定要求，两边总是同样能达到或同样达不到。这里仅用这条退场律的唯一动作。零步不行，可以看到外壳第一次从有到无。旧稿另有自锁过程，结论没有跨到那里。

`counted` 把上述无限经历交给[当前用的相续判据](../correction-dynamics/Passing.lean#L15)（复核固定用 `f8e292233f`）。隐去计数，从第一步起余下的状态固定。任意一个只看前后这两份状态、历次沿用的关系，往后都只能一直判同一件事，或一直判它断开。前者没有下次开端，后者没有延续。若直接用新谱系数**相等**认定同一件事，每步都会断。两种读法都不能满足 `Passes`。这里没有排除其他编码。

<a id="counting"></a>
## 同一条经历，换一种分法就能生生吗？

**相续判据通过了。只看退场律下其余八项的终点，做同一串非空动作，仍没有新增的可能。** 在刚才那条经历里，新谱系数恰好等于已经走过的步数。旧稿另有一条隔一步才换一次的规则，原本用来研究在某个条件维持时哪些事情才变得可能。取它给计数分组，只借这个分法，不借原过程的其他作用。

> `B/HeldPossible.lean` · `737 rule` · `743 step_cases` · `818 both`

| 沿同一次退场经历去看 | 0 | 1 | 2 | 3 | 4 | 5 | 此后 |
|---|---|---|---|---|---|---|---|
| 外壳 | 在 | 无 | 无 | 无 | 无 | 无 | 一直不在 |
| 新谱系数 | 0 | 1 | 2 | 3 | 4 | 5 | 每步加一 |
| 用旧 `rule` 读计数加一 | 1 | 1 | 2 | 2 | 3 | 3 | 每两步换一次 |

[计数对照](Counting.lean)给出了这个差别。

- `pairedPasses` 用 `RaisedEveryOther.step_cases` 和 `Passing.exact`。按最后一行的数相等判为同一活动，断开反复出现，每次断开后都至少有一步相续。对这条退场律的任一无限经历都成立。若以奇数起步，初始的一段可以立即断开。
- `readTime` 解释为什么「始终用同一条关系」还不够。在原例起点上，**任意**比较两个时刻的关系，都能写成只比较这两个状态的固定关系。只要读取计数，状态自己就带着时钟。
- `noNewTest` 从原起点拿出一条这样的经历，同时用上前面的 `sameOpportunities`。在任一步的前后，做同一个原律许可的非空动作串，只看终点的其余八项，没有一个要求是后来才做得到的。

<a id="widening"></a>
## 再要求可能持续扩大，能排除这种情况吗？

**取决于什么算作一个可能。** 在同一段退场经历上，直接用旧档的两个定义。`PossibleHeld` 问，从这里出发，每步都留在同一类里，能不能到一处满足给定要求。允许零步。`KeepsWidening` 要求已有可能始终保留，而且从每一刻往后都能找到当时还没有的可能。

> `B/HeldPossible.lean` · `218 Reaching.PossibleHeld` · `238 Reaching.PossibleHeld.possible` · `271 Reaching.possibleHeld_iff_line` · `283 Reach.same_of_heldMoves` · `648 process` · `652 adm` · `655 Same` · `767 held_iff` · `773 held_keeps_widening`
> `B/ReachableRanges.lean` · `311 KeepsWidening` · `660 Run.possible_of_later`
> `B/Frame.lean` · `301 Invariant.reach`

1. **把编号也算进去。** 规定凡不超过当前组号的自然数都算可得。分组不变时，多走几步也不能多得一个数。零步就能满足这一组的全部要求。`sameNumbered` 证明，对任一时刻和任一数，这个可得判断恰与旧 `RaisedEveryOther` 过程中晚一拍的判断相同。`numberedWidens` 据此直接调用旧证 `held_keeps_widening`。在退场原件上加上这里的分组 `paired` 和要求 `numbered`，同一段经历就既能满足 `Passes`，又能满足 `KeepsWidening`。这里预先把当前组号当作准许范围，未曾构造出新活动。
2. **让要求只读另外八项。** `noVisibleWidening` 允许任意多种要求，连逐步维持的关系也可以任意指定、读取全部计数。只要要求本身不读这两个计数，就不可能持续扩大。理由是第一次退场后，从此能到的状态都和第一步的可见部分相同。任何后来能满足的要求，在第一步就已能用零步满足。此处仍容许看见第一次退场。

**怎样分开这两种读法？** 让人只能用眼前已有的东西，一步也不许走。`zeroSeparates` 用同一个数 1 检查每个对应时刻。旧 `RaisedEveryOther` 的过程里，只承认当前位置，沿原历程位置一直是 0。要得到 1，必须有一条保持规则不变、实际移动的非空路径。给退场原件外加的编号读法一上来就承认 1。两边放开行动，按前面晚一拍的对应，对每个数的可得判断都相同。收回行动机会，它们立刻分开。原历程没有实际走到 1，证明给出的是那条路可以走。

<a id="alternative"></a>
## 换一种编号，把「得到」推迟到下一步呢？

这确实能骗过刚才的一次比较。仍按两步一组，若只在组内第二步才承认不超过组号的数，在组内的第一步，看 1 就得再走一步。模型仍然只有一个后继。**进一步要查的是，在实际走的那一步已经离开这一组时，还有哪条路容许留下来？**

直接沿用旧 `PossibleHeld`。第 271 行把可能分成眼前已有与还能沿同一关系往下走。拆开原路的第一步，就能把这个条件用到实际的转折上。

- **充要条件。** `atChange_iff` 对任意过程和实际历程成立。若实际的下一状态已经不再和现在保持所问的关系，一项要求在保持关系下可达，当且仅当它眼前就成立，或存在**另一个**可能的下一状态，仍与现在保持关系，且从那里仍可保持着走到满足要求的地方。两个后继可以出自同名的动作。这里没有许诺谁选得了哪一个。
- **退场。** `uniqueAtChange` 给出只有一个后继时的结论。每个这样的转折上，所有在保持关系下可达的要求都在眼前成立。用 `Passing.recurs` 接回原退场律，`onlyImmediate` 证明任取一种让 `Passes` 成立的分法，从任意时刻往后都有这种转折。连读两个计数、按时刻换条件的读法也包括在内，只要仍由状态来判，保持关系和分段用同一份判准。
- **旧规则过程。** `raisedAlternative` 直接用旧证第 372、773 行。任取一个起算时刻，后来会有一次实际提高规则的转折。有一个数，在起算时**保留当时的规则**还得不到，此时也不在眼前，却可以保留此时的规则，一步移动到它。原状态写作「规则、位置」。实际经历提高规则而位置一直是 0，另一条路可以保留规则、改换位置。这里连动作名也只有一个。旧过程预先给出了这两种后继，尚未解释这种分岔怎样形成。

> `B/HeldPossible.lean` · `213 Reaching.heldMoves` · `372 Run.held_change_recurs_of_keepsWidening` · `753 course` · `780 whole_every`

这里有两层限制。第 780 行还证明，若不要求维持原规则，旧例中每个数从每一刻起都可达。上一段的「得不到」仅指保持当时规则的情形。这次对照只分开两套过程，不能充当生生的定义。真实传授也可能只有一条后路。反过来，就算给一个计数器多加一条能倒退的边，仍然要问，多了什么实际用处。

相续说的是**按哪种分法**，一段活动如何结束，另一段怎样开始又延续。它本身不能作证有了新的用处。反过来，有些相续本来就为保存已有的可能，也有些事情可以就此结束。若所问的是谁由此获得新能力，回到具体的作用、经历和对照去找。

[一次练习中的后来者](CHANGE.zh.md#departure)已经能答复下一位。[旧材料的改用](GROWTH.zh.md#release)里，释放的部件确实进入另一件成品。[在同一段经历里辨认开端](../correction-dynamics/PASSING.zh.md#old)还要求说清哪些相邻步骤算在继续同一件事。这三种证据分别能补一段，不能用一个计数把它们都代替。

<a id="remember"></a>
## 记得过去，是否正是这次改对的原因？

12 月 9 日另一份原件比较旧目标和新目标。在第 `tShift` 拍以前旧目标合适，以后才是新目标。一直照旧会失守。分出新支时，研究者给了它「记得过去」的标志、旧目标的值和新目标。成功分支的**整段推演**又另给了 `regimeTarget`，每拍正好用当时合适的目标。失忆对照则一直用旧目标。

> `L/endogenous-order-escape/EndogenousOrderEscape/OpenMirrorGovernanceMechanics.lean` · `255 LineageParams` · `270 regimeTarget` · `274 lineageReserve` · `281 lineageBareState` · `338 faithful_obsolete_aim_collapses_under_regime_shift_wall` · `367 ForkChildState` · `376 forkChildBareState` · `382 forkWithoutAmnesia` · `385 amnesiacFork` · `405 fork_without_amnesia_preserves_memory_and_severs_coercion` · `448 amnesiac_fork_repeats_blindness_wall`

在同一原件上作了三次对照。

- `memory_comparison` 固定其余字段，任意改记忆标志及记下的旧目标，子状态的投影不变。若沿用子状态里的目标，任意时刻用来判断存续的状态也不变。这是改字段的对照，未声称有一条可达的失忆事件。
- `premature_new_aim` 把换境定在第 1 拍。按时变换的那支到第 1 拍仍有初始余量。从第 0 拍起就用子状态里的新目标，已经损失一次，按自然数减法到零为止。**连给出正确的新目标，也没有给出什么时候用它的知识。**
- `forgetful_child_also_preferred` 把旧稿第 405 行后半的当下比较用到失忆支。它也在两种次序下胜过受制的前身，尽管沿旧目标走下去会失守。两支分出时的余量都过线，前身却已经跌破线。这个比较不能认出记忆的作用。

[⑤ 对时机的进一步核对](Retirement.lean#L187)给出了精确的界限。原模型中底线和每步错配损失为正，两个目标不同。若换境前有 d 步，从头固定用新目标，则始终守线当且仅当 `初额 ≥ 底线 + d × 每步错配损失`。取 d 等于初额，按时换的方案能一直守线，固定新目标的方案到换境时已经失守。`Schedule.different` 直接用了旧证明来得到前半句。

第 405 行的合取结论仍成立。若想说明记忆如何使后来者改选，优先回到[原话不变、后来的校准让它第一次可解](UNDERSTANDING.zh.md#again)。那里的解读函数真的读取了旧报告，而且有拿走旧报告的对照。要解释完全失传后怎样独立再发现，仍要追查有没有别的传授或外部副本。

同样地，前一份原件的遗忘定理证明的是所占空间。每步再留一个失效指针，总有一次越过容量。把指针数归零，若活跃项和原有摘要合起来装得下，且摘要本来非空，则以后仍装得下、摘要仍非空。这条清零规则重复使用不会再改变状态。没有把新经验流入和清除放在同一次更新里，也没有说明摘要能回答哪个问题。

> `L/unification-frontiers/UnificationFrontiers/MetabolicHistoricityAndRenewal.lean` · `389 dc2_totalFootprint` · `393 dc2_retainDeadStep` · `401 dc2_selectiveForgetStep` · `430 dc2_bounded_forgetting_rescues_capacity_wall` · `483 dc2_forgetting_concrete_witness`

<a id="who"></a>
## 不认定一个永远不变的主体，还能说清来历吗？

在一个「二合一，再一分二」的原例里，两位前人都连到两位后来者。有多种合乎关系的配对。若要求在调换不可区分的前人后仍给出一致答案，既不能把前人各自唯一地追到不同的后来者，也不能给每个后来者指定一个不受调换影响的唯一来处。在中间只剩一个位置时，即使不要求尊重对称，也无法保持一一跟踪。换成逐个原样传下的关系，两种追踪都可以。

> `L/open-carrier-identity/OpenCarrierIdentity/IdentityPhaseBoundary.lean` · `787 symmetric_split_merge_dissolves_unique_provenance` · `811 merge_bottleneck_dissolves_injective_tracking` · `819 twoStepMixChain` · `822 twoStepMixChain_collapse_link` · `840 IdentityPhaseBoundaryWitness` · `858 identity_phase_boundary_witness_holds`

这里消失的是凭给定关系唯一配对的根据。谁曾参与，哪次作用传了下来，仍可按多对多的关系追问。额外的痕迹若能打破原有对称，结论须重查。

<a id="finite"></a>
## 有限辨认从哪里获得根据？

先做一次让两处读数关联起来的操作。旧证明没有先列出一份「所有可能」的名单。它从任意起点出发，证出以后到达的两处读数一定相同，又给出每一种相同读数的到达经历。连同第一步在内，至多两步就能得到任一端点。固定这个开端，才有理由用这两个代表检查指定答复，乃至任意有限动作串能否执行。

> `L/deeper/VariationWarrant.lean` · `19 Prepared` · `33 preparation_trace` · `42 every_prepared_endpoint_is_diagonal` · `50 every_diagonal_endpoint_has_preparation` · `56 prepared_iff_diagonal` · `62 prepared_iff_short_preparation` · `100 formed_continuation_iff` · `129 support_iff_prepared_tests` · `150 possibility_support_iff_prepared_tests` · `169 right_supports_generated_possibilities`

若问第一处的读数，单看左边足够，单看右边也足够，不看则不够。于是有两个各自不能再删的观察范围，**没有一个包含在所有充分范围里的最小范围**。为什么不能只取共同部分？把两处拆开任意重配，会造出这段经历以后根本到不了的状态。足够的重配条件下，取交集的定理也在原件里。拿掉那次形成，从一假一真开始，连续翻转两次就又回到这个不同的读数对。

> `L/deeper/SystemIndividuation.lean` · `22 Supports` · `49 intersection_support_of_recombination` · `71 full_product_support_intersection` · `102 response` · `104 left_supports_on_diagonal` · `109 right_supports_on_diagonal` · `114 empty_does_not_support_on_diagonal` · `130 diagonal_does_not_recombine` · `139 diagonal_has_no_least_support` · `157 left_is_minimal_support` · `175 right_is_minimal_support`
> `L/deeper/VariationWarrant.lean` · `175 generated_response_support_iff_diagonal` · `189 generated_domain_has_no_least_support` · `201 off_diagonal_execution_before_formation` · `206 normalization_does_not_preserve_original_word`

**如果每处只发一条消息，要保留什么差别？** 各处只读自己的位置，读到假、真时发什么消息都可。对同一串动作，有两个不同的问题。有没有一条路能走完？有没有一条路能走完并回到原来的状态？在两个起点范围内，各自要保留什么才能使同消息必同答？这里对任意有限动作串都要求这样。证明只排除了消息混同而答案不同的情形。它没有给接收者辨认消息、算出答案的程序。

| 允许比较的起点 | 消息决定可行性的充要条件 | 消息决定能否回到原状的充要条件 |
|---|---|---|
| 左右读数可以任意搭配 | 左处发的消息能区分假和真 | 左右两处各自发的消息都能区分假和真 |
| 从任一固定起点先做 `correlate`，再走任意有限步 | 全假收到的一对消息和全真收到的一对消息不同 | 同左 |

**有一步险些重做了。** 在主档没找到匹配回执时，我们另写了一遍联动不改变动作可行性的证明。回查整理前的目录，原件在 `FormationProfileGap` 第 48、58 行，已删去重写稿，直接调用第 48 行。它说左值相同就能做同样的事。反过来左值不同，立刻试一次 `pulse` 就分开了。可行性只读左值。从一假一真出发，做不做 `correlate`，后来可执行的动作串完全相同。两边都做一次 `flip`，右值却一假一真。

**改变所问，就要重新查。** 旧 `ReturnConditions` 第 58、78 行证明，只问 `pulse` 和 `correlate` 各自做一次能否回到原状，已能分开四种起点。后一个问题就在问左右值是否相等。全域中任改一处都可能让相等变成不等。用[今天的判据](../../../../formal/Dao/Core/LocalDependence.lean#L106)可以直接推出，两处都必须保留区别。上表第一行的两个结论分别见[可行](PreparedCheck.lean#L85)与[返回](PreparedCheck.lean#L136)。

**先做过什么，改变了该试哪一种变化。** 联动形成以后，左值相同就已是同一状态，可行和返回两问需要同样的信息。在可达端点里只准改变一处、其余都不变，根本找不到两个不同的端点。因而[这种对照](PreparedCheck.lean#L121)查不出任何消息的遗漏。若两处都只发常量，[全假与全真依然被混同](PreparedCheck.lean#L116)。旧证明已经提醒过单处对照的局限。这次把它接到了所有后续动作串。

[联动后的证明](PreparedCheck.lean#L94)先用原来的经历证明哪些端点可达。把同值的两处表示为一个能独立变化的真假输入，把两处发来的联合消息当作这个输入的报告。全部可达端点都能这样表示，也保留了消息相同的关系。再用[只问可行性的推论](PreparedCheck.lean#L46)，因为所有动作串同答恰好等于左值相同。全域中问能否返回时要同时看两处，证明直接回到 `sufficientIff`，换了所问须重做这个对应。读右边有时也能确定能否做 `pulse`，动作的规则却始终只查左值。

> `L/GenerativeCore.lean` · `57 trace_singleton_iff`
> `L/deeper/SystemIndividuation.lean` · `199 no_isolated_contrast_on_diagonal` · `207 joint_contrast_on_diagonal` · `220 process` · `262 right_supports_all_possibilities_on_diagonal` · `268 left_supports_all_possibilities_on_diagonal`
> `L/deeper/VariationWarrant.lean` · `75 both_comparison_states_are_prepared` · `80 off_diagonal_endpoint_not_prepared`
> `L/deeper/FormationProfileGap.lean` · `48 same_left_same_feasible` · `58 correlation_preserves_word_possibilities` · `65 correlation_preserves_profile` · `79 genuine_formation_with_unchanged_profile` · `89 irreducible_formation_with_unchanged_profile` · `100 later_outcome_contrast` · `111 word_equivalence_not_complete_for_outcomes`
> `L/deeper/ReturnConditions.lean` · `20 Returns` · `42 correlate_return_iff_diagonal` · `52 pulse_return_iff_left` · `58 two_returns_identify` · `78 same_returns_iff_same_state` · `111 formation_changes_returns` · `125 feasible_words_do_not_determine_returns` · `164 formed_return_not_query_definable` · `174 all_queries_do_not_determine_returns`

**回到哪一个原状？** 对任一过程，原件还试过给每一步添一个严格加一的计数。每个有限动作串对原状态的每个终点问题照旧同答。若把计数也算进要回到的状态，任何非空的串都回不去了。只把终点投回原来的部分，原判逐条恢复。这与[用计数制造相续](#counting)正好从两边提醒我们，先说清追问的是哪一件事。

> `L/deeper/ReturnConditions.lean` · `29 returns_transport` · `192 returns_not_universally_separating` · `199 counted` · `227 counted_returns_iff_empty` · `250 counted_preserves_endpoint_answers` · `260 native_return_lost_under_counting` · `270 counted_projected_returns_iff`

另有一份关于**共同变化和因果来路**的旧证。一路中第二处随第一处变，另一路中二者随同一输入变。任意长的普通输入串都有相同记录。在输入为真时，按原规则只把第一处复位为假，第二处是否也变成假才分开两路。这一辨认限于给定的两个候选和明确的复位含义，不能把这次操作暗加给上表中的旧过程。

> `L/deeper/DependenceWarrant.lean` · `26 realize` · `38 history_agreement_and_separation` · `51 reset_identifies_route` · `72 joint_iff_realization`

这与[保留旧描述和指定答复的最小区分](GROWTH.zh.md#description)可以同时成立。一个问抽象表达至少要保留什么差别，另一个问观察者究竟去看哪些位置。足以答题的位置也未必是原因所在。若相关关系会再解开，须回到新的可达经历重查。此处的起点类型、操作律和所问仍由研究者给定，观察者怎样从亲历中发现这条规律还有待解释。

本章的退场与接续用 [replay.py](replay.py) 的 `origins` 重编，联动与返回用 `deeper`。本次[五个核对](OriginCheck.lean)、[⑤ 的十个核对](Retirement.lean)、[十一个计数和可达性对照](Counting.lean)和[九个消息对照](PreparedCheck.lean)的 `#print axioms` 均无依赖。原件重编未对每条旧定理逐项查公理。`Passing.lean` 取自 `f8e292233f`，`LocalDependence.lean` 取自 `e334d53598`。这只说明在给定定义中能得到这些结论。
