# 一种联系在什么时候该被看作另一种可能的来处？

[原证入口与路径简写](README.zh.md#lookup) · [关系和参与者的改变](CHANGE.zh.md#relation) · [一次发生何时引出另一次](../correction-dynamics/PASSING.zh.md#old)

早先的研究已经把「让原来的结构持续下去」和「让别的事得以发生」分开了。下面先看同一段经历在何处改了方向，再看辨认这种改变要保留什么。原件可从旧成果图的 C13、C25、F05、F06、F07 读起。C05 和 C21 另问，有价值的事为何可以发生在发起者退出以后。那里的价值判断有自己的理由。

<a id="release"></a>
## 刚才还在帮忙的连接，后来会挡住什么？

一件成品用三个部件。先取一个部件搭桥，此后可以让两个位置配合，一步做成一件。另一路不用这次配合，每件至少花两步。旧证给出了任意长的指定成品序列及不用配合时的上界。

> `U/FormationRoutes.lean` · `218 bypass_output_bound` · `337 synchronized_list` · `344 formed_joint_history` · `349 formed_joint_costs` · `356 multiple_completions_exceed_bypass`

接下来容许拆桥。**拆下来的那个部件可以另用。** 已做好的东西不变，拆却要再花一步，已经花掉的工夫也不会还回来。新成品 Z 用了和原来同样的三类部件，结合次序不同，在同一处查看就能辨别。旧过程的实际经历可以嵌到新过程，旧过程里做不到的结论要重查。

> `U/ReconfigurableRoutes.lean` · `25 z_common_address` · `31 z_distinct` · `78 old_trace` · `90 retainingProcess` · `118 release_preserves_products_and_history`

| 走到哪一步 | 只改变什么 | 后来还能做什么 |
|---|---|---|
| 做完指定的一串，桥上还占一件，只剩两件散料、三步工夫，没有新来料 | 从这里保留桥或拆桥 | 保留时**任何**后续都不能再添成品。拆开能做成 Z，也能再做旧式的任一种。三条路留下的支持条件相同，成品不同 |
| 同样做过左、右两件，现还有三件散料、三步工夫 | 直接做 Z、拆后再做 Z，或再用桥 | 三条路都通，但总共至多再添一件。直接做 Z 留下桥和一步，拆后做 Z 留下一件散料 |
| 刚收到三件材料、两步工夫 | 先搭桥或直接做 Z | 搭桥后所有后续都做不成任何成品。直接做 Z 反而做成 |

> `U/ReconfigurableRoutes.lean` · `271 coupled_prefix` · `285 coupled_list` · `306 reclaim_then_z` · `316 reclaim_then_existing` · `327 reconfigured_alternatives_match_support` · `338 formed_then_reconfigured_history` · `347 final_reconfigured_costs` · `361 retained_material_cannot_complete`
> `U/ReconfigurableRoutes.lean` · `390 direct_z_from_small_source` · `398 premature_coupling_history` · `402 premature_coupling_loses_completion` · `406 premature_release_exhausts_work` · `413 common_choice_actual_history` · `421 common_can_reuse_coupling` · `426 common_can_form_z_without_release` · `431 common_can_release_then_z` · `437 common_cannot_add_two_completions` · `445 ordinary_z_keeps_more_work_and_bar`

第一行的必要性只从**已经走到的地方**起算。若从更早的起点比较，九件材料、六步工夫，配合做两件再拆桥做 Z，与从头不用配合可到达同一末态。一般地，先配合做 k 件再拆桥做 Z，用 3k + 3 件材料、k + 4 步工夫。同一起点，k ≥ 3 时不用配合的任何走法都做不到 k + 1 件。两个模型里都要先搭桥。前一模型配合做 k 件只需 k + 1 步，k ≥ 2 时已经严格超过不用配合的上界。后一模型还要拆一次，再用两步做 Z。比较的目标和付出的工夫都变了。

> `U/ReconfigurableRoutes.lean` · `160 bypass_output_bound` · `354 repeated_use_strict_threshold` · `367 two_uses_then_reclaim` · `374 two_use_ordinary_tie`

因此，不能从新产物出现倒推出「当初非得这样组织」，也不能从拆开确有用处推出「应该拆」。这里已经给定部件、接法和 Z 的做法。**能在原先做不成的处境里做出来**和**有人初次发现这种做法**，要沿两段不同的证据追查。

<a id="difference"></a>
## 一次分化，是过程里发生的，还是开头就给了？

有个很实用的旧检查。交换两边，起点不动，允许的每一步在交换后仍能按原动作发生。若一段给定的动作最后走到了交换后会变的状态，把整条经历也交换，立刻得到同一起点、同一串动作的另一个终点。若又声称这串动作只有一个终点，三项前提至少有一项得改。这里动作名不随交换改变。

原例从没有选边开始，第一次能走向任一边，一旦走到一边，此后就留在那边。另一个写法加了一位初值，从各个初值出发都能重现对应的经历，且每一步都确定。交换两边时初值也得交换。固定同一个初值，原先一条可走的路就丢了。前者允许分化并保持，仍没有说明实际为何到了这一边。后者把差别放进了起点。不能因为合看所有初值又收齐了经历，就当作已经解释了同一开端怎样分化。

> `L/deeper/FormationSymmetry.lean` · `18 PreservesSteps` · `21 UniqueAfter` · `24 fixed_start_unique_end` · `34 changed_end_exhibits_alternative` · `42 asymmetry_excludes_joint_contract` · `98 branching_preserves_exchange` · `119 either_branch_forms_and_continues` · `123 formed_branch_cannot_switch` · `137 symmetric_law_has_retained_asymmetric_outcomes` · `168 seeded_preserves_exchange` · `174 seeded_is_deterministic` · `179 seed_supplies_initial_asymmetry` · `193 seeded_trace_projects` · `203 either_branch_has_seeded_realization` · `207 fixed_seed_does_not_cover_other_branch`

**若只给每段旧经历补一个新解释呢？** 第 64 行有更一般的界限。只要每一种旧情形都至少容许一种补法，那么在所有允许的补法里证明一条只谈旧情形的断言，恰好等于原来就能对每一种旧情形证明它。补法即使唯一也如此。新描述仍可能让人看出从前没有想到的联系。要说它实际改变了后来能做的事，须指出哪一步开始读它，或改变了什么作用关系。可对照[判断的形成与取用](UNDERSTANDING.zh.md#use)。

> `L/deeper/MutualGrounding.lean` · `64 total_extension_conservative` · `77 canonical_extension_total` · `81 canonical_extension_unique` · `87 canonical_extension_conservative`

<a id="coordinates"></a>
## 两个维度开始有关联，还是我们换了坐标？

把一次变化的所有可能结果排成两列。若甲行的左项和乙行的右项总能另配成允许的一行，就说两列可任意重配。这里问的是能否出现这样的搭配，未给概率分布，不能把它读成统计独立。旧证第 67 行不要求每列只有两个值。若起初可重配，走这一步以后，**全部可能结果**却不能再任意重配，就排除了「两边各按只看自己那一列的规律独自变化，再任意合起来」的每一种解释。

两列总是相等，还不能直接用上这条理。起初已经相等，各自原样不动，便会如此。从结果里只挑相等的看，也会如此。还有一种情形，在每个给定的共同条件下都可任意重配，忽略共同条件合在一起看，反而不能。这三种来路在原件中都有对照。要把「起初能怎样搭配」和「实际留下哪些读数」接回可达经历，见[联动之后怎样取代表](ORIGINS.zh.md#finite)。

> `L/deeper/RelationalFormation.lean` · `17 Rectangular` · `20 Post` · `24 Separate` · `28 Factorizes` · `50 factorized_post_rectangular` · `67 new_restriction_excludes_factorization` · `75 rectangular_iff_under_injective_recoding` · `107 restricted_target_has_no_separate_history` · `130 copy_post_iff_diagonal` · `144 copy_does_not_factorize` · `178 inherited_restriction_without_new_coupling` · `192 selection_can_introduce_restriction` · `199 fixed_common_mode_rectangular` · `203 varying_common_mode_not_rectangular`

**换一种记法，连看似只有一边在变的事，都能写成一边在抄另一边。** 原例把左边归零，右边不动。现在第一列改写成「原来两边是否不同」，第二列仍写右边。这个改写真能无损倒回。每次归零以后，新两列必然相同，显示上就成了把右值写进左边。原例只有一种动作。在这种动作的迭代下，两份写法的所有有限历程和无限路径都能逐一互译，终点问题译回原义也同答。一份能分成两边各自更新，另一份却不能。

这里第一列所问的事变了。若每一列各自作不混值的改名，原来的重配判断不会变。若允许跨列改写状态，只要编码能解回原状态，容许条件和两处读法也都先解回去再判断，能得到的读数对就完全一样。若新过程已经有自己的容许范围，还得证明它和解回去判定的范围相同。归零与复制的对应见第 177 行。故要追问某次相遇形成了怎样的关系，得说清哪两件事可分开改变、怎样读到，换写法后是否仍在问它们。

> `L/deeper/RelationalCoordinates.lean` · `19 ReadingDomain` · `23 reading_domain_transport` · `37 meaningful_recombination_preserved` · `48 mix` · `50 mix_involutive` · `66 reset_factorizes` · `111 copy_right_does_not_factorize` · `116 reset_step_iff_encoded_copy` · `142 complete_trace_equivalence` · `150 infinite_path_equivalence` · `160 complete_outcome_equivalence` · `172 same_paths_different_coordinate_factorization` · `177 complete_image_correspondence` · `203 displayed_restriction_with_preserved_meanings`

还有一种从操作本身出发的问法。这里限于每个起点都能做、结果唯一且还是同一空间里的状态。若做一次以后再做结果不变，任意两种起点被这一步合成同一结果，恰好等于所有取值于原状态空间、经这一步保持不变的读法都分不开它们。第 115 行的反向证明只用这项操作自己来读。第 92 行另证对任意取值类型，不变的读法都能从操作留下的状态读出。若每做一次都翻转，前提已经不成立。即使成立，还要问某个后来者是否实际取得并用了那个区别。

> `L/deeper/OperationRoles.lean` · `23 MergedBy` · `24 Invariant` · `73 attained_iff_fixed` · `92 invariant_iff_factors_through_retained_view` · `105 retained_factor_unique_pointwise` · `115 merged_iff_all_invariant_readings` · `124 merged_relation_covariant` · `158 native_operations_conjugate` · `166 reset_retains_exactly_second_distinctions` · `173 copy_retains_exactly_second_distinctions` · `189 toggle_attains_a_state_without_fixing_it` · `193 toggle_is_not_idempotent` · `206 retained_difference_without_action_word_difference`

<a id="description"></a>
## 旧记录明明是对的，为什么还是读不懂现在？

另一份原件让同一个初态分别经历「配接」或「等候」。总材料、余下工夫、已经延伸的长度完全相同。现在能不能延伸，答案却相反。这个问题直接同操作能否执行等价。只拿这三个量，不论做什么再加工都分不开两种经历。

若还要保留旧描述，就把它和这个问题的答案并在一起。任何仍保留旧描述、又能答此问的表达，都须能确定这一对。这是对**已指定问题**的最小区分。它没有替观察者发现究竟该问哪一个问题，也没给出取得忠实答复的办法。第 366 行给出的充分条件是两时刻的真答案相同，它只证了这个方向。原来的否定记录可以在配接后变旧。另一次真实延伸开通了路径，又恰好用掉了再延伸的条件。

> `L/NewPossibilities.lean` · `286 response_matches_operation` · `295 matched_histories` · `300 old_description_collides` · `301 construction_response_differs` · `327 relabeling_cannot_repair` · `336 acquired_record_repairs_query` · `340 stale_record_counterexample` · `345 novelty_with_loss` · `355 query_pair_is_coarsest_sufficient_refinement` · `366 record_transports_only_with_stability`

同一原件还给了一个辨认新功能的准则。两个串联的触点做出了必须同时有两个输入才响应的装置。哪怕容许对任一单路信号作任意一元处理，也得不到这个功能。同时有一个原来会得到的输出消失了。这里用两值信号排除的是一整类读法。触点规律由研究者给出，接线是伴随解释，原件没有证明组装模型的真实部件就是这两个触点。

> `L/NewPossibilities.lean` · `390 joined_realizes_coincidence` · `405 joined_outside_entire_single_channel_repertoire` · `417 one_channel_processing_preserves_limit` · `428 joined_depends_on_both_inputs` · `434 joining_removes_a_previous_output` · `439 accounted_join_changes_function_kind`

<a id="next"></a>
## 下一次能接触外界的地方，还需要再形成吗？

在另一种组装中，外来的东西只能从结构末端的入口进来。**旧入口还开着时**，一次构造把旧末端纳入新结构，用两份存料、一步工夫，在更深一层形成新入口。构造之后就从这个新部位接收输入。收取本身不消耗入口，一直不构造也可以一直收。若先封口，还能靠存料继续构造，却不再由此生出入口，外部仍有供给也收不到。要分清四种说法。

- 对每份有限的终点清单，都能另给有限条件做出表外结果。条件随清单变。固定有限工夫且不再补入的封闭模型里，没有无限执行。见上一份原件第 267、182 行。
- 对每个深度，都有一段实际经历先收集、再封口，恰好做到那个深度，随后什么都做不了。
- 同一起点和持续供给下，有一条无限经历反复形成新入口，结构深度无界。
- 同样的起点和供给也容许永远只收集，深度始终为零。换成只给有限批次，能纳入的材料和能用掉的工夫另有上界。

> `L/NewPossibilities.lean` · `182 no_infinite_closed_execution` · `242 form_constructor_then_chain` · `267 beyond_every_finite_menu`
> `U/FormativeCapacity.lean` · `208 build_reconstructs_next_interface` · `217 no_socket_no_capture` · `365 arbitrary_finite_terminal_depth` · `430 continuing_formation_run` · `440 actual_growth_milestones` · `453 completed_formations_recur` · `459 actual_depth_unbounded` · `466 infinite_gathering_without_formation` · `483 finite_feed_trace_bound`

这里能接回[关于如何学会继续学习的旧证](../LEARNING-TO-KEEP-LEARNING-2026-12-13.zh.md#abilities)。可以逐项追问，一次工作留下的到底是待用材料、再次接触的部位、读懂这次接触的本领，还是改变下一次学法的机会。树的供给、局部构造法和第一处入口仍由外面给出。无界深度只是在同一套构造法里不断加深。要把它解释为持续形成新的理解，尚须有读者和经历的证据。

以上四个原模块和直接依赖 `GenerativeCore.lean` 已用 [replay.py](replay.py) 的 `formation` 组从归档重编。
