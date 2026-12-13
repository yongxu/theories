# 留下来的话，后来的人怎样才读得懂？

[原证入口与路径简写](README.zh.md#lookup) · [人离场以后](CHANGE.zh.md#departure) · [今天的旧信号异用](../learning-renewal/LATER-CHOICE.zh.md#record)

**有过一种理解、有人保存了记录、后来有人能再读懂，这三件事可以逐一分开。** 这里最有用的一对旧结果是，同样一批旧话能因后来的相遇而第一次可用，也能因把后来的关系误当成原先的关系而读错。

<a id="again"></a>
## 后来学会辨别消息从何而来，能回头重读旧话吗？

旧模型里，一条报告可能照抄另一条，两条报告也可能同受一次干扰。接收者先存下两个词形和成对报告，哪个词指什么都还拿不准。后来另做一组有已知目标的校准。**没有再给任何东西命名，原来两笔记录一字未动。** 学到传递方式后，两种指称都能确定。对任意有限的规定编码序列，旧证把这次重读接到了组合解释。在一个实际执行例里，读者据此作出了三步响应。

- 只给校准，拿掉旧话，解释不出来。校准不全，也仍拿不准。保留相同数量的报告却交换它们来自哪一边，指称会变。
- 另一段经历能解释却不能执行。解释和行动需要的条件不同。
- 真实传递方式不在给定候选中，可能得出唯一却错误的解释。再有一次能揭穿它的接触，候选变空，解释暂停，旧记录依旧保留。
- **现在校准正确，也可能误读过去。** 原来两路共同受扰，后来不再共同受扰。一个当时为真的目标与另一段从一开始就不受这种干扰、当时目标为假的经历，能留下完全相同的报告和后期校准记录。把现在的传递方式倒推过去，会把前一种也读成假。

> `I/SourceReliance.lean` · `13 Route` · `26 emit` · `31 repertoire`
> `I/RetrospectiveBinding.lean` · `33 receive` · `38 observe` · `46 routes` · `55 bindingView` · `123 prior_naming_alone_leaves_both_forms_unresolved` · `127 late_calibration_is_acquired_without_new_naming` · `132 late_calibration_changes_both_bindings`
> `I/RetrospectiveBinding.lean` · `136 retrospective_bindings_read_every_finite_sequence` · `145 retrospective_evidence_enters_compositional_use` · `155 acquired_reinterpretation_reaches_actual_response` · `160 actual_history_preserves_prior_learning` · `166 retained_interpretation_can_exceed_execution_support` · `170 calibration_without_retained_naming_cannot_bind` · `173 partial_calibration_preserves_binding_uncertainty` · `180 channel_identity_matters_to_later_binding`
> `I/RetrospectiveBinding.lean` · `189 inherited_omitted_route_can_make_reinterpretation_wrong` · `195 later_challenge_suspends_without_deleting_the_old_packet` · `206 backward_transfer_can_fail_after_a_real_route_change` · `210 packet_and_later_calibration_do_not_reveal_the_past_route`

这里有了重读，**旧话失传后独立再发现**仍需别的证据。接收时已经按词形给包，候选传递方式、校准协议和容许的故障已给定。第 55 行从包重建解释时，在这份视图里用包派生的记录覆盖原记录，统一标成来源 0，并清空排除表。重建后若再按这个编号排除，就会整批排除。包里的报告仍在。不能默认下面逐个排除来源的能力也继承了下来。

<a id="word"></a>
## 还没有词，如何知道什么算一个词？

先看两段声音。每种声音出现次数相同，顺序不同。读者从相邻经历计数，某音之后超过半数的已记相邻转移指向另一音时，就把它们连在一起。两段材料得到不同切分，其中一段连同一句话都读不出。这条固定的学习规则既能学出一种可推广的切分，也会把本该分开的单位误粘在一起。

在构造的训练经历中，学成的连接关系可以正确切分**任意长度的规定编码串**。另一个构造只换了先问哪句话。两次都从 `narrow 28` 起步，尚可再收十个位置。给它 `c d a b c d`，解析失败，触发更多接触，随后能执行。给它已经识别的 `a b`，就停在原处。第 100 行只看这一回解析有没有失败，触发规则和额外材料都由外面给定。

**原件保留了一次预期落空。** `broadened 19` 还读不出这句话。原以为 `broadened 21` 也不行，结果它已经能读出这一句，却不能执行，另一句 `c d c d` 仍读不出。这一支十个位置只收入七个，余量已经用尽。再给读不出的那一句，即使触发扩取也留不下新观察。前面有余力却没触发，这里触发了也无力再接触。

> `I/AcquiredSegmentation.lean` · `34 bond` · `37 chunks` · `83 receive` · `89 expose` · `100 broadenAfterFailure` · `118 insufficient_reception_keeps_actual_record` · `165 narrow` · `166 broadened`
> `I/AcquiredSegmentation.lean` · `168 actual_exposure_forms_the_grouping_relation` · `172 learned_grouping_transfers_to_every_word_sequence` · `180 acquired_segmentation_enters_message_assembly` · `197 exact_whole_history_account` · `201 grouped_message_can_lack_execution_support`
> `I/AcquiredSegmentation.lean` · `211 equal_event_frequencies_do_not_identify_grouping` · `214 encounter_relations_change_grouping_and_use` · `218 diagnostic_failure_changes_further_acquisition` · `224 recognized_message_does_not_trigger_broadening` · `227 insufficient_further_acquisition_keeps_a_prefix` · `233 partial_experience_can_parse_one_form_without_general_grouping` · `241 recurrence_can_join_across_the_intended_units`

**切分之后还没有指称。** 这两份原件有实际调用。登记一次相遇时会先用已有的连接关系切分，恰好只得到一段才把当时可能的指称记下。两次同样的歧义不会自己变清楚。不同相遇可以排除不同解释，最后能读出任意已编码的词表。候选意义仍须先给。

有一支首次只给了错误候选 `[p1]`，于是得到错误的唯一解释。补入冲突记录，暂时无法解释。五条记录原样保留，排除来源 9 恢复执行，反过来排除来源 0 则保留错误。**模型演示了改变采信的后果。该排除谁，是交给模型的另一项判断。**

> `I/AcquiredBinding.lean` · `87 encounter` · `100 excludeSource` · `133 interpret` · `137 execute` · `154 segmentation_without_binding_cannot_interpret` · `162 actual_encounters_acquire_both_bindings` · `165 learned_bindings_decode_every_encoded_sequence` · `173 acquired_binding_and_grouping_compose` · `191 interpretation_can_outlast_affordable_execution`
> `I/AcquiredBinding.lean` · `197 repeated_ambiguity_does_not_resolve_reference` · `205 omitted_target_can_produce_a_wrong_unique_binding` · `209 contrary_encounters_suspend_instead_of_silently_relabeling` · `214 corrected_admission_repairs_use_without_erasing_history` · `219 excluding_the_sound_encounters_preserves_the_wrong_binding` · `227 supplied_repertoire_can_exclude_the_intended_content` · `231 failed_grouping_prevents_binding_record_formation`

<a id="revision"></a>
## 有了怀疑，为什么还会有下一次真实观察？

另一个原件让完整试验失败，原来的适用判断随之改变，提出回查。这里值得沿用的是配对比较。试验记录、修订后的掩码、适用判断、提议和到这一刻的收支都保持相同，只拦下提议的激活。正常一支据此发出命令、提出质疑、再次接触并改诊断，另一支保留本次失败的记录和修订后的掩码，未激活回查，因而没有得到新答复，诊断仍是未观测。

复核有时揭开两种方法在当地的差异，有时推翻旧报告。若新接触本身出了错，同一个复核程序又可能误诊。实际拿到证据与证据可信，要分别追查。这里有一组指定的原过程、试验和诊断规则。

> `F/mathematical-abstraction/acquisition/feedback/calibration-revision/formal/CalibrationRevision.lean` · `388 full_failure_revises_application_and_selects_real_inquiry` · `396 actual_funded_recheck_discloses_local_mismatch` · `404 actual_funded_recheck_can_contradict_the_old_report` · `411 matched_clamp_preserves_full_evidence_revision_and_proposal` · `420 clamped_history_does_not_acquire_the_fresh_reply` · `426 supported_tested_prediction_does_not_claim_global_calibration` · `436 corrupted_fresh_contact_can_falsify_the_diagnosis`

这个比较可接到今天的[异议与复核](../correction-handoff/README.zh.md#why)。给定同一份证据，统一复核与原安排在 770 次和另 272 次比较中同答。若有人没有机会让提议生效，这份证据还会出现吗？另一种做法可能根本不再问原来的问题。两件事都不能用“证据相同”预先消掉。

<a id="use"></a>
## 取证得到了判断，后来那一步用到了它吗？

左右两道门都要开才能通过。起初一边堵着，只够选一边开一次。若开了本来就通的那边，支撑也照样耗掉。

旧例从左堵开始。备好参照，读参照，读目标，作判断，得出左边未通。打开左边以后，旧判断还在，已经过期。重做这四步，得出左边开了，再通过。两次取证确实取得不同的正确判断，指定的整串至少要有八份燃料。在原记录有效且判断属于当前这一代时，否定判断排除直接通过。肯定判断还须右边也开、尚未通过，才有直接通过这一步。只要上次参照读数仍属当前这一代，记录有效，原件另有只用两份燃料的重判，重读目标再作判断。开门会使代号改变，不能沿用开门前的旧参照读数。

**已经备好的参照物还在。** 旧律开门时保留了 `standard`。从原例开门后实际到达的状态出发，重新读参照，再接上第 291 行的两步。这样[只用三份就重新得到有效的肯定判断](UseCheck.lean#L227)。通过以后，除了还剩一份燃料，其余各项与原例终点完全相同。原证的八份下界只管指定动作串。这次证得另一条路，未比较所有别的走法。

> `L/deeper/ExplanatoryInquiry.lean` · `34 Step` · `61 Valid` · `131 valid_trace` · `144 current_judgment_correct` · `152 current_positive_allows_pass` · `179 acquisition` · `184 acquisition_realized` · `199 acquired_record_exact` · `234 acquisition_requires_four`
> `L/deeper/ExplanatoryInquiry.lean` · `246 current_negative_blocks_pass` · `260 stale_reference_blocks_judgment` · `283 acquisition_repairs_records` · `291 reference_reuse_realized` · `305 cycleStart` · `312 correctionCycle` · `321 old_negative_retained_but_stale` · `326 cycle_restores_positive` · `330 cycle_realized` · `341 cycle_actual_losses` · `345 correction_cycle_requires_eight` · `390 FaultyStep` · `406 untracked_failure_from_valid_start` · `414 bad_preparation_from_valid_start`
> `L/deeper/ExplanatoryVariation.lean` · `116 GateStep` · `127 leftBlocked` · `128 rightBlocked` · `139 release_left_then_pass` · `143 release_right_then_pass` · `147 release_left_wrong_gate_fails` · `155 release_right_wrong_gate_fails` · `168 release_consumes_support` · `263 probeWord`

**第一问，拿掉判断，还能走原路吗？** 查第 34 行。作判断要查两次读取的代号，开门和通过只查门的状态。[保留任意已完成经历中的门动作](UseCheck.lean#L44)，按同样的顺序从原起点重走，会达到同一个门状态，并保留起初的燃料、判断和两份读数。这里删去了所有非门动作，连通道反转也删去，余下状态没有要求相同。原例可以直接开左边、通过，八份燃料都在，一份判断也没有。支撑仍然耗掉。这是知道走哪条路以后对可行性的复查。

**第二问，还不知道堵在哪边，靠什么选路？** 左堵且通道如实，右堵且通道反转，读左门都得到假。两种处境中，没有一串预先定好的动作能让两边都通过，[即使串内还安排了新的取证](UseCheck.lean#L96)。第一次开门已经必须选对。若允许中途根据新答复改选，问题就变了。

[本次给了一条外部规则](UseCheck.lean#L165)，在第一次四步取证刚结束时读出判断。规则本身只查那一位，不核代号。此处的读取时机保证它还新。左边未通就开左边，左边已通就开右边，然后通过。证明直接用旧证第 283 行给出的记录有效性和第 199 行给出的当代判断，再用第 144 行。两种堵法、通道朝向任意，这一办法都可行，四份燃料就够。这条路没有做开门后的第二次核实，不能回答第二次取证的问题。四份是这个取证串所必需，未证明别的办法都要这么多。

**代号还新，判断也可能错。** 从同一左堵起点出发，给四份燃料。原件第 414 行允许在故障过程中备错参照，产生代号仍新的肯定判断。[将同一条外部规则用在这里](UseCheck.lean#L175)，它先开右边，耗尽唯一支撑。此后即使恢复正常步律，任何有限后续都不能通过。代号再新，也保证不了参照是按原法制备的。第 406 行还有另一种故障，通道暗中反转却没换代号，导致新旧读数混用。这两种错误须分开查。

这次还得到一个双向判据。允许比较任意一族经历，每条到选择处都恰有一边堵、支撑还在、尚未通过。另给可以读取的信息，这个判据不计取得它的过程。只在这里读一次，随后定下整串动作。**能据读数为每条经历选到通路，恰好等于能据读数还原哪一边堵。** 从任一成功办法看它选出的第一项门动作，就能还原。给出还原法，套用原件的两条路径即可。[两个变换](UseCheck.lean#L131)都可以写出来。再调用原来的第 52 行，就得到[同读数必同堵法的充要条件](UseCheck.lean#L145)。这最后一步从不混同推出存在，旧证用了不可计算的选择。要得到能执行的活动，仍须像前面那样给出具体办法。

> `I/KnowledgeCorrespondence.lean` · `17 ExactOn` · `21 Resolves` · `39 decoder` · `44 resolution_admits_decoder` · `52 exact_possible_iff_resolves`

**为什么要限定一边堵着？** 改成只比较左堵与两边原来都通这两种起点。同样开左边再通过，两种起点都能做成，门的终态也相同。即使不给任何区分信息也能选路，却不能还原左门原来的开闭。若再加回右堵，左堵与右堵仍必须分开。旧证第 337 行排除了从门的终态倒推左门原来的开闭。这次用同一对经历[另证了行动前不必分清的反例](UseCheck.lean#L190)。能否据证据为所有起点选路是一个局部问题，不能拿它规定哪些变化才算生成。

> `L/deeper/ExplanatoryVariation.lean` · `328 release_left_erases_old_left` · `333 already_open_probe_also_succeeds` · `337 original_left_from_completed_probe_impossible`

旧过程给了能制备的固定参照、能取两种读数的动作和解码法。这次给了依判断选路的办法。谁发现要比哪两件事，怎样学会把判断接到开门上，仍未由这段经历产生。下一份旧证恰能追到**读法本身怎样写进表里**。

<a id="recipe"></a>
## 校准时用的读法，能从两次接触中做出来吗？

在旧例里，如果装置把要辨认的东西反过来，传信时再反一次，无论按此前记忆怎样选下一条指令，问任意有限次都可以同答，实际所指却始终相反。两边不能共用一个可靠的还原办法。换一种接触，**让两次试验各有一个确知的参照**，结果就变了。

旧证给出二值情形下的完整界限。两个参照的回话不同，恰好可以做出一张把回话还原成输入的表。若相同，任何办法都无法只凭回话还原。只给一个参照，又容许恒定回答，便无法断定能还原。这一结论用到允许恒定回答。就二值而言，若另给一一对应，知道一行也能推知另一行。这是按前提作的推断。

**哪一段已有更一般的原证？** 后来归档的 `RecipeGrounding.lean` 第一行提示追到 `Readout`。那里第 87 行允许任意状态、读数和所问的量。只要两个状态给出相同读数，一个读者能对这两处都答对，恰好等于所问的量在两处相同。取两个输入为假和真、所问为输入自身，就得到上面的同答不能还原。反过来，第 80 行先给每个读数一个能产生它的状态，才在全域构造读法。另有一条更适合这里的原证。第 258、276 行只给有限一列状态、可比较的读数和一个默认答案。沿表找第一项同读数的状态，取它的答案，找不到才用默认值。恰在同读数的列内成员都应同答时，有办法在这一列上全答对。把假和真都列入，问输入自身，就能沿用。怎样拿到参照、接到正确的行并实际使用，还得看原来的过程。

> `B/Readout.lean` · `70 Decodes` · `80 decodes_iff_of_section` · `87 decoder_pair_iff` · `94 no_restore` · `258 firstJudge` · `262 firstJudge_judges` · `276 judges_iff_lumpedOn`
> `F/mathematical-abstraction/acquisition/feedback/recipe-grounding/formal/RecipeGrounding.lean` · `28 generated` · `35 four_distinct_generated_tables` · `38 generated_represents_every_unary_function` · `64 selection_exists_iff_distinct` · `76 actual_selected_decoder_recovers` · `86 equal_reference_replies_preclude_any_decoder` · `95 selected_recovery_iff_possible` · `108 one_reference_cannot_certify_recoverability`
> `F/mathematical-abstraction/acquisition/feedback/recipe-grounding/formal/RecipeGrounding.lean` · `125 equal_observations_equal_adaptive_memory` · `139 compensated_routes_have_equal_observations` · `143 compensated_routes_preserve_real_target_difference` · `155 no_adaptive_unreferenced_reliable_selection` · `169 changed_use_transduction_defeats_calibrated_recipe` · `177 swapped_reference_binding_defeats_selected_recipe`

还要查**谁真正做出了表，谁真的用了它**。两行各选一个输出，语法能表示四种读法。第 201、206 行从两条指定参照记录出发，两次调用未被拦下的 `bind`。成功时只造出两种可逆读法之一。回话相同会使另一行留空并报冲突，这一步可从第 75 行的写入规则核对。第 212、220 行单查解码函数。`rawClamp = false` 时它按回话查所接的线，恰好要读的那一行空着，单把「就绪」写成真也无用。另按第 95 行的定义，`rawClamp = true` 时仍须有该行，却直接交还原始回答。交换参照的指派，或把校准所得用在已经改变的传递关系上，都有出错的原例。指定参照、绑定对象、接线操作和校准与使用时关系相同，仍是前提。在 `mismatchParent` 失配复查这一支，原流程剩 64767。若全部旧工作不减，再加四次各 16384，就差 769。第 232 行从这条耗用假设推出不够，未从任意经历推出都要花这么多。

> `F/mathematical-abstraction/acquisition/feedback/recipe-grounding/formal/RecipeNative.lean` · `63 referenceDatum` · `68 boundReference` · `75 bind` · `90 decoder` · `95 decodeContact` · `111 step` · `201 actual_binder_matches_selected_decoder` · `206 actual_bound_decoder_recovers` · `212 decoding_uses_the_actual_stored_rows` · `220 absent_row_is_not_repaired_by_ready` · `225 inherited_complete_pipeline_account` · `232 old_pipeline_plus_four_reference_surcharges_is_unfunded`

**这三组还保存了逐次尝试的对应证明。** 在 `F/mathematical-abstraction/acquisition/feedback/` 下查各组的 `formal/verification.json`，沿 `generated_fixture` 取生成的 Lean 原件。对照的名字数含同一经历的多步与多项检查。

| 原组 | 保存情形 | 保存的步数 | 计入操作请求的步数 | 对应证明名 | 为什么要留失败 |
|---|---:|---:|---:|---:|---|
| `remaining-dependency` | 28 | 334 | 333 | 446 | `capacity_forty` 的全程来历被否，只检验给定中间状态后的条件 |
| `calibration-revision` | 25 | 263 | 262 | 399 | 包括拒绝、中断和拦下回查的情形 |
| `recipe-grounding` | 33 | 615 | 602 | 800 | 13 个完成却付不起保留校准的耗用，6 个完成且保留（其中两个走原始回答），另有 11 个保留却没定下读法 |

每组的 `formal/FORMAL-NOTES.md` 说明了计数。前两组各另查一次拒绝进入，第三组另查 13 次因条件不满足而拒绝。最后一行只列三组对照。六个「完成且保留」中四个是正例，另两个值得亲自翻原账。

取 `recipe-grounding/results.json` 里的 `mismatch` 和 `old_report_error`，每组把 `_inversion_learned` 与 `_raw_clamped` 配起来。初始设定只改用法。各组 `trace` 从 0 到 12 逐项相同，已接好的两行都是 1、0，刚碰到的信号都是 1。第 13 项操作和耗用相同，**用表读成 0，绕开表仍读成 1**。

- 用表的两条都发起复查，分别发现同一设置下结果不符、旧报告被新观察推翻。最后一次保留没做成。
- 绕开的两条都把试验判成支持原预测，没有复查，诊断仍为未观察，最后却都保留了。两条都不能用来说明新读法帮了忙。另见[在两种来历间比较同一读法](../ROADMAP-2026-12-12.zh.md#which-use)。

> `F/mathematical-abstraction/acquisition/feedback/recipe-grounding/formal/runs/20261006T130141.782312Z/SavedRecipeCorrespondence.lean` · `240 positive_inversion_learned_config` · `324 positive_inversion_learned_saved_run` · `327 positive_inversion_learned_core_trace` · `1999 mismatch_raw_clamped_config` · `2083 mismatch_raw_clamped_saved_run` · `2094 old_report_error_raw_clamped_config` · `2178 old_report_error_raw_clamped_saved_run`

[按回执取原版本](README.zh.md#checks)时要用生成文件旁的 `snapshots/`。同一文件在旧档的普通目录里可能已经改过。例如 `GenerativeCore` 的导入和检查命令，`RecipeGrounding` 第一行的指路注释。[`recipe_sources`](replay.py) 逐份对过原快照和生成文件的哈希，按原快照重编了表中三组对应证明。[单测](test_recovery.py) 另查独立运行回执和实际结果的哈希。保存的操作串能逐步对应，不保证形式上能写出的任意操作串都会由原程序发起。

同一原件的[后续对照](../learning-renewal/TWO-READINGS.zh.md#use-signal)查到，记录里混有已译和未译的数。只许当场多看一个校准时已写好的接线值，便足以把两个原码对齐。若另走复查一途，从给定时点按那份表试到能分开哪怕一对处境，至少还差 847 格才付得起保留。现有记录能否重用，与做一次新接触会不会损掉别的机会，要一起看。

<a id="applicability"></a>
## 所有感官预测仍正确，为什么原先的用法失灵了？

10 月 6 日的另一份工作，已经让一次失败改变下一次真实取用。原来的三拍感知程序预测读数。试验同时反转了物品可取用的条件与读数的方向，两次反转在信号上抵消，读数全对，用法却变了。第一次按旧办法做五步，读数为 1，却一件也没得到。

**从同一次失败分开。** `primary_changed` 和 `primary_reader_clamped` 的配置只差一个干预开关。第一次写入后的整个 `checkpoint` 相同。两边都记下了读数 1、回执 0，剩余解释都是「反向」或「总被挡住」。还有一次取用机会，此时最终保存尚未完成。

| 这次写入怎样参与后来的事 | 第二次做什么 | 两次合计得到 / 损耗 |
|---|---|---|
| 允许拿余下的解释去找分歧 | 重置后不再前进，直接读取 0，实际取到 | 10 / 10 |
| 保留记录，拦下按候选重新选词 | 重置后仍按旧词走五步，又读到 1，仍无所得 | 0 / 20 |

这里的空词并非空等，还有重置、读取、取用和收回执。原感知程序没有改变。读数 0 会让两种解释对有无所得给出不同预期。在第一支，**分辨和取用是同一次行动**。没有第三份材料再验证一次。

> `F/mathematical-abstraction/acquisition/applicability/formal/AcquiredApplicability.lean` · `264 nextEvent` · `287 policyWord`
> `F/mathematical-abstraction/acquisition/applicability/formal/ApplicabilityProofs.lean` · `212 trace_preserves_H` · `294 zero_is_ambiguous` · `296 productive_disagreement` · `299 second_positive_disambiguates` · `301 second_zero_disambiguates` · `304 misleading_receipt_can_remove_true_candidate` · `366 commit_updates_acquired_record` · `389 commit_denied_preserves` · `399 missing_receipt_is_not_zero` · `411 retention_denied_preserves_committed`
> `F/mathematical-abstraction/acquisition/applicability/formal/ApplicabilityProofs.lean` · `427 scan_ambiguous_selects` · `442 scan_ambiguous_skips` · `457 selection_installs_scanned_word` · `469 clamp_preserves_old_word_and_record` · `482 policy_stops_after_first_positive` · `497 policy_reads_acquired_failure` · `514 policy_clamped_failure`
> `F/mathematical-abstraction/acquisition/applicability/formal/ApplicabilityGrounding.lean` · `27 actualUse_calibrated` · `37 extraction_realizes_actualUse` · `48 faithful_physical_update_retains` · `56 first_faithful_physical_update_retains`

回到代码，记录先参与判断是否停止。仍要继续时，`clamp` 选择沿用旧词还是扫描。扫描真正读的是剩余候选和原感知程序的预测。两边没有把记录删掉。不能笼统说成遮住一切记忆。若第一份回执缺失，已消耗一次却没有写入。若错误地回报取到了，程序会提早停下，排除正确解释。即使已经取到并写入，最后保存也可能被打断。

旧证明确给了三种候选、选择次序和两次上限。第 427 行还要求能找到预测为假的位置且负担得起扫描。`ApplicabilityGrounding` 第 37 行把实际取用接到读数时，要求来源还够一份（至少 10）。第 48 行要求正确解释原先在列，感官读数和回执对应同一个原始相位 `raw`，回执如实符合该相位的作用规律，才能沿此证明把正确解释留下。这里学会了在原有解释之间改选，何以自己提出一个原来根本没有的解释，仍要接着查。

**本次重放。** 原件在 `F/mathematical-abstraction/acquisition/applicability/`。读 `PROTOCOL.md`、`results.json`、`formal/README.md` 和 `formal/runs/20261006T090706Z-1791277626988980000/receipt.json`。后者在归档里仍在，但通用原件 `GenerativeCore.lean` 和工具链说明已变更。回到 `c7fca166a4` 才能按当时绑定的路径对齐全部 21 项哈希。`replay.py applicability` 重新执行旧检查程序的投影和内核核对。6 个模块，454 个具名声明逐一查过，均未列公理。65 条保存的后续经历投影与旧档逐字节相同。其中文件单列 17 条具名情形。再把另外 48 条组合按原程序如何结束和实际取得多少交叉来读。

| 结束标记 | 取到 10 | 一无所得 |
|---|---:|---:|
| 完成 | 6 | 10 |
| 缺回执 | 2 | 6 |
| 感知与预测不符 | 0 | 24 |

**两条已经取到的经历，连第一份回执都没能留下。** 反过来，程序说「完成」的 16 条里，有 10 条一无所得。原器物发生的事、它能获知的事、它据以停止的事，可以在一份原账里分开看。这些数不代表自然频率。复核从交接处开始，之前的学习沿用原独立核对，未重新证明整个学习过程，也未重跑原 Python 生产程序。

<a id="arrival"></a>
## 连同最后所得都一样，能知道是哪一次起了作用吗？

**不一定。** ⑤ 在同一份原账的 `grid` 找到了下面两条。行号从 0 算。两边的全部操作和收到的回答（`native_trace`）、第一次更新后的 `checkpoint.controller`、整份 `result` 都各自相同。均先读到 1、收到 0，再读到 0、收到 1。两次合计取得 10，损耗 10。

| 旧账行号 | 实际条件与回信 | 第一次取到 | 第二次取到 |
|---|---|---:|---:|
| 2 | 两个方向都没反转，回执颠倒 | 10 | 0 |
| 18 | 两个方向都反转，回执如实 | 0 | 10 |

查 `checkpoint.physical.transferred` 或逐次查 `account_events` 的 `actual_arrival` 才能分开。另一个开端的第 24、44 行也出现了同样的同答，先后正好倒过来。在原 Python 账里，最后的实得量已重合，`trace` 末项的 `state.physical` 仍在 `tau`、`sigma` 和 `receipt_mode` 三个设置上有区别。这些设置没有出现在操作与回话里。**同一份看起来成功的反馈，容许两种相反的归因。** 只看回话，不能保证学对了用法。

旧证有现成的充要条件。对所有被压成同一份记录的经历，逐一问「实际取到的序列是这一串吗」。每一问都同答，恰好就存在只依赖记录的准确判别（命题意义上的 `decode`，未给读者一套在线程序）。这里用的是关于一整族问题的 `exactSummary_iff_fibers`。

> `B/Kernel/Modal.lean` · `280 ContextEq` · `288 ExactSummary` · `295 exactSummary_iff_fibers`

若手里已有一份有限记录，又能判断两份读数是否相等，另有一条**给出实际读法**的旧证。用同样读数第一次出现时的答案，没见过就给预设值。在所列经历上，存在全部答对的读法，当且仅当任两段同读的经历答案相同。答案可以是整段取得序列。这一构造不需要先知道自己看全了，只保证对所列经历答对。要带到尚未见过的经历，须另说明为什么它们也满足这样的限制。

> `B/Readout.lean` · `242 LumpedOn` · `246 Judges` · `258 firstJudge` · `262 firstJudge_judges` · `276 judges_iff_lumpedOn` · `285 no_judge_of_merged`

本次的 [`arrival_readings`](replay.py) 用 Python 核这条等价式右边。把具名情形和组合共 65 条放在一起，不提供开端名或设置。先按 `account_events` 的实际取得事件算每次取到多少。再按[下一节旧证的读法](#renewal)，让 `transfer_bits` 比较每次打开通路和计入回执操作时的 `physical.transferred`。每次只增加 0 或 10。两种读法逐次相符。所得序列也计尝试次数，零次与试了一次而一无所得分开。

| 读者能看的东西 | 能分成几组 | 组内还有不同实际序列的有几组 |
|---|---:|---:|
| 只有操作和回话 | 16 | 6 |
| 操作和回话，另给完整结果 | 24 | 2 |
| 操作和回话，另给第一次是否真的取到 | 22 | 0 |

所以在**这 65 条**上，只增加一个有两种取值的观察就够，什么也分不开的常量则不够。第三行不需要整份结果。[聚焦检查](test_recovery.py)还用了第 258 行的 `firstJudge` 办法，依次找读数相同的第一条，用它的答案回查 65 条，全部相符。原来分不清的每组中，实际序列只有两种，且首次有无取得恰好相反。若允许相同记录里出现两次都未取到和只在第二次取到，这一位就也分不开。这里把未尝试也记为没有首次取得。这一位来自复核者能看的实际过程。第 18 行去掉分网格时附加的开端标识，与原例 `primary_changed` 的共有字段连同整段 `trace` 都相同。要问换一种决定有没有用，接着查[原先的行动对照](../ROADMAP-2026-12-12.zh.md#which-use)。原接收者能否获得可信的中途观察，或者在没有这份观察时怎样安排新的接触去区别两种来路，是值得接着追的问题。扩大允许的经历，须重新核对。

**还有一份直接研究「在哪一段出了不同」的旧证。** `ModelRevision` 给了两个候选来路。一边在生产时共同出错，另一边按 `base` 产出，仅当局部故障和共同故障同时为真才在记录时翻转后一项。在记录完成后，两者对**所有探测**留下相同读数，包括第 113 行的对照探测 `contrast`。用这个探测，记录后查，两个候选都留下来。若能在写入前看，两种来路各自只剩正确的那一个。候选和两个可选的观察位置都是预先给的。它与上面 65 条是两个试验，不能直接把一个的观察条件移交给另一个。

> `I/ModelRevision.lean` · `113 contrast` · `260 alteredRecording` · `264 recording_alternative_preserves_all_observations` · `269 mechanism_location_requires_another_observation` · `283 stagedObservation` · `289 locate` · `293 recorded_data_retains_two_locations` · `297 intermediate_observation_distinguishes_locations`

<a id="contact"></a>
## 如果原来根本接触不到，能把接触做出来吗？

沿着同一个疑问，另有两份旧证**确实已经接上**。在它们共同使用的三相位过程中，原先的操作都不能把阻断变成开通。加入一次组装，须原有装置承受得起、至少还剩一对备件，结果才是开通并少掉一对。若能承担尝试却没有备件，接触依然被挡住，尝试的耗用已经发生。只沿完成的事件往下走，组装次数不超过开始时的备件对数。

> `I/sufficiency/ContactFormation.lean` · `44 openContact` · `49 finishForm` · `53 form` · `66 process` · `85 form_complete_iff` · `120 form_no_spare_still_draws` · `200 native_trace_retains_contact` · `220 opening_requires_formation` · `253 formations_bounded_by_spares` · `261 formation_changes_aligned_arrival`

接着把同一个 `form x = .complete y` 交给 `FormedContactCycle`。从阻断出发，原先三个相位都没有到达。组装完成，相位没变，三个相位的到达条件却已能取两个值。它们依开关为 001 或 110。`ContactFormation` 第 261 行按真实开关指定同一组对准动作。比较对准后的两个状态，组装前的到达条件为假，组装后的为真。反过来，任一条从阻断到能有两值的完成经历都至少有一次组装。这一步还没证明有余力执行下一次探测。

> `I/sufficiency/FormedContactCycle.lean` · `41 blocked_arrival_one_valued` · `47 open_arrival_is_native_pattern` · `53 native_pattern_inverted_supports_alignment` · `60 formation_supplies_two_valued_arrival` · `76 two_valued_arrival_requires_formation` · `88 reading_independent_of_contact`

**接触开通，传感器却未因此变得更会分辨。** 第 88 行把阻断标志任意换掉，`readBit` 的输出不变。到这里还没有教接收者怎样辨认实际到达，也没有从经历里造出第一对备件。沿同一份端口程序往下找，旧工作已经做出了[这两步](#renewal)。要问接触能否接续形成，另有[新入口与旧入口的原证](GROWTH.zh.md#next)。

<a id="renewal"></a>
## 一次失败怎样改变下一次行动，连开通所需的东西也留下来？

**失败在同一段经历里起了两种作用。** 它留下两次都没有取到的记录，让下一次相遇时做出不同的决定。它还留下可供回收的损耗，让这个决定有条件实行。旧档里有一份从没有记录、没有备件开始的实际执行证明。

| 同一段经历 | 看到什么，做了什么 | 发生了什么 |
|---|---|---|
| 第一次相遇 | 没有旧记录，不组装。重置、试一次、推进两次、再试一次 | 通路堵塞，两次都没有转移。来源从 40 降至 20，累计损耗 20 |
| 回收一次 | 支持条件满足，累计损耗足以支持下一对备件 | 有了第一对备件。留下的两次读数仍在 |
| 第二次相遇 | 读上次两个「没取到」，用这对备件组装，再做同一组探测 | 这次先取到 10，再取到 0。更新后的记录使下次选择变成不组装。累计损耗 30，来源用尽 |

这里看的是**转移量有没有增加**。在端口完好、规定探询完成时，把每次回执与那一次探测前后转移量是否增加作比较，便能知道回执有没有颠倒。两个读数都假，恰好表示阻断。开通后，第一次有无转移还分出了方向。若只看回执，把开通时的方向与回执同时反转，任一输出的回执都不变。上面[65 条记录](#arrival)实际借用了第 70 行的读法。两套程序共享这一步的前提，尚未证明两套程序的接收者享有同样的观察。

> `I/sufficiency/AcquiredContact.lean` · `58 recordBit` · `70 record_reads_arrival` · `101 Inquiry.reading` · `114 inquiry_reveals` · `149 inquiry_calibrates_receipt` · `169 decision_identifies_contact` · `177 open_inquiry_reveals_inversion` · `185 blocked_hides_inversion` · `205 receipts_confound_inversions` · `211 inquiry_needs_two_packets`

**决定是谁作的？** 单看 `acquiredHistory`，组装已经写进动作表。`revising_loop` 多做了一步。两次相遇和中间的回收仍由研究者安排，组装与否却由 `portOrg.select` 读取留下的记录决定，它忽略当下传入的真实方向和阻断状态。把这条经历展开，恰是先前那张动作表。在可产生的读数上，若要求恰在阻断时组装，判法就是这一种。只看指定的一路不够，重置坏了也有两种相反情形留下完全相同的读数。判准、记录装置和恢复方法怎样形成，仍要另找经历。

> `I/sufficiency/AcquiredContact.lean` · `230 acquiredHistory` · `234 acquiredStart` · `242 acquired_loop`
> `I/sufficiency/PortValuation.lean` · `37 portOrg`
> `I/sufficiency/RevisingPort.lean` · `97 revising` · `327 Accurate` · `329 accurate_selects_blocked` · `511 revisingHistory` · `518 revising_loop` · `542 decision_rule_unique` · `564 one_output_cannot_decide` · `593 broken_reset_cannot_decide`

**开通后还能留下什么？** 在展开后的同一段经历末尾再回收一次，旧证给出通路已开、备件一对、维持余量从 400000 变成 776798，来源仍为零。实际转移的 10 和由此得到的 655360 份支持，分记在两个量里。回收按累计损耗够不够 `10 × (已回收对数 + 1)` 计算。第一次相遇已有 20，够支持两对的损耗要求。因此不能把第二对单独归功于最后一次失败。若要求每一对都由不同的失败作依据、只要能承担回收操作就能从尚未用过的每次失败回收一对，原程序每次失败损耗 10 的规定唯一确定了这个比率。

> `e40ae55936:I/sufficiency/FormationClosure.lean` · `150 recover_complete_iff`
> `I/sufficiency/RecoveryQuantum.lean` · `215 PairsBackedAt` · `221 EachFailureRecoverableAt` · `272 rate_determined`
> `I/sufficiency/PortDirectRenewal.lean` · `201 acquired_condition_regeneration`

**失败是开通的必要条件吗？** 旧证先问组装。起点能承担一次操作，累计损耗和回收数均为零。此后每一段完成经历都满足 `10 × 组装次数 ≤ 末尾累计损耗`，**当且仅当起初没有备件**。带来一对，就有不用先失败便能组装的经历。对这个起点而言，先前在哪里得到它，当前这段过程没有回答。

把起点再限定为**原来阻断**，在可单独组装的过程 `FormationClosure.process` 中，可以只问通路。本次把第 199 行的保持证明交给第 81 行的通则，开通至少须组装一次。由此和原来的备件判据得到[精确的开通条件](PortCheck.lean#L18)。**每一条从这里走到开通的完成经历末尾都至少损耗 10，当且仅当起初没有备件。** 有一对就能直接组装。没有时，结论也允许根本到不了开通。要证真能开通，还须给上面那样的一段经历。

> `I/sufficiency/StartingStock.lean` · `60 inherited_pair_forms_unbacked` · `68 FormationsBackedFrom` · `72 backing_iff_empty_stock`
> `e40ae55936:I/sufficiency/FormationClosure.lean` · `81 change_requires_formation` · `179 formPort_complete_iff` · `199 activity_retains_contact` · `212 class_change_requires_formation` · `315 formations_backed_by_failures`

以下三个问题的起点不同。

- **从头做到这一步至少要有什么？** 另一条较短的经历从 `startWith` 的相位 0、方向未反转、`live = 0` 等固定设置出发，推进两次、试、回收、组装、再试。要按**这六个指定动作**走完，初始余量 114702 和来源 20 都是必需的，同时取到这两数便做得成。各少一格的原例都停了。没有在所有可行路径中求最小值，这个下界也不能移给上表。另有已开通却没有来源、下一次探测停住的原例。
- **做成之后能再做吗？** 对已开通、重置完好、旧回收有据、容量足够的端口，初始余量够八次耗用、八次耗用不超过 655360、来源至少为 `20 × n`，就能逐轮从上一轮所到状态接做，共做 `n` 轮探询与回收。备件多出 `n` 对，余量不减，来源少掉 `20 × n`。这几轮一直沿用已开的通路。若原先阻断且已有一对备件，重置完好、旧回收有据、容量足够、来源至少 20、初始余量够九次耗用，就能先组装再做一轮，补回这一对。此时余量不减当且仅当九次耗用不超过 655360。
- **能从一个有限起点一直相遇吗？** 回到上表的 `revising` 的任意完成经历中，`20 × 相遇次数 + 末尾来源 ≤ 开始来源`。有份实例把开始来源改成 100，后面三次相遇没有再回收。五次相遇后余量增至 2415158，判断仍准确，来源却已用尽，手上也没有备件。这条界来自每次相遇都固定做两次探测，且没有动作能再生这个来源。再加上开通、重置完好、记录准确、容量足够、初始余量够七次耗用、七次耗用不超过 655360，第 485 行给出充要条件。存在恰有 `n` 次相遇的经历，当且仅当开始来源至少为 `20 × n`。这里不要求每次相遇另做一次回收，也没说随便怎么走都能做到。换一种相遇、让别的活动接手或让原来的探测不再必要，都要另查。

还有两份容易漏掉的失败对照。按第 152 行的短经历，两个起点同样回收、组装、转移了 10。一边新增的支持够支付整段，另一边连组装那一次耗用也不够。两边初始余量与 `live` 同时不同。第 216 行的开通实例则在同一处境里，探询七次耗用能由所得抵销，加上第八次的回收，虽多了一对备件，余量反而下降。

> `e40ae55936:I/sufficiency/FormationClosure.lean` · `479 failure_opens_contact`
> `I/sufficiency/StartingStock.lean` · `288 startWith` · `345 history_split` · `350 history_needs` · `377 least_starting_stock`
> `I/sufficiency/PortRenewalBoundary.lean` · `121 empty_source_opens_without_arrival` · `149 recoveredStart` · `152 recoveredHistory` · `157 recovery_backed_low_overhead` · `172 recovery_backed_high_overhead_shortfall`
> `I/sufficiency/PortDirectRenewal.lean` · `49 renewalEvents` · `54 Ready` · `63 Regenerates` · `80 inquiry_recovers_pair` · `118 regeneration_replenishes_iff` · `140 finite_material_regeneration` · `170 formation_regenerates_its_pair` · `216 held_only_adequacy_does_not_cover_recovery`
> `I/sufficiency/PortRenewalLawClosure.lean` · `433 encounter_source_deadline` · `485 finite_encounter_horizon` · `591 no_unbounded_encounters_from_one_start` · `601 replenishingExampleStart` · `604 replenishingExampleHistory` · `610 actual_acquisition_and_replenishment`

[重放 `readings`](README.zh.md#checks) 使用两份端口回执各自的原版本。此处引的端口源码与它们逐字相符，另标了版本的按该版本取。往下追时，先分开一项活动能否做出一个条件、它是否还需要这个条件、后来谁能用得上。

<a id="correspondence"></a>
## 两份都在讲接续的证明，哪一步不能直接接？

另一份旧模型 `ChannelLaw` 让支撑活动的每个单位随时间老去。新形成的每一项，都须在这一拍老去之后仍有旧单位支持它。旧稿有两种过程。`channelProcess` 查每一拍的变化、收支和新生支撑，`renewingProcess` 还要求开拍时至少有一个活单位。前两条反例用前者。把上面的端口只按通路开闭来翻译，会先丢掉一件事。

- **从阻断到开通。** 若把阻断一律译成一个单位也没有，就不能把实际完成的那次组装译成一次新生。原例即使阻断仍有条件组装。对允许单独组装的 `Port`，另有一条带前提的反例。若单位表只由方向与阻断决定，在能承担一次普通读取时（第 57 行），要求这次读取对应一拍且不伴随新生。读取不会改变这两项。只要对应的单位中还有活的，走一拍就会老去，前后的单位表不可能相同。若允许读取本身生出新的单位，或读取不走抽象的一拍，须另查。
- **从抽象回到行动。** 第 529 行改用带记忆的 `Revising`。它能做原生操作、回收、相遇，只有相遇时才可能决定组装。要求译出的余量等于实际余量。`channelProcess` 总允许这一拍不添新单位、余量也不减。端口的来源一旦用尽，任何实际完成的一步都会降低余量。此时找不到一步与之对应。

**若让原过程走零步或许多步，能不能接住这记不添单位又保留余量的抽象拍？** 五次相遇以后，来源用尽、余量 2415158。本次把 `WholePortContinuation` 第 181 行的整段耗用界用于从这里再走的任意一段。给定这段的动作串，能译到抽象那一拍所给的终点，**当且仅当走了零步，且起初译出的单位表已经为空**。空表时停在原地就恰好对应。若要求 `renewingProcess`，空表已经失去开拍的条件。有活单位时，连零步也对不上。非空的一段必减余量，零步则要求老去前后整张表相同，连已过期的单位也会在这一拍被移除。见[任意耗尽状态与实际到达的例子](PortCheck.lean#L70)。这只检查保留余量时这一拍的两个端点。

旧证还给出了从端口一步译到 `channelProcess` 的正向充要检查。给定保留余量的译法、`Revising` 实际走的一步和拟议的新生清单，逐项查老去和添新的结果、全部新生的支撑关系，以及「新生耗用加实际所得」是否不超过「实际耗用加旧单位可提供的上限」。三个条件齐备，这一步恰好能译过去。后一个不等式本身不能造出前两项。第 549 行只检验单步，容许新生耗用为零，也没有要求能从译文认出原来的阻断、备件或来源。要再往前，得说明通路尚未打开时，是哪些活动一直在支撑回收，回收所得的备件和这次留下的读数又怎样改变下一次组装和开通。

**每次新生都有代价，能保证译文里的新生确实发生了吗？** 这里有个本次核出的[反例](PortCheck.lean#L128)。用同一套规则，把所有端口状态的余量照录，支撑单位永远只写两个，分别还剩一拍和两拍。每一步第一个消失，第二个老去一拍并支持补入一个新的两拍单位。新生消耗一格。每个旧单位的供应上限给成 655360。无论实际是读取、回收还是相遇，译文都写成相同的一次新生。

为什么这套译法连整段都能通过？每个实际事件最多消耗 20 份来源。旧证明给出「余量加 65536 倍来源」严格下降。所以末尾余量加一，至多等于原余量加 1310720。恰好符合上述两份供应上限之和。这样就能把**任意完成的有限经历**逐步译成每一拍都有存活单位、每一拍都有新生的经历。供应上限是译法给的，未从端口里取得。

在任一译出的状态，余量不变也能按同一规则再走，永远如此。原过程第 192 行却已经排除无限执行。[更一般地](PortCheck.lean#L117)，只要一拍前后单位表相同、余量不减，而且这一拍在 `renewingProcess` 中成立，原来那份新生清单就能在终点一次次复用。余量只设上限，使上升的一步在终点也可以按余量不变来重复。即使每次都把供应上限用尽，按这套译法每拍增加 1310719 格，仍可不断走下去。关键在于表中的两个单位每拍都能再供给，译文里没有一个会随之耗尽的来源。

**真走到停下，会差在哪一步？** 五次相遇之后还能走。来源既已用尽，再也不能探测或完成相遇。沿[原步律](PortCheck.lean#L203)，余下每个能完成的事件恰好消耗一次，单次耗用不再改变。容量足够时，反复读取可以用满全部次数。把这个界用在[五次相遇到达的状态](PortCheck.lean#L239)，余量 2415158，每步耗用 16386，至多还能走 147 步。读取 147 次确实可达，剩 6416。此时再也没有任何事件能完成。`clock` 与 `dial` 这套译法照录了 6416，仍准许同一拍。它在一个实际到达的终点连有没有下一步也答错了。若另把耗尽且付不起下一步的状态译成空表，`renewingProcess` 就不能在这里开拍。别的译法须另查。

> `L/conditional/renewal/RenewalAccounting.lean` · `41 ChannelLaw` · `50 aged` · `61 opened` · `71 formation` · `141 channelProcess` · `148 Live` · `151 renewingProcess`
> `I/sufficiency/PortRenewalLawClosure.lean` · `25 no_channel_birth_from_empty` · `34 live_tokens_do_not_stand_still` · `46 no_contact_only_formation_map` · `57 read_port_step` · `65 no_contact_invariant_live_map` · `95 native_step_amounts` · `210 encounter_source_exact` · `504 channel_permits_reserve_preserving_tick` · `515 exhausted_revising_step_lowers_held` · `529 no_exact_channel_tick_lift_at_exhaustion` · `549 channel_step_iff_actual_requirements` · `574 channel_forward_of_actual_cover`
> `I/sufficiency/WholePortContinuation.lean` · `166 revising_lowers_potential` · `181 revising_history_length` · `192 revising_cannot_continue_indefinitely`
> `I/sufficiency/StartingStock.lean` · `102 step_covered` · `118 sensing_shape`
> `2aeecaeddb:I/sufficiency/FormationDraw.lean` · `284 closure_step_keeps_amount`

<a id="signal"></a>
## 信号可以组合，谁先发现要这样组合？

旧数学里找回了三种不同的操作，足以省掉一批重复构造。

1. 已知作用规律，取同一动作之后的旧读数和该次消耗，合成一个新读数。原来同读的两个状态只要在这两个量之一分开，就有可区分的新读法。这个构造直接用状态和已给的作用规律，合成所用动作与探测开销也由外部给定。通用纠错定理所分开的两状态须在初始相容集里。还要求旧读法有同读而无共同行动可接受的状态对、最坏负担严格降低、初余量足以同时覆盖底线、探测消耗及细分后的最坏负担，新读法下的策略对整个状态域都可接受。第 298 行的前两项是一般分开结论，后两项在指定的 `cogTensionPlant` 上开启纠错。
2. 四种可能状态的异或例里，两个信号单独用都没有改善最坏负担，只接受单次改善的选择器会拒绝两者。把读数配起来可以分出四类。在每次探测耗用 1 的版本中，只看一步的最优界为 4，允许两步则为 2，且没有符合条件的两步办法能压到 1。
3. 第 417 行的前两项把分开条件推广到一段动作，闭环开启纠错那一项只就 `delayedTrapPlant` 举证。例中，给状态 0 和 1 做一次 `false`，读数相同。连续两次 `false`，第二次的消耗才分开。**若第一次就改用 `true` 呢？** 按第 387–400 行，状态 0、1、2 的消耗分别是 1、0、0，已经能区分需要不同反应的两组。旧证没有说所有单步探测都不够。换探测与延长经历是两种改变，这里也没有证明前者在任一处境下都负担得起。

三处闭环用的都是预先合成、再传进去的单元素探针表。轨迹签名按状态和已知转移计算，不等于实际依次做了那些动作、付出了各步耗用。以上能说明有怎样的区分，离解释如何自行发现并采用它还差一步。

> `G/CoreComposition.lean` · `118 synthesizeResidualProbe` · `122 synthesizeResidualProbe_separates` · `311 universal_residual_synthesis_opens_correction`
> `G/CoreWitnesses.lean` · `52 xor_greedy_single_probe_stalls`
> `G/RefinedReadingPartitions.lean` · `293 synthesizeInteractionProbe` · `298 endogenous_residual_synthesis_splits_without_probe_bank` · `340 interaction_synthesis_escapes_xor_stall_and_opens_correction` · `378 delayedTrapPlant` · `407 pDelayed1` · `408 pDelayed2` · `412 delayedAcceptable` · `417 multi_step_trajectory_synthesis_resolves_delayed_trap`

[重读](#again)、[划词](#word)和[复查](#revision)用 [replay.py](replay.py) 的 `words feedback` 两组重编过原件。本节按归档声明、定义与见证回读。要查活动怎样维持改变学法的部件，可接回[旧更新器、读者与学习经历](../LEARNING-TO-KEEP-LEARNING-2026-12-13.zh.md#abilities)。这些结果各有来历，尚未见同一个过程从没有这些候选与读者的相遇一路长到上述全部能力。
