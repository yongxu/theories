# 哪些改变以后，旧结论还能用？

[原证入口与简写](README.zh.md#lookup) · [早先的理、验与防火墙](../LI-AND-YAN-2026-12-12.zh.md#change) · [当前综合](../ROADMAP-2026-12-12.zh.md#synthesis)

给定作用规律后可以证明哪些差别保留下来。处境是否仍满足这些前提，要另找证据。值得回收的是能使我们改变解释的那些正反例。

<a id="outside"></a>
## 一直在做同一件好事，后来受影响的一方还在吗？

旧证把两段经历摆在一起。同样的上游起点和外部信号，任意这样的上游行动者看到的自身变化、内部状态和作出的行动都可以逐拍一样。具体例子里，一边的下游始终为 1，另一边第一步就到了 0。第 738 行把行动者取名 `chainAcquiredMech`。实际给它的初值已让它选「保护」，以后的更新始终保留该值。这一例考察一种已经给定的行动倾向能造成什么，不能说明它如何学来。

这里有两个原因，改变它们的时机不同。第 797 行比较上游的整段经历。若下游能改变返回的信号，逐拍相同就要重新查。第 754 行却只需要看**第一步**。只有「保护」和「自取」两种行动，不能先试探。给定这类办法、干扰和起点，第一次行动必使其中一边归零。原规律又规定一旦归零，无论后来做什么都保持零。即使从第二步才得到分辨的线索，也挽回不了这一边。若想改变这一结论，应查首次行动之前能知道什么，或归零以后还有没有别的路。接回[谁还能够让我们改口](../SHENGSHENG-2026-12-13.zh.md#concern)。

> `B/DownstreamConcernAndMediatedReturn.lean` · `738 chainAcquiredMech` · `744 chainDownstreamExt_zero_absorbing` · `754 reversed_efficacy_one_twin_zero_after_first` · `797 same_act_twins_opposite_downstream`

<a id="scale"></a>
## 换一种尺度，还能看见谁失去了什么？

**概率可以沿着关系传过去。** 一个四状态例把行动后的变化和停在原地分别赋予 3/4、1/4 的概率。第 762 行把一次测量精确接到指定的少数方受损事件的概率。若事前把 FF 和 FT 合成同一读数，事后要解出的数一个是 3/4、一个是 1/4。不存在处处答对的解码。这里的事件、转移和概率是给定的，换一个世界仍要[辨认因果](../LI-AND-YAN-2026-12-12.zh.md#causal)。

> `L/concern-emergence/OpenConcern/CrossLayerCondensation.lean` · `204 lazyStepKernel` · `665 w3Label` · `668 w3LabelStep` · `762 w3_minority_harm_trace` · `772 w3_merge_ff_ft_breaks_trace`

**什么情况下可以放心合并？** 另一个定理要求有限表覆盖整个状态域，分组关系确是等价关系。同组的任一状态若能走一步，换成同组的其他状态也能作同一动作，并到达同组的后继。于是路径既能向上投影，又能从任一代表向下实现。对按组定义的目标，细看和粗看得到完全一样的判断。

> 从起点任意走到一处，对每个指定目标，仍有某段经历能达到它。

每个目标可以走不同的路。这里还没要求一套策略保证所有未来，也没有证明目标从哪里来。对照[公共承诺](PUBLIC.zh.md#history)和[一次结题改变谁还能行动](CHANGE.zh.md#choice)。

> `C/ReflectiveCaptureAndOpenFutureOpenFuture.lean` · `22 OpenFuture`
> `L/open-ontology/OpenOntology/ScaleCondensationTheory.lean` · `507 MicroConstant` · `511 condensedProcess`
> `L/concern-emergence/OpenConcern/CrossLayerCondensation.lean` · `791 openFuture_condensation_iff` · `824 w3_affordable_observation_decodes_open_futures`

<a id="after"></a>
## 以前每个问题都同答，成功以后也能做同样的事吗？

旧证给了两个同样小的过程。只有一种动作。一个走一步就到成功，之后仍能继续。另一个可以等，或者在这一步成功，成功后再也不能动。问一串给定的动作「能不能走完并以成功结束」，两边都恰好接受所有非空串。第二个过程总可以等到最后一步才成功。改问「走一步是否一定成功」或「已经成功以后还能否再动」，立刻分开。要接受这些串而拒绝空串，两种实现都已经达到了状态数和边数的下界。即使只留最小的实现，旧问题也没规定成功以后会发生什么。

> `L/deeper/ExplanatoryMinimalModels.lean` · `31 early` · `36 late` · `74 early_accepts` · `91 late_accepts` · `108 same_complete_language` · `124 two_state_lower_bound` · `188 same_possible_words` · `200 early_all_finish_after_one` · `204 late_not_all_finish_after_one` · `210 successful_continuation_differs` · `219 minimal_mechanism_uniqueness_fails` · `231 any_realizer_needs_two_edges` · `244 early_edges_exact` · `249 late_edges_exact`

**把有限问题问得更细呢？** 从一处可以选任意长的有限倒数，选定了就一步步走到尽头。另一处再多一条永远走得下去的路。这里允许用「下一步可能怎样」、否定和有限合取任意嵌套，没有额外的原子读数。对每个这样问出来的有限问题，都有足够长的倒数能和无限那支同答。两处因此通过完全相同的有限提问，却只有后一处有一条无限经历。第 200 行给的是同一对过程的合证。曾在另一处写成了第 2595 和 2622 行关于分支检验和互模拟的对照。

> `L/deeper/ExplanatoryInfiniteBranches.lean` · `15 step` · `27 depth` · `46 finite_approximates_endless` · `106 roots_same_all_finite_tests` · `149 no_rooted_bisimulation` · `158 countdown_not_successorCompact` · `184 countdown_has_no_infinite_run` · `195 completed_has_infinite_run` · `200 finite_answers_do_not_determine_infinite_realization` · `222 no_finite_test_defines_unbounded_successor` · `229 completed_successorCompact` · `298 completed_not_imageFinite`
> `B/Likeness.lean` · `2571 rest_holds_iff` · `2595 sameBranchingTests` · `2622 not_alike`

旧证也指出何时能补上这一步。对给定状态和动作，如果一族问题每个有限部分都能由某个后继满足，就能找到**同一个后继**满足整族。两边都具备这个性质，全部有限提问同答就等价于后继能够逐步互相匹配、对应处的原子读数也一致。每个动作只有有限多个直接后继是充分条件。上例加上无限那支以后，虽仍有无限多个直接后继，却已满足这个性质。这里第 62、120 行以及上例第 229 行的证明都用到经典推理。旧证第 190、212 行另问同一个过程经过编码以后，一条给定的无限经历能不能从对应的原起点走出来。第 212 行还要求编码准确回答所有这些测试，同答的状态编码相同，原起点也与给定的首个编码相符。逐步选出原状态时用到了选择。

> `L/deeper/ExplanatoryCompactness.lean` · `28 FinitelyRealizable` · `33 SuccessorCompact` · `62 imageFinite_successorCompact` · `82 complete_theory_forces_same` · `92 successor_theory_finitely_realizable` · `101 compact_successor_match` · `109 compact_same_is_bisimulation` · `120 compact_same_iff_bisimilar` · `190 code_run_lifts_of_step_lifts` · `212 compact_code_run_lifts`
> `L/deeper/ExplanatoryUniqueness.lean` · `17 Exact` · `22 Reduced`

<a id="stride"></a>
## 每隔两拍看一次够用，改成三拍呢？

在旧目录里，「步长越大仍然成立」有一条切实的边界。先要有一个投影，细处走指定步数可以投过去，粗处每种走法也能从每个对应起点实现。若把粗处连续 m 步打成一组，细处步长也乘同一个正整数 m，这种对应仍成立。守线通过投影逐点一致时，两边在**各自分组端点上**的持续守线判断相同。没有推出组内每步也都守线。

> `L/scale-renormalization/ScaleRenormalization/StrideDivisibilityBoundary.lean` · `74 rgBlock` · `100 rg_divisibility_preserves_exactLifting` · `127 rg_divisibility_preserves_gfp_viability`

第 332 行的例子每拍交换两位，只读第二位。`(真, 真)` 和 `(假, 真)` 起初都读到真。任意正偶数步后都回到原位。任意奇数步后，前者仍读真，后者读假。若只问在分组端点上是否始终为真，偶数步时这一个读数就够，奇数步时没有任何只读它的准确判断。**增大步长和按整倍数成组是两件事。** 这也有别于[按计数分段](ORIGINS.zh.md#counting)，那里仍逐步看，改的是怎样认作同一件事。

> `L/scale-renormalization/ScaleRenormalization/StrideDivisibilityBoundary.lean` · `332 parityNext` · `338 parityProj` · `341 parityGuard` · `391 parity_even_stride_exactLifting` · `416 parity_odd_stride_no_macro_cert` · `463 stride_monotonicity_complete_boundary`

**换尺度时，连哪一刻是开头也可能换了。** 另一份旧证允许尺度往两边无限延伸。若每次细化都把零时刻送到零时刻，第 338 行给出从零时刻起的区间里下降次数的上界。它要求给定 `StandingCensus`，且区间内每拍有 `¬¬ RunsDown`。上界取零层零时刻按初刻名单算得的存量，随该名单而变。放开起点对齐，原件给出一座固定的层塔，对任意候选上界 B，都能选一层和相应的清点，在 B + 1 步内超过 B。这里变的是层和清点，未说同一层同一初额可以无限下降。具体上界和反例的前提见第 338、574 行，第 602 行的合取只带走其中一部分。同样，上一个例子的任意奇数步见第 416 行，汇总的第 463 行只点出步长三。

> `L/scale-renormalization/ScaleRenormalization/BilateralTower.lean` · `293 OriginAligned` · `338 origin_aligned_global_change_ceiling` · `574 unaligned_bilateral_no_global_ceiling` · `602 bilateral_tower_complete_boundary`

**只能近似地测量呢？** 若每次交接的误差满足 `E(k+1) ≤ a(k) E(k) + b(k)` 且倍率非负，每一步新添的偏差只受它以后的倍率放大。把初始误差和逐步新增的偏差分别乘上以后的倍率，再相加，就是原证的上界。还能构造逐步取等的递推。若实际读数误差在此界内、读数超过底线至少这么多，才可据这个估计保证真值不低于底线。共享流入的计算另要求每一份已分配的流入加起来不超总额。定理没有替观察者取得量具、误差界或分配权。

> `L/concern-emergence/OpenConcern/MeasuredHandoffs.lean` · `41 MeasuredReserveHandoff` · `49 MeasuredReserveHandoff.floor_and_balance` · `157 SlackConcernPullback.shared_inflow_balance` · `169 reserve_inflation_rejected` · `175 reserveErrorBound` · `181 measured_error_tube` · `188 measured_error_tube_attained` · `203 measured_handoff_product_floor` · `214 measured_handoff_invariant_radius`

<a id="continuous"></a>
## 所有选项都还在，怎么人人反倒失去了什么？

这里不用把人的选择限于甲、乙。任意有限人数 N ≥ 2，每个人都能在实区间 [0, M] 取量。给定正常数 R、c，公共余量是 R 减去总取量的 c 倍。个人所得等于自己的取量乘以公共余量。比较的是纯策略纳什均衡。

令 `q = R/(2cN)`，`p = R/(c(N+1))`。当 `q ≤ M₁ < p`，再把上界提高到任意 `M₂ > M₁`，旧可选项一个没少。唯一均衡却从每人取 M₁，变成每人取 M₂ 和 p 中较小的那个。每个人的均衡所得严格下降，公共余量也下降。反过来，若各人的所得只取决于自己的动作、两端均衡都存在，单纯扩选不会有这种下降。

> `L/item12-scope-phase-boundary/Item12ScopePhaseBoundary/ContinuousNonBinaryCourseMenus.lean` · `82 sharedPoolReserve` · `86 sharedPoolReturn` · `90 ContPureNash` · `94 xOpt` · `98 xNE` · `324 continuous_menu_widening_nash_obstruction` · `591 continuous_independent_menus_never_drop_nash`

另给一条扣减规则。各人只按自己超过预定 q 的部分，每单位扣减 κ。上界仍严格大于 q 时，人人取 q 成为均衡，**当且仅当** `κ ≥ (N−1)R/(2N)`。第 513 行的更强条件 `κ > (2N−1)R/(2N)` 保证这个均衡唯一，那里没有声称这个更强条件也是必要的。旧证没有给出共同制定扣减规则的过程，也没有证明实际行动会收敛到均衡。

> `L/item12-scope-phase-boundary/Item12ScopePhaseBoundary/ContinuousNonBinaryCourseMenus.lean` · `403 gatedSharedPoolReturn` · `411 continuous_reciprocal_gate_stabilizes_opt_iff` · `513 continuous_reciprocal_gate_unique_viable_nash`

另一份实数权重原件要求先指定哪些项算作「自己的」。如果所有算作「自己的」项的更新方向都有统一正下界，其他项权重始终非负，步长为固定正数，那么对有限多项，最终会形成相应偏好。若某个算作「自己的」项的更新方向始终有一个严格负的上界，偏好性质反会失去。复制选择的结论另要求初始比率为正，两方固定增长因子均为正且前者更大。**权重可以长出来，谁被看成自己仍是输入。** 对照[没有唯一继承者的情形](ORIGINS.zh.md#who)。

> `L/item12-scope-phase-boundary/Item12ScopePhaseBoundary/ContinuousSelfConcernGenesis.lean` · `106 AdaptiveWeightTrajectory` · `114 gradient_weight_linear_lower_bound` · `146 universal_gradient_genesis_of_increasingInOwn` · `172 replicator_selection_generates_self_concern_dominance` · `207 proxy_overpowering_destroys_self_concern_wall`

<a id="defeats"></a>
## 换到旧实验里，哪些预期没有守住？

以下两组是当年的合成试验，和上面的定理没有直接的实例化证明。它们提醒我们，即使事先把「更细地分辨」或「联合起来」列为办法，结果还受具体情形影响。按归档的冻结口径保留判决。

| 原件 | 预先要求 | 档案里的结果 |
|---|---|---|
| 11 月 27 日 `GV-H1-H5` 第 2.3.0 版 | H3 要求 40 次至少 28 次存续，另有差值和显著性要求 | 22 次，对照 0 次。差值和统计门槛达到了，存续门槛没到。H5 的 40 次全失守。保持噪声不变，同时去掉两种隐蔽消耗与同伴模仿加成，存续 27 次，差 1 次。H1、H2、H4 达标 |
| 11 月 27–28 日 `SI-H1-H4` 第 1.0.0 版 | H1、H2、H4 的主方法分别至少达到 85%、85%、65% | 三组的主方法和各自对照均为 0/40。H3 的联用与退出为 40/40 对 0/40，按冻结判分达标。下文给出当时对这个差异的改判 |

**只看终值会漏过一次失守。** GV 的 H4 总体达标。第 5029 号试次第 29 拍却低到了 3.909612，越过底线 4。流入后终值 4.705415，仍判失守。`sim_core.py` 第 436–446 行先扣、判失守、再流入，第 1756–1773 行才记终值。`RESULTS.md` 第 24–26 行另记下三次估计的下界高于真值，发生在另外三条高储量记录中。不能把那三次当成这次失守的原因。

**三次判负，报告给了一句相同的解释。** SI 的 `RESULTS.md` 第 14、19、24 行用同一句话解释 H1、H2、H4，却只在 H4 的冻结设置里找到噪声标准差 0.95 与每拍隐蔽消耗 1.15。H1、H2 的噪声标准差分别为 0.2、0.15，隐蔽消耗都为零。保留三项败绩，放下用 H4 的设置解释前两次失败的说法。这项纠偏在当年就有了。

**当时已经追到哪一步？** 11 月 29 日的[改判在今天的台账也有保留](../../../../empirical/TESTS.zh.md#L44)。旧档 `experiments/scale-irreducibility-lab/README.md` 第 12–18 行（见 `20eda3c7dd` 与后续 `ec733848ce`）指出，H1、H2 各自程序给第一层的供给上限都太低，三层每拍至少要用 2.46。H2 的外部流入参数已达 2.6，仍会卡在上送这一步。两项都无法检验哪种提升办法或接口更好。H3 也同时改动了供给和消耗。联用时每方每拍至少得 1.3、耗 1.15。退出时只留自采的一半，每拍耗 1.55，且第 8 拍起一方停止向另一方给付。这个对照没有分离出联用本身的效果。

**这次顺着原程序再查 H4。** 按 `sim.py` 第 125、158–192 行的十进制公式算，H1、H2 主方法的上限分别为 `0.92 × (0.35 × 2.2 + 0.55) = 1.2144` 与 `0.92 × (0.30 × 2.6 + 0.55) = 1.2236`。旧更正中的 1.21、1.22 是近似数。H4 的末层初值 `9 × 0.65³ = 2.471625`，每拍至多收到 1.05，至少用掉 `0.97 + 1.15 = 2.12`，所以即使不受冲击，也撑不过第三次更新。

把 H4 的隐蔽消耗全部拿掉，仍让它每拍都得到最大的探测加成 0.20。三层起初共 12.124125，每拍外来至多 `0.92 × (0.35 × 2 + 0.55 + 0.20) = 1.334`。若三层始终存续，截到零就从未发生，内部转移可以相消。每拍至少净减 `2.46 − 1.334 = 1.126`。十一拍就要减掉 12.386，超过初额。因此就算分辨从一开始就准确，沿这条更新律也到不了 40 拍。

**还有一处更紧的共同限制。** 按原程序的 0、1、2、3 层编号，把末两层合看。即使第一层供给无限，进入第二层的量每拍也至多 1.05，末两层却至少耗 `0.82 + 0.97 = 1.79`。与上面一样，若一直存续，末两层每拍合计至少少 0.74。H1、H2、H4 主方法的这两层初额分别为 6.97125、8.3655、6.274125，分别撑不完 10、12、9 拍。探测读取第 0、3 层，改变的分配发生在从第 0 层往第 1 层。只改进这次分配，改不掉上面这一界限。

**今天据此改变的读法。** 当时的更正已经限制了 H1、H2、H3 的解释。现在 H4 的原归因也要放下。这一败绩本身分不出是噪声遮住隐蔽消耗，还是即使全知也补不上深层消耗。这里的 [test_scale_ceiling](test_recovery.py) 核对冻结源码的哈希，再按人工转录的公式作有理数推算，未运行新的试验，也没有证明浮点实现的一般性质。

归档目录分别为 `experiments/generative-viability-lab/` 与 `experiments/scale-irreducibility-lab/`。两份 `FREEZE-SPEC.json` 与 `8891d52364`、`87d9abebe8` 的原件逐字节相同。各自冻结内容的摘要及所列程序的四份哈希也能对上。第一组 H3 按 `results.json` 的逐条记录复计，第二组据同名文件的汇总。未重跑模拟。第一组 `RESULTS.md` 第 75–78 行还保留前三版的修改原因，不能把不同版本和种子合算。

本页的 Lean 条目按原声明、证明与旧包回执回读。复跑的范围另见[这次核对到哪一层](README.zh.md#checks)。
