# 要共同守住一条线，需要谁看得见什么？

[从原问查起](README.zh.md) · [取回原证与核验记录](README.zh.md#lookup)

这里单独研究一种[已经作出的承诺](../CONTINUITY.zh.md#what-to-recover)。承诺、守线和谁算当事人都已经给出。

两种处境各有可行办法，却在一位决策者眼里看起来相同。他能否只凭自己的观察史作决定？若这次决定又改变下次能读到什么呢？下面的充要条件只用一条观察史。各人分开观察、分开行动时，[下一节](#cost)另有一个充分条件。

<a id="history"></a>
## 一套办法能否应付每种相容的后续？

**固定规则下统一守线的充要条件。** 把所有尚未被经历排除的实际状态放在一起，记作 B。B 中每个状态首先都须守线。对 B 选同一个动作，每个状态都得能执行。走完一步，每个可能的读数各留下一个新的可能状态集。对每个非空的新集合，仍须能这样继续。

在给定的状态、动作、观测、转移和守线下，起初的 B 属于这样可持续的最大一族，当且仅当有**同一套只读观测史的办法**，让每条相容经历在每个可达处都守线，且按它选的动作有真实下一步。这条等价不要求状态有限。证明反向把同一策略在各段历史之后留下的状态集收起来。正向要从可行的动作中选出一个。

- 第 206、215 行确定了“当时知道什么”。初始史为空，先行动，再读下一状态。若允许开工前读一次，第 415 行先按首读数分组，再对各组选策略。混用两种时序会白送一次观察。
- 若已经有一套这样运行的策略，第 453 行把可达历史和状态交给守线和封闭性证明。这张证书本身没有另列能走。第 466 行把三项都写出，起点在核中，每个可达处守线且还有路，每个相容起点都存在一条无限运行。所有相容史都要守线，与每个起点能挑出一条好运行，在这里分别写出。旧例中同一项复核命令，有一个后继正好守住 3，另一个却只剩 2。
- 要交出可执行选择器，再取第 795、822 行。有限状态、动作、观测和相应可判定性之外，实际合成还接收一张列全动作的表和一个缺省动作。

> `C/PartialObsSynthesisTheory.lean` · `105 safetyOp` · `206 ObsRun` · `215 SafeFrom` · `389 winningBelief_iff_exists_safe_obs_policy` · `415 exists_init_obs_policy_iff`
> `C/PartialObsSynthesisTheory.lean` · `453 safeFrom_closedLoop_certificate` · `466 winningBelief_closedLoop_viability_kernel` · `795 finite_exec_synthesis` · `822 finWinningBelief_iff_exists_safe_obs_policy`
> `O/OwedCommandBoundary.lean` · `57 one_run_preserves_floor_but_not_all`

**旧控制核已有直接接法。** 把一个可能状态集当作控制过程的一个状态。第 45 行逐步等价，第 54、73 行接最大不动点，第 82 行给出由集合及动作关系出具证明的条件。后者要求每个范围有至少一个被提出而可行的动作，且对所有被提出动作的非空更新封闭。因此不能任取关系里列出的动作。交给执行者时，只取在该集合每一状态都能执行的那部分。

> `C/ControlBridge.lean` · `45 safetyOp_iff_ctrlOp` · `54 winningBelief_eq_ctrlKernel` · `73 mem_winningBelief_iff_ctrlKernel` · `82 winningBelief_iff_policy`

**为什么不能把各自会做的事简单合起来？** 在只看当下读数的另一种模型里，两个状态看起来相同，却必须采取相反行动。各自可以守住，没有同一张证书能把两个都包括进去。直接在原状态上取并或反复迭代会出错。第 202 行只从指定起点量化，许可关系 `ok` 若要保证动作有后继，得另把使能写进去。这个反例与上一段在可能状态集上求解相容。

> `B/ObservedControl.lean` · `202 obsKernel_iff_closedLoop` · `529 twins_apart` · `551 left_observed` · `555 right_observed`
> `B/ObservedControl.lean` · `560 gfp_not_postFixed` · `573 obsOp_not_monotone` · `667 iterate_not_kernel`

<a id="cost"></a>
## 分辨本身会消耗条件，谁承受？

**已有一个把取证代价接到上面充要式的特例。** 两种模式混在同一读数里，无共同安全办法。允许先探测，至少要留足底线和探测耗用。两台装置合用时，另一台的活动还会让本台多承受一笔消耗。原动作只有探测和两种直接选择。不能等待错峰，直接选择又会在某个可能起点上出错，因而第一次两边都须探测。在原来的接线和初始集合下，合成过程进入上面的最大一族，恰好要求**每边各自**满足

```text
本边余量 ≥ 本边底线 + 本边探测耗用 + 本边受牵连的耗用
```

两边底线各 3、探测各耗 2、受牵连再耗 2。单独持有 5 够用，合用时各 5 不够，各 7 够。这个例子追到了谁的条件受损。若换成补贴、拒绝、发明新办法或改写协议，要重新给出转移和后继。

> `C/PartialObsSynthesisWitnesses.lean` · `131 coarseTwoMode_no_safe_policy` · `145 ProbeAct` · `337 probe_exists_safe_policy_iff` · `424 coupledLocalGame` · `675 coupledBusWiring` · `693 coupledBus_winning_iff` · `771 coupledBus_ignoring_coupling_fails`

**谁看得见什么，也要一起保留。** 第 693 行处理成对观测。若两端只能各看本地历史，另有一个充分构造。第 110 行从两端各自已能守住的初始集合出发，覆盖两集合的任意配对。各端守线须蕴含各自的余量下界。联合步要正确投影到两端，两个本地动作各有路时联合动作也要有路。这时两端各按自己的历史行事，在所有联合可达处守线并能继续。具体接线中，局部模型已经计入对方可能带来的最坏牵连。第 788 行用的是这种局部可行性，不能代入孤立时的 5。它的陈述只保留了部分结论。逐个可达处仍有路这一项要回第 110 行。

> `C/PartialObsSynthesisCoupling.lean` · `21 CoupledWiring` · `110 coupled_partial_obs_nonblocking_viability`
> `C/PartialObsSynthesisWitnesses.lean` · `788 coupledBusFeedback_viability`

<a id="pooled"></a>
## 两边各缺一半，合起来就能行动了吗？

旧稿有一个精确的例子。甲只见相位。乙见的是相位与「余量低于 4」的异或。同一相位，余量 3 和 4 在甲看来一样。把相位也换过来，乙同样分不清这两个余量。在 3 时照常做会降到 1，在 4 时若收手又会让服务降到 0。只按各自**当下一个读数**选动作，没有一方能独自从每个健康起点一直守住要求。

把两份同期读数再做一次异或，恰好得到「余量低于 4」。从余量至少 3、服务至少 1 出发，按这一位选动作，以后余量至少 2、服务至少 1。第 377 行还把这一位交给了双方。这里借来了一条能同时汇合并送达读数的路。它如何从彼此接触中长出来，一方离开或晚到时还能不能用，须另外追查。

> `experiments/shared-grammar-coordination/lean/Becoming/SharedGrammarCoordination.lean` · `203 PlantSafe` · `207 PlantHealthy` · `211 obsA` · `214 obsB` · `217 writtenReserve` · `221 writtenReserve_eq_isLow` · `236 plantStep`
> `experiments/shared-grammar-coordination/lean/Becoming/SharedGrammarCoordination.lean` · `284 no_obsA_policy_closed_loop_viable` · `305 no_obsB_policy_closed_loop_viable` · `335 unbridged_local_union_has_no_common_response` · `377 published_invariant_admits_common_response` · `430 pooled_written_invariant_viable_forever` · `458 paced_grammar_cadence_dichotomy_witness`

要看迟到的后果，可以沿第 474 行回到另一套原证。第 458 行只取了长间隔下终有一次失去 `Goes` 的结论，并给出另一例的 `StretchFixes Bool 2 3`，其中 `feasRun` 从第 4 步起守住 12 至 60 的区间和 `Goes`。短间隔为什么也会有困难，要读原件第 2226 行的**第一半**。在那里的两种初态、严格递增且只在区间末尾读取的约定下，首段长度 L 小于 5 时，`StretchFixes Bool 3 L` 不成立，两个定时过程在首段各个时刻的 `obs 1` 都相同。原证另比较 `heldCourse`，起点分别为 `(0,2)` 和 `(1,1)` 时，第 4 步的结果不同。不能替上面的异或例装上这套时限。

> `B/PacedStock.lean` · `2226 imp_coupled_witness`

<a id="participation"></a>
## 总有一半人在回应，谁已经不在了？

旧反例把有正权重的参与者分成一样大的两组。第一组若回应总选 0，第二组若回应总选 1。两次之间谁都没改主意。第一次只有第一组回应，第二次只有第二组。**回应率都为一半，按全体权重计的选 1 份额却从 0 变成一半。** 若只比较两次汇总，连是否问到了同一批人也分不清。

> `experiments/recipient-value-learning/formal/OfferedChoiceBounds.lean` · `24 Pair.overlap` · `27 Pair.Valid` · `37 R0` · `38 R1` · `39 L0` · `40 L1` · `102 good_overlap_lower` · `121 signed_population_bound` · `150 mirrored_population_bound` · `169 sharpPopulation` · `195 sharp_population_attains` · `205 disjoint_gate_counterexample`

旧证还算出了只知汇总时的界。在总权重为 1 的有效配对中，设两次回应率为 R₀、R₁，无法约束选择变化的权重至多 ε，其余各人两方向的条件选择概率差都不超过 m（0 ≤ m ≤ 1）。至少有 `max(0, R₀ + R₁ − 1 − ε)` 的有效重叠。选 1 的全体份额最多增加 R₁ 减去这份重叠下界乘以 (1 − m)。反方向换成 R₀。在上面的反例里，R₀ 和 R₁ 均为一半，ε 和 m 都是零，重叠下界为零，实际差恰好达到上界一半。

另一件原证能限制个人选择。对非负有理赔率 t，概率取 t / (1 + t)，赔率变成四倍，概率至多增加三分之一，t 为二分之一时取到。第 115 行控制连同回应率的变化时，用的是**逐对**赔率和回应率的单向界。不能拿总体回应率的差去填，也不能只凭单向界替人群定理填两向的 m。

> `experiments/recipient-value-learning/formal/OddsEnvelope.lean` · `15 probability` · `115 paired_gates_bounded` · `135 fourfold_odds_modulus` · `141 fourfold_odds_attainment`

两处来自不同的包。前一节的 `experiments/shared-grammar-coordination/lean-audit.json` 与这里的 `experiments/recipient-value-learning/formal/development/20261006T013145216682Z/audit.json` 都能按原路径、源码哈希和命题名查回。后一个实验留下八次记录。前四次失败，单个模块通过后，增加第二个模块时又失败一次，最后两次两件同过。不能让一次失败抹去另一次成功，也不能让同名的成功记录覆盖旧版本的失败。

<a id="compress"></a>
## 什么时候压缩经历会把可行说成不可行？

- **授权。** 第 88 行的两个世界各只欠一项，时间都够，许可的第一项却相反。合并成同一读数就无共同办法。
- **时序。** 第 107 行的两个世界都要做两项，各自可以做完。两项的就绪先后反过来，没有一张固定次序表能应付两个世界。
- **丢掉关联。** 把同组里的各项最坏条件合成一个保守估计。若它覆盖各个实际情形，读数域中每一项都有经规定步骤核证的计划，且能依读数选择，就能交出共同计划。这里对全部读数求证，含未出现的读数。反过来，有共同计划却可能找不到可这样核证的估计。就绪晚的世界做得快，做得慢的世界就绪早，一项工作总能在 2 之前或当刻完成。把两项最坏值同时塞给一次工作，至少要到 3。只接受这种证书就会漏掉真实可行的共同计划。
- **供给路径。** 树上只有根供给、旁路注入为零时，可送达恰好要求总量足够且每支子树需求不过其入口。总量 2、两处各需 1，若共用容量 1 的入口仍失败。允许在分叉处再注入 1，旧入口条件就不再必要。这里的树是输送关系，用它解释时间分支还需另证对应。

> `O/OwedResponse.lean` · `61 uniform_of_envelopes` · `78 hiddenResource` · `83 hiddenGood` · `88 individual_world_plans_not_uniform`
> `O/OwedExamples.lean` · `107 statewise_joint_but_no_common_order` · `142 common_plan_without_certifiable_envelope`
> `B/DeliveryThroughBranches.lean` · `662 delivery_iff` · `711 two_farms_exceed_inlet` · `730 second_inlet_supplies_shortfall`

<a id="available"></a>
## 名单没有变，怎么忽然做不成了？

旧计划要依次占用两项。按原来的 `raw` 步律，另一件事先占用了第一项。列出有什么、已经做了什么、还要做什么，三张表逐字不变，原计划却走不了第一步。若它已经承担本计划做完的部分，按 `raw` 放开它又会破坏既有支撑。只看剩下那项，仍看不见损失。原件另有一套给变动加条件的 `guarded` 步律。先前被别事占去第一项的计划，按这套步律可以释放它，再推进两次完成。另一个起点原来缺第二项，用闲着的第一项形成第二项，做出来就能接着取用。这里预给了这种形成方法。

> `L/deeper/ExplanatoryChangingSupport.lean` · `28 enabled` · `34 after` · `42 Certificate` · `46 Guard`
> `L/deeper/ExplanatoryStablePlans.lean` · `21 raw` · `28 guarded` · `33 Valid` · `44 guarded_iff_preserves` · `91 complete_by_advancing` · `108 after_every_history_can_complete` · `120 unbounded_schedule_certificate`

> `L/deeper/ExplanatorySupportChanges.lean` · `10 ready` · `15 ready_valid` · `18 competing_acquisition_occurs` · `21 competing_acquisition_invalidates` · `24 snapshot` · `26 static_snapshot_unchanged` · `28 no_snapshot_certificate_reader` · `36 stale_plan_cannot_advance` · `42 release_restores` · `49 restored_plan_completes` · `59 completed_support_can_be_lost` · `67 pending_success_omits_completed_loss` · `71 unformed` · `74 formation_creates_readiness` · `82 formation_then_acquisition`

**每一刻都只差一步，也可能始终没完成。** 旧证第 104 行构造了一个永远在占用、释放别项的日程，待办的同一项一直留着。用上一份旧证第 120 行可知，每一步计划仍有效。再用第 108 行，从当时的状态另走一步便能完成。见[三条旧证的直接调用](UseCheck.lean#L212)。日程没有选择这一步。

另问只查几件事合做能否查出所有拥挤，旧的容量反例对任意给定的次数都有效。容量为 n 与 n+1 的两个过程从空载开始，每次增加一项。试到 n 次都能做，下一次才分开。这里计的是不释放的连续占用，不能据此推断新方法无法产生，或任何真实集体必受某一上限约束。

> `L/deeper/ExplanatorySupportChanges.lean` · `91 waiting` · `94 unrelated_cycle` · `104 never_finishing_schedule`
> `L/deeper/ExplanatoryCrossBranch.lean` · `77 capacityProcess` · `80 capacity_trace_iff` · `108 capacity_admission_iff` · `117 same_single_and_pair_admission` · `122 triple_capacity_distinguishes` · `127 any_finite_arity_can_miss_next`

<a id="joint"></a>
## 这段证明能接到哪一种承诺？

[逐户交接](../correction-handoff/README.zh.md#balance)已经能问哪一户在什么时刻差了多少。若要进一步声称按此协议有一套持续守约的公共办法，先在**同一段经历**里核对下列条件。

1. 只有实际取得的答复和公共动作可以缩小 B。拿事后才知道的私情选动作，会换掉这条定理里的策略。
2. 每个动作要同时符合当时的权限、每位承受者的条件和实际可行的后继。若有人可以拒绝，拒绝后仍可能发生什么要进入转移。
3. 行动若改变约定、观测方式或成员，就要让改变后的状态实际决定下一轮可选什么。把可变约定编码成状态是一种可试的接法，编码是否保留原来允许的经历仍待证明。

**旧任务的结束可能正好促成别的事。** 这条充要式固定了状态、动作和观测的范围，要求每个可达处都有下一步。若把任务结束写成整个过程再无后继，就已经排除了它。若把终点改成自环，守线时又可以永远等下去。两种写法都没追问结束后谁能拿原有的什么做另一件事。

关于各自有办法而共同办法不存在，今天另有[同一份记录上的可核实例](../correction-dynamics/PASSING.zh.md#common)。若关心结束后能否生出下一件事，可对照[形成后再拆开](GROWTH.zh.md#release)与[沿实际经历接到另一次开始](../correction-dynamics/PASSING.zh.md#old)。前者追查解除一段联系使什么变得可做，后者在给定判别下追查新开端能否相续。要把两段接在一起，还须让从中得到的东西实际参与后一次发生。

**核验位置。** `C` 目录上一级的 `constructive-synthesis-verification.json` 逐名列出上述策略和合成证明。第 453 行和控制桥第 45 行的 `axiom_dependencies` 是空表。历史策略等价、两端耦合和 5 与 7 的见证在该回执列出 `Classical.choice`、`Quot.sound` 和 `propext`。这些是当时证明所用的依赖，不说明结论逻辑上非用它们不可。
