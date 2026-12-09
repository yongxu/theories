<a id="可判定性清点--decidability-inventory-p58"></a>
# 可判定性清点 / Decidability inventory (P58)

> 中文历史拆分快照见 [`DECIDABILITY-INVENTORY.zh.md`](DECIDABILITY-INVENTORY.zh.md)；本页为 `v4.30.0-rc2` 自动重跑生成的最新现行清点。

生成：`DECIDABILITY-INVENTORY.py` 在合并检查器回执 `20261209T080937.195194Z`（`leanprover/lean4:v4.30.0-rc2`）所检查的核心上运行 `DECIDABILITY-INVENTORY.lean`（源字节与回执一致；外围工具，导入 Lean 自身的库，核心从不导入它）。每一行由 Lean 读出：绑定的类型是否为可判定族、已判定的命题（对给定的 `p` 有 `p ∨ ¬ p`，如核心的 `Decided p`）或排中律（对约束所涉的每个命题或谓词，完全或受限的形式）、陈述是否依赖它、证明是否用到它。Ren 2026-10-11：“i intuitively feel decidability is too dualist”，并以“please”接受把它局部化（[原话](../../../../sources/15-codex-theory-conversations/2026-10-11-decidability-local-imbalance-relatum.md)）。

Generated: `DECIDABILITY-INVENTORY.py` runs `DECIDABILITY-INVENTORY.lean` on the core checked by consolidated receipt `20261209T080937.195194Z` (`leanprover/lean4:v4.30.0-rc2`, resolved via `elan which lean`), its source bytes matching the receipt (a periphery tool importing Lean's own library, which the core never does). Lean reads each row: whether a binder's type is a decidability family, a decided proposition (`p ∨ ¬ p` for a given `p`, such as the core's `Decided p`) or an excluded middle (`p ∨ ¬ p` for every proposition or predicate a binder ranges over, in full or restricted form), whether the statement depends on it, and whether the proof uses it. Oct 16 hand-curated overrides are preserved verbatim; newer core declarations are structurally auto-classified with `unmapped_yet` fallback per Rule 2.

<a id="总数--totals"></a>
## 总数 / Totals

| 类 / Class | 数 / Count |
|---|---:|
| 陈述依赖它（计数或构造），可判定是该陈述自己的条件 / statements depending on it (counting or construction): decidedness is that statement's own condition (legacy curated: 477, auto-classified: 807) | 1284 |
| 只在证明中用到 / used only in proofs (legacy curated: 246, auto-classified: 489; refactored/folded legacy keys: 17) | 735 |
| 不用到 / unused | 0 |
| 排中律或其受限形式作为假设（边界定理）/ excluded middle, in full or restricted form, as a hypothesis (boundary theorems) | 51 |
| 计数而可判定被证明，不是假设 / counting with decidedness proved, not assumed | 298 |
| 证明可判定的定义与实例 / definitions and instances proving decidedness | 399 |
| 取可判定族的定义（计数的原语）/ definitions taking a decidability family (counting primitives) | 351 |

<a id="理由--reasons"></a>
## 理由 / Reasons

陈述依赖可判定性时，理由优先读取 10 月 16 日手工标注，新增原语按结构规则自动归类（未归类诚实记为 `unmapped_yet`）；只在证明中用到时同样保留既有手工标注优先覆写，新增定理按绑定结构自动归类。 / Where a statement depends on decidedness, Oct 16 curated primitive labels take precedence and newer primitives are structurally auto-classified (with `unmapped_yet` fallback); for proof-only theorems, curated Oct 16 entries likewise take precedence and newer theorems are structurally auto-classified.

| 理由 / Reason | 说明 / Meaning | 定理数 / Theorems |
|---|---|---:|
| 计数 / counts | 计数：计数存在恰当所计数者已定（`counts_iff_decided`）/ counts: a count exists exactly where what it counts is decided (`counts_iff_decided`) | 91 |
| 较粗的读法 / coarser reading | 较粗的读法：粗步内每个关系项只列一次，需分辨关系项的相同 / a coarser reading: each relatum listed once within a coarse step, which tells relata apart | 104 |
| 抬高一个条件 / one condition raised | 抬高一个条件：需分辨条件的相同 / one condition raised: tells conditions apart | 8 |
| 移开依存 / dependence moved | 在不被支持之步移开依存：支持已定 / dependence moved at unsupported steps: support decided | 3 |
| 保留的列表 / a kept list | 按规定保留的列表：对其成员已定 / a list kept by a determination: decided of its members | 18 |
| 按否证学习 / learning by refutation | 按否证学习：判定主张是否被否证，以保留假设或选出记录所支持的假设，需分辨值的相同 / learning by refutation: decides whether claims are refuted, to retain a hypothesis or select one borne out by the record, which tells values apart | 17 |
| 首个符合者 / first fitting member | 选出首个符合者：依次判定列表成员是否满足规定 / first fitting member: decides the condition on each listed member in order | 30 |
| 另一个值 / another value | 另一个值：取与给定值不同的值，需分辨值的相同 / another value: a value other than a given one, which tells values apart | 2 |
| 不重复的列表 / a list without repetition | 不重复的列表：成员关系已定 / a list without repetition: membership decided | 7 |
| 逐个条件换入 / mixed in condition by condition | 逐个条件换入另一段历史：需分辨条件的相同 / another history mixed in condition by condition: tells conditions apart | 8 |
| 交换两个值 / exchanging two values | 交换两个值：需分辨输入是否为其中任一值 / exchanging two values: decides whether the input is either of the exchanged values | 44 |
| 列表成员判定 / list membership | 列表成员的布尔判定：需逐项分辨值的相同 / boolean list membership: tells values apart at each listed member | 1 |
| 分辨相同 / tells same from different | 分辨相同：证明按两个条件、关系项、值或输入是否相同、或条件是否在家族中分情形 / tells same from different: the proof splits on whether two conditions, relata, values or inputs are the same, or a condition is in a family | 1196 |
| 造出指示 / builds an indicator | 造出指示：证明以已定命题的标记（成立为一、不成立为零）作为一个数，例如一个分数 / builds an indicator: the proof uses the mark of a decided proposition (one where it holds, zero where it fails) as a number, such as a score | 73 |
| 分情形 / splits on a case | 按规定分情形：证明分别用规定成立与不成立的情形 / splits on a determination: the proof uses both its holding and failing cases | 239 |
| 守护之步 / a guarded step | 守护之步：每步判定守护是否成立，不成立处停止 / a guarded step: decides the guard at each step and stops where it fails | 13 |
| 可达 / reached | 可达：证明以已定的步与所识的值造出被给予世界的学习者 / reached: the proof builds the learner given the world from decided steps and registered values | 9 |
| 依然未知 / unmapped_yet | 依然未知：新核心定理仅在证明中用到可判定性，尚未手工归类（Rule 2）/ unmapped_yet: proof uses decidability in newer core modules, not yet manually categorized (Rule 2) | 0 |
| 找出 / finds | 找出一步或一个成员：陈述断言其存在，不给已定时它只是不能被否证 / finds a step or a member: the statement asserts one exists, which without decidedness is only not refuted | 151 |
| 造出列表 / builds a list | 造出列表：普查或不重复的列表由已定的成员造出 / builds a list: a census or a list without repetition, from decided members | 21 |

<a id="陈述依赖可判定性的定理计数或构造--theorems-whose-statements-depend-on-decidedness-counting-or-construction"></a>
## 陈述依赖可判定性的定理（计数或构造） / Theorems whose statements depend on decidedness (counting or construction)

| 模块 / Module | 定理 / Theorem | 可判定 / Decidability | 理由 / Reason | 另一形式 / Other form |
|---|---|---|---|---|
| ActiveInquiryLoop | `ActiveInquiryLoop.limit_passive_delay_obstruction` | `DecidableEq Θ` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ActiveInquiryLoop | `ActiveInquiryLoop.network_readsBelow_feeds_open_collapse` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Actuation | `Actuation.beq_self` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ArrowAggregation | `ArrowAggregation.chart_at` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ArrowAggregation | `ArrowAggregation.insert_at` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| BalanceRegions | `Continuity.balancesOn_iff_closures` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| BalanceRegions | `Continuity.balancing_iff_closures` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| BalanceRegions | `Continuity.closureListed_closed` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| BalanceRegions | `Continuity.closureListed_closes` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| BalanceRegions | `Continuity.closureListed_iff` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| BalanceRegions | `Continuity.closureListed_inside` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| BalanceRegions | `Continuity.closureListed_self` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| BalanceRegions | `Continuity.closureListed_unlisted` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| BalanceRegions | `Continuity.closures_iff_unit_counts` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| BalanceRegions | `Continuity.conservedOn_iff_closures` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| BalanceRegions | `Continuity.conserved_of_closures` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| BalanceRegions | `Continuity.conserved_of_fewer` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| BalanceRegions | `Continuity.pairing_iff_closures` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| BalanceRegions | `Continuity.reachedListed_add` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| BalanceRegions | `Continuity.reachedListed_grows_or_stays` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| BalanceRegions | `Continuity.reachedListed_stays` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| BalanceRegions | `Continuity.reachedListed_within` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| BalancedRuin | `BalancedRuin.dec_and` | `Decidable P`；`Decidable Q` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| BalancedRuin | `BalancedRuin.dec_iff` | `Decidable P`；`Decidable Q` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| BalancedRuin | `BalancedRuin.dec_not` | `Decidable P` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| Blanket | `Blanket.forbids_iff` | `DecidableEq Ω` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Blanket | `Blanket.least_surprisal` | `DecidableEq Ω` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Blanket | `Blanket.point_forbids_rest` | `DecidableEq Ω` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Blanket | `Blanket.point_is_restrict` | `DecidableEq Ω` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Blanket | `Blanket.point_whole` | `DecidableEq Ω` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Blanket | `Blanket.read_off_admits` | `DecidableEq Ω` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Blanket | `Blanket.unweighted_share` | `DecidableEq Ω` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Blanket | `Blanket.visits_le_succ` | `DecidableEq Ω` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Blanket | `Blanket.visits_pos` | `DecidableEq Ω` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Blanket | `Blanket.visits_zero` | `DecidableEq Ω` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| CensusTable | `World.CountsHold.marks` | `(t : Nat) → (x : w.Relatum) → Decidable (w.web.active t x)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| CensusTable | `World.countsHold_of_marks` | `(t : Nat) → (x : w.Relatum) → Decidable (w.web.active t x)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| CensusTable | `World.countsOf_decided` | `(t : Nat) → (x : w.Relatum) → Decidable (w.web.active t x)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| CensusTable | `World.listingMarksHold_of_marksHold` | `(x : X w) → (t : Nat) → Decidable (L w x t)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| CensusTable | `World.witnessedAt_of` | `(x : X w) → (t : Nat) → Decidable (L w x t)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| CensusTable | `ceasings_congr` | `(a : α) → (t : Nat) → Decidable (p a t)`；`(a : α) → (t : Nat) → Decidable (q a t)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| CensusTable | `comings_congr` | `(a : α) → (t : Nat) → Decidable (p a t)`；`(a : α) → (t : Nat) → Decidable (q a t)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| CensusTable | `familyCounts_decided` | `(x : α) → (t : Nat) → Decidable (p x t)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| ChanceFloors | `ChanceFloors.mass_dirac_pos_iff` | `DecidableEq Ω` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Change | `excess_mark` | `Decidable p`；`Decidable q` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Change | `fall_mark` | `(t : Nat) → Decidable (p t)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Change | `held_over_stretch` | `(a : α) → (t : Nat) → Decidable (p a t)` | 计数 / counts | `Counts.over_stretch`（无前提 / no premise） |
| Change | `keep_pace` | `(a : α) → (t : Nat) → Decidable (p a t)` | 计数 / counts | `CountsAcross.keep_pace`（无前提 / no premise） |
| Change | `mark_cases` | `Decidable p` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Change | `mark_iff` | `Decidable p`；`Decidable q` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Change | `mark_le_one` | `Decidable p` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Change | `mark_pos` | `Decidable p` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Change | `marks_within` | `(a : α) → (t : Nat) → Decidable (p a t)` | 计数 / counts | `Counts.le_length`（无前提 / no premise） |
| Change | `rise_mark` | `(t : Nat) → Decidable (p t)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| ConditionalWeights | `ConditionalWeights.mass_absent` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConditionalWeights | `ConditionalWeights.mass_single` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConditionalWeights | `ConditionalWeights.posterior_le_iff_single` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConditionalWeights | `ConditionalWeights.posterior_single` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConditionalWeights | `ConditionalWeights.prior_share` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleyListed | `ConleyListed.listed_complete` | `DecidableRel M.le` | 分辨相同 / tells same from different；造出列表 / builds a list | 可判定是它自己的条件 / its own condition |
| ConleyListed | `ConleyListed.strictEdge_decides` | `DecidableRel M.le` | 造出列表 / builds a list | 可判定是它自己的条件 / its own condition |
| ConleyListed | `ConleyListed.strict_code_eq_law` | `DecidableEq S`；`DecidableRel M.le` | 造出列表 / builds a list；分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleyResolution | `ConleyResolution.chain_separate` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleyResolution | `ConleyResolution.classCode_separates` | `(x y : S) → Decidable (R x y)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| ConleyResolution | `ConleyResolution.code_falls_iff_count_falls` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleyResolution | `ConleyResolution.decide_congr'` | `Decidable p`；`Decidable q` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| ConleyResolution | `ConleyResolution.exact_law_separate` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleyResolution | `ConleyResolution.exact_law_split` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleyResolution | `ConleyResolution.quasi_exact_law_separate` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleyResolution | `ConleyResolution.reachB_eq` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleyResolution | `ConleyResolution.reachCode_along` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleyResolution | `ConleyResolution.reachCode_eq_iff` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleyResolution | `ConleyResolution.reachCode_le` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleyResolution | `ConleyResolution.reachCode_lt_pow` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleyResolution | `ConleyResolution.reach_separate` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.branchReturnsB_iff` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.entryAt_first` | `DecidablePred target` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.entryAt_off` | `DecidablePred target` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.entryAt_zero_iff` | `DecidablePred target` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.entry_accessible` | `DecidablePred target` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.entry_at_target` | `DecidablePred target` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.entry_descends` | `DecidablePred target` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.entry_off_target` | `DecidablePred target` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.entry_split` | `DecidablePred target` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.entry_time` | `DecidablePred target` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.entry_zero_iff` | `DecidablePred target` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.first_entry_split` | `DecidablePred target` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.lawEdge_decides` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.law_split` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.rank_le_unreturned` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.reachB_iff` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.reachCount_component` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.reachCount_le` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.reach_along` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.reach_split` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.returnRank_bound` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.returnRank_entry` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.returning_split` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.returnsB_iff` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.self_stray` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConleySplit | `ConleySplit.stray_mono` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConnectivityInstances | `ConnectivityInstances.noFreeSearch_same_performance` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConnectivityInstances | `ConnectivityInstances.readingLoop_fitting_closed` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConnectivityInstances | `ConnectivityInstances.sharedCodes_coined_returns` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConnectivityInstances | `ConnectivityInstances.sharedCodes_majority_held` | `DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConnectivityInstances | `ConnectivityInstances.unitsOfSelection_composes_iff_respects` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ConnectivityInstances | `ConnectivityInstances.unitsOfSelection_wholesOf_kids_le_one` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Contacts | `Contacts.agree_spot` | `DecidableEq I` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Contacts | `Contacts.spot_other` | `DecidableEq I` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Contacts | `Contacts.spot_self` | `DecidableEq I` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Continuity | `Continuity.balancesOn_of_law` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Continuity | `Continuity.balances_of_conserved` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Continuity | `Continuity.conservedOn_rest` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Continuity | `Continuity.edge_pos` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Continuity | `Continuity.expand_along` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Continuity | `Continuity.expand_received` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Continuity | `Continuity.expand_received_x` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Continuity | `Continuity.expand_sent` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Continuity | `Continuity.expand_sent_x` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Continuity | `Continuity.route_balancing` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Continuity | `Continuity.route_cons` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Continuity | `Continuity.total_edge` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Continuity | `Continuity.total_within_edge` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Continuity | `Continuity.within_edge_off` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| CopyCourses | `CopyCourses.exchangeAt_length` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| CopyCourses | `CopyCourses.inspectAt_length` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| CopyCourses | `CopyCourses.inspection_course_keeps_counts` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| CopyCourses | `CopyCourses.inspection_course_keeps_template` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| CopyCourses | `CopyCourses.inspection_course_length` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| CopyCourses | `CopyCourses.inspection_step_matches_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| CopyCourses | `CopyCourses.run_copies` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| CopyCourses | `CopyCourses.run_drawn` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| CopyCourses | `CopyCourses.runs_draw_lt_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| CopyCourses | `CopyCourses.runs_draw_midpoint` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| CopyCourses | `CopyCourses.swap_course_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.batch_all_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.batch_all_swap` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.built_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.completes_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.copies` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.countOf_append` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.countOf_joinAll_replicate` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.countOf_joinAll_swap` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.countOf_other` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.countOf_remove` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.countOf_removeAll` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.countOf_remove_other` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.countOf_remove_self` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.countOf_self` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.countOf_setAt` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.defects_beyond` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.defects_break` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.defects_fix` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.defects_self` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.defects_zero_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.empties_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.exchange_keeps_counts` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.exchange_le` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.inspect_keeps_counts` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.inspect_le` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.inspect_le_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.inspect_matches_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.ite_cases` | `Decidable c` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.lineage_all_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.nil_iff_countOf_zero` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.pos_of_supplies` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.readStep_extends` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.readSteps_extends` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.readSteps_fixed` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.reading_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.releases_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.scan_le` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.steps_fixed` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.supplied_of_completes` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.supplies_append_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.supplies_cons_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.supplies_nil` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.tick_cons` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.use_lt_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.use_midpoint` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.use_pair` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Copying | `Copying.use_word` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| CoreHelpers | `CoreHelpers.dite_neg'` | `Decidable c` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| CoreHelpers | `CoreHelpers.dite_pos'` | `Decidable c` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| CoreHelpers | `CoreHelpers.ite_neg'` | `Decidable c` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| CoreHelpers | `CoreHelpers.ite_pos'` | `Decidable c` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| Counterfactual | `mixIn_alike` | `DecidableEq C` | 逐个条件换入 / mixed in condition by condition | 可判定是它自己的条件 / its own condition |
| Counterfactual | `mixIn_either` | `DecidableEq C` | 逐个条件换入 / mixed in condition by condition | 可判定是它自己的条件 / its own condition |
| Counterfactual | `mixIn_listed` | `DecidableEq C` | 逐个条件换入 / mixed in condition by condition | 可判定是它自己的条件 / its own condition |
| Counterfactual | `swap_alike` | `DecidableEq C` | 逐个条件换入 / mixed in condition by condition | 可判定是它自己的条件 / its own condition |
| Counting | `World.binds_arising` | `(t : Nat) → (x : w.Relatum) → Decidable (w.web.active t x)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Counting | `World.counts_arising` | `(t : Nat) → (x : w.Relatum) → Decidable (w.web.active t x)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Counting | `World.enclosed_binds_counting` | `(t : Nat) → (x : w.Relatum) → Decidable (w.web.active t x)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Counting | `World.enclosure_bounds_change` | `(t : Nat) → (x : w.Relatum) → Decidable (w.web.active t x)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Counting | `World.finite_binding_census` | `(t : Nat) → (x : w.Relatum) → Decidable (w.web.active t x)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Counting | `World.taking_binds_counting` | `(t : Nat) → (x : w.Relatum) → Decidable (w.web.active t x)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Courses | `Courses.copy_built_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Courses | `Courses.copy_completes_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Courses | `Courses.copy_empties_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Courses | `Courses.copy_grows` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Courses | `Courses.every_released_iff_course` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Courses | `Courses.inspection_course_le` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Courses | `Courses.inspection_le_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Courses | `Courses.inspection_trace_scan` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Courses | `Courses.lineage_course_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Courses | `Courses.no_run_record_groups` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Courses | `Courses.readSteps_orbit` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Courses | `Courses.reading_completes_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Courses | `Courses.release_course_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Courses | `Courses.run_settles` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Courses | `Courses.runs_settle_iff` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Courses | `Courses.steps_orbit` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Courses | `Courses.tick_extends` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Courses | `RetrodictionRuns.runs_change_unlocated` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Decidedness | `counts_total` | `(a : α) → Decidable (q a)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Decidedness | `indicates_mark` | `Decidable p` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| DeliveryThroughBranches | `DeliveryThroughBranches.balancing_of_local` | `DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| DeliveryThroughBranches | `DeliveryThroughBranches.conserved_of_local` | `DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| DeliveryThroughBranches | `DeliveryThroughBranches.delivers_iff_gale_feasible` | `DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| DeliveryThroughBranches | `DeliveryThroughBranches.delivery_iff` | `DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| DeliveryThroughBranches | `DeliveryThroughBranches.inflow_eq_subtree` | `DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| DeliveryThroughBranches | `DeliveryThroughBranches.root_sum_eq_total` | `DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| DeliveryThroughBranches | `DeliveryThroughBranches.subtree_balances` | `DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| DeliveryThroughBranches | `DeliveryThroughBranches.tree_gale_cut_iff` | `DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| DescriptionComplexity | `DescriptionComplexity.runSwapped_mono` | `Decidable (Becoming.DescriptionComplexity.word p.fst p.snd = v)` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| DescriptionComplexity | `DescriptionComplexity.runSwapped_of` | `Decidable (Becoming.DescriptionComplexity.word p.fst p.snd = v)` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| DescriptionComplexity | `DescriptionComplexity.runSwapped_some` | `Decidable (Becoming.DescriptionComplexity.word p.fst p.snd = v)` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| DescriptionComplexity | `DescriptionComplexity.sizeStep_cases` | `Decidable (w < 2 ^ s)` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| Dissipation | `adjoin_spec` | `DecidableEq α` | 不重复的列表 / a list without repetition | 可判定是它自己的条件 / its own condition |
| Dissipation | `insertNew_spec` | `Decidable (a ∈ l)` | 不重复的列表 / a list without repetition | 可判定是它自己的条件 / its own condition |
| DivisionAcrossConditions | `DivisionAcrossConditions.mem_drawsAt` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| DivisionAcrossConditions | `DivisionAcrossConditions.taken_eq_drawsAt_of_formation_takes` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| DivisionAcrossConditions | `DivisionAcrossConditions.total_formationDraw` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| DivisionAcrossConditions | `DivisionAcrossConditions.withinJoint_and_zero_of_formation_takes` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| DivisionAcrossConditions | `DivisionAcrossConditions.withinJoint_of_division` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Entropy | `mark_mono` | `Decidable p`；`Decidable q` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| ExtensionOverExchange | `World.ReadOffExchange.parametric_local_accounts_depletion` | `DecidableEq w.withRest.Relatum` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FieldElimination | `DiscreteField.global_or_contradicts` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FieldElimination | `DiscreteField.glues_iff` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FieldElimination | `DiscreteField.noGlobal_iff` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `Flow.DependsAcross.balances` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `Flow.DependsAcross.beyond` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `Flow.DependsAcross.fed_across` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `Flow.DependsAcross.net_import` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `Flow.DependsAcross.short` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `Flow.DependsAcross.used` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `Flow.FoundedAcross.handover` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `Flow.LastsApart.covers` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `Flow.LiveAsOne.across` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `Flow.LiveAsOne.closed` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `Flow.LiveAsOne.inhabited` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `Flow.LiveAsOne.one` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `FoundedWholes.across_loop` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `FoundedWholes.across_predecessorsWithin` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `FoundedWholes.across_predecessorsWithin_wholes` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `FoundedWholes.amounts_by_part` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `FoundedWholes.boundary_margin_iff` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `FoundedWholes.dependsAcross_of_export` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `FoundedWholes.feedsBefore_wholes_iff` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `FoundedWholes.given_across_of_short` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `FoundedWholes.liveAsOne_iff_crossings` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `FoundedWholes.liveAsOne_of_short_sides` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `FoundedWholes.liveAsOne_of_two` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `FoundedWholes.net_import_iff` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholes | `FoundedWholes.outside_giving_zero` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FoundedWholesEnding | `FoundedWholes.ends_along_chain` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FreeEnergyCounting | `FreeEnergyCounting.given_record_eq_iff_share` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FreeMass | `FreeMass.errs_only_where_free` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FreeMass | `FreeMass.expected_free_mass` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FreeMass | `FreeMass.fair_unread_error` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FreeMass | `FreeMass.fit_error_le_free` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FreeMass | `FreeMass.free_all_wrong` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FreeMass | `FreeMass.free_iff_undetermined` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FreeMass | `FreeMass.free_plus_length` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FreeMass | `FreeMass.free_twin_error_eq` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FreeMass | `FreeMass.good_turing` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FreeMass | `FreeMass.good_turing_closed` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FreeMass | `FreeMass.half_given_blind` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FreeMass | `FreeMass.half_given_unread_head` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FreeMass | `FreeMass.record_half` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FreeMass | `FreeMass.tables_cons` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FreeMass | `FreeMass.tables_length` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FreeMass | `FreeMass.unread_bit` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FreeMass | `FreeMass.unread_of_blind` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| FreeMass | `FreeMass.worst_fit_expected` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| GaleNetwork | `GaleNetwork.galeFlowOfCut_feasible` | `DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| GuardedStep | `Law.stepWhile_guarded_iff` | `DecidablePred can` | 守护之步 / a guarded step | 可判定是它自己的条件 / its own condition |
| HeldForReading | `HeldForReading.cell_term` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| HeldForReading | `HeldForReading.finer_least_le` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| HeldForReading | `HeldForReading.least_through` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| HeldForReading | `HeldForReading.least_zero_iff` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| HeldForReading | `HeldForReading.shortfall_through` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| HeldForReading | `HeldForReading.through_threshold_iff` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| HeldForReading | `HeldForReading.total_by_cells` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| HeldForReading | `HeldForReading.total_single` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Hysteresis | `Hysteresis.all_of_check` | `DecidablePred Pr` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Hysteresis | `Hysteresis.iff_of_check` | `DecidablePred Pr`；`DecidablePred Q` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Identification | `Identification.answer_exceeds_bound` | `DecidableEq O` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| Identification | `Identification.byElimination_rests` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Identification | `Identification.firstFit_found` | `(a : α) → Decidable (p a)` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| Identification | `Identification.firstFit_sound` | `(a : α) → Decidable (p a)` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| Identification | `Identification.held_byElimination_rests` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Identification | `Identification.leastBound_exact` | `DecidableEq O` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| Identification | `Identification.leastFit_sound` | `DecidableEq O` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| Identification | `Identification.leastFit_within` | `DecidableEq O` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| Identification | `Identification.moved_on` | `DecidableEq O` | 分辨相同 / tells same from different；按否证学习 / learning by refutation | 可判定是它自己的条件 / its own condition |
| Identification | `Identification.rests_of_lasso` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Identification | `Identification.run_kept` | `DecidableEq O` | 按否证学习 / learning by refutation | 可判定是它自己的条件 / its own condition |
| Identification | `Identification.withBound_accords` | `DecidableEq O` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| Identification | `Identification.withBound_exact` | `DecidableEq O` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| IdentificationRuns | `IdentificationRuns.answer_exceeds_bound` | `DecidableEq O` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| Identity | `Web.Census.balanceFrom` | `(t : Nat) → (f : F) → Decidable (W.Continues R t f)`；`(t : Nat) → (f : F) → Decidable (W.active t f)`；`(t : Nat) → (g : F) → Decidable (W.Continued R t g)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Identity | `Web.Census.balanceFrom_at` | `(t : Nat) → (f : F) → Decidable (W.Continues R t f)`；`(t : Nat) → (f : F) → Decidable (W.active t f)`；`(t : Nat) → (g : F) → Decidable (W.Continued R t g)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Identity | `Web.Census.balanceFrom_eq` | `(t : Nat) → (f : F) → Decidable (W.Continues R t f)`；`(t : Nat) → (f : F) → Decidable (W.active t f)`；`(t : Nat) → (g : F) → Decidable (W.Continued R t g)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Identity | `Web.Census.balanceFrom_eq_at` | `(t : Nat) → (f : F) → Decidable (W.Continues R t f)`；`(t : Nat) → (f : F) → Decidable (W.active t f)`；`(t : Nat) → (g : F) → Decidable (W.Continued R t g)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| IdleRemoval | `World.withoutIdle_counts` | `(n : Nat) → (x : v.Relatum) → Decidable (v.web.active n x)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.around_contains` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.around_joined` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.around_keeps_identity` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.fall_of_change` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.heads_cons` | `DecidableEq E` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.heads_eq` | `DecidableEq E` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.pick_cons` | `DecidableEq E` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.pick_cons_head` | `DecidableEq E` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.pick_nil_head` | `DecidableEq E` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.pick_some` | `DecidableEq E` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.pick_spec` | `DecidableEq E` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.pop_interleaves` | `DecidableEq E` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.ready_heads` | `DecidableEq E` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.ready_of_heads` | `DecidableEq E` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.renumber_keeps` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.rise_of_change` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.schedule_iff` | `DecidableEq E` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.schedule_interleaves` | `DecidableEq E` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.schedule_some` | `DecidableEq E` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.schedule_succ` | `DecidableEq E` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.schedule_zero` | `DecidableEq E` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.total_absent` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.total_single` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.touch_contains_iff` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.traced_iff` | `DecidableEq E` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.untouched_unmoved` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.world_active_iff` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.world_balances` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.world_final` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.world_index` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.world_level` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.world_of_own` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.world_own` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.world_reads_alike` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.world_renumber_active` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.world_renumber_correspondence` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.world_renumber_flow` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.world_renumber_level` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.world_renumber_reads` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.world_swap` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Interleavings | `Interleavings.LocalLaw.world_swap_between` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| InternalModel | `InternalModel.decoder_reads` | `DecidableEq T` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| InternalModel | `InternalModel.listed_model_decodes` | `DecidableEq A`；`DecidableEq I` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| InternalModel | `InternalModel.listed_model_factors` | `DecidableEq A`；`DecidableEq I` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| InternalModel | `InternalModel.searchStep_found` | `Decidable (f n = r)` | 找出 / finds | 可判定是它自己的条件 / its own condition |
| InternalModel | `InternalModel.searchStep_keeps` | `Decidable (f n = r)` | 找出 / finds | 可判定是它自己的条件 / its own condition |
| InternalModel | `InternalModel.search_finds` | `DecidableEq T` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| InternalModelSufficiency | `InternalModelSufficiency.OrbitBlanket.course_at` | `DecidableEq T` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| InternalModelSufficiency | `InternalModelSufficiency.OrbitBlanket.detects` | `DecidableEq T` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| InternalModelSufficiency | `InternalModelSufficiency.OrbitBlanket.frozen_reading_iff` | `DecidableEq T` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| InternalModelSufficiency | `InternalModelSufficiency.OrbitBlanket.held` | `DecidableEq T` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| InternalModelSufficiency | `InternalModelSufficiency.orbitDecoder_reads` | `(t : T) → Decidable (∃ k, Becoming.Law.orbit F r k = t)`；`DecidableEq T` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| JoinedInTime | `JoinedInTime.OnePieceWithin.wholes` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| JoinedInTime | `JoinedInTime.ReachesWithin.wholes` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| JoinedInTime | `JoinedInTime.wholes_one_piece_in_time` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Labels | `Identification.firstFit_map` | `(b : β) → Decidable (p b)` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| Labels | `Identification.firstFit_mem` | `(a : α) → Decidable (p a)` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| Labels | `Learnable.ahead_with_labels` | `DecidableEq R`；`DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Labels | `Learnable.label_of_predicts` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Labels | `Learnable.labels_of_still` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Labels | `Learnable.learnable_iff_table` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Labels | `Learnable.predicts_with_labels` | `DecidableEq R`；`DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Labels | `Learnable.table_predicts` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Labels | `LearnableRuns.ahead_with_labels` | `DecidableEq R`；`DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Labels | `LearnableRuns.labels_of_still` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Labels | `LearnableRuns.learnable_iff_table` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Labels | `LearnableRuns.predicts_with_labels` | `DecidableEq R`；`DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Labels | `LearnableRuns.table_predicts` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Lasting | `Lasting.guarded_agrees` | `DecidablePred guard` | 守护之步 / a guarded step | 可判定是它自己的条件 / its own condition |
| Lasting | `Lasting.guarded_none_iff` | `DecidablePred guard` | 守护之步 / a guarded step | 可判定是它自己的条件 / its own condition |
| Lasting | `Lasting.guarded_upto_iff` | `DecidablePred guard` | 守护之步 / a guarded step | 可判定是它自己的条件 / its own condition |
| Lasting | `Lasting.guarded_within` | `DecidablePred guard` | 守护之步 / a guarded step | 可判定是它自己的条件 / its own condition |
| Lasting | `Lasting.hitTime_lowers` | `DecidablePred target` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| Lasting | `Lasting.hitTime_of_reaches` | `DecidablePred target` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| Lasting | `Lasting.hitTime_stable` | `DecidablePred target` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| Lasting | `Lasting.hitTime_succ` | `DecidablePred target` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| LastingRuns | `LastingRuns.guarded_none_iff` | `DecidablePred guard` | 守护之步 / a guarded step | 可判定是它自己的条件 / its own condition |
| LastingRuns | `LastingRuns.guarded_upto_iff` | `DecidablePred guard` | 守护之步 / a guarded step | 可判定是它自己的条件 / its own condition |
| Learnable | `Learnable.firstFit_congr` | `(a : α) → Decidable (p a)`；`(a : α) → Decidable (q a)` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| Learnable | `Learnable.predicts_through` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| LearnableRuns | `LearnableRuns.predicts_through` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.byElimination_through_prefix` | `DecidableEq O` | 分辨相同 / tells same from different；按否证学习 / learning by refutation | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.diagonal_not_lasso` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.held_byElimination_bounded` | `DecidableEq O` | 分辨相同 / tells same from different；按否证学习 / learning by refutation | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.held_rest_unrefuted` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.index_kept` | `DecidableEq O` | 分辨相同 / tells same from different；按否证学习 / learning by refutation | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.index_le_of_accords` | `DecidableEq O` | 按否证学习 / learning by refutation | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.index_le_succ` | `DecidableEq O` | 按否证学习 / learning by refutation | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.index_missed` | `DecidableEq O` | 分辨相同 / tells same from different；按否证学习 / learning by refutation | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.index_mono` | `DecidableEq O` | 按否证学习 / learning by refutation | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.index_mono_le` | `DecidableEq O` | 按否证学习 / learning by refutation | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.index_succ_le` | `DecidableEq O` | 按否证学习 / learning by refutation | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.index_unbounded` | `DecidableEq O` | 分辨相同 / tells same from different；按否证学习 / learning by refutation | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.lasso_byElimination_bounded` | `DecidableEq O` | 分辨相同 / tells same from different；按否证学习 / learning by refutation | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.lasso_of_rest` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.merged_bound` | `DecidableEq O` | 按否证学习 / learning by refutation | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.merged_unrested` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.missed_before` | `DecidableEq O` | 按否证学习 / learning by refutation | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.misses_not_recurring` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.rest_unrefuted` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.selects_not_right_of_parted` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.selects_right_iff` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.selects_right_of_reads` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.selects_right_through` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.selects_through_lumping` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.swapTo_moves` | `DecidableEq O` | 另一个值 / another value | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.values_lumped` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.values_not_right_of_parted` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.values_right_lumped` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Learning | `Learning.values_right_of_reads` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| LearningRuns | `LearningRuns.answer_misses` | `DecidableEq O` | 另一个值 / another value | 可判定是它自己的条件 / its own condition |
| LearningRuns | `LearningRuns.byElimination_through_prefix` | `DecidableEq R` | 分辨相同 / tells same from different；按否证学习 / learning by refutation | 可判定是它自己的条件 / its own condition |
| LearningRuns | `LearningRuns.held_byElimination_bounded` | `DecidableEq R` | 分辨相同 / tells same from different；按否证学习 / learning by refutation | 可判定是它自己的条件 / its own condition |
| LearningRuns | `LearningRuns.held_rest_unrefuted` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| LearningRuns | `LearningRuns.merged_unrested` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| LevelAlone | `LevelAlone.Twelve.none_unending` | `DecidablePred marked` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| LevelAlone | `LevelAlone.readBy_kept` | `DecidablePred marked` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| LevelAlone | `LevelAlone.readBy_outside` | `DecidablePred marked` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| LevelAlone | `LevelAlone.readBy_turns` | `DecidablePred marked` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| LevelCoupling | `Complement.admits_iff` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| LevelCoupling | `Complement.dependsOn` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| LevelCoupling | `Complement.law_needsSupport` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| LevelCoupling | `Complement.law_through` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| LevelCoupling | `admissionLaw_respondsByCrossing` | `(l : C → Nat) → Decidable (W.Admits l T g)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| LevelCoupling | `admissionLaw_through` | `(l : C → Nat) → Decidable (W.Admits l T g)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| LevelCoupling | `decide_eq_of_iff` | `Decidable p`；`Decidable q` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| LevelCoupling | `onlyAt_noLower` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| LevelCoupling | `onlyAt_self` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| LevelCoupling | `supply_carried_by_complement` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| LimitVerification | `Limit.identifies_refutes` | `DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| LimitVerification | `Limit.identifies_verifies` | `DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| LimitVerification | `Limit.says_byRecord` | `DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| LimitVerification | `Limit.still_byRecord` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| LimitVerification | `Limit.still_verifies` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| LineOnAStock | `LineOnAStock.draw_holds` | `DecidablePred S` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| LineOnAStock | `LineOnAStock.draw_rises` | `DecidablePred S` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| LineOnAStock | `LineOnAStock.ends_all` | `DecidablePred S` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| LineOnAStock | `LineOnAStock.ends_high` | `DecidablePred S` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| LineOnAStock | `LineOnAStock.fall` | `DecidablePred S` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| LineOnAStock | `LineOnAStock.fall_from` | `DecidablePred S` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| LineOnAStock | `LineOnAStock.ite_le` | `DecidablePred S` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| LineOnAStock | `LineOnAStock.lineCount_pos` | `DecidablePred S` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| LineOnAStock | `LineOnAStock.lineTake_append` | `DecidablePred S` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| LineOnAStock | `LineOnAStock.lineTake_le_taken` | `DecidablePred S` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| LineOnAStock | `LineOnAStock.line_ends` | `DecidablePred S` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| LineOnAStock | `LineOnAStock.rise` | `DecidablePred S` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| LineOnAStock | `LineOnAStock.strip_after` | `DecidablePred Z` | 保留的列表 / a kept list | 可判定是它自己的条件 / its own condition |
| LineOnAStock | `LineOnAStock.strip_all` | `DecidablePred Z` | 保留的列表 / a kept list | 可判定是它自己的条件 / its own condition |
| LineOnAStock | `LineOnAStock.strip_append` | `DecidablePred Z` | 保留的列表 / a kept list | 可判定是它自己的条件 / its own condition |
| LineOnAStock | `LineOnAStock.strip_course` | `DecidablePred Z` | 保留的列表 / a kept list | 可判定是它自己的条件 / its own condition |
| LineOnAStock | `LineOnAStock.strip_neg` | `DecidablePred Z` | 保留的列表 / a kept list | 可判定是它自己的条件 / its own condition |
| LineOnAStock | `LineOnAStock.strip_pos` | `DecidablePred Z` | 保留的列表 / a kept list | 可判定是它自己的条件 / its own condition |
| LineOnAStock | `LineOnAStock.strip_strip` | `DecidablePred Z` | 保留的列表 / a kept list | 可判定是它自己的条件 / its own condition |
| LineOnAStock | `LineOnAStock.taken_strip` | `DecidablePred Z` | 保留的列表 / a kept list | 可判定是它自己的条件 / its own condition |
| LineOnAStock | `LineOnAStock.takes_nothing` | `DecidablePred Z` | 保留的列表 / a kept list | 可判定是它自己的条件 / its own condition |
| LinearGluing | `LinearSystem.met_le` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| LinearGluing | `LinearSystem.mixture_le` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Listing | `Flow.BalancesOn.sample_byOccurrence` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Listing | `Listed.of_listing` | `(t : Nat) → (a b : α) → a ∈ l t → b ∈ l t → Decidable (a = b)` | 不重复的列表 / a list without repetition | 可判定是它自己的条件 / its own condition |
| Listing | `keepFresh_spec` | `Decidable (a ∈ l)` | 不重复的列表 / a list without repetition | 可判定是它自己的条件 / its own condition |
| Listing | `listOnce_listsOnce` | `(a b : α) → a ∈ l → b ∈ l → Decidable (a = b)` | 不重复的列表 / a list without repetition | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.active_answer` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.active_step` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.answer_constant` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.answer_false_iff` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.answer_least_of_net` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.answer_least_of_scaled` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.answer_residual_zero_iff` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.answer_shortfall_least` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.answer_shown` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.answer_true_iff` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.cell_refined_le` | `DecidableEq K`；`DecidableEq L` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.coarser_not_above` | `DecidableEq K`；`DecidableEq L` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.external_step` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.forgone_least_iff` | `DecidableEq K`；`DecidableEq L` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.forgone_through_lt_iff` | `DecidableEq K`；`DecidableEq L` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.goExcessWithin_eq` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.informed_answer_le` | `DecidableEq L` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.informed_le` | `DecidableEq L` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.informed_le_add_residual` | `DecidableEq L` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.informed_lt_iff` | `DecidableEq K`；`DecidableEq L` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.inputs_alike` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.inputs_alike_before` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.internal_step` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.ite_cond_split` | `Decidable p` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.ite_mul_add` | `Decidable p` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.ite_mul_left` | `Decidable p` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.ite_split_rule` | `Decidable p` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.least_falls` | `DecidableEq K`；`DecidableEq L` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.offExcessWithin_eq` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.outcome_least` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.own_least` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.presented_forgone_lt_iff` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.refined_le_of_splitsKeep` | `DecidableEq K`；`DecidableEq L` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.refined_lt_iff` | `DecidableEq K`；`DecidableEq L` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.residual_pos_iff` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.residual_pos_of_gains` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.residual_zero_iff` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.revalued_forgone_lt_iff` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.revalued_lowers_iff` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.revalued_split` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.revaluing_gain` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.revaluing_gains_iff` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.sensory_step` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.shortfall_split` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.shown_least_le` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.shown_never_lowers` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.shown_split` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.through_sensed` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.timing` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.told_residual_zero_iff` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.told_shortfall_zero_iff` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.total_cond_by_cells` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.total_filter_shows` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.undemonstrated_alike` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.undemonstrated_worth` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.unweighted_cell` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.unweighted_released` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.updates_commute` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.weighed_stops_iff` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.weightOf_pos_iff` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.weightedOn_by_cells` | `DecidableEq L` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.within_add` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.within_congr_weighted` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.within_id` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.within_mul` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.within_rule_split` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.within_shown` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.within_split` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.within_turn` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ListingValuation | `ListingValuation.world_fixed` | `DecidableEq O` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Locality | `ceasing_needs_arising` | `(a : α) → (t : Nat) → Decidable (p a t)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Locality | `cohort_closes_iff` | `(a : α) → (t : Nat) → Decidable (p a t)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| LossMatching | `Frame.StrictLossMatch.classCount_le` | `DecidableEq K` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| LossMatching | `Frame.distinct_lostOf` | `(c : C) → Decidable (F.realized s c)` | 保留的列表 / a kept list | 可判定是它自己的条件 / its own condition |
| LossMatching | `Frame.lossesListed_lostOf` | `(c : C) → Decidable (F.realized s c)` | 保留的列表 / a kept list | 可判定是它自己的条件 / its own condition |
| LossMatching | `Frame.matching_of_counts` | `DecidableEq C`；`DecidableEq K` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| LossMatching | `Frame.mem_lostOf` | `(c : C) → Decidable (F.realized s c)` | 保留的列表 / a kept list | 可判定是它自己的条件 / its own condition |
| LossMatching | `Frame.strictLossMatch_iff_counts` | `DecidableEq C`；`DecidableEq K` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| LossMatching | `Frame.strictLossMatch_of_counts` | `DecidableEq C`；`DecidableEq K` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| LumpedSeeking | `LumpedSeeking.order_kept` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| LumpedSeeking | `LumpedSeeking.posterior_le_iff_prior` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| LumpedSeeking | `LumpedSeeking.posterior_ratio_kept` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| LumpedSeeking | `LumpedSeeking.seeking_keeps_order` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ModelStatements | `ModelStatements.origin_iff_li` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ModelStatements | `ModelStatements.reached_iff` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ModelStatements | `ModelStatements.run_agrees_every_start_reading` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ModelStatements | `ModelStatements.runs_agree_iff_reached` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| MoveFormation | `policyUpto_agrees` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| MoveFormation | `policyUpto_taken` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| MovingWholes | `Flow.More.movingWholes_arise_unless_split` | `(t : Nat) → (d : D) → Decidable ((W.movingWholesWith q nd).Continues (Becoming.MovingWholes.MemberCarried (Becoming.MovingWholes.activeAcross W) q) t d)`；`DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| MovingWholes | `Flow.More.movingWholes_more` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| MovingWholes | `Flow.More.wholesAlong_more_as_case` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| MovingWholes | `Flow.movingWholes_acting` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| MovingWholes | `Flow.movingWholes_balancesOn_iff` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| MovingWholes | `Flow.movingWholes_balances_iff` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| MovingWholes | `Flow.movingWholes_const` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| MovingWholes | `Flow.movingWholes_fedBy_iff` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| MovingWholes | `Flow.movingWholes_fedBy_members` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| MovingWholes | `Flow.movingWholes_given` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| MovingWholes | `Flow.movingWholes_taken` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| MovingWholes | `Flow.movingWholes_taking` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| MovingWholes | `Flow.takers_le_mul_wholesAlong` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| MovingWholes | `MovingWholes.LabelsFeedBefore.of_through` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| MovingWholes | `MovingWholes.LabelsFeedBefore.through` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| MovingWholes | `MovingWholes.labelsFeedBefore_iff_through` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| MultiScaleTowerBridge | `Tower.flow_once` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| MultiScaleTowerBridge | `Tower.uptake_reads` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| MultiScaleTowerBridge | `Tower.uptake_sample` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| MultiScaleTowerBridge | `towerFlowSimPack_eps` | `DecidableEq F` | 较粗的读法 / coarser reading；分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| MultiScaleTowerBridge | `towerFlowSimPack_eta` | `DecidableEq F` | 较粗的读法 / coarser reading；分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| MultiScaleTowerBridge | `towerProcess_trace` | `DecidableEq F` | 较粗的读法 / coarser reading；分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| MultiScaleTowerBridge | `towerProcess_trace_replicate` | `DecidableEq F` | 较粗的读法 / coarser reading；分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| MultiScaleTowerBridge | `tower_kernel_transfer` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| NamesLostInATotal | `NamesLostInATotal.cleared_adds_per_period` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NamesLostInATotal | `NamesLostInATotal.cleared_eq_retained_add_repeats` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NamesLostInATotal | `NamesLostInATotal.periodCount_pos_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NamesLostInATotal | `NamesLostInATotal.retained_adds_once` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NamesLostInATotal | `NamesLostInATotal.retained_single_request` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NamesLostInATotal | `NamesLostInATotal.retained_two_requests` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NamesLostInATotal | `NamesLostInATotal.retaining_eq_single_period` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NamesLostInATotal | `NamesLostInATotal.strict_excess_iff_recurrence` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NamesLostInATotal | `NamesLostInATotal.total_update_cannot_match_both` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NeededParts | `NeededParts.needs_part_iff_capacity_short` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NoFreeSearch | `NoFreeSearch.asked_zero` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NoFreeSearch | `NoFreeSearch.blind_needed` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NoFreeSearch | `NoFreeSearch.blind_of_unread` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NoFreeSearch | `NoFreeSearch.firstNotIn_spec` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NoFreeSearch | `NoFreeSearch.half_given_unread` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NoFreeSearch | `NoFreeSearch.mem_of_askedB` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NoFreeSearch | `NoFreeSearch.mixed_performance` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NoFreeSearch | `NoFreeSearch.not_mem_of_askedB` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NoFreeSearch | `NoFreeSearch.ordered_fresh` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NoFreeSearch | `NoFreeSearch.ordered_fresh_at` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NoFreeSearch | `NoFreeSearch.performance_eq` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NoFreeSearch | `NoFreeSearch.revisit_wall` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NoFreeSearch | `NoFreeSearch.same_performance` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NoFreeSearch | `NoFreeSearch.unlisted_unseen` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NoFreeSearch | `NoFreeSearch.unlisted_wall` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NoFreeSearch | `NoFreeSearch.unlisted_zero` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NoFreeSearch | `NoFreeSearch.values_count` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NoFreeSearch | `NoFreeSearch.values_uniform` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| NoFreeSearch | `NoFreeSearch.values_uniform_iff` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Onward | `Onward.decidedTest_finds` | `(s : S) → (a : A) → (t : S) → Decidable (P.step s a t)`；`(s : S) → Decidable (K s)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Optimum.Base | `Optimum.Shared.room` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.Base | `Optimum.least_of_shared` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.Base | `Optimum.transfer_exceeds` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.Exchange | `Flow.ActsWithin.moveUnit` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.Exchange | `Flow.ActsWithin.redirect` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.Exchange | `Flow.moveUnit_balances` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.Exchange | `Flow.moveUnit_give` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.Exchange | `Flow.moveUnit_given_at` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.Exchange | `Flow.moveUnit_given_off` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.Exchange | `Flow.moveUnit_take` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.Exchange | `Flow.moveUnit_taken_at` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.Exchange | `Flow.moveUnit_taken_off` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.Exchange | `Flow.redirect_balances` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.Exchange | `Flow.redirect_give` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.Exchange | `Flow.redirect_given_at` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.Exchange | `Flow.redirect_given_off` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.Exchange | `Flow.redirect_given_to` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.Exchange | `Optimum.Above.floor_or_full_of_ranked` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.Exchange | `Optimum.Above.full_of_ranked` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.Exchange | `Optimum.Above.transfer` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.Exchange | `Optimum.beyond_of_ranked` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.Exchange | `Optimum.transfer_above` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.LevelsAndCourses | `Optimum.mutual_course_beyond` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.LevelsAndCourses | `Web.mutual_course_lost` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.MultiTaker | `Optimum.MutualBest.full` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.MultiTaker | `Optimum.alone_self` | `DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.MultiTaker | `Optimum.mutual_as_one` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.MultiTaker | `Optimum.mutual_beyond` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.MultiTaker | `Optimum.mutual_lowers_iff` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Optimum.MultiTaker | `Web.mutual_broken_iff_capacity` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| OrderNormal | `Footprinted.inList_iff` | `DecidableEq X` | 列表成员判定 / list membership | 可判定是它自己的条件 / its own condition |
| OrderNormal | `OrderWorlds.halving_premises_iff` | `DecidableEq w.Relatum` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Parting | `Parting.candidates_run` | `(x : S) → (a : A) → (y : S) → Decidable (P.step x a y)`；`DecidableEq R` | 可达 / reached | 可判定是它自己的条件 / its own condition |
| Parting | `Parting.firstLive_found` | `(x : S) → (a : A) → (y : S) → Decidable (P.step x a y)` | 可达 / reached | 可判定是它自己的条件 / its own condition |
| Parting | `Parting.firstLive_spec` | `(x : S) → (a : A) → (y : S) → Decidable (P.step x a y)` | 可达 / reached | 可判定是它自己的条件 / its own condition |
| Parting | `Parting.late_right` | `DecidableEq R` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| Parting | `Parting.leastBound_right` | `DecidableEq R` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| Parting | `Parting.live_iff_continues` | `(x : S) → (a : A) → (y : S) → Decidable (P.step x a y)` | 可达 / reached | 可判定是它自己的条件 / its own condition |
| Parting | `Parting.live_of_run` | `(x : S) → (a : A) → (y : S) → Decidable (P.step x a y)` | 可达 / reached | 可判定是它自己的条件 / its own condition |
| Parting | `Parting.live_persists` | `(x : S) → (a : A) → (y : S) → Decidable (P.step x a y)` | 可达 / reached | 可判定是它自己的条件 / its own condition |
| Parting | `Parting.live_succ_iff` | `(x : S) → (a : A) → (y : S) → Decidable (P.step x a y)` | 可达 / reached | 可判定是它自己的条件 / its own condition |
| Parting | `Parting.run_in_candidates` | `(x : S) → (a : A) → (y : S) → Decidable (P.step x a y)`；`DecidableEq R` | 可达 / reached | 可判定是它自己的条件 / its own condition |
| Parting | `Parting.world_right` | `(x : S) → (a : A) → (y : S) → Decidable (P.step x a y)`；`DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Parting | `Parting.world_right_iff` | `(x : S) → (a : A) → (y : S) → Decidable (P.step x a y)`；`DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Persistence | `Reidentify.exchangeAfter_across` | `DecidableEq X` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Persistence | `Reidentify.exchangeAfter_at` | `DecidableEq X` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Persistence | `Reidentify.exchangeAfter_elsewhere` | `DecidableEq X` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Persistence | `Reidentify.exchangeAfter_next` | `DecidableEq X` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Persistence | `World.exchangeAfter_balanced` | `DecidableEq w.Relatum` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Persistence | `transpose_alike` | `DecidableEq X` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Persistence | `transpose_left` | `DecidableEq X` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Persistence | `transpose_other` | `DecidableEq X` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Persistence | `transpose_right` | `DecidableEq X` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Persistence | `transpose_transpose` | `DecidableEq X` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| PoolResponse | `ExchangeLaw.ofClass_take_iff` | `(h : F) → (t : Nat) → (m : Nat → C → Nat) → Decidable (W.AlikeThroughUpTo obs h l m t)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| PoolResponse | `ExchangeLaw.ofClass_through` | `(h : F) → (t : Nat) → (m : Nat → C → Nat) → Decidable (W.AlikeThroughUpTo obs h l m t)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| PooledShares | `PooledShares.bump_pos` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| PooledShares | `PooledShares.extra_at` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| PooledShares | `PooledShares.listed_pos` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| PooledShares | `PooledShares.pool_bumped` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| PooledShares | `PooledShares.total_bump` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| PooledShares | `PooledShares.total_extra` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| PooledShares | `PooledShares.turned_with` | `DecidableEq K` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Population | `Listed.across` | `(a : α) → (t : Nat) → Decidable (p a t)` | 计数 / counts | `Counts.listed_across`（无前提 / no premise） |
| Population | `Listed.across_at` | `(a : α) → (t : Nat) → Decidable (p a t)` | 计数 / counts | `Counts.listed_across`（无前提 / no premise） |
| Population | `Listed.ceasing_iff_shortfall` | `(a : α) → (t : Nat) → Decidable (p a t)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Population | `Listed.ceasing_iff_shortfall_from` | `(a : α) → (t : Nat) → Decidable (p a t)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Population | `Listed.ceasing_of_outpacing` | `(a : α) → (t : Nat) → Decidable (p a t)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Population | `Listed.ceasings_within` | `(a : α) → (t : Nat) → Decidable (p a t)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Population | `Listed.coming_iff_excess` | `(a : α) → (t : Nat) → Decidable (p a t)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Population | `Listed.coming_iff_excess_from` | `(a : α) → (t : Nat) → Decidable (p a t)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Population | `Listed.comings_within` | `(a : α) → (t : Nat) → Decidable (p a t)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Population | `Listed.keeps` | `(a : α) → (t : Nat) → Decidable (p a t)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Population | `Listed.keeps_at` | `(a : α) → (t : Nat) → Decidable (p a t)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Population | `Listed.over_stretch` | `(a : α) → (t : Nat) → Decidable (p a t)` | 计数 / counts | `Counts.listed_over_stretch`（无前提 / no premise） |
| Population | `Listed.over_stretch_on` | `(a : α) → (t : Nat) → Decidable (p a t)` | 计数 / counts | `Counts.listed_over_stretch`（无前提 / no premise） |
| Population | `Listed.tally` | `(a : α) → (t : Nat) → Decidable (p a t)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Population | `Web.Census.over_stretch` | `(t : Nat) → (f : F) → Decidable (W.active t f)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Population | `Web.DependenceCensus.over_stretch` | `(t : Nat) → (g : F) → (c : C) → Decidable (W.requires t g c)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Population | `mark_add_not` | `Decidable q`；`Decidable r` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Population | `mark_le_total` | `(a : α) → Decidable (q a)`；`Decidable P` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Population | `mark_one` | `Decidable p` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Population | `mark_turn` | `Decidable p`；`Decidable q` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Population | `mark_zero` | `Decidable p` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Population | `marks_le_of_sub` | `(a : α) → Decidable (q a)`；`(a : α) → Decidable (r a)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Population | `total_le_mark` | `(a : α) → Decidable (q a)`；`Decidable P` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Population | `total_mark_eq_count` | `(a : α) → Decidable (P a)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| PositionTerms | `PositionTerms.covariation_oneAt` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| PositionTerms | `PositionTerms.keeps_at_of_terms` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| PositionTerms | `PositionTerms.listed_pos` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| PositionTerms | `PositionTerms.mul_oneAt` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| PositionTerms | `PositionTerms.weighted_oneAt` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Prelude | `ListTests.beq_false_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Prelude | `ListTests.contains_false_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Prelude | `ListTests.contains_true_iff` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Prelude | `ListTests.decide_true_iff` | `Decidable p` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| Prelude | `not_decide_iff` | `Decidable q` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| Premises | `World.keep_lists` | `(x : w.Relatum) → Decidable (w.web.active t x)` | 保留的列表 / a kept list | 可判定是它自己的条件 / its own condition |
| Premises | `keep_distinct` | `(a : α) → Decidable (p a)` | 保留的列表 / a kept list | 可判定是它自己的条件 / its own condition |
| Premises | `listed_of_ever` | `(a : α) → (t : Nat) → Decidable (p a t)` | 保留的列表 / a kept list | 可判定是它自己的条件 / its own condition |
| Premises | `mem_keep` | `(a : α) → Decidable (p a)` | 保留的列表 / a kept list | 可判定是它自己的条件 / its own condition |
| Presence | `Presence.downTo_before` | `(a b : Nat) → Decidable (c.prec a b)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Presence | `Presence.downTo_closed` | `(a b : Nat) → Decidable (c.prec a b)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Presence | `Presence.downTo_other` | `(a b : Nat) → Decidable (c.prec a b)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Presence | `Presence.downTo_self` | `(a b : Nat) → Decidable (c.prec a b)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Presence | `Presence.stem_born_first` | `(x : Nat) → Decidable (D x)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Presence | `Presence.stem_born_first_course` | `(x : Nat) → Decidable (D x)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Propagation | `ExchangeLaw.exchangeGap_le_mixCells` | `DecidableEq C` | 逐个条件换入 / mixed in condition by condition | 可判定是它自己的条件 / its own condition |
| Propagation | `mixCells_either` | `DecidableEq C` | 逐个条件换入 / mixed in condition by condition | 可判定是它自己的条件 / its own condition |
| Propagation | `mixCells_listed` | `DecidableEq C` | 逐个条件换入 / mixed in condition by condition | 可判定是它自己的条件 / its own condition |
| Reading | `Flow.adopt_census` | `(t : Nat) → (f : Option F) → Decidable ((L.withImbalance W).Exchanging t f)` | 保留的列表 / a kept list | 可判定是它自己的条件 / its own condition |
| Reading | `Flow.readOff_census` | `(t : Nat) → (f : F) → Decidable (L.Exchanging t f)` | 保留的列表 / a kept list | 可判定是它自己的条件 / its own condition |
| ReadingLoop | `ReadingLoop.Loop.faithful_kept` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingLoop | `ReadingLoop.Loop.fitting_closed` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingLoop | `ReadingLoop.Loop.kept_alike` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingLoop | `ReadingLoop.Loop.kept_iff` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingLoop | `ReadingLoop.Loop.rests_of_unrefuted` | `DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingSchedule | `ReadingSchedule.Drawer.balances` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingSchedule | `ReadingSchedule.Drawer.partTaken_eq` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingSchedule | `ReadingSchedule.Drawer.take_le` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingSchedule | `ReadingSchedule.Drawer.take_total` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingSchedule | `ReadingSchedule.Drawer.take_total_end` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingSchedule | `ReadingSchedule.Drawer.withheld` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingSchedule | `ReadingSchedule.PoolWithin.count` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingSchedule | `ReadingSchedule.ite_le` | `Decidable p` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| ReadingSchedule | `ReadingSchedule.one_le_times` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingSchedule | `ReadingSchedule.total_is_le_one` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingsPersist | `Flow.carried_keeping_above_ending` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingsPersist | `Flow.descendsB_iff` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingsPersist | `Flow.lineOf_carries` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingsPersist | `Flow.lineOf_descended` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingsPersist | `Flow.lineOf_persists_never_overdraws` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingsPersist | `Flow.lineOf_stands` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingsPersist | `Flow.lineOf_standsLate` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingsPersist | `Flow.mem_lineOf_kids` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingsSelected | `ReadingsSelected.Inverted.merged_counted_alike` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingsSelected | `ReadingsSelected.favouring_bounds` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingsSelected | `ReadingsSelected.favouring_enforces` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingsSelected | `ReadingsSelected.favouring_other` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingsSelected | `ReadingsSelected.favouring_target` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ReadingsSpread | `Flow.RevisesBy.lineOf` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Readout | `Readout.firstJudge_judges` | `DecidableEq K` | 首个符合者 / first fitting member | 可判定是它自己的条件 / its own condition |
| Readout | `Readout.pick_of` | `Decidable p` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Readout | `Readout.pick_of_not` | `Decidable p` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| RegimeMargin | `RegimeMargin.Coupled.Indexed.ending_iff` | `DecidableEq ι` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| RegimeMargin | `RegimeMargin.Coupled.Indexed.ends_iff_below` | `DecidableEq ι` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| RegimeMargin | `RegimeMargin.Coupled.Indexed.ends_iff_below_within` | `DecidableEq ι` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| RegimeMargin | `RegimeMargin.Coupled.Indexed.ends_iff_ending` | `DecidableEq ι` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| RegimeMargin | `RegimeMargin.Coupled.Indexed.fates` | `DecidableEq ι` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| RegimeMargin | `RegimeMargin.Coupled.Indexed.setAt_below` | `DecidableEq ι` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| RegimeMargin | `RegimeMargin.Coupled.Indexed.setAt_within` | `DecidableEq ι` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| RegimeMargin | `RegimeMargin.Coupled.Indexed.threshold_falls` | `DecidableEq ι` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| RegimeMargin | `RegimeMargin.Coupled.Indexed.threshold_falls_within` | `DecidableEq ι` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Regrouping | `Web.admits_iff_requiredLevel` | `(t : Nat) → (f : F) → (c : C) → Decidable (W.requires t f c)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Regrouping | `Web.admits_requiredLevel` | `(t : Nat) → (f : F) → (c : C) → Decidable (W.requires t f c)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Regrouping | `Web.regroup_faithful_iff_requiredLevel` | `(t : Nat) → (f : F) → (c : C) → Decidable (W.requires t f c)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Regrouping | `Web.same_admission_iff_requiredLevel` | `(t : Nat) → (f : F) → (c : C) → Decidable (W.requires t f c)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| RegroupingSelection | `Web.group_keeps_selections_iff_faithful` | `(t : Nat) → (f : F) → (c : C) → Decidable (W.requires t f c)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| RegroupingSelection | `Web.merged_requirement_loses_selection` | `(t : Nat) → (f : F) → (c : C) → Decidable (W.requires t f c)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| RelationalIdentity | `Reidentify.exchangeAfter_eq_twistAfter` | `DecidableEq X` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| RelationalIdentity | `RelatedAlike.symmetry` | `DecidableEq X` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| RelationalIdentity | `transpose_cases` | `DecidableEq X` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Reordering | `Reorders.counts` | `(n : Nat) → (x : X) → Decidable (W'.active n x)`；`(n : Nat) → (x : X) → Decidable (W.active n x)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Reordering | `World.commute_counts` | `(n : Nat) → (x : (w.commute t side).Relatum) → Decidable ((w.commute t side).web.active n x)`；`(n : Nat) → (x : w.Relatum) → Decidable (w.web.active n x)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Reordering | `ceasings_moved` | `(a : α) → (n : Nat) → Decidable (p a n)`；`(a : α) → (n : Nat) → Decidable (p' a n)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Reordering | `ceasings_of_iff` | `(a : α) → (n : Nat) → Decidable (p a n)`；`(a : α) → (n : Nat) → Decidable (q a n)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Reordering | `comings_moved` | `(a : α) → (n : Nat) → Decidable (p a n)`；`(a : α) → (n : Nat) → Decidable (p' a n)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Reordering | `comings_of_iff` | `(a : α) → (n : Nat) → Decidable (p a n)`；`(a : α) → (n : Nat) → Decidable (q a n)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| RequisiteVariety | `RequisiteVariety.attain_apart` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| RequisiteVariety | `RequisiteVariety.attained` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| RequisiteVariety | `RequisiteVariety.markBy_apart` | `Decidable (s = r)`；`Decidable (s' = r)` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| RequisiteVariety | `RequisiteVariety.markBy_self` | `Decidable (s = s)` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| RequisiteVariety | `RequisiteVariety.mark_apart` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| RequisiteVariety | `RequisiteVariety.mark_self` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Reserve | `Web.Carries.lasts` | `(t : Nat) → Decidable (W.active t f)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Reserve | `Web.Carries.lasts_within` | `(t : Nat) → Decidable (W.active t f)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Reserve | `Web.Carries.step` | `Decidable (W.active t f)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Reserve | `Web.CarriesAcross.step` | `Decidable (W.active t f)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Reserve | `Web.lasts_on` | `(t : Nat) → Decidable (W.active t f)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Reserve | `Web.redirect_dependent` | `(t : Nat) → (f : F) → Decidable (W.Supported t f)` | 移开依存 / dependence moved | 可判定是它自己的条件 / its own condition |
| Reserve | `Web.redirect_same` | `(t : Nat) → (f : F) → Decidable (W.Supported t f)` | 移开依存 / dependence moved | 可判定是它自己的条件 / its own condition |
| Reserve | `Web.redirect_supported_at` | `(t : Nat) → (f : F) → Decidable (W.Supported t f)` | 移开依存 / dependence moved | 可判定是它自己的条件 / its own condition |
| Resolution | `Web.CarriesAt.lasts` | `(t : Nat) → Decidable (W.active t f)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Resolution | `Web.CarriesIn.lasts_unrefined` | `(t : Nat) → Decidable (W.active t f)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Retrodiction | `Retrodiction.bracket` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Retrodiction | `Retrodiction.bracket_settles_iff` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Retrodiction | `Retrodiction.change_unlocated` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Retrodiction | `Retrodiction.changes_const` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Retrodiction | `Retrodiction.changes_le` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Retrodiction | `Retrodiction.changes_split` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Retrodiction | `Retrodiction.excursion_changes` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Retrodiction | `Retrodiction.moved_changes` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Retrodiction | `Retrodiction.step_changes` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| RightsAndUnanimity | `RightsAndUnanimity.at_i` | `DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| RightsAndUnanimity | `RightsAndUnanimity.at_j` | `DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| RightsAndUnanimity | `RightsAndUnanimity.duo_all` | `DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| RightsAndUnanimity | `RightsAndUnanimity.duo_i` | `DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| RightsAndUnanimity | `RightsAndUnanimity.duo_j` | `DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| RouteFormation | `RouteFormation.not_mem_of_all` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| RuleHandoff | `RuleHandoff.cond_of_ite` | `Decidable c` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| RuleHandoff | `RuleHandoff.some_of_ite` | `Decidable c` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| Runaway | `Flow.BalancesOn.raise` | `DecidableEq C` | 抬高一个条件 / one condition raised | 可判定是它自己的条件 / its own condition |
| Runaway | `Web.Dependent.raise` | `DecidableEq C` | 抬高一个条件 / one condition raised | 可判定是它自己的条件 / its own condition |
| Runaway | `Web.Supported.raise` | `DecidableEq C` | 抬高一个条件 / one condition raised | 可判定是它自己的条件 / its own condition |
| Runaway | `Web.alikeThrough_raise` | `DecidableEq C` | 抬高一个条件 / one condition raised | 可判定是它自己的条件 / its own condition |
| Runaway | `Web.break_not_bounded` | `DecidableEq C` | 抬高一个条件 / one condition raised | 可判定是它自己的条件 / its own condition |
| Runaway | `Web.le_raise` | `DecidableEq C` | 抬高一个条件 / one condition raised | 可判定是它自己的条件 / its own condition |
| Runaway | `Web.observed_raise_couples` | `DecidableEq C` | 抬高一个条件 / one condition raised | 可判定是它自己的条件 / its own condition |
| Runaway | `Web.raise_other` | `DecidableEq C` | 抬高一个条件 / one condition raised | 可判定是它自己的条件 / its own condition |
| SampledSelection | `Flow.WithheldLevels.sample` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| SampledSelection | `Flow.exchanges_sample` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| SampledSelection | `Flow.sample_exchanges` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| SampledSelection | `Flow.sample_unselected_beyond_coupling` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| SampledSelection | `Flow.sample_withhold_given` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| SampledSelection | `Flow.sample_withhold_taken` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| SampledSelection | `Flow.sample_withinCoupling` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| SampledSelection | `Flow.unionPresent_withhold` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| SampledSelection | `Flow.withheld_gated` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| SampledSelection | `Flow.withinCoupling_sample` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `ExchangeFlows.sample_give_absent` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `ExchangeFlows.sample_take_absent` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `Flow.BalancesOn.sample` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `Flow.DissipatesOn.sample` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `Flow.RunsDownOn.sample` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `Flow.RunsDownOn.sample_of_fine` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `Flow.gateBy_dissipates` | `Decidable p` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `Flow.pos_of_gated` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `Flow.sample_acting` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `Flow.sample_acting_on` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `Flow.sample_balances` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `Flow.sample_closed` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `Flow.sample_closedAt_iff` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `Flow.sample_dissipative` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `Flow.sample_give_total` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `Flow.sample_given` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `Flow.sample_given_on` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `Flow.sample_once` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `Flow.sample_take_total` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `Flow.sample_taken` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `Flow.sample_taken_on` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `Flow.sample_taking` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `Flow.sample_taking_on` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `Flow.unionPresent_spec` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `World.sample_balanced` | `DecidableEq w.Relatum` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `World.sample_counted` | `DecidableEq w.Relatum` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `World.sample_dependent` | `DecidableEq w.Relatum` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `World.sample_dissipative` | `DecidableEq w.Relatum` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `World.sample_embodied` | `DecidableEq w.Relatum` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `World.sample_finite` | `DecidableEq w.Relatum` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `World.sample_rests_unrefuted` | `DecidableEq w.Relatum` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `World.sample_survives` | `DecidableEq w.Relatum` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `gateBy_of` | `Decidable p` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `gateBy_of_not` | `Decidable p` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `gateBy_zero` | `Decidable p` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `gate_mem` | `DecidableEq α` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `mem_adjoin` | `DecidableEq α` | 不重复的列表 / a list without repetition | 可判定是它自己的条件 / its own condition |
| Sampling | `mem_insertNew` | `Decidable (a ∈ l)` | 不重复的列表 / a list without repetition | 可判定是它自己的条件 / its own condition |
| Sampling | `mem_of_gateBy_pos` | `Decidable p` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `mem_of_gate_pos` | `DecidableEq α` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `total_gate` | `DecidableEq α` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Sampling | `total_gateBy` | `Decidable p` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| ScaleTypes | `ScaleTypes.below_lt` | `(a b : A) → Decidable (le a b)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| ScaleTypes | `ScaleTypes.below_mono` | `(a b : A) → Decidable (le a b)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| ScaleTypes | `ScaleTypes.indicator_le` | `Decidable p`；`Decidable q` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| ScaleTypes | `ScaleTypes.listed_represented` | `(a b : A) → Decidable (P.le a b)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| SeekingOffSupport | `SeekingOffSupport.one_step_separates` | `DecidableEq Y` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SeekingOffSupport | `SeekingOffSupport.posterior_of_separating_step` | `DecidableEq H`；`DecidableEq X`；`DecidableEq Y` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SeekingOffSupport | `SeekingOffSupport.posterior_part_pos` | `DecidableEq H`；`DecidableEq Y` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SeekingOffSupport | `SeekingOffSupport.posterior_pos_iff_learn` | `DecidableEq H`；`DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SeekingOffSupport | `SeekingOffSupport.posterior_refutes` | `DecidableEq H`；`DecidableEq Y` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SeekingOffSupport | `SeekingOffSupport.prior_order_on_support` | `DecidableEq H`；`DecidableEq Y` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SeekingOffSupport | `SeekingOffSupport.record_mass_pos` | `DecidableEq Y` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SeekingOffSupport | `SeekingOffSupport.seek_on_support` | `DecidableEq Y` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SeekingOffSupport | `SeekingOffSupport.seek_pos_iff_fits` | `DecidableEq Y` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SeekingOffSupport | `SeekingOffSupport.seek_refutes` | `DecidableEq Y` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SeekingOffSupport | `SeekingOffSupport.seek_weight_factor` | `DecidableEq Y` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SeekingOffSupport | `SeekingOffSupport.tied_on_support` | `DecidableEq Y` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Segmentation | `Segmentation.bond_unique` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Segmentation | `Segmentation.no_record_groups` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Segmentation | `Segmentation.transitions_le` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Selection | `Relabel.Equivariant.none_of_full_tie` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Selection | `Relabel.Equivariant.tied` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Selection | `Relabel.Equivariant.untied` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Selection | `Relabel.EquivariantChoice.selects` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Selection | `Relabel.EquivariantChoice.untied` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Selection | `Relabel.EquivariantChoice.withholds_of_full_tie` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Selection | `Relabel.EquivariantValue.const` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Selection | `Relabel.EquivariantValue.full_tie` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Selection | `Relabel.EquivariantValue.level` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Selection | `Relabel.EquivariantValue.tied` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Selection | `Relabel.alone_equivariant` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Selection | `Relabel.entry_equivariant` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Selection | `Relabel.fixed_of_tied` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Selection | `Relabel.map_swap_eq_some` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Selection | `Relabel.selected_alike_iff` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Selection | `Relabel.singled_iff_untied` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Selection | `Relabel.swap_inj` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Selection | `Relabel.swap_left` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Selection | `Relabel.swap_other` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Selection | `Relabel.swap_right` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Selection | `Relabel.swap_swap` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Selection | `Relabel.valued_alike_iff` | `DecidableEq K` | 交换两个值 / exchanging two values | 可判定是它自己的条件 / its own condition |
| Sensitivity | `mixIn_alike_of_insensitiveAt` | `DecidableEq C` | 逐个条件换入 / mixed in condition by condition | 可判定是它自己的条件 / its own condition |
| Sensitivity | `tailLaw_differs` | `(α : Nat → Nat) → Decidable (Becoming.VanishFrom α)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Sensitivity | `tailLaw_insensitive` | `(α : Nat → Nat) → Decidable (Becoming.VanishFrom α)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Sensitivity | `tailLaw_no_least_coupling` | `(α : Nat → Nat) → Decidable (Becoming.VanishFrom α)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Sensitivity | `tailLaw_nonanticipating` | `(α : Nat → Nat) → Decidable (Becoming.VanishFrom α)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Sensitivity | `tailLaw_not_readsFinitely` | `(α : Nat → Nat) → Decidable (Becoming.VanishFrom α)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Sensitivity | `tailLaw_not_sensitive` | `(α : Nat → Nat) → Decidable (Becoming.VanishFrom α)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Sensitivity | `tailLaw_not_through` | `(α : Nat → Nat) → Decidable (Becoming.VanishFrom α)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Sensitivity | `tailLaw_not_through_sensitive` | `(α : Nat → Nat) → Decidable (Becoming.VanishFrom α)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Sensitivity | `tailLaw_reads_from` | `(α : Nat → Nat) → Decidable (Becoming.VanishFrom α)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Sensitivity | `tailLaw_through_from` | `(α : Nat → Nat) → Decidable (Becoming.VanishFrom α)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Sensitivity | `vanishIndicator_eq_of_agree` | `(α : Nat → Nat) → Decidable (Becoming.VanishFrom α)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Sensitivity | `vanishIndicator_eq_one` | `(α : Nat → Nat) → Decidable (Becoming.VanishFrom α)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Sensitivity | `vanishIndicator_eq_zero` | `(α : Nat → Nat) → Decidable (Becoming.VanishFrom α)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Sensitivity | `vanishIndicator_ones` | `(α : Nat → Nat) → Decidable (Becoming.VanishFrom α)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Sensitivity | `vanishIndicator_zeros` | `(α : Nat → Nat) → Decidable (Becoming.VanishFrom α)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| SensitivityWebs | `SensitivityWebs.tailLaw_courseWorld_balanced_iff` | `(α : Nat → Nat) → Decidable (Becoming.VanishFrom α)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| SetPointOptimum | `Optimum.transfer_nearer` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.agreement_kept` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.agrees_every_start_iff` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.all_agree_rest` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.back_from` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.back_held` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.back_to` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.broadcast_holds` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.broadcast_reaches` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.changes_iff` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.coin_at` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.coin_other_sense` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.coined_returns` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.hearBy_held` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.hearBy_keeps_renaming` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.hearBy_other` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.hearBy_refused` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.hearBy_taken` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.hear_back` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.hear_keeps_renaming` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.held_stays` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.keeps_apart_iff` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.kept_at` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.kept_iff` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.majority_held` | `DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.outside_needed` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.outside_returns` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.pair_kept` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.reached_differ_iff` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.runBy_held` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.runBy_other_sense` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.run_agreement_kept` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.run_agrees_every_start_iff` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.run_changes_iff` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.run_from_imposition` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.run_held` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.run_imposed_stays` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.run_keeps_apart_iff` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.run_kept` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.run_kept_iff` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.run_origin` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.run_origin_window` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.run_reads_iff` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.run_reads_kept` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.run_renamed` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.run_renamed_tells_apart_iff` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.run_shared_iff_in_use` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.shared_iff_in_use` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.state_hearings` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.step_at` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.step_from` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.window_hearings` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SharedCodes | `SharedCodes.window_runBy` | `DecidableEq I`；`DecidableEq M` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| ShortDescriptions | `ShortDescriptions.pick_fails` | `Decidable c` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| ShortDescriptions | `ShortDescriptions.pick_holds` | `Decidable c` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| ShortDescriptions | `ShortDescriptions.pick_some` | `Decidable c` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| SituationTraces | `SituationTraces.course_traces_listed` | `DecidableEq A`；`DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SituationTraces | `SituationTraces.distinct_of_occ` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SituationTraces | `SituationTraces.occ_pos` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Situations | `Situations.mul_indicator` | `Decidable c` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| Situations | `Situations.occ_courses` | `DecidableEq A`；`DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Situations | `Situations.occ_courses_once` | `DecidableEq A`；`DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Situations | `Situations.occ_map_cons` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Situations | `Situations.occ_map_pair` | `DecidableEq A`；`DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Situations | `Situations.occ_openSteps` | `DecidableEq A`；`DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Situations | `Situations.situations_of_course_listed` | `DecidableEq A`；`DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Situations | `Situations.situations_take` | `DecidableEq A`；`DecidableEq S` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Situations | `Situations.sum_only` | `DecidableEq α` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Standing | `World.Embodied.standingMarksHold_iff` | `(t : Nat) → (x : w.Relatum) → Decidable (w.web.active t x)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| StrategyProof | `StrategyProof.induced_total` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| StrategyProof | `StrategyProof.induced_trans` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| StrategyProof | `StrategyProof.pairSet_left` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| StrategyProof | `StrategyProof.pairSet_mem` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| StrategyProof | `StrategyProof.pairSet_out` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| StrategyProof | `StrategyProof.pairSet_right` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| StrategyProof | `StrategyProof.pairSet_swap` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| StrategyProof | `StrategyProof.pair_choice_iia` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| StrategyProof | `StrategyProof.pair_sub_triple_ab` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| StrategyProof | `StrategyProof.pair_sub_triple_ac` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| StrategyProof | `StrategyProof.pair_sub_triple_bc` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| StrategyProof | `StrategyProof.randomDictatorship_shared` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| StrategyProof | `StrategyProof.randomDictatorship_unanimous` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| StrategyProof | `StrategyProof.strategyProof_iff_byUpdate` | `DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| StrategyProof | `StrategyProof.tripleSet_first` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| StrategyProof | `StrategyProof.tripleSet_mem` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| StrategyProof | `StrategyProof.update_other` | `DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| StrategyProof | `StrategyProof.update_self` | `DecidableEq V` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| StrategyProof | `StrategyProof.welfare_iia` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| StrategyProof | `StrategyProof.welfare_pareto` | `DecidableEq A` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.sample_idle_balancesOn` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.sample_idle_closedAt` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.sample_idle_dissipatesOn` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.sample_idle_enclosed` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.sample_idle_give` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.sample_idle_not_descends` | `DecidableEq X` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.sample_idle_present` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.sample_idle_runsDownOn` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.sample_idle_take` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.sample_idle_takers` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.sample_moves_acting_iff` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.sample_moves_balancesOn_iff` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.sample_moves_closedAt_iff` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.sample_moves_descends_iff` | `DecidableEq X` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.sample_moves_dissipatesOn_iff` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.sample_moves_give` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.sample_moves_given` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.sample_moves_mem` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.sample_moves_runsDownOn_iff` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.sample_moves_take` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.sample_moves_taken` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.sample_moves_taking_iff` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.sample_not_more` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.stutter_acting_iff` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.stutter_balances_iff` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.stutter_dissipative_iff` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.stutter_given` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.stutter_taken` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.stutter_taking_iff` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `Flow.stutter_transmitsWithin_iff` | `DecidableEq X` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `World.stutter_arisingRecurs_iff` | `DecidableEq w.Relatum` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `World.stutter_ceasingRecurs_iff` | `DecidableEq w.Relatum` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `World.stutter_change_recurs_iff` | `DecidableEq w.Relatum` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `World.stutter_counted_of_section` | `DecidableEq w.Relatum` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `World.stutter_premises_iff` | `DecidableEq w.Relatum` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Stuttering | `stutter_ceasings` | `(a : α) → (t : Nat) → Decidable (p a t)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| Stuttering | `stutter_comings` | `(a : α) → (t : Nat) → Decidable (p a t)` | 计数 / counts | 可判定是它自己的条件 / its own condition |
| SurvivingDraws | `SurvivingDraws.copied_does_not_decay` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SurvivingDraws | `SurvivingDraws.copied_event` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SurvivingDraws | `SurvivingDraws.copied_keeps_law` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| SurvivingDraws | `SurvivingDraws.mass_dirac_at` | `DecidableEq X` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Tail | `TailRuns.indicators_sum` | `Becoming.TailRuns.FalseRule`；`Becoming.TailRuns.VanishRule` | 分辨相同 / tells same from different；造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Tail | `neverIndicator_add_vanishIndicator` | `(s : Nat → Bool) → Decidable (∀ (n : Nat), s n = false)`；`(α : Nat → Nat) → Decidable (Becoming.VanishFrom α)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Tail | `neverIndicator_changedByNoCondition` | `(s : Nat → Bool) → Decidable (∀ (n : Nat), s n = false)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Tail | `neverIndicator_eq_of_agree` | `(s : Nat → Bool) → Decidable (∀ (n : Nat), s n = false)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Tail | `neverIndicator_eq_one` | `(s : Nat → Bool) → Decidable (∀ (n : Nat), s n = false)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Tail | `neverIndicator_eq_zero` | `(s : Nat → Bool) → Decidable (∀ (n : Nat), s n = false)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Tail | `neverIndicator_ones` | `(s : Nat → Bool) → Decidable (∀ (n : Nat), s n = false)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Tail | `neverIndicator_zeros` | `(s : Nat → Bool) → Decidable (∀ (n : Nat), s n = false)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Tail | `neverLaw_differs` | `(s : Nat → Bool) → Decidable (∀ (n : Nat), s n = false)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Tail | `neverLaw_insensitive` | `(s : Nat → Bool) → Decidable (∀ (n : Nat), s n = false)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Tail | `neverLaw_nonanticipating` | `(s : Nat → Bool) → Decidable (∀ (n : Nat), s n = false)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Tail | `neverLaw_not_sensitive` | `(s : Nat → Bool) → Decidable (∀ (n : Nat), s n = false)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Tail | `raisedFrom_false` | `(s : Nat → Bool) → Decidable (∃ n, s n = true)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Tail | `raisedFrom_of` | `(s : Nat → Bool) → Decidable (∃ n, s n = true)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Tail | `tailLaw_eq_wholeLaw` | `(α : Nat → Nat) → Decidable (Becoming.VanishFrom α)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Tail | `vanishIndicator_changedByNoCondition` | `(α : Nat → Nat) → Decidable (Becoming.VanishFrom α)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Tail | `vanishesFrom_never_iff` | `(s : Nat → Bool) → Decidable (∀ (n : Nat), s n = false)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Tail | `vanishesFrom_of` | `(s : Nat → Bool) → Decidable (∀ (n : Nat), s n = false)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Tail | `vanishesFrom_true` | `(s : Nat → Bool) → Decidable (∀ (n : Nat), s n = false)` | 造出指示 / builds an indicator | 可判定是它自己的条件 / its own condition |
| Tower | `Tower.balances_coarser` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Tower | `Tower.changes_within` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Tower | `Tower.dissipative_coarser` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Tower | `Tower.flow_sample` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Tower | `Tower.level_zero` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Tower | `Tower.reads_strict` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Tower | `Tower.strict` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Tower | `Tower.web_sample` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Tower | `Tower.web_zero` | `DecidableEq F` | 较粗的读法 / coarser reading | 可判定是它自己的条件 / its own condition |
| Training | `Training.setOn_lumped` | `(h : F) → (l : Nat → C → Nat) → Decidable (ρ.alike h t₀ m l)` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| Training | `Training.setOn_respects` | `(h : F) → (l : Nat → C → Nat) → Decidable (P h l)` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| Training | `Training.setOn_take_at` | `(h : F) → (l : Nat → C → Nat) → Decidable (P h l)` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| Training | `Training.setOn_take_off` | `(h : F) → (l : Nat → C → Nat) → Decidable (P h l)` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| UnifiedDrawdownBridges | `UnifiedDrawdown.holdersOf_mem` | `DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| UnifiedDrawdownBridges | `UnifiedDrawdown.holdersOf_true_iff` | `DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| UnifiedDrawdownBridges | `UnifiedDrawdown.lookupBy_eq_of_mem` | `DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| UnifiedDrawdownBridges | `UnifiedDrawdown.mem_eraseOne_of_ne` | `DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| UnifiedDrawdownBridges | `UnifiedDrawdown.parametric_local_accounts_depletion` | `DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| UnifiedDrawdownBridges | `UnifiedDrawdown.total_eraseOne` | `DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| UnitsOfSelection | `UnitsOfSelection.Flow.derived_childless_of_inactive` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| UnitsOfSelection | `UnitsOfSelection.Flow.derived_none_against` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| UnitsOfSelection | `UnitsOfSelection.Flow.inactive_whole_childless` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| UnitsOfSelection | `UnitsOfSelection.Flow.own_none_of_inactive_wholes` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| UnitsOfSelection | `UnitsOfSelection.composes_iff_respects` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| UnitsOfSelection | `UnitsOfSelection.composes_of_grouping` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| UnitsOfSelection | `UnitsOfSelection.composes_of_respecting` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| UnitsOfSelection | `UnitsOfSelection.mem_membersOf_iff` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| UnitsOfSelection | `UnitsOfSelection.mem_wholesIn_iff` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| UnitsOfSelection | `UnitsOfSelection.membersOf_total` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| UnitsOfSelection | `UnitsOfSelection.relisted_of_grouping` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| UnitsOfSelection | `UnitsOfSelection.respects_of_composes` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| UnitsOfSelection | `UnitsOfSelection.wholesAlong_members` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| UnitsOfSelection | `UnitsOfSelection.wholesIn_distinct` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| UnitsOfSelection | `UnitsOfSelection.wholesIn_length_le_one` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| UnitsOfSelection | `UnitsOfSelection.wholesOf_follows` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| UnitsOfSelection | `UnitsOfSelection.wholesOf_kids_le_one` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| UnitsOfSelection | `UnitsOfSelection.wholesOf_peopled` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Unrolling | `Learnable.ahead_fixes` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Unrolling | `Learnable.fromWorld_respects` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Unrolling | `Learnable.reading_predicts` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Unrolling | `Learnable.reading_predicts_from` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Unrolling | `Learnable.reads_of_agree` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Unrolling | `LearnableRuns.ahead_fixes` | `DecidableEq R` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Viability | `Viability.agrees_of_within` | `DecidablePred guard` | 守护之步 / a guarded step | 可判定是它自己的条件 / its own condition |
| Viability | `Viability.guardedStep_none` | `DecidablePred guard` | 守护之步 / a guarded step | 可判定是它自己的条件 / its own condition |
| Viability | `Viability.guarded_iff` | `DecidablePred guard` | 守护之步 / a guarded step | 可判定是它自己的条件 / its own condition |
| Viability | `Viability.guarded_never_fails_iff` | `DecidablePred guard` | 守护之步 / a guarded step | 可判定是它自己的条件 / its own condition |
| Viability | `Viability.ready_of_step` | `DecidablePred guard` | 守护之步 / a guarded step | 可判定是它自己的条件 / its own condition |
| Viability | `Viability.step_of_ready` | `DecidablePred guard` | 守护之步 / a guarded step | 可判定是它自己的条件 / its own condition |
| Weighted | `mass_dirac_pos` | `DecidableEq Ω` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weighted | `mem_of_mass_dirac_pos` | `DecidableEq Ω` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.able_of_covers` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.capacityWithout_short` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.capacityWithout_split` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.covers_of_drawsPast` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.drawnAcross_acting` | `DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.drawnAcross_balancesOn` | `DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.drawnAcross_drawsPast` | `DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.drawnAcross_fedOnlyOn` | `DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.drawnAcross_gives` | `DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.firstActiveOther_active` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.firstActiveOther_mem` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.givenFrom_outside` | `DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.gradedDrawn_fedOnlyWithin` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.gradedDrawn_givenFrom_le` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.gradedStoreDrawn_balancesOn` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.gradedStoreDrawn_balances_store` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.gradedStoreDrawn_drawsPast` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.gradedStoreDrawn_fedFromStores` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.gradedStoreDrawn_givenFrom_le` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.gradedStoreDrawn_gives` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.leastDrawn_acting` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.leastDrawn_balancesOn` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.leastDrawn_drawsPast` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.leastDrawn_fedOnlyWithin` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.leastDrawn_given_total` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.leastDrawn_gives` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.least_giving` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.least_giving_from_stores` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.least_giving_of_possible` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.needs_giver_iff_short` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.needs_giver_iff_shortfalls_pos` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.needs_giver_iff_store_short` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.needs_giver_of_short` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.needs_iff_through_short` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.needs_of_class_short` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.otherCapacity_short` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.otherCapacity_split` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.others_le_capacityWithout` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.possible_iff_covers` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.replenishment_le_othersThrough` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.replenishment_le_taken` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.replenishment_split` | `DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.routedCapacity_covers` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.routedDrawn_balancesOn` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.routedDrawn_balances_store` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.routedDrawn_drawsPast` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.routedDrawn_fedThroughStores` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.routedDrawn_give_family` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.routedDrawn_give_store` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.routedDrawn_given_store` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.routedDrawn_not_gives` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.routedDrawn_taken_store` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.routedGive_family` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.routedGive_le` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.routedGive_pos` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.routedGive_store` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.routed_le` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.routed_zero` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.router_of_routed` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.sharedDrawn_acting` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.sharedDrawn_balancesOn` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.sharedDrawn_drawsPast` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.sharedDrawn_fedOnlyWithin` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.sharedDrawn_given_le` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.sharedDrawn_given_members` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.sharedDrawn_gives` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.sharedDrawn_not_gives` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.sharedDrawn_quiet` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.shortCapacity_le` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.shortfall_le_givenFrom` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.shortfalls_le_given` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.storeDrawn_balancesOn` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.storeDrawn_balances_store` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.storeDrawn_drawsPast` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.storeDrawn_fedFromStores` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.storeDrawn_given_store` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.storeDrawn_not_gives` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.storeDrawn_taken_store` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.storeNeed_total_le` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.storesRisen_le_capacity` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Flow.stores_given_le` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Web.mem_shares` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Web.otherCapacity_le` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Web.total_demandAt` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `Web.total_drawnUnit` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| Weightings | `split_by` | `Decidable p` | 分情形 / splits on a case | 可判定是它自己的条件 / its own condition |
| WhatLasts | `WhatLasts.DrawGate.DrainedBy.wholes` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WhatLasts | `WhatLasts.GivesOnlyNeeded.wholes` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WhatLasts | `WhatLasts.SharesNeed.wholes` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WhatLasts | `WhatLasts.WholeLoopInTime.flow` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WhatLasts | `WhatLasts.WholeLoopInTime.of_flow` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WhatLasts | `WhatLasts.memberDraw_wholes` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WhatLasts | `WhatLasts.wholesNet_loop_in_time` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WhatLasts | `WhatLasts.wholes_at_member` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WhatLasts | `WhatLasts.wholes_fed_by_other_kinds` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WhatLasts | `WhatLasts.wholes_flow_loops_in_time` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WhatLasts | `WhatLasts.wholes_flow_plural_loops_in_time` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WhatLasts | `WhatLasts.wholes_flow_premises` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WhatLasts | `WhatLasts.wholes_kinds_loop` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WhatLasts | `WhatLasts.wholes_lasting_premises` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WhatLasts | `WhatLasts.wholes_shared_needs_join` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.More.wholesAlong_more` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.More.wholes_no_capacity` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.More.wholes_unbounded` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholesAlong_balancesOn_iff` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholesAlong_fedBy_iff` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholesAlong_given` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholesAlong_taken` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholesNet_balancesOn_iff` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholesNet_fedBy` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholesNet_of_all` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholesNet_withinFeeding` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholes_acting` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholes_balancesOn_iff` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholes_balances_iff` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholes_capacity` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholes_fedBy_iff` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholes_fedBy_members` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholes_fedClosed` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholes_fedClosed_image` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholes_give_eq_zero_iff` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholes_given` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholes_not_more` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholes_renewers_le` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholes_taken` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholes_takers_le` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholes_takers_regroup` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholes_taking` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Flow.wholes_withinFeeding` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Web.dependence_fails_above` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Web.dependence_fails_frozen` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `Web.wholes_covers` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `count_grouped_le` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `grouped_pos` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `grouped_pos_of_mem` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `total_grouped_swap` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `total_regroup` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholeFlows | `total_single` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholesLasting | `Flow.wholesAlong_fedClosed_iff` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholesLasting | `Web.loweredBy_balances` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholesLasting | `Web.loweredBy_dependent` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholesLasting | `Web.loweredBy_wholes_not_dependent` | `DecidableEq C` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholesLasting | `Web.wholes_supported_of_takes` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholesLasting | `WholesLasting.wholes_consuming_premises` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |
| WholesLastingChecks | `WholesLastingChecks.premises` | `DecidableEq D` | 分辨相同 / tells same from different | 可判定是它自己的条件 / its own condition |

<a id="只在证明中用到可判定性的定理--theorems-using-decidability-only-in-proofs"></a>
## 只在证明中用到可判定性的定理 / Theorems using decidability only in proofs

| 模块 / Module | 定理 / Theorem | 可判定 / Decidability | 理由 / Reason | 另一形式 / Other form |
|---|---|---|---|---|
| ActiveInquiryLoop | `ActiveInquiryLoop.network_threshold_blindness` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Amounts | `Amounts.unmarked_or_marked` | `∀ (t : Nat), P t ∨ ¬P t` | 分情形 / splits on a case | — |
| Amounts | `Amounts.unmarked_within` | `∀ (t : Nat), P t ∨ ¬P t` | 分情形 / splits on a case | — |
| AnsweredBreach | `AnsweredBreach.last_occurrence` | `DecidablePred W` | 找出 / finds | — |
| AnsweredBreach | `AnsweredBreach.return_leaves_unanswered` | `(x : F) → (t : Nat) → Decidable (g x t)` | 找出 / finds | — |
| ArrowAggregation | `ArrowAggregation.arrow` | `DecidableEq A` | 分辨相同 / tells same from different | — |
| ArrowAggregation | `ArrowAggregation.decisive_of_polar` | `DecidableEq A` | 分辨相同 / tells same from different | — |
| ArrowAggregation | `ArrowAggregation.extend_pair` | `DecidableEq A` | 分辨相同 / tells same from different | — |
| ArrowAggregation | `ArrowAggregation.split_blocs` | `DecidableEq A` | 分辨相同 / tells same from different | — |
| ArrowAggregation | `ArrowAggregation.third` | `DecidableEq A` | 分辨相同 / tells same from different | — |
| Attraction | `Law.lossless_iff_none_drawn` | `DecidableEq S` | 分辨相同 / tells same from different | `Law.Lossless.not_drawn`、`Law.none_drawn_merges_nothing`（不判定 / no decision, P67） |
| Attraction | `Law.none_drawn_lossless` | `DecidableEq S` | 分辨相同 / tells same from different | `Law.none_drawn_merges_nothing`（不判定 / no decision, P67） |
| AttractionRuns | `AttractionRuns.lossless_iff_none_drawn` | `DecidableEq S` | 分辨相同 / tells same from different | — |
| BalanceRegions | `Continuity.balancesOn_iff_notGoingOut` | `DecidableEq R` | 分辨相同 / tells same from different | — |
| BalanceRegions | `Continuity.balancesOn_iff_units_paired` | `DecidableEq R` | 分辨相同 / tells same from different | — |
| BalanceRegions | `Continuity.balancing_iff_notGoingOut` | `DecidableEq R` | 分辨相同 / tells same from different | — |
| BalanceRegions | `Continuity.balancing_iff_units_paired` | `DecidableEq R` | 分辨相同 / tells same from different | — |
| BalanceRegions | `Continuity.conservedOn_iff_units_paired` | `DecidableEq R` | 分辨相同 / tells same from different | — |
| BeyondCoupling | `Flow.returning_pool_covers` | `(a b : F) → Decidable (L.WithinReach W a b)` | 找出 / finds | — |
| BeyondCoupling | `Flow.returning_pool_covers_either` | `(a b : F) → Decidable (L.WithinReach W a b)` | 找出 / finds | — |
| BlanketWeights | `BlanketWeights.crossFormOn_of_independentGiven` | `DecidableEq E`；`DecidableEq I` | 分辨相同 / tells same from different | — |
| BlanketWeights | `BlanketWeights.factorsGiven_of_independentGiven` | `DecidableEq E`；`DecidableEq I` | 分辨相同 / tells same from different | — |
| Bundles | `Regimes.joint_enrichment_classified` | `Becoming.Decided (∀ (bundle : Becoming.Activation.Claim → Prop), Becoming.Regimes.freshJoint Becoming.Regimes.Regime.retained bundle → q bundle → Becoming.Regimes.freshJoint Becoming.Regimes.Regime.released bundle)` | 分情形 / splits on a case | — |
| CausalAbstraction | `exactCausal_of_exchange_sensitive_in` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| CausalAbstraction | `exchange_givesAlike_iff_sensitive_in` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| CausalGrowth | `CausalGrowth.continuation_links_one_iff` | `(i j : Nat) → Decidable (c.prec i j)` | 找出 / finds | — |
| CausalGrowth | `CausalGrowth.continuation_links_one_of_rangeIncludes` | `(t i j : Nat) → Decidable ((r'.state t).prec i j)`；`(t i j : Nat) → Decidable ((r.state t).prec i j)` | 找出 / finds | — |
| CausalGrowth | `CausalGrowth.ordered_reach_links_iff` | `(i j : Nat) → Decidable (c.prec i j)` | 找出 / finds | — |
| CausalGrowth | `CausalGrowth.pair_of_not_included` | `(i j : Nat) → Decidable ((r'.state t).prec i j)`；`(i j : Nat) → Decidable ((r.state t).prec i j)` | 找出 / finds | — |
| CausalGrowth | `CausalGrowth.rangeExceeds_iff_pair` | `(t i j : Nat) → Decidable ((r'.state t).prec i j)`；`(t i j : Nat) → Decidable ((r.state t).prec i j)` | 找出 / finds | — |
| CausalGrowth | `CausalGrowth.reach_links` | `(i j : Nat) → Decidable (O i j)` | 找出 / finds | — |
| CausalGrowth | `CausalGrowth.reach_links_iff` | `(i j : Nat) → Decidable (O i j)` | 找出 / finds | — |
| CausalGrowth | `CausalGrowth.reach_links_of_decided` | `∀ (i z j : Nat), O i z ∧ O z j ∨ ¬(O i z ∧ O z j)` | 分情形 / splits on a case | — |
| CausalGrowth | `CausalGrowth.reach_links_within` | `(i j : Nat) → Decidable (O i j)` | 找出 / finds | — |
| CausalGrowth | `CausalGrowth.reach_links_within_of_decided` | `∀ (i z j : Nat), O i z ∧ O z j ∨ ¬(O i z ∧ O z j)` | 分情形 / splits on a case | — |
| CausalGrowth | `CausalGrowth.searchBelow_or` | `∀ (z : Nat), p z ∨ ¬p z` | 分情形 / splits on a case | — |
| Centers | `Flow.exists_reachReturns` | `(a b : F) → Decidable (L.WithinReach W a b)` | 找出 / finds | — |
| Change | `Web.arising_recurs_iff` | `(t : Nat) → (f : F) → Decidable (W.active t f)` | 找出 / finds | 同上 / as for `coming_recurs_iff` |
| Change | `Web.sheng_iff_arises_or_ceases` | `(s : Nat) → (g : F) → Decidable (W.active s g)` | 分情形 / splits on a case | — |
| Change | `Web.unceasing_iff` | `(t : Nat) → (f : F) → Decidable (W.active t f)` | 找出 / finds | `Web.unceasing_iff_decided`（从某步起已定 / decided from some step on） |
| Change | `Web.unceasing_iff_covering` | `(t : Nat) → (f : F) → Decidable (W.active t f)` | 找出 / finds | — |
| Change | `coming_recurs_iff` | `(a : α) → (t : Nat) → Decidable (p a t)` | 找出 / finds | `Recurs.ceasing_not_stopping`、`Recurs.coming_not_stopping`（无前提 / no premise）；`coming_recurs_iff_decided`（从某步起已定 / decided from some step on） |
| Change | `persists` | `(t : Nat) → Decidable (p t)` | 分情形 / splits on a case | `stays_failing`（不成立的持续，不判定 / failing persists, no decision）；`persists_of_em` 示其需要 / shows the need |
| Change | `persists_by_grammar` | `(s : Nat) → Decidable (p s)` | 分情形 / splits on a case | — |
| Change | `positions_of_decided` | `(s : Nat) → Decidable (p s)` | 分情形 / splits on a case | — |
| Change | `sheng_iff_change` | `(s : Nat) → Decidable (p s)` | 分情形 / splits on a case | — |
| ClassifiedBeliefProcesses | `ClassifiedBeliefProcesses.after_empty_or_inhabited` | `Decidable (Generative.InquirySufficiency.InhabitedBelief (Generative.InquirySufficiency.After P sense B a o))` | 分情形 / splits on a case | — |
| ClassifiedBeliefProcesses | `ClassifiedBeliefProcesses.classified_of_decidable` | `(B : S → Prop) → (a : A) → (o : Fin k) → Decidable (Generative.InquirySufficiency.InhabitedBelief (Generative.InquirySufficiency.After P sense B a o))` | 分情形 / splits on a case | — |
| ClassifiedBeliefProcesses | `ClassifiedBeliefProcesses.sufficiency_iff_implication_of_decidable` | `(B : S → Prop) → (a : A) → (o : Fin k) → Decidable (Generative.InquirySufficiency.InhabitedBelief (Generative.InquirySufficiency.After P sense B a o))` | 分情形 / splits on a case | — |
| ConleyListed | `ConleyListed.isolating_iff_positive` | `DecidableRel M.le` | 造出列表 / builds a list | — |
| ConleyListed | `ConleyListed.listed_resolution_preorder` | `DecidableRel M.le` | 造出列表 / builds a list | — |
| ConleySplit | `ConleySplit.entry_split_iff` | `DecidablePred target` | 分情形 / splits on a case | — |
| ConleySplit | `ConleySplit.entry_split_iff_eventually` | `DecidablePred target` | 分情形 / splits on a case | — |
| ConleySplit | `ConleySplit.law_zero_split` | `DecidableEq S` | 分辨相同 / tells same from different | — |
| ConleySplit | `ConleySplit.meets_iff_falls` | `DecidablePred target` | 分情形 / splits on a case | — |
| ConleySplit | `ConleySplit.reach_decided` | `DecidableEq S` | 分辨相同 / tells same from different | — |
| ConleySplit | `ConleySplit.split_iff_enters` | `DecidablePred (Becoming.Law.Returns T)` | 分情形 / splits on a case | — |
| ConleySplit | `ConleySplit.split_of_apartness` | `(a b : S) → Decidable ¬a = b` | 分辨相同 / tells same from different | — |
| ConleySplit | `ConleySplit.zero_split_iff_no_juncture` | `DecidableEq S` | 分辨相同 / tells same from different | — |
| Contacts | `Contacts.answers_iff` | `DecidableEq I` | 分辨相同 / tells same from different | — |
| Contacts | `Contacts.blind_misses` | `DecidableEq I` | 分辨相同 / tells same from different | — |
| Contacts | `Contacts.keeps_data_iff` | `DecidableEq I`；`∀ (i : I), D t i ∨ ¬D t i` | 分辨相同 / tells same from different | — |
| Contacts | `Contacts.keeps_iff_retains` | `DecidableEq I` | 分辨相同 / tells same from different | — |
| Contacts | `Contacts.mem_or_not` | `DecidableEq I` | 分辨相同 / tells same from different | — |
| Contacts | `Contacts.retired_loses` | `DecidableEq I` | 分辨相同 / tells same from different | — |
| Contacts | `Contacts.selections_survive_iff` | `DecidableEq I` | 分辨相同 / tells same from different | — |
| Contacts | `Contacts.survive_data_iff` | `DecidableEq I`；`∀ (i : I), D t i ∨ ¬D t i` | 分辨相同 / tells same from different | — |
| Contacts | `Contacts.through_at_iff` | `DecidableEq I` | 分辨相同 / tells same from different | — |
| Contacts | `Contacts.through_data_iff` | `DecidableEq I`；`∀ (i : I), D i ∨ ¬D i` | 分辨相同 / tells same from different | — |
| Contacts | `Contacts.trace_keeps_of_retains` | `DecidableEq I` | 分辨相同 / tells same from different | — |
| Context | `Contextual.Proper.consistent` | `DecidableEq V` | 分辨相同 / tells same from different | — |
| Context | `Contextual.proper_unit_iff_agree` | `DecidableEq V` | 分辨相同 / tells same from different | — |
| Context | `Contextual.reports_of_proper_with_picker` | `DecidableEq V` | 分辨相同 / tells same from different | — |
| ContextualRuns | `ContextualRuns.noGlobal_run_iff` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Continuation | `Flow.fed_from_beyond` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Continuation | `Flow.fed_from_beyond_from` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Continuation | `Flow.fed_of_not_inward` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Continuation | `Flow.inward_iff_not_fed` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Continuation | `Flow.inward_of_not_fed` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Continuation | `Flow.rising_fed_from_beyond` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Continuation | `Flow.rising_fed_from_beyond_from` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Continuation | `Web.embodiedArising_fed_from_beyond` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| ContinuedClasses | `World.continues_as_alike` | `DecidableEq w.Relatum` | 分辨相同 / tells same from different | — |
| Continuity | `Continuity.balancesOn_iff_conserved` | `DecidableEq R` | 分辨相同 / tells same from different | — |
| Continuity | `Continuity.balancing_iff` | `DecidableEq R` | 分辨相同 / tells same from different | — |
| Continuity | `Continuity.kept_alone` | `DecidableEq R` | 分辨相同 / tells same from different | — |
| ConveyanceBoundaries | `Flow.closures_not_within_region` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| ConveyanceBoundaries | `Flow.region_no_boundary` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| CountedCodes | `CountedCodes.read_relabels` | `DecidableEq F` | 分辨相同 / tells same from different | — |
| CountedCodes | `CountedCodes.unique_greatest_eq` | `DecidableEq F` | 分辨相同 / tells same from different | — |
| Counterfactual | `ExchangeLaw.Nonanticipating.through_of_observed` | `DecidableEq C` | 分辨相同 / tells same from different | `ExchangeLaw.Nonanticipating.through_all`（不判定 / no decision, P80）；逆向 `ExchangeLaw.Through.registers_of_sensitive`（不判定 / the converse, no decision） |
| Counterfactual | `ExchangeLaw.Nonanticipating.through_sensitive` | `DecidableEq C` | 分辨相同 / tells same from different | `ExchangeLaw.Nonanticipating.through_all`（不判定 / no decision, P80）；逆向 `ExchangeLaw.Through.registers_of_sensitive`（不判定 / the converse, no decision） |
| Counterfactual | `alike_of_sensitive_agree` | `DecidableEq C` | 分辨相同 / tells same from different | `ExchangeLaw.Nonanticipating.through_all`（经识一切，不判定 / through registering everything, no decision, P80） |
| Counterfactual | `comparison_through_sensitivity` | `DecidableEq C` | 分辨相同 / tells same from different | `comparison_of_courses`（经律所经的识，不判定 / through a registration the law reads through, no decision, P80） |
| CourseWorlds | `TwoActs.gap_le_carried` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| CourseWorlds | `TwoActs.gap_le_carried_read` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| CourseWorlds | `TwoActs.gap_le_count` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| CourseWorlds | `TwoActs.gap_le_polynomial` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| CourseWorlds | `TwoActs.gap_le_polynomial_before` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| CourseWorlds | `TwoActs.gap_le_polynomial_from` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| CourseWorlds | `carrying_twoActs` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| CourseWorlds | `gap_polynomial_iff_no_loop_worlds` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| CourseWorlds | `gap_within_order_iff_worlds` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| CourseWorlds | `most_difference_courses_worlds` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| CourseWorlds | `most_difference_within_worlds` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| CourseWorlds | `most_difference_worlds` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| CourseWorlds | `runaway_worlds` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| CourseWorlds | `worlds_iff_flows` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Courses | `Courses.claims_every_weighting_iff` | `DecidableEq S` | 造出指示 / builds an indicator | — |
| Courses | `Courses.course_reaches_iff_variant` | `DecidablePred target` | 造出指示 / builds an indicator | — |
| Courses | `Courses.course_resolves_every_iff` | `DecidableEq M` | 分辨相同 / tells same from different | — |
| Courses | `Courses.extension_frontier_exists` | `∀ (a b : S), a ∈ x :: rest → b ∈ x :: rest → Becoming.WeaklyDecided (Becoming.Extension F living b a)` | 找出 / finds | — |
| Courses | `Courses.run_judges_iff` | `DecidableEq K` | 找出 / finds | — |
| Courses | `Courses.run_resolves_explained_iff` | `DecidableEq M` | 分辨相同 / tells same from different | — |
| Courses | `Courses.run_resolves_iff` | `DecidableEq M` | 分辨相同 / tells same from different | — |
| Courses | `Courses.runs_look_right_iff` | `DecidableEq O`；`DecidableEq V` | 分辨相同 / tells same from different | — |
| Courses | `Courses.runs_reading_right_iff` | `DecidableEq O`；`DecidableEq V` | 分辨相同 / tells same from different | — |
| CrossSituational | `CrossSituational.candidates_eq_iff` | `DecidableEq M` | 分辨相同 / tells same from different | — |
| CrossSituational | `CrossSituational.reads_every_iff` | `DecidableEq M` | 分辨相同 / tells same from different | — |
| CrossSituational | `CrossSituational.resolves_explained_iff` | `DecidableEq M` | 分辨相同 / tells same from different | — |
| CrossSituational | `CrossSituational.resolves_iff` | `DecidableEq M` | 分辨相同 / tells same from different | — |
| Cuts | `Flow.GrownBy.beside_iff` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Cuts | `Flow.GrownBy.bypass_iff` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Cuts | `Flow.GrownBy.cut_unchanged_iff` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Cuts | `Flow.GrownBy.system_iff` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Cuts | `Flow.shares_iff_beside` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Cuts | `Flow.system_unchanged_of_single` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Cuts | `Flow.system_unchanged_without_iff` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Cuts | `Flow.withinSystem_two_takers_iff` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| DeadlineCore | `cutAt_of_past` | `∀ (n : Nat), Rec n ∨ ¬Rec n` | 分情形 / splits on a case | — |
| DeadlineCore | `noReturnAt_of_past` | `∀ (n : Nat), Becoming.Recoverable feasible keeps l n ∨ ¬Becoming.Recoverable feasible keeps l n` | 分情形 / splits on a case | — |
| Decidedness | `Counts.over_stretch_decided` | `∀ (a : α), a ∈ as → ∀ (t : Nat), t ∈ Becoming.steps S (n + 1) → Becoming.Decided (p a t)` | 分情形 / splits on a case | — |
| Decidedness | `Decided.and` | `Becoming.Decided p`；`Becoming.Decided q` | 分情形 / splits on a case | — |
| Decidedness | `Decided.ceases` | `Becoming.Decided (p (t + 1))`；`Becoming.Decided (p t)` | 分情形 / splits on a case | — |
| Decidedness | `Decided.comes` | `Becoming.Decided (p (t + 1))`；`Becoming.Decided (p t)` | 分情形 / splits on a case | — |
| Decidedness | `Decided.exists_below` | `∀ (t : Nat), M ≤ t → t < U → Becoming.Decided (P t)` | 分情形 / splits on a case | — |
| Decidedness | `Decided.exists_listed` | `∀ (b : β), b ∈ l → Becoming.Decided (P b)` | 分情形 / splits on a case | — |
| Decidedness | `Decided.exists_mem` | `∀ (b : β), b ∈ l → Becoming.Decided (P b)` | 分情形 / splits on a case | — |
| Decidedness | `Decided.exists_not_in` | `∀ (b : β), b ∈ l → Becoming.Decided (P b)` | 找出 / finds | — |
| Decidedness | `Decided.not` | `Becoming.Decided p` | 分情形 / splits on a case | — |
| Decidedness | `Decided.of_not_not` | `Becoming.Decided p` | 分情形 / splits on a case | — |
| Decidedness | `Decided.weakly` | `Becoming.Decided p` | 分情形 / splits on a case | — |
| Decidedness | `WeaklyDecided.decided_not_not` | `Becoming.WeaklyDecided p` | 分情形 / splits on a case | — |
| Decidedness | `bettered_of_undominated_has` | `∀ (a b : β), a ∈ menu → b ∈ menu → Becoming.Decided (better a b)` | 找出 / finds | — |
| Decidedness | `exists_undominated` | `∀ (a b : β), a ∈ x :: rest → b ∈ x :: rest → Becoming.WeaklyDecided (better a b)` | 找出 / finds | — |
| Decidedness | `exists_undominated_of_acyclic` | `∀ (a b : β), a ∈ x :: rest → b ∈ x :: rest → Becoming.WeaklyDecided (better a b)` | 分情形 / splits on a case | — |
| Decidedness | `undominated_has` | `∀ (a : β), a ∈ menu → Becoming.Decided (P a)` | 分情形 / splits on a case | — |
| Decidedness | `undominated_has_iff` | `∀ (a : β), a ∈ menu → Becoming.Decided (P a)`；`∀ (a b : β), a ∈ menu → b ∈ menu → Becoming.Decided (better a b)` | 找出 / finds | — |
| Decidedness | `undominated_or_bettered` | `∀ (a b : β), a ∈ menu → b ∈ menu → Becoming.WeaklyDecided (better a b)` | 分情形 / splits on a case | — |
| Decidedness | `undominated_or_chain` | `∀ (a b : β), a ∈ x :: rest → b ∈ x :: rest → Becoming.WeaklyDecided (better a b)` | 分情形 / splits on a case | — |
| Diagonal | `Diagonal.alike_of_complete` | `(x : B) → Decidable (x = b)` | 分辨相同 / tells same from different | — |
| Diagonal | `Diagonal.complete_iff_alike` | `DecidableEq B` | 分辨相同 / tells same from different | — |
| Diagonal | `DiagonalRuns.complete_iff_alike` | `DecidableEq B` | 分辨相同 / tells same from different | — |
| Direction | `Direction.exchange_direction` | `Becoming.Decided (Becoming.Lexical.Included (fun e => basic e ∧ W.Admits (Becoming.Direction.exchangeOutcome law part present start acts b e.snd) e.snd e.fst) fun e => basic e ∧ W.Admits (Becoming.Direction.exchangeOutcome law part present start acts a e.snd) e.snd e.fst)` | 分情形 / splits on a case | — |
| Direction | `Direction.grounded_widening_selected` | `∀ (e : F × Nat), W.active e.snd e.fst ∧ ¬Becoming.Web.UnderminingAt e.snd e.fst ∨ ¬(W.active e.snd e.fst ∧ ¬Becoming.Web.UnderminingAt e.snd e.fst)` | 分情形 / splits on a case | — |
| Direction | `Direction.kept_required` | `∀ (l : Nat → C → Nat), Becoming.FrontierFrames.Options (Becoming.Direction.frame W outcome) s l → Becoming.Decided (W.Admits (l e.snd) e.snd e.fst)`；`∀ (l l' : Nat → C → Nat), Becoming.FrontierFrames.Options (Becoming.Direction.frame W outcome) s l → Becoming.FrontierFrames.Options (Becoming.Direction.frame W outcome) s l' → Becoming.WeaklyDecided (better l l')` | 分情形 / splits on a case | — |
| Direction | `Direction.narrowed_not_chosen` | `Becoming.Decided (Becoming.Lexical.Included (fun e => basic e ∧ W.Admits (outcome b e.snd) e.snd e.fst) fun e => basic e ∧ W.Admits (outcome a e.snd) e.snd e.fst)` | 分情形 / splits on a case | — |
| Direction | `Web.unrestricted_iff_grounds_beyond` | `∀ (e : F × Nat), W.active e.snd e.fst ∧ ¬Becoming.Web.UnderminingAt e.snd e.fst ∨ ¬(W.active e.snd e.fst ∧ ¬Becoming.Web.UnderminingAt e.snd e.fst)` | 分情形 / splits on a case | — |
| Dissipation | `Flow.Enclosed.around` | `DecidableEq C` | 造出列表 / builds a list | `Flow.Enclosed.around_not_not`（不判定 / no decision） |
| Distinguishing | `Law.labelled_finite` | `DecidableEq A`；`DecidableEq S` | 分辨相同 / tells same from different | — |
| DivisionAcrossConditions | `DivisionAcrossConditions.assignment_iff_hall` | `DecidableEq A`；`DecidableEq B` | 分辨相同 / tells same from different | — |
| DivisionAcrossConditions | `DivisionAcrossConditions.assignment_iff_indexed_assignment` | `DecidableEq A`；`DecidableEq B` | 分辨相同 / tells same from different | — |
| DivisionAcrossConditions | `DivisionAcrossConditions.division_iff_reachable_provision` | `DecidableEq A`；`DecidableEq B` | 分辨相同 / tells same from different | — |
| DivisionAcrossConditions | `DivisionAcrossConditions.feasible_flow_iff_reachable_provision` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| DivisionAcrossConditions | `DivisionAcrossConditions.hall_iff_indexed_hall` | `DecidableEq A`；`DecidableEq B` | 分辨相同 / tells same from different | — |
| EndogenousTurning | `EndogenousTurning.cascade_twin_free` | `(i : Nat) → Decidable (π i = π x_low)` | 分辨相同 / tells same from different | — |
| EndogenousTurning | `EndogenousTurning.flow_proxy_optimum_collapse` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| Equilibria | `Equilibria.equilibrium_of_no_path` | `∀ (p q : P), Becoming.WeaklyDecided (Becoming.Equilibria.Improves dev better p q)` | 分情形 / splits on a case | — |
| Equilibria | `Equilibria.exists_equilibrium_of_acyclic` | `∀ (p q : P), Becoming.WeaklyDecided (Becoming.Equilibria.Improves dev better p q)` | 分情形 / splits on a case | — |
| Equilibria | `Equilibria.potential_still_within` | `DecidableEq P` | 分辨相同 / tells same from different | — |
| Equilibria | `Equilibria.settle_on_list` | `∀ (q : P), Becoming.WeaklyDecided (Becoming.Equilibria.Improves dev better p q)` | 分情形 / splits on a case | — |
| EvaluativeIndependence | `EvaluativeIndependence.all_iff_not_rivalPredicate_of_decidable` | `∀ (i : I), P i ∨ ¬P i` | 分情形 / splits on a case | — |
| ExchangePremises | `listed_of_em` | `∀ (a : α), a ∈ ps → q a ∨ ¬q a` | 分情形 / splits on a case | — |
| ExchangePremises | `of_not_not` | `Decidable p` | 分情形 / splits on a case | — |
| Feedback | `Flow.Balances.adds_iff_exceeds_of_decidable` | `(t : Nat) → (g : F) → Decidable (sig p t g)` | 分情形 / splits on a case | — |
| FieldElimination | `DiscreteField.met_or_contradicts` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| FiniteCycles | `FiniteCycles.exists_returnsAlong` | `(a b : V) → Decidable (Becoming.WithinClosure rel a b)` | 找出 / finds | — |
| FiniteCycles | `Flow.search` | `(x : F) → Decidable (p x)` | 找出 / finds | — |
| FlowCenters | `Flow.covered_by_returning` | `(a b : F) → Decidable (L.WithinReach W a b)` | 找出 / finds | — |
| FlowCenters | `Flow.returning_influence_unrestricted_iff` | `(a b : F) → Decidable (L.WithinReach W a b)` | 找出 / finds | — |
| FlowCenters | `Flow.returning_influence_unrestricted_iff_invariant` | `(a b : F) → Decidable (L.WithinReach W a b)` | 找出 / finds | — |
| FlowCenters | `Flow.unrestricted_of_returning_standpointInvariant` | `(a b : F) → Decidable (L.WithinReach W a b)` | 找出 / finds | — |
| FormedKinds | `Law.break_by_separating_reading` | `∀ (n : Nat), n ≤ h → Becoming.Decided (E (Becoming.Law.orbit after x n) (Becoming.Law.orbit after y n))` | 分情形 / splits on a case | — |
| FormedKinds | `Law.firstOfKind_arises_iff_read_or_step` | `(n x y : Nat) → Decidable (Becoming.Law.SameFuture (next n) (read n) x y)` | 找出 / finds | — |
| FormedKinds | `Law.firstOfKind_exists` | `(x y : Nat) → Decidable (Becoming.Law.SameFuture step read x y)` | 找出 / finds | — |
| FormedKinds | `Law.firstOfKind_opening` | `(n x y : Nat) → Decidable (Becoming.Law.SameFuture (next n) (reading n) x y)` | 找出 / finds | — |
| FormedKinds | `Law.listed_strictRefinement_iff_read_or_step` | `∀ (x y : S), Becoming.Decided (old x = old y)`；`∀ (x y : S), Becoming.Decided (read x = read y)` | 分情形 / splits on a case | — |
| FormedKinds | `Law.sameFuture_or_parts_before` | `∀ (s t : S), s ∈ l → t ∈ l → Becoming.Decided (read s = read t)` | 分情形 / splits on a case | — |
| FormedKinds | `Law.split_iff_read_or_step_on_orbit` | `∀ (n : Nat), Becoming.Decided (Becoming.Law.SameFuture before old (Becoming.Law.orbit after x n) (Becoming.Law.orbit after y n))` | 分情形 / splits on a case | — |
| FormedKinds | `Law.split_iff_read_or_visible_step` | `∀ (x y : S), E x y ∨ ¬E x y` | 分情形 / splits on a case | — |
| FormedKinds | `Law.strictRefinement_iff_read_or_step` | `∀ (x y : S), Becoming.Law.SameFuture before old x y ∨ ¬Becoming.Law.SameFuture before old x y` | 分情形 / splits on a case | — |
| FormedKinds | `Reaching.keepsWidening_iff_admissions_arise_outside` | `(k : K) → (n : Nat) → Decidable (Q n k)`；`DecidableEq K` | 分辨相同 / tells same from different | — |
| FoundedWholes | `FoundedWholes.cause_of_new_crossing` | `Becoming.Decided (L.GivesAt g c t)` | 分情形 / splits on a case | — |
| FoundedWholes | `FoundedWholes.oneOn_iff_crosses` | `DecidableEq D` | 分辨相同 / tells same from different | — |
| FoundedWholesEnding | `Flow.restored_from_beyond` | `∀ (k : Nat), k < n → Becoming.Decided (I (W.level (T + k)))` | 分情形 / splits on a case | — |
| FreeMass | `FreeMass.hard_table` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| FreeMass | `FreeMass.shattering_wall` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| Frequency | `Saturation.climbs` | `∀ (a : Nat), P a ∨ ¬P a` | 分情形 / splits on a case | — |
| Frequency | `gap_le_count` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Frontier | `Requirement.Routes.decided_basic` | `∀ (n : Bool), Becoming.Decided (q n)` | 分情形 / splits on a case | — |
| Frontier | `Requirement.Routes.decided_classified` | `∀ (n : Bool), Becoming.Decided (q n)` | 分情形 / splits on a case | — |
| Frontier | `Requirement.Routes.decided_gain` | `∀ (n : Bool), Becoming.Decided (q n)` | 分情形 / splits on a case | — |
| Frontier | `Requirement.Routes.formed_of_frontier` | `∀ (n : Bool), Becoming.Decided (q n)` | 分情形 / splits on a case | — |
| Frontier | `Requirement.Routes.left_above_absent` | `∀ (n : Bool), Becoming.Decided (q n)` | 分情形 / splits on a case | — |
| Frontier | `Requirement.Routes.required` | `∀ (n : Bool), Becoming.Decided (q n)` | 分情形 / splits on a case | — |
| Frontier | `Requirement.decided_included_bool` | `∀ (i : Bool), Becoming.Decided (a i)`；`∀ (i : Bool), Becoming.Decided (b i)` | 分情形 / splits on a case | — |
| Frontier | `Requirement.decided_included_sum` | `∀ (i : Unit ⊕ Bool), Becoming.Decided (a i)`；`∀ (i : Unit ⊕ Bool), Becoming.Decided (b i)` | 分情形 / splits on a case | — |
| Frontier | `Requirement.decided_included_sum_of` | `Becoming.Decided (Becoming.Lexical.Included (fun i => a (Sum.inl i)) fun i => b (Sum.inl i))`；`Becoming.Decided (Becoming.Lexical.Included (fun j => a (Sum.inr j)) fun j => b (Sum.inr j))` | 分情形 / splits on a case | — |
| Frontier | `Requirement.decided_included_unit` | `Becoming.Decided (a ())`；`Becoming.Decided (b ())` | 分情形 / splits on a case | — |
| Frontier | `Requirement.decided_of_decidable` | `Decidable p` | 分情形 / splits on a case | — |
| Frontier | `Requirement.frontier_exists` | `∀ (a b : H), eligible a → eligible b → Becoming.WeaklyDecided (better a b)` | 分情形 / splits on a case | — |
| Frontier | `Requirement.required_of_bettered` | `∀ (a : H), eligible a → Becoming.Decided (task a)`；`∀ (a b : H), eligible a → eligible b → Becoming.WeaklyDecided (better a b)` | 分情形 / splits on a case | — |
| Frontier | `Requirement.required_under_every_classification` | `∀ (a : H) (n : N), eligible a → Becoming.Decided (f a n)`；`∀ (a : H), eligible a → Becoming.Decided (formed a)`；`∀ (q : N → Prop) (a b : H), eligible a → eligible b → Becoming.Decided (∀ (n : N), f a n → q n → f b n)`；`∀ (q : N → Prop) (a b : H), eligible a → eligible b → Becoming.WeaklyDecided (Becoming.Lexical.classified p g f q a b)` | 分情形 / splits on a case | — |
| FrontierFrames | `FrontierFrames.Priority.choice_exists` | `∀ (t u : S), Becoming.FrontierFrames.Options F s t → Becoming.FrontierFrames.Options F s u → Becoming.WeaklyDecided (better t u)` | 分情形 / splits on a case | — |
| FrontierFrames | `FrontierFrames.Priority.comparison` | `∀ (s t : S), Becoming.Decided (Becoming.Lexical.Included (fun c => basic c ∧ F.realized t c) fun c => basic c ∧ F.realized s c)` | 分情形 / splits on a case | — |
| FrontierFrames | `FrontierFrames.Priority.kept_required` | `∀ (t : S), Becoming.FrontierFrames.Options F s t → Becoming.Decided (F.realized t c)`；`∀ (t t' : S), Becoming.FrontierFrames.Options F s t → Becoming.FrontierFrames.Options F s t' → Becoming.WeaklyDecided (better t t')` | 分情形 / splits on a case | — |
| FrontierFrames | `Lexical.Frame.above_of_extension` | `Becoming.Decided (Becoming.Lexical.Included (fun c => basic' c ∧ F.realized t c) fun c => basic' c ∧ F.realized s c)` | 分情形 / splits on a case | — |
| FrontierFrames | `Lexical.Frame.comparison_of_decided` | `∀ (s t : S), Becoming.Decided (Becoming.Lexical.Included (fun c => basic' c ∧ F.realized t c) fun c => basic' c ∧ F.realized s c)` | 分情形 / splits on a case | — |
| GaleNetwork | `GaleNetwork.gale_feasible_flow_iff` | `DecidableEq V` | 分辨相同 / tells same from different | — |
| Gated | `Gated.KeptByAt.change_passes` | `∀ (s : S) (a : A), allowed s a ∨ ¬allowed s a` | 分情形 / splits on a case | — |
| Gated | `Gated.change_located` | `DecidableEq R` | 分辨相同 / tells same from different | — |
| Gated | `Gated.leaving_passes_allowed` | `∀ (s : S) (a : A), allowed s a ∨ ¬allowed s a` | 分情形 / splits on a case | — |
| Gated | `Gated.origin_of_decides` | `∀ (a : A), gate a ∨ ¬gate a` | 分情形 / splits on a case | — |
| Gluing | `ParityConstraint.met_or_contradicts` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Gluing | `ParitySystem.global_or_contradicts` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Gluing | `ParitySystem.glues_iff` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Gluing | `ParitySystem.noGlobal_iff` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| GrammarCourse | `Law.learnable_iff_core` | `DecidableEq R` | 分辨相同 / tells same from different | — |
| GrammarCourse | `Law.learnable_of_core_within` | `DecidableEq R` | 分辨相同 / tells same from different | — |
| GrammarCrossing | `«定则内至外之线有出步»` | `∀ (a : α), P a ∨ ¬P a` | 分情形 / splits on a case | — |
| GrammarLaws | `acyclic_exists_local_beginning` | `(y x : α) → Decidable (R y x)` | 找出 / finds | — |
| GrammarMap | `«尽而续可定则有终»` | `∀ (y : α), Becoming.«所及» R L x y → Becoming.«有后» R L y ∨ ¬Becoming.«有后» R L y` | 分情形 / splits on a case | — |
| Granularity | `BranchingTest.holds_either` | `Becoming.Decided (Becoming.BranchingTest.Holds F s φ)`；`Becoming.Decided (Becoming.BranchingTest.Holds F s ψ)` | 分情形 / splits on a case | — |
| Granularity | `Frame.byRecipes_translates` | `Becoming.TestsDecided F` | 找出 / finds | — |
| Granularity | `Frame.holds_byRecipes` | `Becoming.TestsDecided F` | 找出 / finds | — |
| Granularity | `Recipe.holds_after` | `Becoming.TestsDecided F` | 找出 / finds | — |
| Granularity | `Recipe.outcomes` | `Becoming.TestsDecided F` | 造出列表 / builds a list | — |
| GuardHorizon | `GuardHorizon.lost_iff_lose` | `∀ (s : S) (a : A), Generative.Enabled P s a ∨ ¬Generative.Enabled P s a` | 分情形 / splits on a case | — |
| GuardedStep | `Law.stepWhile_toEnd_iff` | `∀ (s : S), can s ∨ ¬can s` | 分情形 / splits on a case | — |
| Handoff | `Handoff.Run.novel_by_handoff` | `(n : Nat) → Decidable (completed n)` | 找出 / finds | — |
| Handoff | `Handoff.Run.relevance_by_handoff_of_unrestricted` | `(n : Nat) → Decidable (completed n)` | 找出 / finds | — |
| Handoff | `Handoff.newContent_by_bound` | `(h : H) → (n : Nat) → Decidable (completed h n)` | 找出 / finds | — |
| Handoff | `Handoff.newContent_by_bound_on_runs` | `(h : H) → (n : Nat) → Decidable (completed h n)` | 找出 / finds | — |
| Handoff | `Handoff.revised_newContent_by_bound_of_unrestricted` | `(h : H) → (n : Nat) → Decidable (completed h n)` | 找出 / finds | — |
| HeldPossible | `Run.adaptive_rule_change_recurs_of_keepsWidening` | `DecidableEq R` | 分辨相同 / tells same from different | — |
| HeldPossible | `Run.begins_of_heldKeepsWidening` | `∀ (n : Nat), Same (r.state n) (r.state (n + 1)) ∨ ¬Same (r.state n) (r.state (n + 1))` | 分情形 / splits on a case | — |
| HeldPossible | `Run.generation_of_heldKeepsWidening` | `∀ (n : Nat), Same (r.state n) (r.state (n + 1)) ∨ ¬Same (r.state n) (r.state (n + 1))` | 分情形 / splits on a case | — |
| HeldPossible | `Run.held_change_located` | `∀ (n : Nat), Same (r.state n) (r.state (n + 1)) ∨ ¬Same (r.state n) (r.state (n + 1))` | 分情形 / splits on a case | — |
| HeldPossible | `Run.held_change_recurs_of_keepsWidening` | `∀ (n : Nat), Same (r.state n) (r.state (n + 1)) ∨ ¬Same (r.state n) (r.state (n + 1))` | 分情形 / splits on a case | — |
| HistoryLanguages | `HistoryLanguages.Feasible.obstruction_locates_changed_profile` | `DecidablePred (Generative.Feasible P s)` | 找出 / finds | — |
| HistoryLanguages | `HistoryLanguages.locate_first_obstruction` | `DecidablePred L` | 找出 / finds | — |
| HistoryLanguages | `HistoryLanguages.obstruction_locates_changed_profile` | `DecidablePred L` | 找出 / finds | — |
| Identification | `Identification.bounded_induction` | `DecidableEq O` | 分辨相同 / tells same from different | — |
| Identification | `Identification.fits_of_no_miss` | `DecidableEq O` | 分辨相同 / tells same from different | — |
| Identification | `Identification.no_miss_persists` | `DecidableEq O` | 分辨相同 / tells same from different | — |
| Identification | `Identification.sameAhead_iff_classes` | `∀ (n m : Nat), Becoming.Decided (o n = o m)` | 分辨相同 / tells same from different | `Identification.sameAhead_iff_within`（N − 1，无前提，判定位置 / no premise, positions decided）；`Identification.sameAhead_iff_below`（2N − 1，无前提 / no premise） |
| Identification | `Law.AgreeTo.decided` | `∀ (s s' : S), s ∈ l → s' ∈ l → Becoming.Decided (o s = o s')` | 分情形 / splits on a case | — |
| Identification | `Law.sameFuture_iff_classes` | `∀ (s s' : S), s ∈ l → s' ∈ l → Becoming.Decided (o s = o s')` | 分辨相同 / tells same from different | `Law.sameFuture_iff_within`（N − 1，无前提，判定位置 / no premise, positions decided）；`Law.sameFuture_classes_unrefuted`（不判定，不被否证 / no decision, refuted by nothing）；`Law.sameFuture_iff_below`（2N − 1，无前提 / no premise） |
| Identity | `Flow.More.unceasingFrom` | `(t : Nat) → (f : F) → Decidable (W.Continues R t f)` | 找出 / finds | — |
| Identity | `Flow.More.unceasing_reidentified` | `(t : Nat) → (f : F) → Decidable (W.active t f)` | 找出 / finds | — |
| Identity | `Flow.More.unceasing_reidentified_covering` | `(s : Nat) → (f : F) → S ≤ s → Decidable (W.active s f)` | 找出 / finds | — |
| Identity | `Web.Census.arisingFrom_of_ceasingFrom` | `(t : Nat) → (f : F) → Decidable (W.Continues R t f)` | 找出 / finds | — |
| Identity | `Web.Census.arisingFrom_of_ceasingFrom_from` | `(t : Nat) → (f : F) → Decidable (W.Continues R t f)` | 找出 / finds | — |
| Identity | `Web.Census.ceasingFrom_of_arisingFrom` | `(t : Nat) → (g : F) → Decidable (W.Continued R t g)` | 找出 / finds | — |
| Identity | `Web.Census.ceasingFrom_of_arisingFrom_from` | `(t : Nat) → (g : F) → Decidable (W.Continued R t g)` | 找出 / finds | — |
| Identity | `Web.arisesFrom_of_more` | `(f : F) → Decidable (W.Continues R t f)` | 找出 / finds | — |
| Identity | `Web.arisingFrom_of_ceasingFrom_covered` | `(t : Nat) → (f : F) → Decidable (W.Continues R t f)` | 找出 / finds | — |
| Identity | `Web.ceasingFrom_of_arisingFrom_covered` | `(t : Nat) → (g : F) → Decidable (W.Continued R t g)` | 找出 / finds | — |
| Identity | `Web.continuation_decided_begin` | `(t : Nat) → (f : F) → Decidable (W.Continues R t f)` | 分情形 / splits on a case | — |
| Identity | `Web.continuation_decided_end` | `(t : Nat) → (g : F) → Decidable (W.Continued R t g)` | 分情形 / splits on a case | — |
| Identity | `Web.unceasingFrom_of_growth` | `(t : Nat) → (f : F) → Decidable (W.Continues R t f)` | 找出 / finds | — |
| Identity | `forces_iff_noSplit` | `DecidableEq F` | 分辨相同 / tells same from different | — |
| InAmounts | `Amounts.totalOf_single` | `∀ (x : X), x = p ∨ ¬x = p` | 分情形 / splits on a case | — |
| InternalModelSufficiency | `InternalModelSufficiency.held_iff_model_from_one` | `DecidableEq A`；`DecidableEq I` | 分辨相同 / tells same from different | — |
| JoinedInTime | `JoinedInTime.OnePieceWithin.feeds_and_fed` | `DecidableEq F` | 分辨相同 / tells same from different | — |
| Junctures | `Branching.loss_passes_juncture_decided` | `∀ (y : S), Becoming.Reach P s y → Becoming.Reach P y s ∨ ¬Becoming.Reach P y s` | 分情形 / splits on a case | — |
| Junctures | `Branching.loss_passes_juncture_decided_from` | `∀ (y : S), Becoming.Reach P s y → Becoming.Reach P y s ∨ ¬Becoming.Reach P y s` | 分情形 / splits on a case | — |
| KeepingWidening | `Flow.gain_given_by_recent_gainer_decided` | `(c : C) → Decidable (W.requires (S + K) f c)`；`(t : Nat) → (g : F) → Decidable (W.Supported t g)` | 分情形 / splits on a case | — |
| KeepingWidening | `KindRelay.inside` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Kernel.Diagonal | `Kernel.Diagonal.alike_of_complete` | `(x : B) → Decidable (x = b)` | 分辨相同 / tells same from different | — |
| Kernel.Diagonal | `Kernel.Diagonal.complete_iff_alike` | `DecidableEq B` | 分辨相同 / tells same from different | — |
| Kernel.FiniteCounting | `Kernel.FiniteCounting.cutAt_of_past` | `∀ (n : Nat), Rec n ∨ ¬Rec n` | 分情形 / splits on a case | — |
| Kernel.FiniteCounting | `Kernel.FiniteCounting.noReturnAt_of_past` | `∀ (n : Nat), Becoming.Kernel.FiniteCounting.Recoverable feasible keeps l n ∨ ¬Becoming.Kernel.FiniteCounting.Recoverable feasible keeps l n` | 分情形 / splits on a case | — |
| Kernel.Modal | `Kernel.Modal.closed_iff_not_fiberSplit` | `(s : S₁) → Decidable (P s)` | 分情形 / splits on a case | — |
| Kernel.Modal | `Kernel.Modal.fiberSplit_iff_not_closed` | `(s : S₁) → Decidable (P s)`；`DecidableEq S₂` | 分辨相同 / tells same from different | — |
| Kernel.Modal | `Kernel.Modal.not_closed_iff_not_not_fiberSplit` | `(s : S₁) → Decidable (P s)` | 分情形 / splits on a case | — |
| LastChange | `LastChange.assured_iff_of_lpo` | `DecidableEq S` | 分辨相同 / tells same from different | — |
| LastChange | `LastChange.decided_of_lpo` | `DecidableEq S` | 分辨相同 / tells same from different | — |
| LastChange | `LastChange.decided_within` | `DecidableEq S` | 分辨相同 / tells same from different | — |
| LastChange | `LastChange.not_not_decided` | `DecidableEq S` | 分辨相同 / tells same from different | — |
| LastChange | `LastChange.not_not_rests` | `DecidableEq S` | 分辨相同 / tells same from different | — |
| LastChange | `LastChange.not_not_settles` | `DecidableEq S` | 分辨相同 / tells same from different | — |
| LastChange | `LastChange.not_not_settles_or_changes` | `DecidableEq S` | 分辨相同 / tells same from different | — |
| LastChange | `LastChange.settles_iff_decided` | `DecidableEq S` | 分辨相同 / tells same from different | — |
| LastChange | `LastChange.settles_of_lpo` | `DecidableEq S` | 分辨相同 / tells same from different | — |
| LastChange | `LastChange.settles_of_no_undoable` | `DecidableEq S` | 分辨相同 / tells same from different | — |
| LastChange | `LastChange.still_within` | `DecidableEq S` | 分辨相同 / tells same from different | — |
| Lasting | `Lasting.TwoChains.branching` | `∀ (k : Nat), Becoming.Decided (α k)`；`∀ (k : Nat), Becoming.Decided (β k)` | 造出列表 / builds a list | — |
| Lasting | `Lasting.list_throughout_not_not` | `∀ (k : Nat) (b : β), Becoming.Decided (Q k b)` | 分情形 / splits on a case | — |
| Lasting | `Lasting.orbit_reaches_iff_variant` | `DecidablePred target` | 造出指示 / builds an indicator | — |
| Lasting | `Lasting.reaches_iff_histories` | `DecidablePred target` | 找出 / finds | — |
| Lasting | `Lasting.reaches_iff_not_lasts` | `DecidablePred target` | 找出 / finds | — |
| Lasting | `Lasting.reaches_of_histories` | `DecidablePred target` | 找出 / finds | — |
| Lasting | `Lasting.reaches_of_not_lasts` | `DecidablePred target` | 找出 / finds | — |
| LastingRuns | `LastingRuns.reaches_iff_not_lasts_courses` | `DecidablePred target` | 找出 / finds | — |
| LastingRuns | `LastingRuns.reaches_iff_runs` | `DecidablePred target` | 找出 / finds | — |
| LastingRuns | `LastingRuns.runs_iff_of_exact` | `DecidablePred target` | 找出 / finds | — |
| Learnable | `Learnable.learnable_iff` | `DecidableEq R` | 找出 / finds | `Learnable.agree_of_rests_both`（必要一侧，对每个学习者，不判定 / the necessary side, of every learner, no decision） |
| Learnable | `Learnable.learnable_of_lumped` | `DecidableEq R` | 找出 / finds | — |
| Learnable | `Learnable.missed_on_one` | `DecidableEq V` | 分辨相同 / tells same from different | — |
| Learnable | `Learnable.still_learnable_iff_lumped` | `DecidableEq R` | 找出 / finds | `Learnable.still_lumped_of_rests`（必要一侧，不判定 / the necessary side, no decision） |
| LearnableRuns | `LearnableRuns.learnable_iff` | `DecidableEq R` | 找出 / finds | — |
| LearnableRuns | `LearnableRuns.learnable_iff_identifies` | `DecidableEq R` | 分辨相同 / tells same from different | — |
| LearnableRuns | `LearnableRuns.learnable_iff_tracks` | `DecidableEq R` | 分辨相同 / tells same from different | — |
| LearnableRuns | `LearnableRuns.still_learnable_iff_lumped` | `DecidableEq R` | 找出 / finds | — |
| Learning | `Learning.claim_missed_on_one` | `DecidableEq O` | 分辨相同 / tells same from different | — |
| Learning | `Learning.determines_lumped_iff` | `DecidableEq K` | 找出 / finds | `Learning.lumped_determines`（无前提的一个方向 / one direction, no premise, P73） |
| Learning | `Learning.eq_of_not_missed` | `DecidableEq O` | 分辨相同 / tells same from different | — |
| Learning | `Learning.every_determines_nothing` | `DecidableEq I` | 分辨相同 / tells same from different | — |
| Learning | `Learning.every_free` | `DecidableEq I` | 分辨相同 / tells same from different | — |
| LearningRuns | `LearningRuns.missed_on_one` | `DecidableEq V` | 分辨相同 / tells same from different | — |
| LearningRuns | `LearningRuns.missed_on_one_of_part` | `DecidableEq R` | 分辨相同 / tells same from different | — |
| LevelCoupling | `ExchangeLaw.Through.crosses_of_unobserved` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| LevelCoupling | `ExchangeLaw.Through.not_respondsByLevel` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| LevelCoupling | `carried_iff_rising` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| LevelCoupling | `crossing_passes` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| LevelCoupling | `crossing_passes_iff` | `(l : C → Nat) → Decidable (W.Admits l T g)`；`DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| LevelCoupling | `crossing_passes_of_support` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| LevelCoupling | `levelLaw_respondsByLevel` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| LevelCoupling | `not_not_obs_iff_respondsByLevel` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| LevelCoupling | `supply_not_carried` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| LevelCoupling | `thresholdLaw_respondsByCrossing` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Lexical | `Lexical.Above.decided` | `Becoming.Decided (Becoming.Lexical.Included (basic a) (basic b))`；`Becoming.Decided (Becoming.Lexical.Included (basic b) (basic a))`；`Becoming.Decided (Becoming.Lexical.Included (gain a) (gain b))`；`Becoming.Decided (Becoming.Lexical.Included (gain b) (gain a))` | 分情形 / splits on a case | — |
| Lexical | `Lexical.classified_extremes_iff_of_decided` | `∀ (n : N), Becoming.Decided (f b n)`；`∀ (q : N → Prop), Becoming.Decided (∀ (n : N), f a n → q n → f b n)` | 分情形 / splits on a case | — |
| Lexical | `Lexical.classified_of_decided` | `Becoming.Decided (∀ (n : N), f a n → q n → f b n)`；`∀ (n : N), Becoming.Decided (f b n)` | 分情形 / splits on a case | — |
| Lexical | `Lexical.classified_of_fresh` | `Becoming.Decided (∀ (n : N), f a n → q n → f b n)`；`∀ (n : N), Becoming.Decided (f b n)` | 分情形 / splits on a case | — |
| Lexical | `Lexical.classified_robust_iff_of_decided` | `∀ (n : N), Becoming.Decided (f b n)`；`∀ (q : N → Prop), Becoming.Decided (∀ (n : N), f a n → q n → f b n)` | 分情形 / splits on a case | — |
| Likeness | `BranchingTest.apart_from_listed` | `∀ (y : S'), Becoming.Decided (q y)` | 找出 / finds | — |
| Likeness | `Chains.outcomes` | `∀ (k : Nat), Becoming.Decided (α k)`；`∀ (k : Nat), Becoming.Decided (β k)` | 造出列表 / builds a list | — |
| Likeness | `Chains.outcomesListed` | `∀ (k : Nat), Becoming.Decided (α k)`；`∀ (k : Nat), Becoming.Decided (β k)` | 造出列表 / builds a list | — |
| Likeness | `Decided.exists_not_of_listed` | `∀ (b : β), Becoming.Decided (P b)` | 找出 / finds | — |
| Likeness | `Decided.exists_of_listed` | `∀ (b : β), Becoming.Decided (P b)` | 分情形 / splits on a case | — |
| Likeness | `Decided.forall_in` | `∀ (b : β), b ∈ l → Becoming.Decided (P b)` | 分情形 / splits on a case | — |
| Likeness | `Decided.forall_of_listed` | `∀ (b : β), Becoming.Decided (P b)` | 分情形 / splits on a case | — |
| Likeness | `Decided.iff` | `Becoming.Decided p`；`Becoming.Decided q` | 分情形 / splits on a case | — |
| Likeness | `Decided.imp` | `Becoming.Decided p`；`Becoming.Decided q` | 分情形 / splits on a case | — |
| Likeness | `EitherThroughout.list` | `∀ (k : Nat) (b : β), Becoming.Decided (P k b)` | 找出 / finds | — |
| Likeness | `LLPO.FirstAt.decided` | `∀ (k : Nat), Becoming.Decided (α k)` | 分情形 / splits on a case | — |
| Likeness | `LLPO.FirstAt.of_holds` | `∀ (k : Nat), Becoming.Decided (α k)` | 找出 / finds | — |
| Likeness | `LLPO.Interleave.decided` | `∀ (k : Nat), Becoming.Decided (α k)`；`∀ (k : Nat), Becoming.Decided (β k)` | 分情形 / splits on a case | — |
| Likeness | `LLPO.decidable` | `(n : Nat) → Decidable (γ n)` | 造出指示 / builds an indicator | — |
| Likeness | `OutcomesListed.forth_decided` | `∀ (t : S) (t' : S'), Becoming.Decided (R t t')` | 分情形 / splits on a case | — |
| Likeness | `OutcomesListed.matched_decided` | `∀ (t : S) (t' : S'), Becoming.Decided (R t t')` | 分情形 / splits on a case | — |
| Likeness | `OutcomesListed.unmatched` | `∀ (t : S) (t' : S'), Becoming.Decided (R t t')` | 找出 / finds | — |
| Likeness | `drops_somewhere` | `∀ (k : Nat), Becoming.Decided (P k x)` | 找出 / finds | — |
| Likeness | `forth_decided` | `∀ (t : S) (t' : S'), Becoming.Decided (R t t')` | 分情形 / splits on a case | — |
| Likeness | `stops_decreasing` | `∀ (k : Nat) (x : X), Becoming.Decided (P k x)` | 找出 / finds | — |
| Likeness | `unmatched_of_not_forth` | `∀ (t : S) (t' : S'), Becoming.Decided (R t t')` | 找出 / finds | — |
| LineOnAStock | `LineOnAStock.line_or_none` | `DecidablePred S` | 找出 / finds | — |
| LinearGluing | `LinearSystem.unmet_of_contradicts` | `DecidableEq A` | 分辨相同 / tells same from different | — |
| ListedWebs | `ListedWebs.forces_iff_noSplit` | `DecidableEq F` | 分辨相同 / tells same from different | — |
| Listing | `Flow.standing_lowers_decided` | `Becoming.IdentityDecided ds` | 造出列表 / builds a list | — |
| Listing | `Web.arising_of_ceasing_listing` | `(t : Nat) → (a b : F) → a ∈ l t → b ∈ l t → Decidable (a = b)`；`(t : Nat) → (f : F) → Decidable (W.active t f)` | 找出 / finds | `Web.arising_of_ceasing`（给定普查；此处还用 `listOnce` 造普查 / a supplied census; here `listOnce` also constructs it, P77） |
| Listing | `listsOnceBy_of_decided` | `∀ (a b : α), a ∈ l → b ∈ l → Becoming.Decided (R a b)` | 造出列表 / builds a list | — |
| Listing | `listsOnce_of_decided` | `Becoming.IdentityDecided l` | 造出列表 / builds a list | — |
| Listing | `of_listsOnce` | `Becoming.IdentityDecided l` | 造出列表 / builds a list | — |
| ListingRefutations | `Flow.boundary_crossed_listing` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| ListingRefutations | `Flow.fed_from_beyond_from_listing` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| ListingRefutations | `Flow.fed_from_beyond_listing` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| ListingRefutations | `Flow.region_not_a_cut_listing` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| ListingRefutations | `Flow.rising_fed_from_beyond_from_listing` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| ListingRefutations | `Flow.rising_fed_from_beyond_listing` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| ListingRefutations | `Web.embodiedArising_fed_from_beyond_listing` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| Locality | `Covers.coming_from_of_ceasing` | `(a : α) → (t : Nat) → Decidable (p a t)` | 找出 / finds | `Covers.not_not_coming_from`（无前提 / no premise, P48） |
| Locality | `Covers.within` | `(a : α) → (t : Nat) → Decidable (p a t)` | 找出 / finds | — |
| Locality | `Steps.along_decided` | `(a : α) → (t : Nat) → Decidable (p a t)` | 分情形 / splits on a case | — |
| Locality | `coming_of_ceasing_covered` | `(a : α) → (t : Nat) → Decidable (p a t)` | 找出 / finds | `Covers.not_not_coming_from`、`Covers.ceasing_not_recurring`（无前提 / no premise, P48） |
| Loops | `gap_le_polynomial` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Loops | `gap_polynomial_iff_no_loop` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Loops | `most_difference_within` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| LossMatching | `Frame.exists_fresh` | `DecidableEq C` | 找出 / finds | — |
| LossMatching | `Frame.strictLossMatch_iff_length_of_alike` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| LumpedSeeking | `LumpedSeeking.single_le_evidence` | `DecidableEq α` | 分辨相同 / tells same from different | — |
| MapInstances | `Web.end_of_gone` | `∀ (y : Nat × F), Becoming.«所及» (Becoming.Web.continuationStep R) W.activityClass x y → Becoming.«有后» (Becoming.Web.continuationStep R) W.activityClass y ∨ ¬Becoming.«有后» (Becoming.Web.continuationStep R) W.activityClass y` | 分情形 / splits on a case | — |
| MapInstances | `Web.ends_or_reaches` | `∀ (y : Nat × F), Becoming.«所及» (Becoming.Web.continuationStep R) E x y → Becoming.«有后» (Becoming.Web.continuationStep R) E y ∨ ¬Becoming.«有后» (Becoming.Web.continuationStep R) E y` | 分情形 / splits on a case | — |
| MapRegions | `Map.«后守之定则LPO»` | `Becoming.«后守» Becoming.Map.step Becoming.«一» (fun n m => Becoming.Map.Settles.sequence p n = Becoming.Map.Settles.sequence p m) 0 ∨ ¬Becoming.«后守» Becoming.Map.step Becoming.«一» (fun n m => Becoming.Map.Settles.sequence p n = Becoming.Map.Settles.sequence p m) 0` | 分情形 / splits on a case | — |
| MapRegions | `Map.«生成之定则WLPO»` | `Becoming.«生成» Becoming.Map.step Becoming.«一» (fun n m => Becoming.Map.Settles.sequence p n = Becoming.Map.Settles.sequence p m) 0 ∨ ¬Becoming.«生成» Becoming.Map.step Becoming.«一» (fun n m => Becoming.Map.Settles.sequence p n = Becoming.Map.Settles.sequence p m) 0` | 分情形 / splits on a case | — |
| ModelStatements | `ModelStatements.response_not_fixed_reading` | `(h : F) → (t : Nat) → (m : Nat → C → Nat) → Decidable (Becoming.ModelStatements.couplingAlike W obs h t l m)` | 分辨相同 / tells same from different | — |
| MoveFormation | `lumped_upto_iff` | `DecidableEq K` | 分辨相同 / tells same from different | — |
| MoveFormation | `no_policy_upto_iff` | `DecidableEq A`；`DecidableEq K` | 找出 / finds | — |
| MoveFormation | `throughout_or_fails` | `(n : Nat) → Decidable (p n)` | 找出 / finds | — |
| NeededParts | `NeededParts.needs_part_iff_alone` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| Novelty | `upto_or_fails` | `(n : Nat) → Decidable (p n)` | 找出 / finds | — |
| OneEndWhateverOrder | `OneEndWhateverOrder.joinable_iff_common_end` | `DecidableRel R` | 找出 / finds | — |
| OneEndWhateverOrder | `OneEndWhateverOrder.one_end_of_joinable_forks` | `DecidableRel R` | 找出 / finds | — |
| OneEndWhateverOrder | `OneEndWhateverOrder.reaches_irreducible` | `DecidableRel R` | 找出 / finds | — |
| OneEndWhateverOrder | `OneEndWhateverOrder.schedules_agree_by_rank` | `DecidableRel R` | 分辨相同 / tells same from different | — |
| Openness | `Flow.Enclosed.aroundStanding` | `DecidableEq C` | 造出列表 / builds a list | `Flow.Enclosed.aroundStanding_not_not`（不判定 / no decision） |
| Openness | `Listed.few_of_quiet` | `(a : α) → (t : Nat) → Decidable (p a t)` | 找出 / finds | `Listed.few_of_stop_unrefuted`（不判定 / no decision, P58） |
| Openness | `World.CountedBy.arising_iff_ceasing` | `(t : Nat) → (x : w.Relatum) → Decidable (w.web.active t x)` | 找出 / finds | — |
| Openness | `World.CountedWithin.arising_iff_ceasing` | `(t : Nat) → (x : w.Relatum) → Decidable (w.web.active t x)` | 找出 / finds | — |
| Openness | `World.Finite.countedWithin` | `(t : Nat) → (x : w.Relatum) → Decidable (w.web.active t x)` | 造出列表 / builds a list | — |
| Openness | `World.arising_of_ceasing` | `(t : Nat) → (x : w.Relatum) → Decidable (w.web.active t x)` | 找出 / finds | — |
| Openness | `comes_after` | `(t : Nat) → Decidable (p t)` | 找出 / finds | `comes_after_unrefuted`（不判定，那一步不能被否证 / no decision, the step unrefuted） |
| Optimum.Exchange | `Optimum.Above.floor_or_full` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| Optimum.Exchange | `Optimum.Above.full` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| Optimum.Exchange | `Optimum.Above.room` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| Optimum.Exchange | `Optimum.optimum_beyond` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| Optimum.Exchange | `Optimum.optimum_lowers_iff` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| Optimum.Exchange | `Optimum.optimum_untouched` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| Optimum.Exchange | `Web.optimum_broken_iff_capacity` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| Optimum.LevelsAndCourses | `Optimum.course_beyond` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| Optimum.LevelsAndCourses | `Optimum.last_before` | `DecidablePred P` | 找出 / finds | — |
| Optimum.LevelsAndCourses | `Web.course_drawn_unbounded` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| Optimum.LevelsAndCourses | `Web.course_drawn_within` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| Optimum.LevelsAndCourses | `Web.course_ended_drawn` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| Optimum.LevelsAndCourses | `Web.course_kept_iff` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| Optimum.LevelsAndCourses | `Web.course_lost_iff` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| OrderNormal | `Footprinted.decidesIdle_iff` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| OrderNormal | `Footprinted.least_exists_iff` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| ParityReadings | `ParitySystem.freeFrame_iff` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| ParityReadings | `ParitySystem.world_free_iff` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Parting | `Parting.free_open` | `DecidableEq V` | 分辨相同 / tells same from different | `Parting.free_parts_after` 与 `Parting.not_right_on_both`（无前提：不在两个运行上都对 / no premise: not right on both runs, P116） |
| Parting | `Parting.late_statesBelow` | `DecidableEq R` | 分辨相同 / tells same from different | — |
| Parting | `Parting.some_right_iff` | `(x : S) → (a : A) → (y : S) → Decidable (P.step x a y)`；`DecidableEq R` | 可达 / reached | — |
| Parting | `Parting.unparted_at_of_late` | `DecidableEq R` | 分辨相同 / tells same from different | — |
| Parting | `Parting.unparted_iff` | `DecidableEq R` | 分辨相同 / tells same from different | `Parting.unparted_iff` 的正向与 `Parting.not_right_on_both`（不判定 / the forward direction and the parting law, no decision, P116） |
| Persistence | `Web.persisting_census` | `(t : Nat) → (f : F) → Decidable ((W.persisting h).Continues R t f)`；`(t : Nat) → (g : F) → Decidable ((W.persisting h).Continued R t g)` | 找出 / finds | — |
| Persistence | `World.arises_fixed_iff` | `DecidableEq w.Relatum` | 分辨相同 / tells same from different | — |
| Persistence | `World.arises_fixed_iff_sheng` | `DecidableEq w.Relatum` | 分辨相同 / tells same from different | — |
| Persistence | `World.ceases_fixed_iff` | `DecidableEq w.Relatum` | 分辨相同 / tells same from different | — |
| Persistence | `World.ceases_fixed_iff_wang` | `DecidableEq w.Relatum` | 分辨相同 / tells same from different | — |
| Persistence | `World.fixed_iff` | `DecidableEq w.Relatum` | 分辨相同 / tells same from different | — |
| PlaceTransitionNets | `Net.StrictSubinvariant.dissipative` | `DecidableEq P` | 分辨相同 / tells same from different | — |
| PlaceTransitionNets | `Net.change_stops_unrefuted` | `DecidableEq P` | 分辨相同 / tells same from different | — |
| PlaceTransitionNets | `Net.dissipative_iff` | `DecidableEq P` | 分辨相同 / tells same from different | — |
| PlaceTransitionNets | `Net.marking_stops_unrefuted` | `DecidableEq P` | 分辨相同 / tells same from different | — |
| PlaceTransitionNets | `Net.rests_unrefuted` | `DecidableEq P`；`DecidableEq T` | 分辨相同 / tells same from different | — |
| PlaceTransitionNets | `Net.taking_not_recurring` | `DecidableEq P` | 分辨相同 / tells same from different | — |
| PlaceTransitionNets | `Net.total_eq_closed` | `DecidableEq P` | 分辨相同 / tells same from different | — |
| PlaceTransitionNets | `Net.world_dissipative` | `DecidableEq P`；`DecidableEq T` | 分辨相同 / tells same from different | — |
| PlaceTransitionNets | `Net.world_total_eq` | `DecidableEq P`；`DecidableEq T` | 分辨相同 / tells same from different | — |
| PoolResponse | `ExchangeLaw.Through.acts_separate_member` | `∀ (g : F), g ∈ members → Becoming.Decided (W.AlikeThroughUpTo obs g l l' t)` | 分情形 / splits on a case | — |
| PoolResponse | `ExchangeLaw.acts_alike_all_iff` | `(h : F) → (t : Nat) → (m : Nat → C → Nat) → Decidable (W.AlikeThroughUpTo obs h l m t)` | 分辨相同 / tells same from different | — |
| PoolResponse | `ExchangeLaw.response_not_fixed_by_coupling` | `(h : F) → (t : Nat) → (m : Nat → C → Nat) → Decidable (W.AlikeThroughUpTo obs h l m t)` | 分辨相同 / tells same from different | — |
| PooledShares | `PooledShares.kept_every_positive_weighting_list_iff` | `DecidableEq K` | 分辨相同 / tells same from different | — |
| PooledShares | `PooledShares.own_mix_beats_list_iff` | `DecidableEq K` | 分辨相同 / tells same from different | — |
| Population | `Flow.More.unceasing` | `(t : Nat) → (f : F) → Decidable (W.active t f)` | 找出 / finds | — |
| Population | `Flow.More.unceasing_covering` | `(s : Nat) → (f : F) → S ≤ s → Decidable (W.active s f)` | 找出 / finds | — |
| Population | `Listed.ceasing_of_coming` | `(a : α) → (t : Nat) → Decidable (p a t)` | 找出 / finds | — |
| Population | `Listed.ceasing_of_returning` | `(a : α) → (t : Nat) → Decidable (p a t)` | 找出 / finds | — |
| Population | `Listed.coming_iff_ceasing` | `(a : α) → (t : Nat) → Decidable (p a t)` | 找出 / finds | — |
| Population | `Listed.coming_of_ceasing` | `(a : α) → (t : Nat) → Decidable (p a t)` | 找出 / finds | — |
| Population | `Web.DependenceCensus.forming_iff_dissolving` | `(t : Nat) → (g : F) → (c : C) → Decidable (W.requires t g c)` | 找出 / finds | — |
| Population | `Web.DependenceCensus.forming_of_dissolving` | `(t : Nat) → (g : F) → (c : C) → Decidable (W.requires t g c)` | 找出 / finds | — |
| Population | `Web.arises_of_more` | `(t : Nat) → (f : F) → Decidable (W.active t f)` | 找出 / finds | — |
| Population | `Web.unceasing_iff_bounded` | `(t : Nat) → (f : F) → Decidable (W.active t f)` | 找出 / finds | — |
| Population | `Web.unceasing_of_growth` | `(t : Nat) → (f : F) → Decidable (W.active t f)` | 找出 / finds | — |
| Population | `came_between` | `(t : Nat) → Decidable (q t)` | 找出 / finds | — |
| Population | `came_between_from` | `(s : Nat) → S ≤ s → Decidable (q s)` | 找出 / finds | — |
| Population | `search` | `(a : α) → Decidable (p a)` | 找出 / finds | — |
| PositionTerms | `PositionTerms.keeps_iff_same_terms` | `DecidableEq α` | 分辨相同 / tells same from different | — |
| PremiseWitnesses | `Weighting.increasing_iff_by_one` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| PremiseWitnesses | `Weighting.reach_of_beyond` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| PremiseWitnesses | `Weighting.widensOn_iff_reach` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| Premises | `World.Finite.counted` | `(t : Nat) → (x : w.Relatum) → Decidable (w.web.active t x)` | 造出列表 / builds a list | — |
| Premises | `World.counted_of_ever` | `(t : Nat) → (x : w.Relatum) → Decidable (w.web.active t x)` | 造出列表 / builds a list | — |
| Presence | `Presence.antichain_present` | `∀ (a b : Nat), Becoming.WeaklyDecided (c.prec a b)` | 分情形 / splits on a case | — |
| Presence | `Presence.antichain_present_course` | `∀ (a b : Nat), Becoming.WeaklyDecided (c.prec a b)` | 分情形 / splits on a case | — |
| Presence | `Presence.before_of_weakly` | `∀ (a b : Nat), Becoming.WeaklyDecided (c.prec a b)` | 分情形 / splits on a case | — |
| Presence | `Presence.before_some_course` | `∀ (a b : Nat), Becoming.WeaklyDecided (c.prec a b)` | 分情形 / splits on a case | — |
| Presence | `Presence.before_some_iff` | `∀ (a b : Nat), Becoming.WeaklyDecided (c.prec a b)` | 分情形 / splits on a case | — |
| Presence | `Presence.either_order` | `∀ (a b : Nat), Becoming.WeaklyDecided (c.prec a b)` | 分情形 / splits on a case | — |
| Presence | `Presence.either_order_course` | `∀ (a b : Nat), Becoming.WeaklyDecided (c.prec a b)` | 分情形 / splits on a case | — |
| Presence | `Presence.future_of_together_every` | `(a b : Nat) → Decidable (c.prec a b)` | 分情形 / splits on a case | — |
| Presence | `Presence.least_iff_only_link` | `(a b : Nat) → Decidable (c.prec a b)` | 找出 / finds | — |
| Presence | `Presence.past_every_course` | `(a b : Nat) → Decidable (c.prec a b)` | 分情形 / splits on a case | — |
| Presence | `Presence.past_every_iff` | `(a b : Nat) → Decidable (c.prec a b)` | 分情形 / splits on a case | — |
| Presence | `Presence.past_largest` | `(a b : Nat) → Decidable (c.prec a b)` | 分情形 / splits on a case | — |
| Presence | `Presence.past_largest_course` | `(a b : Nat) → Decidable (c.prec a b)` | 分情形 / splits on a case | — |
| Presence | `Presence.prec_iff_every` | `(a b : Nat) → Decidable (c.prec a b)` | 分情形 / splits on a case | — |
| Presence | `Presence.prec_iff_every_course` | `(a b : Nat) → Decidable (c.prec a b)` | 分情形 / splits on a case | — |
| Presence | `Presence.present_every_iff` | `(a b : Nat) → Decidable (c.prec a b)` | 分情形 / splits on a case | — |
| Presence | `Presence.present_some_course` | `∀ (a b : Nat), Becoming.WeaklyDecided (c.prec a b)` | 分情形 / splits on a case | — |
| Presence | `Presence.present_some_iff_link` | `∀ (a b : Nat), Becoming.WeaklyDecided (c.prec a b)` | 分情形 / splits on a case | — |
| Presence | `Presence.table_of` | `∀ (x : Nat), Becoming.Decided (Q x)` | 分情形 / splits on a case | — |
| Presence | `Presence.together_every_course` | `(a b : Nat) → Decidable (c.prec a b)` | 分情形 / splits on a case | — |
| Presence | `Presence.together_every_iff` | `(a b : Nat) → Decidable (c.prec a b)` | 分情形 / splits on a case | — |
| Presence | `Presence.together_some_course` | `∀ (a b : Nat), Becoming.WeaklyDecided (c.prec a b)` | 分情形 / splits on a case | — |
| Presence | `Presence.together_some_iff` | `∀ (a b : Nat), Becoming.WeaklyDecided (c.prec a b)` | 分情形 / splits on a case | — |
| Presence | `Presence.weakly_above` | `∀ (a b : Nat), Becoming.WeaklyDecided (c.prec a b)` | 分情形 / splits on a case | — |
| Presence | `Presence.weakly_exists_below` | `∀ (t : Nat), t < U → Becoming.WeaklyDecided (P t)` | 分情形 / splits on a case | — |
| Propagation | `ExchangeLaw.carrying_respondsWithin` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Propagation | `ExchangeLaw.exchangeGap_le_shares` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Propagation | `ExchangeLaw.exchangeGap_le_strengths` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Propagation | `ExchangeLaw.exchangeGap_le_strengths_listed` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Propagation | `ExchangeLaw.insensitiveAt_iff_strength_zero` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Propagation | `ExchangeLaw.sensitive_iff_strength` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Propagation | `gap_le_carried` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Propagation | `levels_alike_of_not_conveyed` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Propagation | `most_difference_arrives` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| ReadingLoop | `ReadingLoop.alike_of_kept` | `DecidableEq S` | 分辨相同 / tells same from different | — |
| ReadingLoop | `ReadingLoop.alike_within` | `DecidableEq S` | 分辨相同 / tells same from different | — |
| ReadingSchedule | `ReadingSchedule.density` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| ReadingSchedule | `ReadingSchedule.keeps_density` | `DecidableEq C`；`DecidableEq X` | 分辨相同 / tells same from different | — |
| ReadingSchedule | `ReadingSchedule.keeps_iff_within` | `DecidableEq C`；`DecidableEq X` | 分辨相同 / tells same from different | — |
| ReadingSchedule | `ReadingSchedule.keeps_of_half` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| ReadingSchedule | `ReadingSchedule.keeps_of_within` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| ReadingSchedule | `ReadingSchedule.pool_density` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| ReadingSchedule | `ReadingSchedule.read_or_unread` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| ReadingSchedule | `ReadingSchedule.spare_not_enough` | `DecidableEq C`；`DecidableEq X` | 分辨相同 / tells same from different | — |
| ReadingSchedule | `ReadingSchedule.within_iff` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| ReadingSchedule | `ReadingSchedule.within_of_keeps` | `DecidableEq C`；`DecidableEq X` | 分辨相同 / tells same from different | — |
| ReadingsSelected | `ReadingsSelected.counted_alike_iff` | `DecidableEq A` | 分辨相同 / tells same from different | — |
| Readout | `Readout.commonWitness_or_covered` | `DecidableEq D` | 找出 / finds | — |
| Readout | `Readout.judges_iff_lumpedOn` | `DecidableEq K` | 找出 / finds | — |
| Readout | `Readout.no_common_report_envelopes_iff` | `DecidableEq D` | 找出 / finds | — |
| Readout | `Readout.no_common_report_iff` | `DecidableEq D` | 找出 / finds | — |
| Refinement | `Refining.grow` | `∀ (k : Nat) (x y : X), x ∈ l → y ∈ l → Becoming.Decided (R k x y)` | 分情形 / splits on a case | — |
| Refinement | `Refining.steady_or_grown` | `∀ (k : Nat) (x y : X), x ∈ l → y ∈ l → Becoming.Decided (R k x y)` | 找出 / finds | — |
| Refinement | `Refining.steady_within` | `∀ (k : Nat) (x y : X), x ∈ l → y ∈ l → Becoming.Decided (R k x y)` | 找出 / finds | — |
| Regulation | `Regulation.first_index` | `DecidablePred P` | 找出 / finds | — |
| Regulation | `Regulation.first_or_nowhere` | `DecidablePred P` | 找出 / finds | — |
| RelationalIdentity | `RelatedAlike.symmetryOrbit` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| RelationalIdentity | `World.continues_as_alike_as_case` | `DecidableEq w.Relatum` | 分辨相同 / tells same from different | — |
| RelationalIdentity | `World.fixed_iff_as_case` | `DecidableEq w.Relatum` | 分辨相同 / tells same from different | — |
| RelationalIdentity | `World.orbit_standing_iff` | `DecidableEq w.Relatum` | 分辨相同 / tells same from different | — |
| RelationalIdentity | `fixed_no_twin` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| RelationalIdentity | `twin_continues` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| Remainder | `gap_within_order_iff` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| RenewalBound | `RenewalBound.rank_renewal_arbitrarily_late` | `(n : Nat) → Decidable (renewal n)` | 找出 / finds | — |
| RenewalBound | `RenewalBound.renewal_arbitrarily_late_of_decidable` | `(n : Nat) → Decidable (renewal n)` | 找出 / finds | — |
| RenewalBound | `RenewalBound.renewal_within_rank_bound` | `(n : Nat) → Decidable (renewal n)` | 找出 / finds | — |
| RenewalBound | `RenewalBound.renewal_within_rank_plus_one_steps` | `(n : Nat) → Decidable (renewal n)` | 找出 / finds | — |
| RenewalBound | `RenewalBound.run_renewal_arbitrarily_late` | `(s : S) → (a : A) → (t : S) → Decidable (renews s a t)` | 找出 / finds | — |
| RenewalBound | `RenewalBound.run_renewal_within_rank` | `(s : S) → (a : A) → (t : S) → Decidable (renews s a t)` | 找出 / finds | — |
| RenewalOpening | `KindProfiles.arising_outside_of_kind_profile` | `(a : F) → (t : Nat) → Decidable (p a t)`；`DecidableEq K` | 分辨相同 / tells same from different | — |
| RenewalOpening | `Reaching.KeepsWidening.opens_outside` | `DecidableEq K` | 分辨相同 / tells same from different | — |
| RenewalOpening | `Reaching.keepsWidening_iff_kindsAriseOutside` | `(a : F) → (t : Nat) → Decidable (p a t)`；`DecidableEq K` | 分辨相同 / tells same from different | — |
| RenewalOpening | `Run.renewal_of_held_opening` | `(a : F) → (t : Nat) → Decidable (p a t)`；`DecidableEq K` | 分辨相同 / tells same from different | — |
| RenewalOpening | `arising_outside_of_visits` | `(a : F) → (t : Nat) → Decidable (p a t)` | 找出 / finds | — |
| ReorderingGrowth | `ReorderingGrowth.antichain_present_reordering` | `∀ (a b : Nat), a < m → b < m → Becoming.WeaklyDecided (r.Precedes a b)` | 分情形 / splits on a case | — |
| ReorderingGrowth | `ReorderingGrowth.before_some_reordering` | `∀ (a b : Nat), a < m → b < m → Becoming.WeaklyDecided (r.Precedes a b)` | 分情形 / splits on a case | — |
| ReorderingGrowth | `ReorderingGrowth.either_order_reordering` | `∀ (a b : Nat), a < m → b < m → Becoming.WeaklyDecided (r.Precedes a b)` | 分情形 / splits on a case | — |
| ReorderingGrowth | `ReorderingGrowth.exchanges_weakly` | `∀ (a b : Nat), a < m → b < m → Becoming.WeaklyDecided (r.Precedes a b)` | 分情形 / splits on a case | — |
| ReorderingGrowth | `ReorderingGrowth.precedes_decided` | `∀ (a b : Nat), a < b → b < m → Becoming.Decided (r.Joined a b)` | 分情形 / splits on a case | — |
| ReorderingGrowth | `ReorderingGrowth.precedes_decided_below` | `∀ (a b : Nat), a < b → b < m → Becoming.Decided (r.Joined a b)` | 分情形 / splits on a case | — |
| ReorderingGrowth | `ReorderingGrowth.precedes_iff_every_reordering` | `Becoming.Decided (r.Precedes i j)` | 分情形 / splits on a case | — |
| ReorderingGrowth | `ReorderingGrowth.precedes_iff_every_reordering_of_joined` | `∀ (a b : Nat), a < b → b < m → Becoming.Decided (r.Joined a b)` | 分情形 / splits on a case | — |
| ReorderingGrowth | `ReorderingGrowth.precedes_weakly` | `∀ (a b : Nat), a < b → b < m → Becoming.WeaklyDecided (r.Joined a b)` | 分情形 / splits on a case | — |
| ReorderingGrowth | `ReorderingGrowth.precedes_weakly_below` | `∀ (a b : Nat), a < b → b < m → Becoming.WeaklyDecided (r.Joined a b)` | 分情形 / splits on a case | — |
| ReorderingGrowth | `ReorderingGrowth.present_some_reordering` | `∀ (a b : Nat), a < m → b < m → Becoming.WeaklyDecided (r.Precedes a b)` | 分情形 / splits on a case | — |
| ReorderingGrowth | `ReorderingGrowth.together_some_reordering` | `∀ (a b : Nat), a < m → b < m → Becoming.WeaklyDecided (r.Precedes a b)` | 分情形 / splits on a case | — |
| Reproduction | `Reproduction.search` | `(t : Nat) → Decidable (P t)` | 找出 / finds | — |
| Response | `Flow.Balances.comparison_within_response_of_decidable` | `(g : F) → Decidable (L.WithinResponse L' W obs part g)` | 分辨相同 / tells same from different | `Flow.Balances.comparison_within_response`（覆盖不被否证在回应所及之内者，不判定 / covering what is not refuted to be within the reach, no decision, P65） |
| Retrodiction | `Retrodiction.fits_or_separated` | `DecidableEq O` | 分辨相同 / tells same from different | — |
| Retrodiction | `Retrodiction.look_right_iff` | `DecidableEq O`；`DecidableEq V` | 分辨相同 / tells same from different | — |
| Retrodiction | `Retrodiction.reading_right_iff` | `DecidableEq O`；`DecidableEq V` | 分辨相同 / tells same from different | — |
| RightsAndUnanimity | `RightsAndUnanimity.acyclic_iff_choosable` | `∀ (a b : β), a ∈ M → b ∈ M → Becoming.WeaklyDecided (better a b)` | 分情形 / splits on a case | — |
| RightsAndUnanimity | `RightsAndUnanimity.choosable_of_acyclic` | `∀ (a b : β), a ∈ M → b ∈ M → Becoming.WeaklyDecided (better a b)` | 分情形 / splits on a case | — |
| RightsAndUnanimity | `RightsAndUnanimity.disjoint` | `DecidableEq V` | 分辨相同 / tells same from different | — |
| RightsAndUnanimity | `RightsAndUnanimity.pareto_and_two_spheres_cycle` | `DecidableEq A`；`DecidableEq V` | 分辨相同 / tells same from different | — |
| RightsAndUnanimity | `RightsAndUnanimity.pareto_and_two_spheres_no_choice` | `DecidableEq A`；`DecidableEq V` | 分辨相同 / tells same from different | — |
| RightsAndUnanimity | `RightsAndUnanimity.same_pair` | `DecidableEq V` | 分辨相同 / tells same from different | — |
| RightsAndUnanimity | `RightsAndUnanimity.scores_chains` | `DecidableEq A` | 分辨相同 / tells same from different | — |
| RightsAndUnanimity | `RightsAndUnanimity.sen_profile` | `DecidableEq A`；`DecidableEq V` | 分辨相同 / tells same from different | — |
| RightsAndUnanimity | `RightsAndUnanimity.shared` | `DecidableEq V` | 分辨相同 / tells same from different | — |
| RootForms.Connected | `RootForms.Connected.learnable_iff_at_model` | `DecidableEq R` | 分辨相同 / tells same from different | — |
| RootForms.Connected | `RootForms.Connected.learnable_iff_tracks_at_model` | `DecidableEq R` | 分辨相同 / tells same from different | — |
| RoutesToC | `Weighting.gains_every_widening_iff` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| RoutesToC | `Weighting.increasing_iff_one_step` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| RoutesToC | `Weighting.pareto_increasing_iff_covers` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| RunTurns | `RunTurns.turns_where_order_breaks` | `(a b : V) → Decidable (rel a b)` | 找出 / finds | — |
| Runaway | `Flow.exchangeFollows_of_policy` | `DecidableEq F` | 分辨相同 / tells same from different | — |
| Runaway | `Flow.policy_keeps_difference` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| Runaway | `Flow.policy_uses_after_failure` | `DecidableEq F` | 分辨相同 / tells same from different | — |
| Sampling | `Flow.sample_ceasesToStand_iff` | `DecidableEq F` | 造出列表 / builds a list | — |
| Sampling | `Flow.sample_changes_iff` | `DecidableEq F` | 造出列表 / builds a list | — |
| Sampling | `Flow.sample_comesToStand_iff` | `DecidableEq F` | 造出列表 / builds a list | — |
| Sampling | `Web.sample_arises` | `(t : Nat) → (x : F) → Decidable (W.active t x)` | 找出 / finds | — |
| Sampling | `Web.sample_ceases` | `(t : Nat) → (x : F) → Decidable (W.active t x)` | 找出 / finds | — |
| Sampling | `Web.sample_ceasing` | `(t : Nat) → (x : F) → Decidable (W.active t x)` | 找出 / finds | — |
| Sampling | `Web.sample_unceasing` | `(t : Nat) → (x : F) → Decidable (W.active t x)` | 找出 / finds | — |
| Sampling | `arises_within` | `(n : Nat) → Decidable (p n)` | 找出 / finds | — |
| Sampling | `ceases_within` | `(n : Nat) → Decidable (p n)` | 找出 / finds | — |
| ScaleTypes | `ScaleTypes.nat_score_safe_iff_nested` | `(s t : S) → Decidable (Becoming.Kernel.Modal.ContextDominates live s t)` | 造出指示 / builds an indicator | — |
| ScaleTypes | `ScaleTypes.represented_iff_total_preorder` | `(a b : A) → Decidable (le a b)` | 造出指示 / builds an indicator | — |
| SeedReach | `SeedReachProcesses.fromSeed_iff_not_separated_of_decidable` | `Decidable (Becoming.SeedReachProcesses.FromSeed P seed x)` | 找出 / finds | — |
| Selection | `Relabel.alone_single` | `DecidableEq K` | 分辨相同 / tells same from different | — |
| Selection | `Web.scores_alike_iff` | `(m : Nat → C → Nat) → Decidable (W.AlikeThroughUpTo obs g l m t)` | 造出指示 / builds an indicator | `Web.selects_alike_iff`（选择而非分数，不判定 / selections rather than scores, no decision, P64） |
| SelectionPool | `Flow.separating_member_beyond` | `∀ (g : F), g ∈ members → Becoming.Decided (W.AlikeThroughUpTo obs g W.level W'.level t)` | 分情形 / splits on a case | — |
| SelectionPool | `Web.separates_all_iff_member` | `∀ (g : F), g ∈ members → Becoming.Decided (W.AlikeThroughUpTo obs g l l' t)` | 分情形 / splits on a case | — |
| SelectionReach | `Flow.Balances.rise_takes_beyond` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| SelectionReach | `Flow.Balances.rise_takes_beyond_inflow` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| SelectionReach | `Flow.Gainless.rise_takes_beyond` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| SelectionReach | `Flow.favours_reaching_beyond` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| SelectionReach | `Flow.favours_reaching_beyond_inflow` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| SelectionReach | `exists_outside_of_total_lt` | `DecidableEq α` | 分辨相同 / tells same from different | — |
| Sensitivity | `ExchangeLaw.ReadsFinitely.alike_of_insensitive` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Sensitivity | `ExchangeLaw.ReadsFinitely.least_coupling` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Sensitivity | `ExchangeLaw.ReadsFinitely.through_of_observed` | `DecidableEq C` | 分辨相同 / tells same from different | `ExchangeLaw.ReadsFinitely.nonanticipating` 与 `ExchangeLaw.Nonanticipating.through_all`（经识一切，不判定 / through registering everything, no decision, P113）；逆向 `ExchangeLaw.Through.registers_of_sensitive`（不判定 / the converse, no decision） |
| Sensitivity | `ExchangeLaw.ReadsFinitely.through_sensitive` | `DecidableEq C` | 分辨相同 / tells same from different | `ExchangeLaw.ReadsFinitely.nonanticipating` 与 `ExchangeLaw.Nonanticipating.through_all`（经识一切，不判定 / through registering everything, no decision, P113）；逆向 `ExchangeLaw.Through.registers_of_sensitive`（不判定 / the converse, no decision） |
| Sensitivity | `alike_of_insensitiveAt_within` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Sensitivity | `alike_of_sensitive_agree_within` | `DecidableEq C` | 分辨相同 / tells same from different | `ExchangeLaw.ReadsFinitely.nonanticipating` 与 `ExchangeLaw.Nonanticipating.through_all`（经识一切，不判定 / through registering everything, no decision, P113）；逆向 `ExchangeLaw.Through.registers_of_sensitive`（不判定 / the converse, no decision） |
| Sensitivity | `comparison_through_sensitivity_of_readsFinitely` | `DecidableEq C` | 分辨相同 / tells same from different | `comparison_of_courses`（经律所经的识，不判定 / through a registration the law reads through, no decision, P113） |
| Sensitivity | `lpo_of_vanish_decided` | `(α : Nat → Nat) → Decidable (Becoming.VanishFrom α)` | 分情形 / splits on a case | — |
| SensitivityWebs | `SensitivityWebs.exchange_alike_of_insensitive` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| SensitivityWebs | `SensitivityWebs.exchange_alike_of_insensitiveAt` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| SetPointOptimum | `Flow.held_draws` | `DecidableEq F` | 分辨相同 / tells same from different | — |
| SetPointOptimum | `Flow.held_excess_ends` | `DecidableEq F` | 分辨相同 / tells same from different | — |
| SetPointOptimum | `Optimum.nearing_as_rising` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| SetPointOptimum | `Optimum.nearing_beyond` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| SetPointOptimum | `Optimum.total_le_of_only` | `DecidableEq α` | 分辨相同 / tells same from different | — |
| SharedCodes | `SharedCodes.code_read_every` | `DecidableEq M` | 分辨相同 / tells same from different | — |
| SharedCodes | `SharedCodes.course_read` | `DecidableEq M` | 分辨相同 / tells same from different | — |
| SharedCodes | `SharedCodes.covered_rest` | `DecidableEq M` | 分辨相同 / tells same from different | — |
| SharedCodes | `SharedCodes.every_cohort_resolves` | `DecidableEq M` | 分辨相同 / tells same from different | — |
| SharedCodes | `SharedCodes.follow_agrees_iff` | `DecidableEq I` | 分辨相同 / tells same from different | — |
| SharedCodes | `SharedCodes.omitted_rest` | `DecidableEq M` | 分辨相同 / tells same from different | — |
| SharedCodes | `SharedCodes.resolve_written` | `DecidableEq M` | 分辨相同 / tells same from different | — |
| SharedCodes | `SharedCodes.written_rests` | `DecidableEq M` | 分辨相同 / tells same from different | — |
| ShortDescriptions | `ShortDescriptions.exists_undescribed` | `∀ (x : X) (p : List Bool), Becoming.WeaklyDecided (S x p)` | 分情形 / splits on a case | — |
| ShortDescriptions | `ShortDescriptions.exists_unmatched` | `∀ (x : X) (c : D), x ∈ xs → c ∈ ds → Becoming.WeaklyDecided (S x c)` | 分情形 / splits on a case | — |
| ShortDescriptions | `ShortDescriptions.raise_decided` | `∀ (p : List Bool) (t : Nat) (x : List Bool), Becoming.Decided (Out p t x)` | 分情形 / splits on a case | — |
| ShortDescriptions | `ShortDescriptions.twoSearch_decided` | `∀ (k : Nat), Becoming.Decided (α k)`；`∀ (k : Nat), Becoming.Decided (β k)` | 分情形 / splits on a case | — |
| Significance | `unrestricted_iff_not_rival` | `∀ (p : Pos) (t : Nat) (f : F), sig p t f ∨ ¬sig p t f` | 分情形 / splits on a case | — |
| Soundness | `Soundness.ReRevisable.change_by_actedOn` | `∀ (r : R) (g : Ag), actsOn r g ∨ ¬actsOn r g` | 分情形 / splits on a case | — |
| Soundness | `Soundness.ReRevisableBy.change_by_allowed` | `∀ (s : S) (a : A), allowed s a ∨ ¬allowed s a` | 分情形 / splits on a case | — |
| Space | `World.arising_iff_ceasing` | `(t : Nat) → (x : w.Relatum) → Decidable (w.web.active t x)` | 找出 / finds | `World.ceasing_not_stopping`、`World.arising_not_stopping`（无前提 / no premise）；`World.arising_iff_ceasing_decided`（从某步起已定 / decided from some step on） |
| Space | `World.arising_iff_ceasing_covering` | `(t : Nat) → (x : w.Relatum) → Decidable (w.web.active t x)` | 找出 / finds | — |
| Standpoints | `Flow.boundary_crossed` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| Standpoints | `Flow.region_not_a_cut` | `DecidableEq X` | 分辨相同 / tells same from different | — |
| Standpoints | `Valuation.significant_iff_reached` | `(c : C) → Decidable (∃ p, V.own p c)` | 分情形 / splits on a case | — |
| StrategyProof | `StrategyProof.choice_congr_views` | `DecidableEq A` | 分辨相同 / tells same from different | — |
| StrategyProof | `StrategyProof.extend_restrict_choice` | `DecidableEq A` | 分辨相同 / tells same from different | — |
| StrategyProof | `StrategyProof.gibbard_satterthwaite` | `DecidableEq A` | 分辨相同 / tells same from different | — |
| StrategyProof | `StrategyProof.gibbard_satterthwaite_range` | `DecidableEq A` | 分辨相同 / tells same from different | — |
| StrategyProof | `StrategyProof.lands_in` | `DecidableEq A` | 分辨相同 / tells same from different | — |
| StrategyProof | `StrategyProof.lift_keeps_choice` | `DecidableEq A` | 分辨相同 / tells same from different | — |
| StrategyProof | `StrategyProof.monotone_of_strategyProof` | `DecidableEq A` | 分辨相同 / tells same from different | — |
| StrategyProof | `StrategyProof.onRange_onto` | `DecidableEq A` | 分辨相同 / tells same from different | — |
| StrategyProof | `StrategyProof.onRange_restrict` | `DecidableEq A` | 分辨相同 / tells same from different | — |
| StrategyProof | `StrategyProof.one_voter_monotone` | `DecidableEq A` | 分辨相同 / tells same from different | — |
| StrategyProof | `StrategyProof.pareto_of_onto` | `DecidableEq A` | 分辨相同 / tells same from different | — |
| StrategyProof | `StrategyProof.restrict` | `DecidableEq A` | 分辨相同 / tells same from different | — |
| StrategyProof | `StrategyProof.strategyProof_iff_monotone` | `DecidableEq A` | 分辨相同 / tells same from different | — |
| StrategyProof | `StrategyProof.strategyProof_of_monotone` | `DecidableEq A`；`DecidableEq V` | 分辨相同 / tells same from different | — |
| StrategyProof | `StrategyProof.unanimous_top` | `DecidableEq A` | 分辨相同 / tells same from different | — |
| StrengthFlows | `StrengthFlows.exchangeGap_le_shares_flows` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| StrengthFlows | `StrengthFlows.gap_le_carried_into_worlds` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| StrengthFlows | `StrengthFlows.gap_le_carried_mono_worlds` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| StrengthFlows | `StrengthFlows.sensitive_iff_flows` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Substitution | `ceasing_step` | `DecidablePred p` | 找出 / finds | — |
| Tail | `LPO.of_rule` | `(s : Nat → Bool) → Decidable (∃ n, s n = true)` | 分情形 / splits on a case | — |
| Tail | `TailRuns.vanish_decides` | `Becoming.TailRuns.VanishRule` | 造出指示 / builds an indicator | — |
| Tail | `WLPO.of_rule` | `(s : Nat → Bool) → Decidable (∀ (n : Nat), s n = false)` | 分情形 / splits on a case | — |
| Testing | `Flow.subthreshold_alike` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Testing | `Flow.subthreshold_alike_always` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Testing | `Web.alike_of_threshold` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| Testing | `Web.tail_unexcluded` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| TimedResponse | `TimedResponse.different_answers_require_reached` | `Decidable (Becoming.TimedResponse.ReachedBy L L' W obs source g D)` | 分情形 / splits on a case | — |
| Tolerance | `Tolerance.givesFirst_restores_of_answers` | `∀ (a : α), src a ∨ ¬src a` | 分情形 / splits on a case | — |
| Tolerance | `Tolerance.gives_of_no_clear` | `∀ (a : α), src a ∨ ¬src a` | 分情形 / splits on a case | — |
| Tolerance | `Tolerance.restores_from` | `∀ (a : α), src a ∨ ¬src a` | 分情形 / splits on a case | — |
| Tolerance | `Tolerance.restores_iff` | `∀ (a : α), src a ∨ ¬src a` | 分情形 / splits on a case | — |
| Training | `Training.free_where_unlumped` | `(h : F) → (l : Nat → C → Nat) → Decidable (ρ.alike h t₀ m l)` | 分辨相同 / tells same from different | — |
| Training | `Training.response_free_off_courses` | `(l : Nat → C → Nat) → Decidable (Becoming.AgreeUpTo m l t₀)` | 分情形 / splits on a case | — |
| Training | `Training.response_free_where_apart` | `(h : F) → (l : Nat → C → Nat) → Decidable (W.AlikeThroughUpTo obs h m l t₀)` | 分辨相同 / tells same from different | — |
| Training | `Training.response_free_where_unlumped` | `(h : F) → (l : Nat → C → Nat) → Decidable (ρ.alike h t₀ m l)` | 分辨相同 / tells same from different | — |
| Training | `Training.settles_apart` | `(l : Nat → C → Nat) → Decidable (W.AlikeThroughUpTo obs r (Becoming.Training.levels law part present start (cand θ) e₀) l T)` | 分辨相同 / tells same from different | — |
| Transmission | `Flow.dependsOnDrawn_iff_split` | `(t : Nat) → (g : X) → Decidable (W.requires t g c)` | 分情形 / splits on a case | — |
| Transmission | `Flow.transmitsWithin_iff_split` | `(t : Nat) → (x : X) → Decidable (W.requires t x c)` | 分情形 / splits on a case | — |
| Transmission | `Web.dependsOnDrawnAt_iff` | `Decidable (W.requires t g c)` | 找出 / finds | — |
| Transmission | `Web.formsAnew_iff_drawn_or_neither` | `Decidable (W.draws t g c)` | 分情形 / splits on a case | — |
| Transmission | `Web.four_cases` | `Decidable (W.draws t g c)`；`Decidable (W.requires t g c)` | 分情形 / splits on a case | — |
| Transmission | `Web.inheritsAt_of_split` | `Decidable (W.requires t x c)` | 分情形 / splits on a case | `Web.inheritsAt_not_not`（不判定时继承不能被否证 / inheritance is unrefuted without the decision, P84） |
| TurningInTime | `TurningInTime.kept_or_marked` | `DecidablePred marked` | 造出指示 / builds an indicator | — |
| TurningInTime | `TurningInTime.turns_in_time_iff` | `DecidablePred marked` | 找出 / finds | — |
| TurningInTime | `TurningInTime.turns_in_time_iff_before` | `DecidablePred marked` | 找出 / finds | — |
| TurningInTime | `TurningInTime.turns_in_time_iff_kept_below` | `DecidablePred marked` | 找出 / finds | — |
| TurningInTime | `TurningInTime.unending_iff_first_marked` | `DecidablePred marked` | 找出 / finds | — |
| TurningInTime | `TurningInTime.unending_iff_first_marked_wide` | `DecidablePred marked` | 找出 / finds | — |
| Unfolding | `Frame.claims_recur_iff` | `(c : C) → (t : Nat) → Decidable (F.realized (r.state t) c)` | 找出 / finds | — |
| UnifiedDrawdown | `UnifiedDrawdown.dec_all_or_exists` | `∀ (t : Nat), P t ∨ ¬P t` | 分情形 / splits on a case | — |
| UnifiedDrawdown | `UnifiedDrawdown.ends_in_window` | `(t : Nat) → Decidable (P t)` | 找出 / finds | — |
| UnifiedDrawdown | `UnifiedDrawdown.strobe_schedule_erases_window` | `DecidableEq C`；`DecidableEq X` | 分辨相同 / tells same from different | — |
| UnifiedDrawdownBridges | `Flow.held_excess_ends_within` | `DecidableEq F` | 分辨相同 / tells same from different | — |
| UnifiedDrawdownBridges | `UnifiedDrawdown.total_map_le` | `DecidableEq F` | 分辨相同 / tells same from different | — |
| UnifiedDrawdownBridges | `UnifiedDrawdown.total_only_eq` | `DecidableEq α` | 分辨相同 / tells same from different | — |
| Unread | `Learning.free_lumped` | `(i : I) → Decidable (π i = π x)` | 分辨相同 / tells same from different | — |
| Unread | `Learning.twin_selected` | `(i : I) → Decidable (π i = π x)` | 分辨相同 / tells same from different | — |
| Unrolling | `Learnable.learnable_iff_reading` | `DecidableEq R` | 分辨相同 / tells same from different | — |
| Unrolling | `LearnableRuns.learnable_iff_reading` | `DecidableEq R` | 分辨相同 / tells same from different | — |
| Verification | `Ideals.orNotAdheresBy_meets_of_decided` | `(∃ y, K y ∧ (ι y).mem p) ∨ ¬∃ y, K y ∧ (ι y).mem p` | 分情形 / splits on a case | — |
| Verification | `Ideals.remainderBy_meets_of_decided` | `(∃ y, K y ∧ (ι y).mem p) ∨ ¬∃ y, K y ∧ (ι y).mem p` | 分情形 / splits on a case | — |
| Verification | `decided_at_stretch` | `K r ∨ ¬K r` | 分情形 / splits on a case | — |
| Verification | `remainder_dense_of_decided` | `∀ (r : Becoming.Run P) (h : Nat), (∃ r', K r' ∧ Becoming.Run.AgreeUpTo h r r') ∨ ¬∃ r', K r' ∧ Becoming.Run.AgreeUpTo h r r'` | 分情形 / splits on a case | — |
| WayUnderARule | `WayUnderARule.ends_iff_unmet` | `DecidablePred favours` | 找出 / finds | — |
| WayUnderARule | `WayUnderARule.first_tested` | `DecidablePred favours` | 找出 / finds | — |
| WayUnderARule | `WayUnderARule.first_tested_or_ends` | `DecidablePred favours` | 找出 / finds | — |
| WayUnderARule | `WayUnderARule.or_all` | `DecidablePred favours` | 分情形 / splits on a case | — |
| WayUnderARule | `WayUnderARule.or_from_level` | `DecidablePred favours` | 分情形 / splits on a case | — |
| WayUnderARule | `WayUnderARule.or_from_room` | `DecidablePred favours` | 分情形 / splits on a case | — |
| WayUnderARule | `WayUnderARule.tested_or_ends` | `DecidablePred favours` | 找出 / finds | — |
| WayUnderARule | `WayUnderARule.tested_or_not` | `DecidablePred favours` | 分情形 / splits on a case | — |
| WayUnderARule | `WayUnderARule.unending_iff_tested` | `DecidablePred favours` | 分情形 / splits on a case | — |
| Weighted | `every_weighting_iff` | `DecidableEq Ω` | 造出指示 / builds an indicator | — |
| Weightings | `Flow.feedsAlone_iff` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| Weightings | `Flow.needs_giver_iff_alone` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| Weightings | `Flow.needs_giver_iff_only_on` | `DecidableEq F` | 分辨相同 / tells same from different | — |
| Weightings | `Flow.needs_giver_iff_only_within` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| Weightings | `Flow.partAlone_on` | `DecidableEq F` | 分辨相同 / tells same from different | — |
| Weightings | `Flow.partAlone_within_iff` | `DecidableEq C`；`DecidableEq F` | 分辨相同 / tells same from different | — |
| WhatLasts | `WhatLasts.first_to_other` | `DecidableEq F` | 分辨相同 / tells same from different | — |
| WhatLasts | `WhatLasts.last_from_other` | `DecidableEq F` | 分辨相同 / tells same from different | — |
| WhatLasts | `WhatLasts.one_forward_feeds_and_fed` | `DecidableEq F` | 分辨相同 / tells same from different | — |
| WhatLasts | `WhatLasts.reached_feeds_another` | `DecidableEq F` | 分辨相同 / tells same from different | — |
| WhatLasts | `WhatLasts.reaching_fed_by_another` | `DecidableEq F` | 分辨相同 / tells same from different | — |
| Wholes | `Web.AllWhole.arises_part` | `∀ (t : Nat) (p : F), p ∈ ps → Becoming.Decided (W.active t p)` | 分情形 / splits on a case | — |
| Wholes | `Web.AllWhole.atLeastWhole` | `∀ (t : Nat) (p : F), p ∈ ps → Becoming.Decided (W.active t p)` | 分情形 / splits on a case | — |
| Wholes | `Web.AllWhole.ceases_part` | `∀ (t : Nat) (p : F), p ∈ ps → Becoming.Decided (W.active t p)` | 分情形 / splits on a case | — |
| Wholes | `Web.Whole.atLeastWhole` | `∀ (t : Nat) (p : F), p ∈ ps → Becoming.Decided (W.active t p)` | 分情形 / splits on a case | — |
| Wholes | `Web.diminished_iff` | `∀ (p : F), p ∈ ps → Becoming.Decided (W.active t p)` | 分情形 / splits on a case | — |
| WholesLasting | `Flow.Balances.level_below_iff_slack` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| WholesLasting | `Flow.Balances.wholes_dependent_iff_no_slack` | `DecidableEq C` | 分辨相同 / tells same from different | — |
| WideningOnTheMap | `Steps.change_located` | `∀ (n : Nat) (x : X), ¬Q n x ∨ ¬¬Q n x` | 分情形 / splits on a case | — |
| WideningOnTheMap | `Steps.found_of_listed` | `∀ (n : Nat) (x : X), Q n x ∨ ¬Q n x` | 分情形 / splits on a case | — |
| WideningOnTheMap | `Steps.generation_iff_keepsWidening` | `∀ (n : Nat) (x : X), ¬Q n x ∨ ¬¬Q n x` | 分情形 / splits on a case | — |
| WideningOnTheMap | `Steps.generation_of_keepsWidening` | `∀ (n : Nat) (x : X), ¬Q n x ∨ ¬¬Q n x` | 分情形 / splits on a case | — |
| WideningOnTheMap | `Steps.generation_of_reachingKeepsWidening` | `∀ (n : Nat) (x : X), ¬Q n x ∨ ¬¬Q n x` | 分情形 / splits on a case | — |
| WideningOnTheMap | `Steps.keepsWidening_iff_generation_losing_nothing` | `∀ (n : Nat) (x : X), ¬Q n x ∨ ¬¬Q n x` | 分情形 / splits on a case | — |
| WideningOnTheMap | `Steps.new_in_list_or_none` | `∀ (n : Nat) (x : X), Q n x ∨ ¬Q n x` | 分情形 / splits on a case | — |
| WideningOnTheMap | `Web.generation_of_keepsWidening_byName` | `∀ (t : Nat) (f : F), ¬W.Admits (l t) t f ∨ ¬¬W.Admits (l t) t f` | 分情形 / splits on a case | — |
| WideningOnTheMap | `Web.keepsWidening_byName_iff_generation` | `∀ (t : Nat) (f : F), ¬W.Admits (l t) t f ∨ ¬¬W.Admits (l t) t f` | 分情形 / splits on a case | — |
| WideningOnTheMap | `Web.kept_by_name_and_generation_on_moments` | `∀ (t : Nat) (f : F), ¬W.Admits (l t) t f ∨ ¬¬W.Admits (l t) t f` | 分情形 / splits on a case | — |

<a id="排中律或其受限形式作为假设--excluded-middle-in-full-or-restricted-form-as-a-hypothesis"></a>
## 排中律或其受限形式作为假设 / Excluded middle, in full or restricted form, as a hypothesis

这些是边界定理：它们表明排中律或其受限形式（例如 `NowhereDecided`：一个已判定的族是否处处不成立已判定）给出什么，配合 `World.law_iff_em`、`World.law_decides`、`World.lpo_of_finite_ends`、`Listed.lpo_of_few`、`Web.lpo_of_ending`、`ChangeBound.lpo_of_ends`、`alike_decided_iff_em`、`alike_of_sameBranchingTests_iff_em`、`alike_of_sameBranchingTests_decided_steps_iff_em`、`alike_of_sameBranchingTests_outcomes_iff`、`matchesParts_of_compact_iff_em`、`jointAlike_of_sameJointTests_iff_em`、`Recipe.holds_after_iff_em`、`exists_undominated_iff_weakly`、`undominated_has_iff_em`、`Gated.origin_of_propositions_iff`、`refutable_passes_iff_markov`、`Lasting.step_iff_either`，表明命名一步、对每个世界要求复现、由检验判定相同、把配方读作一个检验、找出不被胜过的选项、在门上定位起源、由前缀检验否证、或在有限分支处找到无界的后继的形式需要可判定性。 / These are boundary theorems: they show what excluded middle, or a restricted form of it (such as `NowhereDecided`: whether a decided family holds nowhere is decided), gives, and with `World.law_iff_em`, `World.law_decides`, `World.lpo_of_finite_ends`, `Listed.lpo_of_few`, `Web.lpo_of_ending`, `ChangeBound.lpo_of_ends`, `alike_decided_iff_em`, `alike_of_sameBranchingTests_iff_em`, `alike_of_sameBranchingTests_decided_steps_iff_em`, `alike_of_sameBranchingTests_outcomes_iff`, `matchesParts_of_compact_iff_em`, `jointAlike_of_sameJointTests_iff_em`, `Recipe.holds_after_iff_em`, `exists_undominated_iff_weakly`, `undominated_has_iff_em`, `Gated.origin_of_propositions_iff`, `refutable_passes_iff_markov`, `Lasting.step_iff_either`, that the forms naming a step, asking recurrence of every world, fixing likeness by tests, reading a recipe as one test, finding an undominated choice, locating an origin at a gate, refuting by prefix tests or finding an unbounded successor where branching is finite need decidedness.

- BranchingCorrespondence: `SameBranchingTests.bisimulation_of_em`
- BranchingCorrespondence: `SameBranchingTests.correspondence_of_em`
- BranchingCorrespondence: `SameBranchingTests.step_iff_of_em`
- BranchingCorrespondence: `SameBranchingTests.total_of_reachable_of_em`
- BranchingCorrespondence: `alike_of_equal_codes_of_em`
- CausalGrowth: `CausalGrowth.pair_converse_of_em`
- CausalGrowth: `CausalGrowth.stems_converse_of_em`
- Change: `exists_not_of_em`
- Change: `persists_of_em`
- Change: `persists_of_em_by_grammar`
- Composition: `Compact.of_listed`
- Composition: `JointFrame.TestsStable.of_em`
- Composition: `jointAlike_iff_sameJointTests_of_listed`
- GrammarMap: `«全三域之周»`
- Granularity: `Frame.blocks_history_matches_of_em`
- Granularity: `Frame.byRecipes_history_matches_of_em`
- Granularity: `Recipe.Advance.same_of_em`
- Granularity: `Recipe.Leaves.same_of_em`
- Granularity: `Recipe.trace_same_of_em`
- Granularity: `SameBranchingTests.step_of_em`
- Granularity: `SameBranchingTests.trace_of_em`
- Granularity: `TestsDecided.of_em`
- Granularity: `Translates.history_matches_of_em`
- Horizon: `refutable_adheres_of_em`
- Joining: `Joining.FiniteOutcomes.alike_iff_sameBranchingTests`
- Joining: `Joining.FiniteOutcomes.common_structure`
- Joining: `Joining.FiniteOutcomes.identifiesAlike`
- Joining: `Joining.FiniteOutcomes.retained_alike_iff`
- Joining: `Joining.LocallyFinite.alike_iff`
- Joining: `Joining.common_refinement_of_em`
- Joining: `Joining.retained_history_matches_of_em`
- JoiningCodes: `Joining.FiniteOutcomes.joined_sameBranchingTests_of_em`
- JoiningCodes: `Joining.FiniteOutcomes.lifts_of_exact`
- JoiningRoles: `Joining.covers_of_em`
- JoiningRoles: `Joining.retained_pair_matches_of_em`
- Lexical: `Lexical.classified_robust_iff_of_em`
- Likeness: `EitherNever.of_nowhereDecided`
- Likeness: `EitherThroughout.of_em`
- Likeness: `EitherThroughout.of_nowhereDecided`
- Likeness: `ListedOutcomeFrames.alike_iff_sameBranchingTests_of_nowhereDecided`
- Likeness: `NowhereDecided.of_em`
- Likeness: `alike_iff_sameBranchingTests_of_em`
- Likeness: `alike_of_sameBranchingTests_of_em`
- Likeness: `apart_of_not_sameBranchingTests`
- MapRegions: `«三域之周»`
- Reserve: `Web.Carries.chain_ends_of_em`
- Reserve: `Web.chain_ends_of_em_from`
- Space: `World.law_of_em`
- Space: `quiet_of_once`
- Transmission: `split_of_em`
- WideningOnTheMap: `Steps.found_of_em`

<a id="计数而可判定被证明--counting-with-decidedness-proved"></a>
## 计数而可判定被证明 / Counting with decidedness proved

这些定理的陈述计数，但不以可判定为假设：可判定由见证世界或体现证明（例如 `Embodied.decided`）。按模块计： / These theorems count in their statements without taking decidedness as a hypothesis: it is proved for witness worlds or from embodiment (for example `Embodied.decided`). By module:

- ArrowAggregation: 1
- BalanceRegions: 1
- CensusTable: 6
- ConleyResolution: 3
- ConleySplit: 11
- ConnectivityInstances: 1
- Continuity: 1
- Counting: 36
- DeliveryThroughBranches: 3
- DivisionAcrossConditions: 1
- Entropy: 5
- ExchangePremises: 2
- FoundedWholesCases: 5
- FoundedWholesLimits: 3
- FreeMass: 4
- Gluing: 1
- HandoffOptionEntry: 1
- HeldForReading: 11
- Identification: 8
- IdentificationRuns: 2
- Interleavings: 2
- InternalModel: 2
- Learnable: 1
- LearnedGrouping: 5
- Learning: 2
- LearningRuns: 2
- LevelAlone: 16
- LimitVerification: 1
- LineOnAStock: 4
- ListingValuation: 27
- Locality: 1
- LossMatching: 1
- MatchedCourses: 1
- MovingWholes: 2
- NamesLostInATotal: 3
- NoFreeSearch: 3
- Novelty: 1
- Openness: 2
- Optimum.Base: 1
- Optimum.LevelsAndCourses: 5
- Optimum.MultiTaker: 5
- OptimumSeason: 1
- PooledDraws: 2
- Population: 14
- PremisesTogether: 4
- ReadingLoop: 10
- ReadingsSelected: 1
- RegimeMargin: 8
- Reserve: 2
- Resolution: 3
- Runaway: 1
- SampledSelection: 1
- Sampling: 6
- SeekingOffSupport: 2
- SelectionPaceCarriers: 1
- SelectionRuns: 7
- SharedCodes: 4
- ShortDescriptions: 1
- Standing: 11
- StrategyProof: 1
- Stuttering: 1
- SurvivingDraws: 1
- UnitsOfSelection: 2
- Unrolling: 2
- UnseenOnAverage: 1
- Weightings: 6
- WhatLasts: 1
- WholeFlows: 5
- WholesLasting: 6

<a id="计数的原语--counting-primitives"></a>
## 计数的原语 / Counting primitives

| 模块 / Module | 定义 / Definition | 可判定 / Decidability |
|---|---|---|
| AnsweredBreach | `AnsweredBreach.instDecidablePairWithholds` | `(x : F) → (t : Nat) → Decidable (g x t)` |
| ArrowAggregation | `ArrowAggregation.chart` | `DecidableEq A` |
| ArrowAggregation | `ArrowAggregation.insertAt` | `DecidableEq A` |
| ArrowAggregation | `ArrowAggregation.pick` | `DecidableEq B` |
| BalanceRegions | `Continuity.closureListed` | `DecidableEq R` |
| BalanceRegions | `Continuity.reachedListed` | `DecidableEq R` |
| Blanket | `Blanket.isAt` | `DecidableEq Ω` |
| Blanket | `Blanket.point` | `DecidableEq Ω` |
| Blanket | `Blanket.visits` | `DecidableEq Ω` |
| CausalGrowth | `CausalGrowth.searchBelow` | `DecidablePred p` |
| CensusTable | `World.CensusMarksHold` | `(t : Nat) → (x : w.Relatum) → Decidable (w.web.active t x)` |
| CensusTable | `World.ListingMarksHold` | `(x : X w) → (t : Nat) → Decidable (L w x t)` |
| Change | `Web.instDecidableArises` | `(t : Nat) → (f : F) → Decidable (W.active t f)` |
| Change | `Web.instDecidableCeases` | `(t : Nat) → (f : F) → Decidable (W.active t f)` |
| Change | `ceasings` | `(a : α) → (t : Nat) → Decidable (p a t)` |
| Change | `comings` | `(a : α) → (t : Nat) → Decidable (p a t)` |
| Change | `instDecidableCeasesToBe` | `(t : Nat) → Decidable (p t)` |
| Change | `instDecidableComesToBe` | `(t : Nat) → Decidable (p t)` |
| Change | `mark` | `Decidable p` |
| CommonResponse | `regionStepDecidable` | `(y : S) → Decidable (Q y)`；`(y : S) → Decidable (X y)` |
| ConleyListed | `ConleyListed.distanceEq` | `DecidableRel M.le` |
| ConleyListed | `ConleyListed.strictEdge` | `DecidableRel M.le` |
| ConleyResolution | `ConleyResolution.classCode` | `(x y : S) → Decidable (R x y)` |
| ConleyResolution | `ConleyResolution.reachCode` | `DecidableEq S` |
| ConleySplit | `ConleySplit.branchReturnsB` | `DecidableEq S` |
| ConleySplit | `ConleySplit.entryAt` | `DecidablePred target` |
| ConleySplit | `ConleySplit.lawEdge` | `DecidableEq S` |
| ConleySplit | `ConleySplit.notReturnsDecided` | `(a b : S) → Decidable ¬a = b` |
| ConleySplit | `ConleySplit.reachB` | `DecidableEq S` |
| ConleySplit | `ConleySplit.reachCount` | `DecidableEq S` |
| ConleySplit | `ConleySplit.returnRank` | `DecidableEq S` |
| ConleySplit | `ConleySplit.returnsB` | `DecidableEq S` |
| ConleySplit | `ConleySplit.returnsDecided` | `DecidableEq S` |
| ConleySplit | `ConleySplit.strayB` | `DecidableEq S` |
| ConleySplit | `ConleySplit.strayCount` | `DecidableEq S` |
| ConleySplit | `ConleySplit.unreturnedFrom` | `DecidableEq S` |
| Contacts | `Contacts.spot` | `DecidableEq I` |
| ContingentPlans | `ContingentPlans.instDecidableEqPlan` | `DecidableEq A✝`；`DecidableEq Q✝` |
| ContingentPlans | `ContingentPlans.instDecidableEqPlan.decEq` | `DecidableEq A✝`；`DecidableEq Q✝` |
| Continuity | `Continuity.edge` | `DecidableEq R` |
| Continuity | `Continuity.expand` | `DecidableEq R` |
| Continuity | `Continuity.route` | `DecidableEq R` |
| Continuity | `Continuity.routed` | `DecidableEq R` |
| Copying | `Copying.Supplies` | `DecidableEq α` |
| Copying | `Copying.batch` | `DecidableEq α` |
| Copying | `Copying.countOf` | `DecidableEq α` |
| Copying | `Copying.defects` | `DecidableEq α` |
| Copying | `Copying.exchange` | `DecidableEq α` |
| Copying | `Copying.exchangeAt` | `DecidableEq α` |
| Copying | `Copying.inspect` | `DecidableEq α` |
| Copying | `Copying.inspectAt` | `DecidableEq α` |
| Copying | `Copying.pairDraw` | `DecidableEq α` |
| Copying | `Copying.readStep` | `DecidableEq α` |
| Copying | `Copying.readSteps` | `DecidableEq α` |
| Copying | `Copying.readTick` | `DecidableEq α` |
| Copying | `Copying.remove` | `DecidableEq α` |
| Copying | `Copying.removeAll` | `DecidableEq α` |
| Copying | `Copying.scanSites` | `DecidableEq α` |
| Copying | `Copying.steps` | `DecidableEq α` |
| Copying | `Copying.tick` | `DecidableEq α` |
| Copying | `Copying.unlikeFrom` | `DecidableEq α` |
| Counterfactual | `mixIn` | `DecidableEq C` |
| Counting | `World.saturated_decided` | `(t : Nat) → (x : w.Relatum) → Decidable (w.web.active t x)` |
| Courses | `Courses.inspection` | `DecidableEq α` |
| Courses | `Courses.release` | `DecidableEq α` |
| DeliveryThroughBranches | `DeliveryThroughBranches.Delivers` | `DecidableEq V` |
| DeliveryThroughBranches | `DeliveryThroughBranches.move` | `DecidableEq V` |
| DeliveryThroughBranches | `DeliveryThroughBranches.relation` | `DecidableEq V` |
| DeliveryThroughBranches | `DeliveryThroughBranches.required` | `DecidableEq V` |
| DeliveryThroughBranches | `DeliveryThroughBranches.subtreeSum` | `DecidableEq V` |
| DeliveryThroughBranches | `DeliveryThroughBranches.through` | `DecidableEq V` |
| DeliveryThroughBranches | `DeliveryThroughBranches.treeCap` | `DecidableEq V` |
| DeliveryThroughBranches | `DeliveryThroughBranches.treeSupply` | `DecidableEq V` |
| DescriptionComplexity | `DescriptionComplexity.runSwapped` | `Decidable (Becoming.DescriptionComplexity.word p.fst p.snd = v)` |
| DescriptionComplexity | `DescriptionComplexity.sizeStep` | `Decidable (w < 2 ^ s)` |
| Dissipation | `adjoin` | `DecidableEq α` |
| Dissipation | `decideMem` | `DecidableEq α` |
| Dissipation | `insertNew` | `Decidable (a ∈ l)` |
| DivisionAcrossConditions | `DivisionAcrossConditions.assignmentOfHall` | `DecidableEq A`；`DecidableEq B` |
| DivisionAcrossConditions | `DivisionAcrossConditions.divisionOfReachableProvision` | `DecidableEq A`；`DecidableEq B` |
| DivisionAcrossConditions | `DivisionAcrossConditions.drawsAt` | `DecidableEq C` |
| DivisionAcrossConditions | `DivisionAcrossConditions.formationDraw` | `DecidableEq C` |
| FieldElimination | `DiscreteField.system` | `DecidableEq F` |
| FoundedWholes | `Flow.FoundedAcross` | `DecidableEq D` |
| FoundedWholes | `Flow.givenAcross` | `DecidableEq D` |
| FoundedWholes | `Flow.givenBy` | `DecidableEq D` |
| FoundedWholes | `Flow.takenAcross` | `DecidableEq D` |
| FoundedWholes | `Flow.takenOwn` | `DecidableEq D` |
| FoundedWholes | `instDecidableMemFoundedWholes` | `DecidableEq α` |
| FoundedWholesCases | `FoundedWholes.instDecidableMemFoundedWholesCases` | `DecidableEq α` |
| FoundedWholesLimits | `FoundedWholes.instDecidableMemFoundedWholesLimits` | `DecidableEq α` |
| FreeMass | `FreeMass.freeAt` | `DecidableEq K` |
| FreeMass | `FreeMass.freeTwin` | `DecidableEq K` |
| FreeMass | `FreeMass.labelTables` | `DecidableEq K` |
| FreeMass | `FreeMass.setLabel` | `DecidableEq K` |
| FreeMass | `FreeMass.singletonLumps` | `DecidableEq K` |
| FreeMass | `FreeMass.unreadError` | `DecidableEq K` |
| GaleNetwork | `GaleNetwork.augmentPath` | `DecidableEq V` |
| GaleNetwork | `GaleNetwork.augmentStep` | `DecidableEq V` |
| GaleNetwork | `GaleNetwork.expandTable` | `DecidableEq V` |
| GaleNetwork | `GaleNetwork.findAugPath` | `DecidableEq V` |
| GaleNetwork | `GaleNetwork.findNew` | `DecidableEq V` |
| GaleNetwork | `GaleNetwork.galeFlowOfCut` | `DecidableEq V` |
| GaleNetwork | `GaleNetwork.galeSolve` | `DecidableEq V` |
| GaleNetwork | `GaleNetwork.hasKey` | `DecidableEq V` |
| GrammarLaws | `findAllPredsIn` | `(y x : α) → Decidable (R y x)` |
| GrammarLaws | `findPredIn` | `(y x : α) → Decidable (R y x)` |
| HeldForReading | `HeldForReading.goExcessWithin` | `DecidableEq K` |
| HeldForReading | `HeldForReading.leastThrough` | `DecidableEq K` |
| HeldForReading | `HeldForReading.offExcessWithin` | `DecidableEq K` |
| Identification | `Identification.decBorneOut` | `DecidableEq O` |
| Identification | `Identification.decFits` | `DecidableEq O` |
| Identification | `Identification.firstFit` | `(a : α) → Decidable (p a)` |
| Identification | `Identification.leastBound` | `DecidableEq O` |
| Identification | `Identification.leastFit` | `DecidableEq O` |
| Identification | `Identification.withBound` | `DecidableEq O` |
| IdentificationRuns | `Law.decideAlike` | `DecidableEq R` |
| Identity | `Web.Census.decideContinued` | `(t : Nat) → (g f : F) → Decidable (R t g f)` |
| Identity | `Web.Census.decideContinues` | `(t : Nat) → (g f : F) → Decidable (R t g f)` |
| Identity | `Web.instDecidableArisesFrom` | `(t : Nat) → (f : F) → Decidable (W.Continues R t f)`；`(t : Nat) → (f : F) → Decidable (W.active t f)` |
| Identity | `Web.instDecidableCeasesFrom` | `(t : Nat) → (f : F) → Decidable (W.active t f)`；`(t : Nat) → (g : F) → Decidable (W.Continued R t g)` |
| Interleavings | `Interleavings.LocalLaw.fall` | `DecidableEq X` |
| Interleavings | `Interleavings.LocalLaw.footprinted` | `DecidableEq X` |
| Interleavings | `Interleavings.LocalLaw.pick` | `DecidableEq E` |
| Interleavings | `Interleavings.LocalLaw.ready` | `DecidableEq E` |
| Interleavings | `Interleavings.LocalLaw.ready.heads` | `DecidableEq E` |
| Interleavings | `Interleavings.LocalLaw.rise` | `DecidableEq X` |
| Interleavings | `Interleavings.LocalLaw.schedule` | `DecidableEq E` |
| Interleavings | `Interleavings.LocalLaw.world` | `DecidableEq X` |
| InternalModel | `InternalModel.decoder` | `DecidableEq T` |
| InternalModel | `InternalModel.listedModel` | `DecidableEq A`；`DecidableEq I` |
| InternalModel | `InternalModel.search` | `DecidableEq T` |
| InternalModel | `InternalModel.searchStep` | `Decidable (f n = r)` |
| InternalModelSufficiency | `InternalModelSufficiency.OrbitBlanket.law` | `DecidableEq T` |
| InternalModelSufficiency | `InternalModelSufficiency.membershipOfDecoder` | `DecidableEq T` |
| InternalModelSufficiency | `InternalModelSufficiency.orbitDecoder` | `(t : T) → Decidable (∃ k, Becoming.Law.orbit F r k = t)`；`DecidableEq T` |
| Kernel.Modal | `Kernel.Modal.findFiberWitness` | `(s : S₁) → Decidable (P s)`；`(x y : S₁) → Decidable (proj x = proj y)` |
| Kernel.Modal | `Kernel.Modal.findFiberWitnessFor` | `(s : S₁) → Decidable (P s)`；`(x y : S₁) → Decidable (proj x = proj y)` |
| Kernel.PredicateIteration | `Iteration.gfpDecidable` | `(X : S → Prop) → ((y : S) → Decidable (X y)) → (y : S) → Decidable (Φ X y)`；`(y : S) → Decidable (V₀ y)` |
| Kernel.PredicateIteration | `Iteration.iterDecidable` | `(X : S → Prop) → ((y : S) → Decidable (X y)) → (y : S) → Decidable (Φ X y)`；`(y : S) → Decidable (V₀ y)` |
| Labels | `Learnable.byTable` | `DecidableEq R` |
| Labels | `Learnable.decBegins` | `DecidableEq R` |
| Lasting | `Lasting.hitTime` | `DecidablePred target` |
| Learnable | `Learnable.fromLaw` | `DecidableEq R` |
| Learnable | `Learnable.fromLawAt` | `DecidableEq R` |
| Learning | `Learning.byElimination` | `DecidableEq O` |
| Learning | `Learning.decMisses` | `DecidableEq O` |
| Learning | `Learning.decMissesAt` | `DecidableEq O` |
| Learning | `Learning.decideSeen` | `DecidableEq K` |
| Learning | `Learning.index` | `DecidableEq O` |
| Learning | `Learning.indexOn` | `DecidableEq O` |
| Learning | `Learning.swapTo` | `DecidableEq O` |
| LevelAlone | `LevelAlone.readBy` | `DecidablePred marked` |
| LevelCoupling | `Complement.web` | `DecidableEq C` |
| LevelCoupling | `admissionLaw` | `(l : C → Nat) → Decidable (W.Admits l T g)`；`DecidableEq F` |
| LevelCoupling | `loweredAt` | `DecidableEq C` |
| LevelCoupling | `needLoweredAt` | `DecidableEq C` |
| LevelCoupling | `onlyAt` | `DecidableEq C` |
| LevelCoupling | `raisedAt` | `DecidableEq C` |
| LimitVerification | `Limit.says` | `DecidableEq V` |
| LimitVerification | `Limit.still` | `DecidableEq S` |
| LineOnAStock | `LineOnAStock.lineCount` | `DecidablePred S` |
| LineOnAStock | `LineOnAStock.lineTake` | `DecidablePred S` |
| LineOnAStock | `LineOnAStock.strip` | `DecidablePred Z` |
| LinearGluing | `LinearSystem.decSupport` | `DecidableEq A` |
| LinearGluing | `LinearSystem.met` | `DecidableEq A` |
| Listing | `decideIn` | `(b : α) → b ∈ l → Decidable (a = b)` |
| Listing | `keepFresh` | `Decidable P` |
| Listing | `listOnce` | `(a b : α) → a ∈ l → b ∈ l → Decidable (a = b)` |
| ListingValuation | `ListingValuation.Reader.update` | `DecidableEq O` |
| ListingValuation | `ListingValuation.answer` | `DecidableEq K` |
| ListingValuation | `ListingValuation.joint` | `DecidableEq O` |
| ListingValuation | `ListingValuation.residual` | `DecidableEq K` |
| ListingValuation | `ListingValuation.weightOf` | `DecidableEq C` |
| ListingValuation | `ListingValuation.within` | `DecidableEq K` |
| LossMatching | `Frame.classCount` | `DecidableEq K` |
| LossMatching | `Frame.lostOf` | `(c : C) → Decidable (F.realized s c)` |
| LossMatching | `LossMatching.decideDistinct` | `DecidableEq α` |
| ModelStatements | `ModelStatements.copies` | `DecidableEq I`；`DecidableEq M` |
| MoveFormation | `policyUpto` | `DecidableEq K` |
| MovingWholes | `Flow.movingWholes` | `DecidableEq D` |
| MultiScaleTowerBridge | `LaxSim.TowerSimPack` | `DecidableEq F` |
| MultiScaleTowerBridge | `LaxSim.towerSim` | `DecidableEq F` |
| MultiScaleTowerBridge | `towerDirectLaxSim` | `DecidableEq F` |
| MultiScaleTowerBridge | `towerFlowSimPack` | `DecidableEq F` |
| MultiScaleTowerBridge | `towerLevelSim` | `DecidableEq F` |
| MultiScaleTowerBridge | `towerProcess` | `DecidableEq F` |
| MultiScaleTowerBridge | `towerProj` | `DecidableEq F` |
| MultiScaleTowerBridge | `towerSimToLevel` | `DecidableEq F` |
| NamesLostInATotal | `NamesLostInATotal.addedRate` | `DecidableEq α` |
| NamesLostInATotal | `NamesLostInATotal.names` | `DecidableEq α` |
| NamesLostInATotal | `NamesLostInATotal.periodCount` | `DecidableEq α` |
| NamesLostInATotal | `NamesLostInATotal.receiptMembership` | `DecidableEq α` |
| NamesLostInATotal | `NamesLostInATotal.run` | `DecidableEq α` |
| NamesLostInATotal | `NamesLostInATotal.standing` | `DecidableEq α` |
| NeededParts | `NeededParts.instDecidableMemNeededParts` | `DecidableEq α` |
| NoFreeSearch | `NoFreeSearch.askedB` | `DecidableEq K` |
| NoFreeSearch | `NoFreeSearch.firstNotIn` | `DecidableEq K` |
| NoFreeSearch | `NoFreeSearch.ordered` | `DecidableEq K` |
| NoFreeSearch | `NoFreeSearch.unlistedFirst` | `DecidableEq K` |
| Onward | `Onward.decidedTest` | `(s : S) → (a : A) → (t : S) → Decidable (P.step s a t)`；`(s : S) → Decidable (K s)` |
| Optimum.Base | `Optimum.Shared` | `DecidableEq C` |
| Optimum.Base | `Optimum.transfer` | `DecidableEq C` |
| Optimum.Exchange | `Flow.moveUnit` | `DecidableEq C`；`DecidableEq F` |
| Optimum.Exchange | `Flow.redirect` | `DecidableEq C`；`DecidableEq F` |
| Optimum.MultiTaker | `Optimum.MutualBest` | `DecidableEq F` |
| Optimum.MultiTaker | `Optimum.alone` | `DecidableEq F` |
| OrderNormal | `Footprinted.inList` | `DecidableEq X` |
| Parting | `Parting.advance` | `(x : S) → (a : A) → (y : S) → Decidable (P.step x a y)` |
| Parting | `Parting.advanced` | `(x : S) → (a : A) → (y : S) → Decidable (P.step x a y)` |
| Parting | `Parting.candidates` | `(x : S) → (a : A) → (y : S) → Decidable (P.step x a y)`；`DecidableEq R` |
| Parting | `Parting.firstLive` | `(x : S) → (a : A) → (y : S) → Decidable (P.step x a y)` |
| Parting | `Parting.fromProcess` | `(x : S) → (a : A) → (y : S) → Decidable (P.step x a y)`；`DecidableEq R` |
| Parting | `Parting.live` | `(x : S) → (a : A) → (y : S) → Decidable (P.step x a y)` |
| Parting | `Parting.liveRun` | `(x : S) → (a : A) → (y : S) → Decidable (P.step x a y)` |
| Persistence | `Reidentify.exchangeAfter` | `DecidableEq X` |
| Persistence | `transpose` | `DecidableEq X` |
| PoolResponse | `ExchangeLaw.ofClass` | `(h : F) → (t : Nat) → (m : Nat → C → Nat) → Decidable (W.AlikeThroughUpTo obs h l m t)` |
| PooledShares | `PooledShares.bumpAt` | `DecidableEq K` |
| PooledShares | `PooledShares.listed` | `DecidableEq K` |
| Population | `Web.decideDissolves` | `(t : Nat) → (g : F) → (c : C) → Decidable (W.requires t g c)` |
| Population | `Web.decideForms` | `(t : Nat) → (g : F) → (c : C) → Decidable (W.requires t g c)` |
| Population | `beginTest` | `(a : α) → (t : Nat) → Decidable (p a t)` |
| Population | `decideSome` | `(a : α) → Decidable (p a)` |
| PositionTerms | `PositionTerms.oneAt` | `DecidableEq α` |
| Premises | `keep` | `(a : α) → Decidable (p a)` |
| Presence | `Presence.downTo` | `(a b : Nat) → Decidable (c.prec a b)` |
| Propagation | `mixCells` | `DecidableEq C` |
| ReadingLoop | `ReadingLoop.Loop.keep` | `DecidableEq S` |
| ReadingLoop | `ReadingLoop.Loop.law` | `DecidableEq S` |
| ReadingSchedule | `ReadingSchedule.Drawer.flow` | `DecidableEq C` |
| ReadingSchedule | `ReadingSchedule.Drawer.web` | `DecidableEq C` |
| ReadingSchedule | `ReadingSchedule.times` | `DecidableEq X` |
| ReadingsPersist | `Flow.descendsB` | `DecidableEq X` |
| ReadingsPersist | `Flow.lineOf` | `DecidableEq X` |
| ReadingsSelected | `ReadingsSelected.favouring` | `DecidableEq A` |
| Readout | `Readout.blame` | `DecidableEq D` |
| Readout | `Readout.firstJudge` | `DecidableEq K` |
| Readout | `Readout.pick` | `Decidable p` |
| RegimeMargin | `RegimeMargin.Coupled.Indexed.ending` | `DecidableEq ι` |
| RegimeMargin | `RegimeMargin.Coupled.Indexed.endingWithin` | `DecidableEq ι` |
| RegimeMargin | `RegimeMargin.Coupled.Indexed.setAt` | `DecidableEq ι` |
| RegimeMargin | `RegimeMargin.Coupled.Indexed.threshold` | `DecidableEq ι` |
| RegimeMargin | `RegimeMargin.Coupled.Indexed.thresholdWithin` | `DecidableEq ι` |
| Regrouping | `Web.requiredLevel` | `(t : Nat) → (f : F) → (c : C) → Decidable (W.requires t f c)` |
| Reordering | `Web.commuteDecided` | `(n : Nat) → (f : F) → Decidable (W.active n f)` |
| RequisiteVariety | `RequisiteVariety.attain` | `DecidableEq R` |
| RequisiteVariety | `RequisiteVariety.mark` | `DecidableEq R` |
| RequisiteVariety | `RequisiteVariety.markBy` | `Decidable (s = r)` |
| Reserve | `Web.redirect` | `(t : Nat) → (f : F) → Decidable (W.Supported t f)` |
| Retrodiction | `Retrodiction.changes` | `DecidableEq R` |
| RightsAndUnanimity | `RightsAndUnanimity.duo` | `DecidableEq V` |
| Runaway | `Web.raise` | `DecidableEq C` |
| Sampling | `Flow.sample` | `DecidableEq F` |
| Sampling | `Flow.unionPresent` | `DecidableEq F` |
| Sampling | `World.sample` | `DecidableEq w.Relatum` |
| Sampling | `gate` | `DecidableEq α` |
| Sampling | `gateBy` | `Decidable p` |
| SeekingOffSupport | `SeekingOffSupport.posteriorOn` | `DecidableEq H`；`DecidableEq Y` |
| SeekingOffSupport | `SeekingOffSupport.supportLik` | `DecidableEq Y` |
| Segmentation | `Segmentation.bond` | `DecidableEq α` |
| Segmentation | `Segmentation.departures` | `DecidableEq α` |
| Segmentation | `Segmentation.transitions` | `DecidableEq α` |
| Selection | `Relabel.Equivariant` | `DecidableEq K` |
| Selection | `Relabel.EquivariantChoice` | `DecidableEq K` |
| Selection | `Relabel.EquivariantValue` | `DecidableEq K` |
| Selection | `Relabel.swap` | `DecidableEq K` |
| Sensitivity | `tailLaw` | `(α : Nat → Nat) → Decidable (Becoming.VanishFrom α)` |
| Sensitivity | `vanishIndicator` | `(α : Nat → Nat) → Decidable (Becoming.VanishFrom α)` |
| SharedCodes | `SharedCodes.back` | `DecidableEq I`；`DecidableEq M` |
| SharedCodes | `SharedCodes.coin` | `DecidableEq I`；`DecidableEq M` |
| SharedCodes | `SharedCodes.hear` | `DecidableEq I`；`DecidableEq M` |
| SharedCodes | `SharedCodes.hearBy` | `DecidableEq I`；`DecidableEq M` |
| SharedCodes | `SharedCodes.heardFrom` | `DecidableEq I`；`DecidableEq M` |
| SharedCodes | `SharedCodes.hearingRun` | `DecidableEq I`；`DecidableEq M` |
| SharedCodes | `SharedCodes.holders` | `DecidableEq F` |
| SharedCodes | `SharedCodes.majority` | `DecidableEq F` |
| SharedCodes | `SharedCodes.marked` | `DecidableEq I` |
| SharedCodes | `SharedCodes.origin` | `DecidableEq I`；`DecidableEq M` |
| SharedCodes | `SharedCodes.process` | `DecidableEq I`；`DecidableEq M` |
| SharedCodes | `SharedCodes.runBy` | `DecidableEq I`；`DecidableEq M` |
| ShortDescriptions | `ShortDescriptions.pick` | `Decidable c` |
| Situations | `Situations.occ` | `DecidableEq α` |
| Standing | `World.DependenceMarksHold` | `(t : Nat) → (f c : w.Relatum) → Decidable (w.web.requires t f c)` |
| StrategyProof | `StrategyProof.InducedGe` | `DecidableEq A` |
| StrategyProof | `StrategyProof.StrategyProofByUpdate` | `DecidableEq V` |
| StrategyProof | `StrategyProof.induced` | `DecidableEq A` |
| StrategyProof | `StrategyProof.pairSet` | `DecidableEq A` |
| StrategyProof | `StrategyProof.tripleSet` | `DecidableEq A` |
| StrategyProof | `StrategyProof.update` | `DecidableEq V` |
| StrategyProof | `StrategyProof.welfare` | `DecidableEq A` |
| SurvivingDraws | `SurvivingDraws.copyWeight` | `DecidableEq X` |
| Tail | `TailRuns.FalseRule.sequences` | `Becoming.TailRuns.FalseRule` |
| Tail | `TailRuns.VanishRule.sequences` | `Becoming.TailRuns.VanishRule` |
| Tail | `lpoRuleOfVanishDecision` | `(α : Nat → Nat) → Decidable (Becoming.VanishFrom α)` |
| Tail | `neverIndicator` | `(s : Nat → Bool) → Decidable (∀ (n : Nat), s n = false)` |
| Tail | `neverLaw` | `(s : Nat → Bool) → Decidable (∀ (n : Nat), s n = false)` |
| Tail | `raisedFrom` | `(s : Nat → Bool) → Decidable (∃ n, s n = true)` |
| Tail | `vanishDecisionOfLPORule` | `(s : Nat → Bool) → Decidable (∃ n, s n = true)` |
| Tail | `vanishesFrom` | `(s : Nat → Bool) → Decidable (∀ (n : Nat), s n = false)` |
| Tail | `wlpoRuleOfLPORule` | `(s : Nat → Bool) → Decidable (∃ n, s n = true)` |
| Testing | `prefixThen` | `DecidableEq C` |
| Tower | `Tower.flow` | `DecidableEq F` |
| Tower | `Tower.reads` | `DecidableEq F` |
| Tower | `Tower.refine` | `DecidableEq F` |
| Tower | `Tower.web` | `DecidableEq F` |
| Training | `Training.setOn` | `(h : F) → (l : Nat → C → Nat) → Decidable (P h l)` |
| UnifiedDrawdownBridges | `UnifiedDrawdown.eraseOne` | `DecidableEq F` |
| UnifiedDrawdownBridges | `UnifiedDrawdown.holdersOf` | `DecidableEq F` |
| UnifiedDrawdownBridges | `UnifiedDrawdown.lookupBy` | `DecidableEq F` |
| UnitsOfSelection | `UnitsOfSelection.inWhole` | `DecidableEq D` |
| UnitsOfSelection | `UnitsOfSelection.membersOf` | `DecidableEq D` |
| UnitsOfSelection | `UnitsOfSelection.wholesIn` | `DecidableEq D` |
| UnitsOfSelection | `UnitsOfSelection.wholesOf` | `DecidableEq D` |
| Unrolling | `Learnable.fromWorld` | `DecidableEq R` |
| Unrolling | `Learnable.readAt` | `DecidableEq R` |
| Unrolling | `Learnable.reading` | `DecidableEq R` |
| Viability | `Viability.guardedHistory` | `DecidablePred guard` |
| Viability | `Viability.guardedStep` | `DecidablePred guard` |
| Weighted | `dirac` | `DecidableEq Ω` |
| Weightings | `Flow.drawnAcross` | `DecidableEq F` |
| Weightings | `Flow.firstActiveOther` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` |
| Weightings | `Flow.givenFrom` | `DecidableEq F` |
| Weightings | `Flow.gradedDrawn` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` |
| Weightings | `Flow.gradedStoreDrawn` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` |
| Weightings | `Flow.leastDrawn` | `DecidableEq C`；`DecidableEq F` |
| Weightings | `Flow.routedDrawn` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` |
| Weightings | `Flow.sharedDrawn` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` |
| Weightings | `Flow.storeDrawn` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` |
| Weightings | `Web.capacityWithout` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` |
| Weightings | `Web.decRoutesAt` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` |
| Weightings | `Web.demandAt` | `DecidableEq C` |
| Weightings | `Web.drawnUnit` | `DecidableEq C` |
| Weightings | `Web.otherCapacity` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` |
| Weightings | `Web.othersThrough` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` |
| Weightings | `Web.routed` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` |
| Weightings | `Web.routedCapacity` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` |
| Weightings | `Web.routedGive` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` |
| Weightings | `Web.routedShares` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` |
| Weightings | `Web.shares` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq C`；`DecidableEq F` |
| Weightings | `Web.shortCapacity` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` |
| Weightings | `Web.shortfall` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` |
| Weightings | `Web.storeNeed` | `(t : Nat) → (x : F) → Decidable (W.active t x)`；`DecidableEq F` |
| Weightings | `decSomeEq` | `DecidableEq α` |
| WholeFlows | `Flow.wholes` | `DecidableEq D` |
| WholeFlows | `Flow.wholesAlong` | `DecidableEq D` |
| WholeFlows | `Flow.wholesNet` | `DecidableEq D` |
| WholeFlows | `Web.frozenAt` | `DecidableEq C` |
| WholeFlows | `Web.wholes` | `DecidableEq D` |
| WholeFlows | `Web.withLevelAt` | `DecidableEq C` |
| WholesLasting | `Web.loweredBy` | `DecidableEq C` |

另：一个部分以 `part : F → Bool` 给出，它的切分由类型定下（`Becoming.Admission`、`Becoming.Significance`）；这是比较的参数，不是关于世界的前提。 / Also: a part is given as `part : F → Bool`, its split decided by its type (`Becoming.Admission`, `Becoming.Significance`); it is a parameter of the comparison, not a premise about the world.
