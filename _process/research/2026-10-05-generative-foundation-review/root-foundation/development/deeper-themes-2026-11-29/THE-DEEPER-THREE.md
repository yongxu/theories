# Three deeper wisdoms on the map: ending, flourishing, practical wisdom

*29–30 November 2026. Row DT, at [Ren's word](../../../../../../sources/15-codex-theory-conversations/2026-11-29-go-deeper-ending-flourishing-practical-wisdom.md) "please go deeper". Lean by Codex astra at ultra effort in three lanes. Independent Opus readers read lanes R and F twice and lane J once, and a final reader read every later round and this page. Telling by the Claude session of row DT. The two overlay rounds are assembled on the payload branch `claude/deeper-themes-20261130` for the integrator's next train. AI-written.*

**The question.** Are ending and letting go, flourishing beyond continuing, and practical wisdom only "less formal" wisdoms, or do they have a grain the Lean can hold?

**The answer.** They have one, and most of it was already in the ledger under the account's own names ([coverage](COVERAGE.md)). This round added two laws the ledger lacked, and new cases of a third it already held. Each was pushed until a witness stopped it:

1. **Where counted levels carry an opening, they keep receiving.** <a id="dt-flourishing-beyond-continuing"></a>A course whose possible keeps widening makes every carrier of that possible take ever more distinct values. Where the carrier is stock, or a record counted as a level, it exceeds every bound. Under the first law, the rest then gives net, or the boundary opens, arbitrarily late. Arising with ceasing also follows: where every possible kind occurs among active formations and the census returns within a bound, the opening keeps bringing in kinds outside every finite list, and ceasing recurs. 方生方死 is read beside this law, not proved by it.
2. **The cost of acting on old readings is the drift times their age.** <a id="dt-ending-and-letting-go"></a>On courses moving at most d per step, every rule acting on readings whose newest is a steps old errs by at least d·a on some course, and acting on the newest attains it. A weighted average's worst lag is d times its weighted mean age. An estimate that keeps everything falls behind without bound on a course rising steadily by d > 0. Mixing a fixed share of each new reading keeps a margin, and the margin law is exact. It was first read as a case of 为道日损, but that saying speaks of no reading's age; chapter 06 reads its 损 against [the split that makes sense](../../../../../../theories/becoming/chapters/03-KNOWING.md#r-the-split-that-makes-sense).
3. **Rule and weighing: the law was there, and its cases are now named.** <a id="dt-practical-wisdom"></a>Given choice, a rule acting through a reading is good everywhere exactly where each class the reading treats as alike has one act good throughout it (`GuardHorizon.uniform_policy_iff_fiber_feasible` in `Becoming.Keeping`). Where that fails, three ways are shown, not shown to be all: read finer, defer to a supplied best policy, or read again at each step. An act fixed once keeps a margin forever, on every course moving at most d per step, only when d = 0. This is a case of 执中无权，犹执一也.

**Round 2, the opens** (30 November, at Ren's word "look into the opens"):
- **Memory against noise.** Noise is what makes keeping older readings pay. On a steady ramp, mean squared error is exactly (d·weighted mean age)² + v·Σbᵢ²/(Σbᵢ)², the worst case over courses moving at most d per step. An earlier reading weighted lightly enough helps at every positive noise (weights [m, 1] help exactly when d² < 2v·m), while some equal window helps exactly when d² < 2v.
- **The second order of 生生.** A strict order on all level paths puts every course that keeps widening above every one that does not; within each status it agrees with eventual widening (it is the lexicographic order). On a family, such an order keeps every eventual widening exactly when no stopper eventually widens a keeper. Where both kinds exist, no finite record decides keeping widening.
- **New kinds.** Where later kinds refine earlier ones, classmates split exactly when, somewhere on their joint new orbit, a pair still of one earlier kind is read apart or stepped into different earlier kinds. Locating that pair uniformly from a refuted agreement is equivalent to Markov's principle.

The rest of this page states each law with its premises, what it joins, what failed on the way, and what the traditions say beside it.

## 1. Where counted levels carry an opening, they keep receiving (生生)

The ledger already held:
- a whole of ending parts persists only through ever new parts (`whole-persists-through-generation`);
- under a census bounded by B, arising recurs exactly when ceasing recurs (`bounded-census-keeps-pace`);
- the possible relative to what is held grows only where what is held changes (`where-the-possible-grows`).

It recorded as not shown "that renewal gives widening". A relay can renew forever and only return.

Lane R’s carrier theorem is in `Becoming.OpeningCarrier`. `Becoming.RenewalOpening` holds the renewal criterion, the `CountedOpening` results and the `RecordedExchange` witnesses.

- **The criterion.** `Reaching.keepsWidening_iff_kindsAriseOutside` is an exact iff at its premises. A course keeps widening exactly where what it opened stays open and kinds keep arising outside every finite list.
  - The forward direction needs decidable activity and kind equality, finite active covers, and realization (every possible kind occurs among active formations).
  - The reverse direction needs finite snapshot covers and admission (every arising kind is possible).
  - `OpeningCases.five_cases` and `always_active` give witnesses showing four of these premises needed.
- **Arising with ceasing.** `Run.renewal_of_held_opening`: where the held possible keeps widening under the forward premises, a kind outside any given list arises at or after any step. It was absent then and becomes possible later. Where an exact census returns within one bound, ceasing recurs; the census enters only this ceasing half. The proof calls `Listed.ceasing_of_returning` and `Reaching.not_reach_of_grows` by proof term.
- **The carrier.** `distinct_carrier_values_of_opening`: where equal values of a carrier carry later admissions back, every such carrier takes unboundedly many values on the opening's tail. Where the carrier is the levels of a finite family of conditions, stock exceeds every bound and rises arbitrarily late. With a duplicate-free list and no gain inside, the rest gives net, or the boundary is open, arbitrarily late (`Flow.from_rest_or_open_of_carrier_values`).
  - `Web.KeepsWidening.from_rest_or_open` now derives from this law by proof term, below it, not beside.
  - In `Becoming.Novelty`, `Web.unbounded_of_distinct_configs` now follows from `Web.stock_unbounded_of_carrier_values`. Its signature retains the unused lateness premise for callers. The proof uses only the lists from step zero and their distinct configurations. Five proofs in `Gain.lean` keep their original rise or gain arguments.
- **A record that is counted, and one that is not.**
  - `RecordedExchange.opening_on_record`: two formations swap one unit every step, every level stays at one, and the possible keeps widening, clocked by a record of the uptake that is not counted as a level. Where nothing counted carries the possible, nothing is owed. This is a wall to keep, not a free lunch: the cost has moved to a record the model does not count.
  - `Flow.counted_record_of_opening`: count the record as a level, as `Web.withRecord` does, and it exceeds every bound. Under the first law, every duplicate-free finite family holding it then receives a net gift from the rest, or has an open boundary, arbitrarily late.
  - `Flow.closed_counted_record_breaks_first_law`: under eventual balance and closure, some participant gives more than it takes arbitrarily late.
  - `RecordedExchange.counted_swap` shows the swap breaking the first law by construction once its record is counted.
- **What failed.** The hypothesis that new active kinds are needed: two kinds can alternate forever while the possible keeps growing, where realization fails (`KindProfiles.Alternating.two_formations_miss_possible_kinds`).
- **The second order of widening (round 2, lane S).**
  - `Web.WidensByKeeping` (`widensByKeeping_order`) is a strict partial order on all level paths. It puts every course that keeps widening above every course that stops (`widensByKeeping_of_keeps`), and between courses of the same status it agrees exactly with eventual widening (`widensByKeeping_iff_of_same`). It is near-definitional, the lexicographic order: status first, then eventual widening.
  - It ranks a still-opening course above a saturated one, though the saturated one widens it at every step (`OwnCondition.rising_above_full`). That is the choice it makes, and on a family holding such a pair no keeper-first order avoids it: keepers can be put first while keeping every eventual widening exactly where no stopper eventually widens a keeper (`ranksWideningOnTail_iff`). The saturated course is the obstruction; this turns the reading told beside `not_monotone` into a theorem (`OwnCondition.no_order_on_all_courses`). "More" and "still opening" can part.
  - **No finite record decides it.** `Sequences.neither_of_tail`: on the process of all sequences, a reading preserved when sequences agree from some step on, with a member and a non-member, is neither verifiable nor refutable by any finite stretch. Whether a course keeps widening is such a reading (`Web.widening_neither`), and so is any comparison strictly ranking keepers above stoppers (`widening_comparison_record`, through `dense_of_tail`). The stock’s `eventually_neither` calls `Sequences.neither_of_tail` in `Becoming.EventualWideningInstances`. The second order is recognized, not measured.
- **How new kinds form (round 2, lane K).** Round 1's criterion took the kinds as given. `Becoming.FormedKinds` takes a kind to be a class of configurations with the same future readings under the law at a stage, and lets both the step and the reading change between stages.
  - **Where two classmates split.** `Law.split_iff_read_or_step_on_orbit`: two configurations of one earlier kind come apart exactly when, somewhere on their own joint orbit, they are still of one earlier kind and either the new reading tells them apart or the new step sends them into different earlier kinds. Finding that place uses settled earlier membership and a finite separating reading; the converse needs only that later kinds refine earlier ones. Its reverse uses only that the new step keeps new kinds (`sameFuture_coarsest.2.1`). Coarseness itself is the reverse half of `sameFuture_iff_read_and_carry_on_orbit`: where no orbit pair still of one earlier kind breaks, the two stay one kind. Classically the law is the contrapositive of coarseness. Its sharp content is constructive.
  - **A step-break nothing reads makes no kind.** `ChangedKindCases.exchange_without_reading`: under a constant reading a swap parts earlier classmates, yet all new futures agree; refinement fails there, so the converse needs it. `change_keeps_classes` changes both step and reading and keeps every kind.
  - **Locating a new kind costs Markov's principle.** `LocatingKindChange.locating_splits_iff_markov`: with earlier membership settled and readings decidably comparable along the orbit, locating, uniformly, where two earlier classmates split once their agreement is refuted is equivalent to Markov's principle for binary streams. `locating_split_iff_equality_decision`: locating even a split at time one decides equality of two arbitrary values. On that witness the split is proved, while locating it decides x = y.
  - **Names of kinds and widening.** On numbered configurations with decidable future equivalence, name each kind by its least member (`firstOfKind_exists`). A new name is a split (`newFirstOfKind_iff_split`), and the possible of names keeps widening exactly when, after every stage, some earlier kind later splits (`firstOfKind_opening`). The join to round 1's criterion is by recognition: names are their own population, so realization holds trivially, and formed kinds do work only in the first part.
  - The configurations and the stage laws are still supplied.
- **Still open.** How a system brings in new configurations or chooses its next couplings, and when keeper priority is warranted.

## 2. The cost of acting on old readings is the drift times their age

The ledger held tracking in the limit (`learning-through-a-map-is-tracking-in-the-limit`) and fixed-step tracking on the reals (`ConstructiveSynthesis.NonStationarySGDTracking`). It held no core law of what memory costs a learner when the world moves.

Lane F’s noiseless laws concern natural-valued courses. `Becoming.ReadingAge` brings the `ReadingLag`, `ReadingWeight`, `WeightedReadingExcess` and `ActingOnReadingAge` overlay results together with J’s timed-reading cases. `Becoming.FixedShareReading` holds the mixing theorem and the `ReadingSettling`, `FadingReading` and `IntermittentReading` results.

- **The least error is the drift times the newest reading's age.** `ReadingAge.newest_and_weighted_margins`: on courses moving at most d per step, every rule returning a value from dated readings whose newest is a steps old errs by at least d·a on some course; returning the newest reading errs by at most d·a on every course.
- **A weighted average's worst lag is d times its weighted mean age.** `ReadingWeight.tracks_all_courses_iff`: a margin covers every course moving at most d per step exactly when it covers d times the weighted sum of the readings' ages. A course rising steadily by d attains it (`lag_eq_weighted_age`). `tracks_with_excess_iff`: the exact excess over acting on the newest reading is d times (weighted mean age − a).
- **Keeping everything falls behind.** On a course rising steadily by d > 0, `ReadingLag.window_mean_lag` gives the mean of the last n+1 readings a lag of exactly nd/2, and `ReadingLag.whole_mean_eventually_exceeds` makes the whole mean's lag exceed every bound.
- **The margin law of forgetting.** `FixedShareReading.mix_keeps_margin_iff`: mixing fresh weight f into retained weight r, after the course moves, keeps an error margin M against every step of size at most d exactly when r·d ≤ f·M.
  - `FixedShareReading.fixed_share_settles`: with a fresh share of 1/(p+1), an error starting within pd + C is within pd + C·(p/(p+1))ⁿ after n steps. `fixed_share_ramp_attains` gives equality on the ramp from pd + C, from estimate zero.
  - `unbounded_error_needs_small_shares`: an error leaving every bound needs fresh shares arbitrarily small somewhere on every tail. Shares that become small eventually are enough for escape (`lag_escapes_of_fading_new_share`), but they are not needed: half shares can recur while the lag grows without bound (`escaping_with_recurring_half_share`).
  - `ConstructiveSynthesis.NonStationarySGDTracking` is the sibling on the reals, related by recognition only: it reads before the move, this law after. New here are the exact iff, weights that vary in time, the converse, and the settling rate.
- **What failed.** My conjecture was that a newest reading weighted toward nothing must fall behind. It is false: weights 1 today and n+1 yesterday give the newest a vanishing share, yet the error stays below d (`ReadingWeight.vanishing_newest_share_with_bounded_lag`). What decides the lag is the age of what is held, not how little the new is weighed.
- **Memory against noise: the timely window (round 2, lane N; 过犹不及 in time).** Without noise the newest reading is best. Noise is what makes keeping older readings pay. The setting is a natural-valued course, with independent noise +e or −e at each reading, equally likely, and v = e²; errors are squared and counted over every noise history.
  - **One count.** `ReadingNoiseWeight.weighted_error` and `ReadingNoiseCourse.weighted_ramp_error`: on the ramp B + dt, a weighted estimate's mean squared error is exactly (d · weighted mean age)² + v · Σbᵢ²/(Σbᵢ)². The first term is the cost of age, the second the noise left by too few readings. It is built on `Typicality.spread` and `square_gap` by proof term. `loss_eq_countedError` joins the equal-window count to the weighted one.
  - **The equal window.** `ReadingWindow.ramp_error`: on a stretch rising by d per step, the mean of its w readings has error [d(w−1)/2]² + v/w, attained as the worst case over courses moving at most d per step (`sharp_window_bound`; `window_error_le_ramp` is the unit-weight case of `weighted_error_le_ramp`). `best_window_iff` gives every best width, ties included, by T_{w−1} ≤ 4v ≤ T_w with T_w = d²(2w−1)w(w+1); `minimax_window_iff` gives the same bracket for the worst case.
  - **When memory helps.** `improves_newest_iff`: some equal window beats the newest reading exactly when d² < 2v. My conjecture that any positive noise suffices for an equal window was false: at d = 2, e = 1 the newest reading alone is best among equal windows (`newest_best_with_positive_noise`). With unequal weights a previous reading helps at every positive noise: weights [m, 1] beat the newest exactly when d² < 2e²·m (`previous_reading_helps_iff`); at d = 2, e = 1 the weights [5, 1] give 5/6 against 1. Only [m, 1] weights are characterized.
  - **Both extremes fail.** Keeping only the newest leaves v. On a ramp, the whole history's error exceeds B² once the rise exceeds 2B (`whole_error_exceeds`). `two_better_than_both_iff` gives exactly when width two beats both.
  - Outside these proofs: general centered noise laws, dependent noise, and noise correlated with the course. The sibling on the reals is `ConstructiveSynthesis.SGDTracking.stochastic_rms_tracking_step`.
- **What does not end holds room.**
  - `Web.Census.room_after_lasting`: under a census bounded by B, k distinct formations active throughout leave room for at most B − k others. At k = B nothing arises across a step whose ends both lie in that span.
  - `Web.Census.read_alike_of_full_after` joins this to the firewall by proof term, through `Flow.Balances.read_alike_of_unreached_active` and `TimedResponse.answer_alike_before`. It needs balance, common-start withholding, `Taking`, `Acting` and a readout through coupled history. Then while disjoint lasting members fill the census, the others are read alike by a present reader the earlier ones did not reach.
  - Witnesses drop unreachability (`earlier_gift_remains`) and `Acting` (`inactive_giver`).
- **Ending is also accepted correction** (in the ledger already). `what-holding-for-a-reading-is-worth`: holding one's act for a reading that tells the candidate gains exactly where no act is best at every listed candidate of positive weight. With a stopping rule it is the off-switch game. Where one's model is certain of the best act, holding gains nothing.

## 3. Rule and weighing: the law was there, and its cases are now named (经与权，时中)

Lane J found the fibre law in the ledger’s record `when-to-inquire-and-when-to-respond`. It now lives in `Becoming.Keeping` under its original name, `GuardHorizon.uniform_policy_iff_fiber_feasible`. Given choice from readings into acts, a rule acting on the reading is good everywhere exactly when every class the reading treats as alike has one act good throughout it.

- **Its neighbours are its cases by recognition.** The fit checked `selection-right-exactly-where-read`, `the-move-alone-underdetermines`, `the-gap-for-ones-own-act` and the holding law. The guard application itself calls the fibre theorem in `GuardHorizon.uniform_iff`.

  None is shortened, except one fit that saves a line against an added import (fits 1→1, 3→4, 2→2, 1→9, 8→15, 7→21, 5→4). So the proposed union was withdrawn: one law, told once, with its cases named.
- **What is new.** The timed-reading cases are in `Becoming.ReadingAge` and the holding and inquiry cases in `Becoming.RuleAndWeighing`.
  - `TimedReadingFit.initial_reading_margin_iff`: an act chosen once from the initial level stays within a margin forever on every course moving at most d per step only when d = 0. Read beside 执中无权，犹执一也: a middle held once does not hold across every moving course. On one particular course a fixed act can still keep a margin (`changing_with_fixed_margin`).
  - `TimedReadingFit.late_reading_margin_iff`: a rule acting on a reading ℓ steps old keeps margin b on every such course exactly when dℓ ≤ b, and returning the reading attains it. Read beside 时中. The payload uses one 8-line proof in `Becoming.ReadingAge`. It applies `some_course_error_ge` and `newest_error_le` from §2.
  - `HoldingReadingFit.held_reading_gains_of_not_all_cells_match` (choice-free): if the reading classes do not all admit an open act tying a supplied best policy at every positive-weight listed candidate in the class, that policy strictly beats every open rule on one's own reading. The converse in `held_reading_gains_iff` uses choice through `HeldForReading.cell_policy_iff`. Holding is a case of the fibre law by recognition. Its cell condition requires an open act even on an empty cell. Read beside 权 as deferring.
  - `InquiryReadingFit.inquiry_reply_iff`: one inquiry that keeps its first reading and observes its step allows a good reply from every designated start exactly where it is enabled there and each pair of readings has one act good throughout its reachable successors (choice for the converse). Inquiry is a case by proof term. The converse applies `uniform_policy_iff_fiber_feasible` to the paired readings of enabled steps.
  - `InquiryReadingFit.common_to_rule_iff_choice`: for fixed reading and act types, turning every common response on a surjective reading into a rule is equivalent to choice from readings into acts. Constructively, responding rightly in each case is not yet having a rule.
- **Still open.** Choosing among inquiries, and the cost of waiting.

## The thread through the three (a reading, mine)

In each theme, what closes is something fixed held against what moves: a middle held once (执一), an estimate that keeps everything, levels that must carry an opening. What keeps open is turnover: of parts (ending), of readings (letting go), of the reading itself (weighing). Pieces of this thread are joined by proof:
- the census law joins ceasing to opening (`renewal_of_held_opening`);
- the firewall law joins a full census to what present readers cannot tell apart (`read_alike_of_full_after`);
- accepting correction calls the law of a model-chosen course that never tests itself (`HeldForReading.SignLoop.rests_unread` → `ReadingLoop.Loop.rests_of_unrefuted`).

The thread as a whole is my arrangement, not a theorem.

## Beside the laws: what the traditions said

Each saying is kept with its language and system. Row DT's own sayings are in [sayings.jsonl](../../../../../../theories/becoming/results/wisdom/passes/r-dt-deeper-themes/sayings.jsonl), moved byte for byte on 30 November into row WS's wisdom store: eight stored texts quoted verbatim with their hashes, and one cited. Their relations to these laws are in [links.jsonl](../../../../../../theories/becoming/results/wisdom/passes/r-dt-deeper-themes/links.jsonl). It also links 15 of row WT's sayings, each relation read under row WS's definitions and checked by its blind second readers except the newest, as [read.json](../../../../../../theories/becoming/results/wisdom/passes/r-dt-deeper-themes/read.json) records; those sayings are kept in row WT's passes, [`passes/r-wt-*`](../../../../../../theories/becoming/results/wisdom/passes/).
- 《孟子》4A17: 男女授受不亲，礼也。嫂溺援之以手者，权也. 7A26: 执中无权，犹执一也. 《中庸》: 君子而時中. 《老子》48: 为学日益，为道日损. 《系辞上》: 日新之谓盛德，生生之谓易. 《庄子·齐物论》: 方生方死，方死方生. Zhuangzi says this of standpoints, "this" and "that", arising together; reading it of birth and death is a later reading.
- From row WT:
  - Aristotle, *Nicomachean Ethics* VI.7–8 (knowing what is healthy in general and recognizing it in the case come apart), and I.7;
  - Gītā 2.47 (a claim on action, not its fruit);
  - Epictetus, Epicurus and Lucretius on death: three different arguments;
  - Qohelet 3;
  - MN 61 (examine an act before, during and after);
  - 察今;
  - Kuṟaḷ 635;
  - *mino-bimaadiziwin* and *sumak kawsay*;
  - the Florentine Codex's *tlamatini*;
  - *ilmu padi*.
- **Contraries kept as contraries.** Two readings stand against an account rooted in continuation: Sāṃkhya's witness that never acts, and the Buddhist case in which ending a continuation (相续灭) is the good sought (SĀ 293; SN 22.59). These laws do not answer them, and `what-the-dynamics-leave-open` says why no dynamics-only statement could.

## How to check

The [core package](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/README.md) lists the eleven payload modules and describes their theorems. Round 1’s folds are in `KeepingWidening`, `Novelty`, `Retaining` and `Feedback`. The payload keeps `HandoffOptionEntry`’s triangle proof. Its proposed fit reused the drift bound only by reindexing it. Round 2’s folds are in `ComparingCourses` and `EventualWideningInstances`. The latter keeps `Web.splice`, `splice_before` and `splice_from`, all named by the [eventual-widening record](../../../../../../theories/becoming/results/records/eventual-widening.json).

The [study copies](lean/) preserve both rounds’ overlays and fits as `.lean.txt`, with the lane reports, readers’ notes and scratch-build receipts. The assembled payload’s queued scratch build compiled the 485-module closure. Its 37 audited package targets reported `unclean: []` and empty axiom dependencies.

The integrator’s train carries the combined core run, proof uses, records, homes in chapters 01, 04, 07 and 08, the Chinese edition and the full gate.
