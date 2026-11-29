# Three deeper wisdoms on the map: ending, flourishing, practical wisdom

*29–30 November 2026. Row DT, at [Ren's word](../../../../../../sources/15-codex-theory-conversations/2026-11-29-go-deeper-ending-flourishing-practical-wisdom.md) "please go deeper". Lean by Codex astra at ultra effort in three lanes. Independent Opus readers read lanes R and F twice and lane J once, and a final reader read every later round and this page. Telling by the Claude session of row DT. Overlays only: nothing here is on main's Lean yet. AI-written.*

**The question.** Are ending and letting go, flourishing beyond continuing, and practical wisdom only "less formal" wisdoms, or do they have a grain the Lean can hold?

**The answer.** They have one, and most of it was already in the ledger under the account's own names ([coverage](COVERAGE.md)). This round added two laws the ledger lacked, and new cases of a third it already held. Each was pushed until a witness stopped it:

1. **Where counted levels carry an opening, they keep receiving.** <a id="dt-flourishing-beyond-continuing"></a>A course whose possible keeps widening makes every carrier of that possible take ever more distinct values. Where the carrier is stock, or a record counted as a level, it exceeds every bound. Under the first law, the rest then gives net, or the boundary opens, arbitrarily late. Arising with ceasing also follows: where every possible kind occurs among active formations and the census returns within a bound, the opening keeps bringing in kinds outside every finite list, and ceasing recurs. 方生方死 is read beside this law, not proved by it.
2. **The cost of acting on old readings is the drift times their age.** <a id="dt-ending-and-letting-go"></a>On courses moving at most d per step, every rule acting on readings whose newest is a steps old errs by at least d·a on some course, and acting on the newest attains it. A weighted average's worst lag is d times its weighted mean age. An estimate that keeps everything falls behind without bound on a course rising steadily by d > 0. Mixing a fixed share of each new reading keeps a margin, and the margin law is exact. This is one case of 为道日损, letting go of what was learned.
3. **Rule and weighing: the law was there, and its cases are now named.** <a id="dt-practical-wisdom"></a>Given choice, a rule acting through a reading is good everywhere exactly where each class the reading treats as alike has one act good throughout it (`GuardHorizon.uniform_policy_iff_fiber_feasible`). Where that fails, three ways are shown, not shown to be all: read finer, defer to a supplied best policy, or read again at each step. An act fixed once keeps a margin forever, on every course moving at most d per step, only when d = 0. This is a case of 执中无权，犹执一也.

The rest of this page states each law with its premises, what it joins, what failed on the way, and what the traditions say beside it.

## 1. Where counted levels carry an opening, they keep receiving (生生)

The ledger already held:
- a whole of ending parts persists only through ever new parts (`whole-persists-through-generation`);
- under a census bounded by B, arising recurs exactly when ceasing recurs (`bounded-census-keeps-pace`);
- the possible relative to what is held grows only where what is held changes (`where-the-possible-grows`).

It recorded as not shown "that renewal gives widening". A relay can renew forever and only return.

What this round proves (modules `Becoming.RenewalOpening`, `OpeningCarrier`, `CountedOpening`, `RecordedExchange`; lane R):
- **The criterion.** `Reaching.keepsWidening_iff_kindsAriseOutside` is an exact iff at its premises. A course keeps widening exactly where what it opened stays open and kinds keep arising outside every finite list.
  - The forward direction needs decidable activity and kind equality, finite active covers, and realization (every possible kind occurs among active formations).
  - The reverse direction needs finite snapshot covers and admission (every arising kind is possible).
  - `OpeningCases.five_cases` and `always_active` give witnesses showing four of these premises needed.
- **Arising with ceasing.** `Run.renewal_of_held_opening`: where the held possible keeps widening under the forward premises, a kind outside any given list arises at or after any step. It was absent then and becomes possible later. Where an exact census returns within one bound, ceasing recurs; the census enters only this ceasing half. The proof calls `Listed.ceasing_of_returning` and `Reaching.not_reach_of_grows` by proof term.
- **The carrier.** `distinct_carrier_values_of_opening`: where equal values of a carrier carry later admissions back, every such carrier takes unboundedly many values on the opening's tail. Where the carrier is the levels of a finite family of conditions, stock exceeds every bound and rises arbitrarily late. With a duplicate-free list and no gain inside, the rest gives net, or the boundary is open, arbitrarily late (`Flow.from_rest_or_open_of_carrier_values`).
  - `Web.KeepsWidening.from_rest_or_open` now derives from this law by proof term, below it, not beside.
  - `Novelty.unbounded_of_distinct_configs` and five proofs in `Gain.lean` stay beside it.
- **A record that is counted, and one that is not.**
  - `RecordedExchange.opening_on_record`: two formations swap one unit every step, every level stays at one, and the possible keeps widening, clocked by a record of the uptake that is not counted as a level. Where nothing counted carries the possible, nothing is owed. This is a wall to keep, not a free lunch: the cost has moved to a record the model does not count.
  - `Flow.counted_record_of_opening`: count the record as a level, as `Web.withRecord` does, and it exceeds every bound. Under the first law, every duplicate-free finite family holding it then receives a net gift from the rest, or has an open boundary, arbitrarily late.
  - `Flow.closed_counted_record_breaks_first_law`: under eventual balance and closure, some participant gives more than it takes arbitrarily late.
  - `RecordedExchange.counted_swap` shows the swap breaking the first law by construction once its record is counted.
- **What failed.** The hypothesis that new active kinds are needed: two kinds can alternate forever while the possible keeps growing, where realization fails (`KindProfiles.Alternating.two_formations_miss_possible_kinds`).
- **Still open.** The second order of widening. `Reaching.IncludesWideningClasses` is a preorder of courses, by the classes within which each keeps widening (`Reaching.wideningClasses_preorder`). It can reverse first-order widening (`WiderNow.Full.wideningClasses_reverse_range`), so it is not the order 生生 asks for. Also open: how new kind spaces form.

## 2. The cost of acting on old readings is the drift times their age (为道日损)

The ledger held tracking in the limit (`learning-through-a-map-is-tracking-in-the-limit`) and fixed-step tracking on the reals (`ConstructiveSynthesis.NonStationarySGDTracking`). It held no core law of what memory costs a learner when the world moves.

What this round proves (modules `Becoming.ReadingLag`, `ReadingWeight`, `ReadingAge`, `ActingOnReadingAge`, `FixedShareReading`, `ReadingSettling`, `FadingReading`; lane F). All of these laws are about natural-valued courses with no noise.
- **The least error is the drift times the newest reading's age.** `ReadingAge.newest_and_weighted_margins`: on courses moving at most d per step, every rule returning a value from dated readings whose newest is a steps old errs by at least d·a on some course; returning the newest reading errs by at most d·a on every course.
- **A weighted average's worst lag is d times its weighted mean age.** `ReadingWeight.tracks_all_courses_iff`: a margin covers every course moving at most d per step exactly when it covers d times the weighted sum of the readings' ages. A course rising steadily by d attains it (`lag_eq_weighted_age`). `tracks_with_excess_iff`: the exact excess over acting on the newest reading is d times (weighted mean age − a).
- **Keeping everything falls behind.** On a course rising steadily by d > 0, `ReadingLag.window_mean_lag` gives the mean of the last n+1 readings a lag of exactly nd/2, and `ReadingLag.whole_mean_eventually_exceeds` makes the whole mean's lag exceed every bound.
- **The margin law of forgetting.** `FixedShareReading.mix_keeps_margin_iff`: mixing fresh weight f into retained weight r, after the course moves, keeps an error margin M against every step of size at most d exactly when r·d ≤ f·M.
  - `FixedShareReading.fixed_share_settles`: with a fresh share of 1/(p+1), an error starting within pd + C is within pd + C·(p/(p+1))ⁿ after n steps. `fixed_share_ramp_attains` gives equality on the ramp from pd + C, from estimate zero.
  - `unbounded_error_needs_small_shares`: an error leaving every bound needs fresh shares arbitrarily small somewhere on every tail. Shares that become small eventually are enough for escape (`lag_escapes_of_fading_new_share`), but they are not needed: half shares can recur while the lag grows without bound (`escaping_with_recurring_half_share`).
  - `ConstructiveSynthesis.NonStationarySGDTracking` is the sibling on the reals, related by recognition only: it reads before the move, this law after. New here are the exact iff, weights that vary in time, the converse, and the settling rate.
- **What failed.** My conjecture was that a newest reading weighted toward nothing must fall behind. It is false: weights 1 today and n+1 yesterday give the newest a vanishing share, yet the error stays below d (`ReadingWeight.vanishing_newest_share_with_bounded_lag`). What decides the lag is the age of what is held, not how little the new is weighed.
- **What it does not say.** There is no noise here, and in a noiseless world the newest reading is best. Keeping older readings pays against noise, by averaging it, and nothing here proves that counterweight. The probabilistic layer (row PL) is its natural home.
- **What does not end holds room.**
  - `Web.Census.room_after_lasting`: under a census bounded by B, k distinct formations active throughout leave room for at most B − k others. At k = B nothing arises across a step whose ends both lie in that span.
  - `Web.Census.read_alike_of_full_after` joins this to the firewall by proof term, through `Flow.Balances.read_alike_of_unreached_active` and `TimedResponse.answer_alike_before`. It needs balance, common-start withholding, `Taking`, `Acting` and a readout through coupled history. Then while disjoint lasting members fill the census, the others are read alike by a present reader the earlier ones did not reach.
  - Witnesses drop unreachability (`earlier_gift_remains`) and `Acting` (`inactive_giver`).
- **Ending is also accepted correction** (in the ledger already). `what-holding-for-a-reading-is-worth`: holding one's act for a reading that tells the candidate gains exactly where no act is best at every listed candidate of positive weight. With a stopping rule it is the off-switch game. Where one's model is certain of the best act, holding gains nothing.

## 3. Rule and weighing: the law was there, and its cases are now named (经与权，时中)

The fit check (lane J) found the law already in the ledger: `GuardHorizon.uniform_policy_iff_fiber_feasible`, the law of the record `when-to-inquire-and-when-to-respond`. Given choice from readings into acts, a rule acting on the reading is good everywhere exactly when every class the reading treats as alike has one act good throughout it.
- **Its neighbours are its cases by recognition.** Each of these was fitted to it:
  - `selection-right-exactly-where-read`, `the-move-alone-underdetermines`, `the-gap-for-ones-own-act` and the holding law;
  - its own guard form.

  None is shortened, except one fit that saves a line against an added import (fits 1→1, 3→4, 2→2, 1→9, 8→15, 7→21, 5→4). So the proposed union was withdrawn: one law, told once, with its cases named.
- **What is new.**
  - `TimedReadingFit.initial_reading_margin_iff`: an act chosen once from the initial level stays within a margin forever on every course moving at most d per step only when d = 0. Read beside 执中无权，犹执一也: a middle held once does not hold across every moving course. On one particular course a fixed act can still keep a margin (`changing_with_fixed_margin`).
  - `TimedReadingFit.late_reading_margin_iff`: a rule acting on a reading ℓ steps old keeps margin b on every such course exactly when dℓ ≤ b, and returning the reading attains it. Read beside 时中. In lane F's fit it is a case by proof of `some_course_error_ge` and `newest_error_le`, the law of §2 (31 lines become 7), without J's call to `fiber_of_uniform`. Only one of the two proofs can land.
  - `HoldingReadingFit.held_reading_gains_of_not_all_cells_match` (choice-free): where some class of one's own reading has no act tying a supplied best policy at every listed candidate of positive weight, that policy strictly beats every rule on one's own reading. Read beside 权 as deferring.
  - `InquiryReadingFit.inquiry_reply_iff`: one inquiry that keeps its first reading and observes its step allows a good reply from every designated start exactly where it is enabled there and each pair of readings has one act good throughout its reachable successors (choice for the converse).
  - `InquiryReadingFit.common_to_rule_iff_choice`: turning every common response into a rule is equivalent to choice from readings into acts. Constructively, responding rightly in each case is not yet having a rule.
- **Still open.** Choosing among inquiries, and the cost of waiting.

## The thread through the three (a reading, mine)

In each theme, what closes is something fixed held against what moves: a middle held once (执一), an estimate that keeps everything, levels that must carry an opening. What keeps open is turnover: of parts (ending), of readings (letting go), of the reading itself (weighing). Pieces of this thread are joined by proof:
- the census law joins ceasing to opening (`renewal_of_held_opening`);
- the firewall law joins a full census to what present readers cannot tell apart (`read_alike_of_full_after`);
- accepting correction calls the law of a model-chosen course that never tests itself (`HeldForReading.SignLoop.rests_unread` → `ReadingLoop.Loop.rests_of_unrefuted`).

The thread as a whole is my arrangement, not a theorem.

## Beside the laws: what the traditions said

Each saying is kept with its language and system. Row DT's own sayings are in [sayings.jsonl](sayings.jsonl): eight stored texts quoted verbatim with their hashes, and one cited. Their relations to these laws are in [links.jsonl](links.jsonl). It also links 40 of row WT's sayings by their ids; those are kept in `../whole-traditions-2026-11-29/sayings/`.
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

The Lean is kept as `.lean.txt` in this folder's `lean/` copy of the row's overlays and fits; the overlays themselves are git-ignored under `tmp/deeper-themes-2026-11-29/`. Each lane's report, the readers' notes and the scratch-build receipts stand beside it. Every module was built with the core's scratch builder: `unclean: []`, every axiom report empty.

A landing, through the integrator's queue, owes:
- the new modules in the core;
- the fits that edit existing modules. These touch `KeepingWidening`, `Novelty`, `Retaining`, `Feedback` and `HandoffOptionEntry`, plus one of the two proofs of `late_reading_margin_iff`. Folding `unbounded_of_distinct_configs` leaves its lateness premise unused, so that premise must be dropped or the old proof kept;
- the proof-uses run;
- records;
- homes in chapters 01, 04, 07 and 08;
- the Chinese edition.
