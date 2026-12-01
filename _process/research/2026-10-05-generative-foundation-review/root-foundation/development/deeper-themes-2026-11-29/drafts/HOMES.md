# Row DT chapter homes

Install the ten insertions in the order below, then apply the nine sentence replacements. Four further record revisions use the existing homes listed after the insertions. Locations were written on the payload at `36cf73fab` and were checked present after main `38c407730` was merged into it. Each fenced block gives the exact Markdown.

**zh owed** — every English sentence in the ten insertions and nine replacement passages.

## 1. where-two-classmates-split

File and existing locator — `theories/becoming/chapters/01-ROOT.md#constancy-and-core`.

Destination — `#r-where-two-classmates-split` (new anchor).

Position — Immediately before the existing `#fire-and-fuel` anchor, after the paragraph beginning “On the models the core is the familiar invariant.”

```markdown
<a id="r-where-two-classmates-split"></a>
**Theorem** (two determined laws and their readings). *Where two classmates split.* At a given stage, two configurations share a kind when all their future readings agree. Suppose the later kinds refine the earlier ones, earlier membership is settled along the joint new orbit, and a disagreement of future readings can be witnessed at a finite step. Then two earlier classmates split exactly when a pair on that orbit still shares an earlier kind and either reads differently now or steps into different earlier kinds. Such a break implies a split under refinement alone (`Law.split_iff_read_or_step_on_orbit`). With earlier membership settled and new readings decidably comparable there, finding such a place uniformly from refuted agreement is equivalent to Markov’s principle for binary streams (`LocatingKindChange.locating_splits_iff_markov`). On numbered configurations with decidable future equivalence and refining stages, naming each class by its least member gives a range that keeps widening exactly when some classmates of each stage split at a later stage (`Law.firstOfKind_opening`) ([record](../results/records/where-two-classmates-split.md)).
```

## 2. what-does-not-end-holds-room

File and existing locator — `theories/becoming/chapters/01-ROOT.md#counting`.

Destination — `#r-what-does-not-end-holds-room` (new anchor).

Position — Append the table row immediately after the existing `#r-counting-standing-and-dependence` row, with no intervening blank line.

```markdown
| <a id="r-what-does-not-end-holds-room"></a>[What does not end holds room](../results/records/what-does-not-end-holds-room.md) | In an exact census bounded by *B* at specified times, *k* distinct formations active throughout those times leave room for at most *B* − *k* active outsiders there. At *k* = *B*, nothing arises across a step with both ends among those times (`Web.Census.room_after_lasting`). In a balanced common-start withholding comparison where present formations give or take only when active, and take only from conditions they draw on, suppose the lasting list fills the census from *T* up to but excluding *D* and is disjoint from the withheld part. If no route from a withheld member active before *T* reaches the reader by *D*, every readout through its coupled history through *D* agrees with and without the part (`Web.Census.read_alike_of_full_after`). |
```

## 3. feedback-and-reach

File and existing locator — `theories/becoming/chapters/03-KNOWING.md#r-feedback-and-reach`.

Destination — `#r-feedback-and-reach` (existing home).

Position — Immediately before the paragraph beginning “Where a level couples”.

```markdown
**Theorem** (balance on one condition). With a part’s exchanges withheld from the same initial levels, a condition has the same level with and without the part at step *t* if, at every earlier step, balance holds on that condition and each present member of the part takes from it exactly as much as it gives there (`Flow.level_eq_of_even_members`).
```

## 4. the-cost-of-acting-on-old-readings

File and existing locator — `theories/becoming/chapters/03-KNOWING.md#r-learning-through-a-map-is-tracking-in-the-limit`.

Destination — `#r-the-cost-of-acting-on-old-readings` (new anchor).

Position — Immediately before the existing `#r-learning-by-refutation` anchor, in the order given here.

```markdown
<a id="r-the-cost-of-acting-on-old-readings"></a>
**Theorem** (natural levels, noiseless dated readings). *The cost of acting on old readings.* A course moves at most *d* per step. From a list whose newest reading is *a* steps old, returning that reading keeps error within *d·a*. Every nonnegative rational-valued rule on the list errs by at least this much on some course. A mean with natural weights of positive total has worst error *d* times the weighted mean age, attained on a ramp. Some rule choosing its act once from the initial level keeps the prescribed natural-number margin at every time on every such course exactly when *d* = 0. On one alternating course the fixed act one stays within one forever (`ReadingAge.newest_and_weighted_margins`, `TimedReadingFit.initial_reading_margin_iff`, `TimedReadingFit.changing_with_fixed_margin`). [Record](../results/records/the-cost-of-acting-on-old-readings.md).
```

## 5. how-much-of-a-fresh-reading-keeps-a-margin

File and existing locator — `theories/becoming/chapters/03-KNOWING.md#r-learning-through-a-map-is-tracking-in-the-limit`.

Destination — `#r-how-much-of-a-fresh-reading-keeps-a-margin` (new anchor).

Position — Immediately before the existing `#r-learning-by-refutation` anchor, in the order given here.

```markdown
<a id="r-how-much-of-a-fresh-reading-keeps-a-margin"></a>
**Theorem** (natural levels, exact mixing after the move). *How much of a fresh reading keeps a margin.* Retaining *r* shares of an estimate and adding *f* shares of the new level, with positive total weight, keeps every error within *M* from every start within *M* across moves of at most *d* exactly when *r·d* ≤ *f·M*. With *p* retained shares and one fresh share, an initial error at most *pd* + *C* is within *pd* + *C*(*p*/(*p*+1))ⁿ after *n* such moves. Starting at estimate zero on a ramp from *pd* + *C* attains the bound at every step (`FixedShareReading.mix_keeps_margin_iff`, `FixedShareReading.fixed_share_settles`, `FixedShareReading.fixed_share_ramp_attains`). [Record](../results/records/how-much-of-a-fresh-reading-keeps-a-margin.md).
```

## 6. when-an-older-reading-helps

File and existing locator — `theories/becoming/chapters/03-KNOWING.md#r-learning-through-a-map-is-tracking-in-the-limit`.

Destination — `#r-when-an-older-reading-helps` (new anchor).

Position — Immediately before the existing `#r-learning-by-refutation` anchor, in the order given here.

```markdown
<a id="r-when-an-older-reading-helps"></a>
**Theorem** (natural-valued course, independent fair noise ±*e* at each reading). *When an older reading helps.* For *w* ≥ 1 consecutive readings of a course rising by *d* per step, the equal-weight mean estimates the last level with mean squared error [*d*(*w*−1)/2]² + *e*²/*w*. The ramp attains the worst case among courses moving at most *d* per step inside the window. Some equal window beats the newest on the ramp exactly when *d*² < 2*e*², and then two readings suffice. At *d* = 2 and *e* = 1 the newest is best among equal windows, yet weights [5, 1] on the newest and its predecessor reduce the error from 1 to 5/6 (`ReadingWindow.sharp_window_bound`, `ReadingWindow.improves_newest_iff`, `ReadingWindow.previous_reading_helps_iff`). [Record](../results/records/when-an-older-reading-helps.md).
```

## 7. when-to-inquire-and-when-to-respond

File and existing locator — `theories/becoming/chapters/03-KNOWING.md#r-when-to-inquire-and-when-to-respond`.

Destination — `#r-when-to-inquire-and-when-to-respond` (existing home).

Position — Immediately before the existing `#r-finite-continuation-plans` anchor.

```markdown
**Theorem** (one supplied inquiry, choice from pairs of readings into acts). Keep the first reading and observe the inquiry step. Call a reply rule successful when the inquiry is enabled at every designated start and its reply is good at every successor reached from each. Such a rule exists exactly when the inquiry is enabled at every designated start and every reading pair admits an act good at all successors reached with that pair (`InquiryReadingFit.inquiry_reply_iff`). For [holding an act](#r-what-holding-for-a-reading-is-worth), take natural weights and values and a policy that chooses a best open act at every listed candidate. If the reader’s cells do not all admit an open act tying that policy at every positive-weight listed candidate in the cell, the supplied policy’s weighted total strictly exceeds every open cell rule’s total. This direction needs no choice. Choice from cells into acts gives the converse (`HoldingReadingFit.held_reading_gains_of_not_all_cells_match`, `HoldingReadingFit.held_reading_gains_iff`). Even an empty cell requires an open act. See [the choice a general rule requires](#r-a-response-common-over-a-reading) and [the cost of acting on a dated reading](#r-the-cost-of-acting-on-old-readings).
```

## 8. renewal-from-an-opening

File and existing locator — `theories/becoming/chapters/04-LIFE.md#r-generation-is-replenishment`.

Destination — `#r-renewal-from-an-opening` (new anchor).

Position — Immediately before the existing `#living-on-and-descent` anchor, after the paragraph beginning “The map has the neighbouring theorems on arising”.

```markdown
<a id="r-renewal-from-an-opening"></a>
**Theorem** (a course of kinds, and a process with a part held). *Renewal from an opening.* Suppose activity and kind equality are decidable, and each step has finite covers of the active formations and of the possible kinds. Each possible kind occurs in an active formation somewhere on the course, and each arising formation’s kind is possible at some step. Then the possible keeps widening exactly when it loses no admission and formations of kinds outside every given finite list arise arbitrarily late (`Reaching.keepsWidening_iff_kindsAriseOutside`). On a run whose held possible keeps widening, the arising kind can be chosen absent from the held possible at the cutoff and possible at a later state unreachable from it with the part held. If the exact census, each formation counted once, returns within one bound arbitrarily late, ceasing recurs (`Run.renewal_of_held_opening`). Dropping realization allows two formations to alternate forever while the held possible grows beyond both their names. Dropping the census bound allows each new formation to stay (`KindProfiles.Alternating.two_formations_miss_possible_kinds`, `OpeningCases.five_cases`). [Record](../results/records/renewal-from-an-opening.md).
```

## 9. comparing-courses-by-keeping-widening

File and existing locator — `theories/becoming/chapters/07-SIGNIFICANCE.md#r-eventual-widening`.

Destination — `#r-comparing-courses-by-keeping-widening` (new anchor).

Position — Immediately before the existing `#r-what-keeping-widening-needs` anchor, after the Reading paragraph.

```markdown
<a id="r-comparing-courses-by-keeping-widening"></a>
**Theorem** (World and sequences). *Comparing courses by keeping widening.* Fix a web and a continuation. Near-definitional: keeping status first, then eventual widening. One strict partial order puts each course that keeps widening from some step above every course that fails to. When failure on either course implies failure on the other, it agrees with eventual widening. On a given family, a strict order can preserve every eventual widening and still give this priority exactly when no course failing to keep widening eventually widens a course that keeps widening (`Web.widensByKeeping_order`, `Web.ranksWideningOnTail_iff`). The saturated course admits strictly more than the rising course at every step, but only the rising course keeps widening by name (`OwnCondition.rising_above_full`). Comparing which fixed classes keep widening also puts the climb above the course admitting every number (`WiderNow.Full.wideningClasses_reverse_range`). Where every sequence is possible, any reading preserved by eventual agreement, with a witness on each side, is neither verifiable nor refutable by a finite record. Keeping widening on a tail is one case. With witnesses of both statuses, a finite paired record can also lead to either strict verdict of any comparison giving continuing widening priority (`Sequences.neither_of_tail`, `Web.widening_comparison_record`). ([record](../results/records/comparing-courses-by-keeping-widening.md))
```

## 10. counted-levels-that-carry-an-opening

File and existing locator — `theories/becoming/chapters/07-SIGNIFICANCE.md#r-what-keeping-widening-needs`.

Destination — `#r-counted-levels-that-carry-an-opening` (new anchor).

Position — Immediately before the existing `#r-comparing-two-courses-on-what-they-admit` anchor, after the Reading paragraph.

```markdown
<a id="r-counted-levels-that-carry-an-opening"></a>
**Theorem** (any carrier, natural-number levels for the stock conclusion). *Counted levels that carry an opening.* Suppose admissions persist on a tail and every snapshot later gains an admission. If equal carrier values bring every later admission back to the earlier step, the tail has arbitrarily many distinct values (`distinct_carrier_values_of_opening`). For the levels of a finite family, its stock then exceeds every bound and rises arbitrarily late. Under the first law, if the list has no repetitions, arbitrarily late the rest gives it net or the family is open (`Flow.from_rest_or_open_of_carrier_values`). A cumulative record can itself carry the opening. Counting it as a level gives the same conclusion for every such family containing it (`Flow.counted_record_of_opening`). Two formations can exchange one unit each way, keep both levels at one, and widen the possible on their uptake record. With that record counted, the closed, balanced swap has a formation giving two for one at every step (`RecordedExchange.opening_on_record`, `RecordedExchange.counted_swap`). [Record](../results/records/counted-levels-that-carry-an-opening.md).
```

## Four revisions at existing homes

These entries are cross-references for the train. The chapter work for these records is covered by the edits below or is already present at the frozen tip.

| Revised record | Existing chapter home | Installation |
|---|---|---|
| `a-response-common-over-a-reading` | `theories/becoming/chapters/03-KNOWING.md#r-a-response-common-over-a-reading` | The choice converse is stated here at the frozen tip. The insertion at the inquiry home (§7 above) already links here. |
| `what-holding-for-a-reading-is-worth` | `theories/becoming/chapters/03-KNOWING.md#r-what-holding-for-a-reading-is-worth` | The ledger corrects the dependency on holding. The holding theorem remains at this anchor, which the inquiry insertion (§7 above) already links. |
| `eventual-widening` | `theories/becoming/chapters/07-SIGNIFICANCE.md#r-eventual-widening` | Apply the two replacements at this anchor. The first links to the comparison in §9 above. |
| `what-keeping-widening-needs` | `theories/becoming/chapters/07-SIGNIFICANCE.md#r-what-keeping-widening-needs` | Apply the replacement at this anchor and the related correction at `08-METHOD.md#known-results`. The counted-carrier theorem has its own home in §10 above. |

## Sentence replacements on the frozen payload

These nine passages are present at `36cf73fab` and after the merge of main `38c407730`. Apply each replacement once at its existing locator.

### 02-MAP.md#open

Current

```markdown
Open are 生成 on the World where 全生成 fails, keeping widening along a continuation other than by name read on the moments, and a law on the widening order beyond the exclusions ([study](../../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/gw-generation-and-widening/NOTE.md)).
```

Replacement

```markdown
Open are 生成 on the World where 全生成 fails, keeping widening along a continuation other than by name read on the moments, and when a course that keeps widening should take priority ([07 §2](07-SIGNIFICANCE.md#r-comparing-courses-by-keeping-widening), [study](../../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/gw-generation-and-widening/NOTE.md)).
```

### 07-SIGNIFICANCE.md#r-eventual-widening

Current

```markdown
Eventual widening is the long-run form of widening, and it does not give the second-order direction of widening: a range whose widening keeps widening, compared with one merely wider now, stays open.
```

Replacement

```markdown
Eventual widening reads late admissions. A [second order](#r-comparing-courses-by-keeping-widening) asks which course keeps widening.
```

### 07-SIGNIFICANCE.md#r-eventual-widening

Current

```markdown
What a course keeps reachable puts a range that keeps widening above one wider now that starts a course only read with a lag, and then not every such pair ([below](#r-what-a-course-keeps-reachable)), and what carries its openings is where the second order would still be read; what one course keeping widening needs, and what carries its openings, now have theorems ([below](#r-what-keeping-widening-needs)), but none compares two courses; along readings of formations the theorem relating 生成 to widening runs one way, renewal along lineage necessary for keeping widening along a reading and not sufficient for what can form by name to grow ([below](#r-what-keeping-widening-needs)), and read on a course's moments, under premises of deciding, keeping widening is generation under the one that loses nothing, so what parts the two is exactly loss ([below](#r-keeping-widening-is-generation-losing-nothing)).
```

Replacement

```markdown
Reachable ranges decide some such pairs when read with a lag ([below](#r-what-a-course-keeps-reachable)). What one opening requires of its carrier is stated [below](#r-counted-levels-that-carry-an-opening). Along readings of formations, renewal along lineage is necessary for keeping widening along a reading and does not ensure growth by name. On a course’s moments, under the stated decision premises, keeping widening is generation under the one that loses nothing ([below](#r-keeping-widening-is-generation-losing-nothing)).
```

### 07-SIGNIFICANCE.md#r-what-keeping-widening-needs

Current

```markdown
Keeping widening is a throughput phenomenon: a finite family whose kept widening goes on is fed from beyond, by the rest or across its boundary, and under upkeep its renewers multiply.
```

Replacement

```markdown
Where a finite family counted without repetition carries the opening, the first law gives arbitrarily late net gifts from the rest or failures of closure. Where the actual levels keep widening by name, upkeep, eventual balance and bounded giving per entry rule out a bound on the number of renewing entries from any step on.
```

### 07-SIGNIFICANCE.md#r-comparing-two-courses-on-what-they-admit

Current

```markdown
Widening with a lag is closer to nothing lost across time than to a range whose widening keeps widening; what a course keeps reachable is read below ([§2](#r-what-a-course-keeps-reachable)), and what carries its openings remains ([study](../../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/ue9-comparing-courses/NOTE.md)).
```

Replacement

```markdown
Widening with a lag compares what is kept across time. [Reachable ranges](#r-what-a-course-keeps-reachable) settle some lagged pairs. The [counted-carrier theorem](#r-counted-levels-that-carry-an-opening) describes what one opening requires of its carrier. How to compare the carriers of two courses remains open ([study](../../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/ue9-comparing-courses/NOTE.md)).
```

### 07-SIGNIFICANCE.md#r-keeping-widening-is-generation-losing-nothing

Current

```markdown
On a finite listing, widening is what every additive weighting that counts each listed thing above zero ranks higher ([§4.4](#order-premise)), and the second order, the comparison of two courses, stays open ([study](../../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/gw-generation-and-widening/NOTE.md)).
```

Replacement

```markdown
On a finite listing, widening is what every additive weighting that counts each listed thing above zero ranks higher ([§4.4](#order-premise)). The [comparison by keeping widening](#r-comparing-courses-by-keeping-widening) leaves open when that priority is warranted ([study](../../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/gw-generation-and-widening/NOTE.md)).
```

### 07-SIGNIFICANCE.md#open

Current

```markdown
What one course keeping widening needs is known ([§2](#r-what-keeping-widening-needs)): gain from beyond a finite family, renewers without bound under upkeep, and, under the World premises with requirements never loosening, no keeping widening along passing of support.
```

Replacement

```markdown
For one course, see [what a counted carrier must receive](#r-counted-levels-that-carry-an-opening) and [when the number of renewing entries is unbounded](#r-what-keeping-widening-needs). Under the World premises with requirements never loosening, no course keeps widening along passing of support.
```

### 07-SIGNIFICANCE.md#open

Current

```markdown
The candidate left is what carries a course's openings.
```

Replacement

```markdown
The [comparison by keeping widening](#r-comparing-courses-by-keeping-widening) identifies where continued opening can take priority while preserving every eventual widening. When to give it that priority, and how to compare what carries the openings, remain open.
```

### 08-METHOD.md#known-results

Current

```markdown
What keeping widening needs ([07 §2](07-SIGNIFICANCE.md#r-what-keeping-widening-needs)) restates open-systems thermodynamics and finite recurrence: a finite family whose kept widening goes on is fed from beyond, and a finite, closed, balanced world has none, as open-ended evolution measures unbounded evolution against an isolated system's recurrence (Bedau and others 2000; Adams and others 2017).
```

Replacement

```markdown
What keeping widening needs ([07 §2](07-SIGNIFICANCE.md#r-what-keeping-widening-needs)) restates open-systems thermodynamics and finite recurrence: a finite family without repetition that carries the opening has, under the first law, net gifts from the rest or an open boundary arbitrarily late, and a finite, closed, balanced world has none, as open-ended evolution measures unbounded evolution against an isolated system's recurrence (Bedau and others 2000; Adams and others 2017).
```

## Already applied at `36cf73fab`

The payload already carries the following changes from `73d347b8a`. They require no edit at installation.

**`03-KNOWING.md#r-a-response-common-over-a-reading`**

Earlier wording

```markdown
(root: any carrier, reading and requirement, the requirement supplied and fixed before the outcome; no premise and no choice; the rule's converse at any type, in a ring module, given choice over the readings and every reading given by some situation).
```

Wording already in the payload

```markdown
(root: any carrier, reading and requirement, the requirement supplied and fixed before the outcome; no premise and no choice; the converse for a rule in `Becoming.Keeping`, given choice over the readings and every reading given by some situation).
```

**`03-KNOWING.md#r-a-response-common-over-a-reading`**

Earlier wording

```markdown
That such choice cannot be dropped is shown for plans ([§9](#r-finite-continuation-plans)), not for this rule.
```

Wording already in the payload

```markdown
For fixed reading and act types in `Type`, obtaining a rule whenever a common response exists, for every surjective reading from a configuration type in `Type` and every requirement, is equivalent to choice between those types (`InquiryReadingFit.common_to_rule_iff_choice` in `Becoming.RuleAndWeighing`). [§9](#r-finite-continuation-plans) gives the corresponding result for plans.
```

**`08-METHOD.md#what-a-response-takes-in`**

Earlier wording

```markdown
| **Choice over the readings** (a rule fixed in advance) | `GuardHorizon.uniform_policy_iff_common` (any type; ring module), given every reading by some situation; choice free for listed readings (`Viability.choiceOver_fin`) | for plans, not yet for this rule (`Viability.plans_iff_choice`); the readings' being given cannot simply be dropped, choice holding (`GuardHorizon.ungiven_reading_not_uniform`, with no situation and no act) | 03 §9; 08 §5 | none found |
```

Wording already in the payload

```markdown
| **Choice over the readings** (a rule fixed in advance) | `GuardHorizon.uniform_policy_iff_common` in `Becoming.Keeping` (any type), given choice and every reading given by some situation. Listed readings admit choice (`Viability.choiceOver_fin`). | Turning every common response into a rule for all requirements and surjective readings in `Type` is equivalent to choice between the fixed reading and act types (`InquiryReadingFit.common_to_rule_iff_choice`). With choice, an ungiven reading can still preclude a rule (`GuardHorizon.ungiven_reading_not_uniform`, with no situation and no act). | 03 §9; 08 §5 | none found |
```

**`08-METHOD.md#known-results`**

Earlier wording

```markdown
A revision of a reading that opens a correction ([03 §8](03-KNOWING.md#r-a-revision-that-opens-a-correction)) composes GuardHorizon's choice from readings with Revising's stock and link along a trace of one process, the acceptability fixed
```

Wording already in the payload

```markdown
A revision of a reading that opens a correction ([03 §8](03-KNOWING.md#r-a-revision-that-opens-a-correction)) composes the choice theorem in `Becoming.Keeping` with Revising's stock and link along a trace of one process, the acceptability fixed
```
