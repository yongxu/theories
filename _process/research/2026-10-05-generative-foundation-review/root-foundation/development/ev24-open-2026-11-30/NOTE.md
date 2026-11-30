# EV24: certifying a drawn-down window, a rising capacity, the wholes' bound exact, chains of shared conditions

*30 November 2026, row EV24 on [the board](../../../../../board/rows/EV24.md), at Ren's word "Yeah, let's figure out all that's still open." ([his words](../../../../../../sources/15-codex-theory-conversations/2026-11-30-figure-out-all-still-open.md)). AI-written. Stacked on EV23 ([its note](../ev23-frontier-2026-11-30/NOTE.md)).*

## The four items and what each became

- **(A) A drawn-down window, certified** (`WhatLasts.DrawGate.drainedBy_of_drawn_down`, `drawDeadline_le`, `memberDraw_all`, `DrawGate.not_drainedBy_of_ungated`, `drawn_down_uncertified`; record `a-composition-runs-down-or-renews-in-time`). EV23 proved one direction: a certified drain is drawn down on its gated steps. The converse holds at any kind and loss. Suppose every present giver to a condition, at every step, requires it at a need of at least a gate. Take a window on whose met steps a kind's draw exceeds all giving by `loss > 0`, long enough that such losses would take the level below the gate (`level < gate + w · loss` at its start). Then the gate is a certified drain by that kind at that loss. At the kind of every formation the draw is what is taken, so at loss one the premise is that the window is drawn down. Given such a window, a certificate is the gating and the draw-down and nothing more, so the content is the gating. A giving, at any step, by a present formation that does not require the condition blocks every certificate. In the exchange-once pair each condition starts at `stock` and is drawn down for its first `stock` steps. It is then renewed by the other formation, which does not require it, back to `gift - 1`. For positive `stock` that window meets every premise but the gating, and no certificate exists. Read: where every giver needs a condition in order to give (gated, active and supported, on a balanced flow), a long-enough drawn-down window is a one-way loss (`DrawGate.DrainedBy.below`); where something that does not need it can renew it, the level can come back.
- **(B) A capacity the group builds** (`WhatLasts.given_from_within_at`; record `what-lasts-closes-loops-in-time`). Each rise is given from within. In a list closed under feeding, take a step where a balanced condition a member requires loses less than is taken from it, as wherever it rises. A member present there gives to it, and so feeds that member. A rising capacity enters the bound as the largest level reached on the stretch, or on any sub-stretch as its own largest; these are instances of `loop_in_time_within_capacity`, and that a largest level exists is argued. Where levels only rise, the window premise holds at `w = 1`. That a rising capacity is what the members build is a reading. Not shown: the form at every late step, with a window that grows as the capacity rises, which would need a time-varying window in `FiniteCycles.PredecessorsWithin`.
- **(C) The wholes' bound exact above the members' scale** (`WhatLasts.rotation_wholes_without_loop_in_time`; namespace `Rotation`: `Step`, `chain`, `no_return`, `link`, `premises`, `phase_add`, `phase_round`, `phase_eq`, `phase_prev`, `whole_link`; record `wholes-close-loops-in-time-at-their-own-scale`). EV23's rotation was generalized: the number of refills `E` is separate from the circle's size. The chain law is stated once, for any relation whose links are steps round a circle of `k` (`Rotation.Step`). With `E ≤ k` no chain returns (`no_return`). Members' feeding before is such a relation (`link`), which gives EV23's theorem at `E = n`. For the wholes, take `m · k` formations round a circle, refilling `k - 1` times, grouped by place modulo `k` into `k` wholes of `m` members each. The phase of EV23's clock is that place (`phase_eq`), so no `mod` lemma is needed. They meet every premise of `whole_loop_in_time_within` under a capacity but its length, one step short, on `k · (cap + 1) - 1` steps. For any grouping that turns with the circle (`whole_link`), wholes feed one another only by steps round their own circle of `k`. The grouping by place modulo `k` turns with it (`phase_prev`), so no loop of wholes exists. The members' own bound is `m` times as long, by the two statements. Not shown: wholes of unequal sizes. The local `lt_of_mul_lt_mul` was cut in favour of `Naturals.lt_of_mul_lt_mul_right`.
- **(D) Chains of shared conditions; mutual feeding where only some give** (`WhatLasts.feeds_of_gives`, `Joined`, `SharesGiven`, `shared_given_join`, `SharesNeed`, `SharesNeed.given`, `shared_needs_join`, `shared_need_renewed_by_a_sharer`, `givers_feed_each_other`, `steward_not_fed_back`; record `loops-do-not-join-a-composition`). A giver feeds every formation requiring its condition throughout the stretch (`feeds_of_gives`), and `GivenFromWithin.common_feeder` is now its call. A lasting shared need is renewed by one who requires it. So members all requiring one condition, none giving to a condition it requires, cannot meet the common-feeder premises. Two givers to a condition both require feed each other. Chains of conditions, each shared by the two members it links and given from within, are chains of feeding read either way, through members (`shared_given_join`, by the grammar's closure `«所闭»`). In a list closed under feeding a shared need is such a link (`SharesNeed.given`), so chains of shared needs join a lasting group read either way (`shared_needs_join`, through `«所闭之单调»`). Read forward, the group need not be one. A steward giving to a condition it shares with one other formation feeds that formation, which neither feeds it nor lies in its feeding closure; the steward's list meets the common-feeder premises at every positive stretch. Not shown: which premises make a lasting group one read forward.

## The independent reads and what changed

The first Fable read found no unsound Lean and listed 21 points. The Lean that changed:
- Equal-size groupings replaced the pairs: `half`, `half_spec` and `half_prev` are retired for the clock's phase, and `whole_link` is stated for any grouping that turns with the circle. `Rotation.Step` now bounds the end place, and the local `cancel_right` is gone.
- The certificate now holds at any kind and loss, through `drawDeadline_le`. `DrawGate.not_drainedBy_of_ungated` says once that an ungated giving blocks every certificate, and the witness is its call. The witness now states that the level returns, to `gift - 1` from `stock`.
- `SharesNeed` and `SharesNeed.given` replaced an arbitrary relation in `shared_needs_join`.
- Two laws were added: `shared_need_renewed_by_a_sharer`, and `given_from_within_at` for item (B).

The tellings were brought to the Lean:
- "settled" became "took up";
- "the members, twice as many, would allow twice the stretch" became the members' bound, by the two statements;
- "the capacity form" became `whole_loop_in_time_within` under a capacity;
- "read forward they need not" replaced "not read forward";
- the rising-capacity sentence lost its "only" and "the members' own giving builds";
- the one-way-loss sentence became a marked reading with its premises;
- "every giver" became "every present giver".

## Checks

- Scratch build of `Becoming.WhatLasts`: 128 theorems, empty axiom list, no warnings.
- The environment audit of the six modules admits only the earlier structure `injEq` lemmas on `propext`.
- `research.py check`: no errors in this row's records beyond the receipt bindings left to the train; source drift re-pointed.
- The full suite and gate are left to the train.

## Left

- The form at every late step for a capacity that rises.
- The wholes' bound for wholes of unequal sizes.
- Which premises make a lasting group one read forward.
