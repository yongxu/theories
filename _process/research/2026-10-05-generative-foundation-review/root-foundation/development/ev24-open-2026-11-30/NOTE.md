# EV24: certifying a drawn-down window, a rising capacity, the wholes' bound exact, chains of shared conditions

*30 November 2026, row EV24 on [the board](../../../../../BECOMING-WORKBOARD.md), at Ren's word "Yeah, let's figure out all that's still open." ([his words](../../../../../../sources/15-codex-theory-conversations/2026-11-30-figure-out-all-still-open.md)). AI-written. Stacked on EV23 ([its note](../ev23-frontier-2026-11-30/NOTE.md)).*

## The four items and what each became

- **(A) A drawn-down window, certified** (`WhatLasts.DrawGate.drainedBy_of_drawn_down`, `DrawGate.not_drainedBy_of_ungated`, `renewed_without_gating`, namespace `Renewer`; `SelectionHorizon.drawDeadline_le_iff`, `SelectionHorizon.memberDraw_all`; record `a-composition-runs-down-or-renews-in-time`).
  - Suppose every present giver to a condition, at every step, requires it at a need of at least a gate. Take a window on whose met steps a kind's draw exceeds all giving by `loss > 0`, long enough that such losses would take the level below the gate (`level < gate + w · loss` at its start). Then the gate is a certified drain by that kind at that loss.
  - The theorem is the certificate's constructor, with the deadline replaced by any such window. Its one new step is `drawDeadline_le_iff`, which joins `deadline_budget` with its converse beside the deadline's definition.
  - At the kind of every formation the draw is what is taken, so at loss one the premise is that the window is drawn down. That is a converse of `DrawGate.DrainedBy.drawn_down`; at another kind or loss the premise is stronger.
  - A giving by a present formation that does not require the condition at the gate at that step blocks every certificate.
  - The gating is what makes a drawn-down window a one-way loss. In the renewer witness a drawer that requires a condition takes one unit at even steps, and a renewer that does not require it gives one at odd steps. The flow balances, only active formations give, and activity needs support, so every premise of `DrawGate.DrainedBy.below` but the certificate holds. The first step is a window meeting every premise of the certificate but the gating. Yet the condition is back at the gate at every even step.
  - Read: where every giver needs a condition in order to give, a drawn-down window is a loss that does not come back; where something that does not need it renews it, it can.
- **(B) A capacity the group builds** (`WhatLasts.giver_within`, `given_from_within_at`; record `what-lasts-closes-loops-in-time`).
  - In a list closed under feeding, every present giver to a condition a member requires is a member feeding it. `givenFromWithin_of_stock_lt` and `predecessorsWithin_of_fed` now call this.
  - So at a step where a balanced condition a member requires loses less than is taken from it, as wherever it rises, something is given to it, all by members. Under balance that premise is exactly that something is given.
  - A rising capacity enters the bound as the largest level reached on the stretch, or on any sub-stretch as its own largest. These are instances of `loop_in_time_within_capacity`; that a largest level exists is argued. Where levels only rise, the window premise holds at `w = 1` (argued).
  - Not shown: whether the premises of lasting yield a bound on levels, so that a capacity or window need not be assumed (EV23's question, still open); the form at every late step with a growing window.
- **(C) The wholes' bound exact above the members' scale** (`WhatLasts.rotation_wholes_without_loop_in_time`; namespace `Rotation`: `phase`, `refills`, `clock`, `phase_succ`, `Step`, `chain`, `no_return`, `link`, `premises`, `phase_prev`, `whole_link`; record `wholes-close-loops-in-time-at-their-own-scale`).
  - EV23's rotation now runs on the core's Euclidean clock (`UnifiedDrawdown.cyclePair`, `cycleRem`). `phase` and `refills` are its remainder and quotient, so EV23's own recursion and the duplicate clock lemmas are gone.
  - The number of refills `E` is separate from the circle's size. The chain law is stated once, for any relation whose links are steps round a circle of `k`, and with `E ≤ k` no chain returns. Members' feeding before is such a relation (`link`), which gives EV23's theorem at `E = n`.
  - Wholes, for any grouping that turns with the circle, feed one another only by such steps (`whole_link`). Grouping by place modulo `k` (`cycleRem k`) turns with a circle of `m · k` (`phase_prev`).
  - So at every number `k ≥ 1` of wholes and every common size `m ≥ 1`, `m · k` formations refilling `k - 1` times meet every premise of `whole_loop_in_time_within` under a capacity but its length, one step short, with no loop of wholes. That each whole holds `m` members is argued from the clock. The members' own bound is `m` times as long, by the two statements.
  - Not shown: wholes of unequal sizes. `whole_link`'s turning forces the number of wholes to divide the members' (argued), so they need a new flow: several formations at one place.
- **(D) Chains of shared conditions; mutual feeding where only some give** (`WhatLasts.feeds_of_gives`, `shared_need_common_feeder`, `Joined`, `SharesGiven`, `SharesGiven.common_feeder`, `shared_given_join`, `SharesNeed`, `SharesNeed.given`, `shared_needs_join`, `givers_feed_each_other`, `SharesGiving`, `sharers_giving_join_forward`, `steward_not_fed_back`; record `loops-do-not-join-a-composition`).
  - The common feeder of a shared need gives to it at a step of the stretch (now in `shared_need_common_feeder`'s conclusion). So members all requiring one condition, none giving to a condition it requires, cannot meet those premises (with `list_stock_bound`, argued).
  - Each link of members sharing a condition given from within has a member feeding both its ends. So the two ends of every chain of links are joined by a chain of members, each feeding or fed by the next, passing through the givers. In a list closed under feeding a shared need is such a link, so chains of shared needs join the members read either way.
  - Read forward they need not: a steward giving to a condition it shares with one other formation feeds it and is not fed by it.
  - Sufficient for forward: where the two members of every link both give to their shared condition, the chain lies within the feeding closure both ways.
  - Not shown: any weaker sufficient premise, or a necessary one.

## The independent reads and what changed

Two Fable reads, each finding no unsound Lean.

The first listed 21 points. Its Lean changes were:
- a certificate at any kind and loss;
- `not_drainedBy_of_ungated`;
- groupings of equal size in place of pairs;
- `SharesNeed`;
- the one-step law for (B).

The second listed 26 points. Its Lean changes were:
- the rotation rebased on the core's Euclidean clock (EV23's `phase`/`refills` recursion and EV24's `phase_add`, `phase_round`, `phase_eq` retired);
- `drawDeadline_le_iff` and `memberDraw_all` moved beside their definitions in `SelectionHorizon`;
- `not_drainedBy_of_ungated` stated with the gate (`¬ RequiredAt`);
- the exchange-once witness replaced by `renewed_without_gating`, where only the gating fails;
- `giver_within` stated once, with three callers;
- `shared_need_renewed_by_a_sharer` folded into `shared_need_common_feeder`;
- `SharesGiven.common_feeder` as the one-link form;
- `sharers_giving_join_forward`;
- the steward's uptake made a conjunct.

The tellings were brought to the Lean:
- "for every grouping of equal size" became "at every number of wholes and every common size, a rotation grouped by place modulo `k`";
- "converse" was limited to the kind of every formation and loss one;
- "present … at that step" was restored;
- "lasting group" became "closed list";
- the dropped premises of the wholes record's statement were restored;
- the chain sentence now says the joined chain passes through the givers;
- EV23's question of a bound on levels from lasting's premises was put back on the Left and Open lists.

## Checks

- Scratch builds of `Becoming.SelectionHorizon` and `Becoming.WhatLasts` (126 theorems): empty axiom lists, no warnings, after the merge of main (`d1e7d1ab7e`) as well.
- The environment audit of seven modules (with `SelectionHorizon`) admits only the earlier structure `injEq` lemmas on `propext`.
- `research.py check`: no errors in this row's records beyond the receipt bindings left to the train; source drift re-pointed.
- The full suite and gate are left to the train.

## Left

- Whether the premises of lasting yield a bound on levels, so that a capacity or window need not be assumed.
- The form at every late step for a capacity that rises.
- The wholes' bound for wholes of unequal sizes (a new flow with several formations at one place).
- A premise weaker than all linked members giving that makes a closed list one read forward, or a necessary one.
