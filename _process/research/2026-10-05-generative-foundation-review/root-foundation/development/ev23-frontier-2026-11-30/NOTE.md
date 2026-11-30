# EV23: certified drains or renewal, exactness for every number of members, capacity, connectedness

*30 November 2026, row EV23 on [the board](../../../../../board/rows/EV23.md), at Ren's word "Yes, please claim them. Keep pushing frontier." ([his words](../../../../../../sources/15-codex-theory-conversations/2026-11-30-claim-them-keep-pushing.md)). AI-written. Stacked on EV22 ([its note](../ev22-finish-2026-11-30/NOTE.md)).*

## The four items and what each became

- **(A) Certified drains or renewal** (`WhatLasts.drawn_down_or_renewed`, `DrawGate.DrainedBy.drawn_down`). Where members consume, a condition given nothing while it is taken from is drawn down: taken from more than it is given to at each step. So at every window size, some member's condition is drawn down across a window, or loops in time close. A certified drain is drawn down on its gated steps before its deadline, since the drawers' draw alone exceeds all giving by `loss > 0`. So every certified drain that meets its gate through a window falls on the first side. Not shown: that a drawn-down window is certified by some kind and gate. That is the converse, and EV18's certificate also asks something of every positive giver at every step, which no window decides.
- **(B) Exactness for every number of members** (`WhatLasts.rotation_without_loop_in_time`, namespace `Rotation`). `n` formations stand round a circle, each refilling the next with `cap + 1` once a round, until `n - 1` refills are done. They meet every premise of `loop_in_time_within_capacity` on `n · (cap + 1) - 1` steps, one fewer than it asks, and no loop in time exists at any steps. A chain of feeding before moves one place round the circle per refill and cannot come round with fewer than `n` refills (`Rotation.chain`). The core's `mod` and `div` lemmas carry `propext` (one carries `Classical.choice`), so the proof keeps its own clock: the phase and refill count by recursion (`Rotation.clock`), and positions round the circle are told as "unwrapped once at most". At `n = 2` the rotation is the exchange-once pair at `stock = cap` (argued).
- **(C) How a loop keeps the capacity it lives within** (`WhatLasts.loop_without_capacity`, `levels_kept_of_no_gain`, `loop_in_time_within_of_no_gain`). EV22 separated the loop law from amounts: being fed within every window is enough (`predecessorsWithin_of_fed`). A capacity forces the loop: under one, a consuming member must be fed within every `cap + 1` steps (`fed_within_window`). A loop does not keep a capacity: two formations, each giving two units to the other's condition and taking one of its own, close a loop in time from every step while their conditions rise past every bound. What keeps a capacity is no net gain: a balanced condition given no more than is taken from it never rises above its start, so a composition with no net gain closes loops within `length · (S + 1)` steps, `S` its starting stock. The exchange-once pair escapes only because its gift exceeds what it takes. Left: a capacity the composition's own giving builds, one that rises.
- **(D) Connectedness** (`WhatLasts.shared_need_common_feeder`, `GivenFromWithin.common_feeder`, `two_pairs_last_apart`). This answers row WAY2's finding. Being reached from loops does not join a composition into one: two pairs meet every premise of the capacity form at capacity one, from every start and at every length, yet their feeding closures are disjoint and no formation feeds a member of each. Members all requiring one condition through a balanced stretch of positive uptake across which it falls by less than the stretch's length have a common feeder, in each member's feeding closure. `GivenFromWithin.fedFrom` is now a call of the common-feeder law. A common feeder is not mutual feeding (`Flow.feeding_whole_of_common` covers all giving at one step). Whether chains of shared conditions join a whole list is not shown.

## The independent read and what changed

A Fable read found the Lean sound and listed 19 points. The substantive ones led to new Lean:
- The two-pairs witness now states disjoint feeding closures and no common feeder.
- The common-feeder law is `GivenFromWithin.common_feeder`, with `fedFrom` and `shared_need_common_feeder` as its calls.
- The capacity reading became two theorems: `loop_without_capacity`, and `levels_kept_of_no_gain` with `loop_in_time_within_of_no_gain`.
- Three duplicate helpers were cut, in favour of `PacedStock.upto_lt`, `PacedStock.upto_distinct` and `Undecided.upto_length`.

The rest corrected the telling: `drawn_down_or_renewed` is labelled the weaker form; certified drains witness the first side only where their condition is a member's and the window lies in the stretch; the rotation holds at positive `n`, with exactly `n - 1` refills, all at the same steps; and the window form's `length · w` is exact at every `w ≥ 1` (argued).

## Checks

- Scratch build of `Becoming.WhatLasts`: 104 theorems, empty axiom list, no warnings.
- The environment audit admits only the earlier structure `injEq` lemmas.
- `research.py check`: see the commit.
- The full suite and gate are left to the train.

## Coordination

The board moved to files under `_process/board/` (row NS, stage 1). This row's claim (`rows/EV23.md`) and its sources filing were committed to main while row AM held the head. The integrator was told. No further commits to main are made until AM lands; the row's `order` value, which collides with EV21's, is corrected after that.

## Left

- Whether a drawn-down window is certified by some kind and gate.
- Whether `wholes · w` is attained above the members' scale.
- Whether chains of shared conditions join a whole list.
- Mutual feeding where only some members give to the shared condition.
- A capacity the composition's own giving builds.
