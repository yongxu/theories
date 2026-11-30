# EV25: renew or store, a rising capacity at every step, wholes of any sizes, joining read forward

*30 November 2026, row EV25 on [the board](../../../../../BECOMING-WORKBOARD.md), at Ren's word "Yes, take them up and finish elegantly." ([his words](../../../../../../sources/15-codex-theory-conversations/2026-11-30-take-them-up-finish-elegantly.md)). AI-written. Stacked on EV24 ([its note](../ev24-open-2026-11-30/NOTE.md)).*

## The four items and what each became

- **(A) Does lasting bound the levels?** (`WhatLasts.renew_or_store`; record `what-lasts-closes-loops-in-time`.)
  - No: `loop_without_capacity` closes loops while its stores rise past every bound.
  - But lasting trades renewal against storage. Take a list closed under feeding whose members each consume a required, balanced condition at every step of a stretch, and take any level `M`. Either some consumed condition stands above `M` in the `length · (M + 1)` steps before `t`, or every member at step `t` is reached from a loop in time begun within those steps.
  - No capacity is assumed. Where nothing rises above `M` in the window, `M` is a capacity there, and the loop law applies to the window alone. Which side holds is decided over the finitely many members and steps.
  - Taken at the first window's end: within every `length · (M + 1)` steps a loop in time closes or a store rises above `M`. So a composition that lasts `N` steps without a loop in time has stored more than `M` somewhere, for every `M` with `length · (M + 1) ≤ N`.
  - Read beside `drawn_down_or_renewed`: what lasts renews through loops in time, or stores.
- **(B) A rising capacity at every late step** (`WhatLasts.loops_in_time_under_rising_capacity`).
  - Under a capacity `cap` that rises with time, the window at each step is set by the capacity at that step. Every member at every step `t` with `length · (cap t + 1)` steps behind it is reached from a loop begun within them.
  - It is `renew_or_store` at `M = cap t`, whose storing side cannot hold. No time-varying window in `FiniteCycles.PredecessorsWithin` was needed, because every premise is local to the window.
- **(C) The wholes' bound for wholes of any sizes** (`WhatLasts.rotation_wholes_without_loop_in_time`; namespace `Rotation`: `flow`, `link`, `premises`, `whole_link`; record `wholes-close-loops-in-time-at-their-own-scale`).
  - The rotation now carries a grouping `q` onto a circle of `k` wholes and a head in each whole. Each formation takes from its own condition; each head refills every formation of the next whole.
  - For every grouping onto nonempty wholes, whatever their sizes, the formations meet every premise of `whole_loop_in_time_within` under a capacity but its length, one step short, with no loop of wholes. Wholes feed one another only by steps round their circle, since the whole of the head of the whole before is that whole (`whole_link`).
  - The members' exactness, `rotation_without_loop_in_time`, is now its case: `q` and `head` the identity, a member loop being a loop of its wholes (`LoopInTime.whole`).
  - EV24's equal-size theorem, `Rotation.phase_prev` and the turning premise of `whole_link` are retired; equal sizes are the case of grouping by place modulo `k`.
- **(D) Joining read forward** (`WhatLasts.last_from_other`, `reached_feeds_another`, `chained_needs_not_one_forward`, namespace `GiverChain`; record `loops-do-not-join-a-composition`).
  - Read forward, every member within every other's feeding closure, joining is now bracketed.
  - Sufficient, from EV24: the two members of every link both give to their shared condition (`sharers_giving_join_forward`).
  - Necessary, for two members or more: every member feeds another member, the last link of the chain that reaches it. Nobody in a group one piece read forward only takes.
  - The necessary condition is not sufficient. In three formations, `a` and `b` share a condition that `a` renews, and `b` and `c` share one both renew. The list is closed, balances and is chained by shared needs, and every member feeds another. Yet `a` is fed only by itself.
  - That witness also shows a common feeder need not be fed back, so EV24's steward is retired.
  - Between the two conditions lies reachability along feeding itself. No condition on the links alone is shown to decide it.

## Checks

- Scratch build of `Becoming.WhatLasts` (131 theorems): empty axiom list, no warnings.
- The environment audit of seven modules admits only the earlier structure `injEq` lemmas on `propext`.
- `research.py check`: no errors in this row's records beyond the receipt bindings left to the train; source drift re-pointed.
- The full suite and gate are left to the train.

## Left

- Whether a stretch longer than the loop bound has its loops sooner.
- Which further laws of the members pass to a whole's own flow, under which readings of a whole's need.
- A condition on the links of shared needs alone that decides whether a closed list is one read forward, if there is one.
