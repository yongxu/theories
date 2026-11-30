# EV25: renew or store, a rising capacity at every step, wholes of any sizes, joining read forward

*30 November 2026, row EV25 on [the board](../../../../../BECOMING-WORKBOARD.md), at Ren's word "Yes, take them up and finish elegantly." ([his words](../../../../../../sources/15-codex-theory-conversations/2026-11-30-take-them-up-finish-elegantly.md)). AI-written. Stacked on EV24 ([its note](../ev24-open-2026-11-30/NOTE.md)).*

## The four items and what each became

- **(A) Does lasting bound the levels?** (`WhatLasts.renew_or_store`; record `what-lasts-closes-loops-in-time`.)
  - No: `loop_without_capacity` closes loops while its stores rise past every bound.
  - But lasting trades renewal against storage. Take a list closed under feeding whose members each require, are present at and take from a balanced condition at every step of a stretch, with no capacity assumed, and any level `M`. Every member at every late step `t` is reached from a loop in time begun within the `length · (M + 1)` steps before `t`. Otherwise some member's consumed condition is given nothing across `M + 1` consecutive steps of them, and so falls by at least `M + 1`, having stood above `M`. A starting stock counts; no rise is proved.
  - It is the case of EV22's `unfed_or_renewed` on that window, its unfed side read in levels by `unfed_runs_down`. A first form searched the window itself; the read showed it duplicated that law's decision, and it is now a call.
  - So a list with a member that meets these premises for `N` steps with no loop in time inside the stretch has, in every window of `length · (M + 1)` steps, a condition given nothing across `M + 1` consecutive steps and falling by at least `M + 1`, for every `M` with `length · (M + 1) ≤ N`. That follows from the theorem at each window's end and is not a separate theorem.
  - The two sides are not shown exclusive.
- **(B) A rising capacity at every late step** (`WhatLasts.loops_in_time_under_rising_capacity`).
  - Take a non-decreasing `cap` bounding every consumed level at each step. Every member at every step `t` with `T + length · (cap t + 1) ≤ t ≤ T + N` is reached from a loop in time begun within the `length · (cap t + 1)` steps before `t`. It is `renew_or_store` at `M = cap t`, whose unfed side would push a level above `cap t`.
  - So loops close at each such step; which growth of `cap` keeps the inequality from some step on is not stated as a theorem. At a constant `cap` it gives `loop_in_time_within_capacity`.
- **(C) The wholes' bound for wholes of any sizes** (`WhatLasts.rotation_wholes_without_loop_in_time`, `whole_loops_not_sooner`, `whole_loop_at_the_bound`, `loops_not_sooner`, `loop_at_the_bound`; namespace `Rotation`: `flow`, `link`, `premises`, `whole_link`; `FiniteCycles.within_end`; record `wholes-close-loops-in-time-at-their-own-scale`).
  - The rotation now carries a grouping `q` onto a circle of `k` wholes and a head in each whole. Each formation takes from its own condition, and only the heads give, each refilling every formation of the next whole.
  - For every grouping onto `k ≥ 1` nonempty wholes, whatever their sizes, the formations meet every premise of `whole_loop_in_time_within` under a capacity but its length, one step short, with no loop of wholes. So the stretch cannot be one step shorter. Wholes feed one another only by steps round their circle: the whole of the head of the whole before is that whole.
  - However many refills are made, no loop of wholes closes before step `k · (cap + 1)`. Links before that step start at refill steps with fewer than `k - 1` refills done, so they are steps of the rotation at `E = k` (`k - 1` refills), which never returns. `FiniteCycles.within_end`, a law of chains along rising time, keeps every link by the loop's end.
  - At `k` refills (`E = k + 1`) the premises hold for exactly `k · (cap + 1)` steps, so `whole_loop_in_time_within` closes a loop of wholes by then, and some loop of wholes ends exactly at step `k · (cap + 1)` (`whole_loop_at_the_bound`): the bound is attained, whatever the wholes' sizes. This settles EV24's question whether a longer stretch has its loops sooner: it need not.
  - The members' theorems (`rotation_without_loop_in_time`, `loops_not_sooner`) are the case of one member per whole, a loop of members being a loop of its wholes; `loop_at_the_bound` is the members' attainment, through `loop_in_time_within_capacity`.
  - EV24's equal-size theorem, `Rotation.phase_prev` and the turning premise of `whole_link` are retired. The equal-size claim follows at `q` = place modulo `k` and `head d = d`; that instance is not built, and EV24's rotation, in which every member gives, is a different flow.
- **(D) Joining read forward** (`WhatLasts.last_from_other`, `first_to_other`, `reached_feeds_another`, `reaching_fed_by_another`, `one_need_not_one_forward`, namespace `PairsSharing`; record `loops-do-not-join-a-composition`).
  - Read forward means every member within every other member's feeding closure (`Flow.MutuallyFed` where the list holds every formation). Joining read forward is now bracketed.
  - Sufficient, from EV24: the two members of every link both give to their shared condition.
  - Necessary, in a list closed under feeding with two distinct members, where equality of formations is decidable: every member feeds another member and is fed by another (`one_forward_feeds_and_fed`). These are the last and the first link of the chains that reach it. Two distinct linked members that both give meet this on sight.
  - The necessary condition is not sufficient. Two pairs each renew their own condition, and all four require and take from a third that one member renews for all. The list meets the premises of `shared_need_common_feeder` (the shared condition stands at four, above what is taken from it in a step), all four are joined read either way, and every member feeds another and is fed by another. Yet the renewer's feeding closure holds only its own pair, so the common feeder is not fed back by the other pair, even at a remove.
  - Beside EV23's `two_pairs_last_apart`: two pairs given one shared need and a common feeder are joined read either way, not read forward. This witness replaces EV24's steward and the first three-member witness, which did not meet the common-feeder premises.
  - Between the conditions lies reachability along feeding itself; no condition on the links alone is shown to decide it.

## The independent reads and what changed

The first Fable read found no false theorem and listed 31 points. Its Lean changes were:
- `renew_or_store` became a call of `unfed_or_renewed`, with the sharper unfed-and-falling side;
- `whole_loops_not_sooner` and `loops_not_sooner` were added, which settle EV24's "longer stretch" question;
- the necessary condition was made two-sided, with `first_to_other` and `reaching_fed_by_another`;
- the witness was replaced by two pairs sharing one need, which meets `shared_need_common_feeder`'s premises and states `a`'s whole closure.

Its telling fixes were:
- "a store rises" became "given nothing and falling, a starting stock counting";
- the window corollary was given with its premises;
- the growth-rate sentence was marked argued;
- `k ≥ 1`, "only heads give", decidable equality and "two distinct members" were stated;
- "attained/exact" became "cannot be one step shorter", now with "not sooner";
- the README's "then" was fixed;
- the non-exclusivity of the two sides was recorded.

Left in place:
- the placement of `last_from_other` and `first_to_other` (laws of `«及»` alone) beside `«及之末步»` in `GrammarLaws`, which would rebuild much of the core;
- a list-free form of the necessary condition.

The second Fable read found no false theorem and listed 17 points. Its Lean changes were:
- `whole_loop_at_the_bound` and `loop_at_the_bound` were built, so attainment of the bound is now a theorem, not two statements argued together;
- `one_forward_feeds_and_fed` gives the necessary condition with exactly its told premises;
- the witness now states that all four are joined read either way, and its levels stand above what is taken in a step;
- `within_end` moved into `FiniteCycles`, and `whole_loops_not_sooner` maps to the rotation's steps first.

Its telling fixes were:
- `E` against the number of refills (`E − 1` refills);
- "falls by at least `M + 1`" across consecutive steps;
- the closure premise of the necessary condition;
- "mutual feeding where the list holds every formation";
- the growth-rate sentence;
- "is present" for presence;
- the chapter's stale Open clause;
- the validation counts.

## Checks

- Scratch builds of `Becoming.FiniteCycles` (13 theorems) and `Becoming.WhatLasts` (138 theorems), with the modules that import them: empty axiom lists, no warnings.
- The environment audit of seven modules admits only the earlier structure `injEq` lemmas on `propext`.
- `research.py check`: no errors in this row's records beyond the receipt bindings left to the train; source drift re-pointed.
- The full suite and gate are left to the train.

## Left

- Which further laws of the members pass to a whole's own flow, under which readings of a whole's need.
- A condition on the links of shared needs alone that decides whether a closed list is one read forward, if there is one.
- Moving `last_from_other` and `first_to_other` into the grammar beside `«及之末步»` and `«及当且仅当一步而所闭»` (a rebuild of much of the core).
