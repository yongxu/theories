# EV21: wholes close loops of feeding in time at their own scale

*30 November 2026, row EV21 on [the board](../../../../../BECOMING-WORKBOARD.md), at Ren's word "please" ([his words](../../../../../../sources/15-codex-theory-conversations/2026-11-30-loops-of-compositions-across-scales.md)). AI-written. Stacked on EV20 ([its note](../ev20-loops-in-time-2026-11-30/NOTE.md)).*

## The question

EV20 proved that a list closed under feeding, whose consumed conditions fall by less than `w` across `w` steps, closes loops of feeding in time within every `length · w` steps. Its Open asked the cross-scale step. Take a composition that closes a loop in time as a member of a larger one: do wholes close loops at their own scale, and do loops pass between scales? This bears on the project's question of how adaptive systems compose across scales.

## What is proved

- **The law along any grouping** (`FiniteCycles.PredecessorsWithin.regroup`, `reach_image`, `image_image`, `groups_length_le`, `returns_within`). A grouping `q` maps members to groups. Read a relation through it by the grammar's image `«像»` along `(q a.1, a.2)`; this is the map `Web.groupEvent q` of `Becoming.Regrouping`. Predecessors within `w` steps then pass to the groups, onto any list in which each member's group is listed and each listed group holds a member. So `returns_in_time` holds for the groups, with their number in place of the members'. Images compose, so this holds along any tower of groupings. Listed without repeats, groups are no more than members (`length_le_of_matched`).
- **Wholes close loops in time at their own scale** (`WhatLasts.WholesFeedBefore`, `WholeLoopInTime`, `wholes_loops_in_time`, `whole_loop_in_time_within`, `wholes_plural_loops_in_time`). From the members' premises alone, every window of `wholes · w` steps holds a loop of wholes in time. Nothing is assumed at the wholes' scale. Where no member gives to the consumed condition of a member of its own whole, the links join distinct wholes.
- **Loops pass up, and down only where members are kept apart** (`LoopInTime.whole`, `WholeLoopInTime.up`, `WholeLoopInTime.lift`, `FeedsBefore.whole_loop`, `exchange_once_whole_loop`). Every loop of members is a loop of their wholes, and loops go up any tower. Where no two members share a whole, a loop of wholes is a loop of members. Where they are merged it need not be: EV20's exchange-once pair, read as one whole, closes a loop of one link, while no loop in time of its members exists.

## Checks

- Scratch builds: `Becoming.FiniteCycles` has 13 theorems and 17 declarations; `Becoming.WhatLasts` has 59 theorems and 74 declarations. All have empty axiom lists.
- The environment audit admits only the earlier `DrawGate.mk.injEq` on `propext`.
- `research.py check` and `links` are clean but for the receipts and record pages the train writes.
- The full suite and gate are left to the train.

## The independent read and what changed

A Fable read of the first version found the Lean sound and the wholes' notion faithful. A whole-summed flow would give the same feeding, since a sum of naturals is positive exactly when a summand is; this is argued, not compiled. It judged the advance real but thin, and asked for:
- the bound comparison (`groups_length_le`);
- towers (`image_image`, `WholeLoopInTime.up`);
- the honest converse (`WholeLoopInTime.lift`), which places the failure of lifting in merged members.

All three are built, and the docstrings it flagged are fixed.

A second Fable read, on the telling, found the Lean sound and ten sentences wider than their theorems; all are folded in. The main ones: the one-whole loop needs a positive gift; the window claims need a listed whole and a stretch of at least `wholes · w` steps; and the correspondence field no longer says loops close "sooner" with fewer wholes (only the bound is no larger), and now names what would count against the reading.

Named, not built:
- A four-formation witness, in which two wholes loop between each other with no member loop because the handoff inside a whole is missing.
- A fold of `reach_image` into the grammar. `ContinuedClasses.line_image` and the forward half of «及之对应» use the same induction; folding it would rebuild the whole core for a few lines.

## Left

- A whole with a flow of its own, summing its members' exchanges, and which of the members' laws pass to it.
- A loop of wholes between distinct wholes that lifts to no loop of members.
- Whether draining and renewing exhaust the courses at a horizon.
