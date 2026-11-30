# EV22: finishing the cross-scale and drain-or-renew questions

*30 November 2026, row EV22 on [the board](../../../../../BECOMING-WORKBOARD.md), at Ren's word "please, finish still open and all named but not built - finish elegantly and completely" ([his words](../../../../../../sources/15-codex-theory-conversations/2026-11-30-finish-still-open-and-named.md)). AI-written. Stacked on EV21 ([its note](../ev21-scales-2026-11-30/NOTE.md)).*

## What was open, and what is proved

- **A whole with a flow of its own** (new module `Becoming.WholeFlows`; `WhatLasts.wholes_flow_loops_in_time`). A flow summed along a grouping into wholes, not netted. Over wholes listed without repeats that hold every formation taking part, the sums lose and add nothing (`total_regroup`). Balance passes exactly (`Flow.wholes_balancesOn_iff`). Feeding passes as the image of the members' feeding (`Flow.wholes_fedBy_iff`), which compiles what EV21's docstring had only argued. The listed wholes are closed in their own flow. With a member for each whole, the loops-in-time law holds for the wholes' own flow. Two premises do not pass: no-self-feeding (`exchange_feeds_whole_itself`) and support (`support_does_not_pass`, under the reading of a whole's need as its members' sum).
- **Drain or renew** (`WhatLasts.drain_or_renew`). In a list closed under feeding whose members consume a balanced condition at every step of a stretch, at every window size `w`: some consumed condition falls by `w` within `w` steps, or every member from `length · w` steps in is reached from loops of feeding in time. The case is decided over finitely many members and windows (`Decided.exists_mem`, `Decided.exists_below`). Each side holds without the other (`renewing_without_running_down`, `running_down_without_renewing`). The sides are not exclusive; the falls are observed falls, not certified drains.
- **A two-whole loop that is no loop of members** (`WhatLasts.two_wholes_loop_without_member_loop`). Four formations in two wholes: `a₁` feeds `b₁` at step zero and `b₂` feeds `a₂` at step one. The wholes loop through links between distinct wholes, and no member loop exists. The handoff inside a whole is what the image does not trace.
- **The grammar fold** («保之及» in `Becoming.Grammar`). A map carrying the steps of one relation to steps of another carries its reach. «及之单调» is its case at the identity. `FiniteCycles.reach_image` is retired; its two uses in `WhatLasts` call the law. `ContinuedClasses.line_image` and both halves of «及之对应» in `GrammarTransport` are now calls of it, so four separate inductions become one.

## Checks

- Scratch builds of `Grammar`, `GrammarTransport`, `ContinuedClasses`, `FiniteCycles` (12 theorems), `WhatLasts` (67) and `WholeFlows` (9), all with empty axiom lists.
- The environment audit of the six modules' generated constants admits only the earlier structure `injEq` lemmas on `propext`. An overlapping wildcard match in the first four-formation flow had pulled in `propext`; the flow is now written with an exhaustive eliminator.
- `research.py check` and `links`: see the commit.
- The full suite and gate are left to the train, which rebuilds the core because `Grammar` changed.

## Coordination

Row WAY2 (another session, branch `claude/way-kinds-and-wholes-20261130`) edits `WhatLasts` in place. Its `kind : F → K` is EV21's grouping `q`, and its time-collapsed kind laws are cases of the image along it. The two sessions agreed that the later lander resolves the header, and the join of kinds and wholes is to be made after both land.

## Left

- How a loop in time, once closed, keeps the capacity it lives within.
- Exactness of `length · (cap + 1)` above two members, and of `wholes · w` above the members' scale.
- Further laws passing to a whole's own flow, under other readings of a whole's need.
- A dichotomy with certified drains in place of observed falls.
- The join with WAY2's kinds.
