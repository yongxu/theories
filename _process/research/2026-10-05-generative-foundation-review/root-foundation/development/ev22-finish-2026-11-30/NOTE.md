# EV22: finishing the cross-scale and drain-or-renew questions

*30 November 2026, row EV22 on [the board](../../../../../BECOMING-WORKBOARD.md), at Ren's word "please, finish still open and all named but not built - finish elegantly and completely" ([his words](../../../../../../sources/15-codex-theory-conversations/2026-11-30-finish-still-open-and-named.md)). AI-written. Stacked on EV21 ([its note](../ev21-scales-2026-11-30/NOTE.md)).*

## What was open, and what is proved

- **A whole with a flow of its own** (new module `Becoming.WholeFlows`; `WhatLasts.wholes_flow_loops_in_time`). A flow summed along a grouping into wholes, not netted. Over wholes listed without repeats that hold every formation taking part, the sums lose and add nothing (`total_regroup`). Balance passes exactly (`Flow.wholes_balancesOn_iff`). Feeding passes as the image of the members' feeding (`Flow.wholes_fedBy_iff`), which compiles what EV21's docstring had only argued. The listed wholes are closed in their own flow. With a member for each whole, the loops-in-time law holds for the wholes' own flow. Two premises do not pass: no-self-feeding (`exchange_feeds_whole_itself`) and support (`support_does_not_pass`, under the reading of a whole's need as its members' sum).
- **Unfed or renewed** (`WhatLasts.predecessorsWithin_of_fed`, `unfed_or_renewed`, `unfed_runs_down`). In a list closed under feeding whose members each require a condition at every step of a stretch, if something gives to each member's condition within every `w` steps, every member is reached from loops of feeding in time. No balance, uptake or capacity enters; EV20's window premise is one way to be fed so. Hence at every window size, either some member's condition goes unfed across some `w` steps, or loops in time close for every member. The case is decided over finitely many members, windows and givers. An unfed member that consumes runs its condition down by `w`. Each side holds without the other (`fed_and_renewing`, `unfed_without_renewing`, both stating both sides). The sides are not shown exclusive.
- **A two-whole loop that is no loop of members** (`WhatLasts.two_wholes_loop_without_member_loop`). Four formations in two wholes: `a₁` feeds `b₁` at step zero and `b₂` feeds `a₂` at step one. The wholes loop through links between distinct wholes, and no member loop exists. The handoff inside a whole is what the image does not trace.
- **The grammar fold** («保之及» in `Becoming.Grammar`). A map carrying the steps of one relation to steps of another carries its reach. «及之单调» is its case at the identity. `FiniteCycles.reach_image` is retired; its two uses in `WhatLasts` call the law. `ContinuedClasses.line_image` and both halves of «及之对应» in `GrammarTransport` are now calls of it, so four separate inductions become one.

## Checks

- Scratch builds of `Grammar`, `GrammarTransport`, `ContinuedClasses`, `FiniteCycles` (12 theorems), `WhatLasts` (79) and `WholeFlows` (9), all with empty axiom lists.
- The environment audit of the six modules' generated constants admits only the earlier structure `injEq` lemmas on `propext`. An overlapping wildcard match in the first four-formation flow had pulled in `propext`; the flow is now written with an exhaustive eliminator.
- `research.py check` and `links`: see the commit.
- The full suite and gate are left to the train, which rebuilds the core because `Grammar` changed.

## The independent read and what changed

A Fable read found the Lean sound and the grammar fold clean. Its main finding: the first `unfed_or_renewed` was EV20's theorem with its window premise decided, a near-tautology told as an answer. Following its proposal, the dichotomy now splits on an unfed window. Its renewing side needs only closure and requiring, so the loop law is separated from amounts, and the old run-down side follows as `unfed_runs_down`. Other changes:
- The support witness is now one shared condition.
- The link from EV21's loops of wholes to the wholes' own flow is built (`WholeLoopInTime.flow`), with a plural law for that flow and the flow premises factored (`wholes_flow_premises`).
- The two-whole witness is marked as a witness of relations only.
- The «保之及» docstring names its calls exactly.
- Fourteen sentences of the telling were brought to the Lean.

A second Fable read, of the revised version, found the Lean sound and all four items finished in it. It listed eleven sentences still wider than their theorems, all folded in:
- The loops are cited to `returns_in_time` as well as `predecessorsWithin_of_fed`.
- Running down needs balance and is by at least `w`.
- "No amounts" became "no balance, uptake or capacity", since givings are natural numbers.
- The plural premise is stated as the Lean has it.
- The listing premises of the wholes' flow are restored.
- The join of WAY2's kinds to the wholes is a comparison of statements, not a theorem.
- The two-whole witness fails only the balance and uptake premises.

It also renamed three theorems to what they prove: `unfed_or_renewed`, `fed_and_renewing` and `unfed_without_renewing`, formerly `drain_or_renew`, `renewing_without_running_down` and `running_down_without_renewing`.

## WAY2's laws

Row WAY2 (another session) gave its `WhatLasts` work to this row, since its `kind : F → K` is EV21's grouping. It is placed unchanged: `list_stock_bound` (`singleton_stock_bound` its call), the kind forms of the feeder and loop laws (three EV18 theorems their calls), `lasting_composition_two_needs` and `Trio.fed_across_kinds`. The telling joins kinds to the wholes: the kind laws are the time-collapsed forms of `wholes_plural_loops_in_time`.

## Coordination

Row WAY2 withdrew its `WhatLasts` edits from its own payload (now `Wholes.lean` only), so there is no conflict between the two rows.

## Left

- How a loop in time, once closed, keeps the capacity it lives within.
- Exactness of `length · (cap + 1)` above two members, and of `wholes · w` above the members' scale.
- Further laws passing to a whole's own flow, under other readings of a whole's need.
- A dichotomy with certified drains in place of observed falls.
