# EV27: counting, need read without activity and kinds at the wholes' scale; a netted flow; kinds joined along shared needs

*30 November 2026, row EV27 on [the board](../../../../../BECOMING-WORKBOARD.md), at Ren's word "Yes, take them up and finish elegantly." ([his words](../../../../../../sources/15-codex-theory-conversations/2026-11-30-take-up-what-was-left-finish-elegantly.md)). AI-written. Stacked on EV26's frozen branch ([its note](../ev26-wholes-and-links-2026-11-30/NOTE.md)).*

## What each item became

- **One grammar law.** A map that carries the steps of one relation to steps of another carries the closure (`«保之所闭»`, in `Becoming.GrammarLaws`): the closure's counterpart of `«保之及»`. `«所闭之单调»` is now its case along the identity, `Flow.wholes_withinFeeding` its call, and the joining of kinds below uses it.
- **(A) Counting at the wholes' scale** (`Becoming.WholeFlows`).
  - The wholes' flow is never more without end: its takers are listed wholes (`Flow.wholes_not_more`, through `count_le_length`).
  - Over wholes listed without repeats holding every formation taking part, where the members are more without end, no bound holds on how many members of each whole take (`Flow.More.wholes_unbounded`). On a balanced flow, no bound holds on what each whole gives the family a step either (`Flow.More.wholes_no_capacity`, from `Flow.More.replenishment_unbounded`).
  - A bound `g` on what each formation gives passes as `g · m` where at most `m` members of a whole give (`Flow.wholes_capacity`). It need not pass at `g` itself (`capacity_not_kept`).
- **(B) Need read without activity** (`Becoming.WholeFlows`). The reading of the neediest is named once (`Web.ReadsNeediest`): a whole's need of a condition is what its neediest member of a kind `P` requiring it needs. Under it, a level meets a whole's need exactly where it meets each such member's (`Web.wholesWith_met_iff`). Everything else is a call of that law:
  - with activity as the kind, support (`Web.wholesWith_supported_iff`, now stated through it);
  - with every formation as the kind, a dependence kept across a step (`Web.wholesWith_kept_iff`);
  - a condition renewed (`Web.wholesWith_renewed_iff`);
  - a condition consumed (`Web.wholesWith_consumed_iff`), each both ways.
  
  A whole's broken dependence is a member's, and a condition lost for the wholes is lost for the formations (`Web.broken_of_whole`, `Web.lost_of_whole`). Up these need not pass (argued): a member's dependence may break while another member's is unmet already.
- **(C) Kinds at the wholes' scale.** A whole gives nothing exactly where none of its present members does (`Flow.wholes_give_eq_zero_iff`). So a premise naming a kind of wholes is the members' premise for the kind their whole is of. Read so, each whole consuming beyond its stock, none of whose kind renews its condition, is fed by a whole of another kind in the wholes' own flow (`WhatLasts.wholes_fed_by_other_kinds`, the case of `members_fed_by_other_kinds` on that flow).
- **(D) The netted flow** (`Flow.wholesNet`). Each whole takes what its members take beyond what they give, and gives the converse: the whole seen by its exchange with what lies beyond it.
  - It balances exactly where the summed flow does, on any web (`Flow.wholesNet_balancesOn_iff`, through `add_sub_exchange` and `book_iff`).
  - It feeds only where the summed flow feeds (`Flow.wholesNet_fedBy`).
  - It can hide feeding: two formations each taking from their own condition and giving to the other's make a whole fed by itself when summed and by nothing when netted, the netted flow still balancing (`netting_hides_feeding`).
- **(E) Kinds joined along shared needs** (`Becoming.WhatLasts`). Over wholes listed without repeats holding every formation taking part and every listed member, chains of shared needs join the members' wholes, kinds among them, read either way in their own summed flow (`wholes_shared_needs_join`: `SharesNeed.wholes` carried along the grouping by `«保之所闭»`, then `shared_needs_join` on the wholes' flow). Read as two kinds, `PairsSharing`'s two pairs are joined so and are not one piece read forward (`kinds_joined_not_forward`). Kinds join as members do.

## Checks

- Scratch builds: `Becoming.WholeFlows` 41 theorems, `Becoming.WhatLasts` 148 theorems, and `Becoming.GrammarLaws` with the modules they import, all with empty axiom lists and no warnings.
- The environment audit (Grammar, GrammarLaws, GrammarTransport, ContinuedClasses, FiniteCycles, WhatLasts, WholeFlows, SelectionHorizon) admits only the earlier structure `injEq` lemmas.
- The grammar change makes the train's core run a full rebuild; only `«所闭之单调»`'s proof changed among existing declarations, its statement unchanged.
- `research.py check`: see the commit.
- The full suite and gate are left to the train.

## Left

- Whether the dependence bound is exact jointly with balance.
- A witness that broken and lost dependence do not pass up.
- Which laws of feeding and loops in time hold of the netted flow.
- Whether a condition on who gives to shared needs, weaker than every linked member giving, suffices for one piece read forward.
