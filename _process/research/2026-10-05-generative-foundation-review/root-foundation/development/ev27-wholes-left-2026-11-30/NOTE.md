# EV27: counting, need read without activity and kinds at the wholes' scale; a netted flow; kinds joined along shared needs

*30 November 2026, row EV27 on [the board](../../../../../BECOMING-WORKBOARD.md), at Ren's word "Yes, take them up and finish elegantly." ([his words](../../../../../../sources/15-codex-theory-conversations/2026-11-30-take-up-what-was-left-finish-elegantly.md)). AI-written. Stacked on EV26's frozen branch ([its note](../ev26-wholes-and-links-2026-11-30/NOTE.md)).*

## What each item became

- **One grammar law.** A map taking each step of one relation into another's closure carries the closure (`«保之所闭»`, in `Becoming.GrammarLaws`). Where steps go to steps it is the closure's counterpart of `«保之及»`; along the identity it is `«所闭之单调»`, now its case. Its inline copies became calls: `«所闭之对应»` in `GrammarTransport`, `Flow.withinFeeding_of_upTo` in `Weightings`, `Flow.WithinTime.withinReach` in `ConditionInTime`, `Flow.WithinTimeEither.coupled` in `ReadOffInTime`, `WhatLasts.shared_given_join` and `Flow.wholes_withinFeeding`.
- **(A) Counting at the wholes' scale** (`Becoming.WholeFlows`, `Becoming.Flow`).
  - A flow whose takers are bounded is never more without end (`Flow.not_more_of_bounded`); a flow with boundedly many formations taking part is one (`count_le_length`). So the wholes' flow never is, by construction, listing the same finitely many wholes at every step (`Flow.wholes_not_more`), and laws premised on more without end are vacuous at the wholes' own scale.
  - Over wholes listed without repeats holding every formation taking part, the members' takers are the sum of each whole's taking members (`Flow.wholes_takers_regroup`). So where the members are more without end, no one number bounds, for every whole at every step, how many of its members take (`Flow.More.wholes_unbounded`). On a balanced flow, no one bound caps what every whole gives (`Flow.More.wholes_no_capacity`).
  - Upper bounds pass: no more wholes take, or give, than formations do (`Flow.wholes_takers_le`, `Flow.wholes_renewers_le`, through `count_grouped_le` and `sign_total_le_count`).
  - A bound `g` on each formation's giving passes as `g · m` where at most `m` members of each whole give (`Flow.wholes_capacity`, through `total_grouped_swap`), and need not pass at `g` (`capacity_not_kept`).
- **(B) Need read without activity, by the reading.** A reading may be bounded by a member of a kind requiring the condition, cover every such member, or both, the reading of the neediest (`Web.NeedBounded`, `Web.NeedCovers`, `Web.ReadsNeediest`).
  - Read against a whole by halves: under a bounded reading, a level meeting each member's need meets the whole's, and one short of the whole's is short of a member's, a positive bounded need being at most some member's (`Web.met_of_bounded`, `Web.unmet_of_bounded`, `Web.NeedBounded.attained`). Under a covering reading, the converse two (`Web.met_of_covers`, `Web.unmet_of_covers`).
  - For members of any kind requiring the condition:
    - a kept dependence and a renewed condition pass up under bounded readings and down under covering ones (`Web.wholesWith_kept`, `Web.kept_of_whole`, `Web.wholesWith_renewed`, `Web.renewed_of_whole`);
    - a consumed condition passes down under bounded readings and up under covering ones (`Web.consumed_of_whole`, `Web.wholesWith_consumed`).
    
    The summed reading over a list holding every formation requiring the condition covers, so under it kept and renewed pass down and consumed up (argued from the statements).
  - Under the reading of the neediest of a kind, a whole's dependence is broken across a step exactly where each of its members of the kind requiring the condition is met at the step and one of their dependences is broken (`Web.wholesWith_broken_iff`).
  - Under a reading attaining a positive need at a requiring member, a condition lost for the wholes is lost for the formations (`Web.lost_of_whole`).
  - With activity as the kind, support: `Web.wholesWith_supported_iff`, now through the halves, asked only at the conditions the whole requires.
  - EV26's dependence laws keep their own premises: `Web.supported_of_bound`'s bounding formation need not be a member, so they are not cases of these.
- **(C) Kinds at the wholes' scale.** A whole gives nothing exactly where none of its members taking part does (`Flow.wholes_give_eq_zero_iff`), and a member's balance and consumption at a step are its whole's (`WhatLasts.wholes_at_member`, which `WhatLasts.wholes_flow_premises` now calls too).
  - So, over wholes listed without repeats, each holding a representative that consumes a balanced condition beyond its starting stock on its stretch, every formation taking part there in a listed whole (`WhatLasts.wholes_lasting_premises`), where no formation taking part whose whole is of a listed whole's kind gives to its representative's condition on the stretch:
    - every listed whole is fed by a whole of another kind (`WhatLasts.wholes_fed_by_other_kinds`);
    - every listed whole is reached from a loop of wholes changing kind at every link (`WhatLasts.wholes_kinds_loop`, a reading of the former, as `lasting_composition_kinds_loop` is of `members_fed_by_other_kinds`).
  - A member's positive amount makes its whole's positive (`grouped_pos_of_mem`), used wherever this was inline.
- **(D) The netted flow** (`Flow.wholesNet`): it nets, on each condition, what a whole's members give against what they take.
  - It balances exactly where the summed flow does, on any web (`Flow.wholesNet_balancesOn_iff`, through the Prelude's `add_sub_turn` and `book_iff`).
  - It feeds only where the summed flow feeds, so its feeding closures lie within the summed flow's (`Flow.wholesNet_fedBy`, `Flow.wholesNet_withinFeeding`).
  - It can hide feeding within a whole: there the netted whole takes nothing and is fed by nothing (`netting_hides_feeding`), so the consuming premise of the lasting laws does not pass to it.
  - Reading it as the whole seen from outside is a reading, not a theorem: netting cancels gives against takes on a condition whether or not the counterpart lies within the whole.
- **(E) Kinds joined along shared needs** (`Becoming.WhatLasts`). Over wholes listed without repeats holding every formation taking part and every listed member, chains of shared needs join the members' wholes, kinds among them, read either way in their own summed flow (`wholes_shared_needs_join`: `SharesNeed.wholes` carried by `«保之所闭»`, then `shared_needs_join` on the wholes' flow). The members' own closure is not needed. Read as two kinds under any reading of their need, `PairsSharing`'s two pairs are joined so, and not one piece read forward (`kinds_joined_not_forward`). Kinds join as members do.

## The first independent read and what changed

A Fable read found no false theorem and 37 points. In the Lean:
- The grammar law now takes steps into the closure, so its inline copies in `GrammarTransport`, `Weightings`, `ConditionInTime` and `WhatLasts` became calls.
- The readings became two halves (`Web.NeedBounded`, `Web.NeedCovers`) with four half-laws. The passing laws became calls of them, one-sided where one half suffices; consumed and lost read the bound directly until the second read gave `Web.NeedBounded.attained`. Broken dependence became exact (`Web.wholesWith_broken_iff`) in place of an argued sentence.
- `Flow.wholes_takers_regroup` states the regrouping that `Flow.More.wholes_unbounded` had inside it.
- `count_le_length` moved to `Flow` with the general `Flow.not_more_of_bounded`, of which `Flow.wholes_not_more` is the case.
- `add_sub_exchange` gave way to the Prelude's `add_sub_turn`, and `book_iff` moved to the Prelude.
- `Flow.wholesNet_withinFeeding` states what was said of the closures.
- `grouped_pos_of_mem` replaced three inline proofs, and `Flow.wholes_give_eq_zero_iff` one more.
- The wholes' lasting premises became one law (`WhatLasts.wholes_lasting_premises`), with the kinds loop (`WhatLasts.wholes_kinds_loop`) beside the kinds law.
- `kinds_joined_not_forward` holds under any reading of need.

In the tellings:
- "No bound on each whole" became "no one bound for every whole at every step", in both languages.
- "Never more without end" is told as by construction.
- The netted flow is described as netting per condition, with "seen from outside" labelled a reading.
- Premises dropped in short tellings are restored.
- The lists of what is left now agree.
- Chapter 04's Open list links to the right record.

## The second independent read and what changed

A second Fable read, of the folded work, found no false theorem and 28 points.

In the Lean:
- The six need-only laws hold for members of any kind, so the summed reading is a case of the covering ones.
- One law, `Web.NeedBounded.attained` (a positive bounded need is at most some member's), now carries `Web.unmet_of_bounded` and `Web.consumed_of_whole`.
- `Web.lost_of_whole` asks only a reading attaining a positive need at a requiring member.
- `Web.wholesWith_broken_iff` reads "each requiring member met and one broken".
- `Web.wholesWith_supported_iff` asks the reading only at the conditions the whole requires, as in EV26.
- `netting_hides_feeding` states that the netted whole takes nothing.
- `WhatLasts.wholes_kinds_loop` is a reading of `WhatLasts.wholes_fed_by_other_kinds`.
- One pointwise law, `WhatLasts.wholes_at_member`, carries both premise-passing lemmas, whose listing premise is now asked only on the stretches.
- `Flow.not_more_of_bounded` asks only bounded takers.
- The upper bounds on takers and renewers, argued and then dropped in the first fold, are theorems (`Flow.wholes_takers_le`, `Flow.wholes_renewers_le`).
- The last inline copy of the grammar law, `Flow.WithinTimeEither.coupled` in `ReadOffInTime`, is a call.

In the tellings:
- The summed reading's passing is argued, with its list premise.
- "Not at `g`" became "need not pass at `g`".
- The record's kinds law states its premises and conclusion, and its laws are in order.
- The grammar law's list of calls is exact.
- `Flow`'s and the Prelude's headers and README rows name their new laws.
- Whether lost dependence passes up is named as left.

## Checks

- Scratch builds, all with empty axiom lists and no warnings, with the modules they import: `Becoming.GrammarLaws`, `Becoming.GrammarTransport`, `Becoming.Prelude`, `Becoming.Flow`, `Becoming.Weightings`, `Becoming.ConditionInTime`, `Becoming.ReadOffInTime`, `Becoming.WholeFlows` (53 theorems) and `Becoming.WhatLasts` (151 theorems).
- The environment audit (Grammar, GrammarLaws, GrammarTransport, ContinuedClasses, FiniteCycles, WhatLasts, WholeFlows, SelectionHorizon) admits only the earlier structure `injEq` lemmas.
- The changes to the Prelude, `Flow` and the grammar make the train's core run a full rebuild.
- Among declarations before this row, only proofs changed, their statements unchanged: `«所闭之单调»`, `«所闭之对应»`, `Flow.withinFeeding_of_upTo`, `Flow.WithinTime.withinReach`, `Flow.WithinTimeEither.coupled`, `shared_given_join`, `Flow.wholes_withinFeeding`, `Flow.wholes_capacity`, `wholes_flow_premises` and `wholes_flow_plural_loops_in_time`. EV26's `Web.wholesWith_supported_iff` is restated through `Web.ReadsNeediest`, at the conditions the whole requires as before.
- `research.py check`: see the commit.
- The full suite and gate are left to the train.

## Left

- Whether the dependence bound is exact jointly with balance.
- A flow whose wholes arise, its list varying with the step.
- Which laws of feeding and loops in time hold of the netted flow, and whether netting hides feeding between distinct wholes (argued that it can).
- Whether lost dependence passes up (argued that it need not).
- Whether a condition on who gives to shared needs, weaker than every linked member giving, suffices for one piece read forward.
