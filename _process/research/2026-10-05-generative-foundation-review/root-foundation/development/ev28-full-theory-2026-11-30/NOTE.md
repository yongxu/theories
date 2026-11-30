# EV28: what lasts and wholes, pushed to the end; the full theory gathered

*30 November 2026, row EV28 on [the board](../../../../../BECOMING-WORKBOARD.md), at Ren's word "please, push to the end, find the full theory" ([his words](../../../../../../sources/15-codex-theory-conversations/2026-11-30-push-to-the-end-find-the-full-theory.md)). AI-written. Stacked on EV27's frozen branch ([its note](../ev27-wholes-left-2026-11-30/NOTE.md)).*

## Reading of Ren's word (AI-written)

In this lane, "find the full theory" is read as two tasks. The first is to settle every item EV27 left, with an exact statement where one exists and a witness where it does not. The second is to gather the laws of rows EV17–EV28 on what lasts and on wholes into one compact statement, each law said once with its Lean name. The six requirements of the theory-of-evolution programme stay where chapter 04 lists them; this row does not claim them.

## What each open item became

- **The dependence bound jointly with balance.** Every web has a flow balancing on it: one formation takes part at every step, taking each condition's fall and giving its rise (`Flow.levelling`, `Flow.levelling_balances`, through `add_sub_turn`). So `Web.dependence_fails_above`, now also returning that balancing flow, is exact jointly with balance.
  - Jointly with only active formations giving and taking, it is shown for the summed reading. `support_does_not_pass` now carries a flow that exchanges nothing, so it balances, acts and takes, and its members are dependent while the whole is not.
  - For every reading jointly with acting and taking, it is left.
- **Lost dependence.** Under the reading of the neediest of a kind at every step, a condition is lost for the wholes exactly where some member's dependence is broken and never met again, at a step at which every other requiring member of its whole of the kind is met (`Web.wholesWith_lost_iff`).
- **A flow whose wholes arise.** `Flow.wholesAlong` lists the wholes afresh at each step; `Flow.wholes` is its constant case.
  - Members more without end make wholes of bounded size more without end (`Flow.More.wholesAlong_more`). The members' takers are at most the size bound times the wholes' (`Flow.wholes_takers_regroup`, `total_le_count`, a whole taking exactly where one of its members does: `total_pos_iff_count_pos`, `sign_eq_of_pos_iff`).
  - So wholes grow without bound or multiply without end. The bound over one list, `Flow.More.wholes_unbounded`, is now its case with `Flow.wholes_not_more`.
- **The netted flow.**
  - Netting hides feeding between wholes as well as within one: a whole giving back what it takes feeds another in the summed flow and nothing in the netted one (`netting_hides_feeding_between`).
  - Of the lasting premises, balance passes to the netted flow; consumption and feeding need not.
  - Netted into one whole of everything, the flow is the change of the levels: the whole takes each condition's fall and gives its rise (`Flow.wholesNet_of_all`, through `sub_eq_sub_of_add_eq`).
- **Joining read forward.** It is decided by who gives.
  - Chains of shared needs oriented from giver to receiver (`SharesFrom`: both require the condition and the other gives to it) join read forward (`shares_from_join_forward`). `sharers_giving_join_forward` is now a call of it.
  - In a closed list whose members give only to conditions they require (`GivesOnlyNeeded`), such chains are exactly joining read forward (`forward_iff_shares_from`).
  - Where members give to what they do not need, gifts join read forward with no shared need (`forward_by_gifts`). So in general only the bracket of EV25 holds.

## The full theory

Chapter 04 §1 now opens with **What lasts, in full** (`#r-what-lasts-in-full`): five items, each a gathering of theorems proved below it.

1. Lasting is renewal from within.
2. Renewal closes in time, at an exact bound.
3. A drain ends what it drains.
4. Wholes last as members do, at their own scale.
5. What joins: shared needs either way; read forward, who gives.

A reading, labelled as one, ties them to harmony: read as one piece read forward, harmony is made by who gives, to what is shared or as gifts, not by what is shared or held in total. A whole lasts by the same law as its parts, at its own scale.

Method §12 item 9 now points to it, keeping the founding of wholes by several parts, and how parts first come to live as one, open.

## Checks

- Scratch builds: `Becoming.WholeFlows` (61 theorems) and `Becoming.WhatLasts` (154 theorems), with the modules they import, all with empty axiom lists and no warnings.
- `research.py check`: see the commit.
- The full suite and gate are left to the train.

## Left

- For every reading, the dependence bound's exactness jointly with only active formations giving and taking.
- How wholes are founded by several parts, and how parts first come to live as one.
