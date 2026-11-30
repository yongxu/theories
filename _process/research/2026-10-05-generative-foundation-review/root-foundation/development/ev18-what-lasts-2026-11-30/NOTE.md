# EV18: what lasts is fed from within, through a loop, plural where none gives back what it takes — how it was built

AI-written note, 30 November 2026. Row EV18 on the work board; Ren's words in `sources/15-codex-theory-conversations/2026-11-30-is-it-a-better-theory-of-evolution.md`. The module is `Becoming.WhatLasts`, on the branch that carries EV17's `Becoming.SelectionHorizon` (it calls EV17's drain and drawing course).

## How

One shared definition (`GivenFromWithin`), compiled first; three lanes in parallel in git-ignored overlays (briefs `BRIEF-COMMON.txt`, `BRIEF-A.txt`, `BRIEF-B.txt`, `BRIEF-C.txt`): the renewal from within (a), the loop (b), the drain among compositions (c). An app restart cut lanes a and c off mid-run; each was resumed from its own thread. Three independent reads on another model, code only, one per lane; one integration run took every finding and built the joins (`BRIEF-INT.txt`). The coordinator wrote the module docstring.

## What the reads changed (kept, as Rule 2 asks)

- **The plural premise is about what a formation takes, not what it requires.** The claim first read "where no formation gives to a condition it takes from"; lane b proved plurality under "no formation feeds itself", which in the World means giving to no condition it requires at the same step. In `Overshoot` a formation takes from the other's condition and gives to it, so the two premises differ. The integration proved the plural loop under the natural premise (a member gives nothing to the condition it consumes) by applying the cycle law to "fed by a distinct member" (`lasting_composition_plural_loop`).
- **Sufficiency was a restatement.** "Renewal within uptake suffices" is `Flow.supported_of_within` in a finite-prefix form; the members' share of the giving did no work. Kept as that generalization, said to be one.
- **Centers' returning reach was not a case but a second proof.** `exists_returnsAlong` states `Flow.exists_reachReturns` by unfolding and proves it through the cycle theorem; Centers' own proof was already general.
- **No dichotomy of draining or renewing.** "Persistence selects the renewing" is two laws at one horizon, not a selection theorem with a dichotomy. In its place the integration found a statement in which both laws do work: from the start of a certified drain, consumption cannot outlast the stock whoever else gives (`DrawGate.DrainedBy.stock_bound`).
- **The ScopeDynamics fit is weaker than "a case".** Its two substrate halves are one-member cases of EV17's deficit law and of `Flow.joint_keeps_at`; its lineage and transformation halves are outside the fit. Its witness webs are not `Dependent` (a formation active at step zero requires more than the stock), and its narrow existential has a proof needing fewer of its premises: findings for that module's owner.
- **The drain was cut off from EV17's selected drawers** while it counted a fixed list; parametrized by kind, EV17's drawing course now gives a drain certificate (`drainedBy_of_drawingCourse`).
- **Names at what they prove.** `members_renewed` became `members_given_from_within`: one positive give in the stretch, not a level restored.

## Checks run

Scratch build of the final module: 40 theorems, 50 declarations, empty axiom report. A fourth independent read, of the whole telling (module docstring, both records in English and Chinese, chapter text, registration), found twelve sentences wider or narrower than their theorems; all were brought to the Lean (among them: sufficiency is support at one horizon, not from the start; the two-formation pair is one example; `exists_returnsAlong` is a second proof of Centers' statement; "law" not used for the account's own theorems). `research.py check` and `research.py links` on the branch are clean for EV18 but for the receipts left `TO-BIND` and the record pages the render writes. The records were written by the coordinator after Codex reached its usage limit mid-run.

## Left

For the integrator's train on the combined tree: core run, receipts, `proof_uses.py`, bindings, render, counted figures, gate. For later steps (04's Open): how parts first come to live as one; a dichotomy of draining or renewing, if one holds; loops in time rather than with time collapsed.

## The folds under the kernel's laws (30 November, after Ren's "no toy work … finish elegantly")

Ren asked whether this was becoming toy work; the answer was partly yes (EV19, a lab system against its own published model, was held), and the link to complete was to put EV17's and EV18's results below the kernel's laws, where a case belongs, rather than beside them. Two folds were built, each compiled before it was called one:

- **Fold A, finite recurrence.** The general finite cycle law moved from `WhatLasts` into `Becoming.FiniteCycles` (imports only `GrammarLaws` and `Frame`). `Centers.Flow.exists_reachReturns`, statement unchanged, is now the case of `FiniteCycles.exists_returnsAlong` at affecting: its 33-line count descent and the two lemmas only it used (`holdsCount_pos`, `holdsCount_lt`) retired; the list search moved with the law. Checked with Centers' 27 dependents (110 modules), empty axiom report.
- **Fold B, drawdown of a family.** `Flow.family_deficit_while_met_below` and `_ends` (`Continuation`): with any shortfall `loss`, the deficit needed only at the steps at which the family's stock still meets the gate. `Flow.family_excess_ends_at` is `_ends` at `loss = 1` (proof 15 lines to 2); EV17's `deficit_while_met_ends` is `_below` on one condition (10 to 4). Built on astra; checked with the nine modules calling the family drawdown.

A fifth independent read of the two folds' telling found eight problems (the wrong half named as EV17's source; the new law's record sentence dropping premises; the law missing from `Continuation`'s own docstring and registration; "the finite cycle law" said of the one theorem `exists_returnsAlong`); all fixed.

**Fold C, after the six branches touching `UnifiedDrawdown` landed (30 November, midday).** `Flow.below_of_deficit_within` moved from `UnifiedDrawdown` down into `Continuation`, and the new law's branch in which every step meets the gate now calls it instead of restating its arithmetic; `UnifiedDrawdown.Flow.family_deficit_ends_within` (a shortfall at every step) is now a one-line call of the new law, its 14-line body gone. About 12 lines net go. Checked with every user of the moved and changed declarations (224 modules run), empty axiom report; the family drawdown's record names its every-step forms as cases.

**Left, named rather than hidden.** (3) EV17's gate crossing is, by gated renewal, a step past which no course keeps the gate: half of `DeadlineCore.NoReturnAt`; the other half (a feasible alternative before it) needs a model of the alternatives EV17 does not have, so it is argued and not built.
