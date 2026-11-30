# EV17: what a selection favours at which horizon and in which system — how it was built

AI-written note, 29 November 2026. Row EV17 on the work board; Ren's words in `sources/15-codex-theory-conversations/2026-11-29-a-better-theory-of-evolution.md`. The module is `Becoming.SelectionHorizon`; its records are `a-rule-read-with-or-against-its-share` and `the-verdict-on-a-kind-at-the-horizon-and-in-the-system`.

## How

Three lanes in parallel on one shared definitions file, each in a git-ignored overlay compiled with `scratch_build.py` (briefs `BRIEF-COMMON.txt`, `BRIEF-A.txt`, `BRIEF-B.txt`, `BRIEF-C.txt`): the band (a), the growth law with the lock and the lost band (b), the World part (c). The coordinator joined a and b and added `band_iff_bounded_gaps`. Three independent reads on another model, code only, each folded in: the counts half (ten findings, `BRIEF-R1.txt`), the World half (`BRIEF-C-R2.txt`), and the whole telling (thirteen findings, applied by the coordinator). Records drafted by a fourth run (`BRIEF-REC1.txt`, `BRIEF-REC2.txt`).

## What the reads changed (kept, as Rule 2 asks)

- **The lock needs a strict reading at its start.** As first briefed ("from a locked start the others' share falls below every bound") it is false: with a neutral lower rule, one carrier and two others stand still. Proved instead: the others' share is below every bound from some step on exactly when the rule read at the locked start favours strictly (`locked_threshold_exceeds_iff`).
- **Locating the lost band is Markov's principle.** As first briefed ("where the gaps are not bounded, some step leaves the band") it is not constructive: from merely refuted gap bounds, locating a failing step for every schedule is equivalent to Markov's principle (`markov_of_locating_band_failure`, `threshold_locating_band_failure_iff_markov`). Proved constructively where long quiet stretches are exhibited (`witnessed_threshold_gaps_leave_band`).
- **Free premises removed.** The offspring bound in the lock, `K` in the band equivalence, and the whole `Bounded` where only the losing kind's bound is used.
- **The excess from a named part's draw was not new.** The first World brief called deriving joint excess from the drawers' draw the lane's advance; `Flow.held_excess_ends` and `Flow.held_excess_ends_within` already derive it from a named part's draw (with private stores). The deficit law is now stated through the crossing theorem `held_excess_ends_within` calls (`Flow.below_of_deficit_within`), its advance being that the deficit is needed only while the gate is met. The join the row needed was then built: the drawers' selected rise, doubling while the gate is met, is what brings the crossing, at a computed bound (`selected_draw_ends`).
- **Telling.** "Toward zero" became "below every bound from some step on"; "turns against" became the whole's verdict at the horizon following the group's; the comparator premise of selection within the drawers' group was named.

## Checks run

Scratch build of the final module against main's cache: 60 theorems, 83 declarations, empty axiom report. `research.py check` and `research.py links` on the branch: clean for EV17's records and pages except the two receipts left `TO-BIND` and the two record pages the render writes. Two shaping records re-pointed to `04-LIFE.md` with `repoint.py`.

## Left

For the batch on the combined tree: the core run and package receipts, `proof_uses.py`, the records' receipt bindings, the render, counted figures, the gate. For later steps of the programme (04's Open): a threshold at shares other than the half; a population sampled back to a fixed size; a World course realising the two counted groups; the drawers' draw read as `LockedReserve`'s reserve once row KJ is on main.
