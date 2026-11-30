# Row MP10: how a controller comes to carry the internal model

**Question.** Row MP9 proved that a controller regulates under every way the world enters exactly when it carries the internal model, and stopped at how a controller comes to carry it. Ren: "for where the lean stops, i think can also be advanced" ([filed](../../../../../../sources/15-codex-theory-conversations/2026-12-01-advance-where-the-lean-stops.md)).

**Result.** By growing it, and by learning it from a finite record within a bound. Any controller, with an added part that carries the model and any linear feed from that part into the rest, carries the model; the error-driven companion copy of a polynomial that kills the world's step is such a part. If the world's output obeys a linear recurrence of order at most a known `d`, a recurrence of order at most `d` that checks out on the first `2d` samples holds for the whole output, and those samples determine the least recurrence, whose multiples are exactly the polynomials that kill the output. On an observable orbit, the output's recurrences are those of the world's step on the span the orbit reaches; where that span is the whole world, a checked recurrence of positive order gives a companion copy that makes any controller carry the model, and with a loop nonresonant with the world it regulates every coupling. Without the bound, for every candidate and every finite window a signal passes every check in the window and fails at the first step after it. Proved in Lean 4 with Mathlib, on Lean's three standard axioms; over any field, in discrete time.

**How to check.** `experiments/integrated-correction/general-framework/generative-basis/lean/internal-model/LearnedInternalModel.lean` (25 declarations; imports `RobustInternalModel`), with `check_learned_internal_model.py` beside it. This row compiled it after `LinearInternalModel` and `RobustInternalModel`, warnings as errors, and audited its axioms ([build log](payload-build.log)). The full statements are in the [record draft](record.json).

## What is proved

- **Growing:** `augmentStep`, `augmentInput`, `augment_carries`, `augment_companion_carries`.
- **Learning within a bound:** `shift_apply`, `zero_of_zero_start`, `HasBoundedAnnihilator`, `annihilates_of_check`, `recordResidual`, `recordResidual_eq`, `check_eq_of_prefix`, `exists_least_passing`, `least_dvd_iff_annihilates`, `exists_passing_generator`.
- **The wall:** `delayed_impulse_wall` (the residual is zero before the window's end and one at it).
- **From the output to the world:** `orbitOutput`, `shift_orbitOutput`, `orbit_annihilates_of_start`, `orbit_annihilates_of_step`, `orbit_annihilates_iff_start`, `orbit_annihilates_iff_restrict`, `orbit_annihilates_iff_step`, `minpoly_signal_bound`.
- **Put together:** `learned_internal_model`, `learned_regulates`.

## What stays unproved

How the bound `d` is found; a controller whose loop with a given plant is nonresonant with the world (synthesis); noise, stability, continuous time; and whether the least recurrence learned on an observable orbit is the minimal polynomial of the step restricted to the orbit's span (the record's next step).

## How it was made and checked

Targets frozen on paper by the coordinating session on Opus (Fable was at its limit) ([BRIEF](BRIEF.md)). One GPT Astra implementer through `cx`, two rounds ([its report](REPORT.md); the second at [FIX](FIX.md)). A separate GPT Astra session that wrote none of the Lean read it, drafted the record, the chapter paragraph, the README bullet and the checker's scope, confirmed the second round, and checked the README bullet as rewritten ([READ](READ.md)). This session rebuilt each round and compared statements. Not run, left to the train: the periphery checker and its receipt, the record's installation, the render, the gate.
