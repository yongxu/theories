# LG stage 5: the end of the path

30 November 2026, at Ren's word "Can we reach the end of this path? Don't leave it for later." AI-written. Stages 5a and 5b are in `Becoming.Soundness` on payload branch `claude/lg-stage3-20261129` at `503fe1347`, for the next train. TR-30N carries this row at `20c795584`, and its integrator keeps it there. Stage 5c, moving soundness into Core Kernel I and the list lemmas into `Prelude`, goes on a branch from main after TR-30N lands, with its own core run.

## 5a. Soundness restored, through any gate

- **The general structure.** `ReRevisableBy` takes what is allowed as a relation on state and move. Re-revisable by those the standard acts on (`ReRevisable`) is its case, an `abbrev`. The obstructions are stated once on `ReRevisableBy`:
  - the failure kernel (`ReRevisableBy.not_of_failure_kernel`);
  - a lock (`ReRevisableBy.not_of_locked`);
  - silence (`ReRevisableBy.not_of_silenced`);
  - the rule-capture lock (`ReRevisableBy.not_of_ruleCapture`).

  The handoff lock (`handoff_to_none_not_reRevisable`) now holds for every gate. `ReRevisable.not_of_silenced` and `ReRevisable.change_by_actedOn` are cases. The names `ReRevisable.not_of_locked` and `ReRevisable.not_of_failure_kernel` that STAGE2 to STAGE4 cite are now `ReRevisableBy.*`; those pages stand as history.
- **`RuleHandoff` meets `only` at a gate of its own.** The rule changes only by an adoption that at least one present roster member votes yes to (`rule_kept_unless_voted`, gate `hasYesVoter`). Nobody present is silent for that gate, and nobody present is kept along every step (`nobody_present_silent`). So the protocol meets both premises of the silenced obstruction at that gate. The lock already covers that gate, as it covers every one.
- **Still not built: an acts-on silenced instance in `RuleHandoff`,** where the standard carries the roster. Its ballots have many voters and no single mover. The gate form above is what the model supports.

## 5b. In time, in `DeadlineCore`'s sense

- **The course process.** `courseProcess` revises the future and keeps the past. A state is a course and the step up to which it is fixed. A step moves to a feasible course agreeing with it so far, one step further on. Along it the past is kept (`courseProcess_keeps_past`).
- **The join.** On it, `RecoverableBy` is exactly `DeadlineCore.Recoverable` (`recoverableBy_courses_iff`). That join is close to definitional; its content is the kept past. Recoverable holds exactly before the point of no return (`recoverableBy_courses_iff_before`).
- **The sharp form.** Given a failing step, a repair from it that keeps what the standard is for exists exactly when the step comes before the point of no return (`ReRevisableBy.repairs_in_time`). What must come before the point is the step the repair starts from; the repair may finish later.

## Checks

`scratch_build.py` built `Becoming.Soundness`: 41 theorems, clean, empty axiom report. `test_theory_graph` passed: 16 OK. Not run: the core run and the full gate.

## The reader

One Opus reader read 5a and 5b without building. No soundness defect. Findings taken:
- The doubled conjunction became `nobody_present_silent`, and `rule_kept_unless_voted` stands alone.
- "In time" is stated as an iff, and the header no longer says the repair finishes before the point.
- `votedFor` became `hasYesVoter`, since one yes-voter is not a passed ballot.
- `not_of_ruleCapture` moved to the `ReRevisableBy` namespace.
- The header leads with `ReRevisableBy`, and §3b is placed and headed.
- The adoption cases go through `adoption_uses_recorded_proposal`.
- `recoverableBy_courses_iff` says why `feasible` is asked on the process side.
