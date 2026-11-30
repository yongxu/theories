# Brief for the second independent read of row SY (30 November 2026)

## What we are doing

Read `BRIEF.md` "What we are doing" for the project and the row, then `BRIEF-7.md` in full: its seven checks, its categories and its rules (read only, no Lean runs, no edits, no git) bind you unchanged. The first read (`review/READ-5-*.md`) was followed by a fix-and-push round (`BRIEF-8.md`) in four lanes, Q3, M3, C3 and P3, whose reports are `lanes/{Q3,M3,C3,P3}/REPORT.md`. They added 81 theorems, strengthened one statement and rewrote many docstrings and module heads. The joined result is `joined-6/` (`joined-6/RESULT.md`). Nobody who did not write them has read those 81 theorems or the rewritten sentences. That is your job.

All paths are under `/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/`; `L` is `/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean`.

## Scope

Only what this round changed: every theorem a lane report names as new, pushed, a wall or derived; the strengthened `core_reach_returns`; and every docstring or module-head sentence a lane report says it fixed. To find the changed sentences, compare the file in `joined-6/` with the same file in `joined-5/` (for example with `diff`; that is reading, not running Lean). Do not re-read what the first read already passed unless a changed sentence now leans on it.

Two further checks this time:

8. **Was the first read's finding answered?** For each finding of `review/READ-5-<lane>.md` that the lane report says it fixed or pushed, check the fix says what the Lean now states and the push reaches the end form the first reader wrote out.
9. **New premises.** Where a push added a premise (for example `[DecidableEq C]` and distinct claims in `readings_iff_counted`, or a uniform pre-period in `returns_iff_reachable_of_period`), is the premise needed (is there a wall), and is it said wherever the result is told?

Write findings to the file your lane names, numbered, most serious first, each with theorem, file and line, category, what the statement says, what the claim says, and the smallest correction. End with one line on what you read and did not. If the harness refuses the write, return the full text in your final message. Final message: plain text, at most 150 words, with counts by category and the two most serious findings.

## Lanes

- **R6-math** → `review/READ-6-math.md` (Opus): lanes Q3 and M3, in `joined-6/symmetry-ladder/{GeneratorExchange,KrausConserved,SchwarzGap,MarkovConserved,OpennessStorage,LocksAndSpread,TwoStateFlow,StorageExists}.lean`. `StorageExists` had only its module head changed, by the joiner.
- **R6-core** → `review/READ-6-core.md` (Opus): lanes C3 and P3, in `joined-6/overlay/Becoming/{CoarserSteps,RecurrentCore,ReturnInReadings,WeightedCourses,SymmetryLadder,ConjugatePairing}.lean` and `joined-6/symmetry-ladder/ConjugateDV.lean`; for landed names they call (`Learning.lasso_of_held`, `Law.statesBelow_held`, `Law.revisits_from`, `Law.returns_iff_always_reachable`, `Law.pred_drawn_keeps`, `Identification.periodic_whole`, `Gluing.Cycle.walk_meets`) read only those declarations under `L/becoming/Becoming/`.
- **R6-X** → `review/READ-6-X.md` (Sonnet, a different model on purpose): only the board's paragraph on row SY that begins "**Round done (30 Nov)**" in `/Users/ren/theories/_process/BECOMING-WORKBOARD.md`. For each sentence there that says something is proved, walled or recorded, find the theorem in `joined-6/`, open its statement, and check points 1, 2, 3, 5 and 9 of the brief. Ignore everything else.
