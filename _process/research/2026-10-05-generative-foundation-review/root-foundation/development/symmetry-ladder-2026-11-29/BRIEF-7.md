# Brief for the independent read of row SY's pushed Lean (29 November 2026)

## What we are doing

Read `BRIEF.md` "What we are doing" for the project and the row. In a fifth part today, a statement review found 74 findings (`review/REGISTER.md`), and four push lanes (Q, M, C2, P) pushed statements that stopped short to their end, under Ren's instruction: "a wrong statement can be two things, it can also mean that the prove is not at the end - so if you see this situations, instead of just "correct the name", push to the end, or at least, record them for later improvements". The joined result is `joined-5/` (six core modules in `joined-5/overlay/Becoming/`, eleven Mathlib-side files in `joined-5/symmetry-ladder/`), with `joined-5/RESULT.md`. Every file compiles and the core has an empty axiom report. **No one who did not write it has read the pushed Lean.** A green build checks the proofs; it does not check that the statements say what the lanes claim, that a wall's witness meets the other premises, or that "pushed to its end" is true. That is your job.

All paths are under `/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/`. `L` is `/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean`.

## What to check, for every new or changed theorem in your scope

Your scope is listed under "Lanes" below. For each theorem the lane report names (new, pushed, wall, derived), open its statement in `joined-5/` and check:

1. **Statement against claim.** Does the Lean statement say what the lane report's one line and the docstring say, with every premise? Look for: a dropped premise; "exactly where" said of a one-way statement; a quantifier changed; a claim wider than the statement; a definition that makes the statement easier than it reads (for example a predicate defined so that the theorem is `rfl`, or a structure field that is the conclusion).
2. **Pushed to the end, really.** Compare with the end form the register row (`review/REGISTER.md`, section 1) wrote out. Was it reached, exceeded, or quietly narrowed (an extra premise, a special case, one direction)? A narrowing not reported in the lane report is a finding.
3. **Walls.** A wall shows a premise is needed. Its witness must meet **every other premise** of the theorem it is a wall for, and fail the conclusion. Check that, premise by premise. A wall whose witness fails a second premise does not show what it says.
4. **Cases and calls.** Where the report says an old theorem is now "a case" or "a call", the call table `review/scratch/calls-table-5.md` already checked the name is in the proof text. You check the meaning: is the old statement really an instance of the new one, or does the proof go through the new theorem only for a trivial part?
5. **Vacuity and substance.** Can the hypotheses be met non-trivially? Is a theorem true for a reason that makes it empty (a premise never satisfiable; a conclusion that is the premise restated)?
6. **Citations.** Where a docstring cites a source, does `review/LITERATURE.md` support that the source states this (and is "as stated in" used where the source was reached only secondarily)?
7. **Still short.** If a statement still stops short of an evident end, say so with the end form in one line (do not prove it).

## Categories

Sort each finding as: **wrong** (the statement or its claim is false as told); **overstated**; **wall defective** (the witness fails another premise, or does not fail the conclusion); **vacuous**; **narrowed silently**; **citation**; **still short**. Do not list sound theorems; give their count.

## Rules

- Read only. Do not run Lean, builds, tests or scripts that compile. Do not edit any Lean, page or report. No git command that changes anything.
- Quote the Lean signature when you cite a theorem, not the docstring. A claim that a wall is defective needs the premise it fails and why. A claim of vacuity needs the two-line reason.
- Write your findings to the file your lane names, a numbered list, most serious first, each with: theorem, file and line, category, what the statement says, what the claim says, and the smallest correction (to the statement, the docstring, or the report). End with one line on what you read and what you did not. If the harness refuses the write, return the full file text in your final message instead.
- Final message: plain text, at most 150 words, with counts by category and the two most serious findings.

## Lanes

- **RQ** → `review/READ-5-Q.md`: lane Q's new and changed theorems (`lanes/Q/REPORT.md`) in `joined-5/symmetry-ladder/{GeneratorExchange,KrausConserved,SchwarzGap,ReflectionPairing}.lean`.
- **RM** → `review/READ-5-M.md`: lane M's (`lanes/M/REPORT.md`) in `joined-5/symmetry-ladder/{MarkovConserved,OpennessStorage,LocksAndSpread,TwoStateFlow}.lean`.
- **RC** → `review/READ-5-C.md`: lane C2's (`lanes/C2/REPORT.md`) in `joined-5/overlay/Becoming/{CoarserSteps,RecurrentCore,ReturnInReadings}.lean`; for `Law.present_forgets`, `Law.returns_of_reachable`, `Identification.periodic_whole` read only those declarations under `L/becoming/Becoming/`.
- **RP** → `review/READ-5-P.md`: lane P's (`lanes/P/REPORT.md`) in `joined-5/overlay/Becoming/{ConjugatePairing,WeightedCourses,SymmetryLadder}.lean` and `joined-5/symmetry-ladder/ConjugateDV.lean`; for `Gluing.ParitySystem` and `Closed.not_entails` read only those declarations.
- **X (cross-model)** → `review/READ-5-X.md`: the headline claims only, across all four lanes, as the board row on main states them (`/Users/ren/theories/_process/BECOMING-WORKBOARD.md`, row SY, the paragraph beginning "**Pushed (29 Nov)"). For each sentence of that paragraph that says something is proved, find the theorem in `joined-5/`, open its statement, and check points 1, 2, 3 and 5 above. Ignore everything else. This lane is read by a different model on purpose: several models read the same material.
