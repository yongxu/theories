# Brief for the fix-and-push round after the independent read (row SY, 30 November 2026)

## What we are doing

Read `BRIEF.md` "What we are doing" and `BRIEF-6.md` (its Rules bind you unchanged, with `joined-5/` in place of `joined/`). The independent read of the pushed Lean (`BRIEF-7.md`) is back: five readers, files `review/READ-5-{Q,M,C,P,X}.md`. They found no false Lean statement, no defective wall, nothing vacuous and nothing narrowed silently. What they found is of three kinds: sentences (docstrings, module heads, lane reports) that say more or other than the Lean; citations wider than what `review/LITERATURE.md` supports; and statements that still stop short of an evident end. Ren's standing instruction applies: "a wrong statement can be two things, it can also mean that the prove is not at the end - so if you see this situations, instead of just "correct the name", push to the end, or at least, record them for later improvements".

All paths are under `/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/`.

## Your work

Take every finding of your lane's read file, and the items of `review/READ-5-X.md` assigned to your lane below. For each:

- **still short:** prove the end form the reader wrote out. If it turns out false, prove the wall and the strongest true form. If it is out of reach after honest effort or the reader marked it classical, leave the Lean as it is and record it, with the obstacle in one sentence. Where a reader says something should be "recorded as a wall, not as a later improvement", prove that wall.
- **wrong, overstated:** correct the docstring or module head to what the Lean states. If the sentence states something true and provable that the Lean does not yet say, prefer proving it over narrowing the sentence.
- **citation:** narrow the citation to what `review/LITERATURE.md` supports ("as stated in" where the source was reached secondarily; no source named where none was found). Do not look sources up yourself.
- **derive:** where a reader shows a theorem is a weaker form of a landed one, make it a call of the landed one, keeping its name and statement.

## Rules in brief

Work on your own copy: `cp -R joined-5 lanes/<lane>/joined` and edit only your lane's files there. Keep every public name and statement other files use. Never weaken a statement. Lean only through `/Users/ren/theories/tmp/round-a-1129/leanq.sh`, one run at a time, at most about 20 runs; core builds must end `unclean: []` and `with_axioms: {}`; Mathlib-side files clean, axioms of new main theorems reported. No full suite, core run, gate or `lake build`. No git command that changes anything.

## Report

The harness refuses report files from subagents. Return your report as text in your final message, at most 600 words: one line per finding (its number in the read file) with its outcome (*pushed*: new theorem and its statement in one line; *wall*; *fixed*: what the sentence now says; *derived*; *recorded*: obstacle); the final build counts and axiom reports; any public name changed. Begin with one line of counts.

## Lanes

- **Q3** (`joined-5/symmetry-ladder/{GeneratorExchange,KrausConserved,SchwarzGap}.lean`): `review/READ-5-Q.md`, all findings and its "Not counted" wording list; and `READ-5-X.md` item 3.
- **M3** (`joined-5/symmetry-ladder/{MarkovConserved,OpennessStorage,LocksAndSpread,TwoStateFlow}.lean`): `review/READ-5-M.md`, all findings.
- **C3** (`joined-5/overlay/Becoming/{CoarserSteps,RecurrentCore,ReturnInReadings}.lean`): `review/READ-5-C.md`, all findings; and `READ-5-X.md` items 5 and 6. Item 1's faithful form is to be recorded (classical), as the reader says.
- **P3** (`joined-5/overlay/Becoming/{ConjugatePairing,WeightedCourses,SymmetryLadder}.lean`, `joined-5/symmetry-ladder/ConjugateDV.lean`): `review/READ-5-P.md`, all findings; and `READ-5-X.md` items 1, 2, 4 and 7. Lane C3 edits modules that import yours in parallel: keep every name and statement they use, and include them in your core build.
