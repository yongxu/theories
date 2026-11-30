# Brief for the push lanes of row SY (29 November 2026): pushing statements to their end

## What we are doing

Read `BRIEF.md` "What we are doing" for the project and the row. Today row SY built 17 Lean files beside the kernel (`joined/`). A statement review (`BRIEF-5.md`, `review/R1–R4.md`, `review/SWEEP.md`, `review/LITERATURE.md`) found that many true statements stop short of their end. Ren's instruction, verbatim: "a wrong statement can be two things, it can also mean that the prove is not at the end - so if you see this situations, instead of just "correct the name", push to the end, or at least, record them for later improvements". The register `review/REGISTER.md` merges the findings into 74 rows and groups the ones to push into four lanes (its section 2). You take one lane.

All paths are under `/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/`; `L` is `/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean`.

## What to read

1. `review/REGISTER.md` section 2 (your lane) and section 1 (every row your lane names, in full), and section 3 where it settles a disagreement your lane touches.
2. The review file the row came from (R1–R4) for the full end form and proof idea, and `review/LITERATURE.md` for the source when the row says [known].
3. `joined/RESULT.md` for the build commands and the `joined/oleanpath` recipe.
4. Your lane's files in `joined/`, in full.

## Rules

- **Work on your own copy.** First copy the whole `joined/` folder to `lanes/<lane>/joined/` (`cp -R`), and from then on edit only your lane's files in that copy. Rebuild the copy's `oleanpath` from your copy's builds where your files import one another (follow `joined/RESULT.md`; a Mathlib-side file that another of your files imports must be compiled to an olean in your copy's `oleanpath`). Never edit `joined/` itself, another lane's folder, or any file of the repository.
- **Keep every public name other files use.** Do not delete, rename or change the statement of a declaration that a file outside your lane imports and uses; if you move a definition, leave the old full name working (an `abbrev` or a theorem with the old name and statement that calls the new one). Within your lane, deleting a second proof is wanted where the register says *derive*: keep the name and statement, change the proof to a call.
- **Push, do not narrow.** For each item, prove the end form the register writes out. If the end form turns out false, find the counterexample, prove it as a wall, and prove the strongest true form. If it does not go through after honest effort, leave the old statement as it was and report the item as *recorded*, with the obstacle in one sentence. Never weaken an existing statement.
- Lean only through `/Users/ren/theories/tmp/round-a-1129/leanq.sh`, one run at a time, at most about 30 runs. This Mac is shared and loaded: no full suite, no core run, no gate, no `lake build`. Core modules (`joined/overlay/Becoming/*`) build with `cd L/becoming && leanq.sh env BECOMING_JOBS=1 python3 -B scratch_build.py <your copy>/overlay <the modules you changed and their importers>` and must end `unclean: []` and `with_axioms: {}`: no `simp`, `omega` or `decide` where they bring `propext`; use `rw`, `cases`, term proofs and the core's own lemmas (`Becoming.Naturals`, `CoreHelpers`). Mathlib-side files: no `sorry`, no warnings; report each new main theorem's axioms (standard three expected).
- Docstrings in plain English, with premises. A result the literature already proves cites the source as `review/LITERATURE.md` gives it, with "as stated in" if the source was reached only through a secondary page. Nothing is called Noether's theorem unless it is Baez and Fong's statement.
- No git command that changes anything.

## Report

Write `lanes/<lane>/REPORT.md`: one line per register row of your lane with its outcome (*pushed*: the new theorem name and its statement in one line; *wall*: the counterexample theorem; *derived*; *recorded*: the obstacle); then the final build counts and axiom reports; then any public name you changed and how the old one still works. Final message to the caller: plain text, at most 200 words, with the counts of pushed, wall, derived and recorded, and anything doubtful.
