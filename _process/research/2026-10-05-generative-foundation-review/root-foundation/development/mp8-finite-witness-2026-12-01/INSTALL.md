# Row MP8: hand-over for the train

One Mathlib-side file changes, with its checker's scope text, one chapter paragraph, one regions note and one record. No core module changes, so this row asks for no core run.

## What the payload holds

Branch `claude/mp8-finite-witness-20261201` (the tips are in the row's board line).

**Commit A, on main.** It touches nothing another open row writes.
- `experiments/integrated-correction/general-framework/generative-basis/lean/internal-model/LinearInternalModel.lean`: 26 declarations added (22 theorems, 4 definitions), 60 in all (49 theorems); the 34 earlier statements byte for byte ([statements.diff](statements.diff)); one earlier proof shortened (`Generates.cyclic_minpoly_dvd`); the header and two earlier docstrings reworded.
- `…/internal-model/check_linear_internal_model.py`: the `SCOPE` string's last sentences, brought to what the file now proves. Nothing else in the checker changes.
- `theories/becoming/chapters/03-KNOWING.md`: two replacements in the paragraph under `r-a-linear-controller-generating-the-signal-carries-the-observed-exosystem-modes` and its Reading.
- `theories/becoming/results/data/regions.json`: the note of the module entry `LinearInternalModel`.
- this study folder.

**Commit B, the record's edit, stacked on row MP7's frozen tip.** Row MP7 is rewriting `theories/becoming/results/records/a-linear-controller-generating-the-signal-carries-the-observed-exosystem-modes.json` in full; this row's edit applies on top of that text and is made by `apply_edits.py CHECKOUT --only record --write`, which asserts every old value before writing anything ([edits.json](edits.json) holds the exact old and new values). If the board line names no commit B, row MP7 had not frozen when this row was handed over: run that command after row MP7's payload is in the tree. If an assertion fails, row MP7 changed a sentence this edit replaces; tell this row's owner, do not force it.

The edit: the statement's sentence marked "a two-line consequence … not stated as one theorem" is replaced by the new theorems; three laws are appended, binding the 26 new declarations; one hypothesis and one not-shown item (about other universes) are appended; two not-shown items are withdrawn as now shown; the next step keeps only Francis and Wonham's setting; the validation scope is rewritten; the proof reference's declaration list gains the 26 names; a history note. The source hash pin (`references[0].sha256`) is deliberately not touched.

## What this row ran

- The single-file compile of `LinearInternalModel.lean` against the shared Mathlib, warnings as errors: exit 0 ([payload-build.log](payload-build.log)).
- The axiom audit of the module's 68 constants: only `propext`, `Classical.choice`, `Quot.sound`.
- The statement lister on the file before and after: no earlier statement removed or changed, 26 added.
- `apply_edits.py` on copies of the chapter, the regions data and row MP7's draft of the record: every old value found once; every declaration name the record and the chapter cite exists in the file; the record's laws bind each of the file's 60 declarations once.
- On commit A's tree, in the worktree: `python3 -B -m unittest tools.research.tests.test_schema2` (16 tests, OK) and `tools.research.tests.test_theory_graph` (16 tests, OK); the link check on this folder and the chapter (448 links, 0 broken).
- Independent reads: [READ.md](READ.md).

Not run: the periphery checker, any core run, the render, the gate (its strict check on the changed source bytes included), the full suite.

## What is left to the train

1. **The periphery receipt.** Run `check_linear_internal_model.py`. Both its source and the checker's own text changed, so `linear-internal-model-verification.json` is made anew. Expect 60 declarations, 49 of them theorems, no private declaration, and no axiom beyond the three.
2. **Re-pointing.** One record pins this file's source hash: `a-linear-controller-generating-the-signal-carries-the-observed-exosystem-modes` (`references[0].sha256`, now `8ed265c12aa1…`). Move it together with the receipt. No other record pins the file.
3. **The record's validation scope** says "60 declarations, 49 of them theorems" and "its status is passed": true once step 1 has run. Check the two numbers against the receipt. Give the record a fresh `reviewed_at_utc` when it is installed.
4. **Generated pages and counted figures**: the record's `.md`, `RESULTS.md`, the Lean declaration and index pages, `lean-index.json`, and any figure that counts the periphery's declarations or theorems.

## Checks that fail on the branch until then, by design

- On commit A, the two focused tests above pass. The landed receipt and the record's pin still name the old bytes of `LinearInternalModel.lean`; whatever in the gate compares them with the file will say so until step 1 and step 2.
- After commit B, `test_schema2` is expected to report the record's proof binding: the record then cites 26 declarations the landed receipt does not hold (row MP4 met the same check for `GridFixedPoint`).
- Nothing else is expected to fail. The chapter's new sentences cite only declaration names, no new record page.

## Later, not in this row

- A form of the general-space equivalences for every universe at least the output space's (through `ULift`), if it is ever wanted; the coordinate forms already need no universe clause.
- Francis and Wonham's theorem itself (the record's next step).
