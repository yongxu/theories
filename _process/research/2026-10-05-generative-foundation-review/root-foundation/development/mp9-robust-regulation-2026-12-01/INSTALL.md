# Row MP9: hand-over for the train

Branch `claude/mp9-robust-regulation-20261201`, stacked on row MP8's commit `834d68b7ef` (row MP8's payload rides with it). The tips are in the row's board line. No core module changes, so this row asks for no core run.

## Commit P, the payload

- `experiments/integrated-correction/general-framework/generative-basis/lean/internal-model/RobustInternalModel.lean`, new: 61 declarations (49 theorems, 12 definitions and structures), importing `LinearInternalModel`.
- `…/internal-model/LinearInternalModel.lean`: 15 declarations added (75 in all, 64 theorems); the 60 earlier statements unchanged (compared as whole statement texts).
- `…/internal-model/check_robust_internal_model.py`, new (from the linear checker: target, receipt, retained folder, scope text). `…/check_linear_internal_model.py`: its scope text's last sentences.
- Registration: `lakefile.toml` (the library `LinearInternalModel` gains the root `RobustInternalModel`), `periphery-manifest.json` (an entry after `LinearInternalModel`'s, its record the necessity record), `lean-architecture.json` (the module in `bridges-domain`, and its description), `theories/becoming/results/data/regions.json` (the module and the two new records).
- `theories/becoming/chapters/03-KNOWING.md`: one sentence in the linear record's paragraph (the universe forms; it cites declarations only).
- This study folder.

## Commit I, the install (merge it after step 3 below, before the render)

- `theories/becoming/chapters/03-KNOWING.md`: the two new records' paragraphs, with their readings, after the linear record's reading ([home-paragraphs.md](home-paragraphs.md)), and one sentence in that reading pointing to them (`edits-linear.json`, `home[1]`).
- `_process/navigation/README-LEAD.md`: the section "Some wisdoms, each with its proof and its limit" ([readme-section.md](readme-section.md)), which Ren asked for ("put them, or others that are important like this, also in a good to read place on readme"). `README.md` is generated from it at the render.

Commit I is on its own branch, `claude/mp9-install-20261201`, cut from this payload's tip. Until the two records are installed it fails the link check on exactly two links, the chapter paragraphs' `[record]` links to the two new record pages; the README section's links and the readings' links between the paragraphs resolve.

## What this row ran

- Each implementer round rebuilt by this session; the final pair compiled together, the robust module against the final linear module, warnings as errors; the audit found only `propext`, `Classical.choice` and `Quot.sound` (83 constants in `LinearInternalModel`, 120 in `RobustInternalModel`) ([payload-build.log](payload-build.log)).
- Binding checks by script: the 61 declarations of `RobustInternalModel` are each bound in exactly one law of the two record drafts; the 75 of `LinearInternalModel` each in exactly one law of the linear record after both rows' edits (tried on row MP7's draft of it).
- On commit P's tree, with main `48ed9fba8b` merged in: `test_schema2` (16 tests, OK), `test_theory_graph` and `test_periphery_driver` (30 tests, OK), the link check on this folder, row MP8's and chapter 03 (469 links, 0 broken).
- Independent reads: [READ.md](READ.md).

Not run: the periphery checkers, the render, the gate, the full suite.

## What is left to the train

1. **Receipts.** `check_robust_internal_model.py` (new receipt `robust-internal-model-verification.json`) and `check_linear_internal_model.py` (a new receipt: source and checker text changed). Expect 61 declarations, 49 theorems in the first; 75 and 64 in the second; no private declaration; only the three standard axioms.
2. **The counted figures** that count periphery modules or declarations (the periphery is one module larger).
3. **Install the two records** from [record-necessity.json](record-necessity.json) and [record-equivalence.json](record-equivalence.json): set `references[0].sha256` to the source hash of `RobustInternalModel.lean`, `reviewed_at_utc`, the `validation_scope` (both say "TO-BE-SET by the coordinator": name the receipt, its status, the 61 declarations, and this row's compile and reads), the status and proof bindings as for any installed record.
4. **Merge commit I.**
5. **The linear record's edit**, which waits on row MP7's frozen tip (row MP7 rewrites that record in full): first row MP8's (`mp8-finite-witness-2026-12-01/apply_edits.py CHECKOUT --only record --write`), then this row's (`apply_edits_linear.py CHECKOUT --only record --write`). Both scripts assert every old value before writing; if one fails, tell this row's owner and do not force it. Then re-point that record's source hash with its new receipt.
6. **The render** (README.md from the lead), the gate, and the Chinese editions (the Chinese README has no counterpart of the new section).

## Later, not in this row

- Advance where the Lean stops: how a system comes to carry the model (Ren: "for where the lean stops, i think can also be advanced"). A next row.
- Francis and Wonham's own setting, a synthesis theorem, invariant factors (the records' next steps).
