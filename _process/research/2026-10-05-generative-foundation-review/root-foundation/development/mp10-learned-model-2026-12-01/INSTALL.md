# Row MP10: hand-over for the train

Payload branch `claude/mp10-learned-model-20261201`, cut from row MP9's payload tip `ba7d26cd46`; install branch `claude/mp10-install-20261201`, cut from row MP9's install tip `88a2bfdf69` with this payload merged in. The tips are in the row's board line. No core module changes: no core run.

## The payload

- `experiments/integrated-correction/general-framework/generative-basis/lean/internal-model/LearnedInternalModel.lean`, new: 25 declarations (20 theorems, 4 definitions, 1 abbreviation), importing `RobustInternalModel`.
- `…/internal-model/check_learned_internal_model.py`, new (from row MP9's robust checker: target, receipt, retained folder, scope text).
- Registration: `lakefile.toml` (the library `LinearInternalModel` gains the root `LearnedInternalModel`), `periphery-manifest.json`, `lean-architecture.json`, `theories/becoming/results/data/regions.json` (the module and its record).
- This study folder.

## The install (merge after step 2)

- `theories/becoming/chapters/03-KNOWING.md`: the record's paragraph, after the reading of row MP9's equivalence record ([home-paragraph.md](home-paragraph.md)).
- `_process/navigation/README-LEAD.md`: one bullet in the section on keeping something steady ([readme-bullet.md](readme-bullet.md)).

Until the record is installed the install fails the link check on exactly one link, the paragraph's link to the new record page.

## What this row ran

The three internal-model files compiled in order, warnings as errors; the audit of `LearnedInternalModel` found only `propext`, `Classical.choice` and `Quot.sound` (36 constants) ([payload-build.log](payload-build.log)). The reader's script: the 25 declarations each bound in exactly one law of the record draft, and each cited in the chapter paragraph. Links on the payload's study folder. Not run: the periphery checker, the render, the gate.

## Left to the train

1. The receipt: `check_learned_internal_model.py` (expect 25 declarations, 20 theorems, no private one, three standard axioms).
2. Install the record from [record.json](record.json) (`references[0].sha256`, `reviewed_at_utc`, `validation_scope` marked TO-BE-SET: name the receipt, the 25 declarations, this row's compile and the three reads; end it "No person has reviewed it.").
3. Merge the install branch; the counted figures; the render; the gate; the Chinese editions.
