# Row MP4: what the batch does with this payload

*AI-written, 30 November 2026. The payload branch is `claude/mp4-next-step-20261130`. Main `34f427007a` (train TR-30F landed) is merged into it, at the integrator's word, with `check_becoming.py`'s `CORE` list and `regions.json` taken as unions of both sides. What the row proved is told in [README.md](README.md). Below, `L` is `experiments/integrated-correction/general-framework/generative-basis/lean`.*

## On the branch already

- **Five new core modules** under `L/becoming/Becoming/`, all `Init` only: `InternalModelSufficiency`, `ConleyListed`, `TreeSubcritical`, `GridSperner`, `DescriptionPairing`. No stock module but the root `Becoming` imports them.
- **One fold into a stock module, at its owner's yes** (row MP's session, 30 November, on three conditions: every statement byte-identical, a reader who did not write it, a header that says only what is proved). `CircleAggregation` gains a section of 22 declarations before `strip_same`: the turn of a cell, the sums over cells, the gluing lemmas, `green_identity` and its flat case `flat_rectangle_sides`. `strip_same` is now a call of that flat case on a strip one column wide, and `flat_square_sides` is the flat case on the square. All 163 earlier declarations keep their statements and their order: [lanes/green/circle-statements.diff](lanes/green/circle-statements.diff) holds only the 22 added entries; it compares the statement lists that [lanes/green/statements.py](lanes/green/statements.py) prints for the file at the branch's base and for the file on the payload.
- **One proof for the stock laws of `GridFixedPoint`** (row MP2's module, this row's own; at row MP's owner's word of 30 November that one proof is right). `boundary_same_of_flat` is now a call of `CircleAggregation.flat_square_sides`. `boundary_rim` and `boundary_cell_sum` (for a near grid on at least three places, flat or not, the boundary walk is alike the sum of the cell turns) stand before the degree law, and `boundary_turns_zero_of_flat` is the flat case of `boundary_cell_sum`. All 126 earlier declarations keep their statements and their order, and two are added ([lanes/green/gridfixedpoint-statements.diff](lanes/green/gridfixedpoint-statements.diff)). No proof of `GridFixedPoint` calls the path law any more; the path law itself is unchanged.
- **One pointer in row MP's `Equilibria`** (docstring only, at its owner's ask, on the bytes TR-30F landed): beside "Sperner beyond one dimension" in its "Not here" paragraph, a clause naming `GridSperner.triangle_sperner` with its premises. The module's 143 statements are byte-identical to main's.
- **Pointers in this row's own earlier modules** (row MP2's, docstring text only, no statement or proof): the headers of `InternalModel`, `TreeThreshold`, `ConleyResolution`, `GridFixedPoint`, `DescriptionComplexity` and `Representation/PerronGap.lean` now say what the new modules prove of the items they listed as not proved, with the premises.
- **Four Mathlib-side files**, each with a `check_*.py` beside it and an entry in `periphery-manifest.json`:
  - `L/internal-model/LinearInternalModel.lean`, its own lib; it imports only Mathlib.
  - `L/representation/Representation/PerronPrimitive.lean`, a fourth root of the `Representation` lib; it imports `Representation.PerronGap` and Mathlib's `Mathlib.Algebra.Ring.GeomSum`.
  - `L/description-complexity/KolmogorovPairing.lean`, a second root of the `KolmogorovCodes` lib; it imports `KolmogorovCodes` and `Becoming.DescriptionPairing`.
  - `L/fixed-point/PlaneFixedPoint.lean`, its own lib; it imports `Becoming.GridFixedPoint` and Mathlib's topology.
- **The registration:** five root imports in `Becoming.lean` and five names in `check_becoming.py`'s `CORE`; five rows in `becoming/README.md` and one clause on Green's identity in `CircleAggregation`'s row; in `regions.json`, five core module entries, four `periphery` module entries and the records' entries; in `lean-architecture.json`, the two libs, the four modules and the layer's description; in `lakefile.toml`, the two roots and the two libs.
- **This folder:** the row's page, the dig and the brief, each lane's report, its reads, its record drafts and home drafts, its implementer's check of those drafts (`RECORDS-RETURN.md`, where the lane has one), the registry texts its implementer wrote (two package-table rows, one regions note and several docstring sentences were reworded after the assembly read; the placed files are the text that stands), the crosswalk edits where a lane has them, the build receipts, and the two reads of the assembly.

**Not on the branch: counted figures.** Board rule 10 leaves them to the batch: the core counts in `lean-architecture.json`, the periphery figures, the fronts, and every pin below.

## Checked

- **Each lane** against a frozen target: an implementer on GPT Astra; an independent statement reader on Opus; a fix pass; a confirm read. Then the reader drafted the records and home paragraphs, and the implementer checked those drafts against its Lean. Each lane's `READ-*.md` files hold the reads. Two lanes differ: lane tree2 has one read, which found it ready with one low docstring finding (that sentence was reworded and the changed area checked again in the records pass), and lane brouwer2's confirm read is in its `RECORDS-RETURN.md`.
- **The assembly**, by two Opus readers who wrote none of it ([ASSEMBLY-READ-A.md](ASSEMBLY-READ-A.md): the fold as placed, the pointers, the module headers, the registration texts and checkers; [ASSEMBLY-READ-B.md](ASSEMBLY-READ-B.md): the row's page, this file, the record drafts' paths, names, pins, limits, dependencies and evidence sentences, the crosswalk edits). Reader A found the fold's three conditions met: the 163 earlier statements byte-identical and in order, 22 added, only `strip_same`'s proof changed among the earlier ones, and every call of the chain present in the proof bodies. Their findings (three false and eight overstated sentences, and wording) are taken, as are four more wordings from a confirm read by each; the builds below were run again on the final bytes after all of it.
- **The payload build** ([payload-scratch-build.json](payload-scratch-build.json)): from the worktree, after the merge of main, with an empty overlay, thirteen modules: the five new ones, `CircleAggregation` with its importers `GridFixedPoint`, `Equilibria` and `OpenGamesOneShot`, and the four other edited core modules. `unclean` empty, all thirteen axiom reports empty. The queue compiles a module whose bytes changed and restores the others by hash from its cache; the receipt's `ran` list shows which compiled in the last run. Theorems and declarations: InternalModelSufficiency 27 / 41, ConleyListed 18 / 27, TreeSubcritical 7 / 7, GridSperner 19 / 34, DescriptionPairing 20 / 26; CircleAggregation 136 / 185 (it was 121 / 163); GridFixedPoint 75 / 128 (it was 73 / 126).
- **Generated constants** ([env-audit.log](env-audit.log)): the checker's environment audit on the five new modules, `CircleAggregation`, `GridFixedPoint`, `Equilibria` and `OpenGamesOneShot`. Every constant that depends on an axiom is a constructor's `injEq` on `propext`, which the core allows.
- **The ring.** None of the five new modules imports an instance or an application; each lane's reader checked its imports against `INSTANCES` and `APPLICATIONS`.
- **Mathlib side** ([payload-mathlib.txt](payload-mathlib.txt)): the four new files, and `Representation/PerronGap.lean` and `KolmogorovCodes.lean` again (a docstring pointer; a core import whose docstring changed), compile with warnings as errors from the worktree's paths. The four new files depend on the three standard axioms only; `PerronGap` and `KolmogorovCodes` were compiled again, not audited again. All were compiled with `lean` against private objects, not through the checkers; nothing was written into the main checkout's `.lake`.
- **Not run:** the core run, the periphery checkers, the render, the gate and the full suite. On this branch the checks that compare the tree with the core receipt and the periphery ledger fail until the batch has run, as for every Lean payload.

## Left to the batch, in order

1. **The core run** with the five modules and the fold. Expect five more core modules and five more in the closure than main has, to be read off the receipt. `GridSperner`'s finite checks over corner labels are by `decide`; the scratch build and the audit show no axiom.
2. **After the core run:** the repins to the new receipt (`EXPECTED_FROZEN_CORE_BECOMING_TREE_AUDITED` goes up by five), shared laws, proof uses, theorem connectivity, and the counted figures.
   - **Periphery.** Four new receipts: `internal-model/linear-internal-model-verification.json`, `representation/perron-primitive-verification.json`, `description-complexity/kolmogorov-pairing-verification.json`, `fixed-point/plane-fixed-point-verification.json`. Stale: `Representation.PerronGap` (its source gained a pointer) and whatever binds the changed core modules. The periphery grows by four modules, all Mathlib, all `bridges-domain`.
   - `KolmogorovPairing` needs what `KolmogorovCodes` needs: Mathlib's six Computability modules built in the main checkout. `PlaneFixedPoint` imports `Mathlib.Tactic` as a whole; if that is not wanted in a checked module, tell the row and it will narrow the imports.
3. **Install the records** from the drafts under `lanes/<lane>/record-draft*.json`: copy to `theories/becoming/results/records/<id>.json`, set `status` to `recorded-checked`, check each reference's `sha256` against the installed bytes, bind the proofs to the receipt. Every statement is within 300 characters and every validation scope within 600. Regions are in `regions.json` already. The table below lists them.

   | Lane | Source | Record id (draft file) | Region |
   |---|---|---|---|
   | imp2 | `InternalModelSufficiency.lean` | `a-model-as-a-function-of-every-held-regulator-is-an-omniscience-principle` (`record-draft-2.json`) | knowing |
   | imp2 | `InternalModelSufficiency.lean` | `a-regulator-carrying-a-model-along-its-orbit-holds-what-it-senses` (`record-draft.json`) | knowing |
   | lin | `LinearInternalModel.lean` | `a-linear-controller-generating-the-signal-carries-the-observed-exosystem-modes` (`record-draft.json`) | knowing |
   | perron2 | `PerronPrimitive.lean` | `every-kind-breeding-into-every-kind-in-k-steps-settles-at-every-step` (`record-draft.json`) | method |
   | tree2 | `TreeSubcritical.lean` | `tree-reach-below-the-threshold-falls-at-the-mean-rate-up-to-constants` (`record-draft.json`) | collective |
   | conley2 | `ConleyListed.lean` | `separating-a-propositionally-decided-equivalence-is-two-valued-unique-choice` (`record-draft-2.json`) | map |
   | conley2 | `ConleyListed.lean` | `strict-chain-recurrence-is-return-on-listed-configurations` (`record-draft.json`) | map |
   | green | `GridSperner.lean` | `tricolored-triangles-count-the-boundary-rounds-on-three-places` (`record-draft-2.json`) | knowing |
   | green | `CircleAggregation.lean` | `a-grid-rectangle-rim-is-alike-the-sum-of-its-cell-turns` (`record-draft.json`) | collective |
   | brouwer2 | `PlaneFixedPoint.lean` | `a-continuous-map-of-the-square-to-itself-fixes-some-point` (`record-draft.json`) | knowing |
   | pair | `DescriptionPairing.lean` | `prefix-free-words-weigh-at-most-one-and-one-schedule-reads-them` (`record-draft-2.json`) | knowing |
   | pair | `KolmogorovPairing.lean` | `partial-recursive-codes-have-a-universal-member-under-the-length-first-pairing` (`record-draft-3.json`) | knowing |
   | pair | `DescriptionPairing.lean` | `sound-certifiers-fall-silent-at-their-size-plus-logarithmic-terms` (`record-draft.json`) | knowing |

   **Order.** Two drafts depend on a record of this same batch: install Green's record before the Sperner one (lane green), and the core pairing record before the Mathlib-side one (lane pair). Both dependencies are in the drafts already; nothing is to be inserted at install.

   **Re-pointing.** Landed records that pin a file this payload changed: `near-aggregation-on-a-cycle` (`CircleAggregation.lean`: the fold), `sperner-on-a-line` and `where-unilateral-improvement-comes-to-rest` (`Equilibria.lean`: one docstring clause), and row MP2's seven records, whose modules gained a pointer paragraph (`InternalModel`, `TreeThreshold`, `ConleyResolution`, `GridFixedPoint`, `DescriptionComplexity`, `PerronGap`). No declaration they name changed its statement.
4. **Home paragraphs**, from `lanes/<lane>/HOME-draft.txt`; each file's head says where its paragraphs go, and gives the line edits to neighbouring paragraphs as exact old and new strings.

   | Lane | Where |
   |---|---|
   | imp2 (4 paragraphs) | 03 §12, directly after row MP2's `#r-a-held-regulator-runs-by-itself-and-the-world-is-read-off-it` and its Reading, before `#r-common-responses-across-question-languages`; one line edit in that Reading |
   | lin (2) | 03 §12, after lane imp2's paragraphs, before `#r-common-responses-across-question-languages`; one line edit in row MP2's Reading, on a sentence other than imp2's |
   | green, Sperner | 03 §6, directly after `#r-a-grid-map-nearly-fixes-some-point`; one line edit in the `#r-sperner-on-a-line` paragraph (its item 1) and one in the `#r-a-grid-map-nearly-fixes-some-point` paragraph (its item 6: the degree law's new route; **required**, since the old sentence tells a proof route that is no longer the proof) |
   | brouwer2 | 03 §6, after lane green's Sperner paragraph, before "The merge of a part kept by the rest"; one line edit in the `#r-a-grid-map-nearly-fixes-some-point` paragraph |
   | pair (3) | 03 §6, directly after row MP2's `#r-partial-recursive-codes-have-a-universal-member-with-logarithmic-overhead`, before `#r-mean-and-typical-growth-on-a-course`; two line edits, one in row MP2's core paragraph and one in its periphery paragraph |
   | conley2 (2) | 02 §2, directly after row MP2's two paragraphs at `#r-mutual-reach-told-apart-at-a-resolution`, before "Earlier modules state cases on frames"; two line edits in those paragraphs |
   | tree2 | 05 §5, after row MP2's tree paragraph and its Reading, before `#r-a-pair-tolerates-only-within-a-window` |
   | green, Green's identity | 05 §8, directly after `#r-near-aggregation-on-a-cycle`; one pointer edit in that paragraph |
   | perron2 | 08 §4, directly after row MP2's `#r-every-kind-breeding-into-every-kind-settles-with-a-gap-below-the-root`, before `#what-a-summary-keeps`; three line edits (its C1 to C3) in row MP2's paragraph and the Loops cell of 08 §8 |

   Three home drafts also name edits to landed records, each needing a history note. They are their owners' to accept; no paragraph depends on them.

   | Lane | Record (owner) | Edit |
   |---|---|---|
   | green, `landed-record-edits.json` | `a-grid-map-nearly-fixes-some-point` (row MP2) | **required**: eleven edits, to be applied in their order, for the new proof route of its two-sides law and its degree law (two laws' wording, declaration lists, the dependency on `near-aggregation-on-a-cycle`, a new dependency on Green's record, a history entry), each with its exact old value. Apply in one revision with green 4 and brouwer2 1 below, and restate the validation scope against the train's receipt |
   | green, 2 | `sperner-on-a-line` (row MP) | its first not-shown item, replaced whole: the triangle case is now proved in part. Its owner said yes, 30 November |
   | green, 4 | `a-grid-map-nearly-fixes-some-point` (row MP2, this row's own) | `next_delta`: the triangle step retired |
   | green, 5 | `near-aggregation-on-a-cycle` (row MP) | related pointer to Green's record. Its owner said yes, 30 November |
   | brouwer2, 1 | `a-grid-map-nearly-fixes-some-point` (row MP2) | its scope item: the square's fixed point is now proved on the Mathlib side |
   | brouwer2, 2 | `sperner-on-a-line` (row MP) | optional; **superseded**: it rewrites the last clause of the item that lane green's edit 2 replaces whole. Take green's and drop this one |
   | pair | `sound-certifiers-of-no-short-description-fall-silent-beyond-their-overhead` (row MP2) | named, not drafted: the first step of its `next_delta` (a self-delimiting code of the index) is now done; the record would gain the new record as related |
5. **The crosswalk.** Two lanes have a `crosswalk-edits.json`, each edit with its exact old value: lane conley2 (the attractor reading, and one more target) and lane tree2 (one sentence of `cx-dpc-transcritical` that row MP2's tree record made incomplete). Apply them once steps 3 and 4 are done.
6. **The Chinese editions**, the render, then the path-selected gate.

Steps 4 and 5 are done by this row, at the integrator's word, on the branch `claude/mp4-install-20261130`: see the next section.

## Steps 4 and 5, on `claude/mp4-install-20261130`

The branch is cut from the payload's tip. Two scripts made its changes, each asserting every exact old value before writing (`tmp/mp-round3-2026-11-30/install/install_homes.py` and `install_records.py`, in the row's git-ignored working folder). An independent reader read the result ([ASSEMBLY-READ-B.md](ASSEMBLY-READ-B.md), last section), and its findings are taken.

- **Chapters 02, 03, 05 and 08:** every home paragraph of the table above at its place, under thirteen new anchors, and the thirteen line edits of the drafts.
- **`correspondences.json`:** the three crosswalk edits (step 5).
- **Eight landed records, each with one history entry:**
  - `a-grid-map-nearly-fixes-some-point` (row MP2's): the eleven edits of `lanes/green/landed-record-edits.json`, the next step with the triangle retired, the scope item on fixed points over the reals (lane brouwer2's edit, in this row's wording, so that the item still says what the record does not show), and a restated validation scope.
  - `sperner-on-a-line` and `near-aggregation-on-a-cycle` (row MP's, at their owner's yes).
  - Five of row MP2's records, narrowed where this row answers a next step or a not-shown item, as row MP2 did for row MP's records: `a-held-regulator-runs-by-itself-and-the-world-is-read-off-it`, `mutual-reach-told-apart-at-a-resolution`, `sound-certifiers-of-no-short-description-fall-silent-beyond-their-overhead`, `partial-recursive-codes-have-a-universal-member-with-logarithmic-overhead` and `every-kind-breeding-into-every-kind-settles-with-a-gap-below-the-root`. This is the narrowing listed below under later pieces; it is done there, not owed.
  - Lane brouwer2's superseded record edit 2 is not applied.
- **Left to the train:** the sha256 pins of landed records, which it re-points with the receipt (source and receipt together): the eight records edited here pin Lean files this payload changed, and three records pin a chapter this branch changed (`exit-from-a-margin` and `capture-by-counted-choices` pin 03, `what-would-give-c` pins 08). Also the Chinese editions and the render.
- **Merge it after step 3 and before the render.** Until the thirteen records are installed and the core receipt is the train's, the branch fails exactly these checks, and no others were found: thirteen chapter links to record pages of this batch; four `related` or `dependencies` links to records of this batch (`test_schema2`: "missing or self result link"); and the receipt binding of `a-grid-map-nearly-fixes-some-point`, because the landed core receipt does not know `boundary_rim` and `boundary_cell_sum`.

## Later pieces, not claimed

The second wave and what is out of reach are on [the row's page](README.md#what-stays-unproved). Besides those:

- Nine declarations are now called by no proof outside their own group: `GridFixedPoint.loop_shift`, called by nothing, and in `CircleAggregation` the eight path helpers `ups`, `rights`, `pathEnd_append`, `pathSum_append`, `pathEnd_ups`, `pathEnd_rights`, `ups_sum` and `rights_sum`, which row MP2 added for the earlier proof of the two-sides law and which call only each other. They stay in this payload so that no landed declaration leaves with it (row MP2's landed record lists the eight helpers; `loop_shift` is in no record's declaration list once that record's edits are applied). Retiring them, with that record's reference lists, is row MP's row MP5, after this payload lands: its owner will retire the eight, and takes `loop_shift` in the same pass at this row's yes.
- The inner bound `size (w * 2 ^ size e + e) ≤ size w + size e` is proved in both `DescriptionComplexity.word'_overhead` and `DescriptionPairing.word''_overhead`; one shared lemma would do.
- Row MP2's records for the six pieces had `next_delta` and `does_not_show` items that this row answers in part (the sufficiency half, the linear form, the passage to resolution zero, the self-delimiting length code, Sperner on a triangle). They are narrowed with history notes on the install branch (the section above); the tree record needed none.
