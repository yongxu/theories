# Row MP2: what the batch does with this payload

*AI-written, 30 November 2026. The payload branch is `claude/mp2-six-pieces-20261130`, stacked on train TR-30C's landed tip `c8009f9985`, which holds row MP's modules, records and homes. What the row proved is told in [README.md](README.md). Below, `L` is `experiments/integrated-correction/general-framework/generative-basis/lean`.*

## On the branch already

- **Five new core modules** under `L/becoming/Becoming/`, all `Init` only: `InternalModel`, `ConleyResolution`, `TreeThreshold`, `GridFixedPoint`, `DescriptionComplexity`. No stock module but the root `Becoming` imports them.
- **One fold into a stock module, at its owner's yes** (row MP's session, 30 November). The lattice-path law (`pathSum`, `pathEnd`, `path_potential`, `path_independent` and twelve path lemmas, with `plus_zero_right`) moved from `GridFixedPoint` into `CircleAggregation`, after `flat_iff_potential`. The stock `stair_same_upto` is now a call of `path_potential`, so `stair_same_row_then_column` is its case by proof term. Every statement `CircleAggregation` had before is unchanged: [fold/statements.diff](fold/statements.diff) holds only added lines (146 declarations before, all found unchanged among the 163 after). The moved names are in [fold/moved.txt](fold/moved.txt).
- **Four docstring pointers in stock modules, at the same yes**, each naming what the new module proves and under which premises: `ShortDescriptions` → `DescriptionComplexity` and `KolmogorovCodes`; `ConleySplit` → `ConleyResolution`; `RequisiteVariety` → `InternalModel`; `Representation/Perron.lean` → `Representation.PerronGap`. No statement or proof changed in these four.
- **Two Mathlib-side files**, each with a `check_*.py` beside it and an entry in `periphery-manifest.json`:
  - `L/representation/Representation/PerronGap.lean`, module `Representation.PerronGap`, a third root of the `Representation` lib. It imports `Representation.Perron` and `ObservationalFidelity`.
  - `L/description-complexity/KolmogorovCodes.lean`, its own lib `KolmogorovCodes` in the `bridges-domain` package, as `DualGluing` is. It imports `Becoming.DescriptionComplexity` and `Mathlib.Computability.PartrecCode`.
- **The registration:** five root imports in `Becoming.lean` and five names in `check_becoming.py`'s `CORE`; five rows in `becoming/README.md`, and one clause on the path law in `CircleAggregation`'s row; in `regions.json`, five core module entries, two `periphery` module entries and seven record entries; in `lean-architecture.json`, the lib `KolmogorovCodes`, the two modules and the layer's description; in `lakefile.toml`, the root and the lib.
- **Four landed records narrowed, at the same yes:** `sperner-on-a-line`, `requisite-variety-and-the-held-regulator`, `short-descriptions-by-counting` and `rate-of-a-nonnegative-web-read-off-positive-profiles`. In each, the `does_not_show` item that this payload answers in part now says so and names the record that answers it, and the record has one history entry. Nothing else in them changed; their reference pins are the batch's (step 3).
- **This folder:** the row's page, the brief, the residual notes, each lane's report and confirm, the record drafts and home drafts brought to the placed bytes, one merged [crosswalk-edits.json](crosswalk-edits.json) with [apply_crosswalk_edits.py](apply_crosswalk_edits.py), the fold's evidence, and the build receipts.

**Not on the branch: counted figures.** Board rule 10 leaves them to the batch: the core counts in `lean-architecture.json` (closure 545 and core 523 there now), the periphery figures, the fronts, and every pin below.

## Checked

- **Each lane** against a frozen target: an implementer, an independent statement reader, a push pass, a second read; all six ended `ready`. Each lane's records draft had its own check; all ended `ready`.
- **The payload build** ([payload-scratch-build.json](payload-scratch-build.json)): from the worktree with an empty overlay, the five new modules, `CircleAggregation`, the three other edited core modules and the two importers of `CircleAggregation` (`Equilibria`, `OpenGamesOneShot`). A 256-module closure, `unclean` empty, all eleven axiom reports empty; the receipt is of the last run, after the reader's fixes, which ran 20 steps and reused 514. Theorems and declarations: InternalModel 47 / 66, ConleyResolution 50 / 60, TreeThreshold 78 / 96, GridFixedPoint 73 / 126, DescriptionComplexity 46 / 69; CircleAggregation 121 / 163 (it was 109 / 146).
- **Generated constants** ([env-audit.log](env-audit.log)): the checker's environment audit, run on the five new modules, `CircleAggregation`, `Equilibria` and `OpenGamesOneShot`. Four constants depend on an axiom, each a constructor's `injEq` on `propext`, which the core allows.
- **The ring.** `GridFixedPoint` first imported `Becoming.Hexagrams`, an instance-ring module, for one lemma; a scratch build does not check the ring's direction. Its `nearly_fixed_on_line` now calls the core's `rises_between` (`Population`), with the statement unchanged. None of the five imports an instance or an application.
- **Mathlib side** ([payload-mathlib.txt](payload-mathlib.txt)): `Representation/Perron.lean` (docstring only), `PerronGap` and `KolmogorovCodes` compile with no output from the worktree's paths, and depend on the three standard axioms only. They were compiled with `lean` against private objects, not through the checkers: `Representation.Perron` and Mathlib's six Computability files were compiled to a machine-local folder, and nothing was written into the main checkout's `.lake`.
- **Crosswalk:** `apply_crosswalk_edits.py` was run on copies of the branch's two files: all nine old values match, and the results have the sha256 the file records.
- **The read of the assembly** ([ASSEMBLY-READ.md](ASSEMBLY-READ.md)). The fold was read by the row's owner, who did not write it: the stock statements are unchanged and `stair_same_upto` is a call of `path_potential`. A fresh reader, who wrote none of it, read the four pointers, the registration, the two checkers' scopes, both pages, the record drafts, the four narrowed records and the crosswalk file against the Lean statements. It found nothing wrong, six overstatements (premises dropped in a sentence, and "at every size" where the Lean says `1 ≤ N`) and six small points; all were taken, and the modules were built again after them. The reader was a Sonnet session, because Opus had reached its weekly limit. A second read, by an Opus reader that row MP's session ran on the fold, the pointers and the registration ([ROW-MP-READ.md](ROW-MP-READ.md)), found the Lean side sound, one false sentence in a pointer (the core does build a universal member, for a toy family) and ten dropped premises or wordings. It arrived after the payload was merged into train TR-30E, so its fixes are on the install branch (package README rows, the Perron checker's scope) and on a text-fix branch for a later train (docstrings, regions notes, this folder's pages); that file's last section says which went where.
- **Not run:** the core run, the periphery checkers, the render, the gate and the full suite. On this branch the checks that compare the tree with the core receipt and the periphery ledger fail until the batch has run (the foundation freeze, the fronts' counted figures, the periphery ledger), as they did for row MP.

## Left to the batch, in order

1. **The core run** with the five modules and the fold. Expect core 528 and closure 550 (523 and 545 now), to be read off the receipt.
   - Three proofs in `GridFixedPoint` use `decide +kernel` (`checkNearX_ok`, `checkNearY_ok`, `checkCell_ok`), which nothing else in the stock uses. It adds no axiom (the build and the audit above confirm it), and a reader recomputed all three enumerations independently. The checker's acceptance of it is untested until this run.
2. **After the core run, as the earlier trains did it:**
   - Repin to the new receipt: the freeze file, `open-ontology/check_open_ontology.py`, `concern-emergence/check_concern_emergence.py` (`EXPECTED_FROZEN_CORE_BECOMING_TREE_AUDITED` goes from 543 to 548, five new files), the fallible-inquiry pin and the rule-nine suite's core count.
   - Shared laws, proof uses, theorem connectivity.
   - **Before the periphery run, one Mathlib build.** `KolmogorovCodes` needs six Mathlib modules that are not built in the main checkout: `Mathlib.Data.PFun`, `Mathlib.Data.Nat.PSub`, `Mathlib.Computability.Primrec.Basic`, `Mathlib.Computability.Primrec.List`, `Mathlib.Computability.Partrec` and `Mathlib.Computability.PartrecCode`. From the main checkout's `L`: `lake +leanprover/lean4:v4.30.0-rc2 build Mathlib.Computability.PartrecCode`, alone, with memory watched, and never with a bare `lake`. The row did not run it, because it writes into the shared package folder. Until it is run, `check_kolmogorov_codes.py` cannot resolve its imports. If the batch prefers not to build Mathlib modules now, take `KolmogorovCodes` out of this train (its lib, manifest entry, architecture and regions entries, its record draft `lanes/complexity/record-draft-2.json`, and the sentences that name it in `ShortDescriptions`' pointer, `DescriptionComplexity`'s header and row, and the short-descriptions record) and tell the row; the core module does not depend on it.
   - **Periphery receipts.** Two new: `representation/perron-gap-verification.json` and `description-complexity/kolmogorov-codes-verification.json`. `Representation.Perron`'s is stale (its source gained the pointer). The periphery becomes 35 modules, 33 of them Mathlib and 12 `bridges-domain` (33, 31 and 10 now). Set the periphery figures where the earlier trains set them, once `--check-stale` ends at 35 fresh.
   - The counted figures on the fronts and in `lean-architecture.json`, from the receipt.
3. **Install the seven records** from the drafts, as for row MP: copy to `theories/becoming/results/records/<id>.json`, set `status` to `recorded-checked`, check each reference's `sha256` against the installed bytes, bind the proofs to the receipt. No id collides with an existing record. Regions are in `regions.json` already.

   | Lane | Modules | Record id (draft file) | Region |
   |---|---|---|---|
   | imp | `InternalModel` | `a-held-regulator-runs-by-itself-and-the-world-is-read-off-it` (`record-draft.json`) | knowing |
   | conley | `ConleyResolution` | `mutual-reach-told-apart-at-a-resolution` | map |
   | tree | `TreeThreshold` | `tree-reach-keeps-a-floor-exactly-where-kept-outweighs-dropped` | collective |
   | brouwer | `GridFixedPoint`, and the path law in `CircleAggregation` | `a-grid-map-nearly-fixes-some-point` | knowing |
   | complexity | `DescriptionComplexity` | `sound-certifiers-of-no-short-description-fall-silent-beyond-their-overhead` | knowing |
   | complexity | `KolmogorovCodes` | `partial-recursive-codes-have-a-universal-member-with-logarithmic-overhead` (`record-draft-2.json`) | knowing |
   | perron | `Representation.PerronGap` | `every-kind-breeding-into-every-kind-settles-with-a-gap-below-the-root` | method |

   **Re-pointing.** Five landed records pin a stock file this payload changed, one each: `near-aggregation-on-a-cycle` (`CircleAggregation.lean`), `short-descriptions-by-counting` (`ShortDescriptions.lean`), `falling-exactly-off-what-returns` (`ConleySplit.lean`), `requisite-variety-and-the-held-regulator` (`RequisiteVariety.lean`) and `rate-of-a-nonnegative-web-read-off-positive-profiles` (`Representation/Perron.lean`). Their declarations are all still there with their statements unchanged; the batch's re-pointing pass reads them at the new bytes.
4. **Home paragraphs**, from `lanes/<lane>/HOME-draft.txt`; each file's head says where its paragraph goes and why. Every placement anchor is row MP's and is on the train tip.

   | Lane | Where |
   |---|---|
   | imp | 03 §12, after `#r-requisite-variety-and-the-held-regulator` and its Reading, before `#r-common-responses-across-question-languages` |
   | brouwer | 03 §6, directly after `#r-sperner-on-a-line` |
   | complexity (2) | 03 §6, directly after `#r-short-descriptions-by-counting` |
   | conley (2) | 02 §2, after the two paragraphs at `#r-falling-exactly-off-what-returns`, before "Earlier modules state cases on frames" |
   | tree | 05 §5, after `#r-rising-events-hold-together`, before `#r-a-pair-tolerates-only-within-a-window` |
   | perron | 08 §4, after `#r-rate-of-a-nonnegative-web-read-off-positive-profiles`, before `#what-a-summary-keeps`; with its line edits B1 to B3 on row MP's installed paragraph and table cell |
5. **The crosswalk.** Apply [crosswalk-edits.json](crosswalk-edits.json) once steps 3 and 4 are done: `python3 -B apply_crosswalk_edits.py` checks against copies, and with `--in-place` checks again and writes.
6. **The Chinese editions**, the render, then the path-selected gate.

The row can do steps 4 and 5 on a branch cut from the train's tip once the records are installed, as row MP did for TR-30C; say the word.

## Later pieces, not claimed

The next step for each of the six is listed on [the row's page](README.md#what-stays-unproved-the-next-step). Besides those:

- `RequisiteVariety.unreturning_needs_unlisted_agent` as a call of `InternalModel.listed_world_eventually_periodic`. It is an `example` now, because the general law stands on `Blanket` structures defined above the stock law; the fold would move it below.
- The tree as one of `WebEnsembles`' kept-link webs, and its subtree failures as the equality case of `Correlation.harris`: recognitions, not theorems.
- `ShareMixing.pool_gap` as a case of `PerronGap.spread_step`: a recognition; the two measure spread differently.
- `Mathlib.Computability` built in the main checkout would also allow the bridge from the core's `size` to `Nat.size`.

## Told to other rows

- **Row MP:** asked for, and given, a yes to the fold, the four pointers and the four records' narrowing, under three conditions: statements byte-identical, an independent reader, pointers that name their premises.
- **Row KP** (the kernel page): not yet told where these six sit among the kernel's laws. By the row's reading: `InternalModel` and `TreeThreshold` call stock laws and add no kernel law; `ConleyResolution`'s separation is a case of counting on a list; `GridFixedPoint` is a case of the path law, now in `CircleAggregation`; `DescriptionComplexity` is a case of pigeonhole with a diagonal argument beside it.
