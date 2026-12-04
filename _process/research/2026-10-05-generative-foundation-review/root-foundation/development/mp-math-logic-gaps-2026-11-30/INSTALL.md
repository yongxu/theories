# Row MP: what the batch does with this payload

> **Branch `claude/math-logic-gaps-20261130-b`, above the frozen tip `6fed34f0e5`.** It adds one edit, at row PL's word: the landed record `unread-mass-and-singletons` names `FreeMass.half_given_blind`, which `FreeMass.unread_bit` now calls. Law 3 gains one sentence and the declaration, the FreeMass reference is read at the folded bytes, and the record gains a history note. Take this branch; it contains the frozen tip unchanged.

*AI-written, 30 November 2026. The payload branch is `claude/math-logic-gaps-20261130`, cut at the train TR-30N tip `f76e223f1`, which already holds row WD's `ArrowAggregation` and row PL's `FreeMass`, `UnseenOnAverage` and `SurvivingDraws`. What the row proved is told in [README.md](README.md).*

**On the branch already:**
- 27 new core modules under `Becoming/`, all `Init` only. They are the 26 of the lanes plus `Unilateral`, which the training fold set below `Training` (see the record table for which lane holds which).
- The three Mathlib-side files, placed and wired by the register step:
  - `L/warning/FoldBifurcation.lean`, a root of the `SlowingDown` lib;
  - `L/representation/Representation/Perron.lean`, module `Representation.Perron`, a root of the `Representation` lib;
  - `L/consequence-duality/DualGluing.lean`, its own lib `DualGluing`.

  Here `L` is `experiments/integrated-correction/general-framework/generative-basis/lean`. Each file has a `check_*.py` beside it and an entry in `periphery-manifest.json`. Their bytes are the lanes' (sha256 `fe3c4de3…fafba8c`, `4674c4b0…edee6d0e`, `6ce72a9d…6f852a6`), except that the readers' fix reworded one docstring of `Perron.lean` (now `63cdfcfe…08d1827`).
- Folds into 18 stock modules. No stock statement changed (name, binders and elaborated type, checked against the train tip by a reader): proofs changed, declarations were added or moved with their statements, and docstrings now point to the new laws. Each fold does owed items of the lanes' `REGISTER.md` files, each marked there under "Payload status":
  - **gluing:** Gluing's parity laws (`ParitySystem.contradicts_noGlobal`, `met_le`, `mixture_le`, `global_or_contradicts`) are proved by the general laws of `LinearGluing` and `FieldElimination`. The Boolean bridge moved from `LinearGluingCases` into `Gluing`, and the `_of_linear` and `_of_field` copies were deleted. `World.conserves_difunctional` (`WorldRepresentation`) took the general proof, and its `_of_exchange` copy was deleted.
  - **undominated:** `exists_undominated` (`Decidedness`) is proved by the acyclic-choice law, which moved there from `RightsAndUnanimity`. The moved helper is named `WeaklyDecided.decided_not_not`, beside the stock `Decided.weakly`.
  - **yan:** `yan_of_line` moved into `GrammarMap`, and `ProcessRepresentation.run_yan` is its call.
  - **edge:** `below_closed` and `kept_below_iff` moved from `Hysteresis` into `Viability`. `OpenComposition`'s one-step certificate now calls `Viability.below_closed`. `falls_at_most` and `regime_not_before` moved into `RegimeMargin`, and `RegimeMargin.not_before` is their case `Y = 0`.
  - **training:**
    - `Unilateral` holds `Improves`, `Equilibrium`, `byPay`, `BetterResponse` and `rests_iff_equilibrium`, in namespace `Becoming.Equilibria`. `Training.LocalSearch.rests_iff` is their one-member case.
    - `Equilibria` gained the two-player exact-potential criterion as a case of `CircleAggregation.flat_iff_potential` (`exact_potential_iff_flat`, `exact_potential_iff_cycles`).
  - **freemass:** `FreeMass.unread_bit` is proved by two calls of `FreeMass.half_given_blind`. That law moved into `FreeMass` from `NoFreeSearch`, with `unread_of_blind` and `half_given_unread_head`, and `NoFreeSearch.unread_bit_from_half` was deleted.
  - **horizon:** the Markov calibration at one process moved from `RobustReading` into `Horizon` as `Sequences.refutable_passes_iff_markov`. Horizon's `refutable_passes_iff_markov` and `Verification.verifiable_compl_refutable_markov` call it.
  - **pooling:** `SelectionLevels.among_for_of_rises` is the factor-one case of `among_for_of_rises_sized`, which moved from `PooledSelection` with `means_by_one` and `means_lt_iff_among`. `ConditionalWeights.Share.Same.trans` moved from `PooledShares`.
  - **conley:** `BalanceRegions` gained the counting laws at every universe, `Continuity.count_le_of_imp` and `count_lt_of_imp`. Its stock `count_le_count` and `count_lt_count` keep `R : Type` and are proved as their calls, and `ConleySplit` calls the general laws in place of its own `count_lt` and `count_mono`. (The fold first lifted the stock laws' universe, which changed their elaborated types; the readers' fix put the statements back.) `searchFrom_first` moved into `Onward`.
  - **docs:** `Optimum`'s drawers-in-turn paragraph cites the existence law of `PerfectInTurn`. `ReadingLoop`'s Conant–Ashby sentence points to `RequisiteVariety.model_of_held`.
  - **From the joint, before the folds:** `OpenGamesOneShot.pennies_no_pureNash` is a case of `Equilibria.MatchingPennies.no_equilibrium`.
  - **Pages:** `theories/becoming/review/LOGIC.md` L-09 now says that both one-step corollaries are stated.
  - **Uncalled after the folds,** kept because a fold deletes no stock declaration: in `Gluing`, the two-valued elimination's steps (`ParityConstraint.add`, `value_add`, `eliminate`, `counts_after`, `eliminate_counts`, `met_after`, `pulled`, `pull_back`, `addParity_solve`, `addParity_cancel`), the old bound's steps (`count_le_length`, `met_step`, `even_le_of_odd`) and `ParitySystem.lift_selection`; in `RegimeMargin`, `orbit_ge`. Each header says so. Deleting them, with those header sentences and `FieldElimination`'s pointer, is the integrator's at landing (rule 4).
- The registration, made by the register step on this branch and completed by the readers' fixes:
  - 27 root imports in `Becoming.lean` and 27 names in `check_becoming.py`'s `CORE`;
  - 27 rows in `becoming/README.md`, and in `theories/becoming/results/data/regions.json` 27 core module entries, 3 `periphery` module entries (`Representation.Perron`, `FoldBifurcation`, `DualGluing`) and the 25 records' entries, each record's region its home chapter's (table in step 3);
  - in `lean-architecture.json`, the counts (closure 525, core 504) and the three Mathlib modules;
  - the lake libs and `periphery-manifest.json` entries above. `DualGluing` has its own lib in the `bridges-domain` package `BecomingBridges`, as the active bridges do, with a manifest entry and a `module_checker` checker; its folder's older neighbours (`ConsequenceDuality`, `DualityBridges`, `DualityLifting`, `TrackBKrylovBridge`) stay outside the manifest with their standalone checkers, and joining them is not this payload's;
  - **Not on the branch: the periphery figures.** The three entries make the periphery 33 modules (31 Mathlib, 2 not), 10 of them `bridges-domain`. The pages and pins that state the figure still say 30. Until the batch runs the periphery receipts, "33/33 fresh" would be false, and board rule 10 gives counted figures to the batch. So this branch leaves them as they were. The batch sets them in step 2, after the receipts. The places are:
    - `_process/FOUNDATION-FREEZE-v1.json` (`tier_b`) and its `.md` row;
    - the two asserts in `tools/research/tests/test_foundation_freeze.py`;
    - `MAP.md` and `_process/DIRECTION.md`;
    - the hand-written fronts `CANONICAL-MAP`, `ALIGNMENT-FOUNDATION` and `HUMAN-AUDIT-GUIDE`, with their Chinese editions.
    `README.md`, `README.zh.md` and `_process/BRIEF.md` are rendered from `{{periphery:total}}`. A diff of the figure edits, made and then withdrawn on this branch, is machine-local at `tmp/math-logic-gaps-2026-11-30/reverted-counts/counts.diff`.
- This folder:
  - The row's page ([README.md](README.md)), its brief, freeze, lanes, owed and residual notes.
  - For each building lane under [`lanes/`](lanes/): the scout and critic, the build, read, push, check, finish and confirm results, the records draft and check, the register, the record drafts and the home drafts. The two study lanes, `handover` and `teleosemantics`, hold a scout and a critic only.
  - The lanes' Lean helpers (listers and receipt modules) as `.lean.txt`, at the bytes their lanes ran them on. Three name declarations the folds moved or deleted and no longer compile against the payload (`SheafLister`, `PrintUses`, `LobLister`); they are history, not payload code. The lane results (`*-RESULT.json`) likewise keep the names and counts of their day.
  - The scratch-build receipts: the joint build and the base build from before the folds, and the payload's own, [`payload-scratch-build.json`](payload-scratch-build.json) (the 45 modules from the worktree) and [`payload-mathlib.txt`](payload-mathlib.txt) (the Mathlib-side compiles).
  - [`crosswalk-edits.json`](crosswalk-edits.json) and [`apply_crosswalk_edits.py`](apply_crosswalk_edits.py).
  - The module sources and the stacked copies of WD and PL are not here, since the packages hold them.

The record drafts and home drafts were brought to the payload in the readers' fix pass: every declaration the folds moved or deleted is re-pointed (the table in step 3), each reference sits on the file that holds its declarations, every `sha256` is pinned to the payload's bytes, and the counts in the changed validation scopes are the payload build's.

**Checked:**
- **Each lane** passed through a read-only scout and an independent critic before freezing, then an implementer, an independent statement reader, a push pass, a second reader, a finishing fix and a light confirm. All 16 building lanes ended at the confirm with nothing unhandled. Bifurcation's two remaining items and every other confirm nit were fixed by hand ([RESIDUAL.md](RESIDUAL.md)). Each lane's records draft had an independent check, and all 16 ended `ready`.
- **Scratch builds** (`unclean` empty and every axiom report empty, unless stated otherwise):
  - The joint scratch build of the 26 modules with the four stacked ones, against main before the train ([`joint-scratch-build.json`](joint-scratch-build.json)): 30 modules, 1,363 theorems.
  - The 26 against the train tip ([`base-scratch-build.json`](base-scratch-build.json)): 1,263 theorems and 1,720 declarations.
  - **Fold builds.** Each fold had one scratch build of its modules and their importers, on top of that base: conley (6 audited), docs (9), freemass (3), gluing (10), horizon (11), pooling (12), training (4), undominated (7) and yan (10). The receipts are in `tmp/math-logic-gaps-2026-11-30/folds/<fold>/`.
  - **The edge fold has no build receipt.** Its run's output is empty.
  - **The register step's joint build** of the installed tree covered the 27 modules, the 18 folded stock modules and every direct importer of those.
    - Its first run stopped at `OpenComposition`: the edge fold's new call left a placeholder that Lean could not synthesize.
    - The register step added type ascriptions to that proof term (the statement is unchanged).
    - The rerun exited 0: a 359-module closure and 117 modules audited, with 6,866 theorems.
    - The 27 new modules hold 1,237 theorems and 1,693 declarations.
  - The receipts of the fold builds and the register build are machine-local, in the row's study folder `tmp/math-logic-gaps-2026-11-30/` (`folds/<fold>/`, `register/`); they are not on the branch.
  - **The payload build** ([`payload-scratch-build.json`](payload-scratch-build.json)): from the worktree with an empty overlay, the 27 new and 18 folded modules, a 280-module closure, `unclean` empty and all 45 axiom reports empty. It was rerun after the readers' fixes, which recompiled what they touched and everything above it in the closure (590 steps, then 4 for the last docstring): the 27 new modules hold 1,237 theorems and 1,693 declarations, the 18 stock modules 1,675 and 2,254 (`BalanceRegions` gained the two counting laws). The stock modules' importers outside the 45 were not rebuilt after the fix pass; its stock edits add declarations, rename one new declaration (`WeaklyDecided.decided_not_not`, used only in `Decidedness`) and change docstrings, and no other core module declares the added names.
- **Mathlib side** ([`payload-mathlib.txt`](payload-mathlib.txt)). The three files compiled with no output from the main checkout (`lake +leanprover/lean4:v4.30.0-rc2 env lean`), at 04:02 before the train, at 13:09 as placed and at 13:15 from the worktree's paths. After the readers' fixes, `Representation/Perron.lean` and the stock `Representation.lean` (docstrings only) compiled again with no output. Each compile is against the main checkout's oleans, so `FoldBifurcation` was not checked against the folded `RegimeMargin`; the batch's periphery run does that.
- **Front tests.** With the periphery figures left at 30, `test_front_consistency`'s `test_periphery_ledger` and `test_no_stale_counts`, and `test_foundation_freeze`, fail on this branch until the batch sets the figures (step 2). They passed on the worktree when the figures were set; that edit was withdrawn as the batch's.
- **Crosswalk.** `apply_crosswalk_edits.py` applied all 89 edits to copies of the train tip's two files:
  - every old value and list length matched;
  - every raw-text and substring conversion agreed with its path form;
  - both results parse, and they match the recorded sha256, with and without the optional edits.
- **Not run:** the core run, the render, the gate and the full suite.

**Left to the batch, in order:**
1. **The core run** with the 27 modules and the folds (`check_becoming.py`, gate step "core run").
2. **After the core run, as train TR-30N did it** (its commit `5ccd8f27b`):
   - **Repin to the new core receipt:** `core_receipt_utc` and `expected_core_receipt_utc` in `_process/FOUNDATION-FREEZE-v1.json`; `EXPECTED_FROZEN_CORE_RECEIPT_SHA256` in `open-ontology/check_open_ontology.py`; `EXPECTED_CORE_RECEIPT_UTC`, `EXPECTED_CORE_RECEIPT_SHA256` and `EXPECTED_FROZEN_CORE_BECOMING_TREE_AUDITED` in `concern-emergence/check_concern_emergence.py` (the last one up by one for each new core file, so by 27 from 496, as the receipt confirms). Then run `check_fallible_inquiry.py` and repin its utc and sha in `check_concern_emergence.py` before ConcernEmergence's run.
   - **The periphery figures** (33 modules, 31 Mathlib, 10 `bridges-domain`), once the periphery receipts below are fresh, in the places listed under "Not on the branch" above.
   - **The counted figures** (closure, core, theorems, declarations, receipt) on `_process/DIRECTION.md`, `CANONICAL-MAP`, `ALIGNMENT-FOUNDATION` and `HUMAN-AUDIT-GUIDE` (English and Chinese), `chapters/08-METHOD.md` §3 and `lean-architecture.json`, from the receipt; the README counts are rendered.
   - **Shared laws:** `tools/research/shared_laws.py` (gate step "shared laws"), then commit `shared-laws.json`.
   - **The periphery receipts.** `check_periphery.py --check-stale` reports 31 of 33 to run: the three new ones (`representation/perron-verification.json`, `warning/fold-bifurcation-verification.json`, `consequence-duality/dual-gluing-verification.json`) and 28 of the 30 existing ones, stale because the folds changed core modules they bind (only `FiniteProbKrylov` and `InterfaceBits` are fresh). Run `check_periphery.py --stale-only`; then, for the receipt circle between OperationalSpace and GenerativeViability, rerun `--module OperationalSpace --module UniversalKernel --module GenerativeViability`; then rerun the four packages whose receipts carried tamper evidence (`GenerativeViability`, `ScaleIrreducibility`, `OpenOntology`, `ConcernEmergence`) directly with `-O … --with-tampers`, and compare `tampers_checked` against main. `--check-stale` must end at 33 fresh, which the freeze check and `test_foundation_freeze` require.
   - **Proof uses:** `tools/research/proof_uses.py` (gate step "proof uses"), which regenerates the lanes' and the folded modules' files; none is edited by hand.
3. **Install the 25 records.** For each draft:
   - copy it to `theories/becoming/results/records/<id>.json`, and set `status` to `recorded-checked`;
   - check every reference's `sha256` against the installed bytes: the fix pass pinned them all to the payload's bytes and put each moved declaration on the stock file that now holds it, so a mismatch means the bytes changed after this page;
   - bind the proofs to the receipt.

   No id collides with an existing record. Each record's region is already in `regions.json`: `knowing` for the 03 homes, `map` for the 02 homes, `life` for the 04 homes, `method` for `rate-of-a-nonnegative-web-read-off-positive-profiles` (08), `collective` for the 05 homes, `significance` for `two-person-rankings-under-comparability` (07) and `root` for `meaningful-statements-by-scale-type` (01), as `test_theory_graph` requires.

   | Lane | Modules | Record ids (draft file) |
   |---|---|---|
   | lob | `LobFrame`, `LobDerivability`, `ModalAgents` | `lob-axiom-where-every-branch-ends` (`record-draft.json`), `self-trust-only-for-what-is-proved` (`-2`) |
   | social-choice | `StrategyProof`, `RightsAndUnanimity` | `strategy-proof-choice-has-a-dictator`, `pareto-and-two-spheres-cycle` (`-2`) |
   | measurement | `ScaleTypes`, `LevelComparability` | `two-person-rankings-under-comparability`, `meaningful-statements-by-scale-type` (`-2`) |
   | simpson | `PooledShares`, `PooledSelection` | `stratum-comparisons-kept-or-turned-by-pooling`, `selection-among-means-under-a-reversal-in-rates` (`-2`) |
   | equilibria | `Equilibria`, `Unilateral` | `where-unilateral-improvement-comes-to-rest` (`record-draft.json`), `sperner-on-a-line` (`record-draft-sperner-on-a-line.json`) |
   | variety | `RequisiteVariety` | `requisite-variety-and-the-held-regulator` |
   | perron | `ShareMixing`; `Representation.Perron` | `two-kinds-breeding-into-each-other-forget-their-start`, `rate-of-a-nonnegative-web-read-off-positive-profiles` (`-2`) |
   | bifurcation | `Hysteresis`; `FoldBifurcation` | `two-thresholds-on-the-draw-axis`, `fold-rests-and-passage` (one file, a list of two) |
   | percolation | `Correlation`, `WebEnsembles` | `rising-events-hold-together` |
   | open-games | `OpenGames`, `OpenGamesOneShot`, `PerfectInTurn` | `equilibria-of-composed-open-games`, `perfect-profiles-of-drawers-in-turn-exist` (`-2`) |
   | robustness | `RobustReading` | `one-reading-whichever-model-holds` |
   | kolmogorov | `ShortDescriptions` | `short-descriptions-by-counting` |
   | sheaf | `LinearGluing`, `FieldElimination`, `LinearGluingCases`; `DualGluing` | `gluing-over-any-amounts`, `gluing-by-dual-witnesses` (one file, a list of two) |
   | chichilnisky | `CircleAggregation` | `near-aggregation-on-a-cycle` |
   | conley | `ConleySplit` | `falling-exactly-off-what-returns` |
   | nofreesearch | `NoFreeSearch` | `fresh-search-sees-every-course-alike` |

   **Names the folds moved.** The joint overlay held these declarations where the left column says. The fix pass re-pointed the record drafts and home drafts to the right column; the table is kept for anything else that cites the old names (the lanes' result files, listers and other rows' notes):

   | Named in the drafts | Now |
   |---|---|
   | `Hysteresis.below_closed`, `kept_below_iff` | `Viability.below_closed`, `Viability.kept_below_iff` |
   | `Hysteresis.falls_at_most`, `regime_not_before` | `RegimeMargin.falls_at_most`, `RegimeMargin.regime_not_before` |
   | `Equilibria.Improves`, `Equilibrium`, `byPay`, `BetterResponse`, `rests_iff_equilibrium` | the same names, in `Unilateral.lean` |
   | `LobFrame.yan_of_line` | `Becoming.yan_of_line` (`GrammarMap`) |
   | `NoFreeSearch.unread_of_blind`, `half_given_unread_head`, `half_given_blind` | `FreeMass.` with the same names |
   | `NoFreeSearch.unread_bit_from_half` | deleted: `FreeMass.unread_bit`'s own proof calls `half_given_blind` |
   | `PooledSelection.among_for_of_rises_sized`, `means_by_one`, `means_lt_iff_among` | `SelectionLevels.` with the same names |
   | `RightsAndUnanimity.Among`, `among_sub`, `undominated_or_bettered`, `undominated_or_chain`, `reach_of_chain`, `exists_undominated_of_acyclic`, `among_closed`, `acyclic_of_transitive` | `Becoming.` with the same names (`Decidedness`) |
   | `RightsAndUnanimity.decided_not_not` | `Becoming.WeaklyDecided.decided_not_not` (`Decidedness`) |
   | `RobustReading.refutable_passes_at_sequences_iff_markov` | `Sequences.refutable_passes_iff_markov` (`Horizon`) |
   | `ParitySystem.toLinear`, `toLinear_value`, `toLinear_support`, `toLinear_met`, `toLinear_contradicts`, `trueEntries`, `trueEntries_sum`, `trueEntries_sub` | the same names, in `Gluing.lean` |
   | `ParitySystem.contradicts_noGlobal_of_linear`, `global_or_contradicts_of_field`, `met_le_of_linear`, `mixture_le_of_linear` | deleted: `ParitySystem.contradicts_noGlobal`, `global_or_contradicts`, `met_le`, `mixture_le` carry their proofs |
   | `World.conserves_difunctional_of_exchange` | deleted: `World.conserves_difunctional` |
   | `ConleySplit.count_mono`, `count_lt` (the lane's local copies) | deleted: `Continuity.count_le_of_imp`, `Continuity.count_lt_of_imp` (`BalanceRegions`) |
   | `ConleySplit.searchFrom_first` | `Onward.searchFrom_first` |
   | `ConditionalWeights.Share.Same.trans`, in `PooledShares.lean` | the same name, in `ConditionalWeights.lean` |

4. **Home paragraphs**, from `lanes/<lane>/HOME-draft*.txt`. Every placement anchor exists on the train tip.

   | Lane | Where the paragraph goes |
   |---|---|
   | lob | 03 §6, after `#r-revision-with-an-undecided-value`, before `#r-claims-shown-in-context`: `#r-self-trust-only-for-what-is-proved`, then `#r-lob-axiom-where-every-branch-ends` |
   | sheaf, equilibria (2) | 03 §6, after `#r-gluing-under-parity`, before "The merge of a part kept by the rest": `#r-gluing-over-any-amounts`, `#r-gluing-by-dual-witnesses`, then `#r-sperner-on-a-line` (an order the drafts leave open) |
   | kolmogorov | 03 §6, after `#r-typicality-by-counting`, before `#r-conditioning-by-restriction` |
   | simpson (1), percolation pointer | 03 §6, after the **Reading** [D45] paragraph after `#r-conditioning-by-restriction`, before `#r-free-energy-bounds-surprisal`: simpson's paragraph, then percolation's optional one-line pointer |
   | nofreesearch | 03 §6, after `#r-unread-mass-and-singletons`, before `#r-survival-under-independent-draws` |
   | robustness | 03 §9, "Evidence and its limits", after `#r-fallible-witness-diagnosability`, before the table opening at `#r-certificates-sound-and-available` |
   | bifurcation (2) | 03 §10, after `#r-slowing-down-before-an-own-end`, before `#t6` |
   | variety | 03 §12, after `#r-a-response-common-over-a-reading` and its Reading, before `#r-common-responses-across-question-languages` |
   | bifurcation (1) | 02 §5, after `#r-the-draws-before`, before the pointer paragraph "For intra-span block slack" |
   | conley | 02 §2, after `#r-reaching-before-and-after-a-juncture`, before "Earlier modules state cases on frames"; two paragraphs, the theorem and its calibration |
   | perron | 04 §6, a table row after `#r-mutation-and-the-balance-it-sets`; 08 §4, after the paragraph ending "The dense rest theorem's home is the map", before `#what-a-summary-keeps`; an optional pointer in 02 after `#r-readers-drawn-from-the-selected` |
   | simpson (2) | 04 §5, after `#r-selection-within-and-among-groups`, before "How groups are formed and how they end", with the link definition `[pooledselection]` |
   | percolation | 05 §5, after `#r-tolerance-monotone-across-laws`, before `#r-a-pair-tolerates-only-within-a-window` |
   | equilibria (1) | 05 §7, right before `#r-a-commuting-learner-drives-no-unread-choice` |
   | open-games (2) | 05 §7, after `#r-drawers-in-turn` and its "Four earlier records" line, before `#r-coupled-drawers-keep-a-need-only-where-the-coupling-reaches-it` |
   | social-choice, chichilnisky | 05 §8, after row WD's `#r-arrow-aggregation`: `#r-strategy-proof-choice-has-a-dictator`, `#r-pareto-and-two-spheres-cycle`, `#r-near-aggregation-on-a-cycle`, then the existing `#r-reading-through-a-pool` |
   | open-games (1) | 05 §11, after `#r-joint-plan-composition`, before `#r-outstanding-commitments-through-handoff` |
   | measurement (1) | 07 §5, after `#r-finite-agreement-does-not-identify-priority` |
   | measurement (2) | 01 §8.6, after the block at `#r-standings-not-read-off-the-occurrence-model`, before `#test-systems` |

   **Wording the folds settle** is applied in the drafts: simpson's renames and its "case at factor one" clause, social-choice's F4 sentence, sheaf's two parentheses, bifurcation's `Viability.kept_below_iff`, and nofreesearch's `FreeMass.half_given_blind` with `FreeMass.unread_bit`'s two calls.

   **Edits that go with the paragraphs:**
   - **equilibria:** edit A (05's not-shown bullet), required. Crosswalk edit 78 quotes it. The matching `dynamics.json` open item is left to the integrator.
   - **perron:** C1 and C2, required (crosswalk edit 80 quotes C2). C3 and C4 are record edits for the owners of those records.
   - **Optional:** variety's line-540 sentence, kolmogorov's two rows of 08's calibrations table, and measurement's pointer for row LG once LG's `#with-respect-to` lands.
5. **The crosswalk.** Apply [`crosswalk-edits.json`](crosswalk-edits.json) once steps 3 and 4 are done.
   - Its 89 edits come from 10 lanes. Each old value was checked against the train tip, row WD's installed wording included.
   - Three fields two lanes edit are merged into one new value, keeping each lane's facts:
     - the dynamics group summary (bifurcation, percolation);
     - the systems group summary (bifurcation, variety);
     - `cx-econ-best-response-frame`'s reading (equilibria, open-games).
   - Edits 32, 62 and 63 (`after_wd`) replace WD's installed lines on Sen and Gibbard–Satterthwaite, hysteresis, and alternative stable states.
   - Three edits are optional.
   - `python3 -B apply_crosswalk_edits.py` checks against copies. With `--in-place` it checks again and writes.
6. **The Chinese editions.** The batch's periphery and counted figures (step 2) change the English and the Chinese of `CANONICAL-MAP`, `ALIGNMENT-FOUNDATION` and `HUMAN-AUDIT-GUIDE`. Commit the English first, then record each edition as revised with `python3 -B tools/research/zh_fronts.py --revised theories/becoming/topics/CANONICAL-MAP.zh.md theories/becoming/ALIGNMENT-FOUNDATION.zh.md theories/becoming/topics/HUMAN-AUDIT-GUIDE.zh.md`, which refuses while the English is uncommitted; `zh-editions.json` is never edited by hand.
7. **Render, then the gate.**

**Withdrawn or cut:**
- Berry and Chaitin limits. Their premise, a universal machine, is the whole content.
- The Mathlib `CircleChoice` (chichilnisky) and `MatrixGameSaddle` (equilibria). Mathlib's oleans for the second are absent at the pin.
- Perron's P4 and its re-packings.
- A teleosemantics module. It would re-package `Kernel.Modal.agree_refutes_closed_cert` and Learning's laws, so the lane is telling only.
- The pool law below `Reproduction.Mutation` as a derivation. The stock laws hold for every count, so only a docstring line is owed.
- The `LobMeets` join offered by the session "Map structure and emergence patterns". It is registered as a candidate (`lanes/lob/REGISTER.md`), not taken this round.

**Later pieces, not claimed** (from the registers; each lane's register has the exact edit):
- **Stock and kernel edits:**
  - `strict_ascent_lower_bound_of` in `Kernel/Enriched` (equilibria 3).
  - Ashby's count as a case of a kernel product law, with `pairsOf` moved down (variety 2).
  - `Distinct (upto n)` moved into `Prelude` (variety 7).
  - `Amounts.totalOf` at `Type u` (sheaf 3).
  - The stock `Bool` duplicates (sheaf 8).
  - `decidableSame` into `Integers` (chichilnisky 2).
  - The `Mutation.run` docstring line (perron 4).
  - Folding `Entry.no_closed_cert` and `Entry.no_play_certificate` (open-games 7).
  - `LevelComparability`'s import weight, its instances and the rename to `comparability_decides_verdict` (measurement 2, 3, 6).
  - The optional folds (a) and (b) in `Equilibria` (equilibria 4).
  - The universe-general counting laws `Continuity.count_le_of_imp` and `count_lt_of_imp` belong beside `«计»` in `GrammarLaws`; moving them there recompiles most of the core, so it waits for a train that rebuilds anyway.
  - Deleting the declarations the folds left uncalled in `Gluing` and `RegimeMargin` (listed under "On the branch already"), at landing.
- **Pointers to unlanded work in the new modules' docstrings:** `ScaleTypes` cites row SY's `MapFamily` and `RequisiteVariety` its `ReturnInReadings`: keep them while SY lands, or delete them (measurement 4). The pointers to `Reversal`, `ArrowAggregation` and `SelectionHorizon`, which the train landed, now name the landed modules.
- **Mathlib side:**
  - `SlowingDown.foldStep_hasDerivAt` as a case (bifurcation 4).
  - Bridges to Mathlib's matrix norm and to `Matrix.IsPrimitive` (perron 1, 2).
  - Character witnesses over every abelian group, which wait on a pin bump (sheaf 4).
  - A bridge from `LinearSystem` to `DualGluing`, and vector-valued rows (sheaf 5, 6).
  - Additive and difference representations (measurement 8).
  - In `Representation.Perron`, from its independent read: `pow_mulVec_eigen` and `complex_pow_mulVec_eigen` are one lemma at ℝ and at ℂ, to be stated once over a commutative semiring; `norm_step_le_sum`, `abs_entry_le` and `norm_step_eq_ones` can be proved through `abs_rowsum_le` and `norm_step_le_iff` (proofs only). The spectral-radius reading of `rate_is_spectral_radius` and its primitive case rest on one-line compositions not stated as theorems; its docstring now says so. Gelfand's formula for the rate (a route through Mathlib's `GelfandFormula`, not compiled at the pin, not checked) stays open with bridge 1.
- **Theorems:**
  - Existence for coupled drawers, the value-of-information join, and a Mathlib bridge to the one-shot deviation principle (open-games 4–6).
  - Rotation and reflection cases, and more than two parties (chichilnisky 4, 5).
  - The setLabel form at a later key, and freshness only at reached histories (nofreesearch 4, 5).
  - Share monotonicity with a weight per step (percolation 5).
  - A two-type `paired` in `Identity`, and the Occam corollaries, which row PL's landing now allows (kolmogorov 2, 3).
  - Lob's left-open items and the `paying_storage_ends` join to `Kernel.DissipativeOpen`.
  - Perron's list of results not proved (perron 9).
  - Separating chain components, for Conley.
  - Conant–Ashby optimality and the internal model principle with an exosystem (variety 7).
- **Reads and records:**
  - The independent reads the registers name: percolation 4, variety 1 and equilibria 5. The light confirm returned `ready` for these lanes without listing what it read, so the batch's reader confirms them or does them. Perron 8's six Mathlib statements were read on 30 November by a reader who did not write them (verdict ready).
  - Attribution checks: an independent literature read on 30 November checked the correspondence fields of all 25 drafts; its corrections are in the drafts (prior discrete work for the circle, van Benthem's pointwise correspondence and Bernardi's uniqueness for Löb, Hammond, Milnor and Denicolò for measurement, the collapsibility sentence for Simpson, and smaller credits). Simpson 4, whose result the cross-dominance iff is, stays unchecked; the Monderer–Shapley lemma number was dropped as unchecked.
  - Record lines in `the-draws-before` and `slowing-down-before-an-own-end`, and the attractor-atlas PLAN row CY(b) (bifurcation 6).
  - A crosswalk entry for reversal and collapsibility (simpson 3).
  - Teleosemantics' telling seats on a page.
  - Ren's frozen hysteresis test on a measured stock, which stays held (bifurcation 8).

**Told to other rows** ([OWED.md](OWED.md)):
- **Row WD:**
  - It takes `kelly_numeraire` and `below_every_fraction` from the handover critic; nothing is owed by MP.
  - Its `ArrowAggregation` is unchanged, and joining `WO` and `Place` to shared types stays unclaimed.
  - MP's three crosswalk lines are kept in MP's file on top of WD's installed wording (edits 32, 62, 63).
- **Row SY:**
  - Go-ahead for `ConleySplit`, which SY's tree cites.
  - The `eventually_returning` note.
  - The `WeightedCourses.Potential` → `LinearGluing` bridge, which stays SY's (G66).
  - All saved in `tmp/symmetry-ladder-2026-11-29/FROM-MP.md`.
- **Row PL:** `NoFreeSearch` is a leaf on PL's `FreeMass`.
- **Row KP:** the kernel-page lines of the building lanes, with the modules that have none, and teleosemantics as study only.
- **The session "Map structure and emergence patterns":** its `LobMeets` offer is registered.
- **The TR-30N integrator:** hand over this branch with this page; the next train runs the core run and the rest once.
- **Not yet told:**
  - Row PL: the fold of `FreeMass.unread_bit`, which MP said it would do or tell PL, is on this branch: `half_given_blind`, `half_given_unread_head` and `unread_of_blind` now sit in `FreeMass`, and `unread_bit` is proved by two calls of `half_given_blind`.
  - The owner of `Representation`: the stock docstring of `Representation.rate` now says that Gelfand's formula is not proved there and points to `Perron.eigen_abs_le_rate` for the half that is.
  - Row KP: the `NoFreeSearch` line, now due since the fold is on the branch, and perron 7's three kernel-page lines, against "none" in `OWED.md`.
  - Row SY: perron 6, variety 6 and measurement 4.
  - Row RF: variety 3 and 5.
  - Row LG: the measurement pointer.
  - The owners of `Identity`, `InAmounts` and `HistorySums`.
