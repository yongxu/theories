# Row MP, lane measurement: register (30 November 2026)

## What the lane proves

On two-person outcome pairs, a weak order that is anonymous, strongly Paretian and invariant under every common ordinal move of the values is exactly leximin's or leximax's weak order (`ordinal_admissible_iff`). Each premise has a wall that meets the others and is neither rule, and weak Pareto is not enough (maximin). At that rung the verdict between `(4, 0)` and `(2, 1)` is always strict but both verdicts occur. A reflexive, anonymous, strongly Paretian relation invariant under separate shifts of each person's values is exactly the sum order (`unit_admissible_iff`), so at that rung the verdict is fixed. On whole-number values the ordinal, interval and ratio moves are monoids whose only invertible member is the identity. Ordinal moves keep and reflect representations, so the measurement firewall is a case of both `Kernel.Modal.Closed.cannot_entail` and `ParamIndep.cannot_entail_dep`. On a listed carrier, meaningfulness at the ordinal rung is the same as being fixed by the induced order. The interval analogue fails, and finite difference data need not fix an interval scale (`(0,1,3)`/`(0,1,4)`), though on equally spaced data they do (`equally_spaced_interval_unique`, an iff).

## Modules and count

- `Becoming.ScaleTypes`: 63 theorems, 89 declarations. sha256 `7d273e90…c3566`.
- `Becoming.LevelComparability`: 95 theorems, 132 declarations. sha256 `b4295380…12466`.
- 158 theorems in all. The final build of both (`build-both.json`) gives `unclean: []` and `with_axioms: {}`, with an empty stderr. `lister.txt` has 75 rows from the final files.
- In this finishing pass: 2 Lean runs (1 build, 1 lister). The full suite and core run were deliberately not run.

## Fixed in this pass

- `finite_difference_not_interval_unique` and the module doc now say "need not fix". The end form is added: `spaced_fit` and `equally_spaced_interval_unique` (`DiffAgree (0,1,2) ψ ↔ ∃ g, IntervalMove g ∧ ∀ p, ψ p = g (spaced p)`), which calls `IntervalMove.diffAgree`.
- `comparability_fixes_verdict`: the headline and the module-doc sentence now read "decides whether the verdict is fixed". The name is kept (frozen), and the docstring says so.
- `lt_of_add_lt_add_left'` is removed. `unit_reflexivity_needed` calls `Naturals.lt_of_add_lt_add_left` (lister).
- `rescaled_not_entails_dep`: the docstring now says it is no stronger than `rescaled_not_entails` and that the join's content is `rescaled_paramIndep`.
- Wording: the direction in `undone_iff` is fixed, `transitivity_needed`'s wall sentence is rewritten, and the order types `ω` and `ω²` in `leximax_whole_score` are marked as argued.

## Owed

1. **Landing (integrator, through the queue).** Copy both overlay files to `L/becoming/Becoming/`. Add `import Becoming.ScaleTypes` and `import Becoming.LevelComparability` to `L/becoming/Becoming.lean`, with their lines in its module list. Then run the core run, `tools/research/proof_uses.py` and the render.
2. **Import weight (integrator).** `LevelComparability` imports `Becoming.Learning`, which adds 8 modules (Clearing, Continuation, Feedback, Interdependence, Learning, Retaining, Selection, Testing). If that is judged too heavy, restore a local `tri`/`tri_mono` and drop `leximax_score_place`, and name the duplication in the docstring. `ScaleTypes` imports `UnreadStandings`, which ends that module's leaf status. Check any receipt that counts it as a leaf.
3. **Instances (integrator).** Global `Decidable` instances for `LexiMinBetter`, `LexiMaxBetter` and `SumBetter` are declared in `LevelComparability`. None was found elsewhere in the core, but recheck at landing.
4. **Row SY's `MapFamily` (row SY, after its landing).** The docstrings of `ScaleTypes` (module doc, `OrdinalMove.undone_iff`, `successor_not_undone`) cite the unlanded `MapFamily.reaches_symm_iff`. The edit owed is a `MapFamily Nat` instance per move family, with fields `OrdinalMove.id`/`comp`, `IntervalMove.id`/`comp` and `RatioMove.id`/`comp`, and the reach-symmetry clause discharged by `OrdinalMove.undone_iff`. If SY does not land, delete those citing sentences.
5. **Attribution (row MP reader).** The d'Aspremont–Gevers 1977, Gevers 1979 and Deschamps–Gevers 1978 attributions in the `LevelComparability` module doc are unchecked. Check them against the sources or delete the sentence.
6. **Names (integrator, if the freeze is lifted).**
   - Rename `comparability_fixes_verdict` to `comparability_decides_verdict` in `LevelComparability.lean` (theorem and module doc) and in `Lister.lean`.
   - Weigh the critic's concern that the module name `LevelComparability` sits too close to `LevelAlone` and `LevelCoupling`.
7. **Records (row MP, at landing).** Write result records for the two modules under `theories/becoming/results/records/`. Point to them from the home of "evaluation is with respect to something" (chapter 07 §1, row LG).
8. **Not attempted (row MP follow-up, Mathlib side).**
   - Additive and difference representation existence under cancellation conditions. It needs a theorem of the alternative (Farkas or LP).
   - Which finite difference data fix an interval scale in general. Only the two cases above are proved.
   - A sweep of which balance laws assume commensurable units.
9. **Recorded, not owed.**
   - The Firewall 2 test of `ordinal_level_not_entails_either` is met only by construction, and its docstring says so.
   - The scout's lexical-order test is narrowed: the stock `no_nat_score_represents` is stronger.
