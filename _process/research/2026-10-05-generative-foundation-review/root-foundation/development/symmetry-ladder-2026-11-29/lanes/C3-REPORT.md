# Lane C3 (fix-and-push round, BRIEF-8): report

AI-written, 30 November 2026. Saved by the coordinating session from the lane's final message (the harness refuses report files from subagents). Work copy `lanes/C3/joined/`; only `CoarserSteps`, `RecurrentCore`, `ReturnInReadings` differ from `joined-5`.

Counts: 12 findings (READ-5-C items 1–10, READ-5-X items 5–6): 4 pushed, 2 walled (6 new wall theorems in all), 1 derived, 5 fixed; finding 1 also gained a new witness and one record. No end form turned out false; nothing weakened.

## Findings of READ-5-C

1. **Fixed, with a witness and a record.** Both module heads and the docstrings of `residueGroup` and `coreFamily_eq_resAct` now say: the residues modulo the scale act on the core through the family and onto it; the action need not be faithful; the family's own group is a quotient of `residueGroup` and is not built. Witness `resAct_not_faithful` (at scale 6 of the three-cycle every configuration is in the core and residues 3 and 0 act alike). Recorded: the faithful form `∃ r, 1 ≤ r ∧ ∀ a b, (∀ z, resAct T m a z = resAct T m b z) ↔ a.val % r = b.val % r`; obstacle: finding the least period needs deciding equality of maps over the core, classical in general.
2. **Derived.** `period_of_image_list` is a call of `Learning.lasso_of_held` at the orbit from step `N`, with whole periods through `periodic_beyond`; `orbit_lasso_of_list` is `lasso_of_held` with the lasso's start raised to `l.length`. The CoarserSteps head points at `Law.statesBelow_held`.
3. **Fixed.** The returning form is "ours in this form" (S14); the eventual-image form was not searched.
4. **Fixed.** The residual finiteness of ℤ is told as immediate from ⋂(m+1)ℤ = 0 (the S15 pages do not state it for ℤ); `told_apart` is stated on the naturals; the odometer cited to S15.
5. **Walls.** `cycle3_reach_scale_wall` (the scale premise of `inCore_iff_reachable`, `keeps_iff_all_core`, `inCore_scale_irrel`); `core_zero_inverse_wall` (`pos` of `coreLaw_inverse`, `coreFamily_two_sided`, `core_reach_back`); `core_reach_off_core_wall` (`hx` of `core_reach_back`, `core_reach_returns`); `division_unique_lt_wall m` (the `lt` premises of `division_unique`). Proposed wording for RESULT and the board: "walls for each premise the register named, and for the scale, `pos`, `hx` and `lt` premises"; "at an idempotent scale, the core is what is reachable at every step".
6. **Wall.** `core_zero_inverse_wall` negates the conclusion of `coreLaw_inverse` at `k = 0`, `z = b`; the head lists the theorems each wall covers.
7. **Pushed.** `blockRead_not_eventually_periodic : ¬ ∃ N p, 1 ≤ p ∧ ∀ n, blockRead (N + n + p) = blockRead (N + n)`, from `blockRead_not_periodic` through `Identification.periodic_whole`; the old theorem's docstring narrowed to the diagonal form.
8. **Pushed.** `core_reach_returns` drops `hy` (derived inside by `inCore_orbit`); keeps its `MapFamily.reaches_symm` proof.
9. **Pushed.** `revisits_from_within {g l} (held) (N) : ∃ i j, N ≤ i ∧ i < j ∧ j ≤ N + l.length ∧ g i = g j` (`revisits_from` with the window); `blind_from_every_step` is its call. Recorded for the landing: move it into `Recurrence`, and make `revisits_from` and `present_forgets` its calls.
10. **Fixed.** `unfoldLaw_never_returns`'s docstring says the fourth part's proof went through `never_returns_of_unfolds` and this one does not. Correction to C2's report: only `unfolds_congr_stages` is unused; `never_returns_of_unfolds` is still called by `blind_of_unfolds`.

## Findings of READ-5-X

- **X5, pushed.** `returns_iff_reachable_of_period (uniform : ∃ N K, 1 ≤ K ∧ ∀ x, orbit T x (N+K) = orbit T x N) : Returns T x ↔ ∀ n, Reachable T n x`, through `idempotent_scale_iff`; the landed `Law.returns_iff_always_reachable` (with a list) is its case by statement, not by a call. Wall `pred_no_uniform_period` (by `Law.pred_drawn_keeps`: under the predecessor every number can be had at every step and 1 does not return). The head names the scale premise. Board wording: "the core at an idempotent scale is what is reachable at every step, with no list; with a uniform pre-period and period, what returns is what is reachable at every step".
- **X6, fixed.** `present_forgets_as_case` and the head: "the statement of `Law.present_forgets`, restated and proved by one call of `blind_from_every_step`; the original keeps its own proof until `revisits_from_within` moves into `Recurrence`".

## Builds

Two core scratch builds through `leanq.sh`; the first leaked `propext` through `Nat.succ_ne_zero` (proved by `simp` in this toolchain), replaced by `Nat.noConfusion`. Final `lanes/C3/build-2.log`: exit 0, `unclean: []`, `with_axioms: {}` for every module; `build_dir` `…/scratch/overlay-f83c43e541b66ebb`.

| Module | joined-5 | Now |
|---|---|---|
| CoarserSteps | 30/34 | 30/34 |
| RecurrentCore | 45/53 | 52/60 |
| ReturnInReadings | 59/73 | 62/76 |

No Mathlib-side file imports these modules. No public name changed. One statement changed and is stronger: `core_reach_returns` lost `hy` (nothing outside these files calls it). New theorems: the ten above and the helper `three_lt_six`.
