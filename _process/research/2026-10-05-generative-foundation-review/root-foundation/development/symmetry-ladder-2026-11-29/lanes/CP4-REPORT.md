# Lane CP4 (last fix-and-push round, BRIEF-10): report

AI-written, 30 November 2026. Saved by the coordinating session from the lane's final message (the harness refuses report files from subagents). Work copy `lanes/CP4/joined/`; edited core modules in `overlay/Becoming/`; final build log `core-build-CP4.log`.

Counts: 11 items: 6 pushed, 1 derived, 3 fixed, 2 recorded, none left half done. No public name removed or renamed; every changed statement is stronger.

## READ-6-core

1. **Pushed, derived, walled.** `returns_iff_reachable_of_returning_after : (∃ N, ∀ y, Law.Returns T (Law.orbit T y N)) → (Law.Returns T x ↔ ∀ n, Law.Reachable T n x)`. `returns_iff_reachable_of_period` is one call of it; `returns_iff_always_reachable_as_case` proves the landed `Law.returns_iff_always_reachable` statement by one call (with `reaches_returning_of_list`). Wall: `pred_no_uniform_period` gains two conjuncts (each predecessor orbit returns from step `y` on, yet the new premise fails), so a pre-period per orbit is not enough; it must be uniform. Witness `Cycles.return_without_uniform_period` (cycles of every length: every configuration returns, no uniform pre-period and period, no idempotent scale), so the new premise is strictly weaker.
2. **Pushed, no `Distinct`.** `readings_iff_oddCounted [DecidableEq C]`: readings ↔ `oddCounted S k = 0 ∨ = 2`, where `oddCounted` counts the claims a context counts an odd number of times; through `oddSystem` (those claims listed once), `oddSystem_support`, `distinct_oddClaims`, `readings_iff_counted`. Also `potential_set_iff_oddCounted`. `oddCounted_of_distinct` makes `readings_iff_counted` its case by statement. `readings_need_distinct` now also states `oddCounted fourfold () = 0` and the potential-set side; its docstring says it walls the count of listings, not the law.
3. **Pushed, one part recorded.** `readings_within_form` (around a member, the reading set through `ι` lies inside the second form, with the relation `Joined`: the images are joined by steps either way; no other premise). `readings_iff_form_decided`, `readings_potential_set_decided` (equality, and so a potential set on the claims themselves, given a decider `σ : C' → Option C`). Recorded: the form without a decider is classical (choosing a value off the image of `ι`).
4. **Pushed.** `revisits_from_within (N) (held : ∀ n, n ≤ l.length → g (N + n) ∈ l)`: only the window is held; `N` now precedes `held`. `revisits_within` is its case `N = 0`; `blind_from_every_step` adjusted.
5. **Pushed, one part recorded.** `period_of_image_list` and `period_of_list` conclude `p ≤ l.length`; `orbit_lasso_of_list` concludes `q + 1 ≤ l.length`. Recorded: `orbit_lasso_of_list` only raises the start of `lasso_of_held`; a candidate to retire at a landing.
6. **Fixed.** Head item 4 and the section 4 header: "each premise on the scale and on the steps".
7. **Recorded (not this lane's file).** `lanes/P3/REPORT.md`: a retelling should say "given a configuration and whether the set has a member".

## READ-6-X

- 3. **Fixed.** `resAct_not_faithful` says only "`resAct` is not one-to-one"; the "quotient" sentence gone from both heads.
- 4. **Pushed.** `closure_symm_iff_dne`, `closure_symm_gives_dne` now for `Type u`, through `DNE.stepU` on `ULift Bool`; axiom-free; `Type` its `u = 0` case.
- 5. **Recorded.** `[DecidableEq C]` is used to flip one claim (`value_flip`) and to count claims; no axiom-free proof without it was found. No counterexample wall can exist, since classically every type has decided equality (argued, not stated in Lean). The head and docstring say so.
- 7. **Fixed.** `form_of_potential_set`'s docstring calls `dichotomy_gives_wem` "a reverse implication, not a witness".

## Builds (7 Lean runs through `leanq.sh`: 4 core, 3 Mathlib side)

Final core build of the six modules: `unclean: []`, every declaration `with_axioms: {}`.

| Module | joined-6 | Now |
|---|---|---|
| ConjugatePairing | 20 (26) | 20 (26) |
| WeightedCourses | 116 (162) | 144 (196) |
| SymmetryLadder | 56 (85) | 56 (86) |
| CoarserSteps | 30 (34) | 30 (34) |
| RecurrentCore | 52 (60) | 58 (67) |
| ReturnInReadings | 62 (76) | 62 (76) |

The four core oleans the Mathlib side imports copied into the lane's `oleanpath/Becoming/` (`cmp` matches the final build); the copy's `run-mathlib.sh` points at the lane copy. `ConjugateDV`, `ReflectionPairing`, `RealStorage` each exit 0 with an empty log. No reader has read the new proofs or docstrings.
