# U4C Connected Rows Grammar Lifting (`Becoming.RootForms.Connected`)

This note documents the grammar-lifting audit and implementation in
`experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/RootForms/Connected.lean`
for all `14` remaining `connected` central declarations in `theories/becoming/results/records/one-root-to-its-edge.json` that did not yet have a `RootForms` entry.

## Build & Verification Summary

- **Lean module**: `Becoming.RootForms.Connected` (`Init`-only, zero Mathlib, `LEAN_NUM_THREADS=1`)
- **`scratch_build.py` (`Becoming.RootForms.Connected`)**:
  - `modules: 105`, `reused: 104`, `unclean: []`
  - `theorems: 191`, `declarations: 250`, `with_axioms: {}` (zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`, zero warnings)
- **`tools/research/boundary_check.lean` (all `14` rows)**:
  - **2 rows** lifted cleanly to **Standing 2 (`under a stated hypothesis`)** passing **Tests 1–9** (`passed: true`, `failures: []`).
  - **12 rows** lifted to strict **`relational_part`** passing **Tests 1–8** with **only Test 9** failing (`the discharge condition fails: the recovery uses [...]`) due to genuine `Nat` arithmetic / decidability / fixed-point orbit / model-algebra obligations outside the admitted relational kernel.

---

## Summary Table (`14` Connected Targets)

| # | Row | Root Form | Hypotheses | Recovery / Certificate | `boundary_check.lean` |
|---|---|---|---|---|---|
| 1 | `Becoming.Web.selfValuation_significant_iff` | `selfValuation_significant_iff_form` (L127) | `HeldRel`, `SharesRule` | `selfValuation_significant_iff_at_model` (L188) / `_certified` (L196) | **Tests 1–9 PASS** (`Standing 2`) |
| 2 | `Becoming.forced_iff_center` | `forced_iff_center_form` (L209) | `SubRelId` | `forced_iff_center_at_model` (L261) / `_certified` (L266) | **Tests 1–9 PASS** (`Standing 2`) |
| 3 | `Becoming.Amounts.rests` | `ends_not_recurring` (L316) | `ProgressOrder`, `ReachesAlong`, `LosesAt`, `EndsFrom` | `rests_at_model` (L484) / `rests_certified` (L495) | Tests 1–8 PASS; Test 9 obstructed (`relational_part`) |
| 4 | `Becoming.Web.Carries.active_not_recurring` | `ends_not_recurring` (L316) | `ProgressOrder`, `ReachesAlong`, `LosesAt`, `EndsFrom` | `active_not_recurring_at_model` (L498) / `_certified` (L510) | Tests 1–8 PASS; Test 9 obstructed (`relational_part`) |
| 5 | `Becoming.Web.Unceasing.rises` | `ends_not_recurring` (L316) | `ProgressOrder`, `ReachesAlong`, `LosesAt`, `EndsFrom` | `unceasing_rises_at_model` (L514) / `_certified` (L527) | Tests 1–8 PASS; Test 9 obstructed (`relational_part`) |
| 6 | `Becoming.Web.Unceasing.activeRenewer_recurs` | `ends_not_recurring` (L316) | `ProgressOrder`, `ReachesAlong`, `LosesAt`, `EndsFrom` | `activeRenewer_recurs_at_model` (L531) / `_certified` (L553) | Tests 1–8 PASS; Test 9 obstructed (`relational_part`) |
| 7 | `Becoming.Pace.rule_until_reading` | `closed_holds_reached` (L571) | `ClosedRegion`, `HoldsAt`, `Reaches` | `rule_until_reading_at_model` (L639) / `_certified` (L657) | Tests 1–8 PASS; Test 9 obstructed (`relational_part`) |
| 8 | `Becoming.Learnable.learnable_iff` | `learnable_iff_form` (L676) | `DirectedOrder`, `SameObs`, `CanonicalFrom` | `learnable_iff_at_model` (L857) / `_certified` (L895) | Tests 1–8 PASS; Test 9 obstructed (`relational_part`) |
| 9 | `Becoming.LearnableRuns.learnable_iff_tracks` | `learnable_iff_tracks_form` (L910) | `DirectedOrder`, `ObsFixed`, `FixedAgrees`, `CanonicalFrom` | `learnable_iff_tracks_at_model` (L1091) / `_certified` (L1139) | Tests 1–8 PASS; Test 9 obstructed (`relational_part`) |
| 10 | `Becoming.RegimeMargin.Adjusted.comes_to_rest` | `comes_to_rest_form` (L1159) | `ReachesFixed`, `FixedIsRest`, `StillFromFixed` | `comes_to_rest_at_model` (L1236) / `_certified` (L1270) | Tests 1–8 PASS; Test 9 obstructed (`relational_part`) |
| 11 | `Becoming.RegimeMargin.Adjusted.falls_iff_below` | `falls_iff_below_form` (L1289) | `ClosedDownIn`, `ExactInBand`, `InBandCut` | `falls_iff_below_at_model` (L1356) / `_certified` (L1380) | Tests 1–8 PASS; Test 9 obstructed (`relational_part`) |
| 12 | `Becoming.RegimeMargin.Coupled.threshold_falls` | `threshold_falls_form` (L1402) | `AntiMonotone`, `BelowThreshold`, `NotAtThreshold`, `OrderSplit` | `threshold_falls_at_model` (L1475) / `_certified` (L1508) | Tests 1–8 PASS; Test 9 obstructed (`relational_part`) |
| 13 | `Becoming.RegimeMargin.Drawn.run_shape` | `run_shape_form` (L1542) | `WithinNext`, `StepAlong`, `SplitStep`, `ClimbsExclusive`, `SinksExclusive`, `StepMono`, `ReachesShift` | `run_shape_at_model` (L1968) / `_certified` (L1997) | Tests 1–8 PASS; Test 9 obstructed (`relational_part`) |
| 14 | `Becoming.act_courses_unselected` | `act_courses_unselected_form` (L2017) | `WithinRel`, `AlikeOnClosure`, `SelectsAlike` | `act_courses_unselected_at_model` (L2078) / `_certified` (L2124) | Tests 1–8 PASS; Test 9 obstructed (`relational_part`) |

---

## Standing 2 Lifts (Tests 1–9 PASS)

### 1. `Becoming.Web.selfValuation_significant_iff`
- **Form**: `selfValuation_significant_iff_form` (`HeldRel` + `SharesRule` → `Significant pos c ↔ SharesSpec c ...`)
- **Hypotheses & Countermodels**:
  - `HeldRel` (`needs_held`, `held_needed`): witnesses `Unit`, `nowhere`, `everywhere`, `sharesAlways`.
  - `SharesRule` (`needs_sharesSpec`, `sharesSpec_needed`): witnesses `Unit`, `everywhere`, `allRel`, `sharesNever` / `sharesAlways` with `nowhere` / `everywhere`.
- **Discharge**: `Web.selfValuation_significant_iff` expands definitionally to `Valuation.significant_iff_held Web.selfValuation_held`, whose underlying `own` and `SharesSpec` reduce by definitional projection to `HeldRel` and `SharesRule`, so `recovery_uses = [Becoming.RootForms.Connected.selfValuation_significant_iff_form]`.

### 2. `Becoming.forced_iff_center`
- **Form**: `forced_iff_center_form` (`SubRelId` → `(∀ y, rel (center p) y → ...) ↔ P (center p)`)
- **Hypothesis & Countermodel**:
  - `SubRelId` (`needs_subId`, `subId_needed`): witnesses `Unit`, `Bool`, `allRel`, `centerTrue`, `nowhere`.
- **Discharge**: `forced_iff_center` uses `SubTrue`, `Boundary`, `SignificantWithin`, and `StandpointInvariant` on `fun _ _ => False` (which reduces to `Eq`), so `SubRelId (fun _ _ => False)` is discharged by `Eq.subst` / `rfl` inside the recovery without external theorems: `recovery_uses = [Becoming.RootForms.Connected.forced_iff_center_form]`.

---

## Strict `relational_part` Lifts (Tests 1–8 PASS, Verified Test 9 Obstructions)

### 3–6. Descent & Recurrence (`ends_not_recurring`)
Applies uniformly to:
- `Becoming.Amounts.rests`
- `Becoming.Web.Carries.active_not_recurring`
- `Becoming.Web.Unceasing.rises`
- `Becoming.Web.Unceasing.activeRenewer_recurs`

- **Form**: `ends_not_recurring` packages `ProgressOrder` (reflexive start + closure of step from `T`), `ReachesAlong` (`«所闭» Q` from any step to `T`), `LosesAt` (steps map into `F`), and `EndsFrom` (`«尽» («而» («所闭» Q) F) «一» (g T)`) to prove `¬ ∀ N, ∃ t, order N t ∧ P t`.
- **Note on witness hygiene**: `optBool`, `optStep`, `optOrder` use explicit `Option.casesOn` and `Bool.casesOn` rather than pattern matching so Test 6 finds zero un-admitted `.match_1` constants and zero `propext`.
- **Verified Test 9 Obstructions (`recovery_uses` beyond `ends_not_recurring`)**:
  - `Becoming.Amounts.rests`: `[Nat.le_refl, Nat.le_trans, Nat.le_succ_of_le, _private.Becoming.RootForms.Connected.0.Becoming.RootForms.Connected.nat_le_reaches_from, Becoming.Amounts.falls_end]`. Missing dischargeable kernel fact: the well-foundedness / finite-descent bound `Amounts.falls_end` (`Kernel.DissipativeOpen.orderedScale_times_lfp` on `Nat`) and `Nat.le` reachability.
  - `Becoming.Web.Carries.active_not_recurring`: `[Nat.le_refl, Nat.le_trans, Nat.le_succ_of_le, _private.Becoming.RootForms.Connected.0.Becoming.RootForms.Connected.nat_le_reaches_from, And.left, And.right, Becoming.Amounts.falls_end, Becoming.Amounts.whole_within, Becoming.le_of_add_le_add_right]`. Missing lemmas: `Amounts.falls_end`, `Amounts.whole_within`, and `Nat` addition-cancellation `Becoming.le_of_add_le_add_right` connecting `Carries` stock steps to `Amounts.falls_end`.
  - `Becoming.Web.Unceasing.rises` & `Becoming.Web.Unceasing.activeRenewer_recurs`: `[Nat.le_refl, Nat.le_trans, Nat.le_succ_of_le, _private.Becoming.RootForms.Connected.0.Becoming.RootForms.Connected.nat_le_reaches_from, Becoming.Web.stock_le, Becoming.Web.stock_lt, Becoming.Amounts.falls_end, Becoming.Amounts.whole_within, Becoming.le_of_add_le_add_right]`. Missing lemmas: stock conservation `Web.stock_le` / `Web.stock_lt` plus `Amounts.falls_end`, `Amounts.whole_within`, and `Nat` inequality cancellation.

### 7. `Becoming.Pace.rule_until_reading`
- **Form**: `closed_holds_reached` (`ClosedRegion`, `HoldsAt`, `Reaches` → `holds (orbit n)`)
- **Verified Test 9 Obstruction**: `recovery_uses` beyond `closed_holds_reached` = `[Eq.subst, Eq.symm, Nat.le_of_succ_le, _private.Becoming.RootForms.Connected.0.Becoming.RootForms.Connected.orbit_step_reaches, Becoming.Pace.paced_count]`. Missing lemmas: `Nat` induction (`orbit_step_reaches` for `step^k` vs `Law.run.state`), `Nat.le_of_succ_le`, and the paced-step count inequality `Becoming.Pace.paced_count` showing an early reading occurs within `n` steps.

### 8. `Becoming.Learnable.learnable_iff`
- **Form**: `learnable_iff_form` (`DirectedOrder`, `SameObs`, `CanonicalFrom` → `(∃ G, ...) ↔ (∃ N, ...)`)
- **Verified Test 9 Obstruction**: `recovery_uses` beyond `learnable_iff_form` = `[Nat.le_add_right, Nat.le_add_left, Nat.le_trans, Becoming.Learnable.prefixes_same, Becoming.Identification.firstFit_found, Iff.mpr, Becoming.Law.sameFuture_iff_below, Iff.mp, Becoming.Identification.prefix_eq_iff, Becoming.Identification.firstFit_sound, Nat.lt_of_lt_of_le, Eq.trans, congrArg, Becoming.Learning.prefix_length, Becoming.Learnable.firstFit_congr, Iff.trans, Iff.symm, Nat.le_refl]`. Missing lemmas: `Nat` order upper-bound (`Nat.le_add_left`/`Nat.le_add_right`/`Nat.le_trans`), `Learnable.prefixes_same`, `Identification.firstFit_found`/`firstFit_sound`, `Law.sameFuture_iff_below`, and `[DecidableEq R]` prefix-length/equality congruences driving `fromLaw`.

### 9. `Becoming.LearnableRuns.learnable_iff_tracks`
- **Form**: `learnable_iff_tracks_form` (`DirectedOrder`, `ObsFixed`, `FixedAgrees`, `CanonicalFrom`)
- **Verified Test 9 Obstruction**: `recovery_uses` beyond `learnable_iff_tracks_form` = `[Nat.le_add_right, Nat.le_add_left, Nat.le_trans, Becoming.LearnableRuns.guess_fixedThrough, Becoming.LearnableRuns.course_same, Becoming.Identification.firstFit_found, Iff.mpr, Becoming.Law.sameFuture_iff_below, Iff.mp, Becoming.Identification.prefix_eq_iff, Becoming.Identification.firstFit_sound, Becoming.Law.alike_iff_sameFuture, Nat.lt_of_lt_of_le, Becoming.Learning.prefix_congr, congrArg, Becoming.Branching.law_run_state, Eq.trans, Becoming.Learning.prefix_length, Becoming.Learnable.firstFit_congr, Iff.trans, Iff.symm, Nat.le_refl, Eq.symm]`. Missing lemmas: the `Learnable.learnable_iff` search/soundness/prefix lemmas plus `LearnableRuns.guess_fixedThrough`, `LearnableRuns.course_same`, `Law.alike_iff_sameFuture`, and `Branching.law_run_state`.

### 10. `Becoming.RegimeMargin.Adjusted.comes_to_rest`
- **Form**: `comes_to_rest_form` (`ReachesFixed`, `FixedIsRest`, `StillFromFixed` → `∃ N, bound N ∧ (∀ k, ...) ∧ rest (orbit N)`)
- **Verified Test 9 Obstruction**: `recovery_uses` beyond `comes_to_rest_form` = `[Becoming.RegimeMargin.Adjusted.comes_to_rest, Eq.subst, Eq.symm, Iff.mp, Becoming.RegimeMargin.Adjusted.fixed_iff, Eq.trans, congrArg, Nat.one_mul, Becoming.Law.orbit_mul, Becoming.Law.orbit_add]`. Missing lemmas: the `Nat` bounded-hitting theorem `RegimeMargin.Adjusted.comes_to_rest` (`N ≤ hi + hi + hi + 3` via finite-range descent), `RegimeMargin.Adjusted.fixed_iff`, and orbit addition/multiplication laws (`Law.orbit_add`, `Law.orbit_mul`, `Nat.one_mul`).

### 11. `Becoming.RegimeMargin.Adjusted.falls_iff_below`
- **Form**: `falls_iff_below_form` (`ClosedDownIn`, `ExactInBand`, `InBandCut` → `(∃ k ≤ hi, ...) ↔ ...`)
- **Verified Test 9 Obstruction**: `recovery_uses` beyond `falls_iff_below_form` = `[Becoming.RegimeMargin.Adjusted.falls_of_below, Nat.le_refl, Becoming.RegimeMargin.Adjusted.rests_iff_falling, Becoming.RegimeMargin.leading_true, Nat.lt_or_ge, Nat.lt_of_le_of_lt, Nat.lt_succ_of_le, Nat.le_of_lt_succ, Eq.trans, Eq.symm, Becoming.RegimeMargin.leading_false]`. Missing lemmas: `Nat` case-split/comparison (`Nat.lt_or_ge`, `Nat.lt_of_le_of_lt`, `Nat.lt_succ_of_le`, `Nat.le_of_lt_succ`) and the adjusted threshold lemmas `Adjusted.falls_of_below`, `Adjusted.rests_iff_falling`, `RegimeMargin.leading_true`/`leading_false`.

### 12. `Becoming.RegimeMargin.Coupled.threshold_falls`
- **Form**: `threshold_falls_form` (`AntiMonotone`, `BelowThreshold`, `NotAtThreshold`, `OrderSplit` → `tQ ≤ tP` / `lt tQ tP`)
- **Verified Test 9 Obstruction**: `recovery_uses` beyond `threshold_falls_form` = `[Becoming.RegimeMargin.Coupled.ends_of_below, And.left, Nat.le_refl, Nat.le_of_lt_succ, Nat.lt_of_lt_of_le, Becoming.RegimeMargin.leading_le, Iff.mpr, Iff.trans, Becoming.RegimeMargin.Coupled.ends_iff, decide_eq_true, of_decide_eq_true, Becoming.RegimeMargin.leading_true, Nat.le_trans, Eq.trans, Eq.symm, Becoming.RegimeMargin.leading_false, Nat.lt_succ_of_le, Iff.mp, Nat.lt_or_ge, Becoming.add_sub_of_le, Becoming.sub_eq_zero_of_le, Becoming.le_of_add_le_add_right]`. Missing lemmas: `Coupled.ends_of_below`, `Coupled.ends_iff`, `RegimeMargin.leading_le`/`leading_true`/`leading_false`, `decide_eq_true`/`of_decide_eq_true`, and `Nat` subtraction/addition cancellation (`add_sub_of_le`, `sub_eq_zero_of_le`, `le_of_add_le_add_right`).

### 13. `Becoming.RegimeMargin.Drawn.run_shape`
- **Form**: `run_shape_form` (`WithinNext`, `StepAlong`, `SplitStep`, `ClimbsExclusive`, `SinksExclusive`, `StepMono`, `ReachesShift` → run monotonicity / climb-sink shape)
- **Note on witness hygiene**: `optStepRel` uses `Option.casesOn` and `Bool.casesOn` so Test 6 finds no `.match_1` constants and zero `propext`.
- **Verified Test 9 Obstruction**: `recovery_uses` beyond `run_shape_form` = `[Becoming.RegimeMargin.Drawn.given_le_level, Becoming.RegimeMargin.Drawn.climbs_or_sinks, Eq.symm, Becoming.Amounts.le_trans, Or.elim, Becoming.RegimeMargin.Drawn.total, And.right, And.left, Becoming.RegimeMargin.Drawn.step_mono, Becoming.«所闭之自反», Becoming.«所闭之传递», Becoming.«缘在所闭»]`. Missing lemmas: `Drawn.given_le_level`, `Drawn.climbs_or_sinks`, `Drawn.total`, `Drawn.step_mono`, `Amounts.le_trans`, plus kernel closure lemmas (`«所闭之自反»`, `«所闭之传递»`, `«缘在所闭»`) not in the recovery-admitted list (`[form]`).

### 14. `Becoming.act_courses_unselected`
- **Form**: `act_courses_unselected_form` (`WithinRel`, `AlikeOnClosure`, `SelectsAlike` → `Course f l = Course g l`)
- **Verified Test 9 Obstruction**: `recovery_uses` beyond `act_courses_unselected_form` = `[Becoming.Flow.alike_within_coupling, Becoming.Flow.Balances.on, Iff.mpr, Becoming.ExchangeLaw.course_balances_iff, Becoming.ExchangeLaw.withAct_nonanticipating, Becoming.ExchangeLaw.Through.responds, Becoming.ExchangeLaw.withAct_follows, congrArg, Eq.trans, Becoming.ExchangeLaw.withAct_take_of_part, And.left, Eq.symm, Becoming.ExchangeLaw.withAct_give_of_part, And.right]`. Missing lemmas: `Flow.alike_within_coupling` (which lifts stepwise non-interference along `Nat` steps by induction), `Flow.Balances.on`, `ExchangeLaw.course_balances_iff`, and `ExchangeLaw` response/act-projection identities (`withAct_nonanticipating`, `Through.responds`, `withAct_follows`, `withAct_take_of_part`, `withAct_give_of_part`).
