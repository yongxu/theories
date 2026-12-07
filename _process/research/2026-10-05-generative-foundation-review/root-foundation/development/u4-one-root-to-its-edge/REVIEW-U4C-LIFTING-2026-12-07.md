# Independent Review of U4C Connected & Boundary/Census Root Lifting and 50-Row Irreducibility Audit

7 December 2026. Independent AI-written verification review of Track 2 (`U4C`) for Item 1 (Model-to-Grammar Lifting Closure) on `antigravity/u4c-item1-grammar-lifting-20261207`:

1. `u4c-connected` (`antigravity/u4c-connected-20261207`, commit `b957468c2869e1f9dc39048e463786f6db5a5e32`): `Becoming/RootForms/Connected.lean` (`191` theorems, `250` declarations, `0` axioms `[]`, `0` warnings) + `U4C-CONNECTED-NOTES.md`, auditing all `14` remaining `connected` central declarations from `one-root-to-its-edge.json`.
2. `u4c-boundaries` (`antigravity/u4c-boundaries-20261207`, commit `1f89a2117161a1f4eb425c52fa91a0635efa06a1`): `Becoming/RootForms/BoundariesAndCensus.lean` (`93` theorems, `130` declarations, `0` axioms `[]`, `0` warnings) + `U4C-IRREDUCIBILITY-AUDIT.md`, auditing all `9` remaining non-`connected`, non-`balance/amounts` distance/counting rows (`one-root-to-its-edge.md` lines 144–158 + line 67 `Becoming.CensusWebs.keep_pace`) AND exhaustively classifying all `50` `balance in its statement` (`32`) + `amounts` (`18`) rows across 6 structural families.

## Verdict

Both author branches pass independent Lean build, full-core `check_becoming.py --with-tampers`, `0`-axiom audit (`with_axioms: {}`), and `tools/research/boundary_check.lean` verification with **0 axioms (`[]`)**, **0 `sorry`/`admit`/`unsafe`**, **0 warnings**, and **0 stale periphery receipts (`147/147` active)** (`Becoming.RootForms.Connected` and `Becoming.RootForms.BoundariesAndCensus` are leaf `RootForms` modules).

Standing impact on `theories/becoming/results/records/one-root-to-its-edge.json`:
- `derived`: `16` (unchanged)
- `under a stated hypothesis`: `12` → `19` (`+7`: 2 from `Connected.lean`, 5 from `BoundariesAndCensus.lean`)
- Total on the edge (`derived` + `under a stated hypothesis`): `28` → `35` (`+7`)
- `counting`: `6` (unchanged; `Becoming.CensusWebs.keep_pace` verified obstructed at Tests 2 and 9)
- `distances`: `83` → `76`:
  - `connected`: `18` → `16` (`12` new verified `relational_part` forms in `Connected.lean` + `4` from U4B = all `16` remaining `connected` rows have strict `relational_part` passing Tests 1–8!)
  - `balance in its statement`: `32` (`2` with strict `relational_part`: `Becoming.Flow.no_new_dependence` + `Becoming.Flow.Balances.comparison_within_response`; `30` irreducibly arithmetic/conservation-ledger)
  - `amounts`: `18` (all `18` irreducibly arithmetic)
  - `at a represented model`: `8` → `7` (`Becoming.Web.significance_undetermined` → Standing 2; `Becoming.Web.optimum_broken_iff` now carries strict `relational_part` passing Tests 1–8; `Becoming.Limit.identifies_iff_tracks` verified obstructed as `Iff.rfl` with `Nat`/`≤`)
  - `own carrier`: `3` (`Becoming.Weighting.widens_iff_every_positive` verified obstructed by `Nat` weights/sums)
  - `at its model`: `1` → `0` (`Becoming.PartForms.goAlike` → Standing 2)
  - `free significance`: `3` → `0` (all `3` rows → Standing 2)

---

## 1. Standing 2 (`under a stated hypothesis`) Entries — Passing Tests 1–9 (`7` Rows)

### A. `Becoming.RootForms.Connected` (`2` Rows)

1. **`Becoming.Web.selfValuation_significant_iff`**
   - `form`: `Becoming.RootForms.Connected.selfValuation_significant_iff_form`
   - `hypotheses`:
     - `Becoming.RootForms.Connected.HeldRel` (`needs`: `Becoming.RootForms.Connected.selfValuation_significant_iff_form.needs_held`, `fit`: `Becoming.RootForms.Connected.selfValuation_significant_iff_form.held_needed`)
     - `Becoming.RootForms.Connected.SharesRule` (`needs`: `Becoming.RootForms.Connected.selfValuation_significant_iff_form.needs_sharesSpec`, `fit`: `Becoming.RootForms.Connected.selfValuation_significant_iff_form.sharesSpec_needed`)
   - `recovery`: `Becoming.RootForms.Connected.selfValuation_significant_iff_at_model`
   - `certificate`: `Becoming.RootForms.Connected.selfValuation_significant_iff_certified`
   - Assessment: Holds. `Web.selfValuation_significant_iff` reduces definitionally to `Valuation.significant_iff_held Web.selfValuation_held`, whose `own` and `SharesSpec` discharge by definitions alone (`0` extra theorems; Tests 1–9 PASS).

2. **`Becoming.forced_iff_center`**
   - `form`: `Becoming.RootForms.Connected.forced_iff_center_form`
   - `hypotheses`:
     - `Becoming.RootForms.Connected.SubRelId` (`needs`: `Becoming.RootForms.Connected.forced_iff_center_form.needs_subId`, `fit`: `Becoming.RootForms.Connected.forced_iff_center_form.subId_needed`)
   - `recovery`: `Becoming.RootForms.Connected.forced_iff_center_at_model`
   - `certificate`: `Becoming.RootForms.Connected.forced_iff_center_certified`
   - Assessment: Holds. `SubRelId (fun _ _ => False)` reduces to `Eq` and discharges via `Eq.subst` / `rfl` inside the recovery (`0` extra theorems; Tests 1–9 PASS).

### B. `Becoming.RootForms.BoundariesAndCensus` (`5` Rows)

3. **`Becoming.Web.significance_undetermined`** (previously `at a represented model`)
   - `form`: `Becoming.RootForms.BoundariesAndCensus.significance_undetermined_form`
   - `hypotheses`:
     - `Becoming.RootForms.BoundariesAndCensus.LivingPoint` (`needs`: `Becoming.RootForms.BoundariesAndCensus.significance_undetermined_form.needs_alive`, `fit`: `Becoming.RootForms.BoundariesAndCensus.significance_undetermined_form.alive_needed`)
   - `recovery`: `Becoming.RootForms.BoundariesAndCensus.significance_undetermined_at_model`
   - `certificate`: `Becoming.RootForms.BoundariesAndCensus.significance_undetermined_certified`
   - Assessment: Holds. Abstracts `W.Admits` and active non-undermined pairs to `admits` and `living`, discharging `LivingPoint` by `True.intro` alone (Tests 1–9 PASS).

4. **`Becoming.PartForms.goAlike`** (previously `at its model`)
   - `form`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_form`
   - `hypotheses`:
     - `Becoming.RootForms.BoundariesAndCensus.PartDetermined` (`needs`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_form.needs_determined`, `fit`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_form.determined_needed`)
     - `Becoming.RootForms.BoundariesAndCensus.MoveLumped` (`needs`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_form.needs_own`, `fit`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_form.own_needed`)
     - `Becoming.RootForms.BoundariesAndCensus.CoupledSpec` (`needs`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_form.needs_coupledSpec`, `fit`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_form.coupledSpec_needed`)
     - `Becoming.RootForms.BoundariesAndCensus.AlikeProj` (`needs`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_form.needs_alike`, `fit`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_form.alike_needed`)
     - `Becoming.RootForms.BoundariesAndCensus.BothSteps` (`needs`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_form.needs_steps`, `fit`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_form.steps_needed`)
   - `recovery`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_at_model`
   - `certificate`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_certified`
   - Assessment: Holds. Universe-polymorphic (`u, v, w`) root form expressing part-determined coupled invariance (`«定后»`, `«静»`), with all 5 countermodels non-vacuous and `0` extra theorems in recovery (Tests 1–9 PASS).

5. **`Becoming.unrestricted_iff_livingSignificance`** (previously `free significance`)
   - `form`: `Becoming.RootForms.BoundariesAndCensus.unrestricted_iff_livingSignificance_form`
   - `hypotheses`:
     - `Becoming.RootForms.BoundariesAndCensus.SomewhereRealized` (`needs`: `Becoming.RootForms.BoundariesAndCensus.unrestricted_iff_livingSignificance_form.needs_somewhere`, `fit`: `Becoming.RootForms.BoundariesAndCensus.unrestricted_iff_livingSignificance_form.somewhere_needed`)
     - `Becoming.RootForms.BoundariesAndCensus.AllLiving` (`needs`: `Becoming.RootForms.BoundariesAndCensus.unrestricted_iff_livingSignificance_form.needs_all`, `fit`: `Becoming.RootForms.BoundariesAndCensus.unrestricted_iff_livingSignificance_form.all_needed`)
   - `recovery`: `Becoming.RootForms.BoundariesAndCensus.unrestricted_iff_livingSignificance_at_model`
   - `certificate`: `Becoming.RootForms.BoundariesAndCensus.unrestricted_iff_livingSignificance_certified`
   - Assessment: Holds. Keeps `sig` free while abstracting `M.realized` and `fun _ => True` via `SomewhereRealized` and `AllLiving` (Tests 1–9 PASS).

6. **`Becoming.Web.widens_iff_retains_adds`** (previously `free significance`)
   - `form`: `Becoming.RootForms.BoundariesAndCensus.widens_iff_retains_adds_form`
   - `hypotheses`:
     - `Becoming.RootForms.BoundariesAndCensus.UnrestrictedSig` (`needs`: `Becoming.RootForms.BoundariesAndCensus.widens_iff_retains_adds_form.needs_unrestricted`, `fit`: `Becoming.RootForms.BoundariesAndCensus.widens_iff_retains_adds_form.unrestricted_needed`)
   - `recovery`: `Becoming.RootForms.BoundariesAndCensus.widens_iff_retains_adds_at_model`
   - `certificate`: `Becoming.RootForms.BoundariesAndCensus.widens_iff_retains_adds_certified`
   - Assessment: Holds. Keeps `sig` free while capturing `Unrestricted sig` as `UnrestrictedSig sig` (Tests 1–9 PASS).

7. **`Becoming.Web.paths_one_object`** (previously `free significance`)
   - `form`: `Becoming.RootForms.BoundariesAndCensus.paths_one_object_form`
   - `hypotheses`:
     - `Becoming.RootForms.BoundariesAndCensus.SomewhereRealized` (`needs`: `Becoming.RootForms.BoundariesAndCensus.paths_one_object_form.needs_somewhere`, `fit`: `Becoming.RootForms.BoundariesAndCensus.paths_one_object_form.somewhere_needed`)
     - `Becoming.RootForms.BoundariesAndCensus.RealizesAs` (`needs`: `Becoming.RootForms.BoundariesAndCensus.paths_one_object_form.needs_realizes`, `fit`: `Becoming.RootForms.BoundariesAndCensus.paths_one_object_form.realizes_needed`)
     - `Becoming.RootForms.BoundariesAndCensus.AllLiving` (`needs`: `Becoming.RootForms.BoundariesAndCensus.paths_one_object_form.needs_all`, `fit`: `Becoming.RootForms.BoundariesAndCensus.paths_one_object_form.all_needed`)
   - `recovery`: `Becoming.RootForms.BoundariesAndCensus.paths_one_object_at_model`
   - `certificate`: `Becoming.RootForms.BoundariesAndCensus.paths_one_object_certified`
   - Assessment: Holds. Unifies all three biconditionals of `Web.paths_one_object` with `sig` free, meeting `SomewhereRealized` via `Nat.le.refl` constructor (`0` theorems in `recovery_uses`; Tests 1–9 PASS).

---

## 2. Strict `relational_part` Entries — Passing Tests 1–8, Obstructed at Test 9 (`14` New Rows)

### A. `Becoming.RootForms.Connected` (`12` `connected` Rows)

Every one of the `12` entries below passes Tests 1–8 of `tools/research/boundary_check.lean` and fails ONLY Test 9 (`the discharge condition fails`), as independently confirmed in `U4C-CONNECTED-NOTES.md`:

1. **`Becoming.Amounts.rests`**
   - `relational_part`: `Becoming.RootForms.Connected.ends_not_recurring` (`ProgressOrder`, `ReachesAlong`, `LosesAt`, `EndsFrom`; `Becoming.RootForms.Connected.rests_at_model`, `Becoming.RootForms.Connected.rests_certified`)
   - Test 9 obstruction: `[Nat.le_refl, Nat.le_trans, Nat.le_succ_of_le, _private.Becoming.RootForms.Connected.0.Becoming.RootForms.Connected.nat_le_reaches_from, Becoming.Amounts.falls_end]`

2. **`Becoming.Web.Carries.active_not_recurring`**
   - `relational_part`: `Becoming.RootForms.Connected.ends_not_recurring` (`Becoming.RootForms.Connected.active_not_recurring_at_model`, `Becoming.RootForms.Connected.active_not_recurring_certified`)
   - Test 9 obstruction: `Nat` reachability + `[Becoming.Amounts.falls_end, Becoming.Amounts.whole_within, Becoming.le_of_add_le_add_right]`

3. **`Becoming.Web.Unceasing.rises`**
   - `relational_part`: `Becoming.RootForms.Connected.ends_not_recurring` (`Becoming.RootForms.Connected.unceasing_rises_at_model`, `Becoming.RootForms.Connected.unceasing_rises_certified`)
   - Test 9 obstruction: `Nat` reachability + `[Becoming.Web.stock_le, Becoming.Web.stock_lt, Becoming.Amounts.falls_end, Becoming.Amounts.whole_within, Becoming.le_of_add_le_add_right]`

4. **`Becoming.Web.Unceasing.activeRenewer_recurs`**
   - `relational_part`: `Becoming.RootForms.Connected.ends_not_recurring` (`Becoming.RootForms.Connected.activeRenewer_recurs_at_model`, `Becoming.RootForms.Connected.activeRenewer_recurs_certified`)
   - Test 9 obstruction: `Nat` reachability + `[Becoming.Web.stock_le, Becoming.Web.stock_lt, Becoming.Amounts.falls_end, Becoming.Amounts.whole_within, Becoming.le_of_add_le_add_right]`

5. **`Becoming.Pace.rule_until_reading`**
   - `relational_part`: `Becoming.RootForms.Connected.closed_holds_reached` (`ClosedRegion`, `HoldsAt`, `Reaches`; `Becoming.RootForms.Connected.rule_until_reading_at_model`, `Becoming.RootForms.Connected.rule_until_reading_certified`)
   - Test 9 obstruction: `[Eq.subst, Eq.symm, Nat.le_of_succ_le, _private.Becoming.RootForms.Connected.0.Becoming.RootForms.Connected.orbit_step_reaches, Becoming.Pace.paced_count]`

6. **`Becoming.Learnable.learnable_iff`**
   - `relational_part`: `Becoming.RootForms.Connected.learnable_iff_form` (`DirectedOrder`, `SameObs`, `CanonicalFrom`; `Becoming.RootForms.Connected.learnable_iff_at_model`, `Becoming.RootForms.Connected.learnable_iff_certified`)
   - Test 9 obstruction: `Nat` bounds + `Becoming.Learnable.prefixes_same`, `Becoming.Identification.firstFit_found`/`firstFit_sound`, `Becoming.Law.sameFuture_iff_below`, prefix congruences

7. **`Becoming.LearnableRuns.learnable_iff_tracks`**
   - `relational_part`: `Becoming.RootForms.Connected.learnable_iff_tracks_form` (`DirectedOrder`, `ObsFixed`, `FixedAgrees`, `CanonicalFrom`; `Becoming.RootForms.Connected.learnable_iff_tracks_at_model`, `Becoming.RootForms.Connected.learnable_iff_tracks_certified`)
   - Test 9 obstruction: `Becoming.LearnableRuns.guess_fixedThrough`, `Becoming.LearnableRuns.course_same`, `Becoming.Law.alike_iff_sameFuture`, `Becoming.Branching.law_run_state`, plus #6 lemmas

8. **`Becoming.RegimeMargin.Adjusted.comes_to_rest`**
   - `relational_part`: `Becoming.RootForms.Connected.comes_to_rest_form` (`ReachesFixed`, `FixedIsRest`, `StillFromFixed`; `Becoming.RootForms.Connected.comes_to_rest_at_model`, `Becoming.RootForms.Connected.comes_to_rest_certified`)
   - Test 9 obstruction: `[Becoming.RegimeMargin.Adjusted.comes_to_rest, Eq.subst, Eq.symm, Becoming.RegimeMargin.Adjusted.fixed_iff, Eq.trans, congrArg, Nat.one_mul, Becoming.Law.orbit_mul, Becoming.Law.orbit_add]`

9. **`Becoming.RegimeMargin.Adjusted.falls_iff_below`**
   - `relational_part`: `Becoming.RootForms.Connected.falls_iff_below_form` (`ClosedDownIn`, `ExactInBand`, `InBandCut`; `Becoming.RootForms.Connected.falls_iff_below_at_model`, `Becoming.RootForms.Connected.falls_iff_below_certified`)
   - Test 9 obstruction: `[Becoming.RegimeMargin.Adjusted.falls_of_below, Nat.le_refl, Becoming.RegimeMargin.Adjusted.rests_iff_falling, Becoming.RegimeMargin.leading_true, Nat.lt_or_ge, Nat.lt_of_le_of_lt, Nat.lt_succ_of_le, Nat.le_of_lt_succ, Eq.trans, Eq.symm, Becoming.RegimeMargin.leading_false]`

10. **`Becoming.RegimeMargin.Coupled.threshold_falls`**
    - `relational_part`: `Becoming.RootForms.Connected.threshold_falls_form` (`AntiMonotone`, `BelowThreshold`, `NotAtThreshold`, `OrderSplit`; `Becoming.RootForms.Connected.threshold_falls_at_model`, `Becoming.RootForms.Connected.threshold_falls_certified`)
    - Test 9 obstruction: `Becoming.RegimeMargin.Coupled.ends_of_below`, `Becoming.RegimeMargin.Coupled.ends_iff`, `Becoming.RegimeMargin.leading_le`/`true`/`false`, `decide_eq_true`, `Nat` subtraction/addition cancellation

11. **`Becoming.RegimeMargin.Drawn.run_shape`**
    - `relational_part`: `Becoming.RootForms.Connected.run_shape_form` (`WithinNext`, `StepAlong`, `SplitStep`, `ClimbsExclusive`, `SinksExclusive`, `StepMono`, `ReachesShift`; `Becoming.RootForms.Connected.run_shape_at_model`, `Becoming.RootForms.Connected.run_shape_certified`)
    - Test 9 obstruction: `[Becoming.RegimeMargin.Drawn.given_le_level, Becoming.RegimeMargin.Drawn.climbs_or_sinks, Eq.symm, Or.elim, Becoming.RegimeMargin.Drawn.step_mono, Becoming.«所闭之自反», Becoming.«所闭之传递», Becoming.«缘在所闭»]`

12. **`Becoming.act_courses_unselected`**
    - `relational_part`: `Becoming.RootForms.Connected.act_courses_unselected_form` (`WithinRel`, `AlikeOnClosure`, `SelectsAlike`; `Becoming.RootForms.Connected.act_courses_unselected_at_model`, `Becoming.RootForms.Connected.act_courses_unselected_certified`)
    - Test 9 obstruction: `Becoming.Flow.alike_within_coupling`, `Becoming.Flow.Balances.on`, `Becoming.ExchangeLaw.course_balances_iff`, and `ExchangeLaw.withAct_*` projection identities

### B. `Becoming.RootForms.BoundariesAndCensus` (`2` Non-`connected` Rows)

13. **`Becoming.Web.optimum_broken_iff`** (`at a represented model`)
    - `relational_part`: `Becoming.RootForms.BoundariesAndCensus.optimum_broken_iff_form` (`RisingRel`, `RoomRel`, `OptimumAt`, `StepMet`, `BelowOrder`; `Becoming.RootForms.BoundariesAndCensus.optimum_broken_iff_at_model`, `Becoming.RootForms.BoundariesAndCensus.optimum_broken_iff_certified`)
    - Test 9 obstruction: `[Nat.lt_of_le_of_lt, Nat.ge_of_not_lt]` (`Nat` order transitivity cannot be expressed as a definitional equivalence bridge).

14. **`Becoming.Flow.Balances.comparison_within_response`** (`balance in its statement`)
    - `relational_part`: `Becoming.RootForms.BoundariesAndCensus.comparison_within_response_form` (`CoversOutside`, `SameOrOutside`; `Becoming.RootForms.BoundariesAndCensus.comparison_within_response_at_model`, `Becoming.RootForms.BoundariesAndCensus.comparison_within_response_certified`)
    - Test 9 obstruction: `[Nat.le_trans, Nat.le_of_eq, Eq.symm, Becoming.Flow.Balances.differs_before, Becoming.Flow.not_differs_beyond_response, Becoming.Flow.Balances.on]`.

---

## 3. Verified Non-`connected`, Non-`balance/amounts` Obstructions (`3` New Rows) & Exhaustive `50`-Row `balance`/`amounts` Audit

Full per-row proofs and structural classifications live in `U4C-IRREDUCIBILITY-AUDIT.md`:
- **Target 1 verified obstructions (`3`)**:
  - `Becoming.Limit.identifies_iff_tracks`: 0-hypothesis `Iff.rfl` (`Identifies := Tracks`) carrying `Nat`/`≤`.
  - `Becoming.Weighting.widens_iff_every_positive`: 0-hypothesis `Nat` weighted-sum equivalence (`weighed`).
  - `Becoming.CensusWebs.keep_pace` (`counting`): `CountsAcross` carries `Nat` step totals (`n = k + m`, failing Test 2) and requires `CountsAcross.keep_pace` / `Counts.over_stretch` (failing Test 9).
- **Target 2 exhaustive `50`-row audit (`32` `balance in its statement` + `18` `amounts`)**:
  - `2` rows with strict `relational_part` passing Tests 1–8 (`Becoming.Flow.no_new_dependence` in `RootForms.lean`; `Becoming.Flow.Balances.comparison_within_response` in `BoundariesAndCensus.lean`).
  - `48` rows provably irreducibly arithmetic or conservation-ledger statements across the 6 structural families (`Flow.Balances` exchange, coupling-blindness/pool-selection conservation induction, `Optimum` / `Web.frontier_*`, `RegimeMargin`, `SelectionTerm`/`GroupEnding`/`Reproduction`, and `carried_iff_rising`/`Remainder`/`Gain`/`World`).
