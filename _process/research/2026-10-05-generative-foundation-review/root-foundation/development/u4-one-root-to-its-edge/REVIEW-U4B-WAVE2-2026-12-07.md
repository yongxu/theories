# Wave 2 Review of `shared-laws.json` Boundary Lifting and Lower-Bound Obstructions

7 December 2026. Audit and formal lifting closure for Item #5 (`shared-laws.json`: `18` `connected` + `12` local-model rows) across `Becoming.RootForms.Processes` and `Becoming.RootForms.Persistence` (static-verified under `EXACT_LEAN=0`; awaiting Heavy Slot 24 `LEAN GO` for kernel compilation, `boundary_check.lean`, and `shared_laws.py` regeneration).

---

## 1. Three New Standing 2 (`under a stated hypothesis`) Lifts

### 1.1 `Becoming.Web.selfValuation_significant_iff` (from `connected` → `under a stated hypothesis`)
- `form`: `Becoming.RootForms.Processes.significant_iff_held_form`
- `hypotheses`:
  - `Becoming.RootForms.Processes.HeldRel` (`needs`: `Becoming.RootForms.Processes.significant_iff_held_form.needs_held`, `fit`: `Becoming.RootForms.Processes.significant_iff_held_form.held_needed`)
  - `Becoming.RootForms.Processes.SharesRule` (`needs`: `Becoming.RootForms.Processes.significant_iff_held_form.needs_sharesSpec`, `fit`: `Becoming.RootForms.Processes.significant_iff_held_form.sharesSpec_needed`)
- `recovery`: `Becoming.RootForms.Processes.selfValuation_significant_iff_at_model`
- `certificate`: `Becoming.RootForms.Processes.selfValuation_significant_iff_certified`
- Assessment: Reuses the already-verified root form `Becoming.RootForms.Processes.significant_iff_held_form` directly with zero extra bridges. `(W.selfValuation rel sig).Held` holds constructively by `fun e _ _ => ⟨e.1, fun _ _ h => h⟩` (`WithinClosure.refl`), and `Neutral (W.selfValuation rel sig).shares` matches `SharesRule` by definition (`fun _ _ _ => Iff.rfl`). Zero amounts, zero non-bridge theorem calls in recovery (`Tests 1–9`).

### 1.2 `Becoming.forced_iff_center` (from `connected` → `under a stated hypothesis`)
- `form`: `Becoming.RootForms.Processes.forced_iff_center_form`
- `hypotheses`:
  - `Becoming.RootForms.Processes.OwnCenter` (`needs`: `Becoming.RootForms.Processes.forced_iff_center_form.needs_ownSpec`, `fit`: `Becoming.RootForms.Processes.forced_iff_center_form.ownSpec_needed`)
  - `Becoming.RootForms.Processes.InvariantAcross` (`needs`: `Becoming.RootForms.Processes.forced_iff_center_form.needs_invSpec`, `fit`: `Becoming.RootForms.Processes.forced_iff_center_form.invSpec_needed`)
- `bridges`: `Becoming.RootForms.Processes.subTrue_empty_boundary_iff`, `Becoming.RootForms.Processes.standpointInvariant_iff_closed`
- `recovery`: `Becoming.RootForms.Processes.forced_iff_center_at_model`
- `certificate`: `Becoming.RootForms.Processes.forced_iff_center_certified`
- Assessment: `OwnCenter` and `InvariantAcross` (`«闭»` over fixed `(t, g)` pairs) contain zero amounts (`Test 2`), `Nat` enters only as an opaque index parameter `I := Nat` in recovery, both countermodels over `Unit`/`Bool` are non-vacuous (`Tests 4–5`), and both declared bridges (`Becoming.RootForms.Processes.subTrue_empty_boundary_iff`, `Becoming.RootForms.Processes.standpointInvariant_iff_closed`) are `Iff` equivalences proved solely from `Init` constructors and `Eq.subst` (`Tests 1–9`).

### 1.3 `Becoming.Web.significance_undetermined` (from `at a represented model` → `under a stated hypothesis`)
- `form`: `Becoming.RootForms.Processes.significance_undetermined_form`
- `hypotheses`:
  - `Becoming.RootForms.Processes.LivingEvent` (`needs`: `Becoming.RootForms.Processes.significance_undetermined_form.needs_alive`, `fit`: `Becoming.RootForms.Processes.significance_undetermined_form.alive_needed`)
- `recovery`: `Becoming.RootForms.Processes.significance_undetermined_at_model`
- `certificate`: `Becoming.RootForms.Processes.significance_undetermined_certified`
- Assessment: `LivingEvent` (`«则»`) holds of `e` directly from `alive : W.active e.2 e.1 ∧ ¬ W.UnderminingAt e.2 e.1` by `fun _ _ _ => alive` (`0` theorem calls), while empty-significance `Retains` / `¬ Adds` and `True` / `False` `Significant` parts unfold definitionally without any `Nat` arithmetic (`Tests 1–9`).

---

## 2. New `connected` Relational Part (`Tests 1–8` Pass, Sharp Test 9 Obstruction)

### 2.1 `Becoming.Pace.rule_until_reading`
- `relational_part`: `Becoming.RootForms.Persistence.closed_holds_reached`
- `recovery`: `Becoming.RootForms.Persistence.rule_until_reading_at_model`
- `certificate`: `Becoming.RootForms.Persistence.rule_until_reading_certified`
- Assessment: Captures persistence of the initial rule `(Pace.paced f h reads c n).2 = c.2` under `«闭含所闭»` along `m → m + 1 ∧ m < r` (`Tests 1–8`); Test 9 honestly fails because recovery requires `Pace.paced_succ` and `Nat` step induction (`nat_step_reaches_below`).

---

## 3. Sharp Test 2 / Test 9 Lower-Bound Obstructions (No Faked Lifts)

### 3.1 Remaining `connected` Rows (`15` additional rows alongside `Pace.rule_until_reading`)
1. Already verified in `REVIEW-U4B-LIFTING-2026-12-07.md` (`4` rows with `relational_part` in `Becoming.RootForms.Persistence`):
   - `Becoming.RegimeMargin.Coupled.Indexed.ends_downstream` (`Becoming.RootForms.Persistence.closed_holds_reached`, Test 9 obstructed by `ends_of_partner` `Nat` drain arithmetic).
   - `Becoming.ClosedCapture.lock_outlives_loss` (`Becoming.RootForms.Persistence.closed_holds_reached`, Test 9 obstructed by `Nat` addition `b + t` and `Pace.paced_succ`).
   - `Becoming.RuleCapture.uniform_locks` (`Becoming.RootForms.Persistence.closed_holds_reached`, Test 9 obstructed by `Pace.paced_succ` and `Nat` order).
   - `Becoming.RuleCapture.favouring_locks` (`Becoming.RootForms.Persistence.closed_holds_along`, Test 9 obstructed by `Nat` step induction and `Pace.paced_succ`).
2. `«尽则不或屡»` non-recurrence cluster (`4` rows):
   - `Becoming.Amounts.rests`: intrinsically quantifies over `g : Nat → A`, `T ≤ t` (`Nat`, `LE.le`), and `M.times m ε`, calling `Amounts.falls_end` / `Kernel.DissipativeOpen.orderedScale_times_lfp` (`Nat` induction on `m`). Blocked at Test 2 (`Nat`/`LE.le` disallowed in `hypotheses`) and Test 9 (`falls_end`).
   - `Becoming.Web.Carries.active_not_recurring`: depends on `Nat`-valued reserve `r : Nat → F → Nat`, `W.Carries r` (`<` / `≤` on `Nat`), and `falls_not_recurring` (`Nat` well-founded descent). Blocked at Test 2 and Test 9.
   - `Becoming.Web.Unceasing.rises` & `Becoming.Web.Unceasing.activeRenewer_recurs`: depend on `W.stock cs` (`Nat` list sums), `W.Falls` (`Nat` `<`), `stock_le`/`stock_lt` (`Nat.add_lt_add_of_lt_of_le`), and `falls_not_recurring`. Blocked at Test 2 and Test 9.
3. `Learnable` finite-carrier pigeonhole cluster (`2` rows):
   - `Becoming.Learnable.learnable_iff`: forward direction uses `agree_of_predicts_both` (`Nat.le_trans`, `Nat.le_add_*`), and backward direction uses pigeonhole `Law.sameFuture_iff_below` at `l.length + l.length - 1` (`Becoming.revisits_within`) plus `Identification.firstFit_found` / `firstFit_sound`. Blocked at Test 2 (`T ≤ t`) and Test 9 (pigeonhole + `firstFit`).
   - `Becoming.LearnableRuns.learnable_iff_tracks`: calls `LearnableRuns.learnable_iff` (pigeonhole at `2 * l.length - 1`) and `agree_of_tracks` (`n + n'` `Nat` addition). Blocked at Test 2 and Test 9.
4. `RegimeMargin` potential-bound & threshold cluster (`4` rows):
   - `Becoming.RegimeMargin.Adjusted.comes_to_rest`: proves `N ≤ hi + hi + hi + 3` via `Nat` subtraction potential `rests_from` and `band`. Blocked at Test 2 and Test 9.
   - `Becoming.RegimeMargin.Adjusted.falls_iff_below`: characterizes `RestsBelow A H (x, r) ↔ x < threshold A H hi r` via `leading_exact`, `Nat.lt_or_ge`, and `comes_to_rest`. Blocked at Test 2 and Test 9.
   - `Becoming.RegimeMargin.Coupled.threshold_falls`: proves `threshold ... y' ≤ threshold ... y` via `Indexed.threshold_falls`, `leading_falls`, and `Nat.lt_or_ge`. Blocked at Test 2 and Test 9.
   - `Becoming.RegimeMargin.Drawn.run_shape`: 5-way conjunction over `n + 1`, `n + 2`, `n + k` using `climbs_or_sinks`, `rising_on`, `falling_on` (`Nat` induction + `Drawn` total preorder subtraction axioms). Blocked at Test 2 and Test 9.
5. Balance-coupled selection gap (`1` row):
   - `Becoming.act_courses_unselected`: explicitly derives `L.Balances W` from `ExchangeLaw.Feasible` via `ExchangeLaw.course_balances_iff` and proves level agreement at coupled conditions by `Nat` step induction (`Flow.act_unselected` / `Flow.unselected_beyond_coupling_responsive`), touching balance anchors `Becoming.Flow.Balances` and `Becoming.Flow.BalancesOn`. Blocked at Test 9 (balance + `Nat` step induction) and `D5` (balance anchors in closure).

### 3.2 Remaining Local-Model Rows (`11` rows: `7` `at a represented model` + `3` `own carrier` + `1` `at its model`)
1. Already verified in `REVIEW-U4B-LIFTING-2026-12-07.md` (`7` rows):
   - `Becoming.Dependence.differenceOnlyTogether_iff` (constructive `Determined P` / `Nat.lt_or_ge` Test 9 obstruction).
   - `Becoming.SharedCodes.run_agrees_every_start_iff` (`Nat` index arithmetic + `[DecidableEq]` Test 9 obstruction).
   - `Becoming.Renewable.no_exact_finite_reading` (closed-value model constants + `h : Nat` Test 3 & Test 9 obstruction).
   - `Becoming.Web.transmits_at_iff` (propositional tautology + `Nat` `NeedsWithinAt`).
   - `Becoming.Web.renewingAt_iff_over_all` (definitional biconditional).
   - `Becoming.ExchangeLaw.response_not_fixed_by_coupling` (`Decidable` + `Nat`-valued `ExchangeLaw` inequality, Tests 2, 3, 9 obstruction).
   - `Becoming.Ideals.verifiableBy_iff_interior` (definitional `Iff.rfl` tautology).
2. Newly audited in Wave 2 (`4` rows):
   - `Becoming.Limit.identifies_iff_tracks` (`Becoming/LimitVerification.lean:420`): definitional `Iff.rfl` (`Identifies g H ↔ Tracks g fun _ r => H r`) over `Nat` stabilization (`n ≤ k`). Keeping it unlifted at a represented model is mathematically honest.
   - `Becoming.Web.optimum_broken_iff` (`Becoming/Optimum.lean:732`): compares `Nat` levels/needs (`o c < W.need t (dep c) c`), calls `Optimum.least_of_room`, and constructs `DiscreteDissipative Nat natOrderedScale` using `Becoming.Kernel.DissipativeOpen.natOrderedScale_rightCancellative` (a balance anchor). Blocked at Test 2 (`Nat`/`<`) and Test 9 (`Optimum.least_of_room` + balance cancellation).
   - `Becoming.Weighting.widens_iff_every_positive` (`Becoming/Weightings.lean:1130`): quantifies over positive `Nat` weightings (`weighed items w b < weighed items w a`) on finite lists (`weighed_lt_of_widens`, `outweighs`, `weighed_le_of_includes`). Blocked at Test 2 and Test 9 (`List`/`Nat` weighted sums).
   - `Becoming.PartForms.goAlike` (`Becoming/Mechanism.lean:389`): concrete model witness `GoAlike process Prod.fst` (`standing: "at its model", verified: true` in `REVIEW-U4-RECORD.md`). Stays `at its model`.
