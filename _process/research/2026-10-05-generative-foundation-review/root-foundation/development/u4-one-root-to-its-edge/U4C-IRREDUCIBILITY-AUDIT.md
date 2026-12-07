# U4C Boundary, Census, and Irreducibility Audit

7 December 2026. Track 2 Author B (`u4c-boundaries`) audit covering:
1. All **9** remaining non-`connected`, non-`balance/amounts` distance/counting rows (`one-root-to-its-edge.md` lines 144–158 plus line 67 `Becoming.CensusWebs.keep_pace`) not already resolved in `REVIEW-U4B-LIFTING-2026-12-07.md`.
2. Exhaustive structural audit of all **50** `balance in its statement` (`32`) and `amounts` (`18`) rows in `one-root-to-its-edge.json`, classifying every row by structural family and separating nontrivial purely relational skeletons (`relational_part` passing Tests 1–8 of `tools/research/boundary_check.lean`) from irreducibly arithmetic/conservation-ledger statements.
3. Closure of the full **117**-declaration U4 classification audit (combined with `u4c-connected` on the `18` `connected` rows).

All Lean declarations live in `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/RootForms/BoundariesAndCensus.lean` (`93` theorems, `130` declarations, `0` axioms `[]`, `0` warnings `unclean: []` via `scratch_build.py` with `LEAN_NUM_THREADS=1`).

---

## Part I. Target 1 — Remaining Non-`connected`, Non-`balance/amounts` Rows (9 Rows)

### A. Standing 2 (`under a stated hypothesis`) Recoveries — Passing `boundary_check.lean` Tests 1–9

All 5 rows below pass every test (Tests 1–9) of `tools/research/boundary_check.lean` with `failures: []`, `0` axioms, and `0` extra theorems in `recovery_uses`:

1. **`Becoming.Web.significance_undetermined`** (`Becoming/Significance.lean:419`; previously `at a represented model`)
   - `form`: `Becoming.RootForms.BoundariesAndCensus.significance_undetermined_form`
   - `hypotheses`:
     - `Becoming.RootForms.BoundariesAndCensus.LivingPoint` (`needs`: `Becoming.RootForms.BoundariesAndCensus.significance_undetermined_form.needs_alive`, `fit`: `Becoming.RootForms.BoundariesAndCensus.significance_undetermined_form.alive_needed`)
   - `recovery`: `Becoming.RootForms.BoundariesAndCensus.significance_undetermined_at_model`
   - `certificate`: `Becoming.RootForms.BoundariesAndCensus.significance_undetermined_certified`
   - Assessment: Abstracts `W.Admits` to `admits : L → T → F → Prop` and `W.active e.2 e.1 ∧ ¬ W.UnderminingAt e.2 e.1` to `living : F × T → Prop`. `LivingPoint` (`living e ∧ «一» e e`) captures the sole non-redundant hypothesis over `Unit × Unit`; recovery uses only `significance_undetermined_form` and `True.intro` constructor.

2. **`Becoming.PartForms.goAlike`** (`Becoming/MoveFormation.lean:270`; previously `at its model`)
   - `form`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_form`
   - `hypotheses`:
     - `Becoming.RootForms.BoundariesAndCensus.PartDetermined` (`needs`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_form.needs_determined`, `fit`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_form.determined_needed`)
     - `Becoming.RootForms.BoundariesAndCensus.MoveLumped` (`needs`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_form.needs_own`, `fit`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_form.own_needed`)
     - `Becoming.RootForms.BoundariesAndCensus.CoupledSpec` (`needs`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_form.needs_coupledSpec`, `fit`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_form.coupledSpec_needed`)
     - `Becoming.RootForms.BoundariesAndCensus.AlikeProj` (`needs`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_form.needs_alike`, `fit`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_form.alike_needed`)
     - `Becoming.RootForms.BoundariesAndCensus.BothSteps` (`needs`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_form.needs_steps`, `fit`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_form.steps_needed`)
   - `recovery`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_at_model`
   - `certificate`: `Becoming.RootForms.BoundariesAndCensus.partForms_goAlike_certified`
   - Assessment: Universe-polymorphic (`u, v, w`) root form expressing part-determined coupled invariance (`«定后»` and `«静»`). All 5 countermodels over `ULift Bool` / `PUnit` are non-vacuous; recovery discharges by definitions alone (`0` extra theorems).

3. **`Becoming.unrestricted_iff_livingSignificance`** (`Becoming/Relevance.lean:137`; previously `free significance`)
   - `form`: `Becoming.RootForms.BoundariesAndCensus.unrestricted_iff_livingSignificance_form`
   - `hypotheses`:
     - `Becoming.RootForms.BoundariesAndCensus.SomewhereRealized` (`needs`: `Becoming.RootForms.BoundariesAndCensus.unrestricted_iff_livingSignificance_form.needs_somewhere`, `fit`: `Becoming.RootForms.BoundariesAndCensus.unrestricted_iff_livingSignificance_form.somewhere_needed`)
     - `Becoming.RootForms.BoundariesAndCensus.AllLiving` (`needs`: `Becoming.RootForms.BoundariesAndCensus.unrestricted_iff_livingSignificance_form.needs_all`, `fit`: `Becoming.RootForms.BoundariesAndCensus.unrestricted_iff_livingSignificance_form.all_needed`)
   - `recovery`: `Becoming.RootForms.BoundariesAndCensus.unrestricted_iff_livingSignificance_at_model`
   - `certificate`: `Becoming.RootForms.BoundariesAndCensus.unrestricted_iff_livingSignificance_certified`
   - Assessment: `Nat` enters `Frame S A (F × Nat)` only as an uninterpreted step index `T`. Abstracting `M.realized` and `fun _ => True` via `SomewhereRealized` and `AllLiving` (`«则» «一» ...`) gives a clean 2-hypothesis root form keeping `sig` free; both countermodels are non-vacuous over `Unit`.

4. **`Becoming.Web.widens_iff_retains_adds`** (`Becoming/Significance.lean:350`; previously `free significance`)
   - `form`: `Becoming.RootForms.BoundariesAndCensus.widens_iff_retains_adds_form`
   - `hypotheses`:
     - `Becoming.RootForms.BoundariesAndCensus.UnrestrictedSig` (`needs`: `Becoming.RootForms.BoundariesAndCensus.widens_iff_retains_adds_form.needs_unrestricted`, `fit`: `Becoming.RootForms.BoundariesAndCensus.widens_iff_retains_adds_form.unrestricted_needed`)
   - `recovery`: `Becoming.RootForms.BoundariesAndCensus.widens_iff_retains_adds_at_model`
   - `certificate`: `Becoming.RootForms.BoundariesAndCensus.widens_iff_retains_adds_certified`
   - Assessment: Abstracting `W.Admits (q t) t f` to `admits : L → T → F → Prop` and `Unrestricted sig` to `UnrestrictedSig sig` (`«则» «一» ...`) yields a 1-hypothesis root form keeping `sig` free, non-vacuous over `Bool`/`Unit`, passing Tests 1–9.

5. **`Becoming.Web.paths_one_object`** (`Becoming/Relevance.lean:168`; previously `free significance`)
   - `form`: `Becoming.RootForms.BoundariesAndCensus.paths_one_object_form`
   - `hypotheses`:
     - `Becoming.RootForms.BoundariesAndCensus.SomewhereRealized` (`needs`: `Becoming.RootForms.BoundariesAndCensus.paths_one_object_form.needs_somewhere`, `fit`: `Becoming.RootForms.BoundariesAndCensus.paths_one_object_form.somewhere_needed`)
     - `Becoming.RootForms.BoundariesAndCensus.RealizesAs` (`needs`: `Becoming.RootForms.BoundariesAndCensus.paths_one_object_form.needs_realizes`, `fit`: `Becoming.RootForms.BoundariesAndCensus.paths_one_object_form.realizes_needed`)
     - `Becoming.RootForms.BoundariesAndCensus.AllLiving` (`needs`: `Becoming.RootForms.BoundariesAndCensus.paths_one_object_form.needs_all`, `fit`: `Becoming.RootForms.BoundariesAndCensus.paths_one_object_form.all_needed`)
   - `recovery`: `Becoming.RootForms.BoundariesAndCensus.paths_one_object_at_model`
   - `certificate`: `Becoming.RootForms.BoundariesAndCensus.paths_one_object_certified`
   - Assessment: Unifies the three equivalences of `Web.paths_one_object` with `sig` kept free. `SomewhereRealized` is met at `W.paths` via `fun e => ⟨fun _ c => W.need e.2 e.1 c, fun _ _ => Nat.le.refl⟩` (using only the `Nat.le.refl` constructor, `0` theorems in `theoremsUsed`), `RealizesAs` and `AllLiving` by definitions alone; all 3 countermodels are non-vacuous, passing Tests 1–9.

### B. Strict `relational_part` — Passing Tests 1–8, Obstructed at Test 9

6. **`Becoming.Web.optimum_broken_iff`** (`Becoming/Optimum.lean:732`; `at a represented model`)
   - `relational_part`: `Becoming.RootForms.BoundariesAndCensus.optimum_broken_iff_form`
   - Supporting declarations:
     - Hypotheses: `Becoming.RootForms.BoundariesAndCensus.RisingRel` (`Becoming.RootForms.BoundariesAndCensus.optimum_broken_iff_form.needs_rising`, `Becoming.RootForms.BoundariesAndCensus.optimum_broken_iff_form.rising_needed`), `Becoming.RootForms.BoundariesAndCensus.RoomRel` (`Becoming.RootForms.BoundariesAndCensus.optimum_broken_iff_form.needs_room`, `Becoming.RootForms.BoundariesAndCensus.optimum_broken_iff_form.room_needed`), `Becoming.RootForms.BoundariesAndCensus.OptimumAt` (`Becoming.RootForms.BoundariesAndCensus.optimum_broken_iff_form.needs_optimum`, `Becoming.RootForms.BoundariesAndCensus.optimum_broken_iff_form.optimum_needed`), `Becoming.RootForms.BoundariesAndCensus.StepMet` (`Becoming.RootForms.BoundariesAndCensus.optimum_broken_iff_form.needs_stepMet`, `Becoming.RootForms.BoundariesAndCensus.optimum_broken_iff_form.stepMet_needed`), `Becoming.RootForms.BoundariesAndCensus.BelowOrder` (`Becoming.RootForms.BoundariesAndCensus.optimum_broken_iff_form.needs_belowOrder`, `Becoming.RootForms.BoundariesAndCensus.optimum_broken_iff_form.belowOrder_needed`)
     - Recovery / certificate: `Becoming.RootForms.BoundariesAndCensus.optimum_broken_iff_at_model`, `Becoming.RootForms.BoundariesAndCensus.optimum_broken_iff_certified`
   - Exact obstruction: Passes `boundary_check.lean` Tests 1–8 cleanly; **Test 9 fails** (`recovery_uses` includes `Nat.lt_of_le_of_lt` and `Nat.ge_of_not_lt`) because discharging `BelowOrder` (`¬ (o c < opt c) → o c < W.need t (dep c) c → opt c < W.need t (dep c) c`) requires `Nat` order transitivity (`≤` and `<` on `Nat`), which is an implication and not a definitional equivalence bridge.

### C. Verified Obstructions (3 Rows — Not Lifted)

7. **`Becoming.Limit.identifies_iff_tracks`** (`Becoming/LimitVerification.lean:420`; `at a represented model`)
   - Statement: `Identifies g H ↔ Tracks g fun _ r => H r`, proved by `Iff.rfl`.
   - Exact obstruction: `Identifies g H` unfolds by definition to `Tracks g fun _ r => H r`, and `Tracks` contains `Nat` and `≤` (`∀ r, ∃ n, ∀ k, n ≤ k → g k r = h k r`). Zero hypotheses exist in the row; like `Becoming.Ideals.verifiableBy_iff_interior` and `Becoming.Web.renewingAt_iff_over_all`, no non-redundant Standing 2 hypothesis exists without inventing spurious hypotheses.

8. **`Becoming.Weighting.widens_iff_every_positive`** (`Becoming/Weightings.lean:1130`; `own carrier`)
   - Statement: `WidensOn items a b ↔ ∀ w, Positive items w → weighed items w b < weighed items w a`.
   - Exact obstruction: Zero-hypothesis equivalence whose RHS quantifies over `w : X → Nat` (`0 < w x`) and compares weighted `Nat` sums (`weighed`). Proof constructs a tilted `Nat` weight `items.length + 1` (`outweighs`) and sums `Nat` values (`weighed_lt_of_widens`, `weighed_le_of_includes`). Fails Tests 1 (zero hypotheses), 2 (`Nat` amounts in any hypothesis characterizing `Positive`/`weighed`), and 9 (`Nat`-sum theorems in recovery). Note `Weighting.grammar_widens_iff_every_positive` (`Weightings.lean:1152`) already states the root-facing side (`«广» (admittedOn items a) (admittedOn items b) ↔ ...`).

9. **`Becoming.CensusWebs.keep_pace`** (`Becoming/Listing.lean:1049`; `counting`)
   - Statement: `(arose : CountsAcross (fun _ => fs) (fun t f => W.Arises t f) (steps S n) A) → (ceased : CountsAcross (fun _ => fs) (fun t f => W.Ceases t f) (steps S n) D) → A ≤ fs.length + D ∧ D ≤ fs.length + A`.
   - Exact Test 2 / Test 9 wall:
     1. `CountsAcross` (`Becoming/Decidedness.lean:295`) is defined recursively on `List Nat` and `Nat` totals (`n = k + m`), so any hypothesis unpacking `arose`/`ceased` names `Nat` and `HAdd.hAdd` (failing **Test 2**).
     2. Unlike `Listed.coming_of_ceasing` (whose conclusion is order-theoretic: repeated ceasing forces repeated coming along a run, matching `«定后前者在前则亡屡者生屡»`), `keep_pace` states a **quantitative two-sided arithmetic bound** `A ≤ fs.length + D ∧ D ≤ fs.length + A` over an arbitrary (possibly duplicating) list `fs` without decidedness (`Counts.over_stretch` applies `Decidable.of_not_not` over `steps S (n + 1)` to reduce to `balance_over_stretch_on : h' + D = h + A`).
     3. Discharging the two-sided `Nat` inequality from `CountsAcross` requires `CountsAcross.keep_pace` / `Counts.over_stretch` (failing **Test 9**), and no two-sided stretch census law exists in `Becoming.GrammarLaws`. Hence `Becoming.CensusWebs.keep_pace` honestly remains `counting`.

---

## Part II. Target 2 — Exhaustive Audit of All 50 `balance in its statement` (`32`) and `amounts` (`18`) Rows

Every one of the `50` rows (`32` `balance in its statement` + `18` `amounts`) in `one-root-to-its-edge.json` was inspected in Lean source and classified into six structural families (`15 + 8 + 9 + 2 + 11 + 5 = 50`).

### Summary Verdict Across the 50 Rows

- **Rows with a verified nontrivial purely relational `relational_part` (2 rows total):**
  1. `Becoming.Flow.no_new_dependence` — existing `Becoming.RootForms.descent_forms_no_dependence` (`RootForms.lean`, Tests 1–8 pass; Test 9 obstructed by `Flow.descends_of_comes`).
  2. `Becoming.Flow.Balances.comparison_within_response` — **NEW** `Becoming.RootForms.BoundariesAndCensus.comparison_within_response_form` (`BoundariesAndCensus.lean`, Tests 1–8 pass; Test 9 obstructed by `Nat` balance conservation `not_differs_beyond_response`, `balances.differs_before`, `Nat.decEq`).
- **Provably irreducibly arithmetic / conservation-ledger rows (48 rows):**
  Every remaining row either equates/bounds `Nat` quantities directly in its conclusion (stock sums, weighted totals, capacities, `Nat` drain horizons, Price-equation products, cut remainders, `H + y` tipping thresholds) or derives `W.level` / `L.take` / `L.give` equality/bounds by induction over the step-by-step `Nat` conservation equation `W.level (t + 1) c + L.taken t c = W.level t c + L.given t c` (`add_right_cancel` / `Nat` cancellation).

---

### Family 1: `Flow.Balances` & Conservation-Ledger Exchange (`15` rows, all `balance in its statement`)

| # | Declaration | Source | Relational Part / Irreducibility Classification |
|---|---|---|---|
| B02 | `Becoming.Flow.Balances.comparison_within_response` | `Response.lean:286` | **Nontrivial `relational_part`**: `Becoming.RootForms.BoundariesAndCensus.comparison_within_response_form` (`CoversOutside`, `SameOrOutside`, recovery `comparison_within_response_at_model`, certificate `comparison_within_response_certified`). Passes Tests 1–8; Test 9 fails on `Nat.le_trans`, `Nat.le_of_eq`, `Eq.symm`, `Flow.Balances.differs_before`, `Flow.not_differs_beyond_response`, `Flow.Balances.on`. |
| B13 | `Becoming.Flow.no_new_dependence` | `Transmission.lean:531` | **Existing nontrivial `relational_part`**: `Becoming.RootForms.descent_forms_no_dependence` (`RootForms.lean:97`, Tests 1–8; Test 9 fails on `Flow.descends_of_comes`). |
| B03 | `Becoming.Flow.Balances.consumption_ends_with_feeders` | `Interdependence.lean:235` | Irreducibly arithmetic: concludes `n ≤ W.level T c` by draining `W.level` one `Nat` unit per step via `balances`. |
| B04 | `Becoming.Flow.Balances.renewedBy` | `Flow.lean:534` | Irreducibly arithmetic: uses `Balances` (`W.level t c < W.level (t + 1) c → 0 < L.given t c`) and `total_pos` over `L.present t` (`0 < total`). |
| B05 | `Becoming.Flow.Balances.retains_iff_within_margin` | `Retaining.lean:247` | Irreducibly arithmetic: exact cumulative conservation ledger `W.need t f c + total (steps 0 t) (partTaken) ≤ l t c + total (steps 0 t) (partGiven)`. |
| B06 | `Becoming.Flow.Balances.widens_iff_others_within` | `OwnWidening.lean:146` | Irreducibly arithmetic: same cumulative `Nat` conservation-margin inequality on `own f = false`. |
| B07 | `Becoming.Flow.Dissipative.opens` | `Dissipation.lean:452` | Irreducibly arithmetic: uses `Dissipative` (`W.stock ds (t + 1) < W.stock ds t` on `Nat` stock) to refute `∀ t, T ≤ t → L.ClosedAt ds t`. |
| B08 | `Becoming.Flow.More.replenishment_unbounded` | `Flow.lean:757` | Irreducibly arithmetic: concludes `¬ ∀ t, T₀ ≤ t → L.replenishment cs t ≤ R` from cumulative `Nat` stock balance and `L.More cs` (`R < L.takers`). |
| B11 | `Becoming.Flow.change_recurs_iff` | `Locality.lean:320` | Irreducibly arithmetic: proved via `recurs_iff_unmet` using well-founded descent on `W.stock (stand t) t : Nat`. |
| B12 | `Becoming.Flow.continuing_excludes` | `Exclusion.lean:246` | Irreducibly arithmetic: proves `¬ ∀ j, j < W.level T c + 1 → ...` by `Nat` stock drain across `W.level T c + 1` steps under `TakesAll`. |
| B14 | `Becoming.Flow.outrun_below` | `Exclusion.lean:138` | Irreducibly arithmetic: proves `W.level T c < n + m → ∀ k, W.level (T + n + k) c < m` by `Nat` excess accumulation (`excess_bounded_at`). |
| B15 | `Becoming.Flow.restores` | `Admission.lean:733` | Irreducibly arithmetic (and concrete witness): closed `Adapting.web` model (`need := 1`, `level := 0`, `Flow.still`) with `Nat` checks failing Test 3 (`closedValue`) and Test 2 (`Nat`). |
| B19 | `Becoming.Flow.uptake_needs_replenishment` | `Flow.lean:598` | Irreducibly arithmetic: proves `¬ ∀ t, T ≤ t → L.replenishment cs t = 0` by `Nat` stock descent (`falls_not_recurring` on `W.stock cs`). |
| B26 | `Becoming.Web.Embodied.replenishes` | `Roles.lean:620` | Irreducibly arithmetic: concludes `0 < L.replenishment cs t` from `W.Rises t x` and `Balances` (`rise_replenishes`). |
| B27 | `Becoming.Web.Whole.family_excess_ends` | `Wholes.lean:334` | Irreducibly arithmetic: uses `W.stock ds T < n + m` and `n` steps of `L.replenishment ds < L.uptake ds` (`Flow.family_excess_ends`) to force `¬ W.Arises` and `W.Ends w`. |

### Family 2: Coupling-Blindness, Exchange-Invariance & Pool Selection (`8` rows, all `balance in its statement`)

| # | Declaration | Source | Irreducibility Classification |
|---|---|---|---|
| B01 | `Becoming.Direction.widening_selected_by_pool` | `Direction.lean:160` | Irreducibly conservation-ledger: wraps `Flow.act_selected_by_pool` on `widens.2` (`W.Admits` difference at step `s`). Remaining conclusion parts use `s ≤ t` (`admits_through`) and contrapositive of conservation invariance (`Flow.act_unselected_pool`). |
| B09 | `Becoming.Flow.act_selected_by_pool` | `SelectionPool.lean:402` | Irreducibly conservation-ledger: combines `Flow.apart_beyond_pool` / `Flow.act_unselected_pool` (step-by-step `Nat` balance cancellation) with `s ≤ t` (`Web.admits_through`) and `Web.SelectsThrough.all`. |
| B10 | `Becoming.Flow.act_unselected` | `SelectionGap.lean:102` | Irreducibly conservation-ledger: step-by-step `Nat` conservation induction (`unselected_beyond_coupling_responsive`) showing `W.level s c = W'.level s c` on the coupling closure, then applying `SelectsThrough`. |
| B16 | `Becoming.Flow.unexcluded_beyond_coupling` | `Testing.lean:645` | Irreducibly conservation-ledger: `uncoupled_beyond_coupling` (`Nat` balance induction) followed by `Web.Excludes.not_of_alike`. |
| B17 | `Becoming.Flow.unselected_beyond_coupling` | `Selection.lean:345` | Irreducibly conservation-ledger: `uncoupled_beyond_coupling` (`Nat` balance induction) passed directly to `through : W.SelectsThrough`. |
| B18 | `Becoming.Flow.unselected_beyond_pool` | `Selection.lean:386` | Irreducibly conservation-ledger: `uncoupled_beyond_pool` (`Nat` balance induction) passed directly to `through : W.SelectsThroughAll`. |
| B31 | `Becoming.apart_only_downstream` | `Observation.lean:292` | Irreducibly conservation-ledger: proves `W.level t e = W'.level t e` for all `e` not downstream of `c` by `Nat` balance cancellation (`Flow.levels_related_until Flow.keptByExchange_eq`) at each step `0..t`. |
| B32 | `Becoming.counterfactual_is_course` | `Counterfactual.lean:630` | Irreducibly conservation-ledger: proves `W.level t c = levels t c` and `L.take/give = course.take/give` by `Nat` balance induction (`counterfactual_fixed`). |

### Family 3: `Optimum` & `Web.frontier_*` (`9` rows: `3` `balance in its statement` + `6` `amounts`)

| # | Declaration | Source | Standing & Irreducibility Classification |
|---|---|---|---|
| B22 | `Becoming.Optimum.mutual_beyond` | `Optimum.lean:1910` | `balance`: Irreducibly arithmetic — conclusion is exact `Nat` subtraction formula `o c = l c + restGiven - restTaken - capacity`. |
| B23 | `Becoming.Optimum.optimum_beyond` | `Optimum.lean:1667` | `balance`: Irreducibly arithmetic — conclusion is exact `Nat` subtraction formula `o c = l c + restGiven - restTaken - capacity`. |
| B28 | `Becoming.Web.course_lost_iff` | `Optimum.lean:2745` | `balance`: Irreducibly arithmetic — concludes `W.Lost c ↔ r < k` by equating re-optimizing steps (`course_beyond`) to `Nat` iteration `x + r - k`. |
| A11 | `Becoming.Web.Next.frontier_ends_drawn_first` | `Optimum.lean:7964` | `amounts`: Irreducibly arithmetic — optimizes `weighted w (leftBy R K)` (`Nat` weighted sums/products) with `K (t+1) z + R (K (t+1) z) ≤ z` and `w (t+1) < w t`. |
| A12 | `Becoming.Web.frontier_breaks_below` | `Optimum.lean:4581` | `amounts`: Irreducibly arithmetic — multi-step `Nat` sum `drawnOver R a (n+1)` and linear bound `w + q * n + e < r * n + m`. |
| A13 | `Becoming.Web.frontier_broken` | `Optimum.lean:4085` | `amounts`: Irreducibly arithmetic — optimizes `drawnOver R a (n+1)` (`Nat` sum over `n+1` steps) and `y + r ≤ k` to force `W.Broken 0 f c` and `W.level (t+1) c < m`. |
| A14 | `Becoming.Web.frontier_exhausts` | `Optimum.lean:6766` | `amounts`: Irreducibly arithmetic — proves `x (t+1) = 0` from `weighted w G` (`Nat` products `w (t+1) * G (t+1) z < w t * z`). |
| A15 | `Becoming.Web.frontier_keeps_stepwise` | `Optimum.lean:5472` | `amounts`: Irreducibly arithmetic — uses `drawnOver R a (n+1) + c * (n+1) ≤ worth a`, `r ≤ q + c`, `e < c` (`Nat` products & sums). |
| A16 | `Becoming.Web.frontier_rebuilds` | `Optimum.lean:7002` | `amounts`: Irreducibly arithmetic — equates `x (t+1) = rise G y s (t+1)` from `Nat` weighted supermodularity `w (t+1) * G (t+1) z + w t * z' < ...`. |

### Family 4: `RegimeMargin` (`2` rows, both `amounts`)

| # | Declaration | Source | Irreducibility Classification |
|---|---|---|---|
| A06 | `Becoming.RegimeMargin.Adjusted.ends_iff_below` | `RegimeMargin.lean:671` | Irreducibly arithmetic: characterizes `∃ n, ((Law.run (step A H) (x, r)).state n).1 = 0 ↔ x < H + y` via `Nat` threshold-drain arithmetic (`Nat.lt_or_ge`, `x + A x r - H`). |
| A07 | `Becoming.RegimeMargin.ends_iff_below` | `RegimeMargin.lean:736` | Irreducibly arithmetic: unadjusted case of `Adjusted.ends_iff_below`, same `Nat` threshold-drain arithmetic around `H + y`. |

### Family 5: `SelectionTerm`, `GroupEnding` & `Reproduction` (`11` rows: `4` `balance in its statement` + `7` `amounts`)

| # | Declaration | Source | Standing & Irreducibility Classification |
|---|---|---|---|
| B20 | `Becoming.GroupEnding.Flow.coupled_end_together` | `GroupEnding.lean:351` | `balance`: Irreducibly arithmetic — combines `Flow.family_excess_ends` (`Nat` stock drain `W.stock ds T < n + m`) with `total = 0`, `concordAmong = 0`, `discordAmong = 0`. |
| B21 | `Becoming.GroupEnding.Flow.family_childless` | `GroupEnding.lean:207` | `balance`: Irreducibly arithmetic — `Flow.family_excess_ends` (`Nat` stock drain) composed with 1-line activity gate `inactive_childless`. |
| B24 | `Becoming.Reproduction.Flow.closed_lineage_lowered` | `Reproduction.lean:667` | `balance`: Irreducibly arithmetic — `∃ t < W.stock ds 0, G.concordAt t + G.size t * G.raisedAt t < G.size t * G.loweredAt t` (`Nat` Price equation + `lineage_ends`). |
| B25 | `Becoming.Reproduction.Flow.lineage_ends` | `Reproduction.lean:628` | `balance`: Irreducibly arithmetic — `G.size (W.stock ds 0 + 1) = 0` by `Nat` pigeonhole sum bound (`reproducing_within`). |
| A02 | `Becoming.Flow.selected_le` | `Evolution.lean:231` | `amounts`: Irreducibly arithmetic — `selected ps kids (fun p => W.need t p c) ≤ selected ps kids (fun _ => W.level t c)` (`Nat` weighted sums `(kids p).length * W.need`). |
| A03 | `Becoming.Flow.selection_within` | `Evolution.lean:254` | `amounts`: Irreducibly arithmetic — `offspring ps kids b + lowered ... ≤ selected ... + raised ...` (`Nat` Price equation + `selected_le`). |
| A04 | `Becoming.Flow.transmitted_supported` | `Evolution.lean:303` | `amounts`: Irreducibly arithmetic — `W.need (t + 1) x c ≤ W.level t c + δ` from `Nat` addition/transitivity on `W.need (t + 1) x c ≤ W.need t g c + δ`. |
| A05 | `Becoming.GroupEnding.Flow.rises_iff_inactive` | `GroupEnding.lean:302` | `amounts`: Irreducibly arithmetic — `G.Raises t ↔ gs.length * discordWithin ... < gs.length * concordWithin ... + concordAmong ...` (`Nat` Price equation). |
| A08 | `Becoming.Reproduction.Flow.number_within_take` | `Reproduction.lean:529` | `amounts`: Irreducibly arithmetic — `ks.length + sign ks.length ≤ total ds (L.take t p)` (`Nat` list length + `sign` + `DissipatesOn` bound). |
| A09 | `Becoming.SelectionTerm.Flow.support_moved_rises` | `SelectionTerm.lean:660` | `amounts`: Irreducibly arithmetic — `G.size T * G.sum 0 < G.size 0 * G.sum T ∧ ∃ t < T, G.discordAt t < G.concordAt t` (`Nat` Price equation). |
| A10 | `Becoming.SelectionTerm.Flow.support_not_lower` | `SelectionTerm.lean:648` | `amounts`: Irreducibly arithmetic — `G.size T * G.sum 0 ≤ G.size 0 * G.sum T` (`Nat` Price-equation inequality). |

### Family 6: `carried_iff_rising`, `Remainder`, `Gain` & `World` Conservation (`5` rows: `2` `balance in its statement` + `3` `amounts`)

| # | Declaration | Source | Standing & Irreducibility Classification |
|---|---|---|---|
| B29 | `Becoming.World.balanced_reidentify_iff` | `Persistence.lean:533` | `balance`: Irreducibly arithmetic — characterizes `(w.reidentify σ).Balanced` by conservation `w.Conserves` (`level (t + 1) + taken = level t + given`). |
| B30 | `Becoming.World.comes_to_rest_unrefuted` | `Openness.lean:599` | `balance`: Irreducibly arithmetic — relies on `RunsDownClosed` (`Nat` stock descent `W.stock (t + 1) < W.stock t` cannot recur infinitely in `Nat`). |
| A01 | `Becoming.Flow.new_beyond_every` | `Gain.lean:341` | `amounts`: Irreducibly arithmetic — `Nat`-level pigeonhole (`Web.rises_late_of_new` on `W.config cs : List Nat`) plus `Gainless` balance. |
| A17 | `Becoming.carried_iff_rising` | `LevelCoupling.lean:904` | `amounts`: Irreducibly arithmetic — existential witness uses concrete `ExchangeLaw Nat C`, `Web Nat C`, `steps 0 (N + 1)`, and `Nat` monotonicity `∀ x < N, r x ≤ r (x + 1)`. |
| A18 | `Becoming.responses_le_missBound` | `Remainder.lean:223` | `amounts`: Irreducibly arithmetic — cumulative truncation bound `responses ... ≤ Loops.missBound M D j t` on `Nat` flow sums. |

---

## Part III. Exhaustive 117-Declaration Classification Ledger (Post-U4B + Track 2 `u4c-boundaries`)

- **`derived` (`16`)**: unchanged from `REVIEW-U4B-LIFTING-2026-12-07.md` (`Becoming.Ideals.verifiableBy_iff_interior` honestly kept unpromoted as definitional `Iff.rfl`).
- **`under a stated hypothesis` (`12` → `17` from this branch alone, `+5`)**:
  - `Becoming.Web.significance_undetermined` (`BoundariesAndCensus.lean`, Tests 1–9)
  - `Becoming.PartForms.goAlike` (`BoundariesAndCensus.lean`, Tests 1–9)
  - `Becoming.unrestricted_iff_livingSignificance` (`BoundariesAndCensus.lean`, Tests 1–9)
  - `Becoming.Web.widens_iff_retains_adds` (`BoundariesAndCensus.lean`, Tests 1–9)
  - `Becoming.Web.paths_one_object` (`BoundariesAndCensus.lean`, Tests 1–9)
  - (Plus any `connected` lifts contributed independently by `u4c-connected`.)
- **Verified `relational_part` additions in `BoundariesAndCensus.lean` (Tests 1–8 pass; Test 9 obstructed by `Nat`):**
  - `Becoming.Web.optimum_broken_iff` (`at a represented model` — `Nat.lt_of_le_of_lt`, `Nat.ge_of_not_lt`)
  - `Becoming.Flow.Balances.comparison_within_response` (`balance in its statement` — `Nat` conservation reasoning)
- **Verified non-`connected`, non-`balance/amounts` obstructions (3 rows from Target 1 + 6 from U4B = 9 rows total):**
  - `BoundariesAndCensus` obstructions (3): `Becoming.Limit.identifies_iff_tracks`, `Becoming.Weighting.widens_iff_every_positive`, `Becoming.CensusWebs.keep_pace` (`counting`).
  - `Occurrences` / `Processes` obstructions (6 from U4B): `Becoming.Web.transmits_at_iff`, `Becoming.Web.renewingAt_iff_over_all`, `Becoming.Dependence.differenceOnlyTogether_iff`, `Becoming.SharedCodes.run_agrees_every_start_iff`, `Becoming.Renewable.no_exact_finite_reading`, `Becoming.ExchangeLaw.response_not_fixed_by_coupling`.
  - Plus `Becoming.Ideals.verifiableBy_iff_interior` (`Iff.rfl` definitional tautology).
- **`balance in its statement` (`32`) + `amounts` (`18`) = `50` rows**:
  - `2` with verified strict `relational_part` (`Becoming.Flow.no_new_dependence`, `Becoming.Flow.Balances.comparison_within_response`);
  - `48` provably irreducibly arithmetic / conservation-ledger statements across the 6 structural families above.
