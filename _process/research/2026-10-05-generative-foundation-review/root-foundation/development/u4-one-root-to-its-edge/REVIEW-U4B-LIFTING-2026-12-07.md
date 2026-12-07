# Independent Review of U4B Model-to-Grammar Lifting and Root Forms

7 December 2026. Independent AI-written verification review of the four Phase-A Lean branches for Item 1 (Model-to-Grammar Lifting Closure, U4B) on `theories-fork-20261207-1220-ace88ade`:

1. `derived-lifter` (`swarm-derived-lifter-8cfd742b`, commit `284a5480f099e5c58a07517f5f24fd6cbe7f130c`): 5 promoted `derived` rows via new 0-axiom laws in `Becoming/GrammarLaws.lean` (`DerivedLaws`), with `Becoming.Ideals.verifiableBy_iff_interior` honestly kept as a definitional `Iff.rfl`.
2. `rootforms-occurrences` (`swarm-rootforms-occurrences-353bbaa5`, commit `25fc57543ef39bb520d3e9f0eebfd7c770a6a76a`): 5 Standing 2 (`under a stated hypothesis`) recoveries in `Becoming/RootForms/Occurrences.lean`, with 2 documented obstructions.
3. `rootforms-processes` (`swarm-rootforms-processes-37a8cf32`, commit `e1c5fdccff1c0b550142e93e1f0fc6a79f528520`): 5 Standing 2 (`under a stated hypothesis`) recoveries in `Becoming/RootForms/Processes.lean`, with 4 documented obstructions.
4. `rootforms-persistence` (`swarm-rootforms-persistence-d5efc8e0`, commit `7be440083b49f48756227a81f042e906e82143fa`): 1 Standing 2 (`under a stated hypothesis`) recovery (`Becoming.Valuation.significant_iff`) and 4 `connected` `relational_part` forms in `Becoming/RootForms/Persistence.lean`, plus verification that `Becoming.CensusWebs.keep_pace` remains `counting`.

## Verdict

All four branches pass independent Lean build, axiom, dump, `boundary.derived`, and `tools/research/boundary_check.lean` verification with **0 axioms (`[]`)**, **0 `sorry`/`admit`/`unsafe`**, **0 warnings (`unclean: []`)**, and **0 regressions** across all 11 existing `derived` rows.

Standing impact on `one-root-to-its-edge.json`:
- `derived`: `11` → `16` (`+5`)
- `under a stated hypothesis`: `1` → `12` (`+11`: 5 in `Occurrences`, 5 in `Processes`, 1 in `Persistence`)
- Total on the edge (`derived` + `under a stated hypothesis`): `12` → `28` (`+16`)
- `connected` entries with verified `relational_part`: `4` (passing Tests 1–8 of `boundary_check.lean`, failing only Test 9 discharge due to `Nat` step/drain arithmetic).

## Verification Summary (Independently Observed)

- **`derived-lifter` (`284a5480f099e5c58a07517f5f24fd6cbe7f130c`)**:
  - `scratch_build.py` on `Becoming.GrammarLaws` (`260` theorems, `295` declarations), `Becoming.JointKeeping` (`22` theorems, `39` declarations), `Becoming.Closing` (`52` theorems, `62` declarations), `Becoming.Boundaries` (`69` theorems, `77` declarations), `Becoming.Junctures` (`50` theorems, `64` declarations), `Becoming.Learning` (`82` theorems, `116` declarations), and the full `Becoming` + periphery-joins closure (`1228` reused steps): `unclean: []`, `with_axioms: {}` on every module.
  - `THEOREM-CONNECTIVITY-DUMP.lean` (`90,987` constants) + `boundary.derived` + `boundary_check.lean`: all `11` existing `derived` rows and all `5` new `derived` rows return `FAILS=[]`, `admitted: true` for all declared laws, `equivalence: true` for all declared bridges, `forwarder: None` on all 5 promoted rows.
- **`rootforms-occurrences` (`25fc57543ef39bb520d3e9f0eebfd7c770a6a76a`)**:
  - `scratch_build.py` on `Becoming.RootForms.Occurrences`: `49` theorems, `73` declarations, `with_axioms: {}`, `unclean: []`.
  - `boundary_check.lean` on all 5 entries: `"passed": true`, `"failures": []` across all 9 tests.
- **`rootforms-processes` (`e1c5fdccff1c0b550142e93e1f0fc6a79f528520`)**:
  - `scratch_build.py` on `Becoming.RootForms.Processes`: `66` theorems, `95` declarations, `with_axioms: {}`, `unclean: []`.
  - `boundary_check.lean` on all 5 entries: `"passed": true`, `"failures": []` across all 9 tests.
- **`rootforms-persistence` (`7be440083b49f48756227a81f042e906e82143fa`)**:
  - `scratch_build.py` on `Becoming.RootForms.Persistence`: `52` theorems, `66` declarations, `with_axioms: {}`, `unclean: []`.
  - `boundary_check.lean`: `Becoming.Valuation.significant_iff` passes all 9 tests (`"passed": true`, `"failures": []`); the 4 `relational_part` recoveries pass Tests 1–8 and fail only Test 9 discharge (`the discharge condition fails`).

---

## 1. Promoted `derived` Entries (`derived-lifter`)

### `Becoming.Viability.kernel_and_iff`
- `law`: `Becoming.«所闭承之合»`, `Becoming.Kernel.Modal.gfp_guardBoxOp_iff_within_closure`
- `bridges`: `Becoming.Viability.kernel_iff_gfp`
- Assessment: Holds. `Becoming.Kernel.Modal.gfp_guardBoxOp_iff_within_closure` lives in `Becoming.GrammarLaws` and reaches `«所闭»`. Via the unconditional equivalence `Becoming.Viability.kernel_iff_gfp`, `kernel_and_iff` translates `Kernel P (fun x => g₁ x ∧ g₂ x) s` to `∀ y, «所闭» (procStepRel P) s y → g₁ y ∧ g₂ y`, applies `Becoming.«所闭承之合»` directly as its case to split the conjunction under closure, and translates back to `Kernel P g₁ s ∧ Kernel P g₂ s`. Neither `Becoming.«所闭承之合»` nor `Becoming.Viability.kernel_iff_gfp` introduces any hidden hypothesis, and no balance anchor enters the closure (`D1–D6` pass).

### `Becoming.onLoop_of_closing`
- `law`: `Becoming.«闭成环»`
- `support`: `Becoming.Coupled.of_reach`, `Becoming.Upstream.within`, `Becoming.Coupled.one`, `Becoming.Coupled.append`, `Becoming.Closing.join_below`, `Becoming.Closing.join_from`
- Assessment: Holds. `onLoop_of_closing` converts `Upstream` into `«所闭» (Couples cs part k present)` via `Becoming.Upstream.within`, applies `Becoming.«闭成环»` directly to obtain `«及» (Couples cs part k present) e e`, and converts the reach into `OnLoop` via `Becoming.Coupled.of_reach` (whose body uses `Becoming.Coupled.one`, `Becoming.Coupled.append`, `Becoming.Closing.join_below`, and `Becoming.Closing.join_from`). None of the support lemmas adds any hypothesis or touches balance anchors (`D1–D6` pass).

### `Becoming.presupposition_scopes`
- `law`: `Becoming.«所闭即最狭闭域»`
- `bridges`: `Becoming.superTrue_member_iff`, `Becoming.superTrue_significantWithin_iff`, `Becoming.superTrue_significantWithin_iff_union`
- `support`: `Becoming.Boundary.holds`, `Becoming.Boundary.whole`
- Assessment: Holds. The narrow-scope conjunct rewrites `SuperTrue (Boundary rel f) (fun region => region g)` to `«所闭» rel f g` via `Becoming.superTrue_member_iff` (which uses `Becoming.Boundary.holds`), applies `Becoming.«所闭即最狭闭域»` directly as its case to obtain `∃ P, «闭» rel P ∧ P f ∧ ∀ g, P g → ∀ t, sig p t g`, and packs that into `SubTrue (Boundary rel f) (SignificantWithin sig p)`. The wide-scope conjunct uses `Becoming.superTrue_significantWithin_iff` (whose proof calls `Becoming.superTrue_significantWithin_iff_union` and `Becoming.Boundary.whole`). No bridge or support adds any hypothesis (`D1–D6` pass).

### `Becoming.Branching.loss_passes_juncture`
- `law`: `Becoming.«失必经机»`
- `bridges`: `Becoming.Branching.returns_iff_reaches`, `Becoming.reach_iff_withinClosure`
- `support`: `Becoming.withinClosure_of_trace`, `Becoming.Reach.refl`, `Becoming.Reach.of_step`, `Becoming.Reach.trans`
- Assessment: Holds. `loss_passes_juncture` translates `Returns P s` via `Becoming.Branching.returns_iff_reaches`, `Trace P s as t` via `Becoming.withinClosure_of_trace`, and `¬ Reach P t s` via `Becoming.reach_iff_withinClosure`, applies `Becoming.«失必经机»` (backed by `Becoming.GrammarLaws.loss_passes_juncture_steps` using constructive double negation, `0` axioms) directly to produce the double-negated juncture witness, and converts the resulting `«所闭»` facts back to `Reach` (`Becoming.Reach.refl`, `Becoming.Reach.of_step`, `Becoming.Reach.trans`). No hidden hypothesis is added (`D1–D6` pass).

### `Becoming.Learning.Training.unselected_beyond_data`
- `law`: `Becoming.«逆闭则随选»`
- `bridges`: `Becoming.Learning.Training.through_iff_closed_converse`, `Becoming.Learning.Training.free_iff_rel`
- Assessment: Holds. `Through (AgreeOn D) select` and `Free C D x` are unpacked by the pure definitional equivalences `Becoming.Learning.Training.through_iff_closed_converse` and `Becoming.Learning.Training.free_iff_rel`, and `Becoming.«逆闭则随选»` transfers `select g` across `«闭» («逆» (AgreeOn D)) select` onto the witness `h` directly as its case (`D1–D6` pass).

### Honest Note on `Becoming.Ideals.verifiableBy_iff_interior`
- `Becoming.Ideals.verifiableBy_iff_interior` (`Becoming/Verification.lean:146`) is `VerifiableBy ι K ↔ ∀ x, K x → InteriorBy ι K x := Iff.rfl`. Keeping it untouched rather than routing a tautological identity through `GrammarLaws` is mathematically honest.

---

## 2. Standing 2 Entries: `Becoming.RootForms.Occurrences`

### `Becoming.Web.living_on_reaches` and `Becoming.Flow.descent_reaches`
- `form`: `Becoming.RootForms.Occurrences.closed_step_reaches`
- `hypotheses`:
  - `Becoming.RootForms.Occurrences.ClosedWithin` (`needs`: `Becoming.RootForms.Occurrences.closed_step_reaches.needs_closed`, `fit`: `Becoming.RootForms.Occurrences.closed_step_reaches.closed_needed`)
  - `Becoming.RootForms.Occurrences.Linked` (`needs`: `Becoming.RootForms.Occurrences.closed_step_reaches.needs_linked`, `fit`: `Becoming.RootForms.Occurrences.closed_step_reaches.linked_needed`)
  - `Becoming.RootForms.Occurrences.HeldAt` (`needs`: `Becoming.RootForms.Occurrences.closed_step_reaches.needs_held`, `fit`: `Becoming.RootForms.Occurrences.closed_step_reaches.held_needed`)
  - `Becoming.RootForms.Occurrences.AliveAt` (`needs`: `Becoming.RootForms.Occurrences.closed_step_reaches.needs_alive`, `fit`: `Becoming.RootForms.Occurrences.closed_step_reaches.alive_needed`)
- `recovery` / `certificate`:
  - `Becoming.RootForms.Occurrences.living_on_reaches_at_model` / `Becoming.RootForms.Occurrences.living_on_reaches_certified`
  - `Becoming.RootForms.Occurrences.descent_reaches_at_model` / `Becoming.RootForms.Occurrences.descent_reaches_certified`
- Assessment: Holds. Both rows state one step of `«闭» («合» rel (fun _ y => living y)) P` along an active living target. All 4 countermodels over `Bool` are non-vacuous; both recoveries use only `closed_step_reaches`, `And.left`, and `And.right` (passing Tests 1–9).

### `Becoming.Web.roles_supported`
- `form`: `Becoming.RootForms.Occurrences.supported_on_image_iff`
- `hypotheses`:
  - `Becoming.RootForms.Occurrences.CoversTarget` (`needs`: `Becoming.RootForms.Occurrences.supported_on_image_iff.needs_covers`, `fit`: `Becoming.RootForms.Occurrences.supported_on_image_iff.covers_needed`)
- `recovery`: `Becoming.RootForms.Occurrences.roles_supported_at_model`
- `certificate`: `Becoming.RootForms.Occurrences.roles_supported_certified`
- Assessment: Holds. `CoversTarget` captures that every required condition of `W.roles.requires t (.inl f)` lies in `Sum.inr`. Countermodel over `Unit → Bool` is non-vacuous; recovery passes Tests 1–9.

### `Becoming.Web.roles_dependent`
- `form`: `Becoming.RootForms.Occurrences.dependent_on_images_iff`
- `hypotheses`:
  - `Becoming.RootForms.Occurrences.ActiveOnImage` (`needs`: `Becoming.RootForms.Occurrences.dependent_on_images_iff.needs_actCovers`, `fit`: `Becoming.RootForms.Occurrences.dependent_on_images_iff.actCovers_needed`)
  - `Becoming.RootForms.Occurrences.ReqFromImageToImage` (`needs`: `Becoming.RootForms.Occurrences.dependent_on_images_iff.needs_reqCovers`, `fit`: `Becoming.RootForms.Occurrences.dependent_on_images_iff.reqCovers_needed`)
- `recovery`: `Becoming.RootForms.Occurrences.roles_dependent_at_model`
- `certificate`: `Becoming.RootForms.Occurrences.roles_dependent_certified`
- Assessment: Holds. Captures both image-covering conditions (`Sum.inl` for active formations, `Sum.inr` for required conditions) with non-vacuous countermodels and clean Test 9 discharge.

### `Becoming.Web.roles_alive`
- `form`: `Becoming.RootForms.Occurrences.alive_on_images_iff`
- `hypotheses`:
  - `Becoming.RootForms.Occurrences.DrawsToImage` (`needs`: `Becoming.RootForms.Occurrences.alive_on_images_iff.needs_drawsCovers`, `fit`: `Becoming.RootForms.Occurrences.alive_on_images_iff.drawsCovers_needed`)
  - `Becoming.RootForms.Occurrences.ReqToImageFromImage` (`needs`: `Becoming.RootForms.Occurrences.alive_on_images_iff.needs_reqCovers`, `fit`: `Becoming.RootForms.Occurrences.alive_on_images_iff.reqCovers_needed`)
- `recovery`: `Becoming.RootForms.Occurrences.roles_alive_at_model`
- `certificate`: `Becoming.RootForms.Occurrences.roles_alive_certified`
- Assessment: Holds. Captures that drawn conditions lie in `Sum.inr` and requiring formations lie in `Sum.inl`. Non-vacuous countermodels; passes Tests 1–9.

### Verified Obstructions (`Occurrences`)
- `Becoming.Web.transmits_at_iff`: unfolds to `(P → Q ∧ R) ↔ (P → Q) ∧ (P → Q → R)`, a zero-hypothesis propositional tautology (and `NeedsWithinAt` contains `Nat`/`≤`/`+`). No non-redundant hypothesis exists.
- `Becoming.Web.renewingAt_iff_over_all`: unfolds to `(A ∧ ∀ c, P c → Q c) ↔ (A ∧ ∀ c, True → P c → Q c)`, a zero-hypothesis definitional biconditional because the region is fixed to `fun _ => True`.

---

## 3. Standing 2 Entries: `Becoming.RootForms.Processes`

### `Becoming.Valuation.significant_iff_held`
- `form`: `Becoming.RootForms.Processes.significant_iff_held_form`
- `hypotheses`:
  - `Becoming.RootForms.Processes.HeldRel` (`needs`: `Becoming.RootForms.Processes.significant_iff_held_form.needs_held`, `fit`: `Becoming.RootForms.Processes.significant_iff_held_form.held_needed`)
  - `Becoming.RootForms.Processes.SharesRule` (`needs`: `Becoming.RootForms.Processes.significant_iff_held_form.needs_sharesSpec`, `fit`: `Becoming.RootForms.Processes.significant_iff_held_form.sharesSpec_needed`)
- `recovery`: `Becoming.RootForms.Processes.significant_iff_held_at_model`
- `certificate`: `Becoming.RootForms.Processes.significant_iff_held_certified`
- Assessment: Holds. `HeldRel` expresses `V.Held` via `«则»` and `SharesRule` matches `V.shares` as a triple predicate. Both countermodels are non-vacuous; passes Tests 1–9.

### `Becoming.Run.not_fixes_of_untaken`
- `form`: `Becoming.RootForms.Processes.not_fixes_of_untaken_form`
- `hypotheses`:
  - `Becoming.RootForms.Processes.StepDetermined` (`needs`: `Becoming.RootForms.Processes.not_fixes_of_untaken_form.needs_determined`, `fit`: `Becoming.RootForms.Processes.not_fixes_of_untaken_form.determined_needed`)
  - `Becoming.RootForms.Processes.StepsIn` (`needs`: `Becoming.RootForms.Processes.not_fixes_of_untaken_form.needs_steps`, `fit`: `Becoming.RootForms.Processes.not_fixes_of_untaken_form.steps_needed`)
  - `Becoming.RootForms.Processes.Untaken` (`needs`: `Becoming.RootForms.Processes.not_fixes_of_untaken_form.needs_untaken`, `fit`: `Becoming.RootForms.Processes.not_fixes_of_untaken_form.untaken_needed`)
  - `Becoming.RootForms.Processes.Apart` (`needs`: `Becoming.RootForms.Processes.not_fixes_of_untaken_form.needs_two`, `fit`: `Becoming.RootForms.Processes.not_fixes_of_untaken_form.two_needed`)
- `recovery`: `Becoming.RootForms.Processes.not_fixes_of_untaken_at_model`
- `certificate`: `Becoming.RootForms.Processes.not_fixes_of_untaken_certified`
- Assessment: Holds. Faithfully lifts `Run.not_fixes_of_untaken` off `Nat` indices (`before := fun n => n < t`) onto a general index `I`, with `StepDetermined` (`«定后»`), `StepsIn`, `Untaken`, and `Apart` (`¬ «静»`). All 4 countermodels are non-vacuous; recovery uses only the form and `Becoming.Run.step` (passing Tests 1–9).

### `Becoming.Dependence.Overdetermined.only_together`
- `form`: `Becoming.RootForms.Processes.only_together_form`
- `hypotheses`:
  - `Becoming.RootForms.Processes.OverdeterminedRel` (`needs`: `Becoming.RootForms.Processes.only_together_form.needs_over`, `fit`: `Becoming.RootForms.Processes.only_together_form.over_needed`)
  - `Becoming.RootForms.Processes.TogetherRel` (`needs`: `Becoming.RootForms.Processes.only_together_form.needs_together`, `fit`: `Becoming.RootForms.Processes.only_together_form.together_needed`)
  - `Becoming.RootForms.Processes.ExclusiveRel` (`needs`: `Becoming.RootForms.Processes.only_together_form.needs_exclusive`, `fit`: `Becoming.RootForms.Processes.only_together_form.exclusive_needed`)
- `recovery`: `Becoming.RootForms.Processes.only_together_at_model`
- `certificate`: `Becoming.RootForms.Processes.only_together_certified`
- `bridges`: `Becoming.RootForms.Processes.nat_lt_iff_not_le`
- Assessment: Holds. `OverdeterminedRel`, `TogetherRel`, and `ExclusiveRel` (`«则» kept («非» fell)`) represent the relational structure of overdetermined joint difference-making. The sole bridge `Becoming.RootForms.Processes.nat_lt_iff_not_le` (`a < b ↔ ¬ (b ≤ a)`) is an `Init`-only order equivalence adding no hypothesis. All 3 countermodels are non-vacuous; passes Tests 1–9.

### `Becoming.Web.paths_extension_iff_widens` and `Becoming.Direction.extension_iff_widens`
- `form`: `Becoming.RootForms.Processes.extension_iff_widens_form`
- `hypotheses`:
  - `Becoming.RootForms.Processes.RealizesAs` (`needs`: `Becoming.RootForms.Processes.extension_iff_widens_form.needs_realizes`, `fit`: `Becoming.RootForms.Processes.extension_iff_widens_form.realizes_needed`)
  - `Becoming.RootForms.Processes.AllLiving` (`needs`: `Becoming.RootForms.Processes.extension_iff_widens_form.needs_all`, `fit`: `Becoming.RootForms.Processes.extension_iff_widens_form.all_needed`)
- `recovery` / `certificate`:
  - `Becoming.RootForms.Processes.paths_extension_iff_widens_at_model` / `Becoming.RootForms.Processes.paths_extension_iff_widens_certified`
  - `Becoming.RootForms.Processes.direction_extension_iff_widens_at_model` / `Becoming.RootForms.Processes.direction_extension_iff_widens_certified`
- Assessment: Holds. `RealizesAs` and `AllLiving` (`«则» «一» (fun x _ => living x)`) capture the coordinate swap and universal living condition. Both countermodels are non-vacuous; both recoveries pass Tests 1–9.

### Verified Obstructions (`Processes`)
- `Becoming.Dependence.differenceOnlyTogether_iff`: constructively requires `Determined P` (or `determined_dichotomy` via `Nat.lt_or_ge`) to pass from `¬ ∀ t, P.step (withheld f) a t → kept` to `∃ t, P.step (withheld f) a t ∧ fell`; hence `needs_determined` is unprovable constructively in Lean and a dichotomy hypothesis fails Test 9 (`Nat.lt_or_ge`).
- `Becoming.SharedCodes.run_agrees_every_start_iff`: Test 9 discharge requires `Nat` index arithmetic (`window_runBy`, `state_hearings`, `Nat.zero_add`, `Nat.succ_add`) and `[DecidableEq]` instances.
- `Becoming.Renewable.no_exact_finite_reading`: statement names concrete closed-value model constants (`Renewable.process`, `Renewable.conditions`, `Renewable.Formation.focal`) and `h : Nat`, failing Test 3 and Test 9.
- `Becoming.ExchangeLaw.response_not_fixed_by_coupling`: uses `Decidable` instance, `Nat`-valued `ExchangeLaw` constructions, and `Nat` inequality, failing Tests 2, 3, and 9.

---

## 4. Standing 2 and `relational_part` Entries: `Becoming.RootForms.Persistence`

### Standing 2 (`under a stated hypothesis`): `Becoming.Valuation.significant_iff`
- `form`: `Becoming.RootForms.Persistence.valuation_significant_iff`
- `hypotheses`:
  - `Becoming.RootForms.Persistence.ConnectedOn` (`needs`: `Becoming.RootForms.Persistence.valuation_significant_iff.needs_connected`, `fit`: `Becoming.RootForms.Persistence.valuation_significant_iff.connected_needed`)
  - `Becoming.RootForms.Persistence.LivingClaim` (`needs`: `Becoming.RootForms.Persistence.valuation_significant_iff.needs_alive₀`, `fit`: `Becoming.RootForms.Persistence.valuation_significant_iff.alive₀_needed`)
- `recovery`: `Becoming.RootForms.Persistence.significant_iff_at_model`
- `certificate`: `Becoming.RootForms.Persistence.significant_iff_certified`
- `bridges`: `Becoming.RootForms.Persistence.reach_relations_iff_withinClosure`
- Assessment: Holds (promotes `Becoming.Valuation.significant_iff` from `connected` to full Standing 2). `ConnectedOn` states `∀ c d, living c → living d → «所闭» (fun x y => rel x y ∧ living y) c d` and `LivingClaim` states `living c₀`. The bridge `Becoming.RootForms.Persistence.reach_relations_iff_withinClosure` proves `Reach V.relations c d ↔ «所闭» (fun x y => V.related x y ∧ V.living y) c d` using solely `GenerativeCore` (`Trace.rec`, `trace_append_iff`) and `GrammarLaws`, adding no hidden hypothesis. Both countermodels are non-vacuous; all 9 tests of `boundary_check.lean` pass (`"passed": true`, `"failures": []`).

### `connected` Entries with `relational_part` (Tests 1–8 Pass, Test 9 Fails Honestly)

1. `Becoming.RegimeMargin.Coupled.Indexed.ends_downstream`
   - `relational_part`: `Becoming.RootForms.Persistence.closed_holds_reached`
   - Supporting form symbols: `Becoming.RootForms.Persistence.ClosedRegion` (`Becoming.RootForms.Persistence.closed_holds_reached.needs_closed`, `Becoming.RootForms.Persistence.closed_holds_reached.closed_needed`), `Becoming.RootForms.Persistence.HoldsAt` (`Becoming.RootForms.Persistence.closed_holds_reached.needs_holds`, `Becoming.RootForms.Persistence.closed_holds_reached.holds_needed`), `Becoming.RootForms.Persistence.Reaches` (`Becoming.RootForms.Persistence.closed_holds_reached.needs_reaches`, `Becoming.RootForms.Persistence.closed_holds_reached.reaches_needed`), recovery `Becoming.RootForms.Persistence.ends_downstream_at_model`, certificate `Becoming.RootForms.Persistence.ends_downstream_certified`.
   - Assessment: Captures the `«闭含所闭»` persistence core along `DependsOn` converse; recovery requires `ends_of_partner` (`Nat` drain arithmetic) and `downstream_within`, so Test 9 honestly fails while Tests 1–8 pass.

2. `Becoming.ClosedCapture.lock_outlives_loss`
   - `relational_part`: `Becoming.RootForms.Persistence.closed_holds_reached`
   - Recovery / certificate: `Becoming.RootForms.Persistence.lock_outlives_loss_at_model`, `Becoming.RootForms.Persistence.lock_outlives_loss_certified`.
   - Assessment: Captures the `«闭含所闭»` invariant along `m → m + 1`; recovery requires `ClosedCapture.turn_beyond`, `RuleCapture.turn_locked_above`, `Pace.paced_succ`, and `Nat` order arithmetic, so Test 9 honestly fails while Tests 1–8 pass.

3. `Becoming.RuleCapture.uniform_locks`
   - `relational_part`: `Becoming.RootForms.Persistence.closed_holds_reached`
   - Recovery / certificate: `Becoming.RootForms.Persistence.uniform_locks_at_model`, `Becoming.RootForms.Persistence.uniform_locks_certified`.
   - Assessment: Captures persistence of `favours` and transition to `Locked` via `«闭含所闭»` over `Sum Nat Nat`; recovery requires `Pace.paced_succ`, `RuleCapture.turn_favours`, and `Nat` order, so Test 9 honestly fails while Tests 1–8 pass.

4. `Becoming.RuleCapture.favouring_locks`
   - `relational_part`: `Becoming.RootForms.Persistence.closed_holds_along`
   - Supporting form symbols: `Becoming.RootForms.Persistence.ClosedRegion` (`Becoming.RootForms.Persistence.closed_holds_along.needs_closed`, `Becoming.RootForms.Persistence.closed_holds_along.closed_needed`), `Becoming.RootForms.Persistence.HoldsAt` (`Becoming.RootForms.Persistence.closed_holds_along.needs_holds`, `Becoming.RootForms.Persistence.closed_holds_along.holds_needed`), `Becoming.RootForms.Persistence.ReachesAll` (`Becoming.RootForms.Persistence.closed_holds_along.needs_reaches`, `Becoming.RootForms.Persistence.closed_holds_along.reaches_needed`), `Becoming.RootForms.Persistence.StepConseq` (`Becoming.RootForms.Persistence.closed_holds_along.needs_step`, `Becoming.RootForms.Persistence.closed_holds_along.step_needed`), `Becoming.RootForms.Persistence.CondConseq` (`Becoming.RootForms.Persistence.closed_holds_along.needs_cond`, `Becoming.RootForms.Persistence.closed_holds_along.cond_needed`), recovery `Becoming.RootForms.Persistence.favouring_locks_at_model`, certificate `Becoming.RootForms.Persistence.favouring_locks_certified`.
   - Assessment: Captures persistence along `Nat` steps yielding step and conditional consequences; recovery requires `Pace.paced_succ`, `RuleCapture.turn_favours`, and `Nat` induction, so Test 9 honestly fails while Tests 1–8 pass.

### Investigation Confirmed: `Becoming.CensusWebs.keep_pace`
- `Becoming.CensusWebs.keep_pace` (`Becoming/Listing.lean:1049`) wraps `CountsAcross.keep_pace` with `S n A D : Nat` and conclusion `A ≤ fs.length + D ∧ D ≤ fs.length + A`. Without a new two-sided stretch census law on positions in `GrammarLaws` and re-proving `CountsAcross.keep_pace`, it cannot pass Test 2 (`Nat` amounts disallowed in hypotheses) and honestly remains `counting`.
