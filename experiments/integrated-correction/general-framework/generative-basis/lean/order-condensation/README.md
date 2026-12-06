# `OrderCondensation` — Order Condensation (`立心`), Seeing vs. Counting, Awakening Phase Transition, & Open Boundaries (`OC1`)

Strictly `0`-axiom (`[]`), `Init`-only L1 Lean 4 package (`leanprover/lean4:v4.30.0-rc2`, `-DwarningAsError=true`, `0` Mathlib, `0` `propext`/`Classical.choice`/`Quot.sound` on all authored theorems and definitions, `0` warnings, `0` `sorry`).

- **Receipt totals (`order-condensation-verification.json`):** `52` kernel-audited `thmInfo` declarations (`47` proved authored theorems + `5` structure `Prop` projections) and `297` authored declarations (`427` total kernel environment constants across the 5 modules, all with `[]` axioms).

## Module Map & Public Theorems

1. **[`OrderCondensation/SeeingVsCounting.lean`](OrderCondensation/SeeingVsCounting.lean)** (`9` theorems, `26` defs/types, `46` env constants, `[]` axioms):
   - `FiberSplit`, `EpistemicallyFaithful`, `closed_implies_epistemicallyFaithful`, `epistemicallyFaithful_closed_of_decidable`: epistemic faithfulness on loss (zero `FiberSplit`).
   - `TradeoffState`, `linearTradeoffPref`, `linearTradeoffPref_strictOrder`, `faithful_seeing_compatible_with_zero_counting`: faithful seeing without `FiberSplit` is compatible with zero loss-counting weight.
   - `linear_tradeoff_swamped_by_proxy_flood`: any finite loss weight `wLoss` is swamped once proxy exceeds `safe.proxy + wLoss * breach.loss + 1`.
   - `IncommensurablePair`, `VetoGuardedOrder`, `vetoGuardedOrder_strictOrder`, `paretoAbove_strictOrder`, `veto_guarded_order_strict_and_resists_proxy_flood`: lexicographic irreversible-floor veto + partial order above floor is a `StrictOrder` immune to arbitrary proxy floods.
   - `deflattening_creates_incomparability_friction`: joins `Becoming.Kernel.Enriched.total_refutes_crossed_relations` to show de-flattening produces genuine `IncommensurablePair` friction while refuting every total flattening across crossed contexts.

2. **[`OrderCondensation/SecondOrderCondensation.lean`](OrderCondensation/SecondOrderCondensation.lean)** (`15` `thmInfo`, `59` defs/types, `102` env constants, `[]` axioms):
   - `DriveBundle`, `drive_prefs_strictOrder`, `cueSwitchedChoice`, `dictatorialFlatten`, `bundlePareto`, `bundlePareto_strictOrder`, `reflectiveCondensation`, `floorOk_viable_kernel`.
   - `cue_switched_drives_produce_akrasia_cycle`: cue-switching between conflicting strict drives yields an intransitive akrasia 3-cycle that no `StrictOrder` embeds and that drains reserve below `floor`.
   - `dictatorial_flattening_smooth_yet_drains_floor`: scalar dictatorial flattening eliminates cycles (`StrictOrder`) yet ranks draining `.binge` highest and violates `Becoming.Viability.Kernel`.
   - `reflective_condensation_strict_viable_and_partial` (`立心`) & `three_regime_condensation_separation`: `reflectiveCondensation` is a `StrictOrder`, preserves `Becoming.Viability.Kernel` on every viable option, retains `IncommensurablePair` partiality above the floor, and separates all three regimes on `TriAct`.

3. **[`OrderCondensation/AwakeningPhaseTransition.lean`](OrderCondensation/AwakeningPhaseTransition.lean)** (`17` `thmInfo`, `72` defs/types, `126` env constants, `[]` axioms):
   - `CapturedMindState`, `NoReturnAt`, `AffectiveJudge`, `acceptsSignal`, `SealedIntrospection`, `sealedIntrospectionStep`.
   - `sealed_introspection_cannot_break_lock`: joins `Becoming.ClosedCapture.lock_outlives_loss` — proxy-only valence-screened introspection stays locked forever while loss accrues past every bound.
   - `painShockStep` & `pain_shock_awakening_past_no_return_fails_viability`: Channel A pain-shock crisis unlocks `locked = false` past `NoReturnAt`, yet fails irreversible floor viability (`¬ Viability.Kernel`).
   - `coerciveStep` & `coercive_intervention_triggers_immune_lock`: coercive intervention on `selfIdentifiesWithProxy = true` triggers active immune lock and drains reserve below `floor`.
   - `deidentify`, `mirrorStep`, `mirror_without_residual_and_deidentification_stays_locked`: non-coercive mirroring without both nonzero `residualDrive` and counterfactual de-identification stays locked.
   - `early_awakening_before_no_return_restores_viability_and_open_future`: derives `t_wake < T_nr` from `NoReturnAt` + `floor ≤ s₀.reserve - t_wake`, and applies Channel B (`deidentify`) + Channel C (`mirrorStep`) with `0 < residualDrive` to restore `Becoming.Viability.Kernel` and `ConstructiveSynthesis.ReflectiveCapture.OpenFuture` (`AG EF`).

4. **[`OrderCondensation/MetaCaptureAndBoundaries.lean`](OrderCondensation/MetaCaptureAndBoundaries.lean)** (`8` `thmInfo`, `85` defs/types, `147` env constants, `[]` axioms):
   - `scalarizing_awakening_recreates_level2_closed_capture`: joins `Becoming.ClosedCapture.lock_outlives_loss` — re-scalarizing awakening/virtue into a Level-2 proxy recreates closed capture.
   - `open_locus_value_invariant_prevents_meta_capture`: Living `立心` (`OpenLocusValueInvariant`, `OPEN_LOCUS`) preserves `Viability.Kernel` and `OpenFuture` while reading loss (`¬ ClosedCapture.Unread`).
   - `finite_open_prefix_cannot_certify_eternal_openness`: joins `Becoming.FinitePrefixFirewall` (`验 ⊭`) — no finite passing prefix certifies eternal openness.
   - `dynamically_identical_unlocked_minds_opposite_bearer_stance` & `awakening_dynamics_not_entails_unrestricted`: invokes `Becoming.Kernel.Modal.ParamIndep.cannot_entail` on dynamically identical unlocked minds holding opposite stances toward `.oneWayBearer`, proving awakening dynamics never entails `Becoming.Unrestricted` (`独 ⊭`).

5. **[`OrderCondensation.lean`](OrderCondensation.lean)** (`3` theorems, `3` defs, `6` env constants, `[]` axioms):
   - Root barrel with Rule 2 `SCOPE` admission card + 3 summary theorems:
     - `order_condensation_seeing_and_second_order_separation`
     - `order_condensation_awakening_phase_separation`
     - `order_condensation_open_locus_and_boundaries`

## Verification & Rule-2 Failure Walls

- **Static-only check:** `python3 -B -O -W error check_order_condensation.py --static-only`
- **Full kernel audit & tamper check:** `LEAN_NUM_THREADS=1 BECOMING_LEAN_SLOTS=1 BECOMING_JOBS=1 python3 -B -O -W error check_order_condensation.py --check-only`
- **Tamper suite (`12/12`):** `python3 -B -O -W error -m unittest test_order_condensation_tampers.py -v`
- **Rule-2 Limitations & Failure Walls:** Formal verification inside these discrete `Init`-only models never establishes empirical correspondence to real minds, institutions, or LLM training runs; finite passing open prefixes never certify eternal openness (`验 ⊭`); awakening past `NoReturnAt` fails irreversible floor viability; and unlocked reflective dynamics never entails `Becoming.Unrestricted` (`独 ⊭`).
