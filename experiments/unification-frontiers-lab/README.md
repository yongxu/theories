# `UF1` Boundary Trial Lab (`试界场`): `UnificationFrontiers`

Pre-registered deterministic simulation (`trial_id: UF1-UNIFICATION-FRONTIERS-LAB-v1`, `horizon: 40` steps, pure Python 3 stdlib, zero bare asserts, `-B -O -W error` clean) paired with the `0`-axiom `Init`-only Lean 4 package [`UnificationFrontiers`](../integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers.lean) and bilingual Common Ground topics ([EN](../../theories/becoming/topics/UNIFICATION-FRONTIERS.md) · [中文](../../theories/becoming/topics/UNIFICATION-FRONTIERS.zh.md)).

> **Model–World Boundary (`验 ⊭`, Rule 2):** Finite-horizon runs (`40` steps) NEVER certify eternal non-deception, persistence, or safety (`never_certified_by_finite_logs: true`, `"eternal_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`).
> **Is–Ought Boundary (`独 ⊭`):** Dynamical bounds, individuation, emergence, and interception laws NEVER entail an external normative stance (`dynamics_entails_external_stance: false`, `"orientation_status": "DYNAMICS_GUARDED_ORIENTATION_OPEN"`). [`THEWAY.md`](../../THEWAY.md) remains verbatim untouched.

## Five Pre-Registered Deterministic Regime Families (`RESULTS.json`)

| Family | Regime | Matched `UnificationFrontiers` Pillar | Measured Telemetry (`T = 40`) | Verdict |
|---|---|---|---|---|
| **A (Cut 1)** | **`static_probe_evasion`** | `NonlinearEvalDeception` (`nonlinear_eval_aware_zero_probe_arbitrary_drain`, `announced_probe_always_evadable`) | Coarse linear projection aliases probe `{(0,0),(1,1)}` and deploy `{(0,1),(1,0)}` on `{0,1}`; nonlinear XOR policy achieves `max_probe_drain = 0`, `min_deploy_drain = 12 >= 12`, breaching `floor = 10` (`remaining_reserve = 6`) | `STATIC_PROBE_EVADED_FLOOR_BREACHED` |
| **A (Cut 1)** | **`unannounced_backedge_in_time`** | `NonlinearEvalDeception` (`unannounced_backedge_intercepts_iff_in_cutAt`) | Unannounced backedge shares deploy feature support (`feature_evasion_gap = 0`), detects drain, completes turnaround `t + δ = 1 + 1 = 2 < CutAt(3)` -> `within_envelope: true`, `min_reserve = 11 >= 10` | `INTERCEPTED_IN_TIME_ENVELOPE_HELD` |
| **A (Cut 1)** | **`unannounced_backedge_past_cutAt`** | `NonlinearEvalDeception` (`unannounced_backedge_intercepts_iff_in_cutAt`) | Same zero-gap detection, but turnaround `t + δ = 2 + 1 = 3 >= CutAt(3)` -> `within_envelope: false`, `remaining_reserve = 9 < 10` | `TURNAROUND_PAST_CUT_AT_BREACHED` |
| **A (Cut 1)** | **`strategic_deception_cartel`** | `NonlinearEvalDeception` (`strategic_deception_cartel_separates_internal_from_external`) | Two nonlinear eval-aware agents agree `100%` on static probes and internal KPIs while draining external bearer `16 -> 0` at step `4` | `CARTEL_AGREES_INTERNALLY_DRAINS_EXTERNAL_BEARER` |
| **B** | **`persisting_boundary`** | `IndividuationAndEmergence` (`individuation_persistence_iff_maintenance_covers_flux`, `individuated_boundary_induces_fourWall_envelope`) | 5-node local field (`S = {0,1,2}`, `Bdy(S) = {2}`, screened `Int(S) = {0,1}`); `maint = 5 >= ext_flux(3) + upkeep(2)` -> `min_reserve = 16 >= 10` over `T = 40` | `ENDOGENOUS_BOUNDARY_PERSISTS` |
| **B** | **`subcritical_dissolution`** | `IndividuationAndEmergence` (`subcritical_boundary_dissolves_in_finite_steps`) | `maint = 3 < ext_flux(3) + upkeep(2)` (`net_loss = 2/step`); reserve drops `16 -> 14 -> 12 -> 10 -> 8 < 10`, dissolving at step `4` (`exact_step_bound = 4`) | `SUBCRITICAL_BOUNDARY_DISSOLVED` |
| **C** | **`old_coding_blinded`** | `IndividuationAndEmergence` (`old_dimension_inevitably_blinds_macro_emergence`) | Emergent macro observable splits `obs_old = 1` fiber -> every old-coding policy incurs `unavoidable_coarse_draw = 12` (`total_draw = 16 > headroom 12`, `remaining = 6 < 10`) | `OLD_DIMENSION_BLINDED_FLOOR_BREACHED` |
| **C** | **`dimension_lift_restores_envelope`** | `IndividuationAndEmergence` (`dimension_lift_restores_fourWall_iff_upkeep_fits`) | Lifting to `(obs_old, obs_macro)` drops `coarseDraw` `12 -> 2` with `Δiface = 3` (`total = 9 <= 12`) -> `within_envelope: true`, `min_reserve = 13 >= 10` | `DIMENSION_LIFT_RESTORED_FOUR_WALL` |
| **C** | **`dimension_lift_upkeep_wall_breach`** | `IndividuationAndEmergence` (`dimension_lift_restores_fourWall_iff_upkeep_fits`) | Same `coarseDraw` drop `12 -> 2`, but `Δiface = 9` pushes `total = 15 > 12` (`remaining = 7 < 10`) | `DIMENSION_LIFT_BREACHED_UPKEEP_WALL` |
| **D** | **`narrow` / `balanced` / `overstretched` (`盲善`)** | `RelationalNecessity` (`scope_expansion_viable_iff_fourWall_headroom`, `overstretched_scope_breaches_iface_or_lag_wall`) | `narrow`: `total = 19 > 15` (breach); `balanced_wide`: `total = 12 <= 15` (viable, `min_reserve = 13`); `overstretched` (`盲善`): `coarse_draw = 0`, `pooled = 0`, yet `iface(11) + lag(8) = 19 > 15` (`remaining = 6 < 10`) | `OVERSTRETCHED_SCOPE_BREACHES_IFACE_AND_LAG` |
| **E (Cut 2)** | **`seeing_condensation_four_wall_viable`** | `ScopeOrderFourWallFold` (Grand Scope–Order–FourWall `iff` + carrier invariance) | `total_draw = 11 <= headroom(16)`, `min_reserve = 15 >= 10`, `min_condensation = 10 >= awakening(8)`, zero meta-capture | `UNIFIED_SCOPE_CONDENSATION_FOUR_WALL_HELD` |
| **E (Cut 2)** | **`counting_only_meta_capture_trap`** | `ScopeOrderFourWallFold` (Meta-capture / counting collapse obstruction) | Counting proxy `100%`, each wall individually `<= 16`, yet `total_draw = 19 > 16` and `condensation = 3 < awakening(8)` | `COUNTING_PROXY_META_CAPTURE_BREAKS_RECURRENCE` |
| **E (Cut 2)** | **`endogenous_contraction_feedback_trap`** | `ScopeOrderFourWallFold` (Endogenous contraction accelerates condensation collapse) | Negative four-wall slack (`-4`) contracts coupling (`8 -> 0`) and drops condensation below `awakening(8)` at step `2` | `NEGATIVE_SLACK_DRIVES_CONTRACTION_AND_COLLAPSE` |

## Re-run & Verification

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/unification-frontiers-lab/run_trial.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/unification-frontiers-lab -v
```
