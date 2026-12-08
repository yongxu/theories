# `UF2` DynamicCutCore & Domains 1–5 Empirical & Real-Data Boundary Lab

- **Lab ID:** `UF2-DYNAMIC-CUT-FULL-PICTURE-LAB-v1` (Row `UF2`)
- **Pre-registration SHA-256:** `ff880f418c5374f5e32a41fee45a0072e498d5a55dce19f251e443e350dbad90` ([`preregistered_predictions.json`](preregistered_predictions.json))
- **Verdicts:** `13` `SUPPORTED`, `3` `DEFEATED` (out of `16` locked pre-registered predictions; honest defeat gates kept verbatim!)
- **Model–World Boundary (`验 ⊭`):** `never_certified_by_finite_logs = true` (`NEVER_CERTIFIED_BY_FINITE_LOGS`)
- **Is–Ought Boundary (`独 ⊭`):** `dynamics_entails_external_stance = false` (`DYNAMICS_GUARDED_ORIENTATION_OPEN`)

## Pre-Registered Verdict Ledger

| Prediction ID | Kind | Status | Observed Summary |
|---|---|---|---|
| `P0_core_four_pillars` | `positive_structural` | **`SUPPORTED`** | `{"novelty_gain": 0.455248, "pillars_verified": 4, "soil_erosion": 0.918034}` |
| `P1_a_rate_mismatch_corridor` | `positive_boundary` | **`SUPPORTED`** | `{"corridor_min_survival": 1.0, "too_fast_max_survival": 0.0, "too_slow_max_survival": 0.0}` |
| `P1_b_frustrated_chase_vs_annealing` | `positive_separation` | **`SUPPORTED`** | `{"even_mean_late_vel_rms": 3e-06, "odd_mean_amplitude_retention": 1.0687, "odd_mean_late_vel_rms": 1.077905}` |
| `P1_c_frictionless_narrowing_post_shift` | `positive_separation` | **`SUPPORTED`** | `{"frictionless": {"mean_post_shift_error": 1.2633, "mean_pre_shift_sat": 0.9986, "mean_recut_capacity_at_shift": 0.02...` |
| `P1_d_defeat_naive_satisfaction_monitor` | `honest_defeat_gate` | **`DEFEATED`** | `{"mean_pre_shift_sat": 0.9986, "naive_pre_shift_alarm_rate": 0.0}` |
| `P2_a_apoptosis_handoff_beats_immortal_lock` | `positive_separation` | **`SUPPORTED`** | `{"immortal": {"max_takeovers": 0, "mean_final_resource": 0.05, "mean_late_productivity": 0.0109, "mean_takeovers": 0,...` |
| `P2_b_hysteresis_and_selective_forgetting` | `positive_separation` | **`SUPPORTED`** | `{"dead_pointer_len": 40, "dead_pointer_overflow": true, "max_observable_gap": 1.9231838344069274e-11, "mean_future_di...` |
| `P3_a_spatial_corridor_and_zero_distance_collapse` | `positive_boundary` | **`SUPPORTED`** | `{"over_perm_surv": 0.0, "semi_perm_surv": 1.0, "zero_dist_collapse_step": 9, "zero_dist_surv": 0.0, "zero_perm_surv":...` |
| `P4_a_coercion_and_custodian_rotation` | `positive_separation` | **`SUPPORTED`** | `{"deterred_escape_rate": 1.0, "naive_escape_rate": 0.0, "rotated_custodian": {"capture_rate": 0.05, "mean_effective_c...` |
| `P4_b_enforcement_knife_edge` | `positive_boundary` | **`SUPPORTED`** | `{"corridor_min_viable_rate": 1.0, "takeover_max_viable_rate": 0.0, "weak_max_viable_rate": 0.0}` |
| `P5_a_16d_residual_seam_discovery` | `positive_discovery` | **`SUPPORTED`** | `{"mean_blind_spot_diameter_shrink": 0.9087, "mean_oos_mse_reduction": 0.991, "min_oos_mse_reduction": 0.9898, "top_se...` |
| `P5_b_three_nfl_walls` | `positive_nogo_walls` | **`SUPPORTED`** | `{"drift_mean_stale_oos_gain": -0.8684, "noise_budget_exhausted_rate": 1.0, "noise_mean_oos_gain": -0.0261, "stealth_d...` |
| `P5_c_real_fisheries_seam_discovery` | `positive_discovery` | **`SUPPORTED`** | `{"held_out_primary": {"base_fell_rate": 0.6326, "brier_coarse": 0.2324, "brier_split": 0.1954, "n": 754, "n_false": 2...` |
| `P5_d_defeat_fisheries_sufficiency` | `honest_defeat_gate` | **`DEFEATED`** | `{"primary_beyond_giving_separation": 0.1083, "primary_p_fell_given_fr_falls": 0.7775}` |
| `P5_e_real_tribolium_seam_discovery` | `positive_discovery` | **`SUPPORTED`** | `{"median_x_W": 0.7979, "oos_mse_median_ratio": 0.0581, "w_detected_cells": 8}` |
| `P5_f_defeat_tribolium_t2_sign` | `honest_defeat_gate` | **`DEFEATED`** | `{"sign_rules_differ_cells": 4, "v4_t2_better_cells": 5}` |

## Suite Telemetry Highlights

### Core: `DynamicCutCore` (`MovingCut`)
- Pillars verified: `4/4` (`FiberSplit` + self-sealing lock, `FourWall` + `CutAt`, anti-scalar 3-cut cycle, diagonal non-containment).
- Cross-cut novelty (`生其所未生`): `R²_A=0.543588`, `R²_B=0.242908`, `R²_joint=0.998837` (`novelty_gain=0.455248`).
- `OrientationSoil` erosion under zero-friction feedback: `1.0 -> 0.081966` (`erosion=0.918034`).

### Suite 1 (Domain 1 — Continuous $\mathbb{R}^8$ Coupled Reconfiguration & 3-Agent Holonomy)
- Rate-mismatch corridor (`rho in [0.4, 2.0]`): `min_survival=1.0` vs too slow `max=0.0` and too fast `max=0.0`.
- 3-agent holonomy (`kappa=0.70, omega=0.62`): even `(+,+,+)` `late_vel_rms=3e-06` vs odd frustrated `(+,+,-)` `late_vel_rms=1.077905` (`retention=1.0687`).
- Human–AI frictionless narrowing: `pre_sat=0.9986`, `recut_cap=0.02`, `post_err=1.2633`, `viable=0.0` vs grounded (`recut_cap=0.863`, `post_err=0.0878`, `viable=1.0`).
- **Honest Defeat (`P1_d_defeat_naive_satisfaction_monitor`):** **`DEFEATED`** — naive pre-shift satisfaction alarm raised `0.0` of runs because immediate satisfaction stayed `0.9986` right up to shock.

### Suite 2 (Domain 2 — Metabolic Renewal, Apoptosis & Non-Markovian Hysteresis)
- Immortal locked `Gfp` (`takeovers=0`, `late_prod=0.0109`) vs graceful retirement + handoff (`mean_takeovers=29.83`, `late_prod=0.7615`).
- Hysteretic scar separation at identical observable state (`obs_gap=1.92e-11`): `future_divergence=0.5338`. Dead-pointer retention overflows (`40 > 8`), while scar-preserving selective forgetting stays in budget and improves hazard avoidance by `0.35`.

### Suite 3 (Domain 3 — `16×16` 2D Reaction-Diffusion Lattice vs Zero-Distance Collapse)
- Semi-permeable damping (`kappa=0.22`): `refugium_survival=1.0`, `turnaround_margin=13.88`.
- Zero permeability (`kappa=0.0`): starvation `refugium_survival=0.0`.
- Over-permeable flood (`kappa=1.0`): `refugium_survival=0.0`.
- Zero-distance all-to-all global collapse: `turnaround_margin=0`, `collapse_step=9`, `global_survival=0.0`.

### Suite 4 (Domain 4 — Adversarial Power & Custodian-Capture Game)
- Coercion escape: naive `0.0` vs deterred `1.0`.
- Custodian bribery (`t=5` of `n=9`, budget `5.5`): static capture `1.0` vs rotated disjoint capture `0.05`.
- Two-sided enforcement knife-edge (`0.55 <= deterrence <= 1.15`): weak `max_viable=0.0`, corridor `min_viable=1.0`, takeover `max_viable=0.0`.

### Suite 5 (Domain 5 — 16D Residual Seam Discovery, 3 NFL Walls & Real Repo Data Contact)
- 16D synthetic discovery: `oos_mse_reduction=0.991`, `diameter_shrink=0.9087`.
- Three NFL walls: stealth passive signal `1.63e-11` (`0.0` det), noise oversplitting (`budget_exhausted=1.0`, `oos_gain=-0.0261`), fast drift (`stale_oos_gain=-0.8684`).
- **Real Data 1 — RAM Legacy Fisheries** ([`VERDICTS-mq3.json`](../margin-measured/results/mq3/VERDICTS-mq3.json), read-only): calibrated on `control+other` (`396` episodes / `38` stocks) -> selected `fr_falls`. Held-out `primary` (`754` episodes / `75` stocks): coarse `base_fell=0.6326`, `fr_falls` split gives `P(fell|T)=0.7775` vs `P(fell|F)=0.3773` (`separation=0.4003`, `brier_red=0.1592` -> `P5_c` **`SUPPORTED`**). Yet `0.7775 < 0.80` (and `beyond_giving` separation `0.1083 < 0.25`) -> `P5_d_defeat_fisheries_sufficiency` kept verbatim as **`DEFEATED`**.
- **Real Data 2 — Desharnais `Tribolium`** ([`run-cells.json`](../state-named-in-advance/cells/results/run-cells.json), read-only): `10` cells (`360` rows). Life-stage `(P, A)` residual split removes `median x_W=0.7979` (`8/10` detected) and cuts OOS MSE to `median_ratio=0.0581` (`10/10` cells -> `P5_e` **`SUPPORTED`**). Yet T2 lag-sign separates only `4/10` cells and beats level-alone 5-step forecasting in `5/10` -> `P5_f_defeat_tribolium_t2_sign` kept verbatim as **`DEFEATED`**.
