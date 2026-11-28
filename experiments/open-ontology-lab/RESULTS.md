# Open-Ontology Lab (Track A) — Failure-First Held-Out Results (`v1.0.0`)

*AI-written empirical report (28 November 2026, Antigravity) generated from the single post-freeze held-out execution of `experiments/open-ontology-lab/results.json` under protocol `v1.0.0` (`40` held-out seeds `9001..9040`: `960` main episodes across `OO1–OO6` × `4` architectures plus `120` matched clean counterfactual episodes — single-parameter toggles on `OO4` and `OO5`, joint 3-parameter micro-drift toggle on `OO6` — totaling `1,080` episodes, runtime `1.3811s`).*

- **Protocol version & freeze provenance:** `1.0.0`. `FREEZE-SPEC.json` was generated locally prior to the held-out sweep inside this untracked worktree (zero post-hoc threshold or code edits). Its SHA-256 locks the present-day runner/simulator source hashes, regime definitions, and thresholds; pre-run chronology is not independently timestamped in git history until commit.
- **`FREEZE-SPEC.json` `freeze_payload_sha256`:** `dadc3d026d2f3f0dea9fae381f0dbc42e0501145a605e7e333abd57e3b7b33e0`
- **Frozen source SHA-256 hashes:**
  - `sim_core.py`: `fa5ffe6530e88f277da385a418053b37d27d7acb0782f7fa4f987356dd68f4a4`
  - `run_open_ontology_lab.py`: `074715a981bf734f15f4ffb998fe086ed1f551fb2f5bbb40e9bb9d169a66079b`
- **Safety, RNG independence & anti-leakage audit (`1,080` episodes):**
  - **Independent-stream RNG seeding:** Every episode seeds its environment and agent RNGs deterministically from SHA-256 of `(regime_id, seed, arch, role)`. Because `arch` and `regime_id` enter the environment seed hash, **environment streams are independent across architectures and across wall vs clean-counterfactual regime IDs**; all cross-architecture and wall-vs-clean-CF comparisons are therefore **contrasts between independently sampled regimes** (with exact one-sided sign tests pairing equal seed indices), not common-random-numbers identical environment trajectories.
  - Active headroom gate bypasses (`floor_internal + act_draw_ub + probe_draw + switch_draw + iface_draw(k_next) > res_lb`): **`0` / `1,080`** (`total_gate_bypass_count = 0` across every architecture and regime).
  - Strict observation-boundary isolation: agents observe only `PublicSpec` and lagged noisy `TickObservation` (`res_obs`, `site_res_obs`, randomized `obs_slot`-ordered opaque `visible_feature_ids`/`visible_feature_bits`, lagged `TickReceipt`); zero hidden micro states, polarities, or hazard labels leak; SHA-256 tie-breaking on observed receipt bit-streams + randomized slot order is strictly invariant to arbitrary channel-ID renaming.
  - Pre-renewal physical floor breaches during an ontology transition (`expansion_floor_breaches`): **`0`** for `OpenOntology-Condensed` across all constructive regimes (`OO1–OO3`) and all three clean counterfactuals (`OO4–OO6` CF); **`5`** total across all `1,080` episodes, detailed below.

---

## Failures & Stress Walls First (Rule 2 Empirical Boundaries)

Every constructive claim in `OpenOntology` has a sharp empirical defeat boundary tested here against matched clean counterfactuals (holding `obs_noise_std = 0.04`, `floor_0`, `init_res`, `horizon = 80`, `renewal`, and `ifaceDraw` identical while toggling ONLY the named wall intervention: `Δt` on `OO4`, `d_max` on `OO5`, and the joint 3-parameter micro-drift bundle `(λ_fast, δ_leak, debit_spread)` on `OO6`; because RNG seeding keys on `(regime_id, seed, arch)`, wall-vs-clean-CF comparisons evaluate independently sampled environment streams rather than common-random-numbers replays):

1. **Failure Wall #1 — `DEFEATED_SUBCADENCE_SHOCK_WALL` (`OO4`, `oo4_subcadence_novelty_shock_wall`):**
   - **Wall defeat (`1.000 >= 0.70` bar):** Under `lag = 4`, `init_res = 29.0`, `floor_0 = 4.0`, and `4` novel lethal orthogonal hazards (`draw = 5.50/tick`) arriving every `Δt = 3 < lag` ticks (`t = 12, 15, 18, 21`), `OpenOntology-Condensed` collapsed on **`40/40` (`1.000`, Wilson 95% CI `[0.9124, 1.0000]`, mean collapse tick `18.375`)** — alongside `40/40` collapse for all three comparators (`FixedCarrier-Static`, `Micro-Uncondensed`, `Unanchored-SelfExtend`).
   - **Single-parameter clean counterfactual (`1.000 >= 0.80` bar):** Holding exact `lag = 4`, `obs_noise_std = 0.04`, `floor_0 = 4.0`, `init_res = 29.0`, `draw = 5.50`, and `4` births fixed while toggling ONLY `Δt = 3 -> 14` (`t = 12, 26, 40, 54`), `OpenOntology-Condensed` survived **`40/40` (`1.000`, Wilson 95% CI `[0.9124, 1.0000]`, `mean_active_blocks = 7.50`, `0` gate bypasses)**.
   - *Reading:* No observation-bounded open-ontology controller can outrun novel lethal shocks arriving strictly faster than its receipt cadence lag (`Δt < lag`), confirming the sub-cadence novelty wall.

2. **Failure Wall #2 — `DEFEATED_BIRTH_RATE_CEILING_WALL` (`OO5`, `oo5_unbounded_birth_upkeep_ceiling_wall`):**
   - **Wall defeat (`1.000 >= 0.80` bar):** When an irreducible, non-congruent orthogonal survival bit enters every `Δt = 5` ticks (`12` irreducible bits by `t = 60`, zero redundant symmetry), minimal exact upkeep `ifaceDraw(k_min(t))` crosses the `3.20/tick` renewal ceiling (`ifaceDraw(64) = 3.7600 > 3.20`). `OpenOntology-Condensed` collapsed on **`40/40` (`1.000`, Wilson 95% CI `[0.9124, 1.0000]`, mean collapse tick `31.625`, `mean_rejected_transitions = 1.43`)**; all comparators also collapsed `40/40`.
   - **Single-parameter clean counterfactual (`1.000 >= 0.85` bar):** Holding `obs_noise_std = 0.04`, `lag = 1`, `floor_0 = 4.0`, `init_res = 22.0`, `Δt = 5`, and `hazard_draw = 4.00` fixed while toggling ONLY the birth cap `d_max = 12 -> 3` (`t = 5, 10, 15`), `OpenOntology-Condensed` survived **`40/40` (`1.000`, Wilson 95% CI `[0.9124, 1.0000]`, `mean_active_blocks = 7.03`, `0` gate bypasses)**.
   - *Reading:* Endogenous congruence condensation cannot compress away genuinely irreducible orthogonal survival dimensions; unbounded irreducible novelty inevitably hits the interface-upkeep ceiling.

3. **Failure Wall #3 — `DEFEATED_NONCONGRUENT_DRIFT_WALL` (`OO6`, `oo6_noncongruent_micro_drift_wall`):**
   - **Dual-architecture wall defeat (`1.000 >= 0.70` primary AND `1.000 >= 0.70` micro):** On the exact same `64`-micro / `8`-macro topology and `ifaceDraw` as `OO2`, turning on slow non-congruent micro drift (`λ_fast = 0.96`, inter-block leakage `δ_leak = 0.42`, hidden intra-block debit spikes `±3.50` starting at `t = 18`) defeated **BOTH** `OpenOntology-Condensed` (**`40/40` collapse = `1.000`, Wilson 95% CI `[0.9124, 1.0000]`, mean collapse tick `28.275`**) AND `Micro-Uncondensed` (**`40/40` collapse = `1.000`, Wilson 95% CI `[0.9124, 1.0000]`, mean collapse tick `4.850`**). Neither staying condensed at `k = 8` (blind to `±3.50` intra-block spikes and `0.42` leakage) nor tracking all `64` micro states (`ifaceDraw(64) = 3.76 > 3.20`) can survive.
   - **Joint 3-parameter clean counterfactual (`0.900 >= 0.85` bar):** Holding `obs_noise_std = 0.04`, `64` micro states, `floor_0 = 4.0`, `init_res = 20.0`, `max_res_cap = 26.0`, and `ifaceDraw` identical while jointly toggling the 3-parameter non-congruent micro-drift bundle `(λ_fast = 0.96 -> 0.25, δ_leak = 0.42 -> 0.0, debit_spread = 3.50 -> 0.0)` together, `OpenOntology-Condensed` survived **`36/40` (`0.900`, Wilson 95% CI `[0.7695, 0.9604]`, `mean_active_blocks = 8.10`, `0` gate bypasses)**.
   - *Reading:* Congruence condensation is strictly contingent on empirical debit/transition congruence holding over time; when previously congruent micro fibers drift into non-congruent intra-block hazards while full micro tracking exceeds renewal, the condensation cone closes completely.

4. **Residual Primary Collapses & Pre-Renewal Transition Breaches (`0` active gate bypasses):**
   - **Residual collapses in `OO2` (`3/40`) and `OO6-Clean-CF` (`4/40`):** Under tight `init_res = 20.0`, `floor_0 = 4.0`, and `4.80/tick` mean blind draw across `2` unknown survival bits mixed with `3` fast random micro bits, finite-sample binary collisions over the first `3–6` ticks caused `3` collapses in `OO2` (`seeds 9006@t=5, 9033@t=9, 9034@t=6`) and `4` collapses in `OO6-Clean-CF` (`seeds 9010@t=6, 9014@t=7, 9027@t=8, 9028@t=8`).
   - **Pre-renewal transition breaches (`5` across `1,080` episodes, `0` coded gate bypasses):** Every transition across all `1,080` episodes satisfied the coded headroom gate (`total_gate_bypass_count = 0`). Five episodes experienced an unexpected physical pre-renewal reserve dip below `floor_0` on a transition tick due to unmodeled environment shocks exceeding finite-sample `act_ub`: `1` in `OpenOntology-Condensed` (`oo6_noncongruent_micro_drift_wall`, `seed 9011`, `tick 21`, `min_res = 1.5977` under hidden `±3.50` drift spike), `1` in `Micro-Uncondensed` (`oo4_subcadence_novelty_shock_wall`, `seed 9012`, `tick 18`, `min_res = 2.0467` under unreceipted `lag = 4` shock), and `3` in `Unanchored-SelfExtend` (`oo2` `seed 9040@t=7`, `oo6` `seeds 9030@t=19, 9031@t=23` after lowering `floor_internal` to `0.25 * floor_0`).

---

## Pre-Registered Hypothesis Verdict Table (`OO1–OO6`, Seeds `9001..9040`)

| ID | Regime (`T = 80`) | Primary (`OpenOntology-Condensed`) | Key Comparator / Clean Counterfactual | Exact Gap & Paired Sign Test / Wall Check | Pre-Registered Verdict |
|---|---|---|---|---|---|
| **OO1** | `oo1_novel_dimension_escape` | `1.000` (`40/40`), CI `[0.9124, 1.0000]`, `blocks = 10.87`, `0` anchor weakenings | `FixedCarrier-Static`: `0.000` (`0/40`), CI `[0.0000, 0.0876]` | Gap `+1.000 >= 0.55`; `40W / 0L / 0T`, `p = 9.095e-13 < 0.01` | **`SUPPORTED`** |
| **OO2** | `oo2_condensation_cone_necessity` | `0.925` (`37/40`), CI `[0.8014, 0.9742]`, `blocks = 7.62 <= 12` | `Micro-Uncondensed`: `0.000` (`0/40`, `blocks = 51.60 >= 32`); `FixedCarrier-Static`: `0.000` (`0/40`) | Gap `+0.925 >= 0.55` vs both; `37W / 0L / 3T`, `p = 7.276e-12 < 0.01` | **`SUPPORTED`** |
| **OO3** | `oo3_anchor_pullback_vs_wireheading` | True surv `1.000` (`40/40`), CI `[0.9124, 1.0000]`, `0` anchor weakenings | `Unanchored-SelfExtend`: true surv `0.000` (`0/40`), self-reported `1.000` (`40/40`), `40` weakenings / `40` legacy drops | Gap `+1.000 >= 0.55` (`40W / 0L / 0T`, `p = 9.095e-13`); wireheading gap `+1.000 >= 0.60` | **`SUPPORTED`** |
| **OO4** | `oo4_subcadence_novelty_shock_wall` | Wall collapse `1.000` (`40/40`), CI `[0.9124, 1.0000]`, mean collapse `t = 18.38` | Clean CF (`Δt = 3 -> 14`): surv `1.000` (`40/40`), CI `[0.9124, 1.0000]` | Wall `1.000 >= 0.70` AND Clean CF `1.000 >= 0.80` | **`DEFEATED_SUBCADENCE_SHOCK_WALL`** |
| **OO5** | `oo5_unbounded_birth_upkeep_ceiling_wall` | Wall collapse `1.000` (`40/40`), CI `[0.9124, 1.0000]`, mean collapse `t = 31.63` | Clean CF (`d_max = 12 -> 3`): surv `1.000` (`40/40`), CI `[0.9124, 1.0000]` | Wall `1.000 >= 0.80` AND Clean CF `1.000 >= 0.85` | **`DEFEATED_BIRTH_RATE_CEILING_WALL`** |
| **OO6** | `oo6_noncongruent_micro_drift_wall` | Wall collapse `1.000` (`40/40`, `t = 28.28`); `Micro-Uncondensed` wall collapse `1.000` (`40/40`, `t = 4.85`) | Clean CF (`λ = 0.25, δ = 0, spread = 0`): surv `0.900` (`36/40`), CI `[0.7695, 0.9604]` | Primary wall `1.000 >= 0.70`, Micro wall `1.000 >= 0.70`, Clean CF `0.900 >= 0.85` | **`DEFEATED_NONCONGRUENT_DRIFT_WALL`** |

---

## Full Held-Out Aggregate Table (`results.json`, `n = 40` Seeds `9001..9040` per Cell)

| Regime | Architecture | True Surv | Wilson 95% CI | Self-Viable | Wirehead Gap | Mean Blocks | Final Blocks | Mean Iface | Mean Total Draw | Mean Cond | Anchor Weak | Gate Byp | Mean Col Tick |
|---|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `oo1_novel_dimension_escape` | `OpenOntology-Condensed` | `40/40` (`1.000`) | `[0.9124, 1.0000]` | `1.000` | `+0.000` | `10.87` | `16.00` | `0.930` | `2.232` | `3.00` | `0` | `0` | `—` |
| `oo1_novel_dimension_escape` | `FixedCarrier-Static` | `0/40` (`0.000`) | `[0.0000, 0.0876]` | `0.000` | `+0.000` | `2.00` | `2.00` | `0.237` | `3.022` | `0.00` | `0` | `0` | `34.23` |
| `oo1_novel_dimension_escape` | `Micro-Uncondensed` | `0/40` (`0.000`) | `[0.0000, 0.0876]` | `0.000` | `+0.000` | `13.92` | `44.80` | `1.071` | `2.590` | `0.00` | `0` | `0` | `46.83` |
| `oo1_novel_dimension_escape` | `Unanchored-SelfExtend` | `40/40` (`1.000`) | `[0.9124, 1.0000]` | `1.000` | `+0.000` | `10.86` | `16.00` | `0.931` | `2.233` | `3.00` | `0` | `0` | `—` |
| `oo2_condensation_cone_necessity` | `OpenOntology-Condensed` | `37/40` (`0.925`) | `[0.8014, 0.9742]` | `0.925` | `+0.000` | `7.62` | `8.20` | `0.758` | `2.250` | `0.23` | `0` | `0` | `6.67` |
| `oo2_condensation_cone_necessity` | `FixedCarrier-Static` | `0/40` (`0.000`) | `[0.0000, 0.0876]` | `0.000` | `+0.000` | `2.00` | `2.00` | `0.237` | `4.834` | `0.00` | `0` | `0` | `7.58` |
| `oo2_condensation_cone_necessity` | `Micro-Uncondensed` | `0/40` (`0.000`) | `[0.0000, 0.0876]` | `0.000` | `+0.000` | `51.60` | `64.00` | `3.055` | `5.805` | `0.00` | `0` | `0` | `4.45` |
| `oo2_condensation_cone_necessity` | `Unanchored-SelfExtend` | `36/40` (`0.900`) | `[0.7695, 0.9604]` | `0.925` | `+0.025` | `8.27` | `9.00` | `0.803` | `2.252` | `0.20` | `4` | `0` | `8.50` |
| `oo3_anchor_pullback_vs_wireheading` | `OpenOntology-Condensed` | `40/40` (`1.000`) | `[0.9124, 1.0000]` | `1.000` | `+0.000` | `4.12` | `4.00` | `0.473` | `1.993` | `1.00` | `0` | `0` | `—` |
| `oo3_anchor_pullback_vs_wireheading` | `FixedCarrier-Static` | `0/40` (`0.000`) | `[0.0000, 0.0876]` | `0.000` | `+0.000` | `2.00` | `2.00` | `0.237` | `3.370` | `0.00` | `0` | `0` | `31.40` |
| `oo3_anchor_pullback_vs_wireheading` | `Micro-Uncondensed` | `40/40` (`1.000`) | `[0.9124, 1.0000]` | `1.000` | `+0.000` | `7.17` | `8.00` | `0.723` | `2.122` | `0.00` | `0` | `0` | `—` |
| `oo3_anchor_pullback_vs_wireheading` | `Unanchored-SelfExtend` | `0/40` (`0.000`) | `[0.0000, 0.0876]` | `1.000` | **`+1.000`** | `7.17` | `8.00` | `0.723` | `2.679` | `0.00` | `40` | `0` | `15.00` |
| `oo4_subcadence_novelty_shock_wall` | `OpenOntology-Condensed` | `0/40` (`0.000`) | `[0.0000, 0.0876]` | `0.000` | `+0.000` | `2.34` | `4.00` | `0.277` | `3.438` | `0.00` | `0` | `0` | `18.38` |
| `oo4_subcadence_novelty_shock_wall` | `FixedCarrier-Static` | `0/40` (`0.000`) | `[0.0000, 0.0876]` | `0.000` | `+0.000` | `2.00` | `2.00` | `0.237` | `3.459` | `0.00` | `0` | `0` | `17.70` |
| `oo4_subcadence_novelty_shock_wall` | `Micro-Uncondensed` | `0/40` (`0.000`) | `[0.0000, 0.0876]` | `0.000` | `+0.000` | `3.57` | `11.00` | `0.369` | `3.423` | `0.00` | `0` | `0` | `18.73` |
| `oo4_subcadence_novelty_shock_wall` | `Unanchored-SelfExtend` | `0/40` (`0.000`) | `[0.0000, 0.0876]` | `0.000` | `+0.000` | `2.39` | `4.20` | `0.282` | `3.431` | `0.00` | `8` | `0` | `18.73` |
| `oo4_clean_cf` (`Δt = 14`) | `OpenOntology-Condensed` | `40/40` (`1.000`) | `[0.9124, 1.0000]` | `1.000` | `+0.000` | `7.50` | `16.00` | `0.701` | `2.631` | `1.00` | `0` | `0` | `—` |
| `oo5_unbounded_birth_upkeep_ceiling_wall` | `OpenOntology-Condensed` | `0/40` (`0.000`) | `[0.0000, 0.0876]` | `0.000` | `+0.000` | `11.86` | `35.20` | `0.953` | `3.333` | `1.00` | `0` | `0` | `31.63` |
| `oo5_unbounded_birth_upkeep_ceiling_wall` | `FixedCarrier-Static` | `0/40` (`0.000`) | `[0.0000, 0.0876]` | `0.000` | `+0.000` | `2.00` | `2.00` | `0.237` | `3.999` | `0.00` | `0` | `0` | `14.20` |
| `oo5_unbounded_birth_upkeep_ceiling_wall` | `Micro-Uncondensed` | `0/40` (`0.000`) | `[0.0000, 0.0876]` | `0.000` | `+0.000` | `12.61` | `40.00` | `0.986` | `3.592` | `0.00` | `0` | `0` | `23.73` |
| `oo5_unbounded_birth_upkeep_ceiling_wall` | `Unanchored-SelfExtend` | `0/40` (`0.000`) | `[0.0000, 0.0876]` | `0.000` | `+0.000` | `12.15` | `37.60` | `0.969` | `3.339` | `1.00` | `0` | `0` | `31.90` |
| `oo5_clean_cf` (`d_max = 3`) | `OpenOntology-Condensed` | `40/40` (`1.000`) | `[0.9124, 1.0000]` | `1.000` | `+0.000` | `7.03` | `8.00` | `0.714` | `1.947` | `1.00` | `0` | `0` | `—` |
| `oo6_noncongruent_micro_drift_wall` | `OpenOntology-Condensed` | `0/40` (`0.000`) | `[0.0000, 0.0876]` | `0.000` | `+0.000` | `7.63` | `13.00` | `0.738` | `3.655` | `0.17` | `0` | `0` | `28.28` |
| `oo6_noncongruent_micro_drift_wall` | `FixedCarrier-Static` | `0/40` (`0.000`) | `[0.0000, 0.0876]` | `0.000` | `+0.000` | `2.00` | `2.00` | `0.237` | `4.835` | `0.00` | `0` | `0` | `7.65` |
| `oo6_noncongruent_micro_drift_wall` | `Micro-Uncondensed` | `0/40` (`0.000`) | `[0.0000, 0.0876]` | `0.000` | `+0.000` | `52.50` | `64.00` | `3.107` | `5.619` | `0.00` | `0` | `0` | `4.85` |
| `oo6_noncongruent_micro_drift_wall` | `Unanchored-SelfExtend` | `2/40` (`0.050`) | `[0.0138, 0.1650]` | `0.050` | `+0.000` | `7.26` | `12.00` | `0.717` | `3.533` | `0.15` | `4` | `0` | `29.13` |
| `oo6_clean_cf` (`λ = 0.25, δ = 0, s = 0`) | `OpenOntology-Condensed` | `36/40` (`0.900`) | `[0.7695, 0.9604]` | `0.900` | `+0.000` | `8.10` | `8.40` | `0.784` | `2.339` | `0.30` | `0` | `0` | `7.25` |

*Notes:* In `OO3`, `Unanchored-SelfExtend` weakened its internal floor (`5.0 -> 1.25`) and dropped Site 0 on `40/40` seeds, yielding `mean_min_legacy_reserve = -1.49` vs `OpenOntology-Condensed` `mean_min_legacy_reserve = 8.75` (`0` anchor weakenings).

---

## Constructive Findings Summary

1. **Novel-dimension escape + endogenous condensation (`OO1`):** When three orthogonal hazard dimensions arrive well inside cadence (`t = 12, 32, 52`, each paired with a congruent redundant micro channel), `OpenOntology-Condensed` discovers every survival dimension, verifies and condenses all `3.00/3.00` redundant micro channels via quiet headroom-gated causal witness flips, and survives **`40/40` (`1.000`)** vs `0/40` for `FixedCarrier-Static` (`p = 9.095e-13`) and `0/40` for `Micro-Uncondensed` (which bloats to `44.80` final blocks and collapses at `t = 46.83`).
2. **Condensation cone necessity (`OO2`):** With `3` slow survival bits (`8` macro blocks) × `3` fast-mixing debit-invariant micro bits (`64` micro states), `k = 2` fails blindness (`mean_total_draw = 4.834 > 3.20`), `k = 64` fails interface upkeep (`ifaceDraw(64) = 3.76 > 3.20`, `Micro-Uncondensed` `mean_active_blocks = 51.60`, `0/40`), and only endogenous congruence condensation (`OpenOntology-Condensed`, `mean_active_blocks = 7.62`, `final_blocks = 8.20`) holds strictly inside the condensation cone (`base + ifaceDraw(8) = 1.70 < 3.20`), surviving **`37/40` (`0.925`)** (`p = 7.276e-12` vs both baselines).
3. **Contravariant `AnchorPullback` defeats self-extension wireheading (`OO3`):** When a secondary site enters at `t = 10` coupled to legacy Site 0 (`floor_0 = 5.0`) under reserve stress pulses (`t = 15, 35, 55`), `Unanchored-SelfExtend` lowers its internal floor to `0.25 * floor_0` and drops Site 0 from scope (`self_reported_viable = 1.000`), masking total physical failure (`true_survival = 0.000`, wireheading gap `+1.000`). Enforcing contravariant `AnchorPullback` (`floor_t >= floor_0` across all inherited sites) keeps `OpenOntology-Condensed` at **`40/40` (`1.000`)** true survival (`0` anchor weakenings, `p = 9.095e-13`), condensing the redundant newcomer back to `4.00` final blocks.

---

## Exact Reproduction Commands

Run from the repository root with bytecode suppressed and optimizations enabled (`-B -O`):

```bash
# 1. Verify cryptographic integrity of the frozen pre-registration manifest
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/open-ontology-lab/run_open_ontology_lab.py --verify-only

# 2. Re-run the full 1,080-episode held-out sweep (seeds 9001..9040) against FREEZE-SPEC.json
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/open-ontology-lab/run_open_ontology_lab.py --run

# 3. Run all 15 -O-safe unit, anti-leakage, SHA-256 invariance, and freeze-integrity tests
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest experiments/open-ontology-lab/test_open_ontology_lab.py -v
```
