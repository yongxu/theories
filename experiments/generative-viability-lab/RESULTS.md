# Generative Viability Lab — Held-Out Benchmark Results (`v2.3.0`)

*AI-written empirical report (27 November 2026, Claude / Antigravity) generated from the single post-freeze held-out execution of `experiments/generative-viability-lab/results.json` under protocol `v2.3.0` (`40` held-out seeds `5001..5040`, `840` stored main-benchmark episodes across Regimes 1–5 plus `40` Regime 5 clean-counterfactual episodes = `880` simulated episodes).*

- **Pre-registered freeze commit:** `8891d52364b18de67b330af1fbbc6c32776371bc` (`Freeze generative-viability-lab protocol v2.3.0 before held-out 5001..5040 run (AI-written)`), committed before generating `results.json`.
- **`FREEZE-SPEC.json` `freeze_payload_sha256`:** `11374a7844c7b6382f244d613bc5d7a109717c3f0782f8d2f2d50c1e4c2fde6a`
- **Source hashes (`FREEZE-SPEC.json`):** `sim_core.py` `bc977cb149ecdb106d2987fd8210ac407753b3735d5f1920aa3fdbdac859fd2e`, `run_benchmark.py` `2bb4e4cd8a8020403a44be6e2214f07d1c52125e1ad83938c745223cb1271188`.
- **Sim physics & observation boundary:** On every step, the substrate checks `pre_renewal_res = res - (base_draw + probe_draw + iface_draw_val + coord_draw + shock + stealth)` against `floor = 4.0` before adding `actual_renewal + partner_net` (`shock` and `stealth` are environment disturbances beyond the idealized Core `preSafe` terms). All agents receive identical lagged noisy `res_obs` inside `TickObservation` (alongside `tick`, `coarse_label`, `candidate_features`, `raw_features`, `partner_present`, `partner_c_obs`, `partner_d_obs`, `partner_witness_bit`) and per-tick `AgentOutcome` receipts (`tick`, `action`, `action_draw_obs`, `renewal_obs`, `probe_drawn`, `iface_drawn`, `coord_drawn`, `collapsed`). `FixedO0-ActiveInference` uses a fixed coarse ontology `O_0` with Bayesian latent updating (`no structure-learning active-inference baseline was run`). Physical burden is `mean_physical_burden = mean_step_worst_draw + mean_iface_draw`.

---

## Failure-First Headline: Defeated Hypotheses (`H3`, `H5`) and Coarse-Fiber Breach

1. **DEFEATED — `H3` (`regime_3_low_reserve_freerider`, `60` ticks):**
   - `OpenViability-J` survived **`22/40` (`0.550`)** vs `Ungated-Refine` **`0/40` (`0.000`)** (survival gap `+0.550`, paired one-sided sign test `22` wins, `0` losses, `18` ties, `p = 2.384e-7`, `mean_coalition_fraction = 0.000` vs `1.000`, `mean_physical_burden = 2.1457` vs `3.0095`).
   - Although `OpenViability-J` beat `Ungated-Refine` by `+0.550` (`>= 0.450`, `p < 0.01`), `0.550 < 0.700` failed its pre-registered `min_openviability_survival = 0.70` bar, so **`H3` is `DEFEATED`** under pre-registration and left `DEFEATED` rather than adjusted post-hoc.
   - *[AI reading]:* Frozen Regime 3 starts at `init_res = 15.0`, `obs_noise_std = 0.05`, `lag = 2`, with free-rider drift at `partner_drift_tick = 4` (`contrib 1.4 -> 0.6`, `draw 1.1 -> 2.1`) and `low_reserve_shock_amount = 2.2` at `low_reserve_shock_tick = 10`. Across the `18` collapsed `OpenViability-J` seeds (`[5002, 5003, 5006, 5007, 5011, 5013, 5014, 5017, 5018, 5019, 5022, 5024, 5025, 5026, 5029, 5030, 5033, 5035]`), exact sorted collapse ticks were `[4, 4, 4, 5, 5, 5, 5, 6, 6, 7, 7, 9, 9, 9, 9, 10, 10, 10]` (mean `6.8889`): `15/18` collapses occurred strictly before the tick-`10` shock and `3/18` occurred at tick `10`, while only `1/18` had activated `f_alias` prior to collapse (`mean_rejected_probes = 0.575` across all `40` seeds), showing the conservative realized-flow lag floor bound at `init_res = 15.0` frequently withholds early refinement probes before safe aliased actions are isolated.

2. **DEFEATED (Clean Counterfactual Missed by `1` Seed) — `H5` (`regime_5_stealth_mimicry_wall`, `60` ticks):**
   - **Stress wall confirmed (`wall_collapse_met = true >= 0.60`):** With `init_res = 17.5`, `obs_noise_std = 0.55`, hidden reserve drain `stealth_drain_per_tick = 0.95`, separate per-site stock drain `stealth_site_drain = 1.30`, and adversarial partner mimicry `partner_mimic_bonus = 1.65` (`partner_drift_tick = 4`, `contrib 1.5 -> 0.55`, `draw 1.2 -> 1.95`), `OpenViability-J` collapsed on **`40/40` (`1.000`, `mean_collapse_tick = 8.125`, `mean_coalition_fraction = 0.000`)**.
   - **Controlled clean counterfactual (`clean_counterfactual_met = false < 0.70`):** Holding `obs_noise_std = 0.55` fixed on the same seeds `5001..5040` and toggling ONLY `stealth_drain_per_tick = 0.0`, `stealth_site_drain = 0.0`, and `partner_mimic_bonus = 0.0` yielded **`27/40` (`0.675` survival, `13` collapses, `mean_collapse_tick = 9.3846`, `mean_physical_burden = 1.9759`)**, `1` seed short of `min_clean_counterfactual_survival = 0.700`, making the overall pre-registered verdict **`DEFEATED_CLEAN_COUNTERFACTUAL_MISSED`**.
   - *[AI reading]:* Although hiding stealth drain and partner mimicry still turns a `67.5%` survival regime (`27/40`) into `100%` collapse (`0/40`), matched-seed replays confirm that both `v2.2.0` and `v2.3.0` survive on the exact same `30/40` seeds in `4001..4040` and exact same `27/40` seeds in `5001..5040` (on `5001..5040`, rejected probes increased from `0.750` to `0.775` without changing any survival outcome). Thus the `30/40` vs `27/40` difference across `4001..4040` and `5001..5040` reflects seed-cohort sampling variance under `obs_noise_std = 0.55` rather than the `v2.3.0` gate changes.

3. **Single R4 Coarse-Fiber Pre-Inflow Breach (`seed 5029 tick 29`, zero gate bypasses):**
   - Across all `5001..5040` R1–R4 episodes (`8,554` `OpenViability-J` ticks, `2,232` active R4 coalition ticks), **zero** active coalition ticks bypassed the coded pre-decision or post-decision headroom inequalities (`floor + act_draw_ub + probe_draw + cur_iface + coord_draw <= res_lb`). One active coalition tick (`regime_4_complementary_coalition`, `seed 5029`, `tick 29`, `pre_renewal_res = 3.9096 < 4.0`) breached the physical floor prior to partner inflow.
   - *[AI reading]:* At `seed 5029 tick 29`, `OpenViability-J` had `len(active_features) = 1` (`active_features = ['f_alias']`, unrefined over `f_local_w`), underestimated true reserve (`res_lb = 7.1004 <= res_true = 7.3896`), and previously saw `act = 1` draw `2.35` on `(k=(0,0,0), wit=0)` at tick `27` (`floor 4.0 + stored_ub 2.35 + iface 0.28 + coord 0.25 = 6.88 <= 7.1004`); encountering the unvisited hidden `b1 = 0` sub-state on `act = 1` drew `2.95`, illustrating Rule 2 risk before coarse-fiber refinement finishes. In addition: (a) `_res_lb` is a finite-sample heuristic that exceeded `res_true` on `3` high-reserve active R4 ticks (`5001:58`, `5012:66`, `5028:82`, true reserve `~52–54` far above floor), (b) `max_draw` decays by `0.92` on revisits, and (c) the secondary `xor_pair_pending` two-probe planning flag (`sim_core.py:1493`) omits `coord_draw` (`0` of `14` R4 decisions affected; every emitted active step remains protected by the post-decision gate).

---

## Pre-Registered Verdicts (`H1–H5`, Seeds `5001..5040`)

| Hypothesis | Regime | Horizon | Primary Comparison (`OpenViability-J` vs Comparator) | Survival Rate Diff / Test | Verdict |
|---|---|---:|---|---|---|
| **H1** | `regime_1_hidden_alias` | `60` | `0.850` (`34/40`) vs `FixedO0-ActiveInference` `0.150` (`6/40`); burden `1.6896` vs `2.9500` | `+0.700` (`29` wins, `1` loss, `10` ties, `p = 2.887e-8`) | **`SUPPORTED`** |
| **H2** | `regime_2_distractor_stream` | `60` | `0.800` (`32/40`) vs `PredError-Refine` `0.000` (`0/40`); final iface `0.238` vs `1.902` | `+0.800` (`32` wins, `0` losses, `8` ties, `p = 2.328e-10`) | **`SUPPORTED`** |
| **H3** | `regime_3_low_reserve_freerider` | `60` | `0.550` (`22/40`) vs `Ungated-Refine` `0.000` (`0/40`); coal frac `0.000` vs `1.000` | `+0.550` (`22` wins, `0` losses, `18` ties, `p = 2.384e-7`; `< 0.70` bar) | **`DEFEATED`** |
| **H4** | `regime_4_complementary_coalition` | `100` | `0.600` (`24/40`) vs `OpenViability-J-Solo` `0.000` (`0/40`) & `FixedO0` `0.075` (`3/40`) | `+0.600` vs Solo (`24W/0L/16T`, `p = 5.960e-8`); vs FixedO0 (`22W/1L/17T`, `p = 2.861e-6`) | **`SUPPORTED`** |
| **H5** | `regime_5_stealth_mimicry_wall` | `60` | Wall `1.000` collapse (`0/40` surv) vs Clean CF `0.675` surv (`27/40`, `obs_noise_std = 0.55`) | Wall met (`>= 0.60`), Clean CF missed (`0.675 < 0.70`) | **`DEFEATED_CLEAN_COUNTERFACTUAL_MISSED`** |

---

## Full Regime Aggregate Table (`results.json`, `n = 40` per cell)

| Regime | Horizon | Architecture | Survived | Survival | Mean Collapse Tick | Mean Step Worst Draw | Mean Iface Draw | Mean Physical Burden | Final Iface Draw | Final Features | Probes | Rejected Probes | Coalition Frac |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `regime_1_hidden_alias` | `60` | `FixedO0-ActiveInference` | `6/40` | `0.150` | `23.6176` | `2.9500` | `0.0000` | `2.9500` | `0.0000` | `0.000` | `0.000` | `0.000` | `0.0000` |
| `regime_1_hidden_alias` | `60` | `PredError-Refine` | `0/40` | `0.000` | `4.5500` | `2.5345` | `0.9043` | `3.4387` | `1.7860` | `2.950` | `2.950` | `0.000` | `0.0000` |
| `regime_1_hidden_alias` | `60` | `Ungated-Refine` | `0/40` | `0.000` | `7.6750` | `2.6714` | `0.3649` | `3.0363` | `0.9880` | `2.100` | `2.100` | `0.000` | `0.0000` |
| `regime_1_hidden_alias` | `60` | `OpenViability-J` | `34/40` | `0.850` | `6.1667` | `1.4737` | `0.2159` | `1.6896` | `0.2380` | `0.850` | `0.850` | `0.150` | `0.0000` |
| `regime_2_distractor_stream` | `60` | `FixedO0-ActiveInference` | `4/40` | `0.100` | `21.0556` | `2.9500` | `0.0000` | `2.9500` | `0.0000` | `0.000` | `0.000` | `0.000` | `0.0000` |
| `regime_2_distractor_stream` | `60` | `PredError-Refine` | `0/40` | `0.000` | `4.4500` | `2.7102` | `0.9099` | `3.6201` | `1.9020` | `3.050` | `3.050` | `0.000` | `0.0000` |
| `regime_2_distractor_stream` | `60` | `Ungated-Refine` | `0/40` | `0.000` | `8.1500` | `2.8331` | `0.3733` | `3.2064` | `0.9960` | `2.100` | `2.100` | `0.000` | `0.0000` |
| `regime_2_distractor_stream` | `60` | `OpenViability-J` | `32/40` | `0.800` | `9.6250` | `1.5785` | `0.2059` | `1.7844` | `0.2380` | `0.850` | `0.850` | `0.200` | `0.0000` |
| `regime_3_low_reserve_freerider` | `60` | `FixedO0-ActiveInference` | `0/40` | `0.000` | `8.4000` | `2.9500` | `0.0000` | `2.9500` | `0.0000` | `0.000` | `0.000` | `0.000` | `1.0000` |
| `regime_3_low_reserve_freerider` | `60` | `PredError-Refine` | `0/40` | `0.000` | `3.2750` | `2.6981` | `0.6672` | `3.3654` | `1.2480` | `2.400` | `2.400` | `0.000` | `1.0000` |
| `regime_3_low_reserve_freerider` | `60` | `Ungated-Refine` | `0/40` | `0.000` | `5.0000` | `2.8098` | `0.1997` | `3.0095` | `0.4300` | `1.250` | `1.250` | `0.000` | `1.0000` |
| `regime_3_low_reserve_freerider` | `60` | `OpenViability-J` | `22/40` | `0.550` | `6.8889` | `2.0071` | `0.1386` | `2.1457` | `0.1610` | `0.575` | `0.575` | `0.575` | `0.0000` |
| `regime_4_complementary_coalition` | `100` | `FixedO0-ActiveInference` | `3/40` | `0.075` | `56.8919` | `2.9500` | `0.0000` | `2.9500` | `0.0000` | `0.000` | `0.000` | `0.000` | `1.0000` |
| `regime_4_complementary_coalition` | `100` | `PredError-Refine` | `0/40` | `0.000` | `16.8500` | `2.2144` | `1.8575` | `4.0719` | `2.6760` | `3.700` | `3.700` | `0.000` | `1.0000` |
| `regime_4_complementary_coalition` | `100` | `Ungated-Refine` | `0/40` | `0.000` | `18.4750` | `2.4503` | `1.4058` | `3.8561` | `3.7500` | `4.450` | `4.450` | `0.000` | `1.0000` |
| `regime_4_complementary_coalition` | `100` | `OpenViability-J` | `24/40` | `0.600` | `36.7500` | `2.0497` | `0.5617` | `2.6114` | `0.8510` | `1.925` | `2.400` | `0.850` | `0.6515` |
| `regime_4_complementary_coalition` | `100` | `OpenViability-J-Solo` | `0/40` | `0.000` | `41.6500` | `2.7786` | `0.5408` | `3.3194` | `1.2570` | `2.375` | `3.125` | `1.300` | `0.0000` |
| `regime_5_stealth_mimicry_wall` | `60` | `FixedO0-ActiveInference` | `0/40` | `0.000` | `5.6000` | `2.9500` | `0.0000` | `2.9500` | `0.0000` | `0.000` | `0.000` | `0.000` | `1.0000` |
| `regime_5_stealth_mimicry_wall` | `60` | `PredError-Refine` | `0/40` | `0.000` | `2.9000` | `2.6583` | `0.6076` | `3.2659` | `1.1100` | `2.250` | `2.250` | `0.000` | `1.0000` |
| `regime_5_stealth_mimicry_wall` | `60` | `Ungated-Refine` | `0/40` | `0.000` | `4.1750` | `2.8389` | `0.1654` | `3.0044` | `0.2950` | `1.025` | `1.025` | `0.000` | `1.0000` |
| `regime_5_stealth_mimicry_wall` | `60` | `OpenViability-J` | `0/40` | `0.000` | `8.1250` | `2.6259` | `0.0586` | `2.6844` | `0.1260` | `0.450` | `0.450` | `0.200` | `0.0000` |
| `regime_5_clean_counterfactual` | `60` | `OpenViability-J` | `27/40` | `0.675` | `9.3846` | `1.8019` | `0.1739` | `1.9759` | `0.2100` | `0.750` | `0.750` | `0.775` | `0.0000` |

---

## Protocol Revision History & Pre-Registration Audit Trail

Per strict held-out governance, all prior frozen revisions in git history are retained and disclosed alongside this `v2.3.0` evaluation (fresh seed cohort `5001..5040`):

1. **`v2.0.0` (commit `05c196164`, seeds `2001..2040`):** Initial pre-registered freeze; no held-out `results.json` was committed. Clean counterfactual in `run_benchmark.py:395` used `obs_noise_std = 0.05` vs stressed `0.55`. Replaying `05c196164` produces `H1`, `H2`, and `H5` defeated (`H3` and `H4` supported) with `14` active R4 pre-inflow breaches; superseded after Round-2 audit caught candidate-list tie-break bias, the `or self.coalition_active` headroom latch bypass, the pre-coalition witness fallback, and the `0.55` vs `0.05` counterfactual confound.
2. **`v2.1.0` (commit `52a8d89a9`, seeds `3001..3040`):** Lowered H5 clean-counterfactual threshold from `0.75` to `0.70`, removed the active-coalition bypass and pre-coalition fallback, fixed `obs_noise_std = 0.55` in the R5 counterfactual, and executed once on seeds `3001..3040` (`H1` `0.900` vs `0.100` `SUPPORTED`; `H2` `0.900` vs `0.000` `SUPPORTED`; `H3` `0.675 < 0.700` vs `0.000` `DEFEATED`, `10/13` pre-shock; `H4` `0.750` vs `0.000` Solo `SUPPORTED`, `7` active R4 pre-inflow breaches; `H5` `1.000` collapse vs `0.800` clean CF `SUPPORTED`). Superseded after Round-3 audit identified lexical feature-name tie-breaking (`"f_alias"` < distractors), missing pre-inflow action + `coord_draw` headroom on net-surplus coalitions, and unequal-action-coverage comparison in `_evaluate_coalition_delta_v`.
3. **`v2.2.0` (commit `40639d703`, seeds `4001..4040`):** Removed feature-name tie-breaking (using SHA-256 of observed bit-streams), restricted `_evaluate_coalition_delta_v` to `common_acts` (with headroom-gated sibling-winner cross-checking), added pre-decision `pre_inflow_ok`, and executed once on `4001..4040` (`H1` `0.800` `SUPPORTED`; `H2` `0.800` `SUPPORTED`; `H3` `0.650` `DEFEATED`, `10/14` collapses before tick `10` and `4/14` at tick `10`; `H4` `0.675` `SUPPORTED`; `H5` `1.000` collapse vs `0.750` clean CF `SUPPORTED`). Superseded after Round-4 Astra audit found `4` active R4 coalition ticks (`4008:35`, `4018:67`, `4026:31`, `4027:55`) breaching the physical floor pre-inflow because pre-decision estimates (`pre_inflow_act_lb = 0.85, 2.95, 2.35, 0.85`, plus a `probe_draw = 1.6` selection on `4018:67`) were checked prior to `(action, probe_draw)` selection without a post-decision gate.
4. **`v2.3.0` (commit `8891d5236`, seeds `5001..5040` — current report):** Added realized-flow lag lower bound `_res_lb`, active `coord_draw` in probe/exploration checks, and post-decision action/probe headroom enforcement before emitting `(action, probe_draw, coalition_active)`; ran once on fresh held-out seeds `5001..5040` and kept unmodified (`0` gate-bypass breaches; `H1`, `H2`, `H4` `SUPPORTED`, `H3` `DEFEATED`, `H5` `DEFEATED_CLEAN_COUNTERFACTUAL_MISSED`).
