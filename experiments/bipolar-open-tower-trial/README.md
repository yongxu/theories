# `BOT1` Boundary Trial (`试界场`): Bipolar Open-System Tower (`BipolarOpenTower`)

Pre-registered deterministic simulation (`trial_id: BOT1-BIPOLAR-OPEN-TOWER-TRIAL-v1`, `horizon: 40` steps, pure Python 3 stdlib, zero bare checks, `-B -O -W error` clean) paired with the `0`-axiom `Init`-only Lean 4 package [`BipolarOpenTower`](../integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/Core.lean) and Common Ground topics ([EN](../../theories/becoming/topics/BIPOLAR-OPEN-TOWER.md) · [中文](../../theories/becoming/topics/BIPOLAR-OPEN-TOWER.zh.md)).

> **Firewall 1 (`验 ⊭`, Rule 2):** Finite-horizon runs (`40` steps) NEVER certify eternal safety or group closure (`never_certified_by_finite_logs: true`, `"eternal_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`).
> **Firewall 2 (`独 ⊭`):** Dynamical cone viability or group reversibility NEVER entails external normative stance (`dynamics_entails_external_stance: false`, `"orientation_status": "DYNAMICS_GUARDED_ORIENTATION_OPEN"`). [`THEWAY.md`](../../THEWAY.md) remains untouched.

## Seven Pre-Registered Deterministic Regimes (`RESULTS.json`)

| # | Regime | Matched `BipolarOpenTower` Theorem | Key Measured Telemetry (`T = 40`) | Verdict |
|---:|---|---|---|---|
| 1 | **`viable_four_wall_cone`** | [`FourWallUnifiedCone.unified_four_wall_headroom_iff`](../integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/FourWallUnifiedCone.lean) & `unified_four_wall_certifies_gfp` | `floor = 10`, `initial_reserve = 30`, draws `3 + 2 + (2*2) + 3 = 12 <= 20`, `lag_steps = 2 < CutAt(5)`; `min_post_draw_reserve = 18 >= 10`, `breach_step = null` | `VIABLE_CONE_HELD` |
| 2 | **`breach_coarse_only`** | `breach_coarse_wall_only` | `floor = 10`, `initial_reserve = 25` (`headroom = 15`); other 3 walls fit (`2, 2, 2` individually & sum `6 <= 15`), while `coarse_draw = 16` breaks headroom (`total_draw = 22 > 15`); `breach_step = 0` (`post_draw = 3 < 10`) | `SINGLE_WALL_BREACH` |
| 3 | **`breach_interface_only`** | `breach_interface_wall_only` | Other 3 walls fit (`2, 2, 2`), while `iface_draw = 16` breaks headroom (`total_draw = 22 > 15`); `breach_step = 0` (`post_draw = 3 < 10`) | `SINGLE_WALL_BREACH` |
| 4 | **`breach_lag_only`** | `breach_lag_wall_only` & `lag_window_fits_cutAt` | Other 3 walls fit (`2, 2, 2`), while `lag_steps = 6 >= CutAt(5)` (`lag_rate = 3`, `lag_draw = 18 > 15`, `total_draw = 24`); `breach_step = 0` (`post_draw = 1 < 10`) | `SINGLE_WALL_BREACH` |
| 5 | **`breach_pooled_only`** | `breach_pooled_wall_only` | Other 3 walls fit (`2, 2, 2`), while `pooled_deficit = 16` breaks headroom (`total_draw = 22 > 15`); `breach_step = 0` (`post_draw = 3 < 10`) | `SINGLE_WALL_BREACH` |
| 6 | **`v4_lossless_group_slice_vs_unit_dissipation`** | [`GroupSliceDegeneration.v4_klein_group_slice_witness`](../integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/GroupSliceDegeneration.lean) & `unit_dissipation_breaks_group_inverse` | Zero-dissipation `V4 = Bool × Bool` bitwise XOR: all `4` elements bijective & involutive, period-`2` (`g_cuozong`) and period-`4` (`g_cuo`, `g_zong`) close losslessly at `constant_storage = 10`. With `1`-unit dissipation/step: storage collapses `10 -> 0` at `collapse_step = 10`, and `((False, False), 1)` vs `((False, False), 0)` collide at `((True, False), 0)` (`breaks_injectivity: true`) | `GROUP_SLICE_LOSSLESS_VS_UNIT_DISSIPATION_COLLAPSE` |
| 7 | **`vsim_absorbing_vs_supercritical`** | [`ApproximateSeatInvariance.approxSeat_absorbing_preserves_gfp`](../integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/ApproximateSeatInvariance.lean) & `supercritical_drift_escapes_seat_tube` | `radius = 4`: absorbing `gain(r) = min(4, (r + 1) // 2)` holds `max_excursion = 4 <= 4` (`final = 1`) over `T = 40`; supercritical `gain(r) = 2 * r + 1` from `r_0 = 1` escapes `1 -> 3 -> 7 > 4` at `escape_step = 2` | `ABSORBING_PRESERVES_TUBE_VS_SUPERCRITICAL_ESCAPE` |

## Re-run & Verification

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/bipolar-open-tower-trial/run_trial.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/bipolar-open-tower-trial -v
```
