# Wisdom Dynamics Frontier Boundary Lab (`M1–M5`) — Held-Out Empirical Results

Generated once by `run_lab.py` from the SHA-256 frozen engine; do not edit by hand.

- Row: `FM3`; lab: `wisdom-dynamics-frontier-lab`
- Held-out seeds: `88101..88180` (`N = 80` per arm, disjoint from dev calibration `2001..2020`)
- Frozen `FREEZE-SPEC.json` SHA-256: `ac4cbf1f8c7bf90f3159d5a68a3977910893ec0c12f61dea710cbbbef06b4585`
- Overall certification (`AGENTS.md` Rule 2): **`NEVER_CERTIFIED_BY_FINITE_LOGS`**
- Pre-registered criteria passed: **5 / 5**

Reproduce: `PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/wisdom-dynamics-frontier-lab/run_lab.py`

## 1. Pre-Registered Criteria Summary

| Criterion | Verdict | Observed |
|---|---|---|
| `C1_m1_partitioned_vs_central_and_wall` | PASS | part_cell0=80/80, surv>=3=80/80, cent=80/80, wall_multi=80/80, p=8.272e-25 |
| `C2_m2_trap_repair_and_deceptive_wall` | PASS | trap_col=80/80, rep_rec=80/80, rep_col=0/80, wall_silent_col=80/80, p=8.272e-25 |
| `C3_m3_hormesis_overload_and_wall` | PASS | band_col=0/80, fa=0/80, over_col_bnd=80/80, wall_pre=0, wall_col=80/80, p=8.272e-25 |
| `C4_m4_probe_unwind_and_ambient_wall` | PASS | probe_col=80/80, unwind_col=0/80, wall_col=80/80, wall_pre_alarm=0/80, p=8.272e-25 |
| `C5_m5_remission_hxaro_and_dual_wall` | PASS | rem_ok=80/80, bypass_breach=80/80, hxaro_safe=80/80, wall_dual_breach=80/80, p=8.272e-25 |

## 2. Failure Walls Confirmed (`ONLINE_REFUTED`, `NEVER_CERTIFIED_BY_FINITE_LOGS`)

- `WALL_M1_correlated_shock`: 80/80 multi-cell failures under global correlated shock.
- `WALL_M2_deceptive_repair_signal`: 80/80 silent reserve collapses behind benign trust proxy (`CONE_UNREFUTABLE_BLIND_SPOT`).
- `WALL_M3_hormetic_threshold_overshoot`: 80/80 post-drift collapses (`pre_t8 = 0`).
- `WALL_M4_ambient_zero_margin_drift`: 80/80 unmonitored collapses (`0` pre-alarms, `CONE_UNREFUTABLE_BLIND_SPOT`).
- `WALL_M5_synchronized_dual_drought`: 80/80 reciprocal-pair breaches under simultaneous drought.
