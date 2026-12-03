# Post-Hoc Diagnostic & Attribution Ablations (`EA1`, Non-Pre-Registered)

> **Scope Note:** Sections 1–4 below are **post-hoc diagnostic controls** run on the exact `v2.0.0` held-out seed blocks (`81201..84280`) to disentangle bundled parameters and clarify causal attribution raised during independent peer review; Section 5 runs the literal production `sim_engine.run_a4_episode` stopped policy on a separate disjoint `2,000`-episode null seed block (`900002..904000`, even seeds). Zero frozen files (`FREEZE-SPEC.json`, `PROTOCOL.md`, `sim_engine.py`, `run_lab.py`, `test_affective_attractors_lab.py`, `results.json`, `results_v1_1_historical.json`) were modified.

## 1. A1 Exact `ScalarUtility` Drift & Chronology Note
- Matched scalar tick earns `+0.85` (`1.25 - 0.15 - 0.25`); mismatched tick costs `-0.95` (`1.25 - 0.15 - 2.05`).
- With `switch_lag = 1` on mean block length `5.5`, theoretical long-run match probability is `1/2 - (1/3)/5.5 = 0.439394` (`drift = -0.159091/tick`).
- Empirical `v2.0.0` mean match rate = `0.452292` (scheduled debit drift = `-0.135875/tick`, mean final reserve = `1.97125`), qualitatively consistent with the `31/80 = 0.3875` random-walk survival tail at `T = 120` from `res_init = 18.0` (the exact survival count is determined by debit ordering and the first floor crossing; collapse is recorded before reserve resetting, so resetting affects subsequent reserve values rather than the `31/80` survival count) while still losing decisively to `AffectiveRouter4Mode = 80/80` (`p = 3.55e-15`).
- *Historical chronology note:* `v1.0.0` (`90758b9ec5`) aborted at the `tools/daoli.py` JSON adapter before producing any held-out output; `v1.1.0` (`ab868f42b2` → `cac51d120d`) ran on `81101..84180`; `v2.0.0` (`2524346f68` → `a72c427df8`) ran on `81201..84280`. Note `9/10` consists of `8/9` matched behavioral/wall criteria plus `1/1` software firewall contract (`H-A4-3`, auditing `14` collapse-bearing streams across `A1, A2, A3b, A4`, omitting the `3` non-collapse `A3a` hysteresis arms).

## 2. A2 Sensor Sensitivity vs. Specificity Decomposition & Scope Boundary (`N = 80`)
- Nominal (`sens=0.92, spec=0.92`): `0/80` collapses
- Lowering **sensitivity only** (`sens=0.50, spec=0.92`): `7/80` collapses
- Lowering **specificity only** (`sens=0.92, spec=0.50`): `44/80` collapses
- Combined `WALL_A2_NoisyCueBlinded` (`sens=0.50, spec=0.50`): `72/80` collapses
- *Scope boundary vs. Lean `E3.3`:* Frozen `sim_engine.py` continues generating cues after every rejection (`cues_rejected` is a telemetry counter that does not alter future plant cue generation). Hence frozen `H-A2-1` tests the reserve consequence of **repair vs. leaving mismatches unrepaired** (`liveGuilt` vs. non-repair), whereas the stronger distinction between **active port closure (`portOpen := false`) and passive neglect** is proved formally in revised Stratum-1 Lean `E3.3` and not separately discriminated by frozen `v2.0.0`.
- *Additional caveats:* `v1.1.0 → v2.0.0` also adjusted `slip_prob` (`0.18 → 0.14`), and `6/80` noisy-cue runs still collapsed in `v1.1.0` at `repair_cost = 0.40 < 0.45`; `ProxyAddictionLoop` sets `intact = False` unconditionally at `t = 0` and breaches deterministically at step `9`.

## 3. A3b Parameter Decoupling & Endpoint Clarification (`N = 80`)
- Damping only (`μ = 0.45`, no cap/deadband): `80/80` survivors
- Cap only (`cap = 2.0`, no damping/deadband): `80/80` survivors
- Deadband only (`τ = 0.20`, no damping/cap): `0/80` survivors
- *Clarification:* `A3b` isolates physical damping/saturation stabilization rather than repeated-game cooperative reopening (`E7.4`); `WALL_A3_OneWayPredator` switches the failure endpoint from amplitude blowup to deterministic reserve depletion (`-0.50/tick`); and `Spiral_mean_max_amp = 3.12e+5` is the mean of per-episode maximum amplitudes across all 60 steps (including post-breach ticks).

## 4. A4 2×2 Crossed Detector × Schedule Matrix & Observation Boundary (`N = 80`)

| Detector | Interval / Cost | Post-Onset Detections (`/40`) | Survivors (`/80`) | H0 False Alarms (`/40`) | Early H1 Alarms (`/40`) |
|---|---|---:|---:|---:|---:|
| `single_origin_kt` | `2 / 0.25` | `27/40` | `67/80` | `0/40` | `0/40` |
| `single_origin_kt` | `1 / 0.12` | `40/40` | `80/80` | `0/40` | `0/40` |
| `changepoint_ville_mixture` | `2 / 0.25` | `33/40` | `73/80` | `0/40` | `0/40` |
| `changepoint_ville_mixture` | `1 / 0.12` | `40/40` | `80/80` | `0/40` | `0/40` |

- **Attribution:** On the slower `(2, 0.25)` schedule, the proper-prior change-point Ville mixture raises post-onset detections from `27/40` to `33/40` (`67/80 → 73/80` survival); on the faster `(1, 0.12)` schedule, BOTH detectors achieve `40/40` detections (`80/80` survival). Thus the `v1.1 → v2.0` headline jump reflects the **joint change of schedule and detector**, not the mixture alone.
- **Observation Boundary:** The `TV = 0` blindness claim applies strictly to the external passive observation channel (`p = 0.30` in both `H0` and `H1`) when the passive policy neither reads its own reserve increment nor adopts an always-switch conservative baseline (note an always-switch policy earns `1.10 - 0.75 = +0.35/tick` under both regimes without detecting `H1`).
- **FPR Convention:** Frozen `run_lab.py` computes `Playful_FPR = (h0_fa + early_h1) / 80`; conventional Youden's $J$ uses H0-conditional `h0_fa / 40` with early-H1 alarms reported separately. Since both counts equal `0/40` on `v2.0.0`, both conventions yield `FPR = 0.000` and `Youden's J = 1.000`.

## 5. Production Stopped Policy Null Crossing Check (`sim_engine.run_a4_episode`, Monte Carlo)
- Direct calls to frozen `sim_engine.run_a4_episode` (stops probing at first alarm `mix_e ≥ 20.0`, boundary null `p = p0 = 0.15`, `2000` independent `60`-step episodes on disjoint even seeds `900002..904000`): **`39/2000 = 0.0195`** false-alarm crossings (`≤ 0.05` Ville bound; exact arithmetic expectation of the unstopped martingale at `p = p0` is `1.0`).
