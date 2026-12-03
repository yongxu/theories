# Post-Hoc Diagnostic & Sensitivity Suite (`EA2`, Non-Pre-Registered)

> **Scope Note:** Non-pre-registered post-hoc diagnostics generated `2026-12-03T09:27:30Z` against unmodified frozen `v1.0.0` (`FREEZE-SPEC.json` SHA-256 `dc1f38206fe62bd47fa502a986fafac3166dc07446beaecbc3926515d58472dd`). Zero frozen files (`PROTOCOL.md`, `sim_engine.py`, `run_lab.py`, `test_cognitive_attractors_lab.py`, `FREEZE-SPEC.json`) or committed held-out outputs (`results.json`, `daoli_audit.json`, `RESULTS.md`) were modified.

## 1. `WALL_C4_RecklessOverInterrogation` Mean vs. Median Suspicion & Breach-Cause Breakdown (`94101..94180`, `N = 80`)

- **Exact breach causes (`N = 80`):** `reserve_depletion = 80/80`, `suspicion_rupture = 0/80`, `none = 0/80` (breach step: `min = 18`, `median = 19.0`, `max = 19`).
- **Pre-collapse suspicion across all `80/80` episodes:** `suspicion_at_breach` mean = `0.030944`, median = `0.015211`, max = `0.905136` (always strictly below `crash_bound = 8.0`; across the `79/80` non-alarmed seeds, `suspicion_at_breach` mean = `0.019878`, max = `0.077549`, strictly `< 0.15`).
- **Single-seed Ville `H0` alarm & post-collapse geometric tail explaining `mean_final_suspicion = 57.644461`:** Because `WALL_C4` probes unconditionally every tick (`80` probes/episode vs. `40` even-tick reserve-gated probes in `RealityAnchoredOpenInquiry`), `1/80` (`0.0125`) benign seed(s) crossed `mix_e >= 20.0` (well within the `<= 0.05` Ville bound; `RealityAnchoredOpenInquiry` had `0/80` = `0.0`). Specifically, seed `94115` (`alarm_step = 3`, `suspicion_at_breach = 0.905136` at `breach_step = 18` via `reserve_depletion`, growing post-collapse to `final_suspicion = 4610.101989` at `t = 79`); that post-collapse tail contributes `57.626` (`99.97%`) of the `80`-seed arithmetic mean while leaving the median at `0.015449`:
  - All `80` seeds `final_suspicion`: **mean = `57.644461`**, **median = `0.015449`**, `p90 = 0.040585`, `p95 = 0.060341`, `max = 4610.101989`.
  - Non-alarmed `79/80` seeds `final_suspicion`: **mean = `0.018417`**, **median = `0.015077`**, `max = 0.080802`.

| Alarmed Seed | Breach Step | Breach Cause | Alarm Step | Post-Breach Alarm? | Suspicion at Breach | Final Suspicion (`t=79`) | `max_e` |
|---:|---:|---|---:|---|---:|---:|---:|
| `94115` | `18` | `reserve_depletion` | `3` | `False` | `0.905136` | `4610.101989` | `23.995933` |

## 2. Direct Production `2,000`-Episode Boundary-Null Ville Check (`960002..964000`, Even Seeds)

Direct calls to frozen `sim_engine.run_c4_paranoia_episode` at the exact boundary null `p_probe_benign = p0_null = 0.15` (`threshold = 20.0`, theoretical Ville bound `<= 0.05`) over `N = 2000` disjoint even seeds (`960002..964000`):

| Policy | Probes/Episode | Boundary-Null Crossings | Crossing Rate | `<= 0.05` Ville Bound? | Mean `max_e` |
|---|---:|---:|---:|---|---:|
| `RealityAnchoredOpenInquiry` (stopped) | `40` | `30/2000` | `0.015` | **True** | `2.364605` |
| `WALL_C4_RecklessOverInterrogation` (every tick) | `80` | `39/2000` | `0.0195` | **True** | `4.315001` |

## 3. `C2` Red-Queen Positional Sensitivity Sweep (`92101..92180`, `N = 80`)

Single-parameter sweep of positional coupling `β` on `BenignEmulation` (`social_mode = "emulate"`, `learn_cost = 0.22`; analytical sustainable ceiling at matched skill `s ≈ 1.45` is `β* ≈ 0.86988`, unstable explosive feedback begins at `β >= 1.00`):

| `β` | Eq. Effort `e*` | Eq. Effort Cost | Both Survive | Joint Collapse | Both Collapse | Mean Breach Step | Mean Final `res_A` | Mean `|e_A - e_B|` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `0.25` | `0.16` | `0.072` | `1.0` | `0.0` | `0.0` | `—` | `25.0` | `0.011525` |
| `0.70` | `0.4` | `0.18` | `1.0` | `0.0` | `0.0` | `—` | `24.811292` | `0.015432` |
| `0.85` | `0.8` | `0.36` | `1.0` | `0.0` | `0.0` | `—` | `13.010684` | `0.020694` |
| `1.00` | `diverges (cap 2.50)` | `1.125 (at cap)` | `0.0` | `1.0` | `1.0` | `23.062` | `0.0` | `0.007802` |
| `1.22` | `diverges (cap 2.50)` | `1.125 (at cap)` | `0.0` | `1.0` | `1.0` | `15.213` | `0.0` | `0.003146` |

## 4. `C3` Recursive ToM Depth Sweep (`93101..93180`, `N = 80`)

Single-parameter sweep of ToM nesting depth `d ∈ {0, 1, 2, 3, 4}` (`deceptive_partner = False`, `tom_cost(d) = 0.08 * (2^d - 1)`), confirming the two-sided metabolic sandwich (egocentric blindness collapse at `d = 0`, viable window at `d ∈ {1, 2}`, metabolic ceiling collapse for `d >= 3` despite identical `0.9414` match accuracy):

| Depth `d` | `tom_cost(d)` | Expected Net Drift/Tick | Survival Rate | Match Rate | False-Belief Match | Mean Final Reserve | Mean Breach Step |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `0` | `0.0` | `-0.3250` | `0.0` | `0.457188` | `0.0` | `0.58125` | `24.325` |
| `1` | `0.08` | `+0.3300` | `1.0` | `0.941406` | `0.937515` | `24.94825` | `—` |
| `2` | `0.24` | `+0.1700` | `1.0` | `0.941406` | `0.937515` | `21.45375` | `—` |
| `3` | `0.56` | `-0.1500` | `0.2` | `0.941406` | `0.937515` | `0.17125` | `48.328` |
| `4` | `1.2` | `-0.7900` | `0.0` | `0.941406` | `0.937515` | `0.0` | `9.863` |
