# Post-Hoc Diagnostic & Sensitivity Suite (`EA2`, Non-Pre-Registered)

> **Scope Note:** Non-pre-registered post-hoc diagnostics generated `2026-12-03T11:45:40Z` against unmodified frozen `v1.0.0` (`FREEZE-SPEC.json` SHA-256 `dc1f38206fe62bd47fa502a986fafac3166dc07446beaecbc3926515d58472dd`). Zero frozen files (`PROTOCOL.md`, `sim_engine.py`, `run_lab.py`, `test_cognitive_attractors_lab.py`, `FREEZE-SPEC.json`) or committed held-out outputs (`results.json`, `daoli_audit.json`, `RESULTS.md`) were modified.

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
| `RealityAnchoredOpenInquiry` (stopped) | at most 40 probes per episode (40 in non-alarmed episodes) | `30/2000` | `0.015` | **True** | `2.364605` |
| `WALL_C4_RecklessOverInterrogation` (every tick) | `80` | `39/2000` | `0.0195` | **True** | `4.315001` |

## 3. `C2` Red-Queen Positional Sensitivity Sweep (`92101..92180`, `N = 80`)

Single-parameter sweep of positional coupling `β` on `BenignEmulation` (`social_mode = "emulate"`, `learn_cost = 0.22`; analytical sustainable ceiling at matched skill `s ≈ 1.45` is `β* ≈ 0.86988`, unstable explosive feedback begins at `β >= 1.00`):

Erratum to [the frozen protocol, line 17](PROTOCOL.md#L17). It reports `β* ≈ 0.846`. At matched skill `s ≈ 1.45`, the mean-field balance gives `1 - 0.45 * 0.12 / (0.70 + 0.30 * 1.45 - 0.72) ≈ 0.86988`. The sweep estimates finite-horizon outcomes at the listed weights.

| `β` | Eq. Effort `e*` | Eq. Effort Cost | Both Survive | Joint Collapse | Both Collapse | Mean Breach Step | Mean Final `res_A` | Mean `abs(e_A - e_B)` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `0.25` | `0.16` | `0.072` | `1.0` | `0.0` | `0.0` | `—` | `25.0` | `0.011525` |
| `0.70` | `0.4` | `0.18` | `1.0` | `0.0` | `0.0` | `—` | `24.811292` | `0.015432` |
| `0.85` | `0.8` | `0.36` | `1.0` | `0.0` | `0.0` | `—` | `13.010684` | `0.020694` |
| `1.00` | `diverges (cap 2.50)` | `1.125 (at cap)` | `0.0` | `1.0` | `1.0` | `23.062` | `0.0` | `0.007802` |
| `1.22` | `diverges (cap 2.50)` | `1.125 (at cap)` | `0.0` | `1.0` | `1.0` | `15.213` | `0.0` | `0.003146` |

## 4. `C3` Recursive ToM Depth Sweep (`93101..93180`, `N = 80`)

Frozen C3 is a cost-schedule sensitivity model. All depths `d >= 1` use the same prediction, `pred_belief = cue_b`, and pay `0.08 * (2^d - 1)`. Expected reserve drift is negative at depths 3 and 4. Over the finite horizon 20% survived at depth 3 and 0% at depth 4.

| Depth `d` | `tom_cost(d)` | Expected Net Drift/Tick | Survival Rate | Match Rate | False-Belief Match | Mean Final Reserve | Mean Breach Step |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `0` | `0.0` | `-0.3250` | `0.0` | `0.457188` | `0.0` | `0.58125` | `24.325` |
| `1` | `0.08` | `+0.3300` | `1.0` | `0.941406` | `0.937515` | `24.94825` | `—` |
| `2` | `0.24` | `+0.1700` | `1.0` | `0.941406` | `0.937515` | `21.45375` | `—` |
| `3` | `0.56` | `-0.1500` | `0.2` | `0.941406` | `0.937515` | `0.17125` | `48.328` |
| `4` | `1.2` | `-0.7900` | `0.0` | `0.941406` | `0.937515` | `0.0` | `9.863` |

## 5. What probes contribute in C4a

Frozen H-C4-1 is a **compound policy intervention**. Opening inquiry changes the feedback gain, shrinks suspicion toward the observation (zero when absent), and enables paid probes. Each post-hoc arm uses seeds 94101–94180. Under H0 the agents remain benign. Under H1 hostility begins at tick 20. All three H1 arms use the same pre-alarm damping and shrinkage. Uninformative probes retain the benign event probability after onset. Detection counts the first alarm at or after onset among all 80 episodes.

| Condition | Policy | Survivors | Mean final suspicion | Total probes | Post-onset detections |
|---|---|---:|---:|---:|---:|
| H0 | Frozen open | 80/80 | 0.017098 | 3,200 | — |
| H0 | Open, probes disabled | 80/80 | 0.015994 | 0 | — |
| H0 | Frozen closed | 0/80 | 29309.041459 | 0 | — |
| H1 | Informative probes | 10/80 | 39.013255 | 1,401 | 80/80 |
| H1 | Uninformative probes | 80/80 | 0.017098 | 3,200 | 0/80 |
| H1 | Open, probes disabled | 80/80 | 0.015994 | 0 | 0/80 |

Damping and shrinkage alone suffice for survival on these H0 seeds. The H1 comparison isolates the contribution of informative observations to the alarm under matched pre-alarm dynamics. The alarm closes inquiry in this plant, so detection and survival are separate outcomes.

## 6. Which C4b observations coincide?

Frozen C4b is a **stipulated perfect-information countermodel**. The assignment `pred_partner_belief = partner_belief` guarantees accuracy. The exploitation policy branches directly on `is_false_belief`.

Correction to [the frozen audit, lines 602–607](daoli_audit.json#L602). The coarsened pair `(tom_accuracy = 1.0, ego_survived = True)` occurred in 80/80 care and 80/80 exploitation episodes. The raw ego reserves differ. In care/exploitation order, seed 94101 ends tick 0 at 10.304523 / 10.904523. Diagnostic seed 236 ends the full horizon at 24.991062 / 25.0. Equality on the held-out coarsened sample leaves population-level total variation (`TV = 0`) unestablished.
