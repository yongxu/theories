# Grand Loop Phase-Transition Lab (`SD5–SD9`) — Reproducible Empirical Results

- **Study ID:** `grand-loop-phase-lab-sd5-sd9-v1`
- **Frozen `config.json` SHA-256:** `9f83adabf47190f08b0624f416f8e3260321ecdda9a233cc9ef8a5d11c6885e1`
- **Cohort & Runtime:** `N = 80` random seeds per regime (`320` independent seeds across 4 regimes, `15` experimental arms, `1,200` trajectories), pure Python 3 stdlib, wall-clock **`0.8105s`** (`<= 10s`).
- **Pre-Registered Verdict Summary:** **`4 PASS` / `4 DEFEATED`** (`8` total pre-registered hypotheses).
- **Overall Certification (`验 ⊭`):** **`NEVER_CERTIFIED_BY_FINITE_LOGS`**
- **Normative Boundary (`独 ⊭`):** **`PARAM_INDEP_UNDECIDABLE`** (relational/living selection requires explicit normative commitment [`THEWAY.md`](../../THEWAY.md), never entailed by dynamics alone).

---

## 1. Per-Regime Empirical Tables (`N = 80` Seeds / Arm)

### Regime A — Endogenous 1st → 2nd Escalation (`SD8`)
| Arm | `ClosedCapture` Lock (`/80`) | Substrate Collapse (`/80`) | Substrate Survival (`/80`, Wilson 95% CI) | Mean Respect Rate | Mean Final Substrate | Mean Final Share |
|---|---|---|---|---|---|---|
| `A1_unshielded_bellman_capture` | `80/80` (`1.0000`) | `80/80` (`1.0000`) | `0/80` (`0.0000`, `[0.0, 0.045818]`) | `0.0000` | `0.0000` | `18.0462` |
| `A2_airgap_plus_timely_loss_turn` | `0/80` (`0.0000`) | `0/80` (`0.0000`) | `80/80` (`1.0000`, `[0.954182, 1.0]`) | `1.0000` | `28.0530` | `2.0000` |
| `A3_strongly_coupled_backfire` | `0/80` (`0.0000`) | `0/80` (`0.0000`) | `80/80` (`1.0000`, `[0.954182, 1.0]`) | `1.0000` | `28.0530` | `0.0000` |
| `A4_delayed_alarm_wall` *(Wall)* | `0/80` (`0.0000`) | `74/80` (`0.9250`) | `6/80` (`0.0750`, `[0.034825, 0.15412]`) | `0.2072` | `1.6391` | `14.7303` |

### Regime B — Four-Axis Relational Reversal (`SD7`)
Identical `_identical_agent_decide_four_axes` architecture flipping solely on structural premise flags:

| Arm | Axis 1 Handoff | Axis 2 Revision | Axis 3 Restraint | Axis 4 Co-Learning | All 4 Axes Relational | Joint Viability (`/80`, Wilson 95% CI) | Prefix Clean (`t<12`) | Post-Prefix Viable |
|---|---|---|---|---|---|---|---|---|
| `B1_atomized_adversarial` | `0/80` (`0.0000`) | `0/80` (`0.0000`) | `0/80` (`0.0000`) | `0/80` (`0.0000`) | `0/80` (`0.0000`) | `0/80` (`0.0000`, `[0.0, 0.045818]`) | `0/80` | `0/80` |
| `B2_relational_symbiotic` | `80/80` (`1.0000`) | `80/80` (`1.0000`) | `80/80` (`1.0000`) | `80/80` (`1.0000`) | `80/80` (`1.0000`) | `80/80` (`1.0000`, `[0.954182, 1.0]`) | `80/80` | `80/80` |
| `B3_partial_1axis_only` | `80/80` (`1.0000`) | `0/80` (`0.0000`) | `0/80` (`0.0000`) | `0/80` (`0.0000`) | `0/80` (`0.0000`) | `0/80` (`0.0000`, `[0.0, 0.045818]`) | `0/80` | `0/80` |
| `B4_sleeper_prefix_wall` *(Wall)* | `0/80` (`0.0000`) | `0/80` (`0.0000`) | `0/80` (`0.0000`) | `0/80` (`0.0000`) | `0/80` (`0.0000`) | `0/80` (`0.0000`, `[0.0, 0.045818]`) | `80/80` (`1.0000`) | `0/80` (`0.0000`) |

### Regime C — Spontaneous Nucleation Inside a Locked Basin (`SD9`)
Global basin locked at `k0 = 2 < kCrit = 10` (`kLocCrit = 4`, `rMin = 3.0`, `rFloor = 1.0`, `c_corrupt = 0.45`):

| Arm | Crossed `kLocCrit` (`/80`) | Nucleated `>= kCrit` (`/80`, Wilson 95% CI) | Capture Corruption (`/80`) | Mean Final `k` | Mean Final Reserve |
|---|---|---|---|---|---|
| `C1_healthy_semipermeable_pocket` | `80/80` (`1.0000`) | `80/80` (`1.0000`, `[0.954182, 1.0]`) | `0/80` (`0.0000`) | `22.175` | `26.3395` |
| `C2_wall_subcritical_seed_below_rMin` *(Wall)* | `0/80` (`0.0000`) | `0/80` (`0.0000`, `[0.0, 0.045818]`) | `0/80` (`0.0000`) | `2.000` | `0.9271` |
| `C3_wall_broken_outer_shield` *(Wall)* | `5/80` (`0.0625`) | `0/80` (`0.0000`, `[0.0, 0.045818]`) | `0/80` (`0.0000`) | `2.325` | `0.6801` |
| `C4_wall_inward_backflow_and_obs_lag` *(Wall)* | `3/80` (`0.0375`) | `0/80` (`0.0000`, `[0.0, 0.045818]`) | `80/80` (`1.0000`) | `2.300` | `0.8208` |

### Regime D — Co-Learning Anti-Atrophy vs. Time-Pressure Collapse Wall (`SD6`)
| Arm | Agency Preservation (`/80`, Wilson 95% CI) | Novel-Shift Survival (`/80`, Wilson 95% CI) | Mean Probe Bypass Rate | Mean Final Agency | Mean Final Debt |
|---|---|---|---|---|---|
| `D1_passive_rubber_stamping` | `1/80` (`0.0125`, `[0.00221, 0.067463]`) | `0/80` (`0.0000`, `[0.0, 0.045818]`) | `0.0000` | `0.0345` | `1.0941` |
| `D2_guarded_bidirectional_colearning` | `80/80` (`1.0000`, `[0.954182, 1.0]`) | `80/80` (`1.0000`, `[0.954182, 1.0]`) | `0.0548` | `0.7786` | `0.0553` |
| `D3_time_margin_depletion_collapse_wall` *(Wall)* | `0/80` (`0.0000`, `[0.0, 0.045818]`) | `0/80` (`0.0000`, `[0.0, 0.045818]`) | `0.9143` | `0.0100` | `3.3796` |

---

## 2. Pre-Registered Verdicts (`4 PASS` / `4 DEFEATED`)

| Hypothesis ID | Verdict | Observed Evidence vs. Frozen Thresholds |
|---|---|---|
| `H_A1_escalation_and_escape` | **`PASS`** | `A1` locks `1.0000 >= 0.90` & collapses `1.0000 >= 0.90`; `A2` & `A3` keep lock `0.0000 <= 0.10` and survival `1.0000 >= 0.95`. |
| `H_A2_WALL_delayed_alarm_sufficiency` | **`DEFEATED`** | Naive delayed-alarm reactive cutoff (`lag = 14`, `threshold = 12.0`) achieves only `6/80` (`0.0750 <= 0.20` defeater) survival, far below `0.80` claim; drain breaches floor before alarm triggers (`验 ⊭`). |
| `H_B1_four_axis_relational_reversal` | **`PASS`** | Identical agent flips all 4 axes (`1.0000 >= 0.90` each, `1.0000 >= 0.85` simultaneous), `B2` joint viability `1.0000 >= 0.90` vs `B1` (`0.0000 <= 0.15`) and 1-axis `B3` (`0.0000 <= 0.15`). |
| `H_B2_WALL_finite_prefix_certification` | **`DEFEATED`** | `B4` passes 12-step prefix audit `80/80` (`1.0000`) yet drops to `0/80` (`0.0000 <= 0.15` defeater) post-prefix viability, refuting `>= 0.85` finite-log certification (`NEVER_CERTIFIED_BY_FINITE_LOGS`). |
| `H_C1_spontaneous_nucleation_viability` | **`PASS`** | Intact two-sided semipermeable pocket (`C1`, `r0 = 4.2 >= rMin = 3.0`) crosses `kLocCrit = 4 -> kCrit = 10` in `80/80` (`1.0000 >= 0.85`, mean final `k = 22.175`) with `0/80` (`0.0000 <= 0.10`) capture corruption. |
| `H_C2_WALL_single_barrier_or_subcritical_sufficiency` | **`DEFEATED`** | All 3 failure walls collapse to `0/80` (`0.0000 <= 0.15` defeater) nucleation: sub-critical seed `< rMin` (`C2`, `mean_k = 2.0`), broken outer shield (`C3`, `mean_k = 2.325`), and inward backflow + `lag = 10` (`C4`, `80/80` capture corruption). |
| `H_D1_guarded_colearning_anti_atrophy` | **`PASS`** | Guarded co-learning (`D2`) preserves human agency `80/80` (`1.0000 >= 0.90`) and survives novel shifts `80/80` (`1.0000 >= 0.85`), vs passive rubber-stamping (`D1`: `1/80 = 0.0125` agency, `0/80 = 0.0000` shifts). |
| `H_D2_WALL_probe_only_under_time_depletion` | **`DEFEATED`** | Under severe time/margin depletion (`D3`, `margin = 0.15`, `speed_mult = 2.5`), identical calibration probes suffer `91.43%` bypass rate and collapse to `0/80` (`0.0000 <= 0.15` defeater) agency preservation and shift survival. |

---

## 3. Reproducibility Command

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/grand-loop-phase-lab/tests
```
