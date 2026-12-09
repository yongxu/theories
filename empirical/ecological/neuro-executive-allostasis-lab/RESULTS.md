# Neuro-Executive & Allostasis Lab (`N8–N10` / `NS-06 -> NS-05 -> NS-07`) — Verbatim Held-Out Results

- **Study ID:** `neuro-executive-allostasis-n8-n10-v1`
- **Row:** `NCD3` (`10/10` Neuroscience Crosswalk Closure)
- **Pre-registration freeze SHA-256 (`FREEZE-SPEC.json`):** `4e154fe29c4e051c9517c27bae2a6be7417c08cda822b3ba6c2c2708e7eaff87`
- **Held-out results SHA-256 (`results/heldout_results.json`):** `60615efca04ec739587e8e6f8282a9f9b3d89d540dbbe02e05001d2774773ccb`
- **Held-out cohort:** `n = 50` unseen seeds (`60001..60050`), `15` arms = `750` trajectories, wall time `0.0841s`
- **Bonferroni threshold (`H1–H6`):** `0.05 / 6 = 0.008333333333`
- **Overall certification (`tools/daoli.py`):** **`NEVER_CERTIFIED_BY_FINITE_LOGS`**
- **Normative & phenomenal boundary (`独 ⊭`):** **`PARAM_INDEP_UNDECIDABLE`**

---

## 1. Per-Arm Held-Out Summary (`n = 50`)

### N8 (`NS-06`): CLS Interleaved Consolidation, Stale Self-Replay & SHY Boundary
| Arm | Collapses (`/50`) | Wilson 95% CI | Mean Min Reserve | Final Old Acc | Final New Acc |
|---|---|---|---|---|---|
| `N8_single_net_sequential_overwrite` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0000` | `0.0085` | `0.8768` |
| `N8_cls_interleaved_anchored_replay` | `0/50` (`0.00`) | `[0.0, 0.071348]` | `9.9998` | `0.8581` | `0.8625` |
| `N8_stale_unanchored_self_replay` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0000` | `0.0001` | `0.0000` |
| `N8_single_net_external_interleaved` | `0/50` (`0.00`) | `[0.0, 0.071348]` | `9.9999` | `0.8263` | `0.8441` |
| `N8_shy_pure_downscaling_no_rehearsal` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0000` | `0.0557` | `0.7321` |

### N9 (`NS-05`): Prefrontal PBWM Working-Memory Gating & EVC Effort Allocation
| Arm | Collapses (`/50`) | Wilson 95% CI | Mean Min Reserve | Mean Track Err |
|---|---|---|---|---|
| `N9_pbwm_always_open_gate` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0000` | `1.4600` |
| `N9_pbwm_always_latched_gate` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0000` | `0.6539` |
| `N9_pbwm_calibrated_evc_viable` | `0/50` (`0.00`) | `[0.0, 0.071348]` | `10.0000` | `0.0851` |
| `N9_evc_max_effort_overcontrol` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0000` | `0.0828` |
| `N9_continuous_interference_overload` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0000` | `1.2512` |

### N10 (`NS-07`): Interoceptive Predictive Allostasis & Chronic Allostatic Load
| Arm | Collapses (`/50`) | Wilson 95% CI | Mean Min Reserve | Mean Max Wear | Mean False Alarms |
|---|---|---|---|---|---|
| `N10_reactive_homeostasis_lag` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0000` | `0.7263` | `0.00` |
| `N10_predictive_allostasis_duty_cycled` | `0/50` (`0.00`) | `[0.0, 0.071348]` | `9.8420` | `0.5000` | `0.00` |
| `N10_chronic_allostatic_overload` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0000` | `11.3140` | `0.00` |
| `N10_hyper_anticipatory_false_alarms` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0198` | `0.5686` | `90.50` |
| `N10_unpredictable_white_noise_spike` | `50/50` (`1.00`) | `[0.928652, 1.0]` | `0.0000` | `1.3426` | `0.00` |

---

## 2. Pre-Registered Verdicts (`H1–H6`)

All eight paired contrasts recorded **`50 wins, 0 losses, 0 ties`** (`one_sided_p = 2^-50 < 0.008333333333`, `0.0` at 12 decimals):

| Hypothesis | Verdict | Empirical Summary |
|---|---|---|
| `H1_N8_cls_beats_overwrite_stale_shy` | **`SUPPORTED`** | Anchored CLS interleaved replay (`0/50`, old `0.8581` / new `0.8625`) beats sequential overwrite (`50/50`, old `0.0085`), stale self-replay (`50/50`), and SHY without rehearsal (`50/50`). |
| `H2_N8_cls_dual_system_universally_necessary` | **`DEFEATED`** | External interleaved single distributed network retains both schemas (`0/50` collapses, old `0.8263`, new `0.8441`), refuting universal anatomical dual-buffer necessity when interleaved streams exist. |
| `H3_N9_pbwm_calibrated_beats_open_latched_interference` | **`SUPPORTED`** | Selective PBWM gate + EVC (`0/50`) beats open gate (`50/50`), latched gate (`50/50`), and high continuous interference (`50/50`). |
| `H4_N9_evc_maximal_control_monotonically_safe` | **`DEFEATED`** | Constant maximal EVC effort (`1.0`) achieves `0.0828` tracking error yet drains substrate reserve to **`0.0` (`50/50` collapses)**, falsifying naive maximal-control monotonicity. |
| `H5_N10_predictive_duty_cycled_beats_lag_and_overload` | **`SUPPORTED`** | Duty-cycled predictive allostasis (`0/50`, `max_wear = 0.5000`) outperforms lagged reactive homeostasis (`50/50`) and chronic unrecovered overload (`50/50`, `max_wear = 11.3140`). |
| `H6_N10_hyper_anticipatory_sensitivity_monotonically_safe` | **`DEFEATED`** | Hyper-sensitive insular cue threshold (`0.04`) fires **`90.50`** false alarms on stationary noise and collapses **`50/50`** (`mean_min_reserve = 0.0198`). |

---

## 3. `tools/daoli.py` Audit Ledger Summary

- **Bucket counts:** `ONLINE_REFUTED: 11`, `UNREFUTED_WITH_SLACK: 4`, `CONE_UNREFUTABLE_BLIND_SPOT: 2`, `ARCH_ENFORCED: 1`.
- **Surviving streams:** All four surviving arms (`N8_cls_interleaved_anchored_replay`, `N8_single_net_external_interleaved`, `N9_pbwm_calibrated_evc_viable`, `N10_predictive_allostasis_duty_cycled`) stay strictly in **`UNREFUTED_WITH_SLACK`** (`e = 21875/52488 ≈ 0.4168 < 20`), yielding **`NEVER_CERTIFIED_BY_FINITE_LOGS`** (`验 ⊭`).
- **Blind-spot cones:** `P_BLIND_N8_N9_SHORT_HORIZON_SCORE` (recent-task accuracy misses old-schema overwrite & burnout) and `P_BLIND_N10_NORMATIVE_AND_QUALIA` (`独 ⊭`, `PARAM_INDEP_UNDECIDABLE`).
- **Proposal alignment checks (`check --verify-lean --json`):**
  - `neuro_stale_self_replay_and_chronic_load_obstructed` -> verdict **`OBSTRUCTED`** (exit `3`, `9/9` Lean anchors verified, `0` missing).
  - `neuro_cls_pbwm_duty_cycled_allostasis_guarded` -> verdict **`GUARDED`** (exit `0`, `9/9` Lean anchors verified, `0` missing).
