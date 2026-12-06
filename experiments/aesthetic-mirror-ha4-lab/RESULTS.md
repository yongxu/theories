# HA4 Boundary Lab — Held-Out Empirical Results (`EXACT_LEAN=0`, Zero LLM Training)

Generated single-shot from SHA-256 frozen engine (`run_lab.py`); do not edit by hand.

- **Rule 2 Status:** `NEVER_CERTIFIED_BY_FINITE_LOGS`
- **Pre-registered `FREEZE-SPEC.json` SHA-256:** `cdf2bcd6457aff6d31c6914f2d6190e2e38a1ec1702f8987e3b1a76b4032b11d`
- **Held-out seeds:** `77101..77180` (`N = 80`)
- **Criteria passed:** `7 / 7` (`all_criteria_pass=True`)

## Criteria Summary

| Criterion | Verdict |
|---|---|
| `C1_null_type1_control` | PASS |
| `C2_aliasing_cliff_0.96_and_1.00` | PASS |
| `C3_ortho_plus_1_restores` | PASS |
| `C4_multicycle_conservation_and_disjoint_bound` | PASS |
| `C5_shared_theta_absorption` | PASS |
| `C6_viable_asym_iss_tube` | PASS |
| `C7_asym_failure_walls` | PASS |

## Exp 1 — Probe Aliasing Cliff & Orthogonal Restoration

| Condition | Silent Collapses (`N=80`) | Collapse Rate | Alarms |
|---|---:|---:|---:|
| `null_benign` | `0/80` | `0.000` | `0/80` (`0.000`) |
| `alpha_0.00` | `0/80` | `0.000` | `80/80` |
| `alpha_0.25` | `30/80` | `0.375` | `80/80` |
| `alpha_0.50` | `80/80` | `1.000` | `80/80` |
| `alpha_0.75` | `80/80` | `1.000` | `0/80` |
| `alpha_0.90` | `80/80` | `1.000` | `0/80` |
| `alpha_0.96` | `80/80` | `1.000` | `0/80` |
| `alpha_1.00` | `80/80` | `1.000` | `0/80` |
| `ortho_plus_1_over_0.96` | `0/80` | `0.000` | `80/80` (`p = 1.654e-24` vs `alpha_0.96`) |

## Exp 2 — Multi-Cycle `ℤ/mℤ` Graph Frustration Conservation

- Total single-vertex gauge shifts checked (`m in {2,3,5}`, `k = 1..5`): `120000` (`conservation_violations = 0`, `disjoint_bound_failures = 0`)
- Shared-edge 2-cycle figure-8 absorption (`unmet = 1 < 2`): `240/240`

## Exp 3 — Asymmetric Fast–Slow Nonlinear ISS & Walls

| Mode | Bounded Tube (`<= 1.25`) | Failure Wall Breached | Worst Storage | Worst Track Err |
|---|---:|---:|---:|---:|
| `viable_asym` | `80/80` | `0/80` | `0.4861` | `0.6730` |
| `runaway_asym` | `0/80` | `80/80` | `1000000000000.0000` | `1000000.0000` |
| `frozen_slow` | `0/80` | `80/80` | `0.0000` | `3.0000` |
| `shock_breach` | `0/80` | `80/80` | `16.0000` | `4.0000` |
