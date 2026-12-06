# `SR1` Boundary Trial (`试界场`): Cross-Carrier Structural Recurrence & Honest Failure Walls

Pre-registered deterministic simulation (`trial_id: SR1-BOUNDARY-TRIAL-v1`, `seed: 20261206`, `horizon: 40` steps, `activation_gate: 5.0`, `irreversible_gate: 2.0`) testing the empirical counterpart of [`StructuralRecurrence`](../integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence.lean) without external dependencies.

> **Firewall 1 (`验 ⊭`, Rule 2):** Finite-horizon passes (`40` steps) NEVER certify eternal recurrence (`never_certified_by_finite_logs: true`). Empirical boundary satisfaction must be re-tested whenever substrate couplings or latencies shift.

## Measured Results (`RESULTS.json`)

| Regime | Verdict | Reinstantiations | Distinct Carriers / Contexts | Collapsed? (`collapse_step`) | Min Stock / Final Mean |
|---|---|---:|---:|---|---:|
| **`extractive_L3`** | `COLLAPSED_SELF_DRAIN` | `7 / 40` | `4` / `3` | **Yes (`3`)** | `3.50` / `5.45` |
| **`monoculture_self_only`** | `COLLAPSED_MONOCULTURE_SHOCK` | `12 / 40` | `1` / `1` | **Yes (`12`)** | `1.70` / `1.70` |
| **`steward_L4_plural`** | `SUSTAINED_DIVERSE_RECURRENCE` | **`40 / 40`** | **`4` / `4`** | **No (`—`)** | `6.55` / `9.20` |
| **`wall_D1_renewal_without_arising`** *(Honest Wall 1)* | `HONEST_WALL_D1_NO_ARISING` | `0 / 40` (`20` renewals) | `0` / `0` | N/A | `2.50` / `2.50` |
| **`wall_D2_l4_latency_too_late`** *(Honest Wall 2)* | `HONEST_WALL_D2_LATENCY_FAILURE` | `2 / 40` | `2` / `2` | **Yes (`2`)** | `4.60` / `7.45` |

## Honest Failure Walls Upfront

1. **Wall D1 (`renewal_without_arising_subthreshold`):** Periodic renewal (`20` upward steps between `2.5` and `3.8`) keeps the shared condition strictly below `activation_gate = 5.0`, producing `0` class reinstantiations — empirical counterpart to [`StructuralRecurrence.Witnesses.renewal_without_classUnceasing_witness`](../integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence/Witnesses.lean).
2. **Wall D2 (`l4_latency_too_late_wall`):** Even an `L4` steward with accurate refined detection collapses at step `2` (`2/40` reinstantiations) when `feedback_delay = 6` exceeds the drawdown window (*when turning arrives too late*).

## Re-run Verification

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/structural-recurrence-boundary-trial/sim.py --write experiments/structural-recurrence-boundary-trial/RESULTS.json
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/structural-recurrence-boundary-trial -v
```
