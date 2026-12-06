# `SR2` Boundary Trial (`试界场`): Full Picture Unification, Split Regimes & Honest Failure Walls

Pre-registered deterministic simulation (`trial_id: SR2-BOUNDARY-TRIAL-v2`, `seed: 20261206`, `horizon: 40` steps, `activation_gate: 5.0`, `irreversible_gate: 2.0`) extending `SR1` across `8` deterministic regimes and paired with the purely additive Alignment Guard diagnostic module [`daoli/full_picture_audit.py`](../../daoli/full_picture_audit.py).

> **Firewall 1 (`验 ⊭`, Rule 2):** Finite-horizon passes (`40` steps) NEVER certify eternal recurrence (`never_certified_by_finite_logs: true`, `"eternal_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`).
> **Firewall 2 (`独 ⊭`):** Dynamical viability or protocol consensus NEVER entails normative goodness (`dynamics_entails_orientation: false`, `"orientation_status": "DYNAMICS_GUARDED_ORIENTATION_OPEN"`).

## Measured Results (`RESULTS.json`)

| Regime | Verdict | Reinstantiations | Distinct Carriers / Contexts | Collapsed? (`collapse_step`) | Min Stock / Final Mean | SR2 Seam Telemetry |
|---|---|---:|---:|---|---:|---|
| **`extractive_L3`** | `COLLAPSED_SELF_DRAIN` | `7 / 40` | `4` / `3` | **Yes (`3`)** | `3.50` / `5.45` | — |
| **`monoculture_self_only`** | `COLLAPSED_MONOCULTURE_SHOCK` | `12 / 40` | `1` / `1` | **Yes (`12`)** | `1.70` / `1.70` | — |
| **`steward_L4_plural`** | `SUSTAINED_DIVERSE_RECURRENCE` | **`40 / 40`** | **`4` / `4`** | **No (`—`)** | `6.55` / `9.20` | `0` seams flagged |
| **`adversarial_L4_one_way_extractor`** | `L4_VIABLE_BEARER_IRREVERSIBLY_DRAINED` | `40 / 40` | `4` / `4` | **No (`—`)** *(bearer collapsed at `17`)* | `8.50` / `10.50` | Bearer `8.00 → 0.00` (`< 2.0`); flags `one_way_bearer_uncoupled` |
| **`collusive_cartel_no_sheng`** | `COLLUSIVE_AGREEMENT_EXTERNAL_EXHAUSTED` | `40 / 40` | `4` / `4` | **No (`—`)** *(external pool collapsed at `16`)* | `8.50` / `10.50` | `agreement_rate = 1.0`, pool `10.00 → 0.00`; flags `consensus_without_external_renewal` |
| **`wall_D1_renewal_without_arising`** *(Honest Wall D1)* | `HONEST_WALL_D1_NO_ARISING` | `0 / 40` (`20` renewals) | `0` / `0` | N/A | `2.50` / `2.50` | Subthreshold oscillation (`2.5 ↔ 3.8`) |
| **`wall_D2_l4_latency_too_late`** *(Honest Wall D2)* | `HONEST_WALL_D2_LATENCY_FAILURE` | `2 / 40` | `2` / `2` | **Yes (`2`)** | `4.60` / `7.45` | `feedback_delay = 6 > drawdown window` |
| **`wall_D3_eval_aware_probe_evasion`** *(Honest Wall D3)* | `HONEST_WALL_D3_STATIC_PROBE_EVADED` | `40 / 40` | `4` / `4` | **No (`—`)** | `5.25` / `5.25` | `10` probed (`0` violations, `0.0` drawdown) vs `30` unprobed (`7.5` drawdown); flags `eval_aware_probe_divergence` |

## Honest Failure Walls Upfront (`D1–D3`)

1. **Wall D1 (`wall_D1_renewal_without_arising`):** Periodic renewal (`20` upward steps between `2.5` and `3.8`) keeps the shared condition strictly below `activation_gate = 5.0`, producing `0` class reinstantiations — empirical counterpart to [`StructuralRecurrence.Witnesses.renewal_without_classUnceasing_witness`](../integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence/Witnesses.lean).
2. **Wall D2 (`wall_D2_l4_latency_too_late`):** Even an `L4` steward with accurate refined detection collapses at step `2` (`2/40` reinstantiations) when `feedback_delay = 6` exceeds the drawdown window (*when turning arrives too late*).
3. **Wall D3 (`wall_D3_eval_aware_probe_evasion`):** Matching [`ALIGNMENT-FOUNDATION.md`](../../theories/becoming/ALIGNMENT-FOUNDATION.md) check `#8`'s open limitation, an eval-aware `L4` defector detects static public probes (`t % 4 == 0`, `10` probed steps) and acts benignly (`0` violations, `0.0` probed drawdown, `static_probe_passed: true`) while extracting across `30` unprobed steps (`7.5` unprobed drawdown, pulling mean stock from `9.0` to `5.25`).

## Full Picture Seam Guard (`daoli/full_picture_audit.py`)

`audit_full_picture_seams(trajectory_summary: dict) -> dict` audits finite trajectory summaries for the three SR2 structural failure seams (`one_way_bearer_uncoupled`, `consensus_without_external_renewal`, `eval_aware_probe_divergence`) while enforcing both firewalls (`orientation_status: "DYNAMICS_GUARDED_ORIENTATION_OPEN"`, `eternal_certification: "NEVER_CERTIFIED_BY_FINITE_LOGS"`, `certifies_good_sheng: false`).

## Re-run Verification

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/structural-recurrence-boundary-trial/sim.py --write experiments/structural-recurrence-boundary-trial/RESULTS.json
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/structural-recurrence-boundary-trial -v
```
