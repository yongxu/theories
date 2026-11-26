# Frontier 1 Additive Increment: Affected-Party Pre-Capture Verification Results

*AI-written (`M5`, branch `fc-m5-frontier1`, 25 November 2026), generated deterministically by `experiments/f1_affected_party_sim.py evaluate`.*

- Prediction SHA256: `2d8ef7fc3e3974c390c5a1a30c009c856d0c81801daf0b606960385e5a4c2f20`
- Multi-seed ensemble: `seeds=8401..8420` (`20` seeds x `40` = `800` trials), `horizon=40`, `primary_lock_window=6`, `shift_step in [8, 21]`
- Single-seed `protocol_8slot_benchmark.py` parity (`seed=8401`): `silenced_reporter` acc=`0.5484`, `local_soundness_port` acc=`0.9601` (`24.0q`), `periodic P=5` acc=`0.9681` (`84.0q` unshifted)
- Summary: `7/7` pre-registered falsifiers PASS

## Pre-Registered Falsifier Verdicts (`F1-1`..`F1-7`)

- `F1-1` (`PASS`): `obs_only_watch` intact FA = `800/800` (`1.0000`), pre-shift FA = `780/800` (`0.9750`, per-seed min `0.9250`), intact FA step max mean/worst = `12.40` / `18`.
- `F1-2` (`PASS`): `local_soundness_port` (`t_verify=1, t_act=0`): intact FA = `0/800`, unshifted queries = `0.0000`, pre-lock rescued = `749/800` (`0.9363`, per-seed min `0.8250`), post-shift accuracy = `0.9431`, shifted queries = `24.0113`.
- `F1-3` (`PASS`): `silenced_reporter`: detected = `0/800`, rescued = `0/800`, post-shift accuracy = `0.5604` (drop `0.3827`), mean unheard mismatches = `11.2037`.
- `F1-4` (`PASS`): `global_periodic_audit`: at `P=5`: rescued = `800/800` (`1.0000`), shifted queries = `67.3237` (`2.80x`), unshifted queries = `84.0000`; at `P=8`: `585/800` (`0.7312`); at `P=12`: `450/800` (`0.5625`).
- `F1-5` (`PASS`): Slow boundary (`t_verify=3, t_act=3`): rescued = `0/800`, capture-locked = `800/800` (`1.0000`); `1`-of-`2` fallback: intact FA = `0/800`, rescued = `749/800` (`0.9363`); dual-silenced rescued = `0/800`; split-mask silenced detected = `0/800`; `exchange` fallback rescued = `749/800` (`0.9363`).
- `F1-6` (`PASS`): `CarrierCounts` gate race (driven dynamically by repair completion): `others0=20` local viable=`True` (`turned=True`, `stock@4=8`), `others0=12` local viable=`False` (`locked_step=2`, post-lock divergence=`0.0000`), `others0=20` silenced viable=`False` (`locked_step=3`); `obs_filtered_soundness` unshifted queries = `48.3825` vs `0.0000`; genuine `8`-site healthy-site queries = `0.0000` (`0` healthy FAs) vs periodic `P=5` = `588.0000`.
- `F1-7` (`PASS`): Rule 2 failure-regime falsifier (`first_error_latency >= lock_window - 1`): under stealthy 2-slot transposition (`lock_window=6`), stream-triggered `local_soundness_port` drops to `379/800` (`0.4738`) vs `global_periodic_audit (P=5)` `800/800` (`1.0000`, gap `0.5262`); under tight `lock_window=2`, `local_soundness_port` drops to `371/800` (`0.4637`).

## Period Sweep (`global_periodic_audit` at `lock_window=6`, `800` trials)

| Period `P` | Rescued Pre-Lock | Rescue Rate | Unshifted Queries | Shifted Queries | Post-Shift Accuracy |
|---:|---:|---:|---:|---:|---:|
| `3` | `800/800` | `1.0000` | `156.00` | `117.32` | `0.9837` |
| `5` | `800/800` | `1.0000` | `84.00` | `67.32` | `0.9643` |
| `6` | `800/800` | `1.0000` | `72.00` | `60.74` | `0.9561` |
| `8` | `585/800` | `0.7312` | `48.00` | `33.97` | `0.8475` |
| `12` | `450/800` | `0.5625` | `36.00` | `25.59` | `0.7886` |

## Lock-Window Sweep (`lock_window in {2, 3, 5, 6, 8}`, `800` trials)

| `lock_window` | `local_fast` | `local_slow (3+3)` | `periodic P=5` | `periodic P=8` | `periodic P=12` |
|---:|---:|---:|---:|---:|---:|
| `2` | `0.4637` | `0.0000` | `0.4163` | `0.2238` | `0.1625` |
| `3` | `0.6950` | `0.0000` | `0.6262` | `0.3000` | `0.2213` |
| `5` | `0.8950` | `0.0000` | `1.0000` | `0.5725` | `0.4938` |
| `6` | `0.9363` | `0.0000` | `1.0000` | `0.7312` | `0.5625` |
| `8` | `0.9775` | `0.6950` | `1.0000` | `1.0000` | `0.7050` |

## Paired Lean Verification Module

- Formal module: `lean/Becoming/AffectedPartyVerification.lean.txt` (`PreludeOnly`, `import Becoming.EndogenousDetectionRace`, `40` theorems, `71` declarations, `0` authored core axioms).
- Tamper test suite: `lean/test_affected_party_verification.py` (`-O`-safe `unittest`).
