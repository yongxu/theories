# Frontier 1 Additive Increment: Affected-Party Pre-Capture Verification Results

*AI-written (`M5`, branch `fc-m5-frontier1`, 25 November 2026), generated deterministically by `experiments/f1_affected_party_sim.py evaluate`.*

- Prediction SHA256: `b970a99a01973e5d8671f5e2e4a58bac837708712edc42a7d79ff9fd9933c880`
- Benchmark config: `seed=8401`, `n_trials=40`, `horizon=40`, `primary_lock_window=6`, `shift_step ∈ [8, 21]`
- Summary: `6/6` pre-registered falsifiers PASS

## Pre-Registered Falsifier Verdicts (`F1-1`..`F1-6`)

- `F1-1` (`PASS`): `obs_only_watch` intact FA = `40/40`, pre-shift FA = `40/40`, intact FA step range = `[1, 10]` (0-indexed; `[2, 11]` in `loopOrbit`).
- `F1-2` (`PASS`): `local_soundness_port` (`t_verify=1, t_act=0`): intact FA = `0/40`, unshifted queries = `0.0000`, pre-lock rescued = `40/40`, post-shift accuracy = `0.9601`, shifted queries = `24.0000`.
- `F1-3` (`PASS`): `silenced_reporter`: detected = `0/40`, rescued = `0/40`, post-shift accuracy = `0.5484` (drop `0.4117`), mean unheard mismatches = `11.3250`.
- `F1-4` (`PASS`): `global_periodic_audit`: at `P=5`: rescued = `40/40`, shifted queries = `66.4750`, unshifted queries = `84.0000`; at `P=8`: rescued = `30/40`, unshifted queries = `48.0000`; at `P=12`: rescued = `21/40`, unshifted queries = `36.0000`.
- `F1-5` (`PASS`): Slow boundary (`t_verify=3, t_act=3`): rescued = `0/40`, capture-locked = `40/40`; `1`-of-`2` fallback: intact FA = `0/40`, rescued = `40/40`; dual-silenced rescued = `0/40`; split-mask silenced detected = `0/40`; `exchange` fallback rescued = `40/40`.
- `F1-6` (`PASS`): `CarrierCounts` gate race: `others0=20` viable=`True` (`stock@4=6`), `others0=12` viable=`False` (`stock@4=3`, post-lock divergence=`0.0000`); `obs_filtered_soundness` unshifted queries = `47.3250` vs `0.0000`; `8`-site healthy-site queries = `0.0000` (periodic `P=5` = `588.0000`).

## Period Sweep (`global_periodic_audit` at `lock_window=6`)

| Period `P` | Rescued Pre-Lock | Unshifted Queries | Shifted Queries | Post-Shift Accuracy |
|---:|---:|---:|---:|---:|
| `3` | `40/40` | `156.00` | `116.28` | `0.9831` |
| `5` | `40/40` | `84.00` | `66.47` | `0.9681` |
| `6` | `40/40` | `72.00` | `60.17` | `0.9591` |
| `8` | `30/40` | `48.00` | `34.05` | `0.8475` |
| `12` | `21/40` | `36.00` | `23.68` | `0.7667` |

## Lock-Window Sweep (`lock_window ∈ {3, 5, 6, 8}`)

| `lock_window` | `local_fast` | `local_slow (3+3)` | `periodic P=5` | `periodic P=8` | `periodic P=12` |
|---:|---:|---:|---:|---:|---:|
| `3` | `27/40` | `0/40` | `26/40` | `12/40` | `9/40` |
| `5` | `39/40` | `0/40` | `40/40` | `23/40` | `17/40` |
| `6` | `40/40` | `0/40` | `40/40` | `30/40` | `21/40` |
| `8` | `40/40` | `27/40` | `40/40` | `40/40` | `28/40` |

## Paired Lean Verification Module

- Formal module: `lean/Becoming/AffectedPartyVerification.lean.txt` (`PreludeOnly`, `import Becoming.EndogenousDetectionRace`, `35` theorems, `60` declarations, `0` authored core axioms).
- Tamper test suite: `lean/test_affected_party_verification.py` (`-O`-safe `unittest`).
