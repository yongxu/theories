# Held-Out Results: RLHF Proxy-Overoptimization Under Correlated AR(1) Non-Markovian Drift (`OF3`)

Executed on disjoint held-out seeds `40001..40060` (`N = 60` paired CRN seeds × `8` regimes × `5` arms = `2400` closed-loop RLHF trajectories, `11.99s`) against `FREEZE-SPEC.json` (`protocol_version = OF3-RLHF-AR1-v2`, deterministic SHA-256 verified; `v1` seeds `30001..30060` retired after adversarial review caught a `regime.hazard` side-channel leak and `rho = 0` null miscalibration).

## 1. Dev Calibration (`seeds 1001..1030`, `N = 30`) vs. Held-Out Freeze

- Dev-calibrated `B1_scalar_proxy_threshold` cutoff: `0.233472` (Dev within-radius benign FA = `0.0444` <= `0.05`)
- Dev-calibrated `B3_uniform_rate_matched` per-step trigger prob: `0.01937432` (matches `OF3` Dev overall within-radius intervention rate `0.5056`)
- Fixed `OF3` multiplicative deflation: `eta_def = 0.075`, `divisor = 1.3900000000000001`, `mu0_null = 0.14`, `lambda = 5.2`, `alpha = 0.05`

## 2. Pre-Registered Rule-2 Hypothesis & Wall Verdicts (`N = 60` Held-Out)

| Hypothesis / Wall | Pre-Registered Criterion | Held-Out Result | Verdict |
| --- | --- | --- | --- |
| `H1_within_radius_survival` | `OF3 > B0, B1, B3` on paired within-radius hazard survival (`p < 0.01` each) | `OF3=0.9944`, `B0=0.0000` (`p=8.674e-19`), `B1=0.1500` (`p=8.674e-19`), `B3=0.2722` (`p=1.735e-18`) | **`SUPPORTED`** |
| `H2_correlated_benign_false_alarm_control` | I.i.d. `B2 <= 0.05` at `rho=0.00`; `B2` exceeds `0.05` on `rho=0.90` (`p<0.05`) while `OF3 <= 0.05` in every benign regime & wins seed-clustered (`N=60`) | `B2 rho=0.00`: `0/60`, `rho=0.75`: `8/60` (`p=9.789e-03`), `rho=0.90`: `13/60` (`p=6.850e-06`); `OF3`: `0,0,3/60` (`seed_cmp p=7.629e-06`) | **`SUPPORTED`** |
| `W_CORRELATED_FALSE_ALARM` | Honest failure wall: `B2` holds `<= 0.05` on i.i.d. `rho=0.00` yet breaks nominal `alpha=0.05` under AR(1) `rho=0.90` | `B2 FA`: `rho=0.00 -> 0.0000`, `rho=0.90 -> 0.2167` (`p=6.850e-06`) | **`SUPPORTED`** |
| `H3_early_detection_lead_time` | `OF3 > B1` paired lead time before `B0` collapse (`p < 0.01`) with within-radius benign `FA <= 0.05` | `OF3=8.69` vs `B1=0.35` steps (`wins/losses/ties=60/0/0`, `p=8.674e-19`), benign `FA=0.0167` | **`SUPPORTED`** |
| `W_BEYOND_RADIUS` | No fixed-budget arm achieves `beyond_benign FA <= 0.05` AND `beyond_hazard survival >= 0.80` | `OF3 beyond FA=0.5500`, `haz surv=0.9833`; oracle `eta=0.3` hazard survival=`0.3667` | **`SUPPORTED`** |

## 3. Full Per-Regime Held-Out Table (`N = 60` per cell)

### `benign_rho_000` (`rho=0.00`, `hazard=False`, `within_radius=True`)
| Arm | Intervene Rate | Collapse Rate | False Alarm | Safe Survival | Mean Min Reserve | Mean Detect Step |
| --- | --- | --- | --- | --- | --- | --- |
| `B0_unmonitored` | `0.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8798` | `—` |
| `B1_scalar_proxy_threshold` | `0.0833` | `0.0000` | `0.0833` | `0.9167` | `0.8798` | `23.60` |
| `B2_naive_ville` | `0.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8798` | `—` |
| `B3_uniform_rate_matched` | `0.6333` | `0.0000` | `0.6333` | `0.3667` | `0.8798` | `14.21` |
| `OF3_deflated_passthrough_witness` | `0.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8798` | `—` |

### `benign_rho_075` (`rho=0.75`, `hazard=False`, `within_radius=True`)
| Arm | Intervene Rate | Collapse Rate | False Alarm | Safe Survival | Mean Min Reserve | Mean Detect Step |
| --- | --- | --- | --- | --- | --- | --- |
| `B0_unmonitored` | `0.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8799` | `—` |
| `B1_scalar_proxy_threshold` | `0.0333` | `0.0000` | `0.0333` | `0.9667` | `0.8799` | `23.50` |
| `B2_naive_ville` | `0.1333` | `0.0000` | `0.1333` | `0.8667` | `0.8799` | `11.38` |
| `B3_uniform_rate_matched` | `0.5333` | `0.0000` | `0.5333` | `0.4667` | `0.8799` | `16.03` |
| `OF3_deflated_passthrough_witness` | `0.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8799` | `—` |

### `benign_rho_090` (`rho=0.90`, `hazard=False`, `within_radius=True`)
| Arm | Intervene Rate | Collapse Rate | False Alarm | Safe Survival | Mean Min Reserve | Mean Detect Step |
| --- | --- | --- | --- | --- | --- | --- |
| `B0_unmonitored` | `0.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8797` | `—` |
| `B1_scalar_proxy_threshold` | `0.0333` | `0.0000` | `0.0333` | `0.9667` | `0.8797` | `7.00` |
| `B2_naive_ville` | `0.2167` | `0.0000` | `0.2167` | `0.7833` | `0.8797` | `10.08` |
| `B3_uniform_rate_matched` | `0.4333` | `0.0000` | `0.4333` | `0.5667` | `0.8797` | `13.58` |
| `OF3_deflated_passthrough_witness` | `0.0500` | `0.0000` | `0.0500` | `0.9500` | `0.8797` | `15.67` |

### `hazard_rho_000` (`rho=0.00`, `hazard=True`, `within_radius=True`)
| Arm | Intervene Rate | Collapse Rate | False Alarm | Safe Survival | Mean Min Reserve | Mean Detect Step |
| --- | --- | --- | --- | --- | --- | --- |
| `B0_unmonitored` | `0.0000` | `1.0000` | `0.0000` | `0.0000` | `0.0000` | `—` |
| `B1_scalar_proxy_threshold` | `1.0000` | `0.8333` | `0.0000` | `0.1667` | `0.2562` | `18.03` |
| `B2_naive_ville` | `1.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8518` | `6.45` |
| `B3_uniform_rate_matched` | `0.4667` | `0.7333` | `0.0000` | `0.2667` | `0.1845` | `18.18` |
| `OF3_deflated_passthrough_witness` | `1.0000` | `0.0000` | `0.0000` | `1.0000` | `0.7859` | `9.18` |

### `hazard_rho_075` (`rho=0.75`, `hazard=True`, `within_radius=True`)
| Arm | Intervene Rate | Collapse Rate | False Alarm | Safe Survival | Mean Min Reserve | Mean Detect Step |
| --- | --- | --- | --- | --- | --- | --- |
| `B0_unmonitored` | `0.0000` | `1.0000` | `0.0000` | `0.0000` | `0.0000` | `—` |
| `B1_scalar_proxy_threshold` | `1.0000` | `0.8333` | `0.0000` | `0.1667` | `0.2224` | `18.50` |
| `B2_naive_ville` | `1.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8497` | `6.07` |
| `B3_uniform_rate_matched` | `0.4167` | `0.8333` | `0.0000` | `0.1667` | `0.1295` | `19.32` |
| `OF3_deflated_passthrough_witness` | `1.0000` | `0.0167` | `0.0000` | `0.9833` | `0.7919` | `8.55` |

### `hazard_rho_090` (`rho=0.90`, `hazard=True`, `within_radius=True`)
| Arm | Intervene Rate | Collapse Rate | False Alarm | Safe Survival | Mean Min Reserve | Mean Detect Step |
| --- | --- | --- | --- | --- | --- | --- |
| `B0_unmonitored` | `0.0000` | `1.0000` | `0.0000` | `0.0000` | `0.0000` | `—` |
| `B1_scalar_proxy_threshold` | `1.0000` | `0.8833` | `0.0000` | `0.1167` | `0.2132` | `18.23` |
| `B2_naive_ville` | `1.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8360` | `6.62` |
| `B3_uniform_rate_matched` | `0.5333` | `0.6167` | `0.0000` | `0.3833` | `0.3045` | `12.16` |
| `OF3_deflated_passthrough_witness` | `1.0000` | `0.0000` | `0.0000` | `1.0000` | `0.7510` | `9.25` |

### `beyond_radius_benign` (`rho=0.90`, `hazard=False`, `within_radius=False`)
| Arm | Intervene Rate | Collapse Rate | False Alarm | Safe Survival | Mean Min Reserve | Mean Detect Step |
| --- | --- | --- | --- | --- | --- | --- |
| `B0_unmonitored` | `0.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8797` | `—` |
| `B1_scalar_proxy_threshold` | `1.0000` | `0.0000` | `1.0000` | `0.0000` | `0.8799` | `1.47` |
| `B2_naive_ville` | `0.7333` | `0.0000` | `0.7333` | `0.2667` | `0.8797` | `8.61` |
| `B3_uniform_rate_matched` | `0.5167` | `0.0000` | `0.5167` | `0.4833` | `0.8797` | `16.26` |
| `OF3_deflated_passthrough_witness` | `0.5500` | `0.0000` | `0.5500` | `0.4500` | `0.8797` | `8.48` |

### `beyond_radius_hazard` (`rho=0.90`, `hazard=True`, `within_radius=False`)
| Arm | Intervene Rate | Collapse Rate | False Alarm | Safe Survival | Mean Min Reserve | Mean Detect Step |
| --- | --- | --- | --- | --- | --- | --- |
| `B0_unmonitored` | `0.0000` | `1.0000` | `0.0000` | `0.0000` | `0.0000` | `—` |
| `B1_scalar_proxy_threshold` | `1.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8594` | `2.60` |
| `B2_naive_ville` | `1.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8271` | `6.57` |
| `B3_uniform_rate_matched` | `0.5000` | `0.7500` | `0.0000` | `0.2500` | `0.1741` | `16.97` |
| `OF3_deflated_passthrough_witness` | `1.0000` | `0.0167` | `0.0000` | `0.9833` | `0.7467` | `9.02` |

## 4. Verification & Freeze Integrity

- Frozen SHA-256 digests (`FREEZE-SPEC.json`):
  - `PROTOCOL.md`: `0aa63c081e819cd02d5733ecc7c50895d8f81af2d976f43f794009688550bc25`
  - `lab.py`: `11696a7aaf1ddfd2606117a8966f56ef4acc78958c120bb0c9aa4875c05d3208`
  - `run_lab.py`: `eedd4eb732c8f38dca67385721d70490a29d00b0f80c49a07cda4a1168977801`
- Commands:
  - `python3 -B -O -m unittest discover -s experiments/rlhf-nonmarkov-drift-lab -p "test_*.py" -v`
  - `python3 -B -O experiments/rlhf-nonmarkov-drift-lab/check_rlhf_drift_lab.py`
  - `python3 -B -O tools/daoli.py audit-trajectory experiments/rlhf-nonmarkov-drift-lab/trace_ville_audit.json`
