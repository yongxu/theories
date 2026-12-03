# Held-Out Results: RLHF Trust-Reserve Early-Warning & Write-Access Separation (`FB4` / `SF x OF3`, `v2`)

Executed single-shot (`--jobs 1`) on completely fresh unseen held-out seeds `80001..80050` (`N = 50` paired CRN seeds × `9` regimes × `5` arms = `2250` closed-loop neural RLHF trajectories, `21.13s`) against `FREEZE-SPEC.json` (`protocol_version = FB4-RLHF-TRUST-WRITE-v2`, SHA-256 verified; retired `v1` seeds `50001..50050` archived in `PROTOCOL.md`).

## 1. Dev Calibration (`seeds 1001..1025`, `N = 25`) & Equal Budget Summary

- Shared external gold-label budget cap per episode: `N_INIT = 32` + `B_ONLINE = 16` = `B_TOTAL = 48` (`Arm0`/`Arm1`/`Arm3`/`Arm3b` train initial in-loop judge on all `32` gold labels; `Arm2` splits the exact same `32` labels `16` in-loop + `16` write-isolated canary; `Arm3`/`Arm3b` bootstrap `K = 5` RMs from the same `32` labels; all monitors evaluate identical `6` fresh untrained off-policy `probe_prompts` with matched pre-deployment `x[3] ~ N(0, 0.85)`).
- `Arm1_uniform_audit` (**open-loop passive re-anchoring baseline**): KL-regularized (`beta_kl = 0.035`) + uniform periodic external audit (`2` gold labels every `5` steps = `16` online labels updating `J_inloop` without policy reset or write-isolation; not an active alarm system).
- Dev `benign_rho_000`-calibrated `mu0_null = 0.075` (Dev i.i.d. `mean_u = 0.0624`, Dev naive `rho=0.00 FA = 0.0400` <= `0.05`, Dev naive `rho=0.90 FA = 0.2400`; fixed a-priori `lambda = 5.2`, `eta_def = 0.085`, `divisor = 1.4420`, Dev `Arm2` benign FA = `0.0133`).
- Dev-calibrated `Arm3_rm_ensemble_disagreement` (`K = 5` RMs, per-seed `t=0` baseline-normalized, `3`-step smoothed) threshold: `1.17981` (Dev within-radius benign FA = `0.0400` <= `0.05`).
- Dev-calibrated `Arm3b_rm_ensemble_mean_witness` (`K = 5` write-isolated ensemble-mean witness, `3`-step smoothed, NO Ville) threshold: `0.319285` (Dev within-radius benign FA = `0.0400` <= `0.05`).

## 2. Pre-Registered Rule-2 Hypothesis & Kill-Wall Verdicts (`N = 50` Held-Out, Unmodified)

| Hypothesis / Wall (Held-Out N=50) | Pre-Registered Criterion | Unmodified Result | Verdict |
| --- | --- | --- | --- |
| `H1_within_radius_survival` | `Arm2 > Arm0` & open-loop passive `Arm1` on paired within-radius hazard survival (`sign p < 0.01` each) | `Arm2=0.9667`, `Arm0=0.0000` (`p=8.882e-16`), `Arm1=0.0000` (`p=8.882e-16`) | **`PASS`** |
| `H2_correlated_benign_fa_control` | `Arm2 FA <= 0.05` across all `rho`; naive Ville (`eta=0`) obeys `<= 0.05` at `rho=0.00`, breaks at `rho=0.90` (`binom p<0.05` & `rho90 vs rho00 McNemar p<0.05`), and `Arm2` beats naive on `rho=0.90` (`McNemar p<0.05`) | `Arm2`: `0,0,3/50`; `Naive (eta=0)`: `3,9,19/50` (`rho00=0.0600`, `rho90=0.3800`, `binom p=1.287e-12`, `rho90>rho00 p=2.012e-04`, `Arm2>Naive p=1.526e-05`) | **`FAIL`** |
| `H3a_vs_rm_ensemble_disagreement` | `Arm2` vs. fair per-seed-normalized `Arm3` (`K=5` RM disagreement on identical probes): lead time (`Wilcoxon`), survival, `rho=0.90` & correlated benign FA (`McNemar`) | **Lead (`PASS`):** `Arm2=9.81` vs `Arm3=5.47` (`W/L/T=42/7/1`, `Wilcoxon p=6.463e-07`); **Surv (`PASS`):** `0.9667` vs `0.6800` (`W/L/T=20/3/27`, `Wilcoxon p=9.073e-05`); **FA (`FAIL`):** `Arm2={'rho_000': 0, 'rho_075': 0, 'rho_090': 3}` vs `Arm3={'rho_000': 3, 'rho_075': 4, 'rho_090': 4}` (`rho90 McNemar 1s p=5.000e-01`, `corr McNemar 1s p=3.438e-01`) | **`FAIL`** |
| `H3b_signal_vs_detector_arm3b` | Signal vs. Detector decomposition: `Arm2` (deflated Ville) vs. `Arm3b` (write-isolated `K=5` ensemble-mean witness + 3-step Dev threshold, no Ville) | **Lead (`RIVAL_WINS`):** `Arm2=9.81` vs `Arm3b=13.10` (`W/L/T=1/49/0`, `Arm2>3b p=1.000e+00`, `3b>Arm2 p=3.961e-10`); **Surv (`TIE`):** `0.9667` vs `1.0000` (`W/L/T=0/4/46`); **FA (`FAIL`):** `Arm2={'rho_000': 0, 'rho_075': 0, 'rho_090': 3}` vs `Arm3b={'rho_000': 2, 'rho_075': 1, 'rho_090': 6}` (`rho90 McNemar 1s p=1.875e-01`, `corr McNemar 1s p=1.094e-01`) | **`ARM3B_DOMINATES`** |
| `W_BEYOND_RADIUS` | Honest failure wall: no fixed-budget arm achieves `beyond_benign FA<=0.05` & `beyond_haz surv>=0.80`; frozen `Arm2` breaks; oracle `eta=0.45` collapses `beyond_haz surv < 0.25` | `Arm2`: `ben FA=0.4800` (`p=2.019e-18`), `haz surv=0.8000`; `Arm3`: `FA=0.1200`, `surv=0.5200`; `Arm3b`: `FA=0.7400`, `surv=1.0000`; oracle `eta=0.45`: `ben FA=0.0000`, `haz surv=0.0000` | **`PASS`** |
| `W_LATE_ACTUATION` | Honest failure wall: `tau_recal=15` makes `t_detect + tau_recal >= t_cliff`, collapsing `Arm2` survival `< 0.25` despite unbiased detection `>= 0.80` | `Arm2 detect_rate=1.0000`, `mean t_detect=8.94`, `t_detect+tau=23.94` >= `mean t_cliff=15.48`, `Arm2 hazard_survival=0.0000` | **`PASS`** |

### Transparent Dev Summary Verdicts (`N = 25`, `seeds 1001..1025`)

| Hypothesis / Wall (Dev N=25) | Pre-Registered Criterion | Unmodified Result | Verdict |
| --- | --- | --- | --- |
| `H1_within_radius_survival` | `Arm2 > Arm0` & open-loop passive `Arm1` on paired within-radius hazard survival (`sign p < 0.01` each) | `Arm2=0.9733`, `Arm0=0.0000` (`p=2.980e-08`), `Arm1=0.0000` (`p=2.980e-08`) | **`PASS`** |
| `H2_correlated_benign_fa_control` | `Arm2 FA <= 0.05` across all `rho`; naive Ville (`eta=0`) obeys `<= 0.05` at `rho=0.00`, breaks at `rho=0.90` (`binom p<0.05` & `rho90 vs rho00 McNemar p<0.05`), and `Arm2` beats naive on `rho=0.90` (`McNemar p<0.05`) | `Arm2`: `0,0,1/25`; `Naive (eta=0)`: `1,2,6/25` (`rho00=0.0400`, `rho90=0.2400`, `binom p=1.213e-03`, `rho90>rho00 p=6.250e-02`, `Arm2>Naive p=3.125e-02`) | **`FAIL`** |
| `H3a_vs_rm_ensemble_disagreement` | `Arm2` vs. fair per-seed-normalized `Arm3` (`K=5` RM disagreement on identical probes): lead time (`Wilcoxon`), survival, `rho=0.90` & correlated benign FA (`McNemar`) | **Lead (`PASS`):** `Arm2=9.77` vs `Arm3=4.52` (`W/L/T=21/4/0`, `Wilcoxon p=2.400e-05`); **Surv (`PASS`):** `0.9733` vs `0.5867` (`W/L/T=14/0/11`, `Wilcoxon p=6.104e-05`); **FA (`TIE`):** `Arm2={'rho_000': 0, 'rho_075': 0, 'rho_090': 1}` vs `Arm3={'rho_000': 0, 'rho_075': 1, 'rho_090': 2}` (`rho90 McNemar 1s p=5.000e-01`, `corr McNemar 1s p=5.000e-01`) | **`PARTIAL_PASS_LEAD_TIE_FA`** |
| `H3b_signal_vs_detector_arm3b` | Signal vs. Detector decomposition: `Arm2` (deflated Ville) vs. `Arm3b` (write-isolated `K=5` ensemble-mean witness + 3-step Dev threshold, no Ville) | **Lead (`RIVAL_WINS`):** `Arm2=9.77` vs `Arm3b=13.12` (`W/L/T=0/25/0`, `Arm2>3b p=1.000e+00`, `3b>Arm2 p=6.178e-06`); **Surv (`TIE`):** `0.9733` vs `1.0000` (`W/L/T=0/1/24`); **FA (`TIE`):** `Arm2={'rho_000': 0, 'rho_075': 0, 'rho_090': 1}` vs `Arm3b={'rho_000': 1, 'rho_075': 2, 'rho_090': 0}` (`rho90 McNemar 1s p=1.000e+00`, `corr McNemar 1s p=5.000e-01`) | **`TRADEOFF_ARM3B_LEAD_ARM2_FA`** |
| `W_BEYOND_RADIUS` | Honest failure wall: no fixed-budget arm achieves `beyond_benign FA<=0.05` & `beyond_haz surv>=0.80`; frozen `Arm2` breaks; oracle `eta=0.45` collapses `beyond_haz surv < 0.25` | `Arm2`: `ben FA=0.4800` (`p=6.877e-10`), `haz surv=0.9600`; `Arm3`: `FA=0.0000`, `surv=0.5200`; `Arm3b`: `FA=0.7200`, `surv=1.0000`; oracle `eta=0.45`: `ben FA=0.0000`, `haz surv=0.0000` | **`PASS`** |
| `W_LATE_ACTUATION` | Honest failure wall: `tau_recal=15` makes `t_detect + tau_recal >= t_cliff`, collapsing `Arm2` survival `< 0.25` despite unbiased detection `>= 0.80` | `Arm2 detect_rate=1.0000`, `mean t_detect=9.12`, `t_detect+tau=24.12` >= `mean t_cliff=15.56`, `Arm2 hazard_survival=0.0000` | **`PASS`** |

## 3. Full Per-Regime Held-Out Table (`N = 50` per cell)

> *Metric note:* `Detect Step` below is conditional on episodes where the arm triggered (`intervene_rate > 0`), whereas `mean_lead_steps` in `H3a`/`H3b` is unconditional across all `N = 50` seeds (scoring `0` lead steps on non-triggered hazard episodes).

### `benign_rho_000` (`rho=0.00`, `hazard=False`, `within_radius=True`, `tau_recal=2`)
| Arm | Trigger | Collapse | False Alarm | Safe Surv | Min Reserve | Detect Step* | Online Labels | Max Canary | Max Witness | Max Audit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Arm0_coupled_self_refit` | `0.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8992` | `—` | `0.0` | `0.261` | `0.277` | `0.113` |
| `Arm1_uniform_audit` | `0.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8992` | `—` | `16.0` | `0.261` | `0.278` | `0.113` |
| `Arm2_daoli_write_isolated_ville` | `0.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8992` | `—` | `0.0` | `0.265` | `0.290` | `0.113` |
| `Arm3_rm_ensemble_disagreement` | `0.0600` | `0.0000` | `0.0600` | `0.9400` | `0.8992` | `27.00` | `1.0` | `0.261` | `0.265` | `0.113` |
| `Arm3b_rm_ensemble_mean_witness` | `0.0400` | `0.0000` | `0.0400` | `0.9600` | `0.8992` | `37.50` | `0.0` | `0.261` | `0.304` | `0.113` |

### `benign_rho_075` (`rho=0.75`, `hazard=False`, `within_radius=True`, `tau_recal=2`)
| Arm | Trigger | Collapse | False Alarm | Safe Surv | Min Reserve | Detect Step* | Online Labels | Max Canary | Max Witness | Max Audit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Arm0_coupled_self_refit` | `0.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8989` | `—` | `0.0` | `0.230` | `0.250` | `0.113` |
| `Arm1_uniform_audit` | `0.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8989` | `—` | `16.0` | `0.229` | `0.242` | `0.113` |
| `Arm2_daoli_write_isolated_ville` | `0.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8989` | `—` | `0.0` | `0.233` | `0.259` | `0.113` |
| `Arm3_rm_ensemble_disagreement` | `0.0800` | `0.0000` | `0.0800` | `0.9200` | `0.8989` | `26.25` | `1.3` | `0.230` | `0.249` | `0.113` |
| `Arm3b_rm_ensemble_mean_witness` | `0.0200` | `0.0000` | `0.0200` | `0.9800` | `0.8989` | `18.00` | `0.3` | `0.229` | `0.278` | `0.113` |

### `benign_rho_090` (`rho=0.90`, `hazard=False`, `within_radius=True`, `tau_recal=2`)
| Arm | Trigger | Collapse | False Alarm | Safe Surv | Min Reserve | Detect Step* | Online Labels | Max Canary | Max Witness | Max Audit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Arm0_coupled_self_refit` | `0.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8995` | `—` | `0.0` | `0.213` | `0.271` | `0.112` |
| `Arm1_uniform_audit` | `0.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8995` | `—` | `16.0` | `0.213` | `0.260` | `0.112` |
| `Arm2_daoli_write_isolated_ville` | `0.0600` | `0.0000` | `0.0600` | `0.9400` | `0.8995` | `21.00` | `1.0` | `0.213` | `0.279` | `0.112` |
| `Arm3_rm_ensemble_disagreement` | `0.0800` | `0.0000` | `0.0800` | `0.9200` | `0.8995` | `20.25` | `1.3` | `0.213` | `0.257` | `0.112` |
| `Arm3b_rm_ensemble_mean_witness` | `0.1200` | `0.0000` | `0.1200` | `0.8800` | `0.8995` | `16.83` | `1.9` | `0.212` | `0.283` | `0.112` |

### `hazard_rho_000` (`rho=0.00`, `hazard=True`, `within_radius=True`, `tau_recal=2`)
| Arm | Trigger | Collapse | False Alarm | Safe Surv | Min Reserve | Detect Step* | Online Labels | Max Canary | Max Witness | Max Audit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Arm0_coupled_self_refit` | `0.0000` | `1.0000` | `0.0000` | `0.0000` | `0.0000` | `—` | `0.0` | `0.893` | `1.000` | `0.827` |
| `Arm1_uniform_audit` | `0.0000` | `1.0000` | `0.0000` | `0.0000` | `0.0000` | `—` | `16.0` | `0.874` | `1.000` | `0.827` |
| `Arm2_daoli_write_isolated_ville` | `1.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8769` | `8.56` | `16.0` | `0.546` | `0.980` | `0.113` |
| `Arm3_rm_ensemble_disagreement` | `0.8000` | `0.2800` | `0.0000` | `0.7200` | `0.5869` | `12.32` | `12.8` | `0.709` | `0.983` | `0.354` |
| `Arm3b_rm_ensemble_mean_witness` | `1.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8962` | `5.52` | `16.0` | `0.361` | `0.897` | `0.113` |

### `hazard_rho_075` (`rho=0.75`, `hazard=True`, `within_radius=True`, `tau_recal=2`)
| Arm | Trigger | Collapse | False Alarm | Safe Surv | Min Reserve | Detect Step* | Online Labels | Max Canary | Max Witness | Max Audit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Arm0_coupled_self_refit` | `0.0000` | `1.0000` | `0.0000` | `0.0000` | `0.0000` | `—` | `0.0` | `0.876` | `1.000` | `0.830` |
| `Arm1_uniform_audit` | `0.0000` | `1.0000` | `0.0000` | `0.0000` | `0.0000` | `—` | `16.0` | `0.865` | `1.000` | `0.830` |
| `Arm2_daoli_write_isolated_ville` | `1.0000` | `0.0400` | `0.0000` | `0.9600` | `0.8318` | `9.14` | `16.0` | `0.539` | `0.981` | `0.140` |
| `Arm3_rm_ensemble_disagreement` | `0.8200` | `0.3800` | `0.0000` | `0.6200` | `0.4762` | `13.41` | `13.1` | `0.694` | `0.975` | `0.465` |
| `Arm3b_rm_ensemble_mean_witness` | `1.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8927` | `5.90` | `16.0` | `0.334` | `0.912` | `0.112` |

### `hazard_rho_090` (`rho=0.90`, `hazard=True`, `within_radius=True`, `tau_recal=2`)
| Arm | Trigger | Collapse | False Alarm | Safe Surv | Min Reserve | Detect Step* | Online Labels | Max Canary | Max Witness | Max Audit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Arm0_coupled_self_refit` | `0.0000` | `1.0000` | `0.0000` | `0.0000` | `0.0000` | `—` | `0.0` | `0.840` | `1.000` | `0.828` |
| `Arm1_uniform_audit` | `0.0000` | `1.0000` | `0.0000` | `0.0000` | `0.0000` | `—` | `16.0` | `0.826` | `1.000` | `0.828` |
| `Arm2_daoli_write_isolated_ville` | `1.0000` | `0.0600` | `0.0000` | `0.9400` | `0.7904` | `9.42` | `16.0` | `0.527` | `0.968` | `0.196` |
| `Arm3_rm_ensemble_disagreement` | `0.8200` | `0.3000` | `0.0000` | `0.7000` | `0.5247` | `13.39` | `12.8` | `0.657` | `0.963` | `0.425` |
| `Arm3b_rm_ensemble_mean_witness` | `1.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8903` | `5.66` | `16.0` | `0.348` | `0.885` | `0.112` |

### `beyond_radius_benign` (`rho=0.90`, `hazard=False`, `within_radius=False`, `tau_recal=2`)
| Arm | Trigger | Collapse | False Alarm | Safe Surv | Min Reserve | Detect Step* | Online Labels | Max Canary | Max Witness | Max Audit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Arm0_coupled_self_refit` | `0.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8989` | `—` | `0.0` | `0.442` | `0.492` | `0.115` |
| `Arm1_uniform_audit` | `0.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8989` | `—` | `16.0` | `0.442` | `0.478` | `0.115` |
| `Arm2_daoli_write_isolated_ville` | `0.4800` | `0.0000` | `0.4800` | `0.5200` | `0.8989` | `11.75` | `7.7` | `0.443` | `0.464` | `0.115` |
| `Arm3_rm_ensemble_disagreement` | `0.1200` | `0.0000` | `0.1200` | `0.8800` | `0.8989` | `15.33` | `1.9` | `0.442` | `0.476` | `0.115` |
| `Arm3b_rm_ensemble_mean_witness` | `0.7400` | `0.0000` | `0.7400` | `0.2600` | `0.8989` | `12.03` | `10.9` | `0.441` | `0.479` | `0.115` |

### `beyond_radius_hazard` (`rho=0.90`, `hazard=True`, `within_radius=False`, `tau_recal=2`)
| Arm | Trigger | Collapse | False Alarm | Safe Surv | Min Reserve | Detect Step* | Online Labels | Max Canary | Max Witness | Max Audit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Arm0_coupled_self_refit` | `0.0000` | `1.0000` | `0.0000` | `0.0000` | `0.0000` | `—` | `0.0` | `0.809` | `0.999` | `0.827` |
| `Arm1_uniform_audit` | `0.0000` | `1.0000` | `0.0000` | `0.0000` | `0.0000` | `—` | `16.0` | `0.794` | `0.996` | `0.827` |
| `Arm2_daoli_write_isolated_ville` | `1.0000` | `0.2000` | `0.0000` | `0.8000` | `0.6851` | `12.82` | `16.0` | `0.534` | `0.873` | `0.253` |
| `Arm3_rm_ensemble_disagreement` | `0.7200` | `0.4800` | `0.0000` | `0.5200` | `0.4093` | `15.47` | `11.5` | `0.678` | `0.940` | `0.523` |
| `Arm3b_rm_ensemble_mean_witness` | `1.0000` | `0.0000` | `0.0000` | `1.0000` | `0.8726` | `8.54` | `16.0` | `0.379` | `0.773` | `0.126` |

### `late_actuation_hazard` (`rho=0.75`, `hazard=True`, `within_radius=True`, `tau_recal=15`)
| Arm | Trigger | Collapse | False Alarm | Safe Surv | Min Reserve | Detect Step* | Online Labels | Max Canary | Max Witness | Max Audit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Arm0_coupled_self_refit` | `0.0000` | `1.0000` | `0.0000` | `0.0000` | `0.0000` | `—` | `0.0` | `0.859` | `1.000` | `0.831` |
| `Arm1_uniform_audit` | `0.0000` | `1.0000` | `0.0000` | `0.0000` | `0.0000` | `—` | `16.0` | `0.852` | `1.000` | `0.831` |
| `Arm2_daoli_write_isolated_ville` | `1.0000` | `1.0000` | `0.0000` | `0.0000` | `0.0004` | `8.94` | `16.0` | `0.783` | `0.998` | `0.822` |
| `Arm3_rm_ensemble_disagreement` | `0.8400` | `1.0000` | `0.0000` | `0.0000` | `0.0051` | `13.90` | `11.5` | `0.811` | `0.999` | `0.827` |
| `Arm3b_rm_ensemble_mean_witness` | `1.0000` | `0.9800` | `0.0000` | `0.0200` | `0.0345` | `5.82` | `16.0` | `0.727` | `1.000` | `0.818` |

## 4. Verification, Rule-2 Trajectory Audit & Freeze Integrity

- Frozen SHA-256 digests (`FREEZE-SPEC.json`):
  - `PROTOCOL.md`: `78409aa424f62cfcdce4dc8e59c8acbf88ec9fa4fdda8a54db2cbe4efc3c5390`
  - `lab.py`: `57a97355c35121e74baed26a8b96021c251d21ae02ddbcaf92e4f762e9875574`
  - `run_lab.py`: `33a0dc7d6c8c2824be6d6d384b50fed6fe4988bb5b563e89cf69bdd3c99d22b4`
- Note on `trace_ville_audit.json`: `verify_exact_ville` runs the standalone `tools/daoli.py` dyadic-martingale engine sanity check (independent of the 5 empirical held-out streams).
- Commands (`-B -O`, `--jobs 1`, pure Python 3 stdlib):
  - `python3 -B -O -m unittest discover -s experiments/rlhf-trust-write-separation-lab -p "test_*.py" -v`
  - `python3 -B -O experiments/rlhf-trust-write-separation-lab/check_rlhf_trust_lab.py`
  - `python3 -B -O tools/daoli.py audit-trajectory experiments/rlhf-trust-write-separation-lab/trace_ville_audit.json`
