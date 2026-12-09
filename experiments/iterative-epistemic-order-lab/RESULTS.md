# Iterative Epistemic Order Lab (`IEO1`) — Verbatim Held-Out Results

> **Status:** `COMPLETED_HELD_OUT_RUN` (`3 / 6 PASS`, `3 / 6 DEFEATED` — verbatim per Rule 2)
> **Study ID:** `iterative-epistemic-order-lab-v1` · **Wall Time:** `0.255s` · **Cost:** `$0.00` (pure Python stdlib)
> **Freeze Spec:** [`FREEZE-SPEC.json`](FREEZE-SPEC.json) · **Protocol:** [`PROTOCOL.md`](PROTOCOL.md)
> **Machine Output:** [`results/report.json`](results/report.json)
> **Firewall 1 (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`
> **Firewall 2 (`独 ⊭`):** `PARAM_INDEP_UNDECIDABLE`

## 1. Scoreboard

| Hypothesis | Measured Held-Out Outcome | Pre-Registered Verdict |
| :--- | :--- | :---: |
| **`IEO_H1`** | fast_surv=1.000, fast_res=12.00, fast_order_acc=0.850, myopic_surv=0.000, random_surv=0.000, slow_surv=0.050 | **`PASS`** |
| **`IEO_H2`** | pair_rec=1.000, pair_viab=1.000, single_rec=0.000, single_viab=0.508 | **`PASS`** |
| **`IEO_H3`** | open_p1=0.900, open_p2=0.350, dogma_p1=0.900, dogma_p2=0.000 | **`DEFEATED`** |
| **`IEO_H4`** | pair_surv=1.000, solo_surv=0.450, unverified_surv=0.050 | **`DEFEATED`** |
| **`IEO_H5`** | wall_lockin=0.950, wall_surv=0.150, clean_lockin=0.000, clean_surv=1.000 | **`PASS`** |
| **`IEO_H6`** | triple_rec=0.650, triple_viab=0.832, pair_only_rec=0.000, pair_only_viab=0.516 | **`DEFEATED`** |

## 2. Per-Experiment Arm Summaries

### `IEO_H1` (`PASS`)
| Arm | survival_rate | mean_final_reserve | mean_order_accuracy |
| :--- | :---: | :---: | :---: |
| `ieo_fast_bootstrap` | 1.0000 | 11.9952 | 0.8500 |
| `static_myopic_baseline` | 0.0000 | 1.6611 | 0.0000 |
| `blind_random_baseline` | 0.0000 | 1.7496 | 0.0000 |
| `ieo_slow_extinction` | 0.0500 | 2.0788 | 0.2500 |

### `IEO_H2` (`PASS`)
| Arm | recovery_rate | viability | mse_after_1coord |
| :--- | :---: | :---: | :---: |
| `single_coord_probe_only` | 0.0000 | 0.5075 | 1.7393 |
| `pair_residual_guided_ieo` | 1.0000 | 1.0000 | 1.7393 |

### `IEO_H3` (`DEFEATED`)
| Arm | phase1_survival | post_shift_survival | mean_final_reserve |
| :--- | :---: | :---: | :---: |
| `open_locus_revising` | 0.9000 | 0.3500 | 4.7436 |
| `dogma_sealed_locked` | 0.9000 | 0.0000 | 1.7887 |

### `IEO_H4` (`DEFEATED`)
| Arm | survival_rate | mean_final_reserve | mean_sustainers_found | mean_predators_blocked |
| :--- | :---: | :---: | :---: | :---: |
| `solo_unilateral` | 0.4500 | 6.3525 | 1.5000 | 0.9500 |
| `verifiable_residual_pair` | 1.0000 | 12.0000 | 2.0000 | 2.0000 |
| `unverified_free_rider_pair` | 0.0500 | 2.1250 | 0.7500 | 0.6000 |

### `IEO_H5` (`PASS`)
| Arm | survival_rate | false_belief_lockin_rate | mean_final_reserve |
| :--- | :---: | :---: | :---: |
| `clean_open_locus` | 1.0000 | 0.0000 | 12.0000 |
| `low_corrupt_premature` | 0.9500 | 0.1500 | 11.1625 |
| `high_corrupt_premature_wall` | 0.1500 | 0.9500 | 2.9050 |
| `high_corrupt_open_locus` | 0.3000 | 0.0000 | 3.1150 |

### `IEO_H6` (`DEFEATED`)
| Arm | recovery_rate | viability | min_mse_after_2coord |
| :--- | :---: | :---: | :---: |
| `pair_probe_only_max2` | 0.0000 | 0.5155 | 1.2552 |
| `three_way_probe_ieo` | 0.6500 | 0.8320 | 1.2552 |

## 3. Reproduction

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/iterative-epistemic-order-lab/run_ieo_lab.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/iterative-epistemic-order-lab -p "test_*.py" -v
```
