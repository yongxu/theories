# Multi-Level Codes Lab Results (`MC3` · Pre-Registered Rule 2 Check)

- **Frozen Spec SHA-256:** `53e20ff63adc08583d678c389a9a521e35bf71fc2f1d19add4c139c3176aeaaf`
- **Run UTC:** `2026-12-02T19:16:34Z`
- **Seeds:** `0..19` (`n = 20`)
- **Pre-Registered Scoreboard:** **5 / 9 PASS**

## 1. Pre-Registered Prediction Scoreboard

| ID | Verdict | Observed | Frozen Threshold |
|---|---|---|---|
| `P-A1` | **PASS** | `{"drift10_lam1": 0.01, "drift10_lam5": 0.9938}` | `drift10_lam1 < 0.15 and drift10_lam5 > 0.85` |
| `P-A2` | **PASS** | `{"drift0_lam12": 0.0105}` | `drift0_lam12 < 0.15` |
| `P-A3` | **PASS** | `{"gap": 0.9792, "init_balanced_final": 0.9907, "init_locked_surface_final": 0.0115}` | `init_locked_surface_final < 0.15 and gap > 0.50` |
| `P-B1` | **FAIL** | `{"comp_full": 0.2037, "comp_unseen": 0.1974, "flat_full": 0.037, "flat_unseen": 0.0419}` | `comp_full > 0.90, comp_unseen > 0.90, flat_full < 0.45, flat_unseen < 0.15` |
| `P-B2` | **FAIL** | `{"comp_full_noise005": 0.0648}` | `comp_full(9, 0.05) > 0.80` |
| `P-B3` | **PASS** | `{"comp_full_cap6_noise030": 0.0574}` | `comp_full(6, 0.30) < 0.70` |
| `P-C1` | **PASS** | `{"unprobed_active_b0": 7.75, "unprobed_mse_b0": 0.001445}` | `unprobed_mse(0.0) < 0.005 and unprobed_active(0.0) >= 6.0` |
| `P-C2` | **FAIL** | `{"0.25": {"active": 1.6, "mse": 0.08184}, "0.35": {"active": 1.0, "mse": 0.083325}, "0.5": {"active": 1.0, "mse": 0.083325}}` | `all b >= 0.25: mse > 0.078 and active < 1.5` |
| `P-C3` | **FAIL** | `{"mse_reduction": 0.0096, "probed_active_b035": 2.0, "probed_mse_b035": 0.073725, "unprobed_mse_b035": 0.083325}` | `probed_mse < 0.025, reduction > 0.05, probed_active >= 3.0` |

## 2. Experiment A — Multi-Community Semantic Decoupling & Lock-In

| `drift_loss` | `cross_freq` | Mean Final Decoupled | Std |
|---|---|---|---|
| 0.0 | 0.0 | 0.0097 | 0.0085 |
| 0.0 | 1.0 | 0.0110 | 0.0064 |
| 0.0 | 2.0 | 0.0113 | 0.0079 |
| 0.0 | 3.0 | 0.0085 | 0.0071 |
| 0.0 | 5.0 | 0.0115 | 0.0076 |
| 0.0 | 8.0 | 0.0128 | 0.0060 |
| 0.0 | 12.0 | 0.0105 | 0.0069 |
| 2.0 | 0.0 | 0.0088 | 0.0069 |
| 2.0 | 1.0 | 0.0110 | 0.0074 |
| 2.0 | 2.0 | 0.0098 | 0.0064 |
| 2.0 | 3.0 | 0.0080 | 0.0050 |
| 2.0 | 5.0 | 0.0103 | 0.0102 |
| 2.0 | 8.0 | 0.0092 | 0.0080 |
| 2.0 | 12.0 | 0.0110 | 0.0070 |
| 5.0 | 0.0 | 0.0103 | 0.0047 |
| 5.0 | 1.0 | 0.0100 | 0.0051 |
| 5.0 | 2.0 | 0.0075 | 0.0060 |
| 5.0 | 3.0 | 0.0218 | 0.0529 |
| 5.0 | 5.0 | 0.9888 | 0.0089 |
| 5.0 | 8.0 | 0.9892 | 0.0071 |
| 5.0 | 12.0 | 0.9915 | 0.0054 |
| 10.0 | 0.0 | 0.0123 | 0.0062 |
| 10.0 | 1.0 | 0.0100 | 0.0063 |
| 10.0 | 2.0 | 0.9895 | 0.0065 |
| 10.0 | 3.0 | 0.9890 | 0.0053 |
| 10.0 | 5.0 | 0.9938 | 0.0070 |
| 10.0 | 8.0 | 0.9907 | 0.0061 |
| 10.0 | 12.0 | 0.9912 | 0.0053 |

- Lock-in test (`drift=10.0, cross_freq=2.0 > λ*=1.667`): `init=0.50 -> 0.9907`, `init=0.02 -> 0.0115`.

## 3. Experiment B — Iterated Learning Bottleneck & Error-Threshold Wall

| `sample_cap` | `noise` | Flat Full | Flat Unseen | Comp Full | Comp Unseen |
|---|---|---|---|---|---|
| 6 | 0.0 | 0.0370 | 0.0392 | 0.0389 | 0.0393 |
| 6 | 0.05 | 0.0333 | 0.0347 | 0.0426 | 0.0399 |
| 6 | 0.3 | 0.0315 | 0.0258 | 0.0574 | 0.0506 |
| 9 | 0.0 | 0.0370 | 0.0419 | 0.2037 | 0.1974 |
| 9 | 0.05 | 0.0370 | 0.0365 | 0.0648 | 0.0718 |
| 9 | 0.3 | 0.0444 | 0.0361 | 0.0167 | 0.0164 |
| 15 | 0.0 | 0.0370 | 0.0333 | 0.7722 | 0.7452 |
| 15 | 0.05 | 0.0426 | 0.0362 | 0.4833 | 0.5075 |
| 15 | 0.3 | 0.0370 | 0.0384 | 0.0167 | 0.0255 |
| 27 | 0.0 | 0.0370 | 0.0518 | 1.0000 | 1.0000 |
| 27 | 0.05 | 0.0370 | 0.0188 | 0.9333 | 0.9591 |
| 27 | 0.3 | 0.0370 | 0.0415 | 0.0333 | 0.0230 |

## 4. Experiment C — Continuous `[0, 1]` Cheap-Talk Collapse & Private Probe

| `bias` | Unprobed MSE | Unprobed Active | Probed MSE | Probed Active |
|---|---|---|---|---|
| 0.0 | 0.001445 | 7.75 | 0.001435 | 7.80 |
| 0.05 | 0.015108 | 3.00 | 0.005053 | 7.65 |
| 0.1 | 0.030094 | 2.00 | 0.013718 | 7.85 |
| 0.2 | 0.060035 | 2.00 | 0.037725 | 2.00 |
| 0.25 | 0.081840 | 1.60 | 0.048050 | 2.00 |
| 0.35 | 0.083325 | 1.00 | 0.073725 | 2.00 |
| 0.5 | 0.083325 | 1.00 | 0.083325 | 1.00 |
