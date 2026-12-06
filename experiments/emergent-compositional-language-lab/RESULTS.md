# Held-Out Results: Emergent Compositional Language via Discrete Channel Bottleneck (`WM3` Direction A)

Executed on strictly unseen held-out seeds `20001..20020` (`N = 20` seeds x `5` arms = `100` episodes, `7.07s`) against frozen `FREEZE-SPEC.json` (`protocol_version = WM3-COMPOSITIONAL-BOTTLENECK-v1`).

## 1. Pre-Registered Hypotheses & Honest Failure Walls

| Hypothesis / Wall | Pre-Registered Criterion | Held-Out Result | Verdict |
| --- | --- | --- | --- |
| `H1_wide_holistic_memorizes_fails_zeroshot` | Arm0 mean_train_acc >= 0.95 and mean_test_acc <= 0.15 | train=`1.0000`, test=`0.0000` | **`PASS`** |
| `H2_narrow_channel_aliasing_wall` | Arm1 mean_train_acc <= 0.40 and mean_test_acc <= 0.15 | train=`0.3125`, test=`0.0000` | **`PASS`** |
| `H3_factorized_bottleneck_zeroshot_emergence` | Arm2 mean_train_acc >= 0.95, mean_test_acc >= 0.85, and paired p < 0.01 vs Arm0/Arm1/Arm3 | train=`1.0000`, test=`0.9889`, vs Arm0 `p=9.54e-07`, vs Arm1 `p=9.54e-07`, vs Arm3 `p=9.54e-07` | **`PASS`** |
| `H4_misaligned_coupling_wall` | Arm3 mean_test_acc <= 0.30 | train=`0.6625`, test=`0.0000` | **`PASS`** |
| `H5_minimal_spanning_tree_zeroshot_90pct` | Arm2_MinimalTree (9-pair spanning tree) mean_test_acc >= 0.90 | train=`1.0000`, test=`0.5156` | **`DEFEATED`** |

## 2. Per-Arm Held-Out Summary (`N = 20`, `d_1 = 10 != d_2 = 16`)

| Arm | Alphabet Symbols | Train / Unseen Pairs | Mean Train Acc | Mean Zero-Shot Test Acc | Min / Max Test Acc |
| --- | ---: | --- | ---: | ---: | --- |
| `Arm0_WideHolistic` | `40` | `16` / `9` | `1.0000` | `0.0000` | `0.0000` / `0.0000` |
| `Arm1_TooNarrow` | `5` | `16` / `9` | `0.3125` | `0.0000` | `0.0000` / `0.0000` |
| `Arm2_FactorizedBottleneck` | `10` | `16` / `9` | `1.0000` | `0.9889` | `0.8889` / `1.0000` |
| `Arm3_MisalignedOrNoisyChannel` | `10` | `16` / `9` | `0.6625` | `0.0000` | `0.0000` / `0.0000` |
| `Arm2_MinimalTree` | `10` | `9` / `16` | `1.0000` | `0.5156` | `0.1250` / `0.8750` |

## 3. Freeze Integrity & Rule-2 Boundary

- Frozen `PROTOCOL.md` SHA-256: `b84032c16ae45e3bcf091d47a628d85816aaca53a19a6bce367413fca0be058d`
- Frozen `run_lab.py` SHA-256: `9991c3665e5c84447e614750332abf5bd86120f09eb1bbab62178134dc465b2d`
- Summary counts: `4` PASS, `1` DEFEATED (preserved verbatim without moving goalposts).
- Overall certification: `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`).
