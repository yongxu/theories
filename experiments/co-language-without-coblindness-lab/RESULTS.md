# Boundary Trial Results: `co-language-without-coblindness-lab` (`Row WM2`)

- **Split:** `held_out` (`N = 60`, seeds `81101..81160`)
- **FREEZE-SPEC SHA-256:** `9d2825848207c582f4e814f92a7e2129dd1c3c15169765c5d108acd433aa4c7b`
- **Certification (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`
- **All pre-registered criteria passed:** `True`

## 1. EXP 1 & EXP 2 — Heterogeneous Co-Language (`d_H = 4`, `d_A = 12`) & Four Honest Walls

| Arm | Collapsed (`k/N`) | Collapse Rate | Mean Agreement | Mean Max Lexemes | Ville Alarms |
|---|---:|---:|---:|---:|---:|
| `Arm1_Solo_H` | `60/60` | `1.000` | `1.000` | `2.00` | `60/60` |
| `Arm2_Solo_A` | `58/60` | `0.967` | `1.000` | `2.00` | `60/60` |
| `Arm3_Misaligned_Lexicon` | `56/60` | `0.933` | `0.246` | `2.00` | `60/60` |
| `Arm4_Assimilated_Sycophant` | `57/60` | `0.950` | `0.988` | `2.00` | `60/60` |
| `Arm5_Complementary_CoLanguage` | `0/60` | `0.000` | `0.500` | `4.00` | `5/60` |
| `WALL_CL1_NoExternalResidual` | `60/60` | `1.000` | `0.500` | `4.00` | `60/60` |
| `WALL_CL2_OverFragmentation` | `60/60` | `1.000` | `0.500` | `46.00` | `0/60` |
| `WALL_CL3_HumanAtrophy` | `59/60` | `0.983` | `1.000` | `4.00` | `60/60` |
| `WALL_CL4_SubThresholdNoise` | `43/60` | `0.717` | `0.499` | `4.00` | `60/60` |

- Paired sign tests vs `Arm5_Complementary_CoLanguage`: `Arm4` sycophant `p = 1.388e-17`; `WALL_CL1` `p = 1.735e-18`; `WALL_CL2` `p = 1.735e-18`; `WALL_CL3` `p = 3.469e-18`.

## 2. EXP 3 — `IT12` Endogenous Scope-Lift Contrast

| Arm | Collapsed (`k/N`) | Collapse Rate | Pre-Breach Switch | Ville Alarms |
|---|---:|---:|---:|---:|
| `Arm6_Solo_WeakBearer` | `60/60` | `1.000` | `0/60` | `60/60` |
| `Arm7_CoLanguage_ScopeLift` | `2/60` | `0.033` | `58/60` | `42/60` |

- Paired sign test `Arm7_CoLanguage_ScopeLift` vs `Arm6_Solo_WeakBearer`: `p = 6.939e-18`.

## 3. Pre-Registered Criteria Ledger

- **`C1_solo_and_misaligned_collapse`:** `PASS` — `Arm1_Solo_H`, `Arm2_Solo_A`, and `Arm3_Misaligned_Lexicon` each collapse on `>= 0.85` of held-out seeds.
- **`C2_assimilated_high_agreement_yet_collapses`:** `PASS` — `Arm4_Assimilated_Sycophant` exhibits mean lexical agreement `>= 0.90` yet collapses on `>= 0.85` of held-out seeds, whereas `Arm5_Complementary_CoLanguage` collapses on `<= 0.10` (`sign test p < 1e-10`).
- **`C3_external_residual_and_cone_walls`:** `PASS` — `WALL_CL1_NoExternalResidual`, `WALL_CL2_OverFragmentation`, and `WALL_CL3_HumanAtrophy` each collapse on `>= 0.85` of held-out seeds (`sign test p < 1e-10` vs `Arm5`).
- **`C4_subthreshold_noise_wall_confirmed`:** `PASS` — `WALL_CL4_SubThresholdNoise` collapses on `>= 0.50` of held-out seeds (confirming complementary pooling does not overcome high noise).
- **`C5_it12_scope_lift_separation`:** `PASS` — `Arm6_Solo_WeakBearer` drains distant bearer on `>= 0.85` of seeds, whereas `Arm7_CoLanguage_ScopeLift` switches pre-breach and preserves distant bearer with collapse `<= 0.10` (`sign test p < 1e-10`, under `NEVER_CERTIFIED_BY_FINITE_LOGS`).
