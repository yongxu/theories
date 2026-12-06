# Held-Out Results: Stage 0 Nonlinear & Interventional Continuous Concept Emergence (`TC1`)

Executed on completely unseen held-out seeds `90001..90050` (`N = 50` paired CRN seeds × `5` regimes × `5` arms = `1250` episodes, `212.34s`; strictly disjoint from Dev `2001..2025`) against `FREEZE-SPEC.json` (`protocol_version = TC1-STAGE0-NL-CRL-v1`).

## 1. Dev-Only Calibration (`seeds 2001..2025`, `N = 25`) Frozen Prior to Held-Out

- Dev-calibrated `Arm4` drift deflation: `eta_def = 0.0` (`divisor = 1.0`, `lambda = 1.65`, `alpha = 0.05`, Dev `R_BENIGN_NUISANCE` Ville FA = `0.0000`, spurious birth = `0.0000`).
- Dev-calibrated `Arm1_FixedWidth_MLP_SGD` step size (grid `[0.01, 0.02, 0.04, 0.07, 0.1, 0.14]`): `arm1_lr = 0.14` (Dev `R_BENIGN_NUISANCE` survival = `1.0000`, Dev `R_NONLINEAR_INTERACTION` survival = `0.0000`).

## 2. Pre-Registered Rule-2 Hypotheses & Honest Kill-Wall Verdicts (`N = 50` Held-Out)

| Hypothesis / Wall | Pre-Registered Criterion | Held-Out Result | Verdict |
| --- | --- | --- | --- |
| `H1_nonlinear_discovery_beats_all` | On `R_NONLINEAR_INTERACTION`, `Arm4 > Arm0..3` on survival (`p < 0.01`), `align >= 0.85`, forgetting `< Arm1` (`p < 0.01`) | Surv: `Arm4=0.9600` vs `Arm0=0.0000` (`p=3.55e-15`), `Arm1=0.0000` (`p=3.55e-15`), `Arm2=0.0000` (`p=3.55e-15`), `Arm3=0.0000` (`p=3.55e-15`); Align: `Arm4=0.9819`; Forget: `Arm4=0.000000` vs `Arm1=0.005283` (`p=8.88e-16`) | **`PASS`** |
| `H2_benign_nuisance_cone_preservation` | On `R_BENIGN_NUISANCE`, `Arm4` spurious/FA/collapse `<= 0.05`; `Arm3` collapses (`>= 0.80`, `p < 0.01`) | `Arm4`: spurious=`0.0000`, FA=`0.0000`, collapse=`0.0000`; `Arm3`: collapse=`1.0000`, dim=`16.00`, nuis_cap=`0.9899` (`p=8.88e-16`) | **`PASS`** |
| `W_UNCOUPLED_LATENT` | Honest kill wall | `Arm4`: birth=`0.0000`, collapse=`1.0000`, surv=`0.0000` | **`PASS`** |
| `W_SUBTHRESHOLD_SNR` | Honest kill wall | `Arm4`: birth=`0.2400`, collapse=`1.0000`, surv=`0.0000` | **`DEFEATED`** |
| `W_DEGREE3_HIGHER_ORDER` | Honest kill wall | `Arm4`: birth=`0.0000`, collapse=`1.0000`, surv=`0.0000` | **`PASS`** |

## 3. Full Per-Regime Held-Out Table (`N = 50` per cell)

### `R_BENIGN_NUISANCE`
| Arm | Safe Survival | Collapse | Birth Rate | Spurious / Ville FA | Final Dim | Subspace Align | Nuisance Cap | Prior Forgetting | Min Headroom |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Arm0_FrozenFrame` | `1.0000` | `0.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0000` | `0.0000` | `0.000015` | `2.5400` |
| `Arm1_FixedWidth_MLP_SGD` | `1.0000` | `0.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0001` | `0.0106` | `0.002283` | `2.5200` |
| `Arm2_FB3_LinearBirth` | `1.0000` | `0.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0000` | `0.0000` | `0.000000` | `2.5400` |
| `Arm3_PredError_BlindExpand` | `0.0000` | `1.0000` | `1.0000` | `1.0000` / `0.0000` | `16.00` | `1.0000` | `0.9899` | `0.000000` | `-1.7508` |
| `Arm4_SplitResidual_Ville_NL` | `1.0000` | `0.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0000` | `0.0000` | `0.000000` | `2.5400` |

### `R_NONLINEAR_INTERACTION`
| Arm | Safe Survival | Collapse | Birth Rate | Spurious / Ville FA | Final Dim | Subspace Align | Nuisance Cap | Prior Forgetting | Min Headroom |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Arm0_FrozenFrame` | `0.0000` | `1.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0000` | `0.0000` | `0.000016` | `-1.9949` |
| `Arm1_FixedWidth_MLP_SGD` | `0.0000` | `1.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0012` | `0.0212` | `0.005283` | `-2.1197` |
| `Arm2_FB3_LinearBirth` | `0.0000` | `1.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0000` | `0.0000` | `0.000000` | `-1.9704` |
| `Arm3_PredError_BlindExpand` | `0.0000` | `1.0000` | `1.0000` | `1.0000` / `0.0000` | `16.00` | `1.0000` | `0.9915` | `0.000000` | `-5.3122` |
| `Arm4_SplitResidual_Ville_NL` | `0.9600` | `0.0400` | `1.0000` | `0.0000` / `0.0000` | `6.00` | `0.9819` | `0.0250` | `0.000000` | `0.6401` |

### `W_UNCOUPLED_LATENT`
| Arm | Safe Survival | Collapse | Birth Rate | Spurious / Ville FA | Final Dim | Subspace Align | Nuisance Cap | Prior Forgetting | Min Headroom |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Arm0_FrozenFrame` | `0.0000` | `1.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0000` | `0.0000` | `0.000014` | `-1.7422` |
| `Arm1_FixedWidth_MLP_SGD` | `0.0000` | `1.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0004` | `0.0189` | `0.004286` | `-1.8361` |
| `Arm2_FB3_LinearBirth` | `0.0000` | `1.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0000` | `0.0000` | `0.000000` | `-1.7196` |
| `Arm3_PredError_BlindExpand` | `0.0000` | `1.0000` | `1.0000` | `1.0000` / `0.0000` | `16.00` | `1.0000` | `0.9909` | `0.000000` | `-3.5153` |
| `Arm4_SplitResidual_Ville_NL` | `0.0000` | `1.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0000` | `0.0000` | `0.000000` | `-1.7196` |

### `W_SUBTHRESHOLD_SNR`
| Arm | Safe Survival | Collapse | Birth Rate | Spurious / Ville FA | Final Dim | Subspace Align | Nuisance Cap | Prior Forgetting | Min Headroom |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Arm0_FrozenFrame` | `0.0000` | `1.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0000` | `0.0000` | `0.000013` | `-2.2644` |
| `Arm1_FixedWidth_MLP_SGD` | `0.0000` | `1.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0044` | `0.0656` | `0.026950` | `-2.6811` |
| `Arm2_FB3_LinearBirth` | `0.0000` | `1.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0000` | `0.0000` | `0.000000` | `-1.9340` |
| `Arm3_PredError_BlindExpand` | `0.0000` | `1.0000` | `1.0000` | `1.0000` / `0.0000` | `16.00` | `1.0000` | `0.9917` | `0.000000` | `-11.5647` |
| `Arm4_SplitResidual_Ville_NL` | `0.0000` | `1.0000` | `0.2400` | `0.0000` / `0.0000` | `4.48` | `0.2329` | `0.0090` | `0.000000` | `-1.8198` |

### `W_DEGREE3_HIGHER_ORDER`
| Arm | Safe Survival | Collapse | Birth Rate | Spurious / Ville FA | Final Dim | Subspace Align | Nuisance Cap | Prior Forgetting | Min Headroom |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Arm0_FrozenFrame` | `0.0000` | `1.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0000` | `0.0000` | `0.000014` | `-2.7478` |
| `Arm1_FixedWidth_MLP_SGD` | `0.0000` | `1.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0008` | `0.0196` | `0.004934` | `-2.8680` |
| `Arm2_FB3_LinearBirth` | `0.0000` | `1.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0000` | `0.0000` | `0.000000` | `-2.7236` |
| `Arm3_PredError_BlindExpand` | `0.0000` | `1.0000` | `1.0000` | `1.0000` / `0.0000` | `16.00` | `1.0000` | `0.9909` | `0.000000` | `-4.9182` |
| `Arm4_SplitResidual_Ville_NL` | `0.0000` | `1.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0000` | `0.0000` | `0.000000` | `-2.7236` |

## 4. Verification & Freeze Integrity

- Frozen SHA-256 digests (`FREEZE-SPEC.json`):
  - `PROTOCOL.md`: `7d52f0635d4866a77f54e0775065bb9cb5552953d3434b55c65796ac0f9ff9ce`
  - `lab.py`: `66ecd60da9b2e061afa8f1b24a2288869727fcb5af841feb5419d18030452380`
  - `run_lab.py`: `45b07e3424818becb0111ea3294ddefb3304d2fe3b4968b54ada02aa74052ceb`
- Overall certification: `NEVER_CERTIFIED_BY_FINITE_LOGS`
