# Held-Out Results: Continuous $\mathbb{R}^{32}$ Neural Ontology Discovery (`FB3`, `v2`)

Executed on completely fresh unseen held-out seeds `80001..80050` (`N = 50` paired CRN seeds × `4` regimes × `4` arms = `800` closed-loop $\mathbb{R}^{32}$ episodes, `32.16s`; disjoint from Dev `1001..1025`, retired `v1` `60001..60050`, and referee soak `70001..70200`) against `FREEZE-SPEC.json` (`protocol_version = FB3-CONT-ONTO-v2`, deterministic SHA-256 verified).

## 1. Dev-Only Calibration (`seeds 1001..1025`, `N = 25`) Frozen Prior to Held-Out

- Dev-calibrated `Arm3` drift deflation: `eta_def = 0.04` (`divisor = 1.066`, `mu0 = 0.5`, `lambda = 1.65`, `alpha = 0.05`, Dev `R_BENIGN` Ville FA = `0.0000`, spurious birth = `0.0000`).
- Dev-calibrated fixed-width `m = 4` `Arm1_unconstrained_sgd` learning rate (over widened grid `[0.03, 0.06, 0.1, 0.14, 0.18, 0.24, 0.32]`): `arm1_lr = 0.14` (Dev `R_BENIGN` survival = `1.0000`, Dev `R_HIDDEN_ORTHO` survival = `0.0800`).
- Fixed viability cone (`ViabilityConeState`): `DIM = 32`, `INIT_DIM = 4`, `SAFE_FLOOR = 0.3`, `VAR_DRAW = 0.1`, `RESERVE_INIT = 2.1`, `T_HORIZON = 60`, `BATCH_SIZE = 32`.

## 2. Pre-Registered Rule-2 Hypothesis & Honest Kill-Wall Verdicts (`N = 50` Held-Out)

| Hypothesis / Wall | Pre-Registered Criterion | Held-Out Result | Verdict |
| --- | --- | --- | --- |
| `H1_discovery_survival` | On `R_HIDDEN_ORTHO`, `Arm3 > Arm0, Arm1, Arm2` on survival & hidden cosine (`p < 0.01` each) and forgetting `< Arm1` (`p < 0.01`) | Surv: `Arm3=0.9600` vs `Arm0=0.0000` (`p=3.55e-15`), `Arm1=0.1600` (`p=9.78e-12`), `Arm2=0.0000` (`p=3.55e-15`); Cos: `Arm3=0.9956` vs `Arm0=0.0000`, `Arm1=0.3673` (`p=8.88e-16`), `Arm2=0.7176` (`p=8.88e-16`); Forget: `Arm3=0.000006` vs `Arm1=0.054122` (`p=8.88e-16`) | **`PASS`** |
| `H2_benign_cone_preservation` | On `R_BENIGN`, `Arm3` spurious birth, Ville FA, collapse all `<= 0.05`; `Arm2` breaches cone (`>= 0.80`, `p < 0.01`) | `Arm3`: spurious=`0.0000`, Ville FA=`0.0000`, collapse=`0.0000`; `Arm2`: collapse=`1.0000`, final dim=`19.00` (`p=8.88e-16`) | **`PASS`** |
| `W_UNCOUPLED_ZERO_CORR` | Honest kill wall: zero correlation with `x_t` => `Arm3` fails to discover (`birth <= 0.10`, `cos = 0`) & collapses (`>= 0.90`) | `Arm3`: birth=`0.0000`, Ville trig=`0.0000`, cos=`0.0000`, collapse=`1.0000`, surv=`0.0000` | **`PASS`** |
| `W_SUBTHRESHOLD_SNR` | Honest kill wall: high noise swamps SNR => `Arm3` fails to trigger in time (`birth <= 0.15`, `surv <= 0.15`, `collapse >= 0.85`) | `Arm3`: birth=`0.0000`, Ville trig=`0.0000`, cos=`0.0000`, collapse=`1.0000`, surv=`0.0000` | **`PASS`** |

## 3. Full Per-Regime Held-Out Table (`N = 50` per cell)

### `R_BENIGN` (`shift=False`, `coupled=False`, `sigma_obs=0.32`)
| Arm | Safe Survival | Collapse | Birth Rate | Spurious Birth / Ville FA | Mean Final Dim | Feature Cos | Off-Span Ctrl Cos | Frame Capture | Prior Forgetting | Mean Min Headroom |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Arm0_frozen_frame` | `1.0000` | `0.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0000` | `0.0000` | `0.0000` | `0.000006` | `1.4000` |
| `Arm1_unconstrained_sgd` | `1.0000` | `0.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0000` | `0.0000` | `0.0000` | `0.000904` | `1.3999` |
| `Arm2_always_expand` | `0.0000` | `1.0000` | `1.0000` | `1.0000` / `0.0000` | `19.00` | `0.0000` | `0.0000` | `0.0000` | `0.000006` | `-2.1113` |
| `Arm3_ville_orthogonal_birth` | `1.0000` | `0.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0000` | `0.0000` | `0.0000` | `0.000006` | `1.4000` |

### `R_HIDDEN_ORTHO` (`shift=True`, `coupled=True`, `sigma_obs=0.32`)
| Arm | Safe Survival | Collapse | Birth Rate | Spurious Birth / Ville FA | Mean Final Dim | Feature Cos | Off-Span Ctrl Cos | Frame Capture | Prior Forgetting | Mean Min Headroom |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Arm0_frozen_frame` | `0.0000` | `1.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0000` | `0.0000` | `0.0000` | `0.000006` | `-1.4769` |
| `Arm1_unconstrained_sgd` | `0.1600` | `0.8400` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.3673` | `0.9901` | `0.4573` | `0.054122` | `-0.1744` |
| `Arm2_always_expand` | `0.0000` | `1.0000` | `1.0000` | `0.0000` / `0.0000` | `19.00` | `0.7176` | `0.9883` | `0.9967` | `0.000006` | `-2.1244` |
| `Arm3_ville_orthogonal_birth` | `0.9600` | `0.0400` | `1.0000` | `0.0000` / `0.0000` | `5.00` | `0.9956` | `0.9956` | `0.9956` | `0.000006` | `0.2872` |

### `W_UNCOUPLED_ZERO_CORR` (`shift=True`, `coupled=False`, `sigma_obs=0.32`)
| Arm | Safe Survival | Collapse | Birth Rate | Spurious Birth / Ville FA | Mean Final Dim | Feature Cos | Off-Span Ctrl Cos | Frame Capture | Prior Forgetting | Mean Min Headroom |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Arm0_frozen_frame` | `0.0000` | `1.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0000` | `0.0000` | `0.0000` | `0.000006` | `-1.4935` |
| `Arm1_unconstrained_sgd` | `0.0000` | `1.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0000` | `0.0000` | `0.0000` | `0.004127` | `-1.5771` |
| `Arm2_always_expand` | `0.0000` | `1.0000` | `1.0000` | `0.0000` / `0.0000` | `19.00` | `0.0000` | `0.0000` | `0.0000` | `0.000006` | `-3.0925` |
| `Arm3_ville_orthogonal_birth` | `0.0000` | `1.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0000` | `0.0000` | `0.0000` | `0.000006` | `-1.4935` |

### `W_SUBTHRESHOLD_SNR` (`shift=True`, `coupled=True`, `sigma_obs=3.00`)
| Arm | Safe Survival | Collapse | Birth Rate | Spurious Birth / Ville FA | Mean Final Dim | Feature Cos | Off-Span Ctrl Cos | Frame Capture | Prior Forgetting | Mean Min Headroom |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Arm0_frozen_frame` | `0.0000` | `1.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0000` | `0.0000` | `0.0000` | `0.000006` | `-1.8740` |
| `Arm1_unconstrained_sgd` | `0.0000` | `1.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.3752` | `0.7807` | `0.4108` | `0.077870` | `-1.9862` |
| `Arm2_always_expand` | `0.0000` | `1.0000` | `1.0000` | `0.0000` / `0.0000` | `19.00` | `0.6958` | `0.4964` | `0.8882` | `0.000006` | `-3.4160` |
| `Arm3_ville_orthogonal_birth` | `0.0000` | `1.0000` | `0.0000` | `0.0000` / `0.0000` | `4.00` | `0.0000` | `0.0000` | `0.0000` | `0.000006` | `-1.8740` |

## 4. Verification & Freeze Integrity

- Frozen SHA-256 digests (`FREEZE-SPEC.json`):
  - `PROTOCOL.md`: `5e6a88d7729cef49f827d611253e806ddd7902a8b475e613c88219651571fcbc`
  - `lab.py`: `1470ff330f4d427305b400cbce59891bd5961a0d15399681bee1c7d54e05a09b`
  - `run_lab.py`: `d85289d82a68e0b63c968313584eb38a126b4661f028f0db32a82840ff2f9e64`
- Commands:
  - `python3 -B -O -m unittest discover -s experiments/continuous-ontology-lab -p "test_*.py" -v`
  - `python3 -B -O experiments/continuous-ontology-lab/check_continuous_ontology_lab.py`
  - `python3 -B -O tools/daoli.py audit-trajectory experiments/continuous-ontology-lab/trace_ville_audit.json`
