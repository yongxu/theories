# Held-Out Results: Stage 1 Grokking × Orthogonal Rule Shift × Residual Pass-Through (`TC1`)

Executed on unseen held-out seeds `30001..30010` (`N = 10` seeds × `2` regimes × `4` arms, `730.40s` CPU, `torch.set_num_threads(2)`; strictly disjoint from Dev `101..103`) against `FREEZE-SPEC.json` (`protocol_version = TC1-STAGE1-GROK-PT-v1`).

## 1. Pre-Registered Verdicts (`N = 10` Held-Out)

| Hypothesis / Wall | Held-Out Result | Verdict |
| --- | --- | --- |
| `H1_phase1_grokking_and_passthrough_severing` | `Arm0 T1=0.9996`, `Arm3 T1=0.9955` vs `Arm1 T1=0.0272` (`p_01=9.77e-04`, `p_31=9.77e-04`); `Arm0 w_c_rel_pre=0.0616` | **`PASS`** |
| `H2_post_shift_retention_and_emergence` | Joint val: `Arm3=0.9947`, `Arm2=0.5996`, `Arm0=1.0000`, `Arm1=0.0366` (`p_30=1.00e+00`, `p_31=9.77e-04`, `Arm3 vs Arm2 W/L/T=10/0/0`) | **`DEFEATED`** |
| `W_SUBCADENCE_SHIFT` | `T2_val`: `Arm0=0.2094`, `Arm1=0.0053`, `Arm2=0.0102`, `Arm3=0.0189` | **`PASS`** |

## 2. Full Per-Regime Held-Out Table

### `R_GROK_SHIFT`
| Arm | T1 Val | w_c Rel Pre | Eff Rank Pre | T1 Ret | T1 Min Ret | T2 Val | Joint Val | Joint Pass | T1 Step | T2 Step |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Arm0_PlainMLP_HighWD` | `0.9996` | `0.0616` | `59.42` | `1.0000` | `0.6513` | `1.0000` | `1.0000` | `1.0000` | `766.0` | `420.0` |
| `Arm1_PlainMLP_LowWD` | `0.0272` | `0.1285` | `94.90` | `0.0475` | `0.0185` | `0.0419` | `0.0366` | `0.0000` | `-1.0` | `-1.0` |
| `Arm2_ResNet_Standard` | `0.3653` | `0.2947` | `6.37` | `0.6845` | `0.1679` | `0.6574` | `0.5996` | `0.0000` | `-1.0` | `840.0` |
| `Arm3_SplitResidual_GatedRecruit` | `0.9955` | `0.0640` | `49.73` | `0.9955` | `0.9955` | `0.9958` | `0.9947` | `1.0000` | `1010.0` | `926.0` |

### `W_SUBCADENCE_SHIFT`
| Arm | T1 Val | w_c Rel Pre | Eff Rank Pre | T1 Ret | T1 Min Ret | T2 Val | Joint Val | Joint Pass | T1 Step | T2 Step |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Arm0_PlainMLP_HighWD` | `0.9996` | `0.0616` | `59.42` | `0.7381` | `0.6513` | `0.2094` | `0.2094` | `0.0000` | `766.0` | `-1.0` |
| `Arm1_PlainMLP_LowWD` | `0.0272` | `0.1285` | `94.90` | `0.0336` | `0.0219` | `0.0053` | `0.0053` | `0.0000` | `-1.0` | `-1.0` |
| `Arm2_ResNet_Standard` | `0.3653` | `0.2947` | `6.37` | `0.2272` | `0.2064` | `0.0102` | `0.0102` | `0.0000` | `-1.0` | `-1.0` |
| `Arm3_SplitResidual_GatedRecruit` | `0.9955` | `0.0640` | `49.73` | `0.9955` | `0.9955` | `0.0189` | `0.0189` | `0.0000` | `1010.0` | `-1.0` |

## 3. Verification & Freeze Integrity

- Frozen SHA-256 digests (`FREEZE-SPEC.json`):
  - `PROTOCOL.md`: `41afc48777588895c8cafe2db0f7a683bb26bd62326e58e7d724e13e2a1a6803`
  - `models_and_env.py`: `eea2483c5c1f73ed3a9131270b8d91502a3765639b361c8eb417e45d433efd1a`
  - `run_grokking_lab.py`: `f334c2165524ae411d170f42b5d5aeb755f369453653113c77c0a4287bd49154`
  - `score_and_audit.py`: `c52d11bb52b9d02769a73efabc9c308aba3db587c51836e4b28812842cb322f6`
- Overall certification: `NEVER_CERTIFIED_BY_FINITE_LOGS`
