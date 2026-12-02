# Multi-Level Codes Lab — Round-2 Pre-Registered Results (`MC3-R2`)

- **Frozen Spec SHA-256 (`FREEZE-SPEC-R2.json`):** `be3f99cfe1480120b2fcd1aefe0a5018130f2d9f1da95b1627e76e1dd84ef986`
- **Seeds:** `0..19` (`n = 20`), pure stdlib deterministic simulation (`python3 -B -O`)
- **Scoreboard:** **`7 / 8 PASS`** (Round-1 `RESULTS.md` `5/9` preserved verbatim)

## Prediction Verdicts

| ID | Experiment | Verdict | Observed Summary |
| --- | --- | --- | --- |
| `P-B2-1` | `exp_b2_primer` | **PASS** | pos_primer=(1.0000, unseen=1.0000), pos_random=0.1333 |
| `P-B2-2` | `exp_b2_primer` | **PASS** | shared_primer=(1.0000, unseen=1.0000), pos_random=0.0741 |
| `P-B2-3` | `exp_b2_primer` | **PASS** | shared=1.0000, pos_primer=0.1241, diff=0.8759 |
| `P-C2-1` | `exp_c2_probe_regimes` | **PASS** | kappa=0.0(act=1.00, mse=0.083325), kappa=0.15(act=1.00, mse=0.083325) |
| `P-C2-2` | `exp_c2_probe_regimes` | **PASS** | kappa=0.25(act=2.00, mse=0.073725, theory=0.075278) |
| `P-C2-3` | `exp_c2_probe_regimes` | **PASS** | kappa=0.60(act=2.00, mse=0.044850) |
| `P-C2-4` | `exp_c2_probe_regimes` | **FAIL** | kappa=0.70(act=7.25, mse=0.035180), kappa=0.90(act=7.60, mse=0.027509) |
| `P-C2-5` | `exp_c2_probe_regimes` | **PASS** | b=0.25(act=1.35, mse=0.082459), b=0.26(act=1.00, mse=0.083325), b=0.35(act=1.00, mse=0.083325) |

## Exp B2: Primer Coverage & Shared Atomic Nucleus (`cap = 9`, gen `40`)

| noise | random_full | pos_primer_full | shared_primer_full | shared_primer_unseen |
| --- | --- | --- | --- | --- |
| 0.00 | 0.1333 | 1.0000 | 1.0000 | 1.0000 |
| 0.05 | 0.0741 | 0.1241 | 1.0000 | 1.0000 |

## Exp C2 (Part 1): Three-Regime Probe Sweep at `b = 0.35` (`kappa_1 = 0.20`, `kappa_2 = 0.70`)

| kappa | mse_mean | mse_std | active_mean | regime |
| --- | --- | --- | --- | --- |
| 0.00 | 0.083325 | 0.000000 | 1.00 | Regime 1 (collapse) |
| 0.15 | 0.083325 | 0.000000 | 1.00 | Regime 1 (collapse) |
| 0.25 | 0.073725 | 0.000000 | 2.00 | Regime 2 (capped) |
| 0.50 | 0.050501 | 0.000880 | 2.00 | Regime 2 (capped) |
| 0.60 | 0.044850 | 0.000000 | 2.00 | Regime 2 (capped) |
| 0.70 | 0.035180 | 0.000710 | 7.25 | Regime 3 (>= 2b) |
| 0.90 | 0.027509 | 0.000583 | 7.60 | Regime 3 (>= 2b) |

## Exp C2 (Part 2): Unprobed `G = 100` Discrete Knife-Edge at `b = 0.25`

| bias | mse_mean | mse_std | active_mean |
| --- | --- | --- | --- |
| 0.24 | 0.077475 | 0.001194 | 2.00 |
| 0.25 | 0.082459 | 0.001211 | 1.35 |
| 0.26 | 0.083325 | 0.000000 | 1.00 |
| 0.35 | 0.083325 | 0.000000 | 1.00 |
