# Row `WM3` Direction B: Multi-Generation Corpus Renewal Lab — Held-Out Results

Generated single-shot from SHA-256 frozen engine (`run_lab.py`); do not edit by hand.

- **Rule 2 Status:** `NEVER_CERTIFIED_BY_FINITE_LOGS`
- **Pre-registered `FREEZE-SPEC.json` SHA-256:** `7e602b72f3ff359a46f29241170dca9bc0694c2764a45414ed149cb51a7f0d2a`
- **Held-out seeds:** `79201..79220` (`N = 20` per arm, `G = 30` generations, shift at `g = 12`; dev `1001..1020` disjoint)
- **Runtime:** `0.524s` (pure stdlib CPU)

## Pre-Registered Criteria & Hypothesis Verdicts

| Criterion / Hypothesis | Verdict |
|---|---|
| `C1_pure_synthetic_collapse_and_idiom_drift` | **PASS** |
| `C2_subthreshold_grounding_wall` | **PASS** |
| `C3_sufficient_grounding_sustains_and_recovers` | **PASS** |
| `C4_anchored_archive_lowers_gamma_floor` | **PASS** |
| `C5_eval_indep_and_sweep_monotonicity` | **PASS** |
| `H_archive_instant_shift_parity` | **DEFEATED** |

## Four-Arm Comparison (`G = 30`, `N = 20` Held-Out Seeds)

| Arm | `alpha` | `gamma` | `anchor_w` | Mean Final Support | Collapsed (`<=2`) | Late Surface Consistency | Mean Viability Recall | Shift Recall (`g=15` / `g=18`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `Arm0_PureSynthetic` | `1.00` | `0.00` | `0.00` | `1.05` | `20/20` (`1.000`) | `0.991` | `0.062` | `0.000` / `0.000` |
| `Arm1_SubthresholdGrounding` | `0.92` | `0.08` | `0.00` | `1.15` | `19/20` (`0.950`) | `0.969` | `0.069` | `0.000` / `0.000` |
| `Arm2_SufficientGrounding` | `0.58` | `0.42` | `0.00` | `15.05` | `0/20` (`0.000`) | `0.881` | `0.941` | `0.812` / `0.750` |
| `Arm3_AnchoredOverlappingArchive` | `0.42` | `0.08` | `0.50` | `9.05` | `0/20` (`0.000`) | `0.942` | `0.544` | `0.000` / `0.000` |

- **Paired exact sign tests:** `Arm2` vs `Arm0` sustained diversity `p = 1.907e-06`; `Arm2` vs `Arm1` sustained diversity `p = 1.907e-06`; `Arm3` vs `Arm1` archive survival `p = 1.907e-06`.

## Synthetic Mixing (`alpha`) vs. World-Residual (`gamma`) Phase Sweep

| `alpha` | `gamma` | Mean Final Support | Collapsed Rate | Mean Viability Recall | Late Surface Consistency | Shift Recall (`g=18`) |
|---:|---:|---:|---:|---:|---:|---:|
| `1.00` | `0.00` | `1.05` | `1.000` | `0.066` | `0.990` | `0.000` |
| `0.94` | `0.06` | `1.20` | `1.000` | `0.069` | `0.974` | `0.000` |
| `0.88` | `0.12` | `1.65` | `0.850` | `0.097` | `0.953` | `0.000` |
| `0.82` | `0.18` | `4.80` | `0.000` | `0.300` | `0.927` | `0.075` |
| `0.76` | `0.24` | `9.20` | `0.000` | `0.575` | `0.904` | `0.287` |
| `0.70` | `0.30` | `13.40` | `0.000` | `0.838` | `0.895` | `0.625` |
| `0.64` | `0.36` | `14.60` | `0.000` | `0.912` | `0.885` | `0.762` |
| `0.58` | `0.42` | `14.90` | `0.000` | `0.931` | `0.884` | `0.800` |

## Honest Boundary & `DEFEATED` Record

- **`Arm1_SubthresholdGrounding` wall (`gamma = 0.08 < delta`):** Positive grounding below the synthetic compression-drift threshold fails to preserve diversity (`degraded_rate = 1.000`).
- **`H_archive_instant_shift_parity` (`DEFEATED`):** While `Arm3_AnchoredOverlappingArchive` survives at low live `gamma = 0.08` (`archive_sustained = 20/20`), archive inertia slows rapid post-shift novel-concept uptake at `g = 15` (`0.000` vs `Arm2` `0.812`). Preserved verbatim without moving goalposts.
- **Rule 2 boundary:** `NEVER_CERTIFIED_BY_FINITE_LOGS` — finite runs never certify unbounded future safety (`验 ⊭`), and dynamics never entail normative choice (`独 ⊭`, `20/20` identical-orbit opposite evaluations).
