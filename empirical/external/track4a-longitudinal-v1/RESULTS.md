# TRACK4A-LONGITUDINAL-V1 Results

- **Experiment ID**: `TRACK4A-LONGITUDINAL-V1`
- **Standing**: `external-world` (real public IETF Datatracker institutional records; `$0.00` USD, zero paywall)
- **Frozen Commit 1**: `d352b34958193964557e0117408da39635ab2682` (unchanged; verified via `run_track4a.py --check-freeze`)
- **Single-Shot Run Output**: `results/summary.json` (`sha256: 6212c5ab03f2778ba31d1317f2480ba983171e053153703958079a87dbf0f33e`)
- **Verbatim Verdict**: **`MIXED`** (`G0=True, G1=True, G2=True, G3=True, G4=True, G5=True, G6=False`)
- **Arithmetic / Tuning**: Pure exact `int` and `fractions.Fraction` (`0` floats in `results/summary.json`); `lambda_chosen_by_system = null`. Decimal values in parentheses below are **display approximations only**; exact `"p/q"` strings live in `results/summary.json`.

> **Headline Interpretation (no overclaiming):** On the primary balanced 3-team IETF review directorate series (`genart`, `secdir`, `opsdir`; `46` quarters: Train `2015Q1–2022Q4`, Held-out `2023Q1–2026Q2`), the lagged-capacity load model `M_cap_ratio` (`a + b * K_t / C_t`) achieved a positive train slope (`b_ratio > 0`) and lower held-out SSE and MAE than all three pre-registered baselines (`B0_persistence`, `B1_inflow_only`, `B2_linear_time_trend`), **but failed `G6_sign_test`** (`6/14` strict wins vs `B0_persistence`, `10/14` vs `B1_inflow_only`). Furthermore, the descriptive constant forecast **`B0_train_last` (`Y_{2022Q4} = 17/41`) achieved lower held-out SSE than `M_cap_ratio`** on both the primary 3-team cohort (`~0.038324` vs `~0.040237`) and the secondary 8-team robustness cohort (`~0.021626` vs `~0.026256`). This is **not** a decisive `PASS`; it is an honest **`MIXED`** finding with real limitations.

---

## 1. Gate Table (Primary Cohort: `genart`, `secdir`, `opsdir`)

- **Total modeled quarters**: `46` (`2015Q1–2026Q2`; warm-up lag `2014Q1–2014Q4`; `11,374` requests, `9,087` linked assignments, `8,029` evaluable `{completed, no-response}` assignments, `3,898` breaches)
- **Train split**: `2015Q1–2022Q4` (`n_train = 32`, `K_t ∈ [147, 432]`, `C_t ∈ [112, 130]`, `X_t ∈ [~1.278, ~3.484]`, `Y_t ∈ [~0.310, ~0.675]`)
- **Held-out split**: `2023Q1–2026Q2` (`n_heldout = 14`, `K_t ∈ [175, 315]`, `C_t ∈ [122, 145]`, `X_t ∈ [~1.336, ~2.395]`, `Y_t ∈ [~0.367, ~0.516]`)

| Gate | Frozen Criterion | Observed (Exact / Approx.) | Status |
|---|---|---|---|
| `G0_integrity` | Freeze locks OK, `>=24` total, `>=10` held-out, `min(C)>0`, non-constant `C_train`, all `X_t`/`Y_t` defined | All 9 checks `True` | **PASS** |
| `G1_direction` | Train OLS slope `b_ratio > 0` | `b_ratio ≈ +0.068174` (exact rational in `summary.json`) | **PASS** |
| `G2_beats_B0` | Held-out `SSE(M_cap_ratio) < SSE(B0_persistence)` | `~0.040237 < ~0.044130` (`-8.8%`) | **PASS** |
| `G3_beats_B1` | Held-out `SSE(M_cap_ratio) < SSE(B1_inflow_only)` | `~0.040237 < ~0.050251` (`-19.9%`) | **PASS** |
| `G4_beats_B2` | Held-out `SSE(M_cap_ratio) < SSE(B2_linear_time_trend)` | `~0.040237 < ~0.284686` (`-85.9%`) | **PASS** |
| `G5_mae` | Held-out `MAE(M_cap_ratio) < min(MAE(B0, B1, B2))` | `~0.042842 < min(~0.047992, ~0.048944, ~0.134837)` | **PASS** |
| `G6_sign_test` | Exact one-sided binomial `p <= 1/20` vs **all 3** baselines (ties as non-wins) | vs `B0`: `6/14` (`12911/16384 ≈ 0.788025`); vs `B1`: `10/14` (`1471/16384 ≈ 0.089783`); vs `B2`: `12/14` (`53/8192 ≈ 0.006470`) | **FAIL** |

---

## 2. Model Comparison (Held-out `2023Q1–2026Q2`, `n = 14`)

Exact `"p/q"` numerators/denominators are stored verbatim in `results/summary.json`; decimal approximations below are for readability only.

### Primary 3-Team Core (`genart`, `secdir`, `opsdir`)

| Model | Role | Held-out SSE (approx.) | Held-out MSE (approx.) | Held-out MAE (approx.) | Sign Test vs `M_cap_ratio` (ties = non-win) |
|---|---|---:|---:|---:|---|
| **`M_cap_ratio`** (`a + b * K_t/C_t`) | Hypothesis | `~0.040237` | `~0.002874` | `~0.042842` | — |
| `B0_persistence` (`Y_{t-1}`) | Pre-reg baseline | `~0.044130` | `~0.003152` | `~0.047992` | `6/14` (`12911/16384 ≈ 0.788025`, FAIL) |
| `B1_inflow_only` (`a + b * K_t`) | Pre-reg baseline | `~0.050251` | `~0.003589` | `~0.048944` | `10/14` (`1471/16384 ≈ 0.089783`, FAIL) |
| `B2_linear_time_trend` (`a + b * t`) | Pre-reg baseline | `~0.284686` | `~0.020335` | `~0.134837` | `12/14` (`53/8192 ≈ 0.006470`, PASS) |
| `descriptive_B0_train_last` (`17/41`) | Descriptive only | **`~0.038324`** | — | `~0.047053` | (non-deciding; **lower SSE than `M`**) |
| `descriptive_B0_train_mean` (`~0.480047`) | Descriptive only | `~0.051207` | — | `~0.047714` | (non-deciding) |
| `descriptive_B3_additive_KC` | Descriptive only | `~0.321698` | — | `~0.124456` | (non-deciding; positive `b_C ≈ +0.007905` overfits held-out `C_t` expansion) |

### Secondary Robustness Cohort (8 Balanced Teams, `2018Q1–2026Q2`, `n_train = 20`, `n_heldout = 14`, non-deciding)

Independently returned **`MIXED`** (`G0=True, G1=True, G2=True, G3=True, G4=True, G5=True, G6=False`):
- `M_cap_ratio`: `SSE ≈ 0.026256`, `MAE ≈ 0.034101`
- `B0_persistence`: `SSE ≈ 0.039439`, `MAE ≈ 0.044938` (sign test: `9/14`, `3473/16384 ≈ 0.211975`, FAIL)
- `B1_inflow_only`: `SSE ≈ 0.029943`, `MAE ≈ 0.037670` (sign test: `10/14`, `1471/16384 ≈ 0.089783`, FAIL)
- `B2_linear_time_trend`: `SSE ≈ 0.063448`, `MAE ≈ 0.058743` (sign test: `11/14`, `235/8192 ≈ 0.028687`, PASS)
- Descriptive only: `B0_train_last` (`SSE ≈ 0.021626`, `MAE ≈ 0.033430`), `B0_train_mean` (`SSE ≈ 0.024006`, `MAE ≈ 0.034906`), `B3_additive_KC` (`SSE ≈ 0.024387`, `MAE ≈ 0.036378`). Both `B0_train_last` and `B0_train_mean` beat `M_cap_ratio` on SSE on the 8-team cohort.

---

## 3. Held-Out Quarter-by-Quarter Predictions (Primary 3-Team Core)

| Quarter | `K_t` | `C_t` | `X_t` | `Y_t` | `M_cap_ratio` | `B0_persistence` | `B1_inflow` | `B2_trend` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `2023Q1` | 188 | 131 | `1.435` | `0.378` | `0.433` | `0.415` | `0.439` | `0.355` |
| `2023Q2` | 200 | 128 | `1.562` | `0.435` | `0.442` | `0.378` | `0.446` | `0.347` |
| `2023Q3` | 175 | 124 | `1.411` | `0.516` | `0.431` | `0.435` | `0.431` | `0.340` |
| `2023Q4` | 177 | 126 | `1.405` | `0.483` | `0.431` | `0.516` | `0.433` | `0.332` |
| `2024Q1` | 290 | 122 | `2.377` | `0.497` | `0.497` | `0.483` | `0.500` | `0.324` |
| `2024Q2` | 297 | 124 | `2.395` | `0.437` | `0.498` | `0.497` | `0.504` | `0.317` |
| `2024Q3` | 255 | 122 | `2.090` | `0.449` | `0.478` | `0.437` | `0.479` | `0.309` |
| `2024Q4` | 274 | 132 | `2.076` | `0.473` | `0.477` | `0.449` | `0.491` | `0.302` |
| `2025Q1` | 315 | 132 | `2.386` | `0.380` | `0.498` | `0.473` | `0.515` | `0.294` |
| `2025Q2` | 182 | 136 | `1.338` | `0.457` | `0.426` | `0.380` | `0.436` | `0.286` |
| `2025Q3` | 182 | 135 | `1.348` | `0.469` | `0.427` | `0.457` | `0.436` | `0.279` |
| `2025Q4` | 191 | 143 | `1.336` | `0.383` | `0.426` | `0.469` | `0.441` | `0.271` |
| `2026Q1` | 209 | 145 | `1.441` | `0.367` | `0.433` | `0.383` | `0.452` | `0.264` |
| `2026Q2` | 235 | 142 | `1.655` | `0.439` | `0.448` | `0.367` | `0.467` | `0.256` |

(All cells are 3-decimal display approximations of the exact `"p/q"` values in `results/summary.json`.)

---

## 4. Confounder, Selection & Data-Hygiene Diagnostics (Primary 3 Teams)

- **Migrated legacy negative-window rows (`deadline < date(time)`):**
  - `requests_neg_deadline_all_years = 61` (across `2013-10..2026Q2`, including migrated records such as `id=126` where `time=2016-01-01`, `deadline=2012-01-17`).
  - `assignments_dropped_neg_deadline = 22` inside `2015Q1–2026Q2` (`21` in Train: `14` in `2015`, `5` in `2016`, `1` in `2017`, `1` in `2020`; `1` in Held-out: `2026Q2`).
  - Secondary 8-team cohort: `requests_neg_deadline_all_years = 64`, `assignments_dropped_neg_deadline = 2`.
- **Missingness & censoring:** `orphan_assignments_skipped = 0`, `requests_missing_deadline_all_years = 0`, `assignments_dropped_missing_deadline = 0`, `assignments_dropped_completed_missing_ts = 0`. Only `1` assignment in `2025` and `0` in `2026H1` remain in `assigned` state.
- **Policy SLA window stability:** Yearly median `date(deadline) - date(time)` is **`13/1` days** in `2015` and a rock-steady **`14/1` days** every year from `2016` through `2026` (no SLA leniency drift).

| Year | `K_t` | `C_t` min–max | Linked Assign. | Mult (`assign/K`) | `completed` | `no-response` | `rejected` | `withdrawn` | `overtaken` | `assigned` | `neg_dl` drops |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2015 | 1,181 | 118–126 | 1,173 | 0.99 | 884 | 228 | 20 | 40 | 1 | 0 | 14 |
| 2016 | 1,128 | 118–124 | 1,058 | 0.94 | 800 | 186 | 25 | 35 | 12 | 0 | 5 |
| 2017 | 1,279 | 116–130 | 976 | 0.76 | 752 | 139 | 32 | 35 | 15 | 0 | 1 |
| 2018 | 1,218 | 119–124 | 880 | 0.72 | 642 | 178 | 39 | 18 | 3 | 0 | 0 |
| 2019 | 967 | 122–127 | 731 | 0.76 | 517 | 159 | 28 | 23 | 0 | 0 | 0 |
| 2020 | 895 | 117–121 | 641 | 0.72 | 449 | 83 | 20 | 88 | 0 | 0 | 1 |
| 2021 | 733 | 115–115 | 560 | 0.76 | 360 | 82 | 26 | 90 | 0 | 0 | 0 |
| 2022 | 803 | 112–121 | 609 | 0.76 | 399 | 71 | 29 | 110 | 0 | 0 | 0 |
| 2023 | 740 | 124–131 | 570 | 0.77 | 385 | 52 | 28 | 104 | 0 | 0 | 0 |
| 2024 | 1,116 | 122–132 | 850 | 0.76 | 625 | 134 | 41 | 49 | 0 | 0 | 0 |
| 2025 | 870 | 132–143 | 690 | 0.79 | 543 | 77 | 32 | 35 | 0 | 1 | 0 |
| 2026H1 | 444 | 142–145 | 349 | 0.79 | 270 | 35 | 18 | 25 | 0 | 0 | 1 |

## 5. Honest Limitations & Scope Boundaries

1. **Verdict is `MIXED`, not `PASS`:** `M_cap_ratio` fails `G6_sign_test` (`6/14` vs `B0_persistence`, `10/14` vs `B1_inflow_only`), and the descriptive constant forecast `B0_train_last` (`17/41`) achieves lower held-out SSE on both cohorts (`~0.038324` vs `~0.040237` primary; `~0.021626` vs `~0.026256` secondary).
2. **Pre-2017 assignment multiplicity shift:** `assignments_per_request` dropped from `0.99`/`0.94` (2015–2016) to `0.72–0.79` (2017–2026), consistent with Datatracker migration/workflow transition.
3. **`withdrawn` surge (2020–2023):** Withdrawn assignments rose from `18–40/yr` to `88–110/yr` in 2020–2023 before returning to `35–49/yr` in 2024–2025; `withdrawn` is excluded from `Y_t` denominator by frozen protocol.
4. **Reviewer email-aliasing caveat:** Datatracker exposes reviewer email URIs (`rev:<hex16>`) rather than numeric person IDs on `reviewassignment`; email changes within 4 quarters can slightly overcount `C_t`.
5. **External-world scope:** Findings apply to IETF review directorates only and do **not** establish a universal governance collapse law or generalize to unrelated socio-technical domains.
