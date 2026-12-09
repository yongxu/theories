# `EMP1-E3 v2` Results — Exploratory Diagnostic (`SCR` / `Pupil`) + Pre-Registered Blind (`FPS` / `RAT` / `Zenodo 5014942`)

> **Cost & Hardware:** `\$0.00 USD` (pure Python stdlib CPU run).  
> **Firewalls:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`) · `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`).  
> **Artifacts:** [`eval_e3_v2.py`](eval_e3_v2.py) · [`PROTOCOL.md`](PROTOCOL.md) · [`FREEZE-SPEC.json`](FREEZE-SPEC.json) · [`results/e3_v2_report.json`](results/e3_v2_report.json) · [`results/daoli_trajectory_ledger.json`](results/daoli_trajectory_ledger.json)

---

## Part A — `EXPLORATORY_DIAGNOSTIC` (Non-Blind, Explains Wave 1 `0/5 DEFEATED`)

> **Strictly non-blind diagnostic over Wave 1 opened datasets.** Zero blind claims issued from Part A.

1. **`E3a` (`Zenodo 5648055` SCR) — Why Differential `CS+ - CS-` Turned Negative (`-0.056497`):**
   - On `CS+` alone, `REIN` did show a positive rebound relative to late extinction (`cs_plus_only_reinstatement_shift = +0.090542`), **but `CS-` jumped even more (`cs_minus_only_reinstatement_shift = +0.143808`)** — a non-associative US arousal generalization spike across both cues that pushed differential `CS+ - CS-` negative.
   - Stratifying by mood-induction group (`exp_grou`): negative mood induction (`exp_grou=1`, `n=31`) showed `+0.01762` positive differential revival, whereas neutral mood (`exp_grou=2`, `n=31`) showed `-0.128791`.
   - Phase means (`CS+`, `CS-`, `diff`): `ACQ (+0.1507, -0.0907, +0.2415)` → `EX (+0.1120, +0.1270, -0.0150)` → `REIN (-0.1138, -0.1587, +0.0449)` → `REEX (-0.1279, -0.1471, +0.0192)`.

2. **`E3b` (`Adalearn Pupil`, `N=28` subjects, SHA-256 verified against Wave 1) — Full-Epoch Latency & Baseline Inversion:**
   - Across all `5` contiguous windows covering `[-0.25s, +1.40s]`, causal fixed-hazard `u_unexp` held-out pupil correlation stayed negative throughout, peaking in `[0.68s, 1.03s]` (`r = -0.061049`):
     - `w0_pre [-0.25s, 0.00s]`: `-0.008963`
     - `w1_early [0.00s, 0.30s]`: `-0.013847`
     - `w2_mid [0.30s, 0.67s]`: `-0.039122`
     - `w3_midlate [0.68s, 1.03s]`: **`-0.061049`**
     - `w4_late [1.05s, 1.40s]`: `-0.044677`
     - `late_minus_pre`: `-0.044684`
   - By contrast, `|RPE|` (`abs_rpe`) transitioned from `-0.017356` (`0–300ms`) to `+0.014081` (`1050–1400ms`), confirming that our causal `h=0.03` run-length change-point posterior (`u_unexp`) exhibits systematic inverse correlation with baseline-corrected pupil trace rather than latency cutoff.

---

## Part B — `PRE_REGISTERED_BLIND` (`0 PASS`, `4 DEFEATED`, `1 VOID`)

| Hypothesis ID | Blind Dataset | Measured Outcome | Pre-Registered Verdict |
|---|---|---|---:|
| **`E3v2_FPS_H1_reinstatement_revival_present`** | `Zenodo 5648055` (`FPS`, `N=59`, `ACQ+EX -> REIN+REEX`) | `mean_reinstatement_revival = +0.057105`, `p = 0.358964` | **`DEFEATED`** |
| **`E3v2_FPS_H2_dual_trace_beats_single_rw`** | `Zenodo 5648055` (`FPS`, `N=59`) | `M_DualTrace RMSE 1.138627` vs `R1_SingleRW 1.124005` (`adv = -0.014623`, `p = 0.929207`) | **`DEFEATED`** |
| **`E3v2_RAT_H1_reinstatement_revival_present`** | `Zenodo 5648055` (`RAT`, US-expectancy ratings) | `n_subjects_evaluated = 0` (`REEX` has only `1` trial/subject, below pre-registered `len(reex) >= 2` floor) | **`DEFEATED`** |
| **`E3v2_RAT_H2_dual_trace_beats_single_rw`** | `Zenodo 5648055` (`RAT`) | `n_subjects_evaluated = 0` (same cause; preserved verbatim) | **`DEFEATED`** |
| **`E3v2_RECON_H1_extinction_shows_more_return_than_reconsolidation`** | `Zenodo 5014942` (`CC0-1.0`, `Data.zip`, `40` members) | Archive contains SPM `.hdr`/`.img` neuroimaging, `.docx`, and `.xlsx` (`Data/SCRdataAndGroup/SCRdataAndGroup.xlsx`) with zero stdlib-parseable CSV/TSV/TXT tables | **`VOID`** |

- **`daoli` Audit (`daoli_trajectory_ledger.json`):** `P_E3V2_BLIND_STREAM` (`4` observations, `e_value = 1`, `max_e = 1 < 20`), `ARCH_ENFORCED = 1`, `UNREFUTED_WITH_SLACK = 1`, `CONE_UNREFUTABLE_BLIND_SPOT = 1`, `overall_certification = "NEVER_CERTIFIED_BY_FINITE_LOGS"`.

---

## Reproduction

```bash
EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest experiments/emp1-e3-v2-diagnostic/test_e3_v2.py -v
```
