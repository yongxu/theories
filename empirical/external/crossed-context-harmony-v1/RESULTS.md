# Single-Shot Pre-Registered Results — Crossed-Context Non-Nestedness, Harmony (`和`) & Shared-Shock Collapse Wall (`CCH-V1`)

- **Benchmark ID:** `CCH-V1` (`empirical/external/crossed-context-harmony-v1/`)
- **Headline Finding:** **`H1 = DEFEATED`, `H2a = FAIL`** (overall protocol-computed verdict: **`MIXED`** solely because the descriptive/endogenous temporal check `H2b` passed under `PROTOCOL.md:130`; `G0 = PASS`).
- **Freeze & Execution Integrity (Full Disclosure):**
  - Freeze commit [`83f2112803`] locked `PROTOCOL.md`, `analyze.py`, and verbatim frozen public inputs in `FREEZE-SPEC.json`.
  - **Aborted first run disclosed:** The first invocation of `analyze.py --score` aborted with a Python 3.11+ `ValueError` (`int_max_str_digits`) inside `frac_record` (old `analyze.py:~798`) after `Leg A` H1 statistics had been computed in memory; **zero scores were displayed, logged, or written to disk**. Commit [`935b3cad8b`] changed only `frac_record` JSON serialization and re-locked `FREEZE-SPEC.json`. Scoring then completed **once** (`78b7e85c07`) with zero subsequent edits to any frozen file (`PROTOCOL.md`, `analyze.py`, `FREEZE-SPEC.json`).
- **Data Artifacts:** Machine-readable report in [`RESULTS.json`](RESULTS.json) (storing exact `numerator/denominator` strings up to 256-bit numerators/denominators, and exact bit-lengths plus 12-digit rounded `Decimal` quotients for larger multi-ensemble aggregate fractions); SHA-256 locks in [`FREEZE-SPEC.json`](FREEZE-SPEC.json); frozen protocol in [`PROTOCOL.md`](PROTOCOL.md).

---

## 1. Executive Summary — `H1 DEFEATED`, `H2a FAIL`, Ordinary Diversification Reproduces the Gain

Evaluating `CCH-V1` on **168 World Bank WDI regional economies** (`42` strictly disjoint 4-economy ensembles, `SL.GDP.PCAP.EM.KD`, `1992–2006` calibration $\to$ `2008–2023` held-out test, boundary `2006→2007` excluded) produced three clear negative/boundary conclusions:

1. **H1 (`DEFEATED` — Calibration `CCI_quad` Fails to Predict Future Cross-Ensemble `和 − 同` Advantage):**
   - Calibration-window `CCI_quad` (`1992–2006`) showed no positive association with held-out `2008–2023` cross-ensemble `和 − 同` downside-shortfall advantage: raw Spearman $\rho = -0.099238$ (nominal two-sided permutation `p = 0.532705`), partial Spearman controlling for `B_pred_var` and `B_pred_fail` $\rho = -0.099419$ (`p = 0.527975`).
   - Every rival calibration-window predictor failed on the same task: `CCI_pair` ($\rho = -0.000083$, `p = 0.9998`), variance-only `B_pred_var` ($\rho = -0.179159$, `p = 0.2536`), failure rate `B_pred_fail` ($\rho = -0.037252$, `p = 0.8154`), mean-growth dispersion `B_pred_disp` ($\rho = -0.134592$, `p = 0.3957`), and classical `1 − mean_cal_corr` ($\rho = +0.007536$, `p = 0.9623`).
   - **Theory-to-test boundary:** `Dao.Core.Structure.OrderAndCycles.totalSafeIffNested` is a static theorem about a liveness-preserving total preorder with no temporal split; it does **not** directly license forecasting future cross-ensemble shortfall gaps from past crossing density, and `同` here selects the top calibration *mean-growth* economy rather than a liveness-dominating order. Whether `H1`'s failure stems from macro non-stationarity between `1992–2006` and `2008–2023` (i.e. new crossing patterns in `2008–2023`) is an **untested post-hoc conjecture** because held-out test-window `CCI_quad` was not computed.
2. **Ordinary Diversification Reproduces the Gain Over `同` (`PROTOCOL.md:113` Mandatory Disclosure):**
   - While `he_polyphonic` (`0.004754`) reduced held-out downside shortfall relative to `同` (`mono_best_hist`, `0.009317`, `30/42` wins, nominal exact Wilcoxon `p = 0.000069`, at a `-0.003476`/yr mean-growth cost), **descriptively, ordinary diversification without crossed-context rescue weighting matches or exceeds that shortfall reduction on summary statistics** (note: `B_invvar` and `B_eq` were paired-tested against `he_polyphonic`, not directly Wilcoxon-tested against `同`):
     - Variance-only risk parity **`B_invvar`** achieved the lowest mean shortfall (`0.004268`), lowest median shortfall (`0.003628`), highest survival (`0.757440`), and shallowest mean trough (`-0.030447`), tying `he_polyphonic` on paired ranks (`21` vs `19`, `2` ties, nominal `p = 0.868033`).
     - Naive equal-weight **`B_eq`** (`0.005186`) alone captured **`90.5%`** (`0.004131 / 0.004563`) of `he_polyphonic`'s mean shortfall reduction over `同`; the nominal `p = 0.028850` edge of `he_polyphonic` over `B_eq` rises to **`≈ 0.058`** under a 4-test Holm correction across the 4 head-to-head comparisons (not significant after multiplicity adjustment).
   - **Objective mismatch on `同`:** `mono_best_hist` (`同`) is selected to maximize calibration *mean growth* rather than shortfall; selection on mean growth may favor more volatile economies (untested).
3. **H2 (`MIXED` Only via Endogenous Descriptive Check `H2b`; Cross-Sectional `H2a` FAILED):**
   - **H2a (Cross-Ensemble Correlation Wall — `FAIL`):** Across the `42` ensembles, held-out mean pairwise correlation `test_mean_corr` did not significantly predict `he_shortfall` ($\rho = +0.182164$, nominal `p = 0.247518`) or `joint_collapse` ($\rho = -0.040389$, nominal `p = 0.797772`). Whether this null reflects cross-sectional confounding between pairwise correlation and baseline macroeconomic stability (e.g., stable high-income clusters) is an **untested post-hoc conjecture**.
   - **H2b (Descriptive Endogenous Sanity Check — NOT Independent Causal Evidence):** Under the frozen protocol, the top-quartile global contraction years (`[2009, 2020, 2022, 2023]`) are defined directly from the contraction fraction of the **same 168 economies** (`analyze.py:593-613`); checking whether 4-economy blends of those same economies also contracted more in those years is structurally coupled / close to circular (only the selection rule was preregistered, not the years), and `03-harmony-music-and-living-practice.md` §1.6 #2 concerns `slack`, which is not measured here. Descriptively, in those 4 years vs the remaining 12 years, `和` mean shortfall was `0.012334` vs `0.002228` (`38/42`, nominal Wilcoxon `p = 169/549755813888`) and joint collapse was `17/42` (`0.404762`) vs `13/126` (`0.103175`) (`34/42`, nominal `p = 1/4294967296`). In `2020` (`5/7 = 71.43%` of all 168 economies contracting), **`和` contracted in `36/42` (`85.71%`) ensembles versus `27/42` (`64.29%`) for `同`** (`27/42` joint collapse) — descriptively, `和` contracted more often than `同` in `2020`.

---

## 2. Gate-by-Gate Audit Table (`Leg A`, Primary Verdict-Gating)

> **Dependence note on p-values:** All `42` ensembles share the same `16` held-out calendar years (`2008–2023`) and common global shocks, so paired Wilcoxon and permutation p-values below are **nominal diagnostics under cross-sectional temporal dependence** (for `H2b`, effectively comparing `4` shock years against `12` non-shock years rather than `42` independent temporal draws).

| Gate / Criterion | Metric & Exact / Decimal Value | Threshold | Status |
|---|---|---|---|
| **G0** Data Adequacy | `n_ensembles = 42`, `distinct(CCI_quad) = 30`, `n(D_mono > 0) = 39` | `42`, `≥ 10`, `≥ 20` | **PASS** |
| **H1a** Raw `CCI_quad` → $\Delta D(\text{和}, \text{同})$ | Spearman $\rho = -0.099238$, nominal `p = 53271/100001` (`0.532705`) | $\rho > 0, p < 0.05$ | **FAIL** |
| **H1b** Partial `CCI_quad` (`| B_pred_var, B_pred_fail`) | Partial $\rho = -0.099419$, nominal `p = 52798/100001` (`0.527975`) | $\rho > 0, p < 0.05$ | **FAIL** |
| **H1c** Overall `和` beats `同` ($\Delta D > 0$) | `30/42` wins (`11` losses, `1` tie), mean `+0.004563`, med `+0.003186`, nominal exact Wilcoxon `p = 37906537/549755813888` (`0.000069`) | `W+ > W-`, med `> 0`, `p < 0.05` | **PASS** (descriptively matched/exceeded by `B_invvar` & `B_eq` on summary shortfall; neither was Wilcoxon-tested directly vs `同`) |
| **H1-pred-beat** `CCI_quad` beats `B_pred_var` & `B_pred_disp` | `-0.099238 > max(-0.179159, -0.134592)` (all negative/null) | strict inequality | **PASS** (vacuous—all negative) |
| **`H1` Verdict** | `H1a` FAIL & `H1b` FAIL | — | **`DEFEATED`** |
| **H2a-1** `test_mean_corr` → `D_test(和)` | Spearman $\rho = +0.182164$, nominal `p = 24752/100001` (`0.247518`) | $\rho > 0, p < 0.05$ | **FAIL** |
| **H2a-2** `test_mean_corr` → `JointCollapse` | Spearman $\rho = -0.040389$, nominal `p = 79778/100001` (`0.797772`) | $\rho > 0, p < 0.05$ | **FAIL** |
| **H2b-1** Shock vs Normal `D(和)` (`[2009,2020,2022,2023]` vs rest; endogenous) | `0.012334` vs `0.002228` (`38` up, `2` down, `2` ties), nominal Wilcoxon `W+ = 804, W- = 16`, `p = 169/549755813888` (`0.000000`) | `W+ > W-, p < 0.05` | **PASS** (descriptive sanity check) |
| **H2b-2** Shock vs Normal `JointCollapse` (endogenous) | `17/42` (`0.404762`) vs `13/126` (`0.103175`) (`34` up, `1` down, `7` ties), nominal Wilcoxon `W+ = 628, W- = 2`, `p = 1/4294967296` (`0.000000`) | `W+ > W-, p < 0.05` | **PASS** (descriptive sanity check) |
| **H2b-3** Worst shock year (`2020`) `和` contraction | **`36/42` (`6/7 = 0.857143`)** `和` ensembles contract (more than `同`'s `27/42`; `27/42` joint) | `≥ 21/42` (`≥ 50%`) | **PASS** (descriptive sanity check) |
| **`H2` Verdict** | `H2a` BOTH FAIL; `H2b` PASS (endogenous rule) | — | **`MIXED`** |
| **Overall Verdict** | `G0 = PASS`, `H1 = DEFEATED`, `H2 = MIXED` (`H1 DEFEATED, H2a FAIL`) | — | **`MIXED`** |

---

## 3. Out-of-Sample Portfolio Comparison & Head-to-Head Tests (`2008–2023`, `42` Disjoint Ensembles)

### 3.1 Portfolio Summary Across All `42` Ensembles

| Portfolio (Weights Frozen on `1992–2006`) | Mean Shortfall $D_{\text{test}}$ (↓ better) | Median Shortfall $D_{\text{test}}$ (↓ better) | Mean Survival Rate $S_{\text{test}}$ (↑ better) | Mean Worst-Year Trough $M_{\text{test}}$ (↑ better) |
|---|---:|---:|---:|---:|
| **`B_invvar`** (Variance-only risk parity) | **`0.004268`** | **`0.003628`** | **`0.757440`** | **`-0.030447`** |
| **`和` (`he_polyphonic`)** (Crossed-context rescue + floor cap) | `0.004754` | `0.003784` | `0.755952` | `-0.035669` |
| **`B_eq`** (Naive equal-weight `1/4`) | `0.005186` | `0.004046` | `0.751488` | `-0.038071` |
| **`B_top2`** (Top-2 historical `1/2, 1/2`) | `0.006444` | `0.004317` | `0.735119` | `-0.046252` |
| **`同` (`mono_best_hist`)** (Single-best historical monoculture) | `0.009317` | `0.006833` | `0.711310` | `-0.059835` |

### 3.2 Paired Exact Wilcoxon Head-to-Head (`和` vs Each Rival on Shortfall Reduction $D_{\text{rival}} - D_{\text{和}}$)

| Comparison | `和` Wins / Rival Wins / Ties | Mean $\Delta D$ | Median $\Delta D$ | Exact Wilcoxon $W^+ / W^-$ | Nominal Two-Sided $p$ | Honest Reading |
|---|---:|---:|---:|---:|---:|---|
| `和` vs `同` (`mono_best_hist`) | `30 / 11 / 1` | `+0.004563` | `+0.003186` | `723 / 138` | `0.000069` | Beats mean-selected monoculture (descriptively, `B_invvar` & `B_eq` also have much lower mean/median shortfall than `同`, though not directly Wilcoxon-tested vs `同`) |
| `和` vs `B_top2` | `28 / 12 / 2` | `+0.001690` | `+0.001248` | `649 / 171` | `0.000941` | Beats top-2 historical |
| `和` vs `B_eq` (equal-weight) | `26 / 14 / 2` | `+0.000432` | `+0.000200` | `572 / 248` | `0.028850` | Small edge (`≈ 0.058` Holm-adjusted across 4 tests; `B_eq` captures `90.5%` of `和`'s gain over `同`) |
| `和` vs `B_invvar` (variance-only) | `21 / 19 / 2` | `-0.000486` | `+0.000015` | `397 / 423` | `0.868033` | **No edge over variance-only** (`B_invvar` lower mean & median shortfall) |

### 3.3 Rival Predictors & Subgroup Diagnostics for $\Delta D(\text{和}, \text{同})$

| Calibration Predictor (`1992–2006`) / Diagnostic | Spearman $\rho$ | Nominal Two-Sided Perm $p$ (`B = 100,000`) |
|---|---:|---:|
| **`CCI_quad` (Primary theory predictor)** | `-0.099238` | `0.532705` |
| `CCI_quad` partial (`\| B_pred_var, B_pred_fail`) | `-0.099419` | `0.527975` |
| `CCI_quad` partial (`\| B_pred_var, B_pred_fail, stratum`) | `-0.105971` | `0.503745` |
| `CCI_quad` within-stratum (`21` ensembles) | `+0.079948` | `0.728193` |
| `CCI_quad` cross-stratum (`21` ensembles) | `-0.217165` | `0.341677` |
| `CCI_quad` vs secondary $\Delta S$ (survival rate) | `-0.172906` | `0.273187` |
| `CCI_quad` vs secondary $\Delta M$ (worst trough) | `-0.031458` | `0.841052` |
| `CCI_quad` vs `D(同) − D(B_eq)` | `-0.178044` | `0.259967` |
| `CCI_pair` (binary crossed-pair fraction) | `-0.000083` | `0.999820` |
| `B_pred_var` (mean calibration variance) | `-0.179159` | `0.253597` |
| `B_pred_fail` (mean calibration failure rate) | `-0.037252` | `0.815362` |
| `B_pred_disp` (cross-unit mean-growth dispersion) | `-0.134592` | `0.395736` |
| `B_pred_invcorr` (`1 − mean_cal_corr`, classical Markowitz) | `+0.007536` | `0.962340` |

---

## 4. Secondary Non-Gating Ecological Cross-Check (`Leg B` — NOAA EBS Crab Panel)

- **Standing:** `NON_GATING_SECONDARY_ECOLOGICAL` (does not alter `Leg A` verdict).
- **Eligible stocks (`val > 0` across all 16 survey years `2010–2026`, excl. cancelled `2020`):** `5` stocks (`BBRKC`, `EBS_SNOW_CRAB`, `EBS_TANNER_CRAB`, `PIRKC`, `SMBKC`; `PIBKC` excluded by the `val > 0` rule because its `2024` survey mature biomass equals `0`), yielding `10` overlapping pairs.
- **Results (`2011–2017` cal $\to$ `2018–2026` test):**
  - Mean `和 − 同` shortfall reduction $\Delta D = +0.049792$ (`+4.98` pp/transition).
  - `CCI_quad` vs $\Delta D$: Spearman $\rho = +0.463042$, nominal `p = 1632/9091` (`0.179518`, positive direction, underpowered at $N = 10$ overlapping pairs).
  - `test_corr` vs `he_shortfall`: Spearman $\rho = +0.515152$, nominal `p = 13349/100001` (`0.133489`); `test_corr` vs `joint_collapse`: $\rho = +0.214087$, nominal `p = 0.563334`.
  - **Heatwave shared-shock transitions (`2018→2019` / `2019→2021`):** `6/10` `和` stock pairs contracted during the Bering Sea marine heatwave transitions.

---

## 5. Methodology Disclosures & Errata (Post-Freeze Record; Frozen Files Unmodified)

1. **Universe wording (`"168 sovereign countries"` in frozen `PROTOCOL.md`):** Eligibility selected all World Bank WDI entities with non-empty `Region` and complete `1991–2023` positive values (`168` entities). This includes non-sovereign territories such as `HKG` (Hong Kong SAR, China); accurately described as `168` World Bank regional economies.
2. **Future-completeness eligibility & metadata vintage:** Requiring complete `1991–2023` reporting conditions sample membership on post-`2006` data availability (reporting survivorship), and `IncomeGroup` reflects the current-vintage World Bank WDI metadata table rather than historical `2006` classifications.
3. **Boundary-straddling `within`-stratum chunks:** Chunking the `(Region, IncomeGroup, Code)`-sorted `W` pool into contiguous blocks of `4` produces boundary-straddling blocks that are not regionally/income homogeneous (e.g., `W_02`: `WSM, AUT, BEL, BGR`; `W_12`: `SUR, VCT, ARE, BHR`).
4. **Partial Spearman permutation detail (`H1b`):** Frozen `PROTOCOL.md` referred to `H1b` as "Freedman–Lane"; in `analyze.py`, `partial_spearman_with_perm` shuffles the OLS-residualized `e_X` vector against `e_Y` without re-residualizing permuted `e_X` (immaterial at observed $\rho = -0.0994, p = 0.5280$).

---

## 6. Verification & Deterministic Replay

```bash
python3 -B -O empirical/external/crossed-context-harmony-v1/analyze.py --check
python3 -B -m unittest discover -s empirical/external/crossed-context-harmony-v1 -p "test_*.py" -v
```
