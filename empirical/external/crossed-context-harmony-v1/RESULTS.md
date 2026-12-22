# Single-Shot Pre-Registered Results — Crossed-Context Non-Nestedness, Harmony (`和`) & Shared-Shock Collapse Wall (`CCH-V1`)

- **Benchmark ID:** `CCH-V1` (`empirical/external/crossed-context-harmony-v1/`)
- **Overall Pre-Registered Verdict (`Leg A` Primary):** **`MIXED`** (`G0 = PASS`, **`H1 = DEFEATED`**, **`H2 = MIXED`**)
- **Freeze Integrity:** Pre-scoring freeze commits [`83f2112803`] (`PROTOCOL.md` + `analyze.py` + `FREEZE-SPEC.json`) and [`935b3cad8b`] (technical `int_max_str_digits` JSON serialization fix before any score was ever computed) preceded single-shot scoring (`analyze.py --score`). Zero post-hoc edits to thresholds, splits, predictors, or portfolio weights were made after scoring.
- **Data Artifacts:** Machine-readable exact report in [`RESULTS.json`](RESULTS.json); SHA-256 locks in [`FREEZE-SPEC.json`](FREEZE-SPEC.json); protocol in [`PROTOCOL.md`](PROTOCOL.md).

---

## 1. Executive Summary — What Reality Confirmed and What It Refuted

Testing `03-harmony-music-and-living-practice.md` (§1.2-2 & §1.6 #2) and `totalSafeIffNested` on **168 sovereign countries** (`42` strictly disjoint 4-country ensembles, World Bank WDI `SL.GDP.PCAP.EM.KD`, `1992–2006` calibration $\to$ `2008–2023` held-out test, boundary `2006→2007` excluded) produced three sharp, non-trivial findings:

1. **H1 (`DEFEATED` — Past Crossed-Context Index Does Not Forecast Cross-Ensemble Future Advantage):**
   - Calibration-window `CCI_quad` (`1992–2006`) failed to predict out-of-sample cross-ensemble `和 − 同` downside-shortfall advantage in `2008–2023`: raw Spearman $\rho = -0.099238$ (`p = 0.532705`), partial Spearman controlling for marginal variance and failure rate $\rho = -0.099419$ (`p = 0.527975`).
   - Crucially, **every** calibration-window predictor failed on the same cross-sectional forecasting task — including `CCI_pair` ($\rho = -0.000083$, `p = 0.9998`), variance-only `B_pred_var` ($\rho = -0.179159$, `p = 0.2536`), failure rate `B_pred_fail` ($\rho = -0.037252$, `p = 0.8154`), mean-growth dispersion `B_pred_disp` ($\rho = -0.134592$, `p = 0.3957`), and classical Markowitz `1 − mean_cal_corr` ($\rho = +0.007536$, `p = 0.9623`).
   - **Why this changes our judgment:** `totalSafeIffNested` is a structural theorem about *actual* future crossing; it does **not** imply that *historical* non-nestedness (`1992–2006`) is stationary enough to forecast which groups will experience the largest crossing gap under genuinely new macro shocks (`2008–2023`).
2. **H1c & Portfolio Head-to-Head (`和` Strongly Beats `同` and `B_eq`, But Does NOT Beat Variance-Only `B_invvar`):**
   - Overall, diverse `和` (`he_polyphonic`) cut out-of-sample downside shortfall nearly **in half** compared to single-best historical monoculture `同` (`0.004754` vs `0.009317`, winning `30/42` ensembles, exact two-sided Wilcoxon `W+ = 723, W- = 138, p = 0.000069`), at an honest mean-growth cost of `-0.003476`/yr (`DE-30` hedging tradeoff).
   - `he_polyphonic` also significantly outperformed naive equal-weight `B_eq` (`0.004754` vs `0.005186`, `26` vs `14`, `2` ties, `p = 0.028850`) and `B_top2` (`0.006444`, `p = 0.000941`).
   - **Honest baseline boundary:** Variance-only inverse-variance risk parity (`B_invvar`) achieved the **lowest** mean shortfall (`0.004268`), lowest median shortfall (`0.003628`), highest survival (`0.757440`), and shallowest mean trough (`-0.030447`), tying `he_polyphonic` in paired rank test (`21` vs `19`, `2` ties, `p = 0.868033`). Thus, crossed-context rescue weighting is **not** uniquely superior to simple marginal-variance risk parity on this macro substrate.
3. **H2 (`MIXED` — Temporal Shared-Base Shock Wall Overwhelmingly Confirmed; Cross-Sectional Correlation Wall Confounded):**
   - **H2b (Temporal Shared-Base Shock Wall — `PASS` on all 3 criteria):** The objective top-quartile global contraction years (`2009`, `2020`, `2022`, `2023`) caused `和`'s mean shortfall to jump **5.5×** (`0.002228 → 0.012334`, `38/42` worse, exact Wilcoxon `p = 169 / 549755813888 ≈ 3.1 × 10⁻¹⁰`) and joint collapse (`g_和 < 0 ∧ g_同 < 0`) to jump **3.9×** (`13/126 = 0.103175 → 17/42 = 0.404762`, `34/42` worse, `p = 1 / 4294967296 ≈ 2.3 × 10⁻¹⁰`). In `2020` (COVID-19, `5/7 = 71.43%` of all countries contracting), **`36/42` (`6/7 = 85.71%`) of `和` ensembles contracted** (alongside `27/42` for `同`, `27/42` joint collapse) — directly confirming §1.6 #2.
   - **H2a (Cross-Ensemble Correlation Wall — `FAIL`):** Across the `42` ensembles, held-out mean pairwise correlation `test_mean_corr` showed only a weak, non-significant positive correlation with `he_shortfall` ($\rho = +0.182164$, `p = 0.247518`) and null correlation with `joint_collapse` ($\rho = -0.040389$, `p = 0.797772`). Cross-sectionally, tightly correlated high-income peer clusters (e.g., Western Europe) also have lower baseline contraction severity than volatile frontier-market clusters, confounding cross-sectional correlation with baseline stability.

---

## 2. Gate-by-Gate Audit Table (`Leg A`, Primary Verdict-Gating)

| Gate / Criterion | Metric & Exact / Decimal Value | Threshold | Status |
|---|---|---|---|
| **G0** Data Adequacy | `n_ensembles = 42`, `distinct(CCI_quad) = 30`, `n(D_mono > 0) = 39` | `42`, `≥ 10`, `≥ 20` | **PASS** |
| **H1a** Raw `CCI_quad` → $\Delta D(\text{和}, \text{同})$ | Spearman $\rho = -0.099238$, `p = 53271/100001` (`0.532705`) | $\rho > 0, p < 0.05$ | **FAIL** |
| **H1b** Partial `CCI_quad` (`| B_pred_var, B_pred_fail`) | Partial $\rho = -0.099419$, `p = 52798/100001` (`0.527975`) | $\rho > 0, p < 0.05$ | **FAIL** |
| **H1c** Overall `和` beats `同` ($\Delta D > 0$) | `30/42` wins (`11` losses, `1` tie), mean `+0.004563`, med `+0.003186`, exact Wilcoxon `p = 37906537/549755813888` (`0.000069`) | `W+ > W-`, med `> 0`, `p < 0.05` | **PASS** |
| **H1-pred-beat** `CCI_quad` beats `B_pred_var` & `B_pred_disp` | `-0.099238 > max(-0.179159, -0.134592)` (both negative/null) | strict inequality | **PASS** (vacuous—all negative) |
| **`H1` Verdict** | `H1a` FAIL & `H1b` FAIL | — | **`DEFEATED`** |
| **H2a-1** `test_mean_corr` → `D_test(和)` | Spearman $\rho = +0.182164$, `p = 24752/100001` (`0.247518`) | $\rho > 0, p < 0.05$ | **FAIL** |
| **H2a-2** `test_mean_corr` → `JointCollapse` | Spearman $\rho = -0.040389$, `p = 79778/100001` (`0.797772`) | $\rho > 0, p < 0.05$ | **FAIL** |
| **H2b-1** Shock vs Normal `D(和)` (`[2009,2020,2022,2023]` vs rest) | `0.012334` vs `0.002228` (`38` up, `2` down, `2` ties), exact Wilcoxon `W+ = 804, W- = 16`, `p = 169/549755813888` (`0.000000`) | `W+ > W-, p < 0.05` | **PASS** |
| **H2b-2** Shock vs Normal `JointCollapse` | `17/42` (`0.404762`) vs `13/126` (`0.103175`) (`34` up, `1` down, `7` ties), exact Wilcoxon `W+ = 628, W- = 2`, `p = 1/4294967296` (`0.000000`) | `W+ > W-, p < 0.05` | **PASS** |
| **H2b-3** Worst shock year (`2020`) `和` collapse | **`36/42` (`6/7 = 0.857143`)** `和` ensembles contract (`27/42` `同`, `27/42` joint) | `≥ 21/42` (`≥ 50%`) | **PASS** |
| **`H2` Verdict** | `H2b` ALL PASS, `H2a` BOTH FAIL | — | **`MIXED`** |
| **Overall Verdict** | `G0 = PASS`, `H1 = DEFEATED`, `H2 = MIXED` | — | **`MIXED`** |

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

| Comparison | `和` Wins / Rival Wins / Ties | Mean $\Delta D$ | Median $\Delta D$ | Exact Wilcoxon $W^+ / W^-$ | Exact Two-Sided $p$ | Honest Reading |
|---|---:|---:|---:|---:|---:|---|
| `和` vs `同` (`mono_best_hist`) | `30 / 11 / 1` | `+0.004563` | `+0.003186` | `723 / 138` | `0.000069` | `和` strongly beats monoculture |
| `和` vs `B_top2` | `28 / 12 / 2` | `+0.001690` | `+0.001248` | `649 / 171` | `0.000941` | `和` strongly beats top-2 |
| `和` vs `B_eq` (equal-weight) | `26 / 14 / 2` | `+0.000432` | `+0.000200` | `572 / 248` | `0.028850` | `和` beats equal-weight |
| `和` vs `B_invvar` (variance-only) | `21 / 19 / 2` | `-0.000486` | `+0.000015` | `397 / 423` | `0.868033` | **No edge over variance-only** (`B_invvar` lower mean) |

### 3.3 Rival Predictors & Subgroup Diagnostics for $\Delta D(\text{和}, \text{同})$

| Calibration Predictor (`1992–2006`) / Diagnostic | Spearman $\rho$ | Two-Sided Perm $p$ (`B = 100,000`) |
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
  - `CCI_quad` vs $\Delta D$: Spearman $\rho = +0.463042$, `p = 1632/9091` (`0.179518`, positive direction, underpowered at $N = 10$ overlapping pairs).
  - `test_corr` vs `he_shortfall`: Spearman $\rho = +0.515152$, `p = 13349/100001` (`0.133489`); `test_corr` vs `joint_collapse`: $\rho = +0.214087$, `p = 0.563334`.
  - **Heatwave shared-shock wall (`2018→2019` / `2019→2021`):** `6/10` `和` stock pairs contracted during the Bering Sea marine heatwave transitions.

---

## 5. Verification & Deterministic Replay

```bash
python3 -B -O empirical/external/crossed-context-harmony-v1/analyze.py --check
python3 -B -m unittest discover -s empirical/external/crossed-context-harmony-v1 -p "test_*.py" -v
```
