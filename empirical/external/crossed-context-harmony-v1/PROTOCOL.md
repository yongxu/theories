# Pre-Registered Empirical Protocol — Crossed-Context Non-Nestedness, Harmony (`和`) Advantage & Shared-Shock Collapse Wall (`CCH-V1`)

- **Benchmark ID:** `CCH-V1` (`empirical/external/crossed-context-harmony-v1/`)
- **Status:** Pre-analysis registration frozen and committed BEFORE scoring (`FREEZE-SPEC.json` locks `PROTOCOL.md`, `analyze.py`, and verbatim frozen public inputs). This is a pre-registered out-of-time evaluation on retrospective public datasets already committed in the repository, **not** a newly collected prospective clinical trial.
- **Formal & Design Anchors:**
  - [`totalRefutesCrossedRelations` & `totalSafeIffNested`](../../../formal/Dao/Core/Structure/OrderAndCycles.lean#L57-L78) (`#[]` zero-axiom spine): a safe cross-context total preorder (`同`) exists **if and only if** contextual liveness profiles are linearly nested (`NestedProfiles`).
  - [`03-harmony-music-and-living-practice.md`](../../../docs/design/operator-fiber-full-picture/03-harmony-music-and-living-practice.md) §1.2–§1.6:
    - §1.2-2: `同` is not wrong everywhere; it fails precisely where contexts cross, so the survival advantage of polyphonic/diverse `和` should scale with the degree of **non-nestedness** (crossed contexts).
    - §1.6 #2 (Honest Collapse Wall): `和` is not unconditionally immune; when a shared-base shock correlates across voices beyond available slack, `和` collapses alongside `同`.
  - [`MultiAgentCoSelection.lean`](../../../formal/Dao/Alignment/Theory/MultiAgentCoSelection.lean) Part III (`Q15`, `DE-30` two-sided separation).
- **Arithmetic & Reproducibility Discipline:**
  - Pure Python 3 standard library only (`0` third-party dependencies).
  - Exact `int` / `Fraction` arithmetic for all growth rates, crossed-context witness densities, portfolio weights, shortfall/survival/trough metrics, exact Wilcoxon signed-rank p-values, and exact integer permutation comparisons.
  - Deterministic 50-digit `Decimal` arithmetic (`ROUND_HALF_EVEN`) solely for square roots in Pearson/Spearman correlation reporting and human-readable decimal formatting.
  - Zero bare `assert`s. Offline deterministic replay via `python3 -B -O analyze.py --check`.

---

## 1. Frozen Public Substrates (Read-Only, Zero Downloads)

### 1.1 Primary Verdict-Gating Substrate (`Leg A` — Global Macro Productivity Panel)
- **Source:** World Bank WDI `SL.GDP.PCAP.EM.KD` (*GDP per person employed, constant 2021 PPP $*), verbatim frozen ZIP already committed at [`../../human/q5-bearer-return-v1/data/wb_SL_GDP_PCAP_EM_KD_raw.zip`](../../human/q5-bearer-return-v1/data/wb_SL_GDP_PCAP_EM_KD_raw.zip).
- **Prior repo exposure disclosed:** `q5-bearer-return-v1` used 57 countries in `2004–2023` to test aggregate-productivity vs ILO labour-share prefix blindness. The full 168-country `1991–2023` panel has **never** been used for crossed-context non-nestedness (`CCI`), multi-country portfolio construction, or shared-shock collapse testing.
- **Value-Blind Eligibility Rule (Zero Imputation):**
  - Include every sovereign country (`Region != ""` in `Metadata_Country_API_SL.GDP.PCAP.EM.KD_DS2_en_csv_v2_15494.csv`) with complete non-empty annual values for all `33` consecutive years `1991–2023` inclusive (`N = 168` sovereign countries).
- **Strict Causal Temporal Split (Zero Shared Endpoint Levels):**
  - Annual real productivity growth for country $u$ in year $t$:
    $$g_{u, t} = \frac{Y_{u, t} - Y_{u, t-1}}{Y_{u, t-1}} \in \mathbb{Q}.$$
  - **Calibration Window $W_{\text{cal}}$:** transitions `1992–2006` (`15` annual transitions, using strictly levels `1991–2006`). ALL predictors and ALL portfolio weights are computed exclusively from $W_{\text{cal}}$.
  - **Excluded Boundary Transition:** `2006 -> 2007` is excluded from both calibration and held-out scoring so `W_cal` (`1991–2006` levels) and `W_test` (`2007–2023` levels) share **zero** observations.
  - **Held-Out Out-of-Sample Window $W_{\text{test}}$:** transitions `2008–2023` (`16` annual transitions, using levels `2007–2023`).
- **Deterministic Exogenous Partition into `42` Strictly Disjoint 4-Country Ensembles:**
  - Every eligible country (`N = 168`) appears in **exactly one** ensemble (`42 × 4 = 168`, zero overlap, zero pseudo-replication, zero outcome peeking).
  - Sort all `168` eligible countries strictly by static World Bank metadata key `(Region, IncomeGroup, Country Code)` (indices `0..167`).
  - Split into two regionally balanced halves of `84` countries each:
    - **Within-Stratum Half (`W`, 21 ensembles):** countries with `(idx // 4) % 2 == 0`, grouped into `21` contiguous blocks of `4` countries (`W_00..W_20`, peer groups sharing World Bank region and income group).
    - **Cross-Stratum Half (`X`, 21 ensembles):** countries with `(idx // 4) % 2 == 1` (`84` countries in metadata order), grouped by stride `21` (`X_j = [X[j], X[j+21], X[j+42], X[j+63]]` for `j = 0..20`, spanning distinct regions/income strata).
  - **Anti-confound guard:** In addition to the full `42`-ensemble test, we pre-register a partial rank correlation controlling for naive variance, failure rate, and a `within_vs_cross` stratum check reported transparently as a diagnostic.

### 1.2 Secondary Non-Gating Ecological Cross-Check (`Leg B` — NOAA EBS Multi-Stock Crab Panel)
- **Source:** Frozen NOAA Eastern Bering Sea Crab SAFE multi-stock series [`../../ecological/ebs-snow-crab-v1/phase2/data/ebs_crab_safe_2010_2026.csv`](../../ecological/ebs-snow-crab-v1/phase2/data/ebs_crab_safe_2010_2026.csv), `16` survey years (`2010–2026`, excluding cancelled `2020` survey).
- **Eligibility Rule (Same `val > 0` Rule as Leg A):** Total survey mature biomass `M_{s,y} = survey_mature_male_t + survey_mature_female_t` strictly positive across all `16` available survey years (`5` eligible stocks: `BBRKC`, `EBS_SNOW_CRAB`, `EBS_TANNER_CRAB`, `PIRKC`, `SMBKC`; `PIBKC` is excluded by the `val > 0` eligibility rule because its `2024` survey mature biomass equals `0`).
- **Standing:** Explicitly **`NON_GATING_SECONDARY`** (does NOT enter the primary PASS/MIXED/DEFEATED verdict) because `N = 5` eligible stocks (`10` overlapping pairs) is small and 3 of these stocks were previously analyzed retrospectively in `q10-q13-q15-coselection-v1`.
- **Series & Split:** Year-to-year percentage growth across consecutive available survey years. Calibration transitions: `2011–2017` (`7` transitions, `2010–2017` levels); boundary `2017 -> 2018` excluded; test transitions: `2018->2019`, `2019->2021`, `2021->2022`, `2022->2023`, `2023->2024`, `2024->2025`, `2025->2026` (`7` held-out transitions spanning the `2018–2019` Bering Sea marine heatwave and post-heatwave collapse). Evaluated across all `10` unordered pairs of eligible stocks.

---

## 2. Exact Operationalization of Non-Nestedness, Portfolios & Outcomes

### 2.1 Liveness Predicate (`live`) and Crossed-Context Index (`CCI`)
- **Zero-free-parameter liveness predicate:** $\mathrm{live}(t, u) \iff g_{u, t} \ge 0$ (non-contraction).
- For any unordered pair $\{a, b\} \subset G$ over calibration window $W_{\text{cal}}$:
  $$n_{a \setminus b} = \bigl|\{t \in W_{\text{cal}} : g_{a, t} \ge 0 \land g_{b, t} < 0\}\bigr|, \qquad n_{b \setminus a} = \bigl|\{t \in W_{\text{cal}} : g_{b, t} \ge 0 \land g_{a, t} < 0\}\bigr|.$$
- **Primary Theory Predictor — `CCI_quad` (Crossed-Context Witness Density):**
  $$\mathrm{CCI}_{\text{quad}}(G) = \frac{\sum_{\{a, b\} \subset G} n_{a \setminus b} \cdot n_{b \setminus a}}{\binom{|G|}{2} \cdot \binom{|W_{\text{cal}}|}{2}} \in \mathbb{Q} \cap [0, 1].$$
  - **Exact theorem correspondence (`totalSafeIffNested`):** $\mathrm{CCI}_{\text{quad}}(G) = 0 \iff \mathrm{NestedProfiles}(\mathrm{live}|_{W_{\text{cal}}, G}) \iff$ a safe total preorder (`同`) exists on $W_{\text{cal}}$. Every unit increase in the numerator counts an exact `totalRefutesCrossedRelations` witness quadruple `(a, b, c, d)` with `live c a ∧ ¬live c b ∧ live d b ∧ ¬live d a`.
- **Secondary Predictor — `CCI_pair` (Binary Crossed-Pair Fraction):**
  $$\mathrm{CCI}_{\text{pair}}(G) = \frac{|\{\{a, b\} \subset G : n_{a \setminus b} > 0 \land n_{b \setminus a} > 0\}|}{\binom{|G|}{2}} \in \mathbb{Q}.$$

### 2.2 Strong Rival Naive Predictors (Computed Strictly on $W_{\text{cal}}$)
1. **`B_pred_var` (Variance-Only):** mean marginal calibration variance $\frac{1}{|G|} \sum_{u \in G} \mathrm{Var}_{\text{cal}}(g_u)$ (population variance over $W_{\text{cal}}$).
2. **`B_pred_fail` (Mean Failure Rate):** $\frac{1}{|G|} \sum_{u \in G} \frac{1}{|W_{\text{cal}}|} \sum_{t \in W_{\text{cal}}} \mathbb{I}[g_{u, t} < 0]$ (critical confound control: ensures `CCI_quad` is not merely proxying average unit contraction frequency).
3. **`B_pred_disp` (Mean-Growth Dispersion):** variance across units of calibration mean growth $\mathrm{Var}_{u \in G}(\bar{g}_{u, \text{cal}})$.
4. **`B_pred_invcorr` (Classical Markowitz Diversification Predictor):** $1 - \bar{\rho}_{\text{cal}}(G)$, where $\bar{\rho}_{\text{cal}}(G)$ is the mean pairwise Pearson correlation of annual growth rates over $W_{\text{cal}}$ (if a unit has zero calibration variance, its pairwise correlation is set to `0`).

### 2.3 Portfolios (Weights Computed Strictly on $W_{\text{cal}}$ in Exact `Fraction`)
For every ensemble $G$:
1. **`同` (`mono_best_hist` — Single-Best Historical Monoculture):** weight `1` on the single unit $u^* \in G$ maximizing calibration mean growth $\bar{g}_{u, \text{cal}}$ (deterministic tie-break: smallest `Country Code` / `stock_id`).
2. **`B_eq` (Naive Equal-Weight / Simple Diversification):** weight $1/|G|$ on every unit $u \in G$.
3. **`B_top2` (Top-2 Historical Diversification):** weight `1/2` on each of the top 2 units by $\bar{g}_{u, \text{cal}}$ (Leg A only; identical to `B_eq` for $|G| = 2$ in Leg B).
4. **`B_invvar` (Variance-Only / Inverse-Variance Risk Parity):** weight proportional to $1 / (\mathrm{Var}_{\text{cal}}(g_u) + 1/1000000)$, normalized to sum to `1`.
5. **`和` (`he_polyphonic` — Crossed-Context Complementary Portfolio with Heterogeneity Floor):**
   - Raw crossed-rescue score for each voice $u \in G$:
     $$s_{\text{cal}}(u) = 1 + \sum_{t \in W_{\text{cal}}} \mathbb{I}[g_{u, t} \ge 0] \cdot \bigl(1 + |\{v \in G \setminus \{u\} : g_{v, t} < 0\}|\bigr).$$
     - Rewards voices that stay viable specifically in contexts where peer voices fail, while keeping all voices strictly positive (`>= 1`).
   - Normalize $w_u = s_{\text{cal}}(u) / \sum_{v \in G} s_{\text{cal}}(v)$.
   - **Heterogeneity Floor Cap (`HeterogeneityFloor`):**
     - For $|G| = 4$ (Leg A): if any single voice exceeds `1/2`, cap it at `1/2` and scale the remaining voices proportionally to sum to `1/2` (exact one-pass rational redistribution, guaranteeing at least 2 active voices and max weight `<= 1/2`).
     - For $|G| = 2$ (Leg B): cap max weight at `3/4` (guaranteeing min weight `>= 1/4` while permitting complementarity tilt distinct from `B_eq`).

### 2.4 Held-Out Outcomes (Computed Strictly on $W_{\text{test}}$)
For any portfolio $w$ with held-out annual returns $g_{w, t} = \sum_{u \in G} w_u g_{u, t}$:
- **Primary Outcome — Downside Shortfall $D_{\text{test}}(w)$ (lower is better):**
  $$D_{\text{test}}(w) = \frac{1}{|W_{\text{test}}|} \sum_{t \in W_{\text{test}}} \max(0,\, -g_{w, t}) \in \mathbb{Q}_{\ge 0}.$$
  - **`和` vs `同` Survival/Stability Advantage (Primary Target):**
    $$\Delta D(G) = D_{\text{test}}(\text{同}) - D_{\text{test}}(\text{和}) \in \mathbb{Q}$$
    (positive $\iff$ `和` reduces held-out contraction shortfall relative to `同`).
- **Pre-Registered Secondary Diagnostics (Non-Gating):**
  - **Survival-Rate Advantage:** $\Delta S(G) = S_{\text{test}}(\text{和}) - S_{\text{test}}(\text{同})$, where $S_{\text{test}}(w) = \frac{1}{|W_{\text{test}}|} \sum_{t \in W_{\text{test}}} \mathbb{I}[g_{w, t} \ge 0]$.
  - **Worst-Year Trough Advantage:** $\Delta M(G) = \min_{t \in W_{\text{test}}} g_{\text{和}, t} - \min_{t \in W_{\text{test}}} g_{\text{同}, t}$.
  - **Mean-Growth Tradeoff (Honest `DE-30` cost of hedging):** $\bar{g}_{\text{test}}(\text{和}) - \bar{g}_{\text{test}}(\text{同})$.
- **H2 Shared-Shock Collapse Outcomes (Held-Out $W_{\text{test}}$):**
  - **Joint-Collapse Rate:** $\mathrm{JointCollapse}_{\text{test}}(G) = \frac{1}{|W_{\text{test}}|} \sum_{t \in W_{\text{test}}} \mathbb{I}[g_{\text{和}, t} < 0 \land g_{\text{同}, t} < 0]$.
  - **Cross-Unit Shock Correlation:** mean pairwise Pearson correlation $\bar{\rho}_{\text{test}}(G)$ across all $\binom{4}{2} = 6$ pairs in $G$ on $W_{\text{test}}$ (plus strictly causal calibration-period $\bar{\rho}_{\text{cal}}(G)$ reported alongside!).
  - **Objective Global Shared-Base Shock Years:** For each held-out year $t \in \{2008, \dots, 2023\}$, compute global co-contraction fraction $\phi_{\text{global}}(t) = \frac{1}{168} \sum_{u=1}^{168} \mathbb{I}[g_{u, t} < 0]$. The top quartile (`4` years with highest $\phi_{\text{global}}(t)$, ties broken deterministically by larger mean global downside shortfall then earlier year) forms $W_{\text{shock}}$; the remaining `12` years form $W_{\text{normal}}$.

---

## 3. Pre-Registered Hypotheses, Statistical Tests & Exact Verdict Gates (`Leg A`)

All Monte Carlo permutation tests use deterministic PRNG `random.Random(20261222)` with `B = 100,000` permutations and exact integer dot-product comparisons (`p = (hits + 1) / (B + 1)`). All paired portfolio tests use the exact dynamic-programming two-sided Wilcoxon signed-rank test (`Fraction`). Significance threshold is fixed at $\alpha = 1/20$ (`0.05`).

### Gate G0 — Data Adequacy
- Requires `n_ensembles == 42` (`>= 30`), `>= 10` distinct values of `CCI_quad`, and `>= 20` ensembles with `D_test(同) > 0`.
- Failure yields `DEFEATED_DEGENERATE` (if `CCI_quad` degenerate) or `UNDERPOWERED`.

### Hypothesis H1 — Crossed-Context Non-Nestedness Predicts `和` over `同` Advantage Out-of-Sample
- **H1a (Raw Out-of-Sample Association):** Spearman $\rho(\mathrm{CCI}_{\text{quad, cal}},\, \Delta D) > 0$ with two-sided permutation $p < 0.05$.
- **H1b (Partial Control Beyond Variance & Failure Rate):** Partial Spearman $\rho(\mathrm{CCI}_{\text{quad, cal}},\, \Delta D \mid \mathrm{B\_pred\_var},\, \mathrm{B\_pred\_fail}) > 0$ with two-sided residual-permutation $p < 0.05$ (exact rational rank-residual OLS, Freedman–Lane permutation).
- **H1c (Overall `和` Beats `同` Out-of-Sample):** Exact two-sided Wilcoxon signed-rank test across the `42` ensembles shows `D_test(和) < D_test(同)` (`W+ > W-` on $\Delta D$, $p < 0.05$) AND median $\Delta D > 0$.
- **H1 Baseline Audit (Explicitly Gated + Reported):**
  - **H1-pred-beat:** Raw Spearman $\rho(\mathrm{CCI}_{\text{quad}}, \Delta D) > \max\bigl(\rho(\mathrm{B\_pred\_var}, \Delta D),\, \rho(\mathrm{B\_pred\_disp}, \Delta D)\bigr)$. (Comparison against `B_pred_fail` and `B_pred_invcorr` is also reported in full!)
  - **H1-port-audit (Diagnostic, honestly reported):** Head-to-head paired exact Wilcoxon tests of `和` (`he_polyphonic`) against `B_eq` (equal-weight), `B_invvar` (inverse-variance), and `B_top2` (top-2 historical). If `B_eq` or `B_invvar` matches or outperforms `he_polyphonic`, we explicitly report that diversification itself rather than crossed-rescue weighting drove the gain.
- **Exact `H1` Verdict Rule:**
  - **`PASS`**: `H1a` AND `H1b` AND `H1c` AND `H1-pred-beat` ALL pass.
  - **`DEFEATED`**: `H1a` fails AND `H1b` fails.
  - **`MIXED`**: otherwise (e.g. `H1a` and `H1c` pass, but `H1b` fails under variance/failure controls or a naive predictor beats `CCI_quad`).

### Hypothesis H2 — Honest Collapse Wall Under Shared-Base Shock (§1.6 #2)
- **H2a (Cross-Ensemble Shock-Correlation Wall):**
  - **H2a-1:** Spearman $\rho(\bar{\rho}_{\text{test}},\, D_{\text{test}}(\text{和})) > 0$ with two-sided permutation $p < 0.05$.
  - **H2a-2:** Spearman $\rho(\bar{\rho}_{\text{test}},\, \mathrm{JointCollapse}_{\text{test}}) > 0$ with two-sided permutation $p < 0.05$.
  - *(Also report strictly causal out-of-sample $\rho(\bar{\rho}_{\text{cal}}, D_{\text{test}}(\text{和}))$ and $\rho(\bar{\rho}_{\text{cal}}, \mathrm{JointCollapse}_{\text{test}})$ as non-gating diagnostics.)*
- **H2b (Temporal Shared-Base Shock Wall):**
  - **H2b-1:** Paired exact Wilcoxon across `42` ensembles shows $D_{\text{shock}}(\text{和}) > D_{\text{normal}}(\text{和})$ ($p < 0.05$).
  - **H2b-2:** Paired exact Wilcoxon across `42` ensembles shows $\mathrm{JointCollapse}_{\text{shock}} > \mathrm{JointCollapse}_{\text{normal}}$ ($p < 0.05$).
  - **H2b-3:** In the single worst global shock year $t^* = \arg\max_t \phi_{\text{global}}(t)$, at least `50%` (`>= 21/42`) of `和` ensembles suffer contraction ($g_{\text{和}, t^*} < 0$).
- **Exact `H2` Verdict Rule:**
  - **`PASS`**: `H2a-1` AND `H2a-2` AND `H2b-1` AND `H2b-2` AND `H2b-3` ALL pass.
  - **`DEFEATED`**: BOTH (`H2a-1` fails AND `H2a-2` fails) AND (`H2b-1` fails OR `H2b-3` fails).
  - **`MIXED`**: otherwise (e.g., temporal global shock wall holds strongly while cross-ensemble correlation wall is weak/non-significant, or vice versa).

### Overall Benchmark Verdict (`Leg A`)
- **`PASS`**: `G0` passes AND `H1 == PASS` AND `H2 == PASS`.
- **`DEFEATED`**: `G0` passes AND `H1 == DEFEATED` AND `H2 == DEFEATED`.
- **`MIXED`**: `G0` passes and any mixed combination of `H1` / `H2`.
- **`UNDERPOWERED` / `DEFEATED_DEGENERATE`**: `G0` fails.

---

## 4. Anti-Playhouse Safeguards & Pre-Freeze Development Disclosure

1. **Zero Outcome Peeking Before Freeze:** Prior to committing `PROTOCOL.md`, `analyze.py`, and `FREEZE-SPEC.json`, we inspected ONLY file headers, column names, World Bank region/income counts, complete-year positive-value eligibility counts (`168` countries for `1991–2023`; `5` eligible EBS stocks with positive biomass across all `16` survey years, noting `PIBKC` has `0` biomass in `2024`), and verified `analyze.py` math functions on synthetic unit fixtures and schema-only loader checks. Zero growth values, zero `CCI_quad` values, zero portfolio returns, and zero correlations were computed on real data before the freeze commit.
2. **No Mechanical Same-Window Circularity:** All `CCI_quad`, naive predictors, and portfolio weights are computed strictly on `1992–2006` (`1991–2006` levels), with a gap year (`2006 -> 2007`) separating calibration from held-out `2008–2023` (`2007–2023` levels).
3. **Strong Rivals & Partial Controls:** `CCI_quad` must survive controlling for marginal variance (`B_pred_var`) and failure frequency (`B_pred_fail`), and is benchmarked head-to-head against `1 - mean_corr` (`B_pred_invcorr`), `B_eq`, `B_invvar`, and `B_top2`.
4. **Single-Shot Scoring:** `analyze.py --score` verifies all SHA-256 locks in `FREEZE-SPEC.json` before computing `RESULTS.json`. Zero post-hoc edits to thresholds, splits, predictors, or weights are permitted after scoring.
