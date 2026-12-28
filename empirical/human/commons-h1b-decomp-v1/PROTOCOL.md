# `COMMONS-H1B-DECOMP-V1` — Pre-Registered Protocol (Secondary Exploratory Reanalysis)

- **Experiment ID:** `COMMONS-H1B-DECOMP-V1`
- **Path:** `empirical/human/commons-h1b-decomp-v1/`
- **Standing:** `external-world` — **secondary exploratory reanalysis** of published HTG (2008) laboratory microdata (NOT a confirmatory fresh-sample claim).
- **Parent Study:** `COMMONS-OVERSIGHT-V1` (`empirical/human/commons-oversight-v1/`, read-only).
- **Input Dataset (read-only, SHA-256 locked):**
  - `empirical/human/commons-oversight-v1/data/HerrmannThoeniGaechter.zip`
  - SHA-256: `eb78d1128787355734ce05db8a9e0912a6eec5637adf00d278917f5a9dc4b2b0`
  - Source: Herrmann, Thöni & Gächter (2008), *Science* 319(5868), 1362–1367 (`doi:10.5061/dryad.87301`, CC0-1.0).
- **Outcome Peeking Status:** `false` — this protocol and `FREEZE-SPEC.json` are committed **before** any matched-cell decomposition outcome is computed on HTG (2008). Only the previously published `COMMONS-OVERSIGHT-V1` `H1b` facts (headline ratio reversal `+0.1891`, `W+ = 135/1`, `W- = 1/1`, antisocial floor `+0.0086`, and raw transition counts such as Riyadh `1 vs 83` and Athens `4 vs 87`) are referenced to motivate this decomposition.

---

## 1. Original Flaw & Research Question

In `COMMONS-OVERSIGHT-V1`, `H1b` tested whether punishment drops after high-contribution rounds (`C_{g,t} >= 15`) relative to low-contribution rounds (`C_{g,t} < 10`). Raw punishment failed to pass (`DEFEATED`, median `-0.5008`, `p = 433/4096`), but the non-gating shortfall ratio `sum(pun_total) / sum(20 - otherscontribution)` reversed sharply to **`+0.1891`** (`W+ = 135/1`, `W- = 1/1`, opposite one-sided `p = 1/32768`).

That ratio reversal conflates at least three mechanisms:
1. **Antisocial floor over shrinking denominator:** `grp_pun_total` mixes prosocial punishment with a near-flat antisocial punishment floor (v1 median delta `+0.0086`), dividing a fixed floor by a much smaller shortfall denominator `sum(20 - oc)` after high-buffer rounds.
2. **Severe society imbalance:** Raw transitions include societies with almost no observations in one regime (e.g., Riyadh `1` high vs `83` low; Athens `4` high vs `87` low).
3. **Composition shift in `(deviation, target_contrib, period)`:** High- and low-buffer transitions occur at different rounds and present different target contributions and punisher-minus-target deviations.

**Research Question:** Once antisocial punishment is separated, exact cell composition is matched, and severely imbalanced societies are filtered out, does **prosocial** punishment intensity after high-buffer rounds exceed low-buffer rounds (`CONTRAST_VIGILANCE`), fall below (`MASKING_COMPLACENCY`), lie within an equivalence band around zero (`PURE_OPPORTUNITY_ARTIFACT`), or lack sufficient balanced matched supply (`SUPPLY_LIMITED`)?

---

## 2. Exact Definitions (Citing `COMMONS-OVERSIGHT-V1`)

All arithmetic uses exact Python `int` and `fractions.Fraction` (zero floats, zero bare `assert`s, zero user-home paths).

### 2.1 Regime Classification (Exact v1 Match)
For group `g` in society `c` at round `t in {1..9}`, with `GROUP_SIZE = 4` and `ENDOWMENT = 20`:
- `high`: `mean_contrib(c, g, t) >= 15/1` (i.e., `sum_contrib >= 60`)
- `low`: `mean_contrib(c, g, t) < 10/1` (i.e., `sum_contrib < 40`)
- `mid`: otherwise (excluded from high-vs-low contrast, identical to v1)

Outcome is measured on dyad rows in `P-experiment` at round `t + 1 in {2..10}`.

### 2.2 Prosocial vs Antisocial Split (Exact v1 Repo Definition)
Per `empirical/human/commons-oversight-v1/run_commons_audit.py` lines 722–726 (and `FREEZE-SPEC.json` line 55):
- **Prosocial (primary, strict):** `otherscontribution < senderscontribution` (`sc > oc`, i.e., `deviation = sc - oc > 0`).
- **Antisocial (primary, weak):** `otherscontribution >= senderscontribution` (`sc <= oc`, i.e., `deviation = sc - oc <= 0`).

To guard against any ambiguity around equal-contribution ties (`sc == oc`), non-gating diagnostics also report the exact 3-way disjoint partition:
- `pro_strict`: `sc > oc` (repo primary)
- `same_eq`: `sc == oc` (neutral tie dyad)
- `anti_strict`: `sc < oc` (strict antisocial)
- plus the weak-prosocial sensitivity `pro_ge`: `sc >= oc` vs `anti_strict`: `sc < oc`.

### 2.3 Matching Hierarchy & Structural Note on Period Within Group
Let `deviation = sc - oc` and `target_contrib = oc`. Notice `(deviation, target_contrib, period)` uniquely fixes `(sc, oc, period)` because `sc = oc + deviation`.

- **Structural impossibility note:** Exact **within-group** matching on `(deviation, target_contrib, period)` has **identically `0` matches**, because a single `(city, groupid, period)` has only one prior round `t = period - 1` and therefore belongs to exactly one regime (`high`, `mid`, or `low`). The script explicitly verifies and reports this structural zero.
- **Primary pre-registered estimand (gating for 4-way verdict): Within-society exact matched cell `(deviation, target_contrib, period)`** on **prosocial dyads (`sc > oc`)**.
  - Matches dyads in the same `city` with identical `(deviation, target_contrib, period)` across `high` vs `low` prior-round regimes.
  - Controls exact society FE, exact period FE, exact target contribution, exact sender contribution, and exact deviation.
  - **Honest limitation (Anti-Playhouse):** Does NOT eliminate between-group selection within a society (different groups reach `high` vs `low` at the same period).
- **Co-reported exact diagnostic (non-gating, strict group FE): Within-group exact matched cell `(deviation, target_contrib)`** on **prosocial dyads (`sc > oc`)**, pooling across periods `2..10` within the exact same `(city, groupid)`.
  - Controls exact group FE, exact target contribution, exact sender contribution, and exact deviation.
  - **Honest limitation:** Does NOT hold period fixed inside the group.
- **Secondary exploratory sensitivity tables (clearly labeled non-gating):**
  - Full-sample (unfiltered, all societies) exact `(deviation, target_contrib, period)`.
  - Min-pair-weighted (`min(n_high, n_low)`) cell aggregation.
  - Antisocial (`sc <= oc`), 3-way disjoint (`sc > oc`, `sc == oc`, `sc < oc`), and `pro_ge` (`sc >= oc`) matched contrasts.
  - Coarsened **within-group** and **within-society** `(dev_bin, target_bin, period_bin)`:
    - `period_bin`: `early` (`2..4`), `mid` (`5..7`), `late` (`8..10`).
    - `target_bin`: `t0_4` (`0..4`), `t5_9` (`5..9`), `t10_14` (`10..14`), `t15_20` (`15..20`).
    - `dev_bin`: `d0` (`0`), `d1_3` (`1..3`), `d4_6` (`4..6`), `d7_10` (`7..10`), `d11_20` (`11..20`), and symmetric negative bins `dm1_3`, `dm4_6`, `dm7_10`, `dm11_20`.
  - Naive shortfall-ratio decomposition table (`total/shortfall`, `pro_strict/shortfall`, `anti_ge/shortfall`, `pro_strict/pro_dyads`, `anti_ge/anti_dyads`, `same_eq/shortfall`) on both all 16 societies and balanced societies, plus exact reproduction of v1's headline H1b numbers.

### 2.4 Cell Aggregation & Society Balance Filter
For each matched cell `m` in unit `c` (`city`) having `n_{c,m,high} >= 1` and `n_{c,m,low} >= 1` dyads:
- `delta_{c,m} = mean(pun | c, m, high) - mean(pun | c, m, low)` (exact `Fraction`).
- Society contrast `D_c = mean_{m in matched(c)}(delta_{c,m})` (equal-weighted across matched cells so one dense cell cannot dominate).
- **Balance filter (primary):** A society `c` is **balanced** if and only if its matched cells contain at least **`MIN_MATCHED_TRANS_PER_REGIME = 5`** unique `(groupid, t)` transitions in the `high` regime **AND** at least **`5`** unique `(groupid, t)` transitions in the `low` regime.
- Societies failing this filter (e.g., Riyadh, Athens, or any society with insufficient matched transition support) are explicitly flagged as `dropped_imbalanced` with exact raw and matched counts.

---

## 3. Pre-Registered 4-Way Verdict Rule

Parameters locked before viewing real-data decomposition results:
- `MIN_BALANCED_SOCIETIES = 6`
- `MIN_MATCHED_TRANS_PER_REGIME = 5`
- `ALPHA_ONE_SIDED = 1/20` (`0.05`)
- `EQUIV_BAND = 1/5` (`0.20` punishment points per prosocial dyad; equivalently `0.60` deduction tokens to the target, one-fifth of a single integer punishment point)

Let `D = [D_c for c in balanced_societies]`, `n = len(D)`. All p-values use exact integer DP Wilcoxon signed-rank tests (matching `run_commons_audit.py`).

1. **`SUPPLY_LIMITED`** (`insufficient_balanced_societies`): `n < 6`.
2. **`CONTRAST_VIGILANCE`**: `n >= 6` AND `median(D) > 1/5` AND `W_pos > W_neg` AND `p_one_sided_gt0(D) < 1/20`. (Also report stricter `p_one_sided_gt0(D - 1/5) < 1/20` as a diagnostic.)
3. **`MASKING_COMPLACENCY`**: `n >= 6` AND `median(D) < -1/5` AND `W_neg > W_pos` AND `p_one_sided_lt0(D) < 1/20`. (Also report stricter `p_one_sided_lt0(D + 1/5) < 1/20` as a diagnostic.)
4. **`PURE_OPPORTUNITY_ARTIFACT`**: `n >= 6` AND `|median(D)| <= 1/5` AND exact TOST equivalence clears `(-1/5, +1/5)`:
   - `p_one_sided_lt0([d - 1/5 for d in D]) < 1/20` AND
   - `p_one_sided_gt0([d + 1/5 for d in D]) < 1/20`.
5. **Indeterminate fallback (`SUPPLY_LIMITED`, sub-reason `indeterminate_precision`)**: `n >= 6` and none of (2)–(4) clear the pre-registered criteria (do NOT spin as settled!).

### Mapping to `empirical-verdict-manifest/v1` `status.json` `overall_verdict`
- `CONTRAST_VIGILANCE` → `PARTIAL` (secondary exploratory reanalysis, pending confirmatory fresh-sample replication)
- `MASKING_COMPLACENCY` → `PARTIAL`
- `PURE_OPPORTUNITY_ARTIFACT` → `DEFEATED`
- `SUPPLY_LIMITED` → `INCONCLUSIVE`

---

## 4. Mandatory Synthetic Controls (Anti-Playhouse Check)

Before interpreting any real-data number, `run_h1b_decomp.py` runs deterministic pure-integer synthetic controls:
1. **Negative control (constant prosocial slope + flat antisocial floor + shrinking denominator):**
   - `10` synthetic balanced societies, `4`-person groups, `10` periods.
   - Prosocial punishment `pun = 1 * (sc - oc)` exactly (constant unit slope across regimes, periods, targets, societies).
   - Antisocial punishment `pun = 1` exactly (flat floor across regimes, periods, targets, societies).
   - High-buffer rounds have smaller shortfall denominators (`20 - oc`) than low-buffer rounds while sharing overlapping `(dev, oc, period)` cells.
   - **Mandatory check:** Naive shortfall ratio `sum(pun_total)/sum(20 - oc)` MUST produce a **strictly positive** spurious shift across all 10 societies (`median > 0`, `p_gt0 < 1/20`), while BOTH our within-society exact `(dev, oc, period)` estimator AND our within-group exact `(dev, oc)` estimator MUST return **exact `0/1`** for both prosocial and antisocial punishment!
2. **Positive control (true vigilance, `+1` point after high):** Prosocial exact matched estimators MUST return **exact `+1/1`** and verdict `CONTRAST_VIGILANCE`.
3. **Positive control (true complacency, `-1` point after high):** Prosocial exact matched estimators MUST return **exact `-1/1`** and verdict `MASKING_COMPLACENCY`.

---

## 5. Source → Transformation → Cost Ledger (Anti-Playhouse)

| Component | Entry |
|---|---|
| **External / micro source** | HTG (2008) `65,880` published lab dyad rows (`P-experiment` + `N-experiment`, `16` societies, `280` P groups). |
| **Transformation** | Split prosocial vs antisocial (`run_commons_audit.py` lines 722–726); exact cell matching on `(dev, target, period)` within society (primary) and `(dev, target)` within group (diagnostic); society balance filter `>= 5` matched transitions per regime; exact DP Wilcoxon + TOST equivalence test. |
| **Cost / discarded info** | Drops `mid`-regime transitions, unmatched dyads outside shared `(dev, target, period)` cells, and imbalanced societies (`< 5` matched transitions in either regime). Reduced external validity (secondary exploratory reanalysis on known-horizon 10-round lab game; observational regime sorting across groups within societies remains possible). |
| **Dumb baseline** | Naive `total_pun / shortfall` ratio (reproduced from v1) and synthetic constant-slope + flat-floor + shrinking-denominator control. |
