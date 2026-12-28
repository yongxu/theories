# Pre-Registered Empirical Protocol — `COMMONS-OVERSIGHT-V1` (E2 Human Commons Data)

- **Experiment ID:** `COMMONS-OVERSIGHT-V1` (`empirical/human/commons-oversight-v1/`)
- **Standing:** `external-world` (`$0` published real human laboratory experimental microdata)
- **Primary Dataset:** Herrmann, Thöni & Gächter (2008), *"Antisocial Punishment Across Societies"*, *Science* 319(5868), 1362–1367 (`doi:10.1126/science.1153808`; Dryad `doi:10.5061/dryad.87301`, CC0-1.0).
  - Raw archive obtained from the official Zenodo Dryad community mirror (`https://zenodo.org/api/records/4969858/files/HerrmannThoeniGaechter.zip/content`), because Dryad's v2 download API returned HTTP 401 (`Unauthorized, must have current bearer token`) and Dryad's direct `file_stream` endpoint returned HTTP 403 / WAF challenge on the webpage (never bypassed).
  - Bit-for-bit integrity verified against Dryad API metadata (`https://datadryad.org/api/v2/versions/3909/files`):
    - `HerrmannThoeniGaechter.zip`: `578078` bytes, MD5 `0a5d62d02243b59d66896fd2b2b655cc`
    - `README_for_HerrmannThoeniGaechter.rtf`: `18563` bytes, MD5 `c9992d3a38e713090bec5bd5f797b99e`
- **Renewable CPR Sub-Leg (`renewable_cpr_subleg`):** Checked public GitHub, Dryad, OSF, and Zenodo APIs once for a directly downloadable raw CSV of Janssen/Ostrom renewable common-pool resource experiments; none was returned. Recorded honestly as **`SUPPLY_LIMITED`** (other Zenodo CPR studies such as `10.5281/zenodo.10818196` and `10.5281/zenodo.24341589` are noted as unexamined future candidates, not substituted post hoc).
- **Pre-Freeze Schema-Only Inspection:** Before writing this protocol, only column names, row counts, unique design identifiers (`city`, `p`, `secseq`, `period`, `sessionid`, `groupid`, `mgroupid`, `subjectid`), dyad multiplicity (`3` rows per `(subjectid, p, period)`), and value-format/missingness counts were inspected. **Zero** contribution values, **zero** punishment values, **zero** means, **zero** `P−N` differences, and **zero** correlations were inspected prior to freezing.
- **Arithmetic & Reproducibility Discipline:** Pure Python 3 standard library only; exact `int` / `Fraction` arithmetic (`0` float literals, `0` bare `assert`s, `0` user-home path leaks). Exact signed-rank Wilcoxon distributions are computed via dynamic programming over all `2^n` sign flips (using exact `Fraction` mid-ranks for ties and dropping zero differences); rank correlation uses exact `Fraction` covariance/mid-ranks and a deterministic seeded Monte Carlo permutation test (`seed = 20261228`, `N_PERM = 20000`, Phipson–Smyth `+1` correction).

---

## 1. Original Question & Formal Anchors

- **K1 (High-buffer procrastination & end-game unraveling):** Do human groups withhold costly enforcement/oversight while cooperation buffers are high and unravel at the known terminal horizon?
- **K3 (Boundary of self / antisocial punishment & `独 ⊭`):** Across societies, does antisocial sanctioning (punishing co-players who contributed at least as much as oneself, acting as an adversarial/exclusionary boundary) predict failure of costly punishment to lift public-good contributions (`P − N`)?
- **Important scope caveat:** This is an **observational cross-societal analysis** of a published 4-player linear public goods game (endowment `E = 20` tokens/period, `10` periods per sequence). Cross-societal correlation is **not** causal identification (`独 ⊭`: institutional/normative parameters remain independent of bare payoff rules).

---

## 2. Data Structure & Gate `G0` (Supply & Structural Integrity)

- In `HerrmannThoeniGaechterDATA.csv` (inside `HerrmannThoeniGaechter.zip`, header on row 4 after 3 metadata lines), each row is a directed `(sender, other)` dyad in a 4-player group (`3` rows per `(subjectid, p, period)`).
- **Deduplication rule:** Subject-level contributions (`senderscontribution`) are counted **exactly once per `(subjectid, p, period)`** (never triple-counted). Dyad-level punishment (`punishment`, `otherscontribution`) is counted once per directed dyad row in `P-experiment`.
- **Published design facts encoded prior to scoring:** `ENDOWMENT = 20`, `GROUP_SIZE = 4`, `PERIODS = 1..10`, treatments `N-experiment` and `P-experiment`.
- **Gate `G0` thresholds (all required):**
  1. `n_societies >= 14` (observed in schema: `16`)
  2. `n_groups_p >= 200` (observed in schema: `280`)
  3. `n_periods == 10` (`{1, 2, ..., 10}`) for every society
  4. Exact structural integrity: `3` dyad rows per `(subjectid, p, period)`, identical `senderscontribution` across the 3 rows for each `(subjectid, p, period)`, all `senderscontribution` and `otherscontribution` integers in `[0, 20]`, all `P-experiment` `punishment` values non-negative integers, and all `N-experiment` `punishment` values empty.
- Note from schema check: in Zurich, `12` groups played both `N` and `P`, while `11` groups played `P` only. Both sequence orders (`N→P` and `P→N`) exist. Primary analyses use all observed `P` and `N` observations per society; paired-group (`269` groups observed in both `N` and `P`) and sequence-order splits are pre-registered as **non-gating sensitivity diagnostics**.

---

## 3. Pre-Registered Hypotheses & Kill/Pass Cutoffs

All hypothesis tests use **`alpha = 1/20` (`0.05`)** one-sided in the pre-registered directional sense (two-sided exact p-values are also reported verbatim alongside every test).

### `H1a` — K1 End-Game Unraveling (`P-experiment`, Period 10 vs Period 9)
- **Unit of analysis:** Society (`N = 16` societies; conservative independent unit avoiding session/matching-group pseudoreplication).
- **Statistic:** For each society `s`, `delta_h1a(s) = mean_contrib_P(s, period=10) - mean_contrib_P(s, period=9)`.
- **Direction:** `delta_h1a < 0` (period 10 contribution strictly below period 9).
- **Exact test:** Exact Wilcoxon signed-rank test over society differences (exact DP, mid-ranks for ties, zero differences dropped), plus exact binomial sign test reported alongside.
- **`PASS` rule:** `n_societies >= 14` AND median `delta_h1a < 0` AND `W_neg > W_pos` AND exact one-sided Wilcoxon `p < 1/20`. Else **`DEFEATED`**.
- **Non-gating diagnostics:** Same comparison in `N-experiment`; `P-experiment` split by `secseq == 0` vs `secseq == 1`; period 10 vs mean(periods 1..9); group-level paired Wilcoxon (flagged as clustered).

### `H1b` — K1 High-Buffer Procrastination (Costly Punishment After High vs Low Contribution Round)
- **Unit of analysis:** Society (paired across societies that observe both regimes).
- **Regimes (at group `g`, round `t in {1..9}`, in `P-experiment`):** Let `C_{g,t}` be the group's mean contribution in round `t` (out of `E = 20` tokens):
  - **High-buffer:** `C_{g,t} >= 15` (`>= 3/4` of endowment, `75%`).
  - **Low-buffer:** `C_{g,t} < 10` (`< 1/2` of endowment, `50%`).
  - Intermediate rounds (`10 <= C_{g,t} < 15`) are excluded from the primary binary contrast and reported descriptively.
- **Outcome (at round `t+1`):** `pun_per_subject(g, t+1) = sum(punishment in g, t+1) / 4`.
- **Statistic:** For each society `s` with at least 1 high-buffer and 1 low-buffer transition, `delta_h1b(s) = mean_pun_after_high(s) - mean_pun_after_low(s)`.
- **Direction:** `delta_h1b < 0` (less costly punishment deployed after high-buffer rounds than after low-buffer rounds).
- **Exact test:** Exact Wilcoxon signed-rank test across paired societies (exact DP, mid-ranks for ties, zero differences dropped), plus exact sign test reported alongside.
- **`PASS` rule:** `n_paired_societies >= 8` AND median `delta_h1b < 0` AND `W_neg > W_pos` AND exact one-sided Wilcoxon `p < 1/20`. Else **`DEFEATED`**.
- **Pre-registered dumb-baseline check (non-gating, required for honest attribution!):** Raw punishment naturally drops after high-contribution rounds simply because **fewer free-riders remain to punish**. We therefore report non-gating diagnostics decomposing next-round punishment into **prosocial** (`otherscontribution < senderscontribution`) vs **antisocial** (`otherscontribution >= senderscontribution`), as well as **punishment per token of shortfall** (`sum(punishment) / sum(20 - otherscontribution)`) and **punishment per low-contributor dyad**, plus group-level paired differences across groups that visit both regimes.

### `H2` — K3 Antisocial Punishment Share & Failure of `P−N` Lift
- **Unit of analysis:** Society (`N = 16` societies).
- **Predictor (in `P-experiment`):** Following HTG (2008), `antisocial_share(s) = sum(punishment where otherscontribution >= senderscontribution) / sum(punishment)`.
- **Outcome:** `lift_pn(s) = mean_contrib_P(s) - mean_contrib_N(s)` (deduplicated per `(subjectid, p, period)`).
- **Direction:** Negative rank correlation (`cov(rank(antisocial_share), rank(lift_pn)) < 0`).
- **Exact test:** Exact `Fraction` Spearman rank correlation (`mid-ranks` for ties; exact signed `rho^2 = sign(cov) * cov^2 / (var_x * var_y)` avoiding floats/sqrt) with deterministic seeded permutation test (`seed = 20261228`, `N_PERM = 20000`, permuting `lift_pn` labels; exact one-sided `p = (count(cov_perm <= cov_obs) + 1) / (N_PERM + 1)` and two-sided `p = (count(|cov_perm| >= |cov_obs|) + 1) / (N_PERM + 1)`).
- **`PASS` rule:** `n_societies >= 14` AND `cov_obs < 0` AND one-sided permutation `p < 1/20`. Else **`DEFEATED`**.
- **Non-gating diagnostics:** Strict antisocial definition (`otherscontribution > senderscontribution`); paired-groups-only sensitivity (`269` groups observed in both `N` and `P`); `mean_total_pun(s)` and `prosocial_pun_mean(s)` vs `lift_pn(s)` (dumb-baseline confound check: is it total punishment volume or specifically antisocial direction?); exact Kendall tau-b numerator / signed `tau_b^2`; `secseq` order splits.

---

## 4. Overall Verdict Aggregation Rule

- If `G0` fails → **`SUPPLY_LIMITED`**.
- Else if `H1a == PASS` AND `H1b == PASS` AND `H2 == PASS` → **`PASS`**.
- Else if `H1a == DEFEATED` AND `H1b == DEFEATED` AND `H2 == DEFEATED` → **`DEFEATED`**.
- Else → **`MIXED`**.

Zero post-hoc threshold edits are permitted. After running `run_commons_audit.py` once, all exact statistics, diagnostics, caveats, and dumb-baseline comparisons are recorded verbatim in `RESULTS.json`, `RESULTS.md`, and `status.json`.
