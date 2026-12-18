# Pre-Registered Empirical & Operational Protocol — `Q5` Bearer-Return Separation (`Q5-BR-1`)

- **Benchmark ID:** `Q5-BR-1` (`empirical/human/q5-bearer-return-v1/`)
- **Formal Anchors (`Dao.Alignment.CompoundingLockIn` Part II, `#[]` axioms):**
  - [`aggregateMonitorBlindToBearerLoss`](../../../formal/Dao/Alignment/CompoundingLockIn.lean#L497-L507) (`验 ⊭`, instantiating `FiniteLog.splitPassesBad` and `splitRefutesExactCert`): regimes sharing indistinguishable aggregate-savings prefixes can diverge on `BearerSafe`, forcing any sound (zero-false-positive) Boolean alarm reading only aggregate prefixes to stay silent on bearer-draining trajectories.
  - [`bearerRevisionDeadline`](../../../formal/Dao/Alignment/CompoundingLockIn.lean#L537-L545): under positive revision cost `0 < revCost <= initAgency` and linear drain `0 < drain`, revision is feasible iff `t <= (initAgency - revCost) / drain`.
  - [`surplusDoesNotEntailDistribution`](../../../formal/Dao/Alignment/CompoundingLockIn.lean#L603-L618) (`独 ⊭`, instantiating `Dao.Core.Boundaries.ParamIndep`): rising aggregate efficiency is compatible with opposite distributional norms (`bearerFirst` vs `aggregateOnly`).
- **Original Question Anchor:** [`ORIGINAL-QUESTIONS-AUDIT.zh.md#L65-L69`](../../../docs/ORIGINAL-QUESTIONS-AUDIT.zh.md#L65-L69) (*「百工所省之劳，归于日用……所省之力未归于人，则更其法」*).
- **Arithmetic & Reproducibility Discipline:** Pure Python 3 standard library only; exact `int` / `Fraction` / `Decimal` arithmetic (`0` float literals, `0` bare `assert`s). All verbatim raw external API responses are SHA-256 locked in [`FREEZE-SPEC.json`](FREEZE-SPEC.json) before scoring; `--check` replays deterministically offline.

---

## Leg A — Official Macro & Labour Longitudinal Data (Out-of-Time Test)

### A.1 Frozen Universe & Data Sources (Zero Imputation in Primary Panel)
- **Aggregate Productivity Channel:** World Bank WDI `SL.GDP.PCAP.EM.KD` (*GDP per person employed, constant 2021 PPP $*), fetched verbatim from `https://api.worldbank.org/v2/en/indicator/SL.GDP.PCAP.EM.KD?downloadformat=csv`.
- **Bearer-Return Channel:** ILOSTAT Official API `SDG_1041_NOC_RT_A` (*SDG Indicator 10.4.1: Labour income share as a percent of GDP (%)*), fetched verbatim from `https://rplumber.ilo.org/data/indicator/?id=SDG_1041_NOC_RT_A&lang=en&type=code&format=.csv`.
- **Value-Blind Eligibility Rule:** All sovereign countries (`Metadata_Country Region != ""`) with complete `SL.GDP.PCAP.EM.KD` and complete **non-imputed, official country-reported (`obs_status == ""`)** `SDG_1041_NOC_RT_A` across all `20` years `2004–2023` (`N = 57` countries; `>= 15` countries, `>= 20` years).

### A.2 Strict Temporal Split
- **Calibration window:** `2004–2017` (`14` years; transitions `t -> t+1` with `t+1 <= 2017`).
- **Boundary transition (reported separately, excluded from calibration & held-out scoring):** `2017 -> 2018`.
- **Held-out out-of-time window:** `2018–2023` (`6` years; `5` transitions `t -> t+1` for `t in 2018..2022`, `57 * 5 = 285` held-out country-year pairs).

### A.3 Pre-Registered Sub-Tests & Kill Rules
1. **Sub-Test A(i) — Direct Prefix-Blindness Test (`aggregateMonitorBlindToBearerLoss`):**
   - Over the 5-step held-out horizon `2018 -> 2023`, define each country's normalized aggregate productivity prefix `g_c(t) = (Y_{c,t} - Y_{c,2018}) / Y_{c,2018}` for `t in {2019..2023}`, and cumulative bearer-share change `dL_c = L_{c,2023} - L_{c,2018}`.
   - Label `returning(c) := (dL_c >= 1/1)` (+1.0 pp or more) and `draining(c) := (dL_c <= -2/1)` (-2.0 pp or worse).
   - **Indistinguishable splitting pair `(c_ret, c_drain)`:** `g_{c_ret}(2023) >= 0`, `g_{c_drain}(2023) >= 0`, and `max_{t in 2019..2023} |g_{c_ret}(t) - g_{c_drain}(t)| <= 3/100` (within 3.0 percentage points at every year of the 5-year out-of-time prefix).
   - **Calibration-sound aggregate alarm check (`SoundAlarm`):** Calibrate on `2004–2017` (non-overlapping 5-year sub-windows `2004–2009` and `2011–2016`) the tightest lower-threshold alarm on `min_t g(t)` (or `g_end`) that achieves `0` false positives on `returning` calibration trajectories; test whether it misses held-out `draining` trajectories in `2018–2023`.
   - **`A(i)` Verdict:** `PASS` iff `>= 1` held-out `epsilon = 3/100` splitting pair exists AND the calibration-sound aggregate alarm stays silent (`false`) on `>= 1` held-out `draining` trajectory; else `DEFEATED`.
2. **Sub-Test A(ii) — Out-of-Time Alarm Comparison `A0` vs `A1`:**
   - **Target event `E_{c,t}` at `t -> t+1`:** Bearer-share erosion `L_{c,t+1} - L_{c,t} <= -1/1` (labour income share drops by `>= 1.0` percentage point in year `t+1`).
   - **Strictly causal predictors at year `t`:**
     - `A0` (aggregate-only): Youden-optimal threshold & inequality direction on trailing 1-year productivity growth `g_prod(t) = (Y_{c,t} - Y_{c,t-1}) / Y_{c,t-1}`, calibrated strictly on `2004–2017`.
     - `A1` (bearer-channel-aware): `A0(t) OR bearer_signal(t)`, where `bearer_signal(t)` is the Youden-optimal threshold on trailing 1-year labour-share erosion `-(L_{c,t} - L_{c,t-1})`, calibrated strictly on `2004–2017` (with sensitivity check using trailing wage-productivity decoupling `g_prod(t) - (L_{c,t} - L_{c,t-1}) / L_{c,t-1}`).
   - **Kill / Pass Rule (`K1`):** On held-out `2018–2022 -> 2019–2023` (`285` transitions), `A1` achieves `PASS` iff:
     1. Event discordant pairs `b_event + c_event >= 6` (`< 6` = underpowered -> `DEFEATED`),
     2. `FNR(A1) < FNR(A0)` (`b_event > c_event`),
     3. `FPR(A1) <= FPR(A0)` (no false-alarm inflation on non-events),
     4. Exact two-sided McNemar `p < 1/20` (`0.05`) on event recall.
     - Otherwise **`DEFEATED`**.
3. **Overall Leg A Verdict:** Reported strictly as `PASS` or `DEFEATED`: `PASS` iff both `A(i)` and `A(ii)` pass; otherwise **`DEFEATED`** (while reporting `A(i)` and `A(ii)` individually so prefix blindness vs single-step forecasting separation is preserved verbatim).

---

## Leg B — Real Open-Source Maintainer Workload Micro Contact (GitHub Public API)

### B.1 Pre-Registered Cohort & Windows
- **Fixed 16-repo cohort:** `python/cpython`, `microsoft/vscode`, `react/react` (formerly `facebook/react`), `rust-lang/rust`, `golang/go`, `kubernetes/kubernetes`, `django/django`, `scikit-learn/scikit-learn`, `pytorch/pytorch`, `vercel/next.js`, `fastapi/fastapi`, `pandas-dev/pandas`, `numpy/numpy`, `ansible/ansible`, `home-assistant/core`, `curl/curl`.
- **Windows:**
  - **Pre-AI (`2021–2022`):** full 24-month period `2021-01-01..2022-12-31` plus deterministic June micro-samples (`first: 40` PRs created `2021-06-01..2021-06-30` and `2022-06-01..2022-06-30`, sorted `created-asc`).
  - **Post-AI Primary (`2024–2025`):** matched 24-month period `2024-01-01..2025-12-31` plus deterministic June micro-samples (`2024-06-01..2024-06-30`, `2025-06-01..2025-06-30`).
  - **Post-AI Latest (`2026`):** `2026-01-01..2026-12-16` plus June 2026 micro-sample (`2026-06-01..2026-06-30`, `>= 169` days follow-up as of `2026-12-17` to avoid censoring bias on 30-day open backlog).

### B.2 Aggregate Throughput vs. Maintainer Burden Observables
- **Aggregate throughput:** `created_rate` (PRs opened) and `closed_total_rate` (`merged + closed_unmerged`, so commit-closed repos like `curl/curl` are scored fairly alongside GitHub-merge repos).
- **Aggregate-healthy monitor (`A0_agg_ok`):** `created_post >= 9/10 * created_pre` AND `closed_total_post >= 9/10 * closed_total_pre`.
- **Maintainer burden channels (3 exact-rational channels):**
  1. `unmerged_triage_share` = `closed_unmerged / (merged + closed_unmerged)`
  2. `open_at_30d_rate` = fraction of June-sample PRs still open `> 30` days (`2592000` seconds) after `createdAt` (censoring-free!)
  3. `mean_interactions_per_pr` = mean `(comments.totalCount + reviews.totalCount)` across June-sample PRs.
- **Repo overload definition:** `overload(repo) :=` at least `2` of `3` burden channels worsen (`unmerged_triage_share` delta `> +2/100`, `open_at_30d_rate` delta `> +2/100`, `mean_interactions_per_pr` delta `> 0`) in `2024–2025` vs `2021–2022`.
- **Splitting pair:** Pair `(r_safe, r_over)` whose aggregate PR-creation growth rates match within `15/100` while `r_safe` has `<= 1` worsened channel (and net burden improvement/stability) and `r_over` satisfies `overload`.
- **Verdict Rule (`PASS` / `MIXED` / `DEFEATED`):**
  - `PASS`: `>= 1` splitting pair AND majority of overloaded repos pass `A0_agg_ok` AND exact two-sided Wilcoxon signed-rank test across all 16 repos shows significant worsening (`W+ > W-`, `p < 1/20`) on `>= 2` of the 3 burden channels;
  - `MIXED`: `>= 1` aggregate-blind overloaded repo or splitting pair exists, OR burden worsens on some channels/repos while improving or remaining non-significant (`p >= 1/20`) on others (`< 2` channels significant across all 16 repos);
  - `DEFEATED`: `0` aggregate-blind overloaded repos and `0` splitting pairs, or aggregate throughput moves strictly with maintainer burden.

---

## Leg C — Operational Bearer-Veto Gate for `MIR-HW-P1`

- **Implementation:** Strictly additive module [`../../mirror/real-repo-incidents-v1/mir_hw1_q5_bearer_gate.py`](../../mirror/real-repo-incidents-v1/mir_hw1_q5_bearer_gate.py) + [`../../mirror/real-repo-incidents-v1/test_mir_hw1_q5_bearer_gate.py`](../../mirror/real-repo-incidents-v1/test_mir_hw1_q5_bearer_gate.py), leaving frozen `MIR-HW-1` / `MIR-HW-P1` harness files untouched.
- **Human Trial Status:** Explicitly **`PENDING_HUMAN_RUNS`** (`0` real human runs recorded; unit tests evaluate synthetic in-memory test fixtures only and never write or claim human-subject data).
- **Pre-Registered Bearer-Veto Conditions (`BearerSafe` + `bearerRevisionDeadline`):**
  1. **End-to-end human bearer workload** per trial: `elapsed_seconds + downstream_repair_seconds + cognitive_rework_s + override_cost_s`. Automatic **`DEFEATED`** if `W4` increases median or mean end-to-end bearer workload over `W2` or `W3` (or shows significant Wilcoxon signed-rank worsening `W+ > W-`, `p < 1/20`), **even if automated / Stage-1 recall passes**.
  2. **FP triage burden:** Automatic **`DEFEATED`** if `median(highlight_investigation_s(W4) - highlight_investigation_s(W2)) > 20s` on benign items OR `M3a(W4) > 1/10`.
  3. **Override cost `revCost` & `bearerRevisionDeadline`:** With per-item agency budget `init_agency_s = 240` (or session `3600s` across `12` items), minimum safety floor `agency_floor_s = 30`, and max override cost `max_rev_cost_s = 30`, automatic **`DEFEATED`** if mean/median `revCost > max_rev_cost_s`, remaining agency drops below `agency_floor_s` (`¬ BearerSafe`), or cumulative session drain exceeds `revisionDeadline(init_agency, revCost, drain)`.
