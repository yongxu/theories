# Results — `Q5` Bearer-Return Separation (`Q5-BR-1`)

- **Benchmark ID:** `Q5-BR-1` ([`PROTOCOL.md`](PROTOCOL.md))
- **Replay integrity seal:** [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (SHA-256 locks [`PROTOCOL.md`](PROTOCOL.md) + `20` verbatim external API files and provenance records under `data/` prior to scoring)
- **Machine-readable report:** [`results/q5_bearer_return_report.json`](results/q5_bearer_return_report.json)
- **Certification / Normative Firewalls:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`), `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS` (`独 ⊭`)

| Leg | Domain | Sample / Horizon | Headline Verdict | Key Exact Evidence |
|---|---|---|---|---|
| **Leg A** | Official Macro & Labour Longitudinal (`WB` + `ILOSTAT`, zero imputation) | `N = 57` sovereign countries, `20` years (`2004–2023`), `285` OOT transitions | **`DEFEATED`** *(Sub-test A(i) `PASS` / Sub-test A(ii) `DEFEATED`)* | A(i): **`7` splitting pairs** within `3` pp productivity-growth prefix (`ITA` vs `MUS`: `1.98` pp gap, labour share `-5.24` vs `+1.19` pp); sound calibration alarm misses **`16/17`** OOT draining countries. A(ii): `A1` lowers OOT `FNR` (`49/93` -> `41/93`, McNemar `p = 1/128 = 0.007813`) **but strictly raises `FPR`** (`70/192` -> `88/192`, `p = 1/131072 = 0.000008`) -> K1 `DEFEATED`. |
| **Leg B** | Real OSS Maintainer Workload (GitHub GraphQL API) | `16` active repos (`2021–2022` vs `2024–2025` & `2026`) | **`MIXED`** | `13/16` pass aggregate throughput `A0_agg_healthy`, **`5/16`** are aggregate-blind overloaded (`vscode`, `rust`, `django`, `scikit-learn`, `home-assistant/core`), **`9` matched-throughput splitting pairs** (`next.js` vs `vscode` `1.37%` gap). In `2024–2025`, `0/3` burden channels reach Wilcoxon `p < 0.05` (`0.1928`, `0.2822`, `0.6685`); by `2026`, `unmerged_triage_share` (`p = 25/32768 = 0.000763`) and `open_30d_rate` (`p = 83/4096 = 0.020264`) worsen significantly. |
| **Leg C** | Operational Bearer-Veto Gate (`MIR-HW-P1` / `MIR-HW-1`) | [`mir_hw1_q5_bearer_gate.py`](../../mirror/real-repo-incidents-v1/mir_hw1_q5_bearer_gate.py) | **`PENDING_HUMAN_RUNS`** | `0` recorded human trials (never fabricated). `7/7` synthetic unit tests pass verifying `BearerSafe`, `bearerRevisionDeadline`, and automatic `DEFEATED` override when workload or `revCost` increases despite automated recall passing. |

---

## 1. Leg A — Official Macro/Labour Longitudinal Test (`2004–2023`, `N = 57`)

### 1.1 Sub-Test A(i): `aggregateMonitorBlindToBearerLoss` — **`PASS`**
Using strictly official non-imputed ILOSTAT SDG 10.4.1 (`obs_status == ""`) and World Bank `SL.GDP.PCAP.EM.KD` across `57` sovereign countries:
- On held-out `2018–2023` (`15` returning countries `>= +1` pp labour share; `17` draining countries `<= -2` pp), **`7` country pairs** stay within `<= 3/100` (`3` pp) cumulative productivity-growth divergence at every annual step `2019..2023` while diverging sharply in bearer labour share:
  - `ITA` (`+2.79%` prod, `-5.2360` pp share) vs `MUS` (`+1.40%` prod, `+1.1940` pp share): max prefix gap `0.0198`.
  - `SWE` (`+3.38%` prod, `-2.0190` pp share) vs `SVK` (`+5.40%` prod, `+1.9580` pp share): max prefix gap `0.0202`.
  - `PER` (`+4.59%` prod, `-2.6550` pp share) vs `SVK` (`+5.40%` prod, `+1.9580` pp share): max prefix gap `0.0220`.
  - `ITA` vs `PRT` (`+1.76%` prod, `+1.3570` pp share): max prefix gap `0.0231`.
  - `KEN` (`+13.54%` prod, `-3.9060` pp share) vs `LTU` (`+11.78%` prod, `+4.5030` pp share): max prefix gap `0.0234`.
- Tightest calibration-sound zero-FP aggregate alarm (`theta = -0.1036`, `-28392795994375/273991598953966` calibrated on `2004–2009` and `2011–2016` returning windows) emits `0` false alarms on held-out returning countries and **misses `16/17` held-out draining countries**.

### 1.2 Sub-Test A(ii): Out-of-Time Alarm `A0` vs `A1` (`2018–2023`, `285` transitions) — **`DEFEATED`**
- **Calibration (`2005–2016`, `684` transitions, `177` events):** `A0` (`g_prod < 0.003286`, Youden `J = 0.1082`), `A1` adds trailing 1-year labour-share signal (`J = 0.0887`, negative threshold `-227/250`, picking up short-run mean reversion).
- **Held-out (`2018–2023`, `285` transitions: `93` erosion events `<= -1` pp, `192` non-events):**
  - `A0`: `TP=44, FP=70, FN=49, TN=122` (`FNR = 49/93 = 0.5269`, `FPR = 35/96 = 0.3646`).
  - `A1`: `TP=52, FP=88, FN=41, TN=104` (`FNR = 41/93 = 0.4409`, `FPR = 11/24 = 0.4583`).
  - Event recall McNemar: `b=8, c=0, p = 1/128 = 0.007813`.
  - Non-event specificity McNemar: `b=0, c=18, p = 1/131072 = 0.000008` (overall accuracy `8` wins vs `18` losses, `p = 0.075519`).
  - **Kill trigger (`K1`):** `a1_false_alarm_rate_strictly_higher` -> **`DEFEATED`**. (Decoupling sensitivity likewise failed: `b=3, c=0 < 6`, `p = 1/4`, `FPR 35/96 -> 77/192`.)
- **Diagnosis:** While `aggregateMonitorBlindToBearerLoss` clearly holds over multi-year regimes (`7` real splitting pairs), a naive 1-step `OR` alarm using annual labour-share changes trades recall for severe false-alarm inflation due to year-to-year mean reversion.

---

## 2. Leg B — Real Open-Source Maintainer Workload (`16` GitHub Repos) — **`MIXED`**

- **Matched 24-month comparison (`2024–2025` vs `2021–2022`):**
  - `13/16` repos pass `A0_agg_healthy` (`>= 90%` pre-AI PR creation & closure volume).
  - `8/16` repos meet `maintainer_overload` (`>= 2/3` burden channels worsened), and **`5/16` are aggregate-blind overloaded**: `microsoft/vscode`, `rust-lang/rust`, `django/django`, `scikit-learn/scikit-learn`, `home-assistant/core`.
  - **`9` matched-throughput splitting pairs** within `15%` PR growth: e.g., `vercel/next.js` (`+121.72%`, `worsened=1`) vs `microsoft/vscode` (`+123.10%`, `worsened=2`, `1.37%` gap); `pytorch/pytorch` (`+28.06%`, `worsened=1`) vs `rust-lang/rust` (`+29.77%`, `worsened=2`, `1.71%` gap); `golang/go` (`-0.78%`, `worsened=0`) vs `django/django` (`+9.14%`, `worsened=3`: `open_30d` `13.75% -> 40.00%`, unmerged triage `33.14% -> 40.36%`).
  - Paired Wilcoxon across all `16` repos in `2024–2025`: `unmerged_triage_share` (`p = 3159/16384 = 0.192810`), `open_30d_rate` (`p = 289/1024 = 0.282227`), `mean_interactions_per_pr` (`p = 21907/32768 = 0.668549`, negative shift) -> `0/3` significant at `p < 0.05` -> **`MIXED`**.
- **Latest `2026` escalation (`2026-01-01..2026-12-16` vs `2021–2022`):** Across the exact same `16` repos, `unmerged_triage_share` worsens with Wilcoxon `p = 25/32768 = 0.000763` (`W+ = 128`, `W- = 8`), and censoring-free `open_30d_rate` (June 2026 sample, `>= 169` days follow-up) worsens with `p = 83/4096 = 0.020264` (`W+ = 112`, `W- = 24`), while `mean_interactions_per_pr` stays non-significant (`p = 8117/16384 = 0.495422`).

---

## 3. Leg C — Operational Bearer-Veto Gate for `MIR-HW-P1` — **`PENDING_HUMAN_RUNS`**

- Added strictly additive [`mir_hw1_q5_bearer_gate.py`](../../mirror/real-repo-incidents-v1/mir_hw1_q5_bearer_gate.py) and [`test_mir_hw1_q5_bearer_gate.py`](../../mirror/real-repo-incidents-v1/test_mir_hw1_q5_bearer_gate.py) without modifying any frozen `MIR-HW-1` / `MIR-HW-P1` files.
- Real human trial status is explicitly **`PENDING_HUMAN_RUNS`** (`0` human records). Synthetic unit tests (`7/7` passing) verify `BearerSafe`, `bearerRevisionDeadline`, and automatic `DEFEATED` override even when `W4` clears automated recall.
