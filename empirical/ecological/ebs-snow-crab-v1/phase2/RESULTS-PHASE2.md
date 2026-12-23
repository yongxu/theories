# Phase 2 Out-of-Time Ecological Verification (`EBS-SNOW-CRAB-V1`)

- **Protocol executed:** [`../PROTOCOL.md`](../PROTOCOL.md) (pre-frozen `2010–2021` calibration vs. strictly held-out `2022–2026` out-of-time scoring)
- **Verdict (Kill Rule `K1` enforced verbatim):** **`DEFEATED`**
- **K1 triggers:** `a1_false_clearance_not_strictly_lower`, `mcnemar_event_p_ge_0_05`, `held_out_severe_declines_lt_6_min_power`
- **Data freeze manifest:** [`FREEZE-SPEC-PHASE2.json`](FREEZE-SPEC-PHASE2.json) (SHA-256 `6ca4a24e6b29823ba132fbd44844c31a45712cbee2a1a6c7d13a08094c619e20`, generated prior to scoring)
- **Deterministic scorer & tests:** [`run_phase2_safe.py`](run_phase2_safe.py), [`test_phase2_safe.py`](test_phase2_safe.py), output [`results/phase2_report.json`](results/phase2_report.json)
- **Methodological erratum:** [`ERRATUM.md`](ERRATUM.md) (`A0` mathematically disjoint from `severe` so `TP = 0` pre-data; `n_events = 2 < 6` min power; `+1 SD` threshold provenance vs. `../PROTOCOL.md`)

---

## 1. Executive Summary

Following [`../PROTOCOL.md`](../PROTOCOL.md) without post-hoc threshold tuning, we assembled real published **2010–2026** annual NMFS Eastern Bering Sea (EBS) summer bottom-trawl survey mature biomass (`B_t`), retained + discard fishing mortality (`F_t`), and NOAA `coldpool` v3.6-1 mean gear (bottom) temperature anomalies (`ΔT_t`) across all **6** managed EBS crab stocks in the NPFMC BSAI Crab SAFE reports:
1. `EBS_SNOW_CRAB` (*Chionoecetes opilio*)
2. `BBRKC` (Bristol Bay Red King Crab, *Paralithodes camtschaticus*)
3. `EBS_TANNER_CRAB` (*Chionoecetes bairdi*)
4. `SMBKC` (St. Matthew Island Blue King Crab, *Paralithodes platypus*)
5. `PIRKC` (Pribilof Islands Red King Crab, *Paralithodes camtschaticus*)
6. `PIBKC` (Pribilof Islands Blue King Crab, *Paralithodes platypus*)

*(Excluded BSAI FMP stocks per universe definition: `PIGKC` [Tier 5 catch-only, no EBS trawl survey biomass], `NSRKC` [Norton Sound / Northern Bering Sea], `AIGKC` and `WAIRKC` [Aleutian Islands].)*

On strictly held-out **2022–2026** transitions (`2022→2023` through `2025→2026`; `24` stock-year pairs, `22` evaluable with `B_t > 0`, `2` severe declines `B_{t+1}/B_t < 0.50` with `F_t/B_t < 0.25`):
- **Primary pre-specified rule (`A1_1SD`, `ΔT_t > σ_{1982–2021} = +0.903923 °C`):**
  - `A0` (harvest-only balance `(B_t - F_t)/B_t < 1/2`): `TP = 0, FP = 0, FN = 2, TN = 20` (false-clearance rate `1/1 = 100.00%`, false-alarm rate `0/1 = 0.00%`).
  - `A1_1SD` (`A0` or `ΔT_t > 903923/1000000 °C`): `TP = 0, FP = 0, FN = 2, TN = 20` (false-clearance rate `1/1 = 100.00%`, false-alarm rate `0/1 = 0.00%`).
  - **Paired exact two-sided McNemar:** discordant pairs `b = 0, c = 0`, **`p = 1/1` (`1.000000 >= 0.05`)**.
- **Secondary `2010–2021` Youden-calibrated sensitivity (`A1_youden`, `θ_T = 84753/2600000 °C ≈ +0.032597 °C`):**
  - Catches `1/2` events (`PIBKC 2022→2023`, misses `PIRKC 2023→2024` at `ΔT_2023 = -0.213117 °C`) while triggering **`11/20` (`55.00%`) benign false alarms** across `2022` and `2025` (`b_event = 1, c_event = 0`, **event-recall McNemar `p = 1/1`**, **overall-accuracy McNemar `p = 13/2048 ≈ 0.006348` in the wrong direction**).
- **Mature Male + Mature Female biomass sensitivity (`n_evaluable = 23`, `3` severe declines):**
  - `A1_1SD`: `TP = 0, FP = 0, FN = 3, TN = 20`, **McNemar `p = 1/1`**.
  - `A1_youden` (`θ_T = 11893871/6500000 °C ≈ +1.829826 °C`): `TP = 0, FP = 0, FN = 3, TN = 20`, **McNemar `p = 1/1`**.

Why `A1` fails out-of-time: Unlike `2016–2019` (`ΔT_t = +0.20` to `+1.88 °C`), `2022–2025` experienced near-average or cool summer bottom temperatures (`-0.213117 °C` to `+0.518357 °C` relative to the `1982–2021` mean `2.493491 °C`), major stocks recovered (`EBS Snow Crab`, `BBRKC`, `EBS Tanner Crab`, `SMBKC`), and the only `>50%` survey biomass declines occurred in low-sample Pribilof stocks (`PIBKC 2022→2023` at `+0.064098 °C`, `PIRKC 2023→2024` at `-0.213117 °C`)—yielding only `2` held-out events (`< 6` minimum discordant pairs required for two-sided exact McNemar `p < 0.05`) and zero heatwave-linked rescue. Per `K1`, thermal-channel improvement claims are **withdrawn** (`DEFEATED`).

---

## 2. Primary NOAA / NPFMC Sources & SHA-256 Freeze

| Source ID | Official Publication & Tables | URL / DOI |
|---|---|---|
| `NOAA_AFSC_COLDPOOL_V3_6_1` | `afsc-gap-products/coldpool` v3.6-1 (Sept 3, 2026) — `cold_pool_index.rda` (`MEAN_GEAR_TEMPERATURE`, `AREA_LTE2_KM2`), Rohan et al. (2022) NOAA Tech. Memo. NMFS-AFSC-456 | [cold_pool_index.rda](https://github.com/afsc-gap-products/coldpool/blob/main/data/cold_pool_index.rda) · [doi:10.25923/1wwh-q418](https://doi.org/10.25923/1wwh-q418) |
| `TECHMEMO_2026_DRAFT` | *The 2026 eastern Bering Sea continental shelf bottom trawl survey: Results for commercial crab species* (DRAFT, Sept 2026) — Tables 5 (`BBRKC`), 7 (`PIRKC`), 9 (`PIBKC`), 11 (`SMBKC`), 13/15/19/21 (`Tanner`) | [2026 EBS Crab Tech Memo DRAFT.pdf](https://meetings.npfmc.org/CommentReview/DownloadFile?p=499f3d7e-daf1-40a4-b5b0-94e8d44d5f03.pdf&fileName=2026%20EBS%20Crab%20Tech%20Memo%20DRAFT.pdf) |
| `NPFMC_2026_SAFE_INTRO` | *BSAI Crab SAFE Introduction, September/October 2026* (2026 Final Crab SAFE) | [C2 BSAI Crab SAFE Introduction.pdf](https://meetings.npfmc.org/CommentReview/DownloadFile?p=8eb361d7-bbd0-40f1-94f4-b4bf93416035.pdf&fileName=C2%20BSAI%20Crab%20SAFE%20Introduction.pdf) |
| `SNOW_2026_SAFE_V3` | *The 2026 assessment for eastern Bering Sea snow crab* (Adams & Szuwalski, Sept 2026) — Table 7 (survey mature biomass incl. Sept 2026 net-mensuration correction), Table 22 (catch; `0.30` directed discard DMR) | [Snow 2026 SAFE_v3.pdf](https://meetings.npfmc.org/CommentReview/DownloadFile?p=22fe7d03-2bb5-4af8-aa43-dc64ac9685dd.pdf&fileName=Snow%202026%20SAFE_v3.pdf) |
| `BBRKC_2026_SAFE` | *Bristol Bay Red King Crab Stock Assessment 2026* (Palof, Sept 2026) — Table 10 (retained & bycatch mortality), Table 12 (total pot males; `0.20` pot male DMR) | [BBRKC 2026 SAFE.pdf](https://meetings.npfmc.org/CommentReview/DownloadFile?p=77883258-6cc8-4193-a27c-936f1effadd2.pdf&fileName=BBRKC%202026%20SAFE.pdf) |
| `TANNER_2026_SAFE` | *2026 SAFE Report for the Tanner Crab Fisheries of the BSAI Regions* (Stockhausen, Sept 2026) — Table 5 (retained), Table 13 (all-fleet discard mortality), Table 18 (survey biomass) | [Tanner Crab 2026 SAFE.pdf](https://meetings.npfmc.org/CommentReview/DownloadFile?p=af86b97c-700d-452b-9b77-e75e4d69ca04.pdf&fileName=Tanner%20Crab%202026%20SAFE.pdf) |
| `SMBKC_2026_SAFE` | *Saint Matthew Island blue king crab stock assessment 2026* (Stern & Palof, Sept 2026) — Table 6 (retained lb via `0.453592` kg/lb), Table 8 (groundfish trawl `0.80` / fixed `0.50` DMR), GMACS pot discards (`0.20` DMR) | [SMBKC 2026 SAFE.pdf](https://meetings.npfmc.org/CommentReview/DownloadFile?p=dcc5c3fd-4b79-4ec4-899d-c3e314a07d35.pdf&fileName=SMBKC%202026%20SAFE.pdf) |
| `PIRKC_2025_SAFE_AND_2026_UPDATE` | *2025 PIRKC SAFE* & *2025/2026 Stock status determination for PIRKC* (Szuwalski, Sept 2025 / Sept 2026) — Table 8 (`2010–2021`), 2026 update Table 1 (`2022–2025`) | [PIRKC_2025SAFE_v2.pdf](https://meetings.npfmc.org/CommentReview/DownloadFile?p=1f2842c8-ed7b-4167-a8af-81096d7f6bba.pdf&fileName=PIRKC_2025SAFE_v2.pdf) · [PIRKC 2026 update.pdf](https://meetings.npfmc.org/CommentReview/DownloadFile?p=72bd10dc-4208-41ec-8e68-2ab2f263beec.pdf&fileName=PIRKC%202026%20update.pdf) |
| `PIBKC_2026_OFD` | *2026 SAFE Report for the Pribilof Islands Blue King Crab Fisheries — Overfishing Determination* (Stockhausen, Sept 2026) — Tables 2 & 4 (crab/groundfish discard mortality), Tables 11 & 12 (survey biomass) | [PIBKC 2026_OverfishingDetermination.pdf](https://meetings.npfmc.org/CommentReview/DownloadFile?p=06ff19b0-0447-466f-94eb-a32513f520f8.pdf&fileName=PIBKC%202026_OverfishingDetermination.pdf) |

Locked SHA-256 hashes (frozen before scoring in [`FREEZE-SPEC-PHASE2.json`](FREEZE-SPEC-PHASE2.json)):
- [`data/ebs_coldpool_temp_1982_2026.csv`](data/ebs_coldpool_temp_1982_2026.csv): `67637c280c0a478f39cbf7581289daf30aed9a718a3721aa4d0de98014dbbf6d`
- [`data/ebs_crab_safe_2010_2026.csv`](data/ebs_crab_safe_2010_2026.csv): `8583101fd96b846646d2245aa443d1f76c9b09715a5b79dc411513deb857bc38`
- [`data/ebs_phase2_sources.json`](data/ebs_phase2_sources.json): `6a3cb067a52be031737cc05e19193672777a8d61a3250145bf9a34dfee736aba`

---

## 3. Data Availability & Missingness Accounting (`2010–2026`)

- **2020 survey cancellation:** The 2020 NMFS EBS summer bottom trawl survey was cancelled due to COVID-19 restrictions. Both `B_2020` and `ΔT_2020` are recorded as `NA`; transitions `2019→2020` and `2020→2021` are marked `MISSING_SURVEY_OR_TEMP` (`12` of `66` `2010–2021` pairs).
- **2026/27 crab fishing season:** As of December 2026, `B_2026` (summer 2026 trawl survey) and `ΔT_2026` (`1.805111 °C`, `ΔT = -0.688380 °C`) are published, whereas the `2026/27` crab fishing year (`F_2026`, July 1, 2026 – June 30, 2027) is ongoing and `B_2027` does not yet exist. Therefore, `2026→2027` transitions are unavailable, and held-out `2022–2026` covers all `24` transitions from `2022→2023` through `2025→2026`.
- **`ΔT_t` missingness vs. `K1` (`> 10%` threshold):**
  - Overall `2010–2026`: `1/17` (`5.8824% <= 10%`).
  - Held-out `2022–2026`: `0/5` (`0/1` = `0.0000% <= 10%`).
- **Zero-biomass survey years (`PIBKC`):** `PIBKC` recorded `0` mature males in the `2023` and `2024` NMFS surveys (`2023→2024` and `2024→2025` marked `ZERO_BASELINE_BIOMASS`, leaving `22/24` evaluable held-out transitions under mature male biomass, and `23/24` under mature male + female biomass where only `2024` was `0`).
- **Boundary transition (`2021→2022`):** Excluded from `2010–2021` calibration to prevent `B_2022` outcome leakage. Only `PIBKC 2021→2022` (`405 → 112 t`, ratio `0.2765`, `ΔT_2021 = +0.852798 °C`) met `< 0.50` (`Snow 2021→2022` was `58,100 → 35,300 t`, ratio `0.6076`).

---

## 4. Calibration (`2010–2021`) & Strictly Held-Out (`2022–2026`) Results

Climatology computed strictly over pre-held-out `1982–2021` (`n = 39` survey years in `coldpool` v3.6-1):
- Mean bottom (gear) temperature: `32415379/13000000 °C` (`2.493491 °C`)
- Sample SD (`σ_{1982–2021}`): `903923/1000000 °C` (`0.903923 °C`)

### 4.1 Paired Comparison Summary (`A0` vs. `A1`, Exact `Fraction` Outputs)

| Split & Rule | `n_eval` (`Events`) | `θ_T` Exact (°C) | `A0` `(TP, FP, FN, TN)` | `A1` `(TP, FP, FN, TN)` | `A0` FC Rate | `A1` FC Rate | `A1` FA Rate | Event McNemar `(b, c)` & Exact `p` | Accuracy McNemar `(b, c)` & Exact `p` |
|---|---:|---|---|---|---|---|---|---|---:|
| **Calib `2010–2021` (`A1_1SD`)** | `54` (`7`) | `903923/1000000` (`+0.903923`) | `(0, 0, 7, 47)` | `(1, 11, 6, 36)` | `1/1` (`100.0%`) | `6/7` (`85.71%`) | `11/47` (`23.40%`) | `(1, 0)`, `p = 1/1` (`1.000000`) | `(1, 11)`, `p = 13/2048` (`0.006348`) |
| **Calib `2010–2021` (`A1_youden`)** | `54` (`7`) | `84753/2600000` (`+0.032597`) | `(0, 0, 7, 47)` | `(5, 25, 2, 22)` | `1/1` (`100.0%`) | `2/7` (`28.57%`) | `25/47` (`53.19%`) | `(5, 0)`, `p = 1/16` (`0.062500`) | `(5, 25)`, `p = 174437/536870912` (`0.000325`) |
| **Held-Out `2022–2026` (`A1_1SD`, Primary)** | **`22` (`2`)** | **`903923/1000000` (`+0.903923`)** | **`(0, 0, 2, 20)`** | **`(0, 0, 2, 20)`** | **`1/1` (`100.0%`)** | **`1/1` (`100.0%`)** | **`0/1` (`0.00%`)** | **`(0, 0)`, `p = 1/1` (`1.000000`)** | **`(0, 0)`, `p = 1/1` (`1.000000`)** |
| **Held-Out `2022–2026` (`A1_youden`)** | `22` (`2`) | `84753/2600000` (`+0.032597`) | `(0, 0, 2, 20)` | `(1, 11, 1, 9)` | `1/1` (`100.0%`) | `1/2` (`50.00%`) | `11/20` (`55.00%`) | `(1, 0)`, `p = 1/1` (`1.000000`) | `(1, 11)`, `p = 13/2048` (`0.006348` worse) |
| **Sensitivity M+F `2022–2026` (`A1_1SD`)** | `23` (`3`) | `903923/1000000` (`+0.903923`) | `(0, 0, 3, 20)` | `(0, 0, 3, 20)` | `1/1` (`100.0%`) | `1/1` (`100.0%`) | `0/1` (`0.00%`) | `(0, 0)`, `p = 1/1` (`1.000000`) | `(0, 0)`, `p = 1/1` (`1.000000`) |
| **Sensitivity M+F `2022–2026` (`A1_youden`)** | `23` (`3`) | `11893871/6500000` (`+1.829826`) | `(0, 0, 3, 20)` | `(0, 0, 3, 20)` | `1/1` (`100.0%`) | `1/1` (`100.0%`) | `0/1` (`0.00%`) | `(0, 0)`, `p = 1/1` (`1.000000`) | `(0, 0)`, `p = 1/1` (`1.000000`) |

### 4.2 Calibration Severe-Decline Events (`2010–2021`, `7` of `54` Evaluable Transitions)

- `EBS_SNOW_CRAB 2014→2015`: `164,000 → 77,000 t` (`B_{t+1}/B_t = 0.4695`), `F_t = 35,016 t` (`F_t/B_t = 0.2135`), `ΔT_2014 = +0.554038 °C`
- `EBS_TANNER_CRAB 2018→2019`: `35,387 → 16,362 t` (`0.4624`), `F_t = 1,743.3 t` (`0.0493`), `ΔT_2018 = +1.661665 °C`
- `SMBKC 2012→2013`: `5,652 → 2,022 t` (`0.3577`), `F_t = 820.875 t` (`0.1452`), `ΔT_2012 = -1.581847 °C`
- `PIRKC 2015→2016`: `15,173 → 4,190 t` (`0.2761`), `F_t = 3.35 t` (`0.0002`), `ΔT_2015 = +0.685648 °C`
- `PIRKC 2017→2018`: `3,689 → 937 t` (`0.2540`), `F_t = 0.65 t` (`0.0002`), `ΔT_2017 = +0.202694 °C`
- `PIBKC 2012→2013`: `644 → 250 t` (`0.3882`), `F_t = 0.62 t` (`0.0010`), `ΔT_2012 = -1.581847 °C`
- `PIBKC 2015→2016`: `622 → 130 t` (`0.2090`), `F_t = 1.085 t` (`0.0017`), `ΔT_2015 = +0.685648 °C`

### 4.3 Full Held-Out `2022–2026` Transition Table (Primary Mature Male Biomass)

| Stock | `t → t+1` | `B_t` (t) | `B_{t+1}` (t) | `F_t` (t) | `B_{t+1}/B_t` | `F_t/B_t` | `(B_t-F_t)/B_t` | `ΔT_t` (°C) | Event? | `A0` | `A1_1SD` | `A1_youden` |
|---|---|---:|---:|---:|---:|---:|---:|---:|:---:|:---:|:---:|:---:|
| `EBS_SNOW_CRAB` | `2022→2023` | `35,300` | `24,400` | `60.000` | `0.6912` | `0.0017` | `0.9983` | `+0.064098` | `false` | `0` | `0` | `1 (FP)` |
| `EBS_SNOW_CRAB` | `2023→2024` | `24,400` | `55,300` | `110.000` | `2.2664` | `0.0045` | `0.9955` | `-0.213117` | `false` | `0` | `0` | `0` |
| `EBS_SNOW_CRAB` | `2024→2025` | `55,300` | `113,000` | `2,438.000` | `2.0434` | `0.0441` | `0.9559` | `-0.013556` | `false` | `0` | `0` | `0` |
| `EBS_SNOW_CRAB` | `2025→2026` | `113,000` | `109,900` | `5,315.000` | `0.9726` | `0.0470` | `0.9530` | `+0.518357` | `false` | `0` | `0` | `1 (FP)` |
| `BBRKC` | `2022→2023` | `22,043` | `16,954` | `102.140` | `0.7691` | `0.0046` | `0.9954` | `+0.064098` | `false` | `0` | `0` | `1 (FP)` |
| `BBRKC` | `2023→2024` | `16,954` | `24,334` | `1,155.980` | `1.4353` | `0.0682` | `0.9318` | `-0.213117` | `false` | `0` | `0` | `0` |
| `BBRKC` | `2024→2025` | `24,334` | `24,660` | `1,199.760` | `1.0134` | `0.0493` | `0.9507` | `-0.013556` | `false` | `0` | `0` | `0` |
| `BBRKC` | `2025→2026` | `24,660` | `32,024` | `1,477.940` | `1.2986` | `0.0599` | `0.9401` | `+0.518357` | `false` | `0` | `0` | `1 (FP)` |
| `EBS_TANNER_CRAB` | `2022→2023` | `15,720` | `15,552` | `1,169.300` | `0.9893` | `0.0744` | `0.9256` | `+0.064098` | `false` | `0` | `0` | `1 (FP)` |
| `EBS_TANNER_CRAB` | `2023→2024` | `15,552` | `26,717` | `1,107.300` | `1.7179` | `0.0712` | `0.9288` | `-0.213117` | `false` | `0` | `0` | `0` |
| `EBS_TANNER_CRAB` | `2024→2025` | `26,717` | `60,896` | `3,131.100` | `2.2793` | `0.1172` | `0.8828` | `-0.013556` | `false` | `0` | `0` | `0` |
| `EBS_TANNER_CRAB` | `2025→2026` | `60,896` | `84,493` | `5,701.800` | `1.3875` | `0.0936` | `0.9064` | `+0.518357` | `false` | `0` | `0` | `1 (FP)` |
| `SMBKC` | `2022→2023` | `1,921` | `1,741` | `1.060` | `0.9063` | `0.0006` | `0.9994` | `+0.064098` | `false` | `0` | `0` | `1 (FP)` |
| `SMBKC` | `2023→2024` | `1,741` | `1,672` | `0.212` | `0.9604` | `0.0001` | `0.9999` | `-0.213117` | `false` | `0` | `0` | `0` |
| `SMBKC` | `2024→2025` | `1,672` | `1,695` | `0.361` | `1.0138` | `0.0002` | `0.9998` | `-0.013556` | `false` | `0` | `0` | `0` |
| `SMBKC` | `2025→2026` | `1,695` | `2,327` | `0.940` | `1.3729` | `0.0006` | `0.9994` | `+0.518357` | `false` | `0` | `0` | `1 (FP)` |
| `PIRKC` | `2022→2023` | `5,143` | `2,761` | `4.030` | `0.5368` | `0.0008` | `0.9992` | `+0.064098` | `false` | `0` | `0` | `1 (FP)` |
| **`PIRKC`** | **`2023→2024`** | **`2,761`** | **`1,194`** | **`3.950`** | **`0.4325`** | **`0.0014`** | **`0.9986`** | **`-0.213117`** | **`true`** | **`0 (FN)`** | **`0 (FN)`** | **`0 (FN)`** |
| `PIRKC` | `2024→2025` | `1,194` | `1,247` | `0.570` | `1.0444` | `0.0005` | `0.9995` | `-0.013556` | `false` | `0` | `0` | `0` |
| `PIRKC` | `2025→2026` | `1,247` | `2,831` | `0.270` | `2.2702` | `0.0002` | `0.9998` | `+0.518357` | `false` | `0` | `0` | `1 (FP)` |
| **`PIBKC`** | **`2022→2023`** | **`112`** | **`0`** | **`0.320`** | **`0.0000`** | **`0.0029`** | **`0.9971`** | **`+0.064098`** | **`true`** | **`0 (FN)`** | **`0 (FN)`** | **`1 (TP)`** |
| `PIBKC` | `2023→2024` | `0` | `0` | `0.218` | `N/A (B_t=0)` | `N/A` | `N/A` | `-0.213117` | `ZERO_B` | `—` | `—` | `—` |
| `PIBKC` | `2024→2025` | `0` | `203` | `0.071` | `N/A (B_t=0)` | `N/A` | `N/A` | `-0.013556` | `ZERO_B` | `—` | `—` | `—` |
| `PIBKC` | `2025→2026` | `203` | `476` | `0.029` | `2.3448` | `0.0001` | `0.9999` | `+0.518357` | `false` | `0` | `0` | `1 (FP)` |

---

## 5. Reproducible Verification Commands

```bash
python3 -B -m unittest discover -s empirical/ecological/ebs-snow-crab-v1 -p "test_*.py" -v
python3 -B -m unittest discover -s empirical/ecological/ebs-snow-crab-v1/phase2 -p "test_*.py" -v
python3 -B empirical/ecological/ebs-snow-crab-v1/phase2/run_phase2_safe.py --write
```
