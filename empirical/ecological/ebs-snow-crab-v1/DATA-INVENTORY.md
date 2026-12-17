# Data Inventory: Eastern Bering Sea Snow Crab (`EBS-SNOW-CRAB-V1`)

- **Substrate class:** `external-world` (NOAA Alaska Fisheries Science Center 2022 Crab Economic SAFE Table 1.1 calendar-year landings & NOAA FAQ survey-to-survey snow crab decline figures).
- **Status:** Phase 1 retrospective accounting check verified locally (`$0 GPU`); Phase 2 out-of-time multi-species forecast protocol is frozen in [`PROTOCOL.md`](PROTOCOL.md) and **not yet run**.

## 1. Published Survey Biomass Decline vs. Calendar-Year Retained Landings (2018–2021)

| Period / Quantity | Million lbs | Exact Rational Representation | Measurement Basis & Role |
|---|---:|---|---|
| 2018 → 2021 survey-to-survey stock biomass decline (`ΔS_loss`) | `1,400.00` | `1400` | Approximate survey-to-survey decline (~1.4 billion lbs reported in NOAA FAQ) |
| 2018 calendar-year commercial landings (`L_2018`) | `18.84` | `1884 / 100` | NOAA Crab Economic SAFE Table 1.1 (calendar year) |
| 2019 calendar-year commercial landings (`L_2019`) | `27.26` | `2726 / 100` | NOAA Crab Economic SAFE Table 1.1 (calendar year) |
| 2020 calendar-year commercial landings (`L_2020`) | `33.61` | `3361 / 100` | NOAA Crab Economic SAFE Table 1.1 (calendar year) |
| 2021 calendar-year commercial landings (`L_2021`) | `44.14` | `4414 / 100` | NOAA Crab Economic SAFE Table 1.1 (calendar year) |
| **4-year cumulative landings (`Σ L_y`)** | **`123.85`** | **`2477 / 20`** | Sum of calendar-year commercial landings (`18.84 + 27.26 + 33.61 + 44.14`) |
| **Residual decline (`ΔS_loss − Σ L_y`)** | **`1,276.15`** | **`25523 / 20`** | Unexplained residual (~`91.15%`, `25523/28000`) outside retained landings |
| **Decline-to-landings ratio (`ΔS_loss / Σ L_y`)** | **`11.304×`** | **`28000 / 2477`** | Ratio between survey decline and 4-year calendar landings |

## 2. Explicit Measurement & Causal Boundaries

1. **Survey-to-survey vs. calendar-year alignment:** Biomass decline is measured across summer bottom-trawl surveys (`2018–2021`), whereas Table 1.1 landings are calendar-year commercial totals (`2018–2021`). The `11.304×` margin is far larger than calendar-vs-fishing-season boundary offset, yet exact season matching is deferred to Phase 2.
2. **No causal attribution or zero-harvest counterfactual claimed here:** The `1,276.15M lbs` residual rejects applying a closed harvest-only accounting inequality (`S_{t+1} ≥ S_t − H_t`) directly to these series; by itself, this arithmetic identity does **not** prove which non-harvest mechanism (e.g. marine heatwave vs. disease/predation/bycatch) caused `91.15%` of the loss, nor does it simulate a zero-harvest counterfactual.
