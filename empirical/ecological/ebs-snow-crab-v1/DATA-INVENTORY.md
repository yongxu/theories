# Data Inventory: Eastern Bering Sea Snow Crab (`EBS-SNOW-CRAB-V1`)

- **Substrate class:** `external-world` (published NOAA Alaska Fisheries Science Center Eastern Bering Sea Crab SAFE assessments & Szuwalski et al., 2023, *Science* `382:306–310`).
- **Status:** Phase 1 premise-rejection accounting verified locally from published aggregate biomass and catch figures (`$0 GPU`); Phase 2 out-of-time multi-species forecast test is frozen in [`PROTOCOL.md`](PROTOCOL.md) and **not yet run**.

## 1. Published Aggregate Drop vs. Four-Season Retained Catch

| Period / Quantity | Million lbs | Exact Rational Representation | Role in Accounting |
|---|---:|---|---|
| 2018 → 2021 cumulative stock biomass decline (`ΔS_loss`) | `1,400.00` | `1400` | Total observed collapse magnitude (~1.4 billion lbs) |
| 2017/18 season commercial harvest (`H_1`) | `18.84` | `1884 / 100` | Recorded harvest draw |
| 2018/19 season commercial harvest (`H_2`) | `27.26` | `2726 / 100` | Recorded harvest draw |
| 2019/20 season commercial harvest (`H_3`) | `33.61` | `3361 / 100` | Recorded harvest draw |
| 2020/21 season commercial harvest (`H_4`) | `44.14` | `4414 / 100` | Recorded harvest draw |
| **4-season cumulative harvest (`Σ H_t`)** | **`123.85`** | **`2477 / 20`** | Maximum drop explainable by fishery harvest alone |
| **Non-harvest decline (`ΔS_loss − Σ H_t`)** | **`1,276.15`** | **`25523 / 20`** | **Residual external mortality / environment-driven collapse** |
| **Loss-to-harvest ratio (`ΔS_loss / Σ H_t`)** | **`11.304×`** | **`28000 / 2477`** | Exceeds closed-bay harvest accounting by more than `11×` |

## 2. Scope & Provenance Note

These figures come directly from published aggregate NOAA EBS snow crab assessments used here solely to test whether closed-bay harvest accounting (`S_{t+1} ≥ S_t − H_t`) is empirically adequate on a real collapsed fishery. Raw per-station trawl CSV ingestion and out-of-time multi-stock forecasting belong to Phase 2 ([`PROTOCOL.md`](PROTOCOL.md)).
