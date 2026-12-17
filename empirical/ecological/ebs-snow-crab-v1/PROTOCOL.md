# Phase 2 Pre-Frozen Out-of-Time Protocol (`EBS-SNOW-CRAB-V1`)

- **Current status:** `FROZEN_NOT_RUN` (Phase 1 retrospective premise-rejection accounting verified on published 2018–2021 aggregates; Phase 2 out-of-time evaluation awaits external NOAA SAFE dataset ingestion).
- **Target construct:** Testing whether adding an exogenous thermal-stress observable to harvest-only telemetry reduces false clearance of severe decline events out of time.

## 1. Pre-Registered Universe, Observables & Scoring Rules (Phase 2)

- **Stock universe:** All managed Eastern Bering Sea crab stocks in the NOAA NPFMC Crab SAFE reports with complete annual survey mature biomass (`B_t`), retained + discard fishing mortality (`F_t`), and bottom-temperature anomaly (`ΔT_t`) records across `2010–2026`.
- **Train / discovery vs. held-out split:** Any rule calibration uses strictly `2010–2021` stock-years; primary out-of-time scoring runs once on strictly unseen `2022–2026` stock-years.
- **Event definition (severe decline transition):** Year-over-year mature biomass decline exceeding `50%` (`B_{t+1} / B_t < 0.50`) where cumulative harvest ratio `F_t / B_t < 0.25`.
- **Primary paired comparison (`H1`):** Compare Baseline `A0` (harvest-only balance score `B_t - F_t`) against Augmented `A1` (`(B_t - F_t)` + pre-specified `ΔT_t` exceedance flag) on paired event recall and false-alarm rate at fixed specificity using two-sided exact McNemar (`p < 0.05` required).
- **Explicit kill rule (`K1`):** If `A1` fails to achieve strictly lower false-clearance rate on held-out `2022–2026` transitions at equal/lower benign false alarms (`McNemar p >= 0.05`), or if missingness breaks paired evaluation (`> 10%` missing `ΔT_t`), record **`DEFEATED` / `INCONCLUSIVE`** verbatim and withdraw thermal-channel improvement claims.

## 2. Safeguards

- Phase 1 aggregate check [`verify_balance_rejection.py`](verify_balance_rejection.py) uses exact `Fraction` / `Decimal` arithmetic (`0` bare `assert`s, `0` floats) and is SHA-256 locked by [`FREEZE-SPEC.json`](FREEZE-SPEC.json).
- Held-out `2022–2026` SAFE files must be SHA-256 hashed prior to scoring.
