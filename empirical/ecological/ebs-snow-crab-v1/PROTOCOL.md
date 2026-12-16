# Phase 2 Pre-Frozen Out-of-Time Protocol (`EBS-SNOW-CRAB-V1`)

- **Current status:** `FROZEN_NOT_RUN` (Phase 1 closed-bay balance premise rejection verified on published 2018–2021 aggregates; Phase 2 out-of-time validation awaits external SAFE / survey ingestion).
- **Target construct:** Distinguishing harvest-driven stock drawdown (`closed-bay balance` compatible) from coupled thermal/natural-mortality regime exhaustion (`exogenous shock` channel) **before** post-collapse fishery closure.

## 1. Pre-Registered Phase 2 Hypotheses & Observables

1. **Primary empirical split (`H1` — Observation Split in the Wild):** On held-out NOAA SAFE Bering Sea crab & groundfish stock-years (`2022–2025` out-of-time split, strictly disjoint from 2018–2021 discovery years), harvest-only telemetry (`(S_t, H_t)`) cannot separate collapse years from stable years within the same harvest-to-biomass band, whereas adding a bottom-temperature / caloric-demand exogenous channel strictly reduces out-of-sample false clearance.
2. **Boundary / kill rule (`K1`):** If adding pre-specified NOAA bottom-temperature anomaly observables yields `<= 0` out-of-time improvement over lagged `(S_t, H_t)` across the held-out Bering Sea stocks, or fails to reduce serious miss rates on pre-closure transitions (`p >= 0.05` two-sided paired exact test), reject the Phase 2 thermal-channel augmentation claim (`DEFEATED`) and keep it recorded verbatim.

## 2. Safeguards

- Phase 1 aggregate verification in [`verify_balance_rejection.py`](verify_balance_rejection.py) uses exact `Fraction` / `Decimal` arithmetic (`0` bare `assert`s, `0` floats) and is SHA-256 locked by [`FREEZE-SPEC.json`](FREEZE-SPEC.json).
- Phase 2 out-of-time data files must be hashed before scoring and must not reuse 2018–2021 snow crab aggregates as held-out evaluation points.
