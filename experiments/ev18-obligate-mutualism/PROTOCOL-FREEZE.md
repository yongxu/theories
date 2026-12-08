# `EV18` Pre-Registered Protocol: Disjoint-Donor Obligate Mutualism (`ER_mutualism`)

> **Status:** `PRE-REGISTERED / NO-PEEKING BLIND EVALUATION`
> **Firewall 1 (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`
> **Firewall 2 (`独 ⊭`):** `PARAM_INDEP_UNDECIDABLE`

## 1. Plate & Well Definitions (Fixed Before Data Evaluation)

- **Plate layout:** 96-well checkerboard (`Culture_position`: 48 `culture` wells, 48 `control` blank wells). Blank-corrected growth per culture well: `OD600 = raw_OD - mean(control_wells_on_plate)`.
- **Extinction / collapse threshold:** `OD600 <= 0.05` (standard blank-corrected bacterial optical-density detection floor).
- **Plates evaluated (`Data/transfers/T1..T20/`):**
  - `P1` (`T1..T20`): `WT` monoculture, unstressed (`Salinity=0, PNP=0`)
  - `P2` (`T1..T20`): `M+I` obligate mutualism, unstressed (`Salinity=0, PNP=0`)
  - `P4` (`T1..T3`): isolated `M` and `I` monoculture controls (`Salinity=0, PNP=0`)
  - `P5` (`T4..T20`): `WT` monoculture, `Salinity=3`
  - `P6` (`T4..T20`): `M+I` obligate mutualism, `Salinity=3`
  - `P8` (`T4..T20`): `WT` monoculture, `PNP=0.4`
  - `P9` (`T4..T20`): `M+I` obligate mutualism, `PNP=0.4`

## 2. Calibration vs. Blind Held-Out Split

- **Calibration (`T1..T6`):** Fit plate-level baseline levels and stress shifts strictly on transfers `T1..T6` (`P1, P2, P4` and `T4..T6` of `P5, P6, P8, P9`).
- **Held-out blind test (`T7..T20`):** Predict mean OD600 trajectory and lineage survival rates across transfers `T7..T20` (`P2, P5, P6, P8, P9`).

## 3. Pre-Registered Hypotheses & Rule 2 Falsifiers

1. **`EV18_H1_monoculture_collapse_obligate_dependence`**: In `T1..T3`, isolated `M` and `I` monoculture wells (`P4`) show mean `OD600 < 0.05` (extinct) while `M+I` co-culture (`P2`) achieves `mean_OD600 > 0.20` (`permutation p < 0.01`).
2. **`EV18_H2_bottleneck_horizon_beats_wt_extrapolation`**: On blind `T7..T20` stressed obligate mutualism (`P6` Salinity=3 and `P9` PNP=0.4), the plural-bottleneck model `M_EV18_PluralBottleneck` (incorporating coupled partner-bottleneck decay from `T4..T6`) achieves strictly lower well-level OD600 RMSE than `R1_WT_AdditiveStress` (extrapolating `P2` baseline via `WT` stress ratios `P5/P1` and `P8/P1` without obligate coupling penalty) (`paired permutation p < 0.05`). **Falsifier:** If `R1` ties or beats `M_EV18` (`p >= 0.05`), record **`DEFEATED`** verbatim.
3. **`EV18_H3_stress_decouples_mutualism_survival`**: Across mid-horizon `T7..T15`, stressed obligate mutualism (`P6`, `P9`) exhibits a higher collapsed-well fraction (`OD600 <= 0.05`) than both unstressed `M+I` (`P2`) and stressed `WT` controls (`P5`, `P8`) (`permutation p < 0.05`).
4. **`EV18_H4_mean_safe_tail_collapse_fibersplit`**: At least one stressed `M+I` plate/transfer stratum in `T7..T20` exhibits `plate_mean_OD600 > 0.05` alongside `>= 10%` collapsed wells (`OD600 <= 0.05`), demonstrating mean-vs-tail `FiberSplit`.
