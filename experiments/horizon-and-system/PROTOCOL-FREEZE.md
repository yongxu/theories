# `EV19` Stage 2 — Pre-Registered Rival-Discriminating Protocol Freeze

> **Freeze Anchor (`FREEZE-SPEC.json`):**
> - **SHA-256:** `59e11967c35b155b0c1ba72778be086feb6ee95742dc441c4c8a5ef3e8b3f148`
> - **Status:** `frozen_awaiting_ren_download_authorization` (`data_opened: false`, `data_downloaded: false`)
> - **Boundary:** `overall_certification: NEVER_CERTIFIED_BY_FINITE_LOGS` ([`AGENTS.md`](../../AGENTS.md) Rule 2 & Rule 7)
> - **Stage 1 Selection:** [`SCOUT-AND-SELECTION.md`](SCOUT-AND-SELECTION.md) (`Sanchez & Gore 2013`, *PLOS Biology*, CC-BY 4.0)

---

## 1. Shared Inputs & Calibration Split Rule

- **Identical input tuple for every model:** `(initial_total_density_N0, initial_cooperator_fraction_f0, daily_dilution_factor_D, sucrose_concentration_pct)` (plus early-window cheater frequency delta `delta_f_cheat` for `R1_PriceSelectionSign` only).
- **Split rule:** Fit at most **1 scalar threshold per calibration regime** on `odd_indexed_dilution_regimes_only`; score blindly on `even_indexed_dilution_regimes_blind` without touching parameter counts.

---

## 2. Models Competed on Identical Inputs

1. **`M_H` — Coupled Cooperator-Support Horizon (`EV17` / `EV18` Account):**
   - `M_eff(N_0, f_0, D) = f_0 * N_0 - N_need(D)` (`SURVIVE` iff `M_eff >= 0`; else `COLLAPSE` on or before crossing upper bound `T_cross <= ceil((f_0 * N_0) / max(draw_excess, eps))`).
2. **`R1_PriceSelectionSign` — Within-Population Cheater Selection Sign:**
   - `delta_f_cheat = f_cheat(t_1) - f_cheat(t_0)`; predicts `COLLAPSE` iff `delta_f_cheat > 0` (`EV17` tests same sign across opposite fates).
3. **`R2_DensityOnlyAllee` — Uncoupled Total-Density Allee Threshold:**
   - `N_0 >= N_crit(D)` (identical 1-scalar parameter budget per `D`, ignoring `f_0`).
4. **`R3_PublishedMechanisticODE` — Sanchez & Gore Published 2D Cooperative-Growth ODE:**
   - Included explicitly as an **equivalence control**, NOT a superiority target (honoring [`2026-11-30-no-toy-work-the-link-to-complete.md`](../../sources/15-codex-theory-conversations/2026-11-30-no-toy-work-the-link-to-complete.md)).

---

## 3. Pre-Registered Quantitative Predictions & Exact Defeat Criteria

| ID | Pre-Registered Prediction | Metric & Exact Threshold (Rationals) | Defeat / Non-Gain Rule (Kept Verbatim in `TESTS.md`) |
|---|---|---|---|
| **`P1`** | `delta_f_cheat > 0` holds in `>= 3/5` of both surviving and collapsing cohorts, so `R1` cannot separate fates while `M_H` beats `R1` on held-out balanced accuracy | `BalAcc(M_H) - BalAcc(R1) >= 1/5` (`0.20`), survivor positive-selection `>= 3/5`, collapser positive-selection `>= 3/5` | **`DEFEATED`** if `BalAcc(M_H) - BalAcc(R1) < 1/5` or positive cheater selection vanishes in survivors. |
| **`P2`** | On held-out equal-`N_0` / varied-`f_0` slices, `M_H` outperforms density-only `R2` under identical 1-scalar calibration budget | `BalAcc(M_H) - BalAcc(R2) >= 3/25` (`0.12`) | **`EQUIVALENT_NO_GAIN` or `DEFEATED`** if `BalAcc(M_H) - BalAcc(R2) < 3/25`. |
| **`P3`** | Collapsing cohorts cross below viability floor by the computed crossing bound `T_cross` | Coverage `>= 4/5` (`0.80`) | **`DEFEATED`** if on/before-bound fraction `< 4/5`. |
| **`P4_EQUIV`** | Against Sanchez & Gore's 2D mechanistic ODE `R3` on identical inputs | `|BalAcc(M_H) - BalAcc(R3)| <= 1/20` (`0.05`) | Explicitly logged as **`EQUIVALENT_MECHANISTIC_SUMMARY`** — **never** claimed as superiority. |

---

## 4. Non-Tested Scope & Rule 7 Stage 3 Gate

- **Explicitly outside scope:** `EV18`'s disjoint-donor plural loop is **NOT** tested here because `SUC2+` yeast cooperators directly consume the hydrolyzed glucose they produce.
- **Stage 3 Gate:** Before downloading `journal.pbio.1001547.s001–s004` (`PLOS Biology`, CC-BY 4.0, `~4 MB`), Ren must explicitly authorize the download.
