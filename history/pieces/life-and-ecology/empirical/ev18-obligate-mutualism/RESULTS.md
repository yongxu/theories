# `EV18` Single-Shot Blind Results: Disjoint-Donor Obligate Cross-Feeding (`Zenodo 14992670`)

> **Status:** `COMPLETED_SINGLE_SHOT_BLIND_EVALUATION` (`4 / 4 PASS` — single-shot after SHA-256 lock on 168 files)  
> **Scout & Protocol:** [`SCOUT-AND-SELECTION.md`](SCOUT-AND-SELECTION.md) · [`PROTOCOL-FREEZE.md`](PROTOCOL-FREEZE.md) · [`FREEZE-SPEC.json`](FREEZE-SPEC.json)  
> **Machine Outputs:** [`results/ev18_results.json`](results/ev18_results.json) · [`results/daoli_trajectory_ledger.json`](results/daoli_trajectory_ledger.json)  
> **Firewall 1 (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`  
> **Firewall 2 (`独 ⊭`):** `PARAM_INDEP_UNDECIDABLE`

---

## 1. Scoreboard (`4 PASS`, `0 DEFEATED`)

| Hypothesis | Measured Wet-Lab Outcome (`48` Lineages / Plate) | Pre-Registered Verdict |
| :--- | :--- | :---: |
| **`EV18_H1_monoculture_collapse_obligate_dependence`** | `T1..T3` isolated `M` & `I` monocultures (`P4`) collapsed (`mean OD600 = 0.024403 < 0.05`) vs. `M+I` co-culture (`P2 = 0.543750`), `p = 0.0002` | **`PASS`** |
| **`EV18_H2_bottleneck_horizon_beats_wt_extrapolation`** | Blind `T7..T20` stressed co-culture (`P6` & `P9`, `96` wells): `M_EV18_PluralBottleneck` `RMSE = 0.238361` vs. `R1_WT_AdditiveStress` `RMSE = 0.405443` (adv `+0.167082`, `p = 0.0002`) | **`PASS`** |
| **`EV18_H3_stress_decouples_mutualism_survival`** | `T7..T15` lineage collapse (`OD600 <= 0.05`): `P2_MI_unstressed = 0.0000`, `P5_WT_salinity3 = 0.0000`, `P8_WT_pnp04 = 0.0000` vs. **`P6_MI_salinity3 = 0.5208`** (`p = 0.0002`) & **`P9_MI_pnp04 = 1.0000`** (`p = 0.0002`) | **`PASS`** |
| **`EV18_H4_mean_safe_tail_collapse_fibersplit`** | `12` transfer strata exhibited `mean_OD600 > 0.05` alongside `>= 10%` collapsed lineages (e.g., `P6 T11`: `mean = 0.0610` with **`75.0%` collapsed**; `P6 T14`: `mean = 0.0675` with **`62.5%` collapsed**; `P6 T20`: `mean = 0.1968` with **`27.08%` collapsed**) | **`PASS`** |

---

## 2. Scientific Note & Scope Boundary

1. **Closing the `EV19-v2` Plural-Loop Gap:** Where `EV19-v2` (*P. aeruginosa* pyoverdine) could only test a single-species public good, `EV18` directly tests a two-donor obligate auxotroph cross-feeding loop (`ΔmetA + ΔilvD`). Under identical `Salinity=3` and `PNP=0.4` stressors, prototrophic `WT` controls suffered **`0%`** lineage collapse, whereas obligate mutualist co-cultures collapsed at **`52.1%`** and **`100%`** in `T7..T15`.
2. **Honest Blind Spot (`CONE_UNREFUTABLE_BLIND_SPOT`):** Bulk `OD600` cannot separate mutualist persistence from de novo evolutionary reversion to metabolic autonomy in surviving `P6` lineages (as analyzed in Melero-Jiménez et al. via selective plating/sequencing). Preserved under `NEVER_CERTIFIED_BY_FINITE_LOGS`.

---

## 3. Reproduction

```bash
python3 -B -O -m unittest experiments/ev18-obligate-mutualism/test_ev18.py -v
```
