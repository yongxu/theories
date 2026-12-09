# `EMP1-E3` Single-Shot Blind Results (`NS-09` SCR + `NS-08` Pupillometry)

> **Status:** `COMPLETED_SINGLE_SHOT_BLIND_EVALUATION` (`0 / 5 PASS`, `5 / 5 DEFEATED` — preserved verbatim per Rule 2, zero post-hoc tuning)  
> **Protocol & Freeze:** [`PROTOCOL.md`](PROTOCOL.md) · [`FREEZE-SPEC.json`](FREEZE-SPEC.json)  
> **Machine Outputs:** [`results/e3_results.json`](results/e3_results.json) · [`results/daoli_trajectory_ledger.json`](results/daoli_trajectory_ledger.json)  
> **Firewall 1 (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`  
> **Firewall 2 (`独 ⊭`):** `PARAM_INDEP_UNDECIDABLE`

---

## 1. Scoreboard (`0 PASS`, `5 DEFEATED`)

| Hypothesis | Dataset | Measured Outcome | Pre-Registered Verdict |
| :--- | :--- | :--- | :---: |
| **`E3a_H1_reinstatement_revival_present`** | Zenodo `5648055` (`N = 61` subjects, `488` test points) | `mean(REIN[1..2] - EX[8..9]) = -0.056497` (`p = 0.645335`) | **`DEFEATED`** |
| **`E3a_H2_dual_trace_beats_single_rw`** | Zenodo `5648055` (`ACQ+EX` fit -> blind `REIN+REEX`) | `RMSE 1.139265` vs `R1_SingleRW 1.123245` (`adv = -0.01602`, `p = 0.988401`) | **`DEFEATED`** |
| **`E3a_H3_dual_trace_beats_hysteresis_rival`** | Zenodo `5648055` (`ACQ+EX` fit -> blind `REIN+REEX`) | `RMSE 1.139265` vs `R2_SingleHysteresis 1.130287` (`adv = -0.008978`, `p = 0.907309`) | **`DEFEATED`** |
| **`E3b_H1_pupil_tracks_unexpected_uncertainty`** | `Adalearn_Pupil` (`N = 28` subjects, `session >= 12`) | Held-out `r(u_unexp, pupil) = -0.0520` (`p(>0) = 0.9988`; OLS RMSE adv vs `R1` `+0.001862`, `p = 0.007899`, failed joint `r > 0` gate) | **`DEFEATED`** |
| **`E3b_H2_cp_reset_predicts_behavioral_lr`** | `Adalearn_Pupil` (`N = 28` subjects, `0 <= dist_cp <= 3`) | Overall `r = 0.077681` vs `R1 = 0.021726` & `R2 = 0.073460`; CP RMSE adv `+0.001326` vs `R1` (`p = 0.289371`) and `+0.001272` vs `R2` (`p = 0.258674`) | **`DEFEATED`** |

---

## 2. Honest Scientific Diagnosis (Post-Freeze Observations, Unchanged Thresholds)

1. **`E3a` (`NS-09` SCR):** In this Hamburg intolerance-of-uncertainty z-scored SCR cohort (`Zenodo 5648055`), the reinstatement phase (`REIN`) did not exhibit a mean `CS+ - CS-` rebound above late extinction (`-0.0565`), so a dual-trace disinhibition model predicted positive revival where empirical differential SCR stayed flat/noisy, losing in blind RMSE to simpler decay (`R1_SingleRW`). Notice that this dataset uses a 2-day within-context US reinstatement rather than a clean ABA spatial/contextual shift.
2. **`E3b` (`NS-08` Pupillometry):** Our purely causal fixed-hazard (`h = 0.03`) change-point posterior `u_unexp` showed positive behavioral learning-rate correlation (`r = 0.0777` vs `0.0217` for `|RPE|`) and lower held-out pupil OLS RMSE than `R1_FixedAlphaRW` (`p = 0.0079`), **but** its pre-outcome/baseline-corrected sign in the `[0.30s, 1.39s]` window was negative (`r = -0.0520`, likely reflecting inverse baseline-subtraction dynamics or post-outcome pupil latency mismatch in the pre-epoched Adalearn window) and failed `p < 0.05` on change-point LR RMSE. Per Rule 2, all five verdicts stand verbatim as **`DEFEATED`**.

---

## 3. Reproduction

```bash
python3 -B -O -m unittest experiments/emp1-e3-neuro-public-blind/test_e3.py -v
```
