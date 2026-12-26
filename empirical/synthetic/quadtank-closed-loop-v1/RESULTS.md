# Results: Johansson (2000) Quadruple-Tank Closed-Loop Blind Gate 2 (`quadtank-closed-loop-v1`)

> **Automatic 4-Way Verdict**: **`KILL`** (Hard Stop — **Stages B/C/D Lean formalization remain LOCKED**; **zero `v2` retuning**)  
> **Honest `DE-31` provenance tag**: `external-standard-physics-sim` (published nonlinear ODE benchmark, K. H. Johansson, *IEEE Trans. Control Syst. Technol.* 8(3):456–465, 2000; **NOT** hardware / `external-world`)  
> **Discipline locks**: `DE-01..DE-40`, `T1-18` (zero coin/market metaphors), and `LOOP.md` `L11` (`open-unchanged`).  
> **Execution**: Single-shot blind Gate 2 (`--mode heldout`, `N = 120`: 30 per stratum, strictly disjoint seeds from `dev`), `284.54 s` on single-threaded macOS CPU. Zero frozen files were modified before or after execution.

---

## 1. Fail-Closed `FREEZE-SPEC.json` Verification

- `spec_path`: `empirical/synthetic/quadtank-closed-loop-v1/FREEZE-SPEC.json`
- `spec_sha256`: `53ca516134f6e8e068f116e2736d40eb639facb2f18e4cdacfbb4ce059893089`
- `mirror.freeze_locks.verify_freeze_spec`: `ok=True`, `total_verified=6`, `mismatched=0`, `missing_required=0`, `malformed=0`, `unsupported_layout=[]`
- `mirror.freeze_locks.audit_freeze_specs_no_live_code`: `[]` (`repo_live_code_violations_count=0`)
- Zero float JSON literals in `FREEZE-SPEC.json`.
- Note: `status.json` records `overall_verdict = "KILLED"` (matching `stats.py:classify_verdict` output `"KILL"`).

## 2. Full 12-Arm Blind Heldout Table (`N = 120`, 90 Non-Stationary + 30 Stationary)

| Arm | NonStat% | Drift% | PC1% | DE19% | Stat% | `M_viab` | `MSE_h` | `E_act` | `p_McN` (vs `M_Loop`) | `p_Wilc` (vs `M_Loop`) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `M_Loop` | 55.6% | 76.7% | **73.3%** | 16.7% | 100.0% | **0.5469** | 7.627 | 4.196 | - | - |
| `R1_SlidingRLS` | 47.8% | 93.3% | 16.7% | 33.3% | 100.0% | 0.4858 | 6.074 | 2.968 | 0.1553 | 0.0010 |
| `R2_AdaptiveKalman` | 24.4% | 30.0% | 23.3% | 20.0% | 100.0% | 0.4085 | **4.228** | 3.232 | 0.0000 | 0.0000 |
| `R3_FixedDualMPC` | 43.3% | 100.0% | 23.3% | 6.7% | 100.0% | 0.4698 | 8.304 | 2.163 | 0.0307 | 0.0657 |
| `R4_PersistenceDiurnal` | 20.0% | 16.7% | 43.3% | 0.0% | 100.0% | 0.4412 | 8.077 | 2.486 | 0.0000 | 0.0000 |
| `R5_PureL2_Online` | 41.1% | 100.0% | 20.0% | 3.3% | 100.0% | 0.4577 | 7.982 | 3.140 | 0.0147 | 0.0041 |
| `R6_VFF_CUSUM_RLS` | 37.8% | 36.7% | 56.7% | 20.0% | 96.7% | 0.4850 | 5.377 | 3.605 | 0.0045 | 0.0002 |
| `C1a_MetaYoked` | 43.3% | 76.7% | 43.3% | 10.0% | 100.0% | 0.4730 | 6.740 | 3.299 | 0.0173 | 0.0005 |
| `C1b_StructYoked` | 54.4% | 73.3% | 66.7% | 23.3% | 100.0% | 0.5460 | 7.835 | 3.735 | 0.5000 | 0.6403 |
| `C2a_MetaWriteBlock` | 42.2% | 100.0% | 23.3% | 3.3% | 100.0% | 0.4447 | 8.204 | 2.595 | 0.0178 | 0.0000 |
| `C2b_MetaRestore` | 55.6% | 76.7% | 73.3% | 16.7% | 100.0% | 0.5469 | 7.627 | 4.196 | 1.0000 | 1.0000 |
| `C2c_SelfMonitorOff` | **62.2%** | 86.7% | 63.3% | **36.7%** | 70.0% | 0.5317 | 7.948 | 3.370 | 0.9242 | 0.0440 |

- **`stationary_g5_ok`**: `True` (`M_Loop` achieved `30/30 = 100.0%` on `stationary`).
- **`ood_ok`**: `False` (`de19_reencode` survival was `5/30 = 16.7% < 40.0%`; `pc1_reversal` was `22/30 = 73.3% >= 40.0%`).

## 3. Per-Stratum Breakdown (`M_viab` / `MSE_h` / Survived)

| Arm | `drift` (`S`, `M_viab`, `MSE_h`) | `pc1_reversal` (`S`, `M_viab`, `MSE_h`) | `de19_reencode` (`S`, `M_viab`, `MSE_h`) | `stationary` (`S`, `M_viab`, `MSE_h`) |
| :--- | :--- | :--- | :--- | :--- |
| `M_Loop` | 23/30, 0.6522, 8.47 | 22/30, 0.5419, 13.33 | 5/30, 0.4465, 1.08 | 30/30, 0.9627, 0.00 |
| `R1_SlidingRLS` | 28/30, 0.6363, 10.23 | 5/30, 0.3322, 6.93 | 10/30, 0.4890, 1.06 | 30/30, 0.9672, 0.01 |
| `R2_AdaptiveKalman` | 9/30, 0.4483, 3.40 | 7/30, 0.3822, 8.45 | 6/30, 0.3950, 0.84 | 30/30, 0.9623, 0.00 |
| `R3_FixedDualMPC` | 30/30, 0.6748, 8.90 | 7/30, 0.4052, 14.56 | 2/30, 0.3294, 1.45 | 30/30, 0.9680, 0.00 |
| `R4_PersistenceDiurnal` | 5/30, 0.5930, 8.37 | 13/30, 0.4315, 15.05 | 0/30, 0.2993, 0.81 | 30/30, 0.9469, 0.00 |
| `R5_PureL2_Online` | 30/30, 0.7400, 9.00 | 6/30, 0.3475, 14.13 | 1/30, 0.2857, 0.82 | 30/30, 0.9621, 0.00 |
| `R6_VFF_CUSUM_RLS` | 11/30, 0.5343, 4.75 | 17/30, 0.4592, 10.44 | 6/30, 0.4613, 0.94 | 29/30, 0.9466, 0.01 |
| `C1a_MetaYoked` | 23/30, 0.6408, 8.77 | 13/30, 0.4427, 10.54 | 3/30, 0.3355, 0.91 | 30/30, 0.9627, 0.00 |
| `C1b_StructYoked` | 22/30, 0.6410, 8.79 | 20/30, 0.5180, 13.16 | 7/30, 0.4790, 1.56 | 30/30, 0.9627, 0.00 |
| `C2a_MetaWriteBlock` | 30/30, 0.6676, 9.08 | 7/30, 0.3755, 14.72 | 1/30, 0.2911, 0.82 | 30/30, 0.9627, 0.00 |
| `C2b_MetaRestore` | 23/30, 0.6522, 8.47 | 22/30, 0.5419, 13.33 | 5/30, 0.4465, 1.08 | 30/30, 0.9627, 0.00 |
| `C2c_SelfMonitorOff` | 26/30, 0.6263, 9.23 | 19/30, 0.4498, 12.92 | 11/30, 0.5189, 1.69 | 21/30, 0.9058, 0.08 |

## 4. Pairwise `DE-17` 2×2 Tables, Wilcoxon, and Cluster-Robust Bootstrap (`M_Loop` vs Rival)

All tests are one-sided on the `N = 90` non-stationary episodes (`N_clusters = 3` strata; block bootstrap `n_boot = 2000`, `alpha = 0.05`).

| Comparison | `DE-17` (`both_surv`, `a_only`, `b_only`, `both_fail`) | `delta_V_surv` | `p_McN` | `delta_M_viab` | `p_Wilc` | Cluster 95% CI (`M_viab`) | `N_eff` | `ICC` |
| :--- | :--- | ---: | ---: | ---: | ---: | :--- | ---: | ---: |
| `R1_SlidingRLS` | `(29, 21, 14, 26)` | +0.0778 | 0.155252 | +0.0611 | 0.000987 | `[-0.0424, +0.2097]` | 9.61 | 0.288 |
| `R2_AdaptiveKalman` | `(17, 33, 5, 35)` | +0.3111 | 0.000002 | +0.1384 | 0.000000 | `[+0.0515, +0.2039]` | 20.50 | 0.117 |
| `R3_FixedDualMPC` | `(30, 20, 9, 31)` | +0.1222 | 0.030714 | +0.0771 | 0.065664 | `[-0.0226, +0.1367]` | 15.23 | 0.169 |
| `R4_PersistenceDiurnal` | `(11, 39, 7, 33)` | +0.3556 | 0.000001 | +0.1056 | 0.000003 | `[+0.0592, +0.1473]` | 60.56 | 0.017 |
| `R5_PureL2_Online` | `(28, 22, 9, 31)` | +0.1444 | 0.014725 | +0.0892 | 0.004053 | `[-0.0878, +0.1945]` | 6.44 | 0.448 |
| `R6_VFF_CUSUM_RLS` | `(25, 25, 9, 31)` | +0.1778 | 0.004521 | +0.0619 | 0.000218 | `[-0.0148, +0.1179]` | 25.81 | 0.086 |
| `C1a_MetaYoked` | `(33, 17, 6, 34)` | +0.1222 | 0.017345 | +0.0739 | 0.000471 | `[+0.0115, +0.1111]` | 44.70 | 0.035 |
| `C1b_StructYoked` | `(39, 11, 10, 30)` | +0.0111 | 0.500000 | +0.0009 | 0.640271 | `[-0.0324, +0.0239]` | 36.24 | 0.051 |
| `C2a_MetaWriteBlock` | `(30, 20, 8, 32)` | +0.1333 | 0.017849 | +0.1022 | 0.000014 | `[-0.0154, +0.1664]` | 11.50 | 0.235 |
| `C2b_MetaRestore` | `(50, 0, 0, 40)` | +0.0000 | 1.000000 | +0.0000 | 1.000000 | `[+0.0000, +0.0000]` | 90.00 | 0.000 |
| `C2c_SelfMonitorOff` | `(41, 9, 15, 25)` | -0.0667 | 0.924205 | +0.0152 | 0.044000 | `[-0.0723, +0.0921]` | 11.67 | 0.232 |

- **C2b (`MetaRestore`) vs C2a (`MetaWriteBlock`)**: `DE-17 = {'both_surv': 30, 'a_only': 20, 'b_only': 8, 'both_fail': 32}` (`delta_rate = +0.1333`, `p_McN = 0.017849`); across all `120` episodes, `69` diverged (`60` at `t*`, `9` strictly after `t*`, `51` non-divergent including stationary episodes without `t*`). Non-stationary episodes with a triggered `t*`: `68/90`.
- **Wilcoxon method**: `normal_approx_tie_corrected` for all non-degenerate pairs (`n_nonzero > 25`); `degenerate_all_zero` for `M_Loop` vs `C2b_MetaRestore`.

## 5. `DE-15` Diagnostic: `MSE_h` vs Viability (`M_viab` / `V_surv`)

This blind run provides a stark independent confirmation of `DE-15` (prediction/tracking MSE does not track survival):
- `R2_AdaptiveKalman` achieved the **lowest `MSE_h` (`4.228`)** of all 12 arms, yet suffered **`24.4%` survival** and the **worst `M_viab` (`0.4085`)**.
- `R6_VFF_CUSUM_RLS` achieved the **second-lowest `MSE_h` (`5.377`)**, yet scored **`37.8%` survival** (`M_viab = 0.4850`).
- `M_Loop` had higher `MSE_h` (`7.627`) than `R1`, `R2`, `R6`, and `C1a`, yet achieved the **highest `M_viab` (`0.5469`)** and highest `pc1_reversal` survival (`73.3%`).

## 6. Exact Automatic Verdict & Scientific Findings

**Exact automatic verdict**: **`KILL`**  
**Exact reasons**:
1. `ood_or_reversal_collapse` (`de19_reencode` survival `16.7% < 40.0%`)
2. `mixed_coprimary:R1_SlidingRLS(pm=0.0010,ps=0.1553)`
3. `grey_zone_001_005:R3_FixedDualMPC(pm=0.0657,ps=0.0307)`
4. `grey_zone_split:R5_PureL2_Online(pm=0.0041,ps=0.0147)`
5. `grey_zone_split:C1a_MetaYoked(pm=0.0005,ps=0.0173)`
6. `struct_control_no_sig:C1b_StructYoked(pm=0.6403,ps=0.5000)`
7. `grey_zone_split:C2a_MetaWriteBlock(pm=0.0000,ps=0.0178)`
8. `dominated_or_tied_negative:C2c_SelfMonitorOff(dm=0.0152,ds=-0.0667)`

**What was genuinely established vs what was falsified:**
- **Genuine positive signal (preserved as empirical fact, NOT promoted to `PASS`)**:
  - `M_Loop` beat **three** strong published/baseline rivals on **both** co-primary metrics at `p < 0.01`: `R6_VFF_CUSUM_RLS` (`55.6% vs 37.8%`, `p_McN = 0.0045`, `p_Wilc = 0.0002`), `R2_AdaptiveKalman` (`55.6% vs 24.4%`, `p < 0.0001`), and `R4_PersistenceDiurnal` (`55.6% vs 20.0%`, `p < 0.0001`).
  - `M_Loop` outperformed `C1a_MetaYoked` on `M_viab` (`+0.0739`, `p_Wilc = 0.0005`, cluster 95% CI `[+0.0115, +0.1111]`) and `C2a_MetaWriteBlock` on `M_viab` (`+0.1022`, `p_Wilc = 0.000014`), indicating that matched local timing beats arbitrary/frozen timing on continuous viability margin (though grey zone on `V_surv` at `p_McN ~ 0.017–0.018`).
  - `M_Loop` prevented stationary false-adaptation collapse (`100.0%` vs `C2c_SelfMonitorOff` `70.0%`) and led `pc1_reversal` (`73.3%`).
- **Clean falsifications that triggered `KILL`**:
  - **Self-monitoring vs always-on base adaptation (`C2c_SelfMonitorOff`)**: disabling Channels A & B raised non-stationary survival from `55.6%` to `62.2%` (`+6.7 pp`, especially `de19_reencode` `36.7%` vs `16.7%` and `drift` `86.7%` vs `76.7%`), at the cost of `stationary` survival (`70.0%` vs `100.0%`) and slightly lower `M_viab` (`0.5317` vs `0.5469`, `p_Wilc = 0.0440`).
  - **Structural trace-refit operator `S` (`C1b_StructYoked`)**: replacing `S` with a partner-timed capacity-matched random-sign reset achieved virtually identical performance (`54.4%` vs `55.6%`, `p_McN = 0.5000`; `M_viab = 0.5460` vs `0.5469`, `p_Wilc = 0.6403`). The specific trace-refit logic of `S` gave **zero** measurable advantage over a generic covariance reset.
  - **Cluster power caveat**: stratum heterogeneity produced substantial ICC (`0.017`–`0.448`), reducing `N_eff` to `6.44`–`60.56` across `N_clusters = 3` strata. Cluster block-bootstrap 95% CIs crossed zero for `R1`, `R3`, `R5`, `R6`, `C1b`, `C2a`, and `C2c` (only `R2`, `R4`, and `C1a` excluded zero).
- **Governance outcome**: Under the pre-registered Stage 0 contract (`LINE-B-SINGLE-ARROW-STAGE0.zh.md`), **`KILL` blocks Stages B/C/D Lean formalization**. This harness is frozen as an honest falsification record; **do not retune or rerun `heldout`**. `L11` / `Q14` positive half remains `open`.
