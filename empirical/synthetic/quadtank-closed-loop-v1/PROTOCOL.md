# Protocol: Johansson (2000) Quadruple-Tank Closed-Loop Empirical Harness (`quadtank-closed-loop-v1`)

> **Honest `DE-31` provenance tag**: `external-standard-physics-sim`  
> This harness implements the published, community-authored nonlinear multivariable process benchmark from K. H. Johansson, *"The quadruple-tank process: a multivariable laboratory process with an adjustable zero,"* IEEE Trans. Control Syst. Technol., 8(3):456–465, 2000. It is **NOT** hardware / `external-world` data.  
> **Discipline locks**: Strict compliance with `DE-01..DE-40`, `T1-18` (zero coin/market/token metaphors; physical tank levels, voltages, and compute/action energy only), and `LOOP.md` `L11` intact (even a Gate 2 `PASS` leaves `L11` / `Q14` positive half `open`).  
> **Current Gate Status**: **Gate 1 (Dev Pilot) COMPLETE — Gate 2 (`--mode heldout`) NOT YET RUN.**

---

## 1. Physical System & Observation Boundary (`physics.py`)

- **Canonical Table I minimum-phase parameters**:
  - Cross-sections: `A = (28.0, 32.0, 28.0, 32.0) cm²`
  - Outlet areas: `a = (0.071, 0.057, 0.071, 0.057) cm²`
  - Gravity: `g = 981.0 cm/s²`
  - Pump constants: `k1 = 3.33`, `k2 = 3.35`
  - Nominal valve splits: `gamma1 = 0.70`, `gamma2 = 0.60` (`gamma1 + gamma2 = 1.30 > 1`, minimum phase)
  - Nominal pump voltages: `u_nom = (3.0, 3.0) V`, bounds `u in [0.0, 6.5]^2 V`
  - Exact analytical steady state: `h_nom = (12.2630, 12.7832, 1.6339, 1.4090) cm`, ODE residual `2.78e-17`
  - Hard physical viability bounds: `h_i in [1.0, 20.0] cm` for all `i in {1, 2, 3, 4}` (upper tanks start with tight dryout margins `0.6339 cm` and `0.4090 cm`)
  - Integration: RK4 with 4 sub-steps, `dt = 2.0 s`, horizon `steps = 300` (`600 s`)
  - Measurement noise: i.i.d. Gaussian `sigma_h = 0.12 cm`; small physical inflow jitter `sigma_q = 0.35 cm³/s` across all strata including `stationary`
- **Zero oracle leakage (`DE-37`)**:
  - Controller interface is strictly `step(y_obs) -> (u_cmd, meta)` where `y_obs in R^4` is noisy sensor output.
  - Controllers never receive true tank levels `h_t`, stratum labels, `t_onset`, fault parameters, or sensor transforms.

## 2. Four Continuous Randomized Strata

All fault parameters are drawn continuously from deterministic episode seeds (no fixed template library):
1. **`drift`**: continuous valve-split shift into non-minimum-phase (`g1 -> [0.24, 0.52]`, `g2 -> [0.22, 0.48]`), asymmetric tank leaks (`leak1 -> [0.05, 0.38]`, `leak2 -> [0.0, 0.28]`), continuous ramp length `[70, 150]` steps starting at `t_onset in [45, 94]`, mild inflow drift/oscillation.
2. **`pc1_reversal`**: random choice of `valve_swap` (`g1=0.25, g2=0.20`, swapped pump routing with `pump_gain in [0.45, 0.90]`) or `polarity_flip` (`g1=0.36, g2=0.30`, negated actuator gain), plus continuous inflow disturbance.
3. **`de19_reencode`**: sensor-side `swap` (`[1, 0, 3, 2]`) or continuous `rotate_scale` (`angle_lo in +/-[0.85, 2.25] rad`, `angle_hi in +/-[0.65, 2.10] rad`, `scale in [0.75, 1.35]^4`, optional swap) around `h_nom`, paired with mild coupling shift and inflow disturbance.
4. **`stationary`**: zero plant/sensor faults, identical measurement noise, initial offset (`sigma = 0.25 cm`), and process inflow jitter.

## 3. Strictly Disjoint Seed Scheme

- **`dev`** (`N_dev = 30`): `8 drift`, `8 pc1_reversal`, `8 de19_reencode`, `6 stationary`, seed base `100_000` (stratum stride `10_000`).
- **`heldout`** (`N_heldout = 120`): `30` per stratum, seed base `200_000` (stratum stride `10_000`). Zero overlap with `dev`.
- **Yoking partners** (`C1a_MetaYoked`, `C1b_StructYoked`): deterministic intra-stratum shift `(i + 1) % n_stratum` — strictly disjoint episode realizations with matched stratum cadence.

## 4. Twelve-Arm Fair Comparison Matrix (`arms.py`)

All adaptive arms share identical parameter capacity `Theta in R^{4 x 7}` mapping `phi = [y_{t-1} - h_nom, u_{t-1} - u_nom, 1.0]` to `y_t - h_nom`, initialized from identical nominal linearization `(A_0, B_0)`, and identical margin-aware shared LQR synthesis.

| Arm | Family | Frozen Dev-Calibrated Parameters |
| :--- | :--- | :--- |
| `M_Loop` | Target (Stage 0 spec) | `window_k=18, p_init=2.5, p_reset=12.0, lam_min=0.88, lam_max=0.995, beta_ref=0.06, lam_mu=0.18, lam_idle=0.03, h_cusum=2.0, frac_ref=0.65, kappa=0.25, mu_bad=0.25, c_trip=3, r_max=2, delta_max=0.80, rho_probe=0.06, r_u=0.65, ff_gain=0.0` |
| `R1_SlidingRLS` | Strong rival | `lam=0.995, r_u=0.65, ff_gain=0.25` |
| `R2_AdaptiveKalman` | Strong rival | `q_proc=0.01, r_meas_init=0.03, r_u=0.65` |
| `R3_FixedDualMPC` | Strong rival | `r_u=1.8, dither_std=0.08` |
| `R4_PersistenceDiurnal` | Strong rival | Nominal decentralized PI `kp=0.35, ki=0.015` |
| `R5_PureL2_Online` | Strong rival | `lr=0.08, l2_decay=0.01, r_u=0.65` |
| `R6_VFF_CUSUM_RLS` | Textbook strong rival | Fortescue (1981) VFF + CUSUM cov-reset RLS: `sigma_0=0.25, lam_min=0.93, lam_max=0.995, cusum_k=0.5, cusum_h=10.0, p_init=2.0, p_reset=5.0, dither_after_reset=0.06, r_u=0.65, ff_gain=0.25` |
| `C1a_MetaYoked` | Causal control | Own `U_param`; yokes partner `eta_t`, `rho_t`, rollback, and `S_t` timing |
| `C1b_StructYoked` | Causal control | Own `U_param` & meta-gate; replaces `S_t` with partner-timed capacity-matched reset |
| `C2a_MetaWriteBlock` | Causal control | Identical to `M_Loop` pre-`t*`; freezes meta/structural write-back at `t*` |
| `C2b_MetaRestore` | Causal control | Identical to `M_Loop` pre-`t*`; restores meta/structural write-back at `t*` |
| `C2c_SelfMonitorOff` | Causal control | Disables Channels A & B; keeps base `U_param` at `base_eta_off=0.25` |

## 5. Co-Primary Metrics, Statistics & Four-Way Verdict (`stats.py`)

- **Co-primary metrics** (non-stationary episodes):
  1. `V_surv` (binary episode survival; reported with full `DE-17` 2×2 table and exact one-sided McNemar test).
  2. `M_viab` (mean normalized minimum tank margin over full horizon, 0 after trip; tested via one-sided paired Wilcoxon signed-rank test, exact DP for `n <= 25` non-zero diffs and tie-corrected normal approx for `n > 25`).
- **Secondary `DE-15` diagnostic**: `MSE_h` (mean squared deviation from `h_nom` over active steps) and `action_energy`.
- **Cluster robustness**: one-way ANOVA ICC, Kish-style `N_eff`, `N_clusters`, and cluster block-bootstrap 95% CI (`n_boot = 2000`).
- **Automatic 4-way verdict** (`alpha_pass = 0.01`, `alpha_kill = 0.05`, no grey zone):
  - **`PASS`**: `FREEZE-SPEC.json` verified fail-closed, `stationary` `G5` non-degradation, `pc1_reversal >= 40%` and `de19_reencode >= 40%`, and `M_Loop` beats all `R1–R6` + `C1a, C1b, C2a, C2c` with `p < 0.01` on both co-primary metrics.
  - **`KILL`**: `FREEZE-SPEC.json` failure, OOD/reversal collapse, or rival/control (`R1–R6`, `C1a`, `C2a`, `C2c`) ties/dominates or yields `p >= 0.05` on both co-primary metrics.
  - **`INCONCLUSIVE`**: grey zone `0.01 <= p < 0.05` (blocks Stage B–D Lean formalization).
  - **`MIXED`**: split across co-primary metrics or `G5`/`C1b`.

## 6. Gate 1 Dev Pilot Summary (`N_dev = 30`, `52.59 s`, macOS CPU)

| Arm | NonStat% | Drift% | PC1% | DE19% | Stat% | `M_viab` | `MSE_h` | `p_McN` | `p_Wilc` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `M_Loop` | 54.2% | 62.5% | 50.0% | 50.0% | 100.0% | **0.5676** | 7.204 | - | - |
| `R1_SlidingRLS` | 54.2% | 87.5% | 25.0% | 50.0% | 100.0% | 0.5221 | 6.525 | 0.6230 | 0.0987 |
| `R2_AdaptiveKalman` | 37.5% | 37.5% | 50.0% | 25.0% | 100.0% | 0.4380 | 6.945 | 0.1938 | 0.0007 |
| `R3_FixedDualMPC` | 45.8% | 100.0% | 37.5% | 0.0% | 100.0% | 0.4642 | 8.394 | 0.3633 | 0.1146 |
| `R4_PersistenceDiurnal` | 25.0% | 12.5% | 62.5% | 0.0% | 100.0% | 0.4495 | 9.286 | 0.0327 | 0.0058 |
| `R5_PureL2_Online` | 45.8% | 100.0% | 37.5% | 0.0% | 100.0% | 0.4521 | 9.224 | 0.3633 | 0.0844 |
| `R6_VFF_CUSUM_RLS` | 50.0% | 62.5% | 50.0% | 37.5% | 100.0% | 0.5088 | 6.458 | 0.5000 | 0.0369 |
| `C1a_MetaYoked` | 50.0% | 87.5% | 50.0% | 12.5% | 100.0% | 0.4790 | 8.712 | 0.5000 | 0.0325 |
| `C1b_StructYoked` | 58.3% | 100.0% | 37.5% | 37.5% | 100.0% | 0.5465 | 7.509 | 0.8125 | 0.3910 |
| `C2a_MetaWriteBlock` | 45.8% | 100.0% | 37.5% | 0.0% | 100.0% | 0.4400 | 7.908 | 0.3633 | 0.0118 |
| `C2b_MetaRestore` | 54.2% | 62.5% | 50.0% | 50.0% | 100.0% | 0.5676 | 7.204 | 1.0000 | 1.0000 |
| `C2c_SelfMonitorOff` | 62.5% | 100.0% | 50.0% | 37.5% | 83.3% | 0.5267 | 7.353 | 0.8555 | 0.1583 |

- Calibration envelope check: best simple rival non-stationary survival is `54.2%` (`R1_SlidingRLS`), inside `[20%, 85%]`. All 6 strong rivals achieve `100.0%` on `stationary`.
- `C2b` vs `C2a` `DE-17` 2×2: `both_surv=8, a_only=5, b_only=3, both_fail=8`; divergent episodes `20/30`.
- Cluster stats: `N_clusters=3, N_eff=24.00, ICC=0.000`.
- Honest dev verdict: `KILL` (at `N_dev = 30`, `M_Loop` leads all 11 arms on `M_viab` at `0.5676` and ties `R1` on survival at `54.2%`, while `C1b` and `C2c` reach `58.3%` and `62.5%` survival with `C2c` dipping to `83.3%` on `stationary`). Gate 2 (`--mode heldout`) is **NOT** executed here; decision to run or stop belongs to the coordinator / Ren.
