# Compositional Chart Control Benchmark (`compositional-chart-control-v1`)

**`DE-31` classification:** `external-standard-physics-sim`  
**`T1-18` check:** Pure physical chemical-reactor state-space simulation (zero market/coin/trading metaphors).  
**`L11` status:** Open / unchanged (no formal closure claim made from synthetic data).  
**Relation to `quadtank-closed-loop-v1`:** Fresh standalone benchmark; frozen `quadtank-closed-loop-v1/` (`KILLED`) is permanently untouched.

## 1. Scientific Question & Anti-Playhouse Design

Can an online adaptive controller with a **factored compositional atlas** `S` (`A_Phi x A_Psi`, zero pre-seeded fault charts, zero oracle phase/fault flags) learn a novel sensor coordinate chart `Phi_1` and a novel actuator routing `Psi_1` separately from `(y_t, u_t)` alone during commissioning windows, and then achieve **zero-shot `O(1)` compositional recall** on the **unseen combined `(Phi_1, Psi_1)`** regime under tight disturbance (`tau_trip < tau_RLS`) — strictly outperforming:

1. `R7_EquivariantR6+` — identical upgraded Certified Dual Base + noise-whitened `GL(n)`-equivariant LQR, without factored atlas `S`.
2. `R8_FlatMultiModel_IMM` — identical Certified Dual Base + flat monolithic bank of unfactored `(A_j, B_j)` models (can recall previously seen single-factor regimes, cannot compose unseen `(Phi_1, Psi_1)`).
3. `C1a_MetaYoked` — identical `M_CompLoop` operator `S`, with trigger schedule replaced by a deterministic **cyclic-wrapped** schedule from a disjoint partner episode (`truncation_count == 0` enforced by unit test).
4. `C1b_StructYoked` — fires on its **own** trigger timing and swaps only the structural factor bank `(A_Phi, A_Psi)` from a disjoint partner episode (`truncation_count == 0` by construction).
5. `C2a_StructWriteBlock` — identical `M_CompLoop` base + recall machinery, with endogenous factor writes/coalescence blocked (atlas remains frozen at `{(I, I)}`).

Non-core controls & diagnostics:
- `C2b_DelayedRestore`: blocks atlas recall for `Delta = 12` steps after each change-point trigger, then restores (non-vacuous ablation vs `M_CompLoop`).
- `C2c_BaseOnly_NoCert`: ungated isotropic forgetting RLS (`lam = 0.94, p_max = 20.0`).
- `R1_SlidingRLS`: standard isotropic forgetting RLS (`lam = 0.94, p_max = 20.0`).
- `R4_NominalPI`: fixed nominal LQR `K_nom` (verifies non-vacuity: `< 20%` survival on `zero_shot_composition`).
- `R5_PureL2_Online`: lightweight NLMS online model + LQR.
- `Oracle_Ref`: upper-bound solvability diagnostic only (receives true `(Phi_t, Psi_t)`; verifies `> 90%` solvability).

## 2. Physical Plant: Henson & Seborg (1997) 2-Input Exothermic CSTR

Canonical published parameters (`physics.py`):
- States: `x = (C_A [mol/L], T [K])`, `n = 2`, `x_nom = [0.5, 350.0]`, `sx = [0.2, 20.0]`, bounds `C_A in [0.05, 0.95]`, `T in [300.0, 405.0]`.
- Inputs: `u = (T_c [K], q [L/min])`, `m = 2`, `u_nom = [300.0, 100.0]`, `su = [25.0, 50.0]`, bounds `T_c in [250.0, 350.0]`, `q in [30.0, 200.0]`.
- Constants: `V = 100.0, C_Af = 1.0, T_f = 350.0, rho = 1000.0, C_p = 0.239, -dH = 5.0e4, k0 = 7.2e10, E/R = 8750.0, UA = 5.0e4`.
- Discretization: `dt = 0.15` min, fixed-step RK4 with 8 sub-steps.
- Open-loop eigenvalues: `|eig(A_d)| = [0.9341, 1.5296]`, `cond(B_d) = 3.46`, `rho_cl_nom = 0.5221`.
- Sylvester-input conditioning: `sigma_min(L_Sylv, alpha=1) = 0.2116`, `sigma_min(L_Sylv, alpha=5) = 0.4437` (passes `>= 0.15` P0 gate by wide margin vs QuadTank's `0.0028`).
- Fault generators: continuous randomized `GL+(2)` charts `Phi_1 = diag(s) R(theta)` and `Psi_1 = R(phi) diag(s')` with `|theta|, |phi| in [1.35, 2.85]` rad and `s, s' in [0.78, 1.28]` (zero discrete angle/swap menus).
- Noise: `sigma_meas = 0.03`, `sigma_dist_stationary = 0.05`, `sigma_dist_learn = 0.015`, `sigma_dist_tight = 0.11`, Phase-3 disturbance kick `U(-0.35, 0.35)`.

## 3. Strata & Disjoint Splits

Five clean strata (zero oracle phase/fault flags passed to non-oracle controllers; `DE-37`):
1. `stationary` (`350` steps): `(I, I)` throughout (`G5` negative control past windup scale).
2. `single_sensor_chart` (`180` steps): 55-step geodesic `I -> Phi_1` from `t=60`, plateau hold through `t=179`.
3. `single_actuator_routing` (`180` steps): 55-step geodesic `I -> Psi_1` from `t=60`, plateau hold through `t=179`.
4. `zero_shot_composition` (`420` steps):
   - Phase 0 `[0, 60)`: `(I, I)` burn-in (`Sigma_e` estimated online; zero simulator noise priors hardcoded).
   - Phase 1 `[60, 175)`: 55-step geodesic `(I -> Phi_1, I)` + 60-step plateau.
   - Washout `[175, 255)`: 55-step geodesic `(Phi_1 -> I, I)` + 25-step return.
   - Phase 2 `[255, 370)`: 55-step geodesic `(I, I -> Psi_1)` + 60-step plateau.
   - Phase 3 `[370, 420)`: **abrupt unseen `(Phi_1, Psi_1)`** under `sigma_dist_tight = 0.11` and `U(-0.35, 0.35)` kick.
5. `wall_w1_diagnostic` (`180` steps): simultaneous internal kinetics/heat-transfer shift (`k0_mult`, `ua_mult`) + sensor shift `Phi_1`; logged separately as expected-impossibility diagnostic, NOT a pass gate.

Splits (strictly disjoint deterministic seeds):
- `dev` (`seed_base = 100_000`, `N_dev = 36`): 8 each of the 4 main strata + 4 `wall_w1_diagnostic`.
- `heldout` (`seed_base = 200_000`, `N_heldout = 135`): 30 each of the 4 main strata + 15 `wall_w1_diagnostic`.

## 4. Strict Parity & Zero-Leakage Contract

Shared across `M_CompLoop`, `R7_EquivariantR6+`, `R8_FlatMultiModel_IMM`, `C1a`, `C1b`, `C2a`, `C2b`:
- `ff_gain = 0.0`, `delta_max = 2.0`, `p_max = 20.0`, `lam = 0.86`, `burn_in = 25`.
- Online `Sigma_e` estimator from stationary pre-fault burn-in residuals (zero hardcoded `sigma_meas`/`sigma_dist` in `arms.py`, verified by AST unit test).
- Noise-whitened `GL(n)`-equivariant LQR synthesis (`Q_eq = sigma_ref_scale * Sigma_e^{-1}`).
- Super-mean `chi^2_2` CUSUM (`glr_k = 3.2 > E[chi^2_2] = 2.0`, `glr_h = 5.5`, `spike_d2 = 9.5`), active-window forgetting (frozen when calm -> zero stationary windup), point-contraction gate (`rho(A_cl) <= 1 - 0.005`), bounded Schur-PE dither (`0.18` adapting / `0.12` calm monitor), and `atlas_hold = 8` dwell hysteresis (`bad_streak < 3`) for both `S1` (atlas) and `R8` (flat bank).

Compositional atlas `S` (`M_CompLoop` only; starts with `A_Phi = {I}, A_Psi = {I}`):
- `S1` zero-shot recall: scores `A_Phi x A_Psi` on strictly post-break transitions using scale-free dominance with consistency cap (`cur_d2 > 14.0 and best_d2 < 18.0 and best_d2 < 0.35 * cur_d2`, or `len >= 2 and best_d2 < 12.0 and best_score < cur_score - 5.0`), `atlas_hold = 8` dwell hysteresis (`bad_streak < 2`), and 4-step cooldown after failed recall.
- `S3` endogenous coalescence: on the last 50 settled plateau transitions (`min 24`, PE rank check `sigma_min(Z) >= 0.08`), solves BOTH convex Sylvester-input `H_Phi` (`alpha = 15.0`) followed by 6-step damped Gauss-Newton refinement on direct transition residuals AND linear LS `H_Psi`, compares on identical Euclidean MSE, rejects if nominal already explains the window or neither improves by `>= 25%` / fits noise floor, refines the closest non-identity factor (`||M - M_j||_F <= 0.70`) when strictly better, or appends novel well-conditioned factors (`||M - M_j||_F > 0.25`) without overwriting the active control law.

## 5. Statistical Protocol & Automatic 4-Way Verdict

- Fixed-stratum paired tests (within each active non-stationary stratum):
  - Exact one-sided paired Wilcoxon signed-rank test on `M_viab`.
  - Exact one-sided binomial McNemar test on `V_surv` + `DE-17` 2x2 table.
  - Holm-Bonferroni correction across the 3 active non-stationary strata per rival.
- Exchangeable cluster-robust block-bootstrap over distinct random plant realizations (`N_clusters = 30 >= 20` per stratum in `heldout`; `N_clusters = 90` pooled — never `N_clusters = 3`).
- Automatic 4-way verdict (`PASS` / `MIXED` / `INCONCLUSIVE` / `KILLED`):
  - `PASS`: `stationary M_CompLoop V_surv >= 0.95` (`G5`), `truncation_total == 0` for `C1a`/`C1b`, and on `zero_shot_composition`, `M_CompLoop` beats ALL 5 core rivals (`R7`, `R8`, `C1a`, `C1b`, `C2a`) with `min(p_McNemar, p_Wilcoxon) < 0.01` and zero negative regression on either metric.
  - `INCONCLUSIVE`: `G5` and zero-truncation pass, zero regression, all 5 core rivals `< 0.05`, at least one in `[0.01, 0.05)`.
  - `KILLED`: `G5` fails, truncation `!= 0`, or fails to beat any core rival with `dV <= 0` and `dM <= 0`.
  - `MIXED`: all remaining outcomes.

## 6. Gate Discipline

- `--mode dev` (`N_dev = 36`) is strictly for calibration and sanity verification.
- `--mode heldout` (`N_heldout = 135`) is gated fail-closed on `FREEZE-SPEC.json` SHA-256 verification via `mirror.freeze_locks.verify_freeze_spec` (ZERO float JSON literals, ZERO live-code prefix locks under `mirror/`, `formal/Dao/`, `wen/`).
- **Gate 1 status:** Frozen before `--mode heldout`. Heldout has NOT been executed yet.
