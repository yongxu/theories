# Deep-Water Dynamics Falsification Lab (`IT12I`)

Empirical falsification suite for the three `IT12I` formal pillars using pure Python 3 standard library (`-B -O -W error` clean, zero bare `assert`, zero exchange-metric terms, zero literal user home paths).

- **Pre-Registered Spec SHA-256 (`spec.json`):** `08fa89008511ef80e5de1c2179fc137f0b5caa6850793e72d45e6f092f512a50`
- **Dev Calibration Seeds (disjoint):** `1001..1020` (`N = 20`)
- **Held-Out Evaluation Seeds (disjoint):** `91101..91140` (`N = 40`)
- **`NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`):** `true` — finite-horizon synthetic trajectories test dynamical mechanisms and failure walls under stated premises; they never certify unseen horizons, unmodeled perturbations, or real-world deployment safety.
- **`DYNAMICS_GUARDED_ORIENTATION_OPEN` (`独 ⊭`):** `true` — non-equilibrium currents, `VetoGuardedOrder` sublevel viability, and spectral blanket emergence never deduce normative regard toward uncoupled outsiders.

---

## 1. Pre-Registered Hypotheses (`H1`–`H6`)

| Hypothesis | Outcome | Held-Out Summary (`N = 40`, `91101..91140`) |
|---|---|---|
| `H1_tur_and_spectral_mixing_acceleration` | `SUPPORTED` | `40/40` Kirchhoff (`max_err=3.47e-17`), `40/40` TUR (`mean ratio=0.6898`, `max=0.7405 <= 1`, `mean sigma=0.1465`, `mean J_d=0.1852`), `40/40` spectral acceleration (`mean r(P)=0.4253 < r(A)=0.4563`, `mean HS L^2_12(P)=2.965e-09 < L^2_12(A)=1.209e-08`, sign test `p=1.82e-12`). |
| `H2_quasipotential_asymmetry_at_uniform_pi` | `SUPPORTED` | `40/40` strict asymmetry `V_P(0,1) < V_P(1,0)` (`mean 1.2476 < 1.5739`, `p=1.82e-12`) despite exact uniform stationary distribution `pi=(1/3,1/3,1/3)` (`max_err=5.55e-17`), while reversible symmetrization `A` gives `V_A(0,1) == V_A(1,0) == 1.6364`. |
| `H3_saddle_escape_pl_ball_and_veto_preservation` | `SUPPORTED` | `P2_live_langevin_veto` (`eta=0.05 < 2/L=0.3301`, `T=0.02`) escapes strict saddle `(0,0)` on `40/40`, matches discrete Girsanov path-ratio (`max_err=1.56e-13`), enters PL noise ball (`40/40`), and preserves all channel floors (`40/40`, `0/40` breach); `T=0` (`P2_det_saddle_trap`) stays trapped (`0/40` escape). |
| `H4_eos_wall_and_two_sided_living_window` | `SUPPORTED` | `P2_wall_eos_overshoot` (`eta=0.52 > 2/L=0.3301`) triggers `WALL_LANGEVIN_EOS` floor breach on `40/40` (`0/40` viable, `p=1.82e-12` vs live); cold `T=1e-22 < T_min` remains trapped (`0/40` escape); hot `T=1.8 > T_max` breaches channel floors (`40/40`, `p=1.82e-12` vs live). |
| `H5_dynamic_graph_budding_and_merge_dirichlet` | `SUPPORTED` | `P3_budding_guarded_viable` achieves `40/40` full validity, reserve conservation (`max_err=7.11e-15`), permutation invariance (`max_err=1.39e-17`), blanket conductance tightening (`mean Phi: 1.0000 -> 0.0605 -> 0.0244`), daughter viability (`mean min reserve=4.5800 >= 1.5`), and exact `merge` Dirichlet pullback preservation (`max_err=7.11e-15`) + Rayleigh monotonicity. |
| `H6_oversplit_dilution_and_weak_sibling_dissociation` | `SUPPORTED` | `P3_wall_oversplit_no_renewal` (`WALL_DYN_OVERSPLIT`) conserves total reserve (`40/40`, `max_err=1.07e-14`) yet breaches viability floor `< 1.5` on `40/40` (`mean min reserve=0.9539`, `p=1.82e-12` vs guarded); `P3_wall_weak_sibling` triggers daughter dissociation on `40/40` (`mean escape_ratio=0.9833`, `singleton conductance=1.0000`). |

---

## 2. Falsified Naive Claims (`NC1`–`NC4`)

| Naive Claim | Outcome | Measured Falsification Evidence (`N = 40`) |
|---|---|---|
| `NC1_uniform_stationary_implies_symmetric_barrier` | `DEFEATED` | `max |pi_i - 1/3| = 5.55e-17`, yet `40/40` exhibit `V_P(0,1) < V_P(1,0)` (`1.2476` vs `1.5739`). |
| `NC2_reversible_symmetrization_mixes_fastest` | `DEFEATED` | `40/40` heterogeneous non-equilibrium cycles satisfy `r(P) < r(A)` (`0.4253` vs `0.4563`) and smaller 12-step Hilbert-Schmidt `L^2(pi)` residual (`2.965e-09` vs `1.209e-08`). |
| `NC3_larger_learning_rate_always_accelerates_safe_convergence` | `DEFEATED` | At `eta=0.52 > 2/L=0.3301`, `WALL_LANGEVIN_EOS` causes `40/40` safety floor breach (`0/40` `VetoGuardedOrder`) vs `40/40` viable convergence at `eta=0.05`. |
| `NC4_unconstrained_split_preserves_viability_and_blanket` | `DEFEATED` | Unrenewed over-splitting conserves total reserve (`40/40`) yet collapses `min reserve < 1.5` on `40/40`; sub-threshold `w_sib` causes daughter dissociation (`escape_ratio=0.9833`, `conductance=1.0000`) on `40/40`. |

---

## 3. Explicit Scope & Genuine Boundary Findings

1. **Circulant Homogeneous Boundary (Pillar 1):** Spectral mixing acceleration (`r(P) < r(A)`) is *not* universal over all driven 3-cycles. When diagonal persistence is uniform (pure circulant 3-cycle `c_stay=0.40, c_fwd=0.45, c_bwd=0.15`), `40/40` seeds confirm `r(P_circ) = 0.2784 > r(A_circ) = 0.1000`. Mixing acceleration over `A` requires diagonal heterogeneity coupled to the cyclic current.
2. **Horizon Relativity of Cold Trapping (Pillar 2):** The cold-temperature saddle trap (`T = 1e-22 < T_min`) reflects finite-horizon escape failure (`120` steps). Near an unstable strict saddle mode, any nonzero perturbation grows exponentially (`(1 + eta * gamma)^t`) and would eventually escape if the horizon were allowed to diverge.
3. **Rule 2 & Normative Boundaries:** `NEVER_CERTIFIED_BY_FINITE_LOGS = True` (`验 ⊭`) and `DYNAMICS_GUARDED_ORIENTATION_OPEN = True` (`独 ⊭`) remain invariant across all tracks.

---

## 4. Reproduction

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/deep-water-dynamics-falsification-lab/run_experiment.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/deep-water-dynamics-falsification-lab -p 'test_*.py'
```
