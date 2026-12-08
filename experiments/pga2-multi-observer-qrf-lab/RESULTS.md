# PGA2 Route 3B Results: Multi-Observer QRF Gluing & Gravitational Dressing Lab

- **Pre-registration SHA-256:** `06a69fca66d0a249db0931bb538aab7dbbfd7aa9c603a8b58ccc59ffa359b6d2`
- **Boundary Marker:** `NEVER_CERTIFIED_BY_FINITE_LOGS = True`
- **Scoreboard:** `4` SUPPORTED / `2` DEFEATED (defeats preserved verbatim per Rule 2)

## Pre-Registered Verdicts

| ID | Pillar | Verdict | Claim & Observed Outcome |
|---|---|---|---|
| `P_QRF_1` | `triangle_holonomy_scaling` | **SUPPORTED** | With finite-dimensional QRF clocks (d_clock=4, d_sys=2) and commuting Gauss-law flux generator Q (||Q||_op = 1.0), the triangle holonomy gluing defect D_hol = ||U_CA U_BC U_AB - I||_op vanishes identically (<= 1e-12) whenever G = 0 or Phi_ABC = 0, and scales linearly (0.95 <= D_hol / |G * Phi_ABC| <= 1.01) across the perturbative grid G in {0.01, 0.05, 0.1, 0.2}, Phi_ABC in {0.1, 0.5, 1.0}. |
| `P_QRF_2` | `triangle_holonomy_scaling` | **DEFEATED** | Naive perturbative linear scaling D_hol / |G * Phi_ABC| >= 0.90 holds uniformly across the strong-coupling sweep G in {0.05, 0.25, 1.0, 2.5}, Phi_ABC in {0.5, 1.0, 2.0} up to G * Phi_ABC = 5.0. |
| `P_QRF_3` | `cech_cocycle_gluing_obstruction` | **SUPPORTED** | In the 3-observer Z2 Cech 1-cocycle with odd holonomy twist w_ABC = 1, all 3/3 pairwise overlaps are individually satisfiable (pairwise_consistent = true) while 0/8 global assignments satisfy all 3 edges (max satisfied = 2/3), whereas flat G = 0 (w_ABC = 0) recovers 2 global sections (3/3 edges); correspondingly, quantum loop transport trace distance D_tr(rho_loop, rho_0) <= 1e-12 at G = 0 vs. > 0.1 at G * Phi_ABC = pi/2. |
| `P_QRF_4` | `causal_order_entropy_and_anti_ranking` | **SUPPORTED** | Equal superposition of orthogonal causal-order branches b_fwd (A < B < C) and b_rev (B < A < C) yields branch-mixture von Neumann entropy excess delta_S_branch = S(rho_mix) - 0.5*(S(rho_fwd) + S(rho_rev)) = ln 2 within 1e-10; simultaneously, P3 crossed-relations (live(ctx_A, b_fwd) & ~live(ctx_A, b_rev) & live(ctx_B, b_rev) & ~live(ctx_B, b_fwd)) refute 100% of total preorders (0/3 valid), and a 3-observer Condorcet preference cycle violates scalar transitivity. |
| `P_QRF_5` | `exact_vs_approx_eps_qrf_corridor` | **SUPPORTED** | Across (G in {0.0, 0.02, 0.1, 0.5}, Phi_ABC in {0.0, 0.25, 1.0}, d_clock in {3, 6, 12}) with finite-clock discretization residual delta_clock(d) = pi / (4*d) and corridor eps_QRF = 0.25, exact gluing (D_hol == 0) survives on 0% of points with G*Phi_ABC > 0, whereas the approximate eps_QRF corridor (D_hol + delta_clock(d) <= eps_QRF) achieves >= 0.25 survival on G*Phi_ABC > 0 points and monotonically increases survival as d grows from 3 to 12. |
| `P_QRF_6` | `nonabelian_flux_cancellation_test` | **DEFEATED** | Vanishing net scalar holonomy flux (phi_AB + phi_BC + phi_CA = 0, with phi_AB = 0.8, phi_BC = 0.6, phi_CA = -1.4) suffices to guarantee exact triangle gluing (D_hol <= 1e-6) even when edge Gauss-law generators (Q_AB, Q_BC, Q_CA) are non-commuting operators across G in {0.0, 0.05, 0.2, 0.5}. |

## Key Empirical Findings (Including Honest Defeats)

1. **Triangle Holonomy & Gauss Dressing (`P_QRF_1` SUPPORTED, `P_QRF_2` DEFEATED):** Flat `(G=0 or Phi=0)` holonomy defect vanishes to `6.68e-16` (unitarity error `1.98e-15`), perturbative ratio `D_hol / |G*Phi|` stays in `[0.998334, 1.000000]`, while strong coupling (`G*Phi <= 5.0`) hits the unitary ceiling `||U-I||_op <= 2` (min ratio `0.239389` < `0.90`), defeating naive global linear extrapolation.
2. **Frustrated Čech Cocycle & Quantum Loop Transport (`P_QRF_3` SUPPORTED):** Odd twist `(1,1,1)` is locally satisfiable on all `3/3` pairwise overlaps yet admits `0` global sections (`max=2/3`), while flat `(1,1,0)` recovers `2` global sections; quantum loop trace distance jumps from `3.47e-16` (`G=0`) to `0.932416` (`G*Phi = pi/2`).
3. **Superposed Causal-Order `ln 2` Excess & `P3` Anti-Ranking (`P_QRF_4` SUPPORTED):** Orthogonal causal-order mixture yields `delta_S_branch = 0.693147180560` (error `0.00e+00` from `ln 2`), reduced overlapping system entropy `0.566704`, `0/3` total preorders survive crossed relations, and 3-observer Condorcet cycle exists (`True`).
4. **Approximate `eps_QRF` Corridor & Non-Abelian Cancellation (`P_QRF_5` SUPPORTED, `P_QRF_6` DEFEATED):** Exact gluing survives on `0.000` of nonzero `G*Phi` points, while `eps_QRF = 0.25` survives on `0.5000` overall (by clock dimension `d=3: 0.0000`, `d=6: 0.8333`, `d=12: 0.9167`); under non-commuting edge generators `(sx, sy, sz)` with `phi_sum = 0`, directional + BCH non-abelian holonomy reaches `max D_hol = 0.711141` > `1e-6`, defeating scalar flux-balance sufficiency.

## Reproduction (`-B -O -W error`)

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/pga2-multi-observer-qrf-lab -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/pga2-multi-observer-qrf-lab/multi_observer_qrf_lab.py --write
```
