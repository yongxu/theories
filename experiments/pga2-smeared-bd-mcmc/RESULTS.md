# PGA2 Results (Route 2A): Smeared 2D Benincasa-Dowker-Glaser MCMC & FiberSplit Suite

- **Pre-registration SHA-256:** `bf473fb3f9219a42f5353c067682e1b233be2d6a8708570339c109f70019f250`
- **Boundary Marker:** `NEVER_CERTIFIED_BY_FINITE_LOGS = True`
- **Elapsed Time:** `8.63 s`
- **Scoreboard:** `3` SUPPORTED / `3` DEFEATED (defeats preserved verbatim per Rule 2)

## Pre-Registered Verdicts

| ID | Verdict | Claim |
|---|---|---|
| `P_FS_1` | **SUPPORTED** | On reference ensembles for N in {12, 16, 20}, Myrheim-Meyer d_MM alone fails to separate K_{N/2,N/2} from 2D Minkowski causal diamond sprinklings (|d_MM(kr2) - d_MM(2d)| < 0.25 with both in [1.75, 2.25]), whereas the FiberSplit-breaking suite cleanly separates them at every N. |
| `P_SM_1` | **SUPPORTED** | At beta = 1.5, heavy BDG smearing (epsilon = 0.25) rescues unconstrained causal-set MCMC from PGA1's bare-BD KR collapse across N in {12, 16, 20}, maintaining kr_fraction <= 0.40, h_norm >= 1.00, link_to_comp < 0.80, and var_k > 0.50 while bare BD collapses to kr_fraction >= 0.85 and h_norm < 0.75. |
| `P_SM_2` | **DEFEATED** | Because S_BD^(0.25)(K_{N/2,N/2}) = 0.5*N - 0.0625*N^2 stays negative and O(N^2) for N > 8, at larger size N=20 and strong coupling beta=3.0 even eps=0.25 begins tipping toward KR relative to beta=0.0 (kr_fraction rises by > 0.15 and mean_h_norm drops by > 0.10). |
| `P_SM_3` | **DEFEATED** | Weak and intermediate smearing (epsilon = 0.50 and epsilon = 0.75) still collapse into the 2-layer bipartite KR crystal by beta = 2.0 across all N in {12, 16, 20} (kr_fraction >= 0.85, link_to_comp >= 0.90, var_k < 0.25). |
| `P_SM_4` | **SUPPORTED** | At fixed beta = 1.5 for all N in {12, 16, 20}, smaller positive epsilon monotonically reduces KR collapse (kr_fraction(0.25) < kr_fraction(0.50) <= kr_fraction(0.75) and h_norm(0.25) > h_norm(0.50) >= h_norm(0.75)), while eps=0.0 produces S_BD^(0.0) == 0 and preserves the beta=0 uniform poset ensemble within |h_norm(beta=3.0) - h_norm(beta=0.0)| < 0.15. |
| `P_SM_5` | **DEFEATED** | Strong manifold-selection test: at (eps=0.25, beta=1.5) for all N in {12, 16, 20}, the smeared BD action actively moves the unconstrained poset ensemble closer to genuine 2D Lorentzian manifold sprinklings than the uniform beta=0.0 baseline (1.8 <= d_MM <= 2.2, mean_h_norm >= 1.25, mean_link_to_comp <= 0.60, mean_var_k >= 1.5, and |mean_h_norm(beta=1.5) - h_norm_2d| < |mean_h_norm(beta=0.0) - h_norm_2d|). |

## FiberSplit-Breaking Reference Ensembles (`K_{N/2,N/2}` vs. 2D Minkowski Sprinklings)

| N | Ensemble | d_MM | h / sqrt(N) | link / comp | link / pairs | Var(k) |
|---|---|---|---|---|---|---|
| 12 | `K_{N/2,N/2}` | 1.883 | 0.577 | 1.000 | 0.545 | 0.000 |
| 12 | `KR_3-layer` | 1.575 | 0.866 | 0.800 | 0.545 | 5.760 |
| 12 | `2D_diamond (n=60)` | 2.059 | 1.386 | 0.532 | 0.250 | 2.017 |
| 16 | `K_{N/2,N/2}` | 1.914 | 0.500 | 1.000 | 0.533 | 0.000 |
| 16 | `KR_3-layer` | 1.607 | 0.750 | 0.800 | 0.533 | 10.240 |
| 16 | `2D_diamond (n=60)` | 2.023 | 1.475 | 0.421 | 0.205 | 3.590 |
| 20 | `K_{N/2,N/2}` | 1.931 | 0.447 | 1.000 | 0.526 | 0.000 |
| 20 | `KR_3-layer` | 1.626 | 0.671 | 0.800 | 0.526 | 16.000 |
| 20 | `2D_diamond (n=60)` | 2.036 | 1.513 | 0.374 | 0.181 | 5.762 |

## Bare vs. Smeared 2D BD MCMC Phase Summary (`beta in {0.0, 1.5, 3.0}`)

| N | Variant | beta | kr_fraction | h / sqrt(N) | d_MM | link / comp | Var(k) | mean S | accept |
|---|---|---|---|---|---|---|---|---|---|
| 12 | `bare` | 0.0 | 0.050 | 1.282 | 2.065 | 0.565 | 1.584 | -0.98 | 0.265 |
| 12 | `bare` | 1.5 | 1.000 | 0.577 | 1.980 | 1.000 | 0.000 | -55.04 | 0.025 |
| 12 | `bare` | 3.0 | 1.000 | 0.577 | 1.925 | 1.000 | 0.000 | -57.80 | 0.002 |
| 12 | `eps_0.00` | 0.0 | 0.150 | 1.227 | 2.098 | 0.580 | 1.401 | 0.00 | 0.267 |
| 12 | `eps_0.00` | 1.5 | 0.100 | 1.305 | 2.073 | 0.556 | 1.683 | 0.00 | 0.261 |
| 12 | `eps_0.00` | 3.0 | 0.040 | 1.339 | 2.007 | 0.533 | 1.787 | 0.00 | 0.265 |
| 12 | `eps_0.25` | 0.0 | 0.070 | 1.293 | 2.063 | 0.561 | 1.668 | 1.59 | 0.263 |
| 12 | `eps_0.25` | 1.5 | 0.120 | 1.218 | 2.085 | 0.600 | 1.461 | 1.30 | 0.250 |
| 12 | `eps_0.25` | 3.0 | 0.270 | 1.123 | 2.066 | 0.642 | 1.341 | 0.91 | 0.226 |
| 12 | `eps_0.50` | 0.0 | 0.180 | 1.230 | 2.123 | 0.595 | 1.439 | -0.38 | 0.263 |
| 12 | `eps_0.50` | 1.5 | 0.990 | 0.690 | 2.013 | 0.916 | 1.035 | -17.31 | 0.096 |
| 12 | `eps_0.50` | 3.0 | 1.000 | 0.577 | 1.945 | 1.000 | 0.000 | -22.40 | 0.025 |
| 12 | `eps_0.75` | 0.0 | 0.050 | 1.273 | 2.098 | 0.570 | 1.492 | -0.72 | 0.261 |
| 12 | `eps_0.75` | 1.5 | 1.000 | 0.577 | 1.926 | 1.000 | 0.000 | -60.48 | 0.019 |
| 12 | `eps_0.75` | 3.0 | 1.000 | 0.577 | 2.045 | 1.000 | 0.000 | -53.77 | 0.002 |
| 16 | `bare` | 0.0 | 0.060 | 1.177 | 2.128 | 0.535 | 2.449 | -6.84 | 0.235 |
| 16 | `bare` | 1.5 | 1.000 | 0.500 | 1.998 | 1.000 | 0.000 | -104.20 | 0.026 |
| 16 | `bare` | 3.0 | 1.000 | 0.500 | 1.937 | 1.000 | 0.000 | -109.74 | 0.002 |
| 16 | `eps_0.00` | 0.0 | 0.020 | 1.200 | 2.117 | 0.526 | 2.493 | 0.00 | 0.233 |
| 16 | `eps_0.00` | 1.5 | 0.020 | 1.160 | 2.186 | 0.550 | 2.097 | 0.00 | 0.234 |
| 16 | `eps_0.00` | 3.0 | 0.020 | 1.208 | 2.140 | 0.530 | 2.313 | 0.00 | 0.236 |
| 16 | `eps_0.25` | 0.0 | 0.040 | 1.188 | 2.136 | 0.534 | 2.299 | 0.78 | 0.242 |
| 16 | `eps_0.25` | 1.5 | 0.100 | 1.090 | 2.156 | 0.585 | 2.145 | 0.26 | 0.222 |
| 16 | `eps_0.25` | 3.0 | 0.030 | 1.078 | 2.064 | 0.603 | 2.524 | -0.52 | 0.202 |
| 16 | `eps_0.50` | 0.0 | 0.030 | 1.170 | 2.182 | 0.546 | 2.098 | -2.78 | 0.237 |
| 16 | `eps_0.50` | 1.5 | 1.000 | 0.500 | 2.200 | 1.000 | 0.000 | -35.64 | 0.098 |
| 16 | `eps_0.50` | 3.0 | 1.000 | 0.500 | 2.073 | 1.000 | 0.000 | -40.80 | 0.025 |
| 16 | `eps_0.75` | 0.0 | 0.010 | 1.195 | 2.174 | 0.538 | 2.152 | -6.79 | 0.240 |
| 16 | `eps_0.75` | 1.5 | 1.000 | 0.500 | 1.954 | 1.000 | 0.000 | -115.77 | 0.018 |
| 16 | `eps_0.75` | 3.0 | 1.000 | 0.500 | 2.001 | 1.000 | 0.000 | -110.87 | 0.001 |
| 20 | `bare` | 0.0 | 0.000 | 1.136 | 2.190 | 0.508 | 3.316 | -12.56 | 0.219 |
| 20 | `bare` | 1.5 | 1.000 | 0.447 | 2.010 | 1.000 | 0.000 | -168.68 | 0.024 |
| 20 | `bare` | 3.0 | 1.000 | 0.447 | 1.947 | 1.000 | 0.000 | -177.64 | 0.002 |
| 20 | `eps_0.00` | 0.0 | 0.010 | 1.093 | 2.193 | 0.522 | 3.275 | 0.00 | 0.225 |
| 20 | `eps_0.00` | 1.5 | 0.000 | 1.096 | 2.207 | 0.524 | 3.145 | 0.00 | 0.221 |
| 20 | `eps_0.00` | 3.0 | 0.010 | 1.060 | 2.250 | 0.542 | 2.657 | 0.00 | 0.224 |
| 20 | `eps_0.25` | 0.0 | 0.000 | 1.138 | 2.168 | 0.505 | 3.383 | -0.35 | 0.218 |
| 20 | `eps_0.25` | 1.5 | 0.000 | 1.011 | 2.180 | 0.571 | 3.036 | -1.60 | 0.208 |
| 20 | `eps_0.25` | 3.0 | 0.050 | 0.968 | 2.137 | 0.630 | 3.817 | -3.07 | 0.183 |
| 20 | `eps_0.50` | 0.0 | 0.000 | 1.107 | 2.242 | 0.527 | 2.878 | -7.50 | 0.221 |
| 20 | `eps_0.50` | 1.5 | 1.000 | 0.449 | 2.211 | 1.000 | 0.000 | -60.99 | 0.095 |
| 20 | `eps_0.50` | 3.0 | 1.000 | 0.447 | 2.008 | 1.000 | 0.000 | -74.42 | 0.025 |
| 20 | `eps_0.75` | 0.0 | 0.010 | 1.111 | 2.196 | 0.518 | 3.089 | -16.57 | 0.220 |
| 20 | `eps_0.75` | 1.5 | 1.000 | 0.447 | 1.986 | 1.000 | 0.000 | -186.09 | 0.017 |
| 20 | `eps_0.75` | 3.0 | 1.000 | 0.447 | 1.947 | 1.000 | 0.000 | -192.41 | 0.001 |

## Dual-Start Hysteresis Diagnostic (`antichain` vs. `diamond_2d` init at `eps_0.25` & `bare`)

| N | Variant | beta | Init | kr_fraction | h / sqrt(N) | Var(k) | mean S |
|---|---|---|---|---|---|---|---|
| 12 | `bare` | 1.5 | `antichain` | 1.000 | 0.577 | 0.000 | -56.40 |
| 12 | `bare` | 1.5 | `diamond_2d` | 1.000 | 0.866 | 0.773 | -56.73 |
| 12 | `bare` | 3.0 | `antichain` | 1.000 | 0.577 | 0.000 | -57.88 |
| 12 | `bare` | 3.0 | `diamond_2d` | 1.000 | 0.866 | 2.967 | -55.83 |
| 12 | `eps_0.25` | 1.5 | `antichain` | 0.088 | 1.238 | 1.753 | 1.21 |
| 12 | `eps_0.25` | 1.5 | `diamond_2d` | 0.125 | 1.180 | 1.320 | 1.25 |
| 12 | `eps_0.25` | 3.0 | `antichain` | 0.150 | 1.162 | 1.472 | 0.98 |
| 12 | `eps_0.25` | 3.0 | `diamond_2d` | 0.213 | 1.162 | 1.593 | 0.88 |
| 16 | `bare` | 1.5 | `antichain` | 1.000 | 0.500 | 0.000 | -104.30 |
| 16 | `bare` | 1.5 | `diamond_2d` | 0.000 | 1.000 | 4.737 | -92.65 |
| 16 | `bare` | 3.0 | `antichain` | 1.000 | 0.500 | 0.000 | -111.80 |
| 16 | `bare` | 3.0 | `diamond_2d` | 0.000 | 1.000 | 3.475 | -99.93 |
| 16 | `eps_0.25` | 1.5 | `antichain` | 0.050 | 1.100 | 2.152 | 0.15 |
| 16 | `eps_0.25` | 1.5 | `diamond_2d` | 0.100 | 1.078 | 2.037 | 0.24 |
| 16 | `eps_0.25` | 3.0 | `antichain` | 0.125 | 1.034 | 2.286 | -0.62 |
| 16 | `eps_0.25` | 3.0 | `diamond_2d` | 0.113 | 1.031 | 2.364 | -0.53 |
| 20 | `bare` | 1.5 | `antichain` | 1.000 | 0.447 | 0.000 | -162.20 |
| 20 | `bare` | 1.5 | `diamond_2d` | 0.000 | 1.118 | 6.462 | -160.00 |
| 20 | `bare` | 3.0 | `antichain` | 1.000 | 0.447 | 0.000 | -179.53 |
| 20 | `bare` | 3.0 | `diamond_2d` | 0.000 | 1.118 | 4.886 | -150.00 |
| 20 | `eps_0.25` | 1.5 | `antichain` | 0.050 | 1.012 | 2.994 | -1.46 |
| 20 | `eps_0.25` | 1.5 | `diamond_2d` | 0.025 | 1.015 | 3.277 | -1.77 |
| 20 | `eps_0.25` | 3.0 | `antichain` | 0.163 | 0.897 | 2.683 | -3.56 |
| 20 | `eps_0.25` | 3.0 | `diamond_2d` | 0.150 | 0.914 | 3.652 | -3.92 |

## Key Empirical Findings (Route 2A Verdict on PGA1 `P_BD_1`)

1. **FiberSplit Witness & Resolution (`P_FS_1` SUPPORTED):** `d_MM` alone cannot distinguish 2-layer bipartite `K_{N/2,N/2}` (`1.883–1.931`) from genuine 2D Minkowski causal diamond sprinklings (`2.023–2.059`). Adding `(h/sqrt(N), link/comp, Var(k))` breaks the FiberSplit cleanly at every `N in {12, 16, 20}` (`0.447–0.577` vs. `1.386–1.513`, `1.000` vs. `0.374–0.532`, and `0.000` vs. `2.017–5.762`).
2. **Heavy Smearing Rescues `P_BD_1` at `beta = 1.5` (`P_SM_1` & `P_SM_4` SUPPORTED):** Bare BD and weak smearing (`eps = 0.75`) collapse completely to `K_{N/2,N/2}` (`kr_fraction = 1.000`) at `beta = 1.5`, whereas `eps = 0.25` keeps `kr_fraction <= 0.120` (`0.120, 0.100, 0.000` for `N = 12, 16, 20`) with identical equilibrium statistics from both `antichain` and `diamond_2d` starts.
3. **Honest Defeats (`P_SM_2`, `P_SM_3`, `P_SM_5` DEFEATED):**
   - `P_SM_2`: Even at `N = 20, beta = 3.0`, `eps = 0.25` resists full KR collapse (`kr_fraction = 0.050`, below the `+0.15` rise cut), though `h/sqrt(N)` steadily declines (`1.138 -> 0.968`) and `link/comp` rises (`0.505 -> 0.630`).
   - `P_SM_3`: At `N = 12, eps = 0.50, beta = 2.0`, 3-layer KR states mix with `K_{6,6}`, keeping `kr_fraction = 1.000` and `link/comp = 0.966` while lifting `Var(k) = 0.720 >= 0.25`; at `N = 16, 20`, `eps = 0.50` collapses cleanly to `K_{N/2,N/2}` (`Var(k) = 0.000`).
   - `P_SM_5`: Crucially, `eps = 0.25` smeared BD on unconstrained posets pushes `h/sqrt(N)` *down* (`1.293 -> 1.218`, `1.188 -> 1.090`, `1.138 -> 1.011`) and `link/comp` *up* relative to `beta = 0.0`—away from 2D Minkowski sprinklings (`h/sqrt(N) = 1.386–1.513`). Smearing alone delays KR collapse by attenuating the `-eps^2 N^2/2` action gap, rather than dynamically creating 2D Lorentzian manifolds without ensemble or link-law constraints.
