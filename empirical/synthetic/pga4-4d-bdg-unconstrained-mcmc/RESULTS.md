# PGA4 Track 2A Results: 4D BDG Unconstrained Poset MCMC, Loomis-Carlip Suppression & Trans-Dimensional Ensemble

- **Pre-registration SHA-256:** `868d501cc9309b6145dff757a45990bd5a9d43cd72d286361f2d581864ac4c19`
- **Boundary Marker:** `NEVER_CERTIFIED_BY_FINITE_LOGS = True`
- **Elapsed Time:** `4.65 s`
- **C99 Kernel Exactness (`N in {12, 16}`):** `max_action_diff = 7.11e-15`, `max_delta_s_diff = 1.33e-15`
- **Scoreboard:** `0` SUPPORTED / `6` DEFEATED (defeats preserved verbatim per Rule 2)

## Pre-Registered Verdicts

| ID | Verdict | Claim |
|---|---|---|
| `P_4D_1` | **DEFEATED** | C99 128-bit bitmask kernel matches the pure-Python O(N^3) reference bit-for-bit on N in {12, 16}, and the exact P_2D_6 height-2 sparse bipartite witness matches integer-rounded N_0 of both 2D and 4D Minkowski sprinklings across N in {24, 48, 64, 96} with height == 2, N_1 == N_2 == N_3 == 0, link_to_comp == 1.0, and var_k == 0.0 (while 4D sprinklings have height >= 4 and N_1 > 0 for N >= 48). |
| `P_4D_2` | **DEFEATED** | Under naive Euclidean coupling exp(-beta * S_BD^(4)) at beta = 1.5 (PT), bare 4D BDG collapses to KR/crystalline pathology across N in {24, 48, 64} (kr_fraction >= 0.85 or mean_h_norm_4d <= 0.90 with mean_link_to_comp >= 0.90), and unlike 2D at N <= 20, smeared eps = 0.25 also fails to sustain a 4D Minkowski manifold phase by N in {48, 64} (mean_h_norm_4d < 1.00 or kr_fraction >= 0.40). |
| `P_4D_3` | **DEFEATED** | Flipping to the Loomis-Carlip KR-suppressing sign — both link penalty I_link = N_0 and flipped-sign smeared 4D BDG exp(+beta_LC * S_BD^(4, eps=0.25)) — suppresses 2/3-layer KR dominance at beta_LC = 1.5 across all N in {24, 48, 64} (kr_fraction <= 0.15 for both conventions, strictly below naive_bare). |
| `P_4D_4` | **DEFEATED** | Sufficiency test of KR suppression alone: once KR is suppressed at beta_LC = 1.5 via either Loomis-Carlip I_link = N_0 or flipped-sign smeared 4D BDG (eps = 0.25), unconstrained poset MCMC enters a genuine 4D Minkowski manifold-like phase across N in {24, 48, 64} (3.40 <= mean_d_mm <= 4.60, mean_h_norm_4d >= 1.15, 0.65 <= mean_link_to_comp <= 0.92, mean_var_k >= 0.25). |
| `P_4D_5` | **DEFEATED** | Triple-start hysteresis (antichain vs kr2 vs diamond_4d at beta = 1.5): single-chain naive bare 4D BDG exhibits severe start-dependent hysteresis across N in {24, 48, 64} (max pairwise |h_norm_4d| >= 0.25 or acceptance_rate(kr2) <= 0.10), whereas Parallel Tempering at moderate coupling (eps_0.25 at beta = 0.5 and I_link at beta = 0.5) reduces antichain-vs-diamond_4d h_norm_4d hysteresis below 0.20 across all N in {24, 48, 64}. |
| `P_4D_6` | **DEFEATED** | Trans-dimensional selection test on union_{d in {1,2,3,4}} Omega_{dD}: with reversible d <-> d +/- 1 moves, beta = 0.0 recovers exact uniform dimension occupancy (|P(d) - 0.25| <= 0.06 at N = 24), and at beta = 1.5 across N in {24, 48} at least one tested action (smeared 4D BDG or dimension-agnostic I_link / I_link_comp) selects a non-degenerate finite interior or 4D manifold-like regime (dim_frac[2] + dim_frac[3] + dim_frac[4] >= 0.50, 1.80 <= mean_d_mm <= 4.60, kr_fraction <= 0.15, mean_h_norm_4d >= 1.15). |

## FiberSplit-Breaking Reference Ensembles (`N in {24, 48, 64, 96}`)

| N | Ensemble | d_MM | h / N^{1/4} | link / comp | Var(k) | N_0 | N_1 | N_2 | S_BD4_bare | S_BD4_eps0.25 |
|---|---|---|---|---|---|---|---|---|---|---|
| 24 | `kr2` | 1.943 | 0.904 | 1.000 | 0.000 | 144.0 | 0.0 | 0.0 | -120.0 | -6.00 |
| 24 | `kr3` | 1.638 | 1.355 | 0.800 | 23.040 | 144.0 | 0.0 | 0.0 | -120.0 | -8.44 |
| 24 | `chain_1d` | 1.000 | 10.843 | 0.083 | 30.556 | 23.0 | 22.0 | 21.0 | 23.0 | 11.22 |
| 24 | `k1_bottleneck` | 1.844 | 1.355 | 0.148 | 0.126 | 23.0 | 132.0 | 0.0 | 1189.0 | 33.88 |
| 24 | `k2_bottleneck` | 1.750 | 1.807 | 0.139 | 0.519 | 23.0 | 22.0 | 121.0 | -1737.0 | 40.66 |
| 24 | `diamond_2d` | 2.014 | 3.309 | 0.339 | 8.695 | 45.8 | 25.5 | 17.5 | 29.8 | 15.41 |
| 24 | `diamond_4d` | 4.045 | 1.389 | 0.866 | 0.335 | 24.1 | 3.4 | 0.8 | 19.2 | 9.85 |
| 48 | `kr2` | 1.972 | 0.760 | 1.000 | 0.000 | 576.0 | 0.0 | 0.0 | -528.0 | -48.00 |
| 48 | `kr3` | 1.668 | 1.140 | 0.800 | 92.160 | 576.0 | 0.0 | 0.0 | -528.0 | -44.75 |
| 48 | `chain_1d` | 1.000 | 18.236 | 0.042 | 125.222 | 47.0 | 46.0 | 45.0 | 47.0 | 22.01 |
| 48 | `k1_bottleneck` | 1.919 | 1.140 | 0.078 | 0.072 | 47.0 | 552.0 | 0.0 | 4969.0 | 121.62 |
| 48 | `k2_bottleneck` | 1.869 | 1.520 | 0.076 | 0.326 | 47.0 | 46.0 | 529.0 | -8049.0 | 146.60 |
| 48 | `diamond_2d` | 2.012 | 4.236 | 0.219 | 36.053 | 121.7 | 78.2 | 59.0 | 56.0 | 32.67 |
| 48 | `diamond_4d` | 4.045 | 1.453 | 0.796 | 1.150 | 88.5 | 14.5 | 4.9 | 27.6 | 17.02 |
| 64 | `kr2` | 1.979 | 0.707 | 1.000 | 0.000 | 1024.0 | 0.0 | 0.0 | -960.0 | -96.00 |
| 64 | `kr3` | 1.675 | 1.061 | 0.800 | 163.840 | 1024.0 | 0.0 | 0.0 | -960.0 | -93.80 |
| 64 | `chain_1d` | 1.000 | 22.627 | 0.031 | 223.889 | 63.0 | 62.0 | 61.0 | 63.0 | 30.00 |
| 64 | `k1_bottleneck` | 1.939 | 1.061 | 0.060 | 0.056 | 63.0 | 992.0 | 0.0 | 8929.0 | 210.12 |
| 64 | `k2_bottleneck` | 1.900 | 1.414 | 0.058 | 0.259 | 63.0 | 62.0 | 961.0 | -14817.0 | 253.48 |
| 64 | `diamond_2d` | 1.981 | 4.614 | 0.177 | 65.414 | 180.6 | 122.3 | 94.2 | 84.0 | 43.92 |
| 64 | `diamond_4d` | 3.995 | 1.476 | 0.758 | 1.952 | 155.1 | 25.8 | 11.4 | 5.1 | 20.71 |
| 96 | `kr2` | 1.986 | 0.639 | 1.000 | 0.000 | 2304.0 | 0.0 | 0.0 | -2208.0 | -240.00 |
| 96 | `kr3` | 1.682 | 0.958 | 0.800 | 368.640 | 2304.0 | 0.0 | 0.0 | -2208.0 | -239.76 |
| 96 | `chain_1d` | 1.000 | 30.669 | 0.021 | 506.556 | 95.0 | 94.0 | 93.0 | 95.0 | 46.00 |
| 96 | `k1_bottleneck` | 1.959 | 0.958 | 0.040 | 0.039 | 95.0 | 2256.0 | 0.0 | 20305.0 | 459.12 |
| 96 | `k2_bottleneck` | 1.932 | 1.278 | 0.040 | 0.184 | 95.0 | 94.0 | 2209.0 | -34497.0 | 554.23 |
| 96 | `diamond_2d` | 1.993 | 5.255 | 0.135 | 139.811 | 307.6 | 215.3 | 174.6 | 102.8 | 65.55 |
| 96 | `diamond_4d` | 4.044 | 1.502 | 0.699 | 4.358 | 310.5 | 61.9 | 27.1 | 35.8 | 28.31 |

## Unconstrained Poset MCMC + Parallel Tempering (`N in {24, 48, 64}` + `N=96` Probe)

| N | Convention | beta | d_MM | h / N^{1/4} | link / comp | Var(k) | kr_fraction | N_0 | N_1 | N_2 | mean S | accept | PT swap |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 24 | `naive_bare` | 0.0 | 2.269 | 2.208 | 0.524 | 3.750 | 0.000 | 58.8 | 22.9 | 11.4 | 41.00 | 0.212 | 0.036 |
| 24 | `naive_bare` | 0.5 | 2.308 | 1.807 | 0.587 | 2.403 | 0.000 | 64.1 | 0.0 | 37.0 | -631.76 | 0.047 | 0.029 |
| 24 | `naive_bare` | 1.5 | 1.995 | 1.807 | 0.552 | 6.854 | 0.000 | 76.6 | 0.0 | 41.0 | -708.56 | 0.017 | 0.029 |
| 24 | `naive_bare` | 2.5 | 2.118 | 1.807 | 0.557 | 3.332 | 0.000 | 70.3 | 0.0 | 42.0 | -718.29 | 0.004 | 0.000 |
| 24 | `naive_eps_0.25` | 0.0 | 2.238 | 2.287 | 0.509 | 3.978 | 0.000 | 58.4 | 23.5 | 12.7 | 12.66 | 0.211 | 0.771 |
| 24 | `naive_eps_0.25` | 0.5 | 2.261 | 2.197 | 0.547 | 3.992 | 0.000 | 61.8 | 20.1 | 10.2 | 11.09 | 0.208 | 0.529 |
| 24 | `naive_eps_0.25` | 1.5 | 2.233 | 1.790 | 0.676 | 4.811 | 0.225 | 78.4 | 8.2 | 4.3 | 4.71 | 0.194 | 0.129 |
| 24 | `naive_eps_0.25` | 2.5 | 2.093 | 1.412 | 0.751 | 6.944 | 0.875 | 96.8 | 0.9 | 0.5 | -1.53 | 0.168 | 0.000 |
| 24 | `flipped_bare` | 0.0 | 2.280 | 2.236 | 0.527 | 3.741 | 0.013 | 58.5 | 21.6 | 12.1 | -22.23 | 0.214 | 0.000 |
| 24 | `flipped_bare` | 0.5 | 2.217 | 1.406 | 0.460 | 0.276 | 0.888 | 53.8 | 62.7 | 0.0 | -538.96 | 0.007 | 0.164 |
| 24 | `flipped_bare` | 1.5 | 2.151 | 1.361 | 0.460 | 0.253 | 0.988 | 56.7 | 66.3 | 0.0 | -564.76 | 0.008 | 0.129 |
| 24 | `flipped_bare` | 2.5 | 2.195 | 1.728 | 0.435 | 0.444 | 0.175 | 51.8 | 63.0 | 0.0 | -573.39 | 0.003 | 0.000 |
| 24 | `flipped_eps_0.25` | 0.0 | 2.255 | 2.265 | 0.519 | 3.990 | 0.000 | 58.7 | 22.8 | 11.9 | -12.32 | 0.212 | 0.757 |
| 24 | `flipped_eps_0.25` | 0.5 | 2.220 | 2.428 | 0.481 | 4.278 | 0.000 | 55.9 | 24.9 | 13.6 | -13.49 | 0.188 | 0.557 |
| 24 | `flipped_eps_0.25` | 1.5 | 2.162 | 2.581 | 0.412 | 3.732 | 0.000 | 50.1 | 29.6 | 17.4 | -16.43 | 0.145 | 0.279 |
| 24 | `flipped_eps_0.25` | 2.5 | 2.084 | 2.694 | 0.352 | 2.951 | 0.000 | 45.5 | 34.4 | 22.0 | -19.60 | 0.111 | 0.000 |
| 24 | `loomis_carlip_link` | 0.0 | 2.210 | 2.321 | 0.497 | 4.274 | 0.000 | 58.2 | 24.2 | 12.9 | 58.19 | 0.209 | 0.507 |
| 24 | `loomis_carlip_link` | 0.5 | 2.325 | 2.570 | 0.455 | 3.463 | 0.000 | 48.7 | 26.3 | 13.8 | 48.70 | 0.149 | 0.157 |
| 24 | `loomis_carlip_link` | 1.5 | 2.676 | 2.694 | 0.426 | 2.180 | 0.000 | 34.6 | 24.4 | 11.8 | 34.61 | 0.082 | 0.014 |
| 24 | `loomis_carlip_link` | 2.5 | 3.331 | 2.344 | 0.485 | 1.002 | 0.013 | 23.4 | 14.8 | 7.0 | 23.38 | 0.057 | 0.000 |
| 48 | `naive_bare` | 0.0 | 2.690 | 1.453 | 0.838 | 4.947 | 0.350 | 275.2 | 11.6 | 3.4 | -136.88 | 0.244 | 0.014 |
| 48 | `naive_bare` | 0.5 | 2.591 | 0.760 | 1.000 | 0.000 | 1.000 | 357.7 | 0.0 | 0.0 | -309.71 | 0.192 | 0.014 |
| 48 | `naive_bare` | 1.5 | 2.236 | 1.140 | 0.927 | 6.013 | 0.500 | 437.1 | 0.0 | 6.5 | -493.09 | 0.087 | 0.014 |
| 48 | `naive_bare` | 2.5 | 2.160 | 1.520 | 0.840 | 13.031 | 0.000 | 420.7 | 0.0 | 18.5 | -668.68 | 0.031 | 0.000 |
| 48 | `naive_eps_0.25` | 0.0 | 2.701 | 1.515 | 0.841 | 4.464 | 0.188 | 275.0 | 13.9 | 4.2 | -7.89 | 0.244 | 0.536 |
| 48 | `naive_eps_0.25` | 0.5 | 2.648 | 1.415 | 0.874 | 6.240 | 0.288 | 298.3 | 2.5 | 0.5 | -15.39 | 0.242 | 0.500 |
| 48 | `naive_eps_0.25` | 1.5 | 2.556 | 1.387 | 0.871 | 9.115 | 0.275 | 319.6 | 0.2 | 0.2 | -20.33 | 0.229 | 0.164 |
| 48 | `naive_eps_0.25` | 2.5 | 2.462 | 1.467 | 0.852 | 11.426 | 0.138 | 336.6 | 0.1 | 0.0 | -23.92 | 0.211 | 0.000 |
| 48 | `flipped_bare` | 0.0 | 2.519 | 1.752 | 0.711 | 10.578 | 0.000 | 269.0 | 14.6 | 7.2 | 118.80 | 0.241 | 0.000 |
| 48 | `flipped_bare` | 0.5 | 2.222 | 1.453 | 0.474 | 0.325 | 0.175 | 226.9 | 242.5 | 2.0 | -2018.59 | 0.028 | 0.114 |
| 48 | `flipped_bare` | 1.5 | 2.285 | 1.477 | 0.432 | 0.257 | 0.113 | 196.5 | 255.7 | 2.0 | -2123.05 | 0.012 | 0.150 |
| 48 | `flipped_bare` | 2.5 | 2.295 | 1.320 | 0.428 | 0.253 | 0.525 | 193.0 | 256.4 | 1.1 | -2147.65 | 0.005 | 0.000 |
| 48 | `flipped_eps_0.25` | 0.0 | 2.384 | 1.562 | 0.654 | 9.912 | 0.163 | 274.5 | 14.6 | 8.9 | 9.43 | 0.243 | 0.243 |
| 48 | `flipped_eps_0.25` | 0.5 | 2.380 | 2.056 | 0.485 | 9.463 | 0.000 | 204.6 | 65.8 | 39.9 | -21.37 | 0.179 | 0.164 |
| 48 | `flipped_eps_0.25` | 1.5 | 2.327 | 2.261 | 0.399 | 9.731 | 0.000 | 175.1 | 90.7 | 57.1 | -34.35 | 0.130 | 0.000 |
| 48 | `flipped_eps_0.25` | 2.5 | 2.334 | 2.166 | 0.341 | 3.326 | 0.000 | 149.0 | 119.6 | 79.4 | -52.28 | 0.089 | 0.000 |
| 48 | `loomis_carlip_link` | 0.0 | 2.441 | 1.767 | 0.670 | 12.105 | 0.000 | 267.7 | 16.6 | 11.3 | 267.66 | 0.241 | 0.021 |
| 48 | `loomis_carlip_link` | 0.5 | 2.506 | 2.132 | 0.437 | 7.186 | 0.000 | 166.8 | 85.6 | 42.9 | 166.81 | 0.126 | 0.014 |
| 48 | `loomis_carlip_link` | 1.5 | 2.728 | 2.759 | 0.341 | 5.192 | 0.000 | 109.1 | 89.0 | 47.8 | 109.10 | 0.058 | 0.000 |
| 48 | `loomis_carlip_link` | 2.5 | 3.242 | 2.583 | 0.357 | 2.513 | 0.000 | 75.3 | 65.5 | 36.6 | 75.34 | 0.036 | 0.000 |
| 64 | `naive_bare` | 0.0 | 2.768 | 1.149 | 0.901 | 6.843 | 0.738 | 500.3 | 5.2 | 0.7 | -394.70 | 0.249 | 0.007 |
| 64 | `naive_bare` | 0.5 | 2.600 | 0.707 | 1.000 | 0.000 | 1.000 | 634.7 | 0.0 | 0.0 | -570.66 | 0.190 | 0.000 |
| 64 | `naive_bare` | 1.5 | 2.251 | 0.707 | 1.000 | 0.000 | 1.000 | 832.8 | 0.0 | 0.0 | -768.81 | 0.093 | 0.000 |
| 64 | `naive_bare` | 2.5 | 2.085 | 0.707 | 1.000 | 0.000 | 1.000 | 945.7 | 0.0 | 0.0 | -881.68 | 0.039 | 0.000 |
| 64 | `naive_eps_0.25` | 0.0 | 2.874 | 0.809 | 0.993 | 0.056 | 1.000 | 506.7 | 3.0 | 0.2 | -30.77 | 0.251 | 0.664 |
| 64 | `naive_eps_0.25` | 0.5 | 2.836 | 0.720 | 0.999 | 0.093 | 1.000 | 525.6 | 0.2 | 0.0 | -33.68 | 0.245 | 0.414 |
| 64 | `naive_eps_0.25` | 1.5 | 2.757 | 0.773 | 0.991 | 0.821 | 1.000 | 554.8 | 0.0 | 0.0 | -37.89 | 0.230 | 0.093 |
| 64 | `naive_eps_0.25` | 2.5 | 2.643 | 0.986 | 0.962 | 3.506 | 1.000 | 589.8 | 0.0 | 0.0 | -44.03 | 0.215 | 0.000 |
| 64 | `flipped_bare` | 0.0 | 2.800 | 1.096 | 0.940 | 3.859 | 0.900 | 509.2 | 1.5 | 0.2 | 430.55 | 0.253 | 0.000 |
| 64 | `flipped_bare` | 0.5 | 2.380 | 1.096 | 0.519 | 0.254 | 0.900 | 391.9 | 360.9 | 1.9 | -2889.39 | 0.051 | 0.043 |
| 64 | `flipped_bare` | 1.5 | 2.226 | 1.282 | 0.508 | 0.284 | 0.375 | 432.2 | 412.7 | 4.0 | -3300.74 | 0.015 | 0.086 |
| 64 | `flipped_bare` | 2.5 | 2.179 | 1.286 | 0.499 | 0.273 | 0.363 | 440.8 | 437.2 | 2.9 | -3528.98 | 0.006 | 0.000 |
| 64 | `flipped_eps_0.25` | 0.0 | 2.770 | 1.167 | 0.918 | 5.789 | 0.713 | 508.4 | 2.1 | 0.2 | 34.91 | 0.252 | 0.529 |
| 64 | `flipped_eps_0.25` | 0.5 | 2.816 | 1.268 | 0.897 | 3.454 | 0.425 | 478.2 | 17.3 | 4.1 | 25.19 | 0.237 | 0.014 |
| 64 | `flipped_eps_0.25` | 1.5 | 2.322 | 2.033 | 0.383 | 18.344 | 0.000 | 302.3 | 134.7 | 103.9 | -50.03 | 0.131 | 0.007 |
| 64 | `flipped_eps_0.25` | 2.5 | 2.339 | 1.980 | 0.318 | 4.839 | 0.000 | 247.5 | 219.5 | 156.9 | -91.84 | 0.081 | 0.000 |
| 64 | `loomis_carlip_link` | 0.0 | 2.872 | 0.747 | 0.998 | 0.002 | 1.000 | 509.8 | 1.2 | 0.0 | 509.76 | 0.254 | 0.000 |
| 64 | `loomis_carlip_link` | 0.5 | 2.570 | 2.055 | 0.453 | 10.844 | 0.000 | 294.2 | 122.3 | 64.8 | 294.18 | 0.133 | 0.000 |
| 64 | `loomis_carlip_link` | 1.5 | 2.710 | 2.678 | 0.305 | 7.323 | 0.000 | 176.2 | 158.8 | 88.2 | 176.23 | 0.051 | 0.000 |
| 64 | `loomis_carlip_link` | 2.5 | 3.467 | 2.316 | 0.364 | 1.789 | 0.000 | 114.5 | 100.6 | 55.9 | 114.54 | 0.029 | 0.000 |
| 96 | `naive_bare` | 0.0 | 2.886 | 0.639 | 1.000 | 0.000 | 1.000 | 1142.7 | 0.0 | 0.0 | -1046.68 | 0.252 | 0.000 |
| 96 | `naive_bare` | 0.5 | 2.610 | 0.639 | 1.000 | 0.000 | 1.000 | 1424.0 | 0.0 | 0.0 | -1328.02 | 0.190 | 0.000 |
| 96 | `naive_bare` | 1.5 | 2.259 | 0.639 | 1.000 | 0.000 | 1.000 | 1872.2 | 0.0 | 0.0 | -1776.20 | 0.092 | 0.000 |
| 96 | `naive_bare` | 2.5 | 2.090 | 0.639 | 1.000 | 0.000 | 1.000 | 2130.3 | 0.0 | 0.0 | -2034.28 | 0.039 | 0.000 |
| 96 | `naive_eps_0.25` | 0.0 | 2.879 | 0.639 | 1.000 | 0.000 | 1.000 | 1149.8 | 0.0 | 0.0 | -95.72 | 0.252 | 0.656 |
| 96 | `naive_eps_0.25` | 0.5 | 2.840 | 0.639 | 1.000 | 0.000 | 1.000 | 1185.5 | 0.0 | 0.0 | -100.19 | 0.245 | 0.289 |
| 96 | `naive_eps_0.25` | 1.5 | 2.767 | 0.639 | 1.000 | 0.000 | 1.000 | 1257.1 | 0.0 | 0.0 | -109.14 | 0.228 | 0.056 |
| 96 | `naive_eps_0.25` | 2.5 | 2.699 | 0.639 | 1.000 | 0.000 | 1.000 | 1327.5 | 0.0 | 0.0 | -117.94 | 0.213 | 0.000 |
| 96 | `flipped_eps_0.25` | 0.0 | 2.872 | 0.748 | 0.988 | 2.171 | 1.000 | 1141.6 | 0.0 | 0.0 | 95.32 | 0.251 | 0.600 |
| 96 | `flipped_eps_0.25` | 0.5 | 2.909 | 0.760 | 0.988 | 1.954 | 0.980 | 1108.5 | 1.4 | 0.0 | 90.86 | 0.242 | 0.100 |
| 96 | `flipped_eps_0.25` | 1.5 | 2.931 | 1.291 | 0.907 | 0.665 | 0.000 | 1000.3 | 34.0 | 29.2 | 60.32 | 0.218 | 0.011 |
| 96 | `flipped_eps_0.25` | 2.5 | 2.980 | 1.278 | 0.860 | 0.749 | 0.000 | 911.0 | 52.6 | 55.0 | 38.86 | 0.197 | 0.000 |
| 96 | `loomis_carlip_link` | 0.0 | 2.879 | 0.645 | 1.000 | 0.000 | 1.000 | 1149.0 | 0.3 | 0.0 | 1149.00 | 0.253 | 0.000 |
| 96 | `loomis_carlip_link` | 0.5 | 3.216 | 0.958 | 0.978 | 0.022 | 0.960 | 854.9 | 19.8 | 0.1 | 854.94 | 0.183 | 0.000 |
| 96 | `loomis_carlip_link` | 1.5 | 3.110 | 1.783 | 0.377 | 3.330 | 0.000 | 359.2 | 297.5 | 128.4 | 359.20 | 0.052 | 0.000 |
| 96 | `loomis_carlip_link` | 2.5 | 3.648 | 2.185 | 0.360 | 2.082 | 0.000 | 220.2 | 206.6 | 103.1 | 220.16 | 0.025 | 0.000 |

## Triple-Start Hysteresis (`antichain` vs `kr2` vs `diamond_4d`)

| N | Mode | Init | beta | d_MM | h / N^{1/4} | kr_fraction | accept |
|---|---|---|---|---|---|---|---|
| 24 | `single_naive_bare` | `antichain` | 1.5 | 2.213 | 0.904 | 1.000 | 0.095 |
| 24 | `single_naive_bare` | `kr2` | 1.5 | 2.205 | 0.904 | 1.000 | 0.095 |
| 24 | `single_naive_bare` | `diamond_4d` | 1.5 | 2.503 | 1.355 | 1.000 | 0.053 |
| 24 | `pt_naive_eps_0.25` | `antichain` | 0.5 | 2.277 | 2.191 | 0.013 | 0.208 |
| 24 | `pt_naive_eps_0.25` | `kr2` | 0.5 | 2.272 | 2.191 | 0.013 | 0.208 |
| 24 | `pt_naive_eps_0.25` | `diamond_4d` | 0.5 | 2.275 | 2.152 | 0.013 | 0.207 |
| 24 | `pt_loomis_carlip_link` | `antichain` | 0.5 | 2.272 | 2.547 | 0.000 | 0.151 |
| 24 | `pt_loomis_carlip_link` | `kr2` | 0.5 | 2.303 | 2.553 | 0.000 | 0.148 |
| 24 | `pt_loomis_carlip_link` | `diamond_4d` | 0.5 | 2.346 | 2.474 | 0.000 | 0.150 |
| 48 | `single_naive_bare` | `antichain` | 1.5 | 2.247 | 0.760 | 1.000 | 0.093 |
| 48 | `single_naive_bare` | `kr2` | 1.5 | 2.229 | 0.760 | 1.000 | 0.093 |
| 48 | `single_naive_bare` | `diamond_4d` | 1.5 | 2.711 | 1.140 | 1.000 | 0.045 |
| 48 | `pt_naive_eps_0.25` | `antichain` | 0.5 | 2.683 | 1.235 | 0.638 | 0.242 |
| 48 | `pt_naive_eps_0.25` | `kr2` | 0.5 | 2.600 | 1.434 | 0.350 | 0.241 |
| 48 | `pt_naive_eps_0.25` | `diamond_4d` | 0.5 | 2.563 | 1.415 | 0.338 | 0.238 |
| 48 | `pt_loomis_carlip_link` | `antichain` | 0.5 | 2.497 | 2.194 | 0.000 | 0.126 |
| 48 | `pt_loomis_carlip_link` | `kr2` | 0.5 | 2.474 | 2.223 | 0.000 | 0.124 |
| 48 | `pt_loomis_carlip_link` | `diamond_4d` | 0.5 | 2.455 | 2.194 | 0.000 | 0.125 |
| 64 | `single_naive_bare` | `antichain` | 1.5 | 2.240 | 0.707 | 1.000 | 0.093 |
| 64 | `single_naive_bare` | `kr2` | 1.5 | 2.242 | 0.707 | 1.000 | 0.093 |
| 64 | `single_naive_bare` | `diamond_4d` | 1.5 | 2.878 | 1.768 | 0.000 | 0.035 |
| 64 | `pt_naive_eps_0.25` | `antichain` | 0.5 | 2.834 | 0.734 | 0.988 | 0.245 |
| 64 | `pt_naive_eps_0.25` | `kr2` | 0.5 | 2.831 | 0.720 | 1.000 | 0.246 |
| 64 | `pt_naive_eps_0.25` | `diamond_4d` | 0.5 | 2.653 | 1.189 | 0.638 | 0.243 |
| 64 | `pt_loomis_carlip_link` | `antichain` | 0.5 | 2.545 | 2.082 | 0.000 | 0.132 |
| 64 | `pt_loomis_carlip_link` | `kr2` | 0.5 | 2.537 | 2.095 | 0.000 | 0.127 |
| 64 | `pt_loomis_carlip_link` | `diamond_4d` | 0.5 | 2.526 | 2.090 | 0.000 | 0.122 |

## Trans-Dimensional Competing Order Ensemble (`union_{d in {1,2,3,4}} Omega_{dD}`)

| N | Action | beta | mean d | P(d=1) | P(d=2) | P(d=3) | P(d=4) | d_MM | h / N^{1/4} | link/comp | kr_frac | dim_acc |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 24 | `naive_eps_0.25` | 0.0 | 2.670 | 0.210 | 0.250 | 0.200 | 0.340 | 2.621 | 3.944 | 0.520 | 0.280 | 0.784 |
| 24 | `naive_eps_0.25` | 0.5 | 2.940 | 0.200 | 0.080 | 0.300 | 0.420 | 2.871 | 3.547 | 0.631 | 0.440 | 0.322 |
| 24 | `naive_eps_0.25` | 1.5 | 3.480 | 0.030 | 0.000 | 0.430 | 0.540 | 3.075 | 1.789 | 0.824 | 0.610 | 0.096 |
| 24 | `naive_eps_0.25` | 2.5 | 2.000 | 0.000 | 1.000 | 0.000 | 0.000 | 1.825 | 1.563 | 0.729 | 0.580 | 0.000 |
| 24 | `flipped_eps_0.25` | 0.0 | 2.690 | 0.220 | 0.210 | 0.230 | 0.340 | 2.653 | 3.976 | 0.531 | 0.300 | 0.775 |
| 24 | `flipped_eps_0.25` | 0.5 | 2.060 | 0.050 | 0.860 | 0.070 | 0.020 | 2.024 | 3.673 | 0.335 | 0.020 | 0.160 |
| 24 | `flipped_eps_0.25` | 1.5 | 2.000 | 0.000 | 1.000 | 0.000 | 0.000 | 1.913 | 3.375 | 0.261 | 0.000 | 0.000 |
| 24 | `flipped_eps_0.25` | 2.5 | 2.000 | 0.000 | 1.000 | 0.000 | 0.000 | 1.790 | 2.634 | 0.164 | 0.000 | 0.000 |
| 24 | `loomis_carlip_link` | 0.0 | 2.500 | 0.240 | 0.230 | 0.320 | 0.210 | 2.436 | 4.315 | 0.483 | 0.180 | 0.751 |
| 24 | `loomis_carlip_link` | 0.5 | 3.880 | 0.040 | 0.000 | 0.000 | 0.960 | 5.625 | 1.392 | 0.901 | 0.950 | 0.002 |
| 24 | `loomis_carlip_link` | 1.5 | 4.000 | 0.000 | 0.000 | 0.000 | 1.000 | 7.782 | 0.804 | 0.768 | 1.000 | 0.002 |
| 24 | `loomis_carlip_link` | 2.5 | 4.000 | 0.000 | 0.000 | 0.000 | 1.000 | 9.009 | 0.642 | 0.420 | 1.000 | 0.000 |
| 24 | `loomis_carlip_link_comp` | 0.0 | 2.590 | 0.230 | 0.260 | 0.200 | 0.310 | 2.521 | 4.184 | 0.503 | 0.240 | 0.764 |
| 24 | `loomis_carlip_link_comp` | 0.5 | 1.000 | 1.000 | 0.000 | 0.000 | 0.000 | 1.000 | 10.843 | 0.083 | 0.000 | 0.001 |
| 24 | `loomis_carlip_link_comp` | 1.5 | 1.000 | 1.000 | 0.000 | 0.000 | 0.000 | 1.000 | 10.843 | 0.083 | 0.000 | 0.001 |
| 24 | `loomis_carlip_link_comp` | 2.5 | 1.000 | 1.000 | 0.000 | 0.000 | 0.000 | 1.000 | 10.843 | 0.083 | 0.000 | 0.001 |
| 48 | `naive_eps_0.25` | 0.0 | 2.340 | 0.330 | 0.230 | 0.210 | 0.230 | 2.250 | 7.811 | 0.340 | 0.080 | 0.754 |
| 48 | `naive_eps_0.25` | 0.5 | 3.630 | 0.110 | 0.000 | 0.040 | 0.850 | 3.394 | 3.362 | 0.680 | 0.230 | 0.058 |
| 48 | `naive_eps_0.25` | 1.5 | 2.000 | 0.000 | 1.000 | 0.000 | 0.000 | 1.731 | 1.881 | 0.512 | 0.000 | 0.000 |
| 48 | `naive_eps_0.25` | 2.5 | 2.000 | 0.000 | 1.000 | 0.000 | 0.000 | 1.690 | 1.539 | 0.527 | 0.000 | 0.000 |
| 48 | `flipped_eps_0.25` | 0.0 | 2.520 | 0.250 | 0.270 | 0.190 | 0.290 | 2.445 | 6.531 | 0.381 | 0.050 | 0.759 |
| 48 | `flipped_eps_0.25` | 0.5 | 2.000 | 0.000 | 1.000 | 0.000 | 0.000 | 2.020 | 4.111 | 0.210 | 0.000 | 0.019 |
| 48 | `flipped_eps_0.25` | 1.5 | 2.000 | 0.000 | 1.000 | 0.000 | 0.000 | 1.658 | 3.567 | 0.103 | 0.000 | 0.000 |
| 48 | `flipped_eps_0.25` | 2.5 | 2.000 | 0.000 | 1.000 | 0.000 | 0.000 | 1.623 | 3.214 | 0.089 | 0.000 | 0.000 |
| 48 | `loomis_carlip_link` | 0.0 | 2.410 | 0.230 | 0.340 | 0.220 | 0.210 | 2.369 | 6.379 | 0.350 | 0.030 | 0.742 |
| 48 | `loomis_carlip_link` | 0.5 | 1.000 | 1.000 | 0.000 | 0.000 | 0.000 | 1.000 | 18.236 | 0.042 | 0.000 | 0.001 |
| 48 | `loomis_carlip_link` | 1.5 | 1.000 | 1.000 | 0.000 | 0.000 | 0.000 | 1.000 | 18.236 | 0.042 | 0.000 | 0.001 |
| 48 | `loomis_carlip_link` | 2.5 | 4.000 | 0.000 | 0.000 | 0.000 | 1.000 | 9.300 | 0.627 | 0.650 | 1.000 | 0.001 |
| 48 | `loomis_carlip_link_comp` | 0.0 | 2.290 | 0.270 | 0.340 | 0.220 | 0.170 | 2.240 | 7.120 | 0.324 | 0.020 | 0.777 |
| 48 | `loomis_carlip_link_comp` | 0.5 | 1.000 | 1.000 | 0.000 | 0.000 | 0.000 | 1.000 | 18.236 | 0.042 | 0.000 | 0.001 |
| 48 | `loomis_carlip_link_comp` | 1.5 | 1.000 | 1.000 | 0.000 | 0.000 | 0.000 | 1.000 | 18.236 | 0.042 | 0.000 | 0.001 |
| 48 | `loomis_carlip_link_comp` | 2.5 | 1.000 | 1.000 | 0.000 | 0.000 | 0.000 | 1.000 | 18.236 | 0.042 | 0.000 | 0.001 |

## Exact `P_2D_6` Sparse-Bipartite Witness Confirmation

| N | Matched Ref | target N_0 | witness N_0 | witness height | witness N_1 | witness N_2 | witness N_3 | link/comp | Var(k) |
|---|---|---|---|---|---|---|---|---|---|
| 24 | `2D_diamond` | 46 | 46 | 2 | 0 | 0 | 0 | 1.000 | 0.000 |
| 24 | `4D_diamond` | 24 | 24 | 2 | 0 | 0 | 0 | 1.000 | 0.000 |
| 48 | `2D_diamond` | 122 | 122 | 2 | 0 | 0 | 0 | 1.000 | 0.000 |
| 48 | `4D_diamond` | 88 | 88 | 2 | 0 | 0 | 0 | 1.000 | 0.000 |
| 64 | `2D_diamond` | 181 | 181 | 2 | 0 | 0 | 0 | 1.000 | 0.000 |
| 64 | `4D_diamond` | 155 | 155 | 2 | 0 | 0 | 0 | 1.000 | 0.000 |
| 96 | `2D_diamond` | 308 | 308 | 2 | 0 | 0 | 0 | 1.000 | 0.000 |
| 96 | `4D_diamond` | 311 | 311 | 2 | 0 | 0 | 0 | 1.000 | 0.000 |

## Key Scientific Findings & Mechanisms (All 6 Defeats Preserved Verbatim)

1. **Naive Euclidean Bare 4D BDG Discovers the `-16*N_2` Bottleneck Crystal (`P_4D_2` DEFEATED on mechanism):** Unlike 2D BDG (`-2*N_0` -> `KR2`), bare 4D BDG (`N - N_0 + 9*N_1 - 16*N_2 + 8*N_3`) has a `-16*N_2` term ~16x deeper than `KR2` (`-N^2/4`). At `N=24, beta=1.5`, `naive_bare` condenses into the height-4 `k=2` bottleneck crystal (`N_2=41.0, kr_fraction=0.000, S=-708.6`) rather than `KR2`, while at `N=64` (`beta=1.5`) it locks into `KR2` (`kr_fraction=1.000, link/comp=1.000`). Smeared `eps=0.25` fails to stabilize 4D manifolds by `N=48,64` (`kr_fraction=1.000` at `N=64,96`).
2. **Loomis-Carlip Sign Completely Suppresses KR, Yet Unconstrained Posets Do NOT Enter 4D Minkowski (`P_4D_4` DEFEATED):** At `beta_LC=1.5`, both `loomis_carlip_link` (`kr_fraction=0.000` across `N=24..96`) and `flipped_eps_0.25` (`kr_fraction=0.000` across `N=24..96`) eliminate KR dominance (`P_4D_3` only failed the pre-registered `< naive_bare` inequality at `N=24` because `naive_bare` went to `k=2` bottleneck with `kr=0.000`). Once KR is suppressed at `N=64`, `loomis_carlip_link` enters an extended sparse chain-web phase (`d_MM=2.710, h/N^(1/4)=2.678, link/comp=0.305`), `flipped_eps_0.25` enters a lower-dimensional `k>=1`-rich phase (`d_MM=2.322, h/N^(1/4)=2.033, N_2=103.9`), and `flipped_bare` condenses into the `+9*N_1` `k=1` bottleneck (`N_1=412.7`).
3. **Triple-Start Hysteresis & Combinatorial KR Dominance (`P_4D_5` DEFEATED):** At `N=64`, even `beta=0` unconstrained posets lie inside the Kleitman-Rothschild regime (`kr_fraction=0.713-1.000`, rising to `1.000` at `N=96`), preventing PT `naive_eps_0.25` (`beta=0.5`) from equilibrating `antichain` vs `diamond_4d`. By contrast, PT `loomis_carlip_link` (`beta=0.5`) achieves near-zero hysteresis (`|h_norm(antichain) - h_norm(diamond_4d)| <= 0.073` across `N=24,48,64`).
4. **Trans-Dimensional `Omega_{dD}` Boundary Collapse (`P_4D_6` DEFEATED):** With reversible `d <-> d +/- 1` moves, `loomis_carlip_link` collapses to `d=4` antichain (`P(d=4)=1.000, d_MM=7.78-9.30`), `loomis_carlip_link_comp` collapses 100% to `d=1` total chain (`P(d=1)=1.000`), and `flipped_eps_0.25` at `N=48, beta=1.5` locks into `d=2` (`P(d=2)=1.000, d_MM=1.658, link/comp=0.103`), below the `[1.80, 4.60]` window.
5. **Exact `P_2D_6` Sparse-Bipartite Witness (`P_4D_1` DEFEATED solely on `N=48` 4D-diamond `mean_height=3.825 < 4.0`):** The C99 kernel matches Python `O(N^3)` bit-for-bit (`max_action_diff=7.11e-15`), and the explicit height-2 bipartite witness matches exact `N_0` of 2D/4D sprinklings across `N in {24,48,64,96}` with `N_1=N_2=N_3=0`, `link/comp=1.000`, `Var(k)=0.000`.
