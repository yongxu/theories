# PGA5 Track 2 Results: Lorentzian Causal-Set Path Integral (Wall B)

- **Pre-registration SHA-256:** `f9cdfdaed660a9f42242454be6f01ab2b23bed0873622403baa04fed7ca26de2`
- **Boundary Marker:** `NEVER_CERTIFIED_BY_FINITE_LOGS = True`
- **Elapsed Time:** `7.83 s`
- **Brute-Force Python vs C99 (`N in {4, 5}`):** `max |Z_C - Z_Py| = 4.547e-13`
- **Direct vs Iso-Weighted C99 (`N in {4..7}`):** `max |Z_iso - Z_direct| = 9.313e-10`
- **Scoreboard:** `2` SUPPORTED / `5` DEFEATED (defeats preserved verbatim per Rule 2)

## Pre-Registered Verdicts

| ID | Verdict | Claim |
|---|---|---|
| `P_LOR_1` | **DEFEATED** | The C99 128-bit bitmask + double complex kernel compiles with zero warnings under -Wall -Wextra -Werror, recovers exact OEIS A000112 unlabeled counts (16, 63, 318, 2045, 16999) and exact OEIS A001035 labeled poset counts (219, 4231, 130023, 6129859, 431723379) across N in {4, 5, 6, 7, 8}, matches pure-Python brute-force complex partition functions on N in {4, 5} to < 1e-13, and matches direct labeled C99 enumeration on N in {4, 5, 6, 7} to < 1e-12. |
| `P_LOR_2A` | **DEFEATED** | At strong coupling (1/hbar = beta = 2.0) across N in {6, 7, 8} under both 2D_bare and 4D_bare BDG, Euclidean exp(-beta * S_BD) assigns strictly higher normalized weight to height <= 3 KR-like posets (P_Euc(h <= 3)) than the Lorentzian complex-phase KR magnitude share |Z_KR| / (|Z_KR| + |Z_nonKR|). |
| `P_LOR_2B` | **SUPPORTED** | Pure Lorentzian complex-phase interference exp(i * S_BD / hbar) alone suppresses height in {2,3} KR posets strongly enough to invert combinatorial dominance in favor of manifold-like (height >= 4, height < N, 1.4 <= d_MM <= 4.6) posets across all N in {6, 7, 8} (|Z_manifold| > |Z_KR_h23|) for at least one (variant, 1/hbar) pair in the grid. |
| `P_LOR_3A` | **DEFEATED** | Across N in {8, 12, 16, 24, 32} at 1/hbar in {0.2, 0.5} for both 2D_bare and 4D_bare, unconstrained posets exhibit strictly larger action variance Var(S_BD) than Omega_2D, and strictly smaller or equal average phase |<exp(i * S_BD / hbar)>_pq| (stronger sign cancellation). |
| `P_LOR_3B` | **DEFEATED** | In the sign-problem exponential wall fit over N in {8, 12, 16, 24, 32}, unconstrained KR entropy produces a super-linear/quadratic sign-problem wall exponent: Var(S_BD) ~ N^alpha with alpha_unconstrained >= 1.50 (strictly exceeding alpha_omega2d) and resolved -ln|<exp(i * S_BD / hbar)>_pq| ~ N^gamma with gamma_unconstrained >= 1.20 > gamma_omega2d for 4D_bare (at 1/hbar = 0.05 or 0.1 where signal remains resolved above 3*sigma_MC). |
| `P_LOR_4A` | **SUPPORTED** | Across exact N in {6, 7, 8} (unconstrained) and sampled N in {12, 16, 24} (both unconstrained and Omega_2D) at 1/hbar = 1.0, epsilon-smearing (eps in {0.1, 0.25, 0.5}) increases the phase-quenched effective sample fraction |<exp(i * S_BD^(eps) / hbar)>_pq|^2 relative to bare BDG in both 2D and 4D while preserving exact S -> -S sign-reversal symmetry. |
| `P_LOR_4B` | **DEFEATED** | Discrete steepest-descent phase damping w_SD(C) = exp(-alpha * <|Delta S|^2>_Hasse / hbar^2) * exp(i * S_BD(C) / hbar) (alpha = 0.25, 1/hbar = 1.0) preserves exact S -> -S symmetry (no Euclidean sign flip) AND strictly suppresses KR (2 <= height <= 3) relative to height >= 3 diamond-like posets (increasing |Z_diamond| / |Z_KR_h23| over undamped alpha = 0.0) across exact N in {6, 7, 8} and sampled N in {12, 16, 24} for 4D_bare and 4D_eps_0.25. |

## Experiment (a): Exact Exhaustive Complex-Phase Partition Function (`N in {4..8}`)

| N | Unlabeled Classes | Total Labeled Posets | KR (`h<=3`) | KR (`h in {2,3}`) | Manifold-like (`h>=4`) | Diamond (`h>=3`) |
|---|---|---|---|---|---|---|
| 4 | 16 | 219 | 195 | 194 | 0 | 72 |
| 5 | 63 | 4231 | 3151 | 3150 | 360 | 2580 |
| 6 | 318 | 130023 | 77343 | 77342 | 39240 | 104850 |
| 7 | 2045 | 6129859 | 2811019 | 2811018 | 3038700 | 5621826 |
| 8 | 16999 | 431723379 | 148545435 | 148545434 | 270145344 | 412404972 |

### Lorentzian vs Euclidean KR Dominance (`N in {6, 7, 8}`, `1/hbar = beta in {0.5, 1.0, 2.0, pi/2}`)

| N | Variant | 1/hbar | |Z_Lor|/|P_N| | Lor KR share (`h<=3`) | Euc KR prob (`h<=3`) | |Z_man|/|Z_KR23| |
|---|---|---|---|---|---|---|
| 6 | `2D_bare` | 0.5000 | 1.2693e-01 | 0.1446 | 0.6756 | 4.9534 |
| 6 | `2D_bare` | 1.0000 | 7.5904e-04 | 0.5109 | 0.3999 | 3.1177 |
| 6 | `2D_bare` | 2.0000 | 7.7237e-03 | 0.0743 | 0.3390 | 55.3856 |
| 6 | `2D_bare` | 1.5708 | 7.2456e-02 | 0.8829 | 0.3480 | 0.3646 |
| 6 | `2D_eps_0.25` | 0.5000 | 9.9248e-01 | 0.5936 | 0.5899 | 0.5098 |
| 6 | `2D_eps_0.25` | 1.0000 | 9.7033e-01 | 0.5900 | 0.5872 | 0.5173 |
| 6 | `2D_eps_0.25` | 2.0000 | 8.8729e-01 | 0.5754 | 0.5879 | 0.5480 |
| 6 | `2D_eps_0.25` | 1.5708 | 9.2863e-01 | 0.5828 | 0.5867 | 0.5321 |
| 6 | `4D_bare` | 0.5000 | 3.0808e-02 | 0.5455 | 0.3334 | 0.8504 |
| 6 | `4D_bare` | 1.0000 | 8.8818e-02 | 0.5118 | 0.3333 | 0.7108 |
| 6 | `4D_bare` | 2.0000 | 6.3178e-02 | 0.4719 | 0.3333 | 0.7491 |
| 6 | `4D_bare` | 1.5708 | 5.1915e-02 | 0.4080 | 0.3333 | 1.6022 |
| 6 | `4D_eps_0.25` | 0.5000 | 9.8098e-01 | 0.5967 | 0.6636 | 0.5069 |
| 6 | `4D_eps_0.25` | 1.0000 | 9.2650e-01 | 0.6022 | 0.7237 | 0.5055 |
| 6 | `4D_eps_0.25` | 2.0000 | 7.4369e-01 | 0.6232 | 0.8185 | 0.4996 |
| 6 | `4D_eps_0.25` | 1.5708 | 8.3045e-01 | 0.6127 | 0.7818 | 0.5027 |
| 7 | `2D_bare` | 0.5000 | 5.6835e-02 | 0.0179 | 0.4943 | 52.7674 |
| 7 | `2D_bare` | 1.0000 | 1.5925e-02 | 0.0719 | 0.2483 | 17.8108 |
| 7 | `2D_bare` | 2.0000 | 1.5536e-02 | 0.0702 | 0.2440 | 9.5621 |
| 7 | `2D_bare` | 1.5708 | 3.8527e-02 | 0.7581 | 0.2385 | 0.3073 |
| 7 | `2D_eps_0.25` | 0.5000 | 9.9034e-01 | 0.4573 | 0.4581 | 1.0866 |
| 7 | `2D_eps_0.25` | 1.0000 | 9.6195e-01 | 0.4535 | 0.4600 | 1.1034 |
| 7 | `2D_eps_0.25` | 2.0000 | 8.5698e-01 | 0.4385 | 0.4702 | 1.1732 |
| 7 | `2D_eps_0.25` | 1.5708 | 9.0895e-01 | 0.4461 | 0.4649 | 1.1371 |
| 7 | `4D_bare` | 0.5000 | 1.6562e-02 | 0.4511 | 0.2499 | 1.2465 |
| 7 | `4D_bare` | 1.0000 | 3.4619e-02 | 0.5490 | 0.2500 | 0.3438 |
| 7 | `4D_bare` | 2.0000 | 1.3197e-02 | 0.2980 | 0.2500 | 2.2578 |
| 7 | `4D_bare` | 1.5708 | 3.2478e-02 | 0.1974 | 0.2500 | 4.4613 |
| 7 | `4D_eps_0.25` | 0.5000 | 9.7112e-01 | 0.4618 | 0.5420 | 1.0731 |
| 7 | `4D_eps_0.25` | 1.0000 | 8.9014e-01 | 0.4714 | 0.6184 | 1.0499 |
| 7 | `4D_eps_0.25` | 2.0000 | 6.3818e-01 | 0.5074 | 0.7451 | 0.9616 |
| 7 | `4D_eps_0.25` | 1.5708 | 7.5383e-01 | 0.4896 | 0.6952 | 1.0057 |
| 8 | `2D_bare` | 0.5000 | 1.7615e-02 | 0.0422 | 0.3383 | 20.7843 |
| 8 | `2D_bare` | 1.0000 | 8.8228e-03 | 0.1245 | 0.1984 | 4.6391 |
| 8 | `2D_bare` | 2.0000 | 7.4619e-03 | 0.0235 | 0.5895 | 35.8932 |
| 8 | `2D_bare` | 1.5708 | 9.4782e-03 | 0.8369 | 0.3788 | 0.1952 |
| 8 | `2D_eps_0.25` | 0.5000 | 9.8760e-01 | 0.3429 | 0.3480 | 1.8285 |
| 8 | `2D_eps_0.25` | 1.0000 | 9.5138e-01 | 0.3394 | 0.3541 | 1.8584 |
| 8 | `2D_eps_0.25` | 2.0000 | 8.1998e-01 | 0.3257 | 0.3727 | 1.9825 |
| 8 | `2D_eps_0.25` | 1.5708 | 8.8452e-01 | 0.3327 | 0.3637 | 1.9182 |
| 8 | `4D_bare` | 0.5000 | 6.0887e-03 | 0.4327 | 0.9876 | 1.1263 |
| 8 | `4D_bare` | 1.0000 | 5.7753e-03 | 0.2484 | 1.0000 | 3.3791 |
| 8 | `4D_bare` | 2.0000 | 3.7552e-03 | 0.3016 | 1.0000 | 3.8908 |
| 8 | `4D_bare` | 1.5708 | 9.3668e-03 | 0.1587 | 1.0000 | 6.3147 |
| 8 | `4D_eps_0.25` | 0.5000 | 9.6059e-01 | 0.3484 | 0.4334 | 1.7934 |
| 8 | `4D_eps_0.25` | 1.0000 | 8.5228e-01 | 0.3612 | 0.5201 | 1.7199 |
| 8 | `4D_eps_0.25` | 2.0000 | 5.3815e-01 | 0.4100 | 0.6730 | 1.4597 |
| 8 | `4D_eps_0.25` | 1.5708 | 6.7777e-01 | 0.3856 | 0.6115 | 1.5860 |

## Experiment (b): Sign-Problem Exponential Wall Scaling (`Omega_2D` vs Unconstrained `P_N`)

| N | Ensemble | Variant | Var(S) | |<e^{iS/hbar}>| (k=0.1) | |<e^{iS/hbar}>| (k=0.2) | |<e^{iS/hbar}>| (k=0.5) | KR frac |
|---|---|---|---|---|---|---|---|
| 8 | `omega_2d` | `2D_bare` | 64.55 | 7.3286e-01 | 3.4147e-01 | 1.4935e-02 | 0.392 |
| 8 | `omega_2d` | `2D_eps_0.25` | 0.17 | 9.9915e-01 | 9.9661e-01 | 9.7906e-01 | 0.392 |
| 8 | `omega_2d` | `4D_bare` | 545.57 | 1.6690e-01 | 7.7985e-03* | 1.2670e-03* | 0.392 |
| 8 | `omega_2d` | `4D_eps_0.25` | 0.35 | 9.9825e-01 | 9.9303e-01 | 9.5734e-01 | 0.392 |
| 8 | `unconstrained` | `2D_bare` | 51.45 | 7.7683e-01 | 3.9052e-01 | 1.5009e-02 | 0.344 |
| 8 | `unconstrained` | `2D_eps_0.25` | 0.10 | 9.9950e-01 | 9.9801e-01 | 9.8760e-01 | 0.344 |
| 8 | `unconstrained` | `4D_bare` | 456.68 | 1.7461e-01 | 9.0181e-03* | 5.7481e-03* | 0.344 |
| 8 | `unconstrained` | `4D_eps_0.25` | 0.32 | 9.9842e-01 | 9.9369e-01 | 9.6128e-01 | 0.344 |
| 12 | `omega_2d` | `2D_bare` | 159.17 | 4.8652e-01 | 1.0329e-01 | 4.7135e-03* | 0.051 |
| 12 | `omega_2d` | `2D_eps_0.25` | 0.37 | 9.9817e-01 | 9.9270e-01 | 9.5532e-01 | 0.051 |
| 12 | `omega_2d` | `4D_bare` | 1568.59 | 1.0984e-02 | 5.0223e-03* | 3.2671e-03* | 0.051 |
| 12 | `omega_2d` | `4D_eps_0.25` | 0.95 | 9.9528e-01 | 9.8124e-01 | 8.8833e-01 | 0.051 |
| 12 | `unconstrained` | `2D_bare` | 129.68 | 5.3147e-01 | 9.7878e-02 | 4.0102e-03* | 0.092 |
| 12 | `unconstrained` | `2D_eps_0.25` | 0.24 | 9.9880e-01 | 9.9522e-01 | 9.7054e-01 | 0.092 |
| 12 | `unconstrained` | `4D_bare` | 1223.73 | 1.0761e-02* | 1.9869e-03* | 7.2222e-04* | 0.092 |
| 12 | `unconstrained` | `4D_eps_0.25` | 0.72 | 9.9642e-01 | 9.8577e-01 | 9.1422e-01 | 0.092 |
| 16 | `omega_2d` | `2D_bare` | 279.75 | 2.9817e-01 | 2.7372e-02 | 4.8865e-03* | 0.003 |
| 16 | `omega_2d` | `2D_eps_0.25` | 0.74 | 9.9630e-01 | 9.8529e-01 | 9.1191e-01 | 0.003 |
| 16 | `omega_2d` | `4D_bare` | 2980.29 | 4.0454e-03* | 2.6443e-03* | 1.7315e-03* | 0.003 |
| 16 | `omega_2d` | `4D_eps_0.25` | 1.54 | 9.9234e-01 | 9.6973e-01 | 8.2585e-01 | 0.003 |
| 16 | `unconstrained` | `2D_bare` | 250.67 | 2.9578e-01 | 1.4114e-02 | 4.3359e-03* | 0.022 |
| 16 | `unconstrained` | `2D_eps_0.25` | 0.45 | 9.9774e-01 | 9.9100e-01 | 9.4515e-01 | 0.022 |
| 16 | `unconstrained` | `4D_bare` | 2343.57 | 3.1447e-03* | 3.2562e-03* | 8.6344e-04* | 0.022 |
| 16 | `unconstrained` | `4D_eps_0.25` | 1.17 | 9.9416e-01 | 9.7684e-01 | 8.6375e-01 | 0.022 |
| 24 | `omega_2d` | `2D_bare` | 589.10 | 8.7292e-02 | 3.6777e-03* | 5.0431e-04* | 0.000 |
| 24 | `omega_2d` | `2D_eps_0.25` | 1.99 | 9.9009e-01 | 9.6099e-01 | 7.8179e-01 | 0.000 |
| 24 | `omega_2d` | `4D_bare` | 6750.04 | 4.1763e-03* | 1.5697e-03* | 3.7564e-03* | 0.000 |
| 24 | `omega_2d` | `4D_eps_0.25` | 2.78 | 9.8623e-01 | 9.4616e-01 | 7.1162e-01 | 0.000 |
| 24 | `unconstrained` | `2D_bare` | 668.27 | 4.5180e-02 | 1.6186e-03* | 5.1685e-03* | 0.002 |
| 24 | `unconstrained` | `2D_eps_0.25` | 1.14 | 9.9431e-01 | 9.7746e-01 | 8.6754e-01 | 0.002 |
| 24 | `unconstrained` | `4D_bare` | 5412.53 | 5.5807e-03* | 2.7856e-03* | 2.1595e-03* | 0.002 |
| 24 | `unconstrained` | `4D_eps_0.25` | 2.69 | 9.8664e-01 | 9.4772e-01 | 7.1769e-01 | 0.002 |
| 32 | `omega_2d` | `2D_bare` | 962.47 | 1.9561e-02 | 2.9886e-03* | 3.9531e-03* | 0.000 |
| 32 | `omega_2d` | `2D_eps_0.25` | 3.74 | 9.8148e-01 | 9.2808e-01 | 6.3055e-01 | 0.000 |
| 32 | `omega_2d` | `4D_bare` | 11535.65 | 2.3757e-03* | 4.1447e-03* | 1.1084e-03* | 0.000 |
| 32 | `omega_2d` | `4D_eps_0.25` | 4.66 | 9.7703e-01 | 9.1157e-01 | 5.6901e-01 | 0.000 |
| 32 | `unconstrained` | `2D_bare` | 1655.69 | 2.9439e-03* | 1.5252e-03* | 1.2950e-03* | 0.002 |
| 32 | `unconstrained` | `2D_eps_0.25` | 2.91 | 9.8559e-01 | 9.4414e-01 | 7.0916e-01 | 0.002 |
| 32 | `unconstrained` | `4D_bare` | 9345.69 | 3.7925e-03* | 3.1247e-03* | 4.0785e-03* | 0.002 |
| 32 | `unconstrained` | `4D_eps_0.25` | 8.24 | 9.5981e-01 | 8.5073e-01 | 4.0479e-01 | 0.002 |

*Note: `*` indicates signal hit the `3 * sigma_MC` Rayleigh noise floor.*

### Power-Law Scaling Exponents (`Var(S) ~ N^alpha`, `-ln|<e^{iS/hbar}>| ~ N^gamma`)

| Ensemble | Variant | alpha (Var S) | gamma (k=0.05) | gamma (k=0.1) | gamma (k=0.2) |
|---|---|---|---|---|---|
| `omega_2d` | `2D_bare` | 1.940 | 1.898 | 1.819 | 1.750 |
| `omega_2d` | `2D_eps_0.25` | 2.271 | 2.271 | 2.271 | 2.270 |
| `omega_2d` | `4D_bare` | 2.186 | 2.298 | 2.279 | n/a |
| `omega_2d` | `4D_eps_0.25` | 1.808 | 1.808 | 1.808 | 1.805 |
| `unconstrained` | `2D_bare` | 2.471 | 2.407 | 2.282 | 2.183 |
| `unconstrained` | `2D_eps_0.25` | 2.391 | 2.390 | 2.389 | 2.383 |
| `unconstrained` | `4D_bare` | 2.174 | 2.357 | n/a | n/a |
| `unconstrained` | `4D_eps_0.25` | 2.253 | 2.252 | 2.250 | 2.241 |

## Experiment (c): Smearing Window & Discrete Steepest-Descent Phase Damping (`1/hbar = 1.0`)

| N | Variant | alpha | |Z_all| | |Z_diam>=3| / |Z_KR23| | <w>_diam>=3 | <w>_KR23 | <dS^2>_diam | <dS^2>_KR23 |
|---|---|---|---|---|---|---|---|---|
| 6 | `2D_bare` | 0 | 9.869e+01 | 2.1960 | 1.0000 | 1.0000 | 32.26 | 31.81 |
| 6 | `2D_bare` | 0.25 | 2.217e+02 | 1.6389 | 0.0159 | 0.0331 | 32.26 | 31.81 |
| 6 | `2D_eps_0.25` | 0 | 1.262e+05 | 1.3712 | 1.0000 | 1.0000 | 0.03 | 0.03 |
| 6 | `2D_eps_0.25` | 0.25 | 1.252e+05 | 1.3725 | 0.9933 | 0.9922 | 0.03 | 0.03 |
| 6 | `4D_bare` | 0 | 1.155e+04 | 1.9510 | 1.0000 | 1.0000 | 309.40 | 269.56 |
| 6 | `4D_bare` | 0.25 | 1.534e+02 | 0.0689 | 0.0001 | 0.0062 | 309.40 | 269.56 |
| 6 | `4D_eps_0.25` | 0 | 1.205e+05 | 1.3261 | 1.0000 | 1.0000 | 0.07 | 0.06 |
| 6 | `4D_eps_0.25` | 0.25 | 1.184e+05 | 1.3221 | 0.9833 | 0.9863 | 0.07 | 0.06 |
| 7 | `2D_bare` | 0 | 9.762e+04 | 17.0789 | 1.0000 | 1.0000 | 36.64 | 36.16 |
| 7 | `2D_bare` | 0.25 | 1.399e+03 | 3.4952 | 0.0095 | 0.0186 | 36.64 | 36.16 |
| 7 | `2D_eps_0.25` | 0 | 5.897e+06 | 2.0265 | 1.0000 | 1.0000 | 0.03 | 0.03 |
| 7 | `2D_eps_0.25` | 0.25 | 5.851e+06 | 2.0275 | 0.9926 | 0.9921 | 0.03 | 0.03 |
| 7 | `4D_bare` | 0 | 2.122e+05 | 1.2350 | 1.0000 | 1.0000 | 395.01 | 323.30 |
| 7 | `4D_bare` | 0.25 | 8.110e+02 | 0.2382 | 0.0001 | 0.0016 | 395.01 | 323.30 |
| 7 | `4D_eps_0.25` | 0 | 5.456e+06 | 1.8877 | 1.0000 | 1.0000 | 0.08 | 0.06 |
| 7 | `4D_eps_0.25` | 0.25 | 5.351e+06 | 1.8802 | 0.9803 | 0.9845 | 0.08 | 0.06 |
| 8 | `2D_bare` | 0 | 3.809e+06 | 4.3832 | 1.0000 | 1.0000 | 40.21 | 39.81 |
| 8 | `2D_bare` | 0.25 | 3.463e+04 | 7.1454 | 0.0056 | 0.0104 | 40.21 | 39.81 |
| 8 | `2D_eps_0.25` | 0 | 4.107e+08 | 2.8187 | 1.0000 | 1.0000 | 0.03 | 0.03 |
| 8 | `2D_eps_0.25` | 0.25 | 4.074e+08 | 2.8190 | 0.9920 | 0.9918 | 0.03 | 0.03 |
| 8 | `4D_bare` | 0 | 2.493e+06 | 2.0306 | 1.0000 | 1.0000 | 462.54 | 370.92 |
| 8 | `4D_bare` | 0.25 | 1.577e+04 | 0.2133 | 0.0000 | 0.0006 | 462.54 | 370.92 |
| 8 | `4D_eps_0.25` | 0 | 3.679e+08 | 2.5268 | 1.0000 | 1.0000 | 0.09 | 0.07 |
| 8 | `4D_eps_0.25` | 0.25 | 3.603e+08 | 2.5164 | 0.9785 | 0.9830 | 0.09 | 0.07 |

### Sampled Stratified Steepest-Descent Weights (`N in {12, 16, 24}`, `alpha = 0.25`)

| N | Variant | <dS^2> (`diamond_4d`) | <dS^2> (`diamond_2d`) | <dS^2> (`kr2`) | <dS^2> (`kr3`) | <w_SD> (`d4`) | <w_SD> (`kr2`) | <w_SD> (`kr3`) |
|---|---|---|---|---|---|---|---|---|
| 12 | `2D_bare` | 110.26 | 60.23 | 724.00 | 624.31 | 2.5185e-04 | 2.4700e-79 | 1.6468e-68 |
| 12 | `2D_eps_0.25` | 0.08 | 0.05 | 0.50 | 0.44 | 9.7904e-01 | 8.8207e-01 | 8.9600e-01 |
| 12 | `4D_bare` | 1077.21 | 785.21 | 2176.00 | 1874.85 | 3.4352e-08 | 5.5437e-237 | 2.7616e-204 |
| 12 | `4D_eps_0.25` | 0.25 | 0.13 | 1.92 | 1.64 | 9.3924e-01 | 6.1880e-01 | 6.6374e-01 |
| 16 | `2D_bare` | 144.14 | 76.10 | 1348.00 | 1177.33 | 1.0960e-06 | 4.3930e-147 | 1.4882e-128 |
| 16 | `2D_eps_0.25` | 0.13 | 0.08 | 1.02 | 0.89 | 9.6770e-01 | 7.7549e-01 | 8.0047e-01 |
| 16 | `4D_bare` | 1445.71 | 1077.00 | 3971.91 | 3467.67 | 1.0263e-21 | 0.0000e+00 | 0.0000e+00 |
| 16 | `4D_eps_0.25` | 0.35 | 0.16 | 3.60 | 3.16 | 9.1838e-01 | 4.0706e-01 | 4.5378e-01 |
| 24 | `2D_bare` | 162.52 | 80.67 | 3172.00 | 2801.71 | 6.2069e-09 | 0.0000e+00 | 6.4230e-305 |
| 24 | `2D_eps_0.25` | 0.19 | 0.10 | 2.61 | 2.31 | 9.5312e-01 | 5.2070e-01 | 5.6197e-01 |
| 24 | `4D_bare` | 1633.78 | 1273.65 | 9163.35 | 8092.43 | 1.5688e-58 | 0.0000e+00 | 0.0000e+00 |
| 24 | `4D_eps_0.25` | 0.43 | 0.17 | 8.51 | 7.67 | 8.9910e-01 | 1.1919e-01 | 1.4691e-01 |

## Key Scientific Findings & Wall B Mechanisms (All 5 Defeats Preserved Verbatim)

1. **Exact Enumeration & Machine-Epsilon Verification (`P_LOR_1` DEFEATED solely on unnormalized ULP scaling):** C99 reproduces all OEIS A000112 unlabeled counts (`16, 63, 318, 2045, 16999`) and OEIS A001035 labeled counts (`219, 4231, 130023, 6129859, 431723379`) across `N in {4..8}`. With Neumaier compensated summation, `max |Z_C - Z_Py| = 4.547e-13` at `N=5` (`1.07e-16` per poset, i.e., 0.5 ULP of `float64` at `|Z| ~ 4052`) and `max |Z_iso - Z_direct| = 9.313e-10` at `N=7` (`1.52e-16` per poset, 0.5 ULP at `|Z| ~ 6.13e6`). The frozen preregistered unnormalized thresholds (`< 1e-13` and `< 1e-12`) are below 1 ULP of `|P_5|` and `|P_7|`, so `P_LOR_1` is preserved as `DEFEATED` verbatim.
2. **Lorentzian Phase vs Euclidean KR Dominance (`P_LOR_2A` DEFEATED, `P_LOR_2B` SUPPORTED with finite-N caveat):** Unlike Euclidean `exp(-beta * S_BD)`, Lorentzian `|exp(i*S_BD/hbar)| = 1` prevents exponential KR2 blowup at `N=8` (`4D_bare` at `2.0`: `Euc KR = 1.0000` vs `Lor KR share = 0.3016`). However, at `N=6, 7` in `4D_bare`, the `-16*N_2` term pushes Euclidean weight out of `h<=3` into `h>=4` bottleneck posets (`Euc KR = 0.333, 0.250 < Lor KR share`), defeating `P_LOR_2A`. While `|Z_manifold| > |Z_KR_h23|` holds across `N in {6, 7, 8}` (`P_LOR_2B` SUPPORTED), note the crucial finite-N caveat: at `N=8`, `manifold_like` posets (`270.1M`) already outnumber `kr_h23` (`148.5M`) combinatorially (`1.82x`), before asymptotic KR dominance sets in around `N >= 48`.
3. **Super-Quadratic Sign-Problem Exponential Wall in BOTH `Omega_2D` and Unconstrained `P_N` (`P_LOR_3A`, `P_LOR_3B` DEFEATED):** Both ensembles suffer a severe quadratic/super-quadratic sign-problem wall (`alpha ~ 1.81 - 2.47`, `gamma ~ 1.75 - 2.41`), hitting the `3 * sigma_MC` noise floor (`~1e-3` at `100,000` samples) by `N=12..16` for `4D_bare` (`k >= 0.1`) and `N=24..32` for `2D_bare` (`k >= 0.2`). Surprisingly, for `4D_bare` at `N in {8..32}`, `Omega_2D` actually has slightly larger `Var(S)` (`11535.7` vs `9345.7` at `N=32`) than unconstrained `P_N` because `kr_fraction` (`h<=3`) in `P_N` is only `0.002` at `N=24, 32` (pre-KR crossover) whereas random `(pi_1, pi_2)` in `Omega_2D` spans chains (`N_2, N_3 ~ N^2`) to antichains (`N_2=0`). By contrast, `2D_bare` unconstrained `Var(S)` overtakes `Omega_2D` at `N=24, 32` (`alpha = 2.471` vs `1.940`).
4. **Smearing Window & Discrete Steepest-Descent Phase Damping (`P_LOR_4A` SUPPORTED, `P_LOR_4B` DEFEATED on `N<=8`):** Smeared `eps in {0.1, 0.25}` preserves exact `S -> -S` symmetry (`< 1e-13`) and increases `|<e^{iS/hbar}>_pq|^2` across all tested `N in {6..24}` (`P_LOR_4A` SUPPORTED). Discrete Hasse steepest-descent damping (`alpha=0.25`) also preserves `S -> -S` symmetry (`< 1e-13`) and strongly suppresses `KR2`/`KR3` relative to 2D/4D diamonds at `N in {12, 16, 24}` (e.g., `N=24` `4D_eps_0.25`: `<w_SD>(diamond_4d) = 0.899` vs `0.119` for `kr2`), because internal KR flips alter `O(N)` links at once (`<dS^2>_KR ~ N^2`). At `N in {6, 7, 8}`, however, `h>=3` posets have larger `<dS^2>` than `h=2` posets in `4D_bare`/`4D_eps_0.25`, defeating the `N<=8` part of `P_LOR_4B`.
