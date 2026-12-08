# PGA3 Route 2B Results: Sparse Thresholded MI Geodesic Metric & True Null-Sheet QNEC

- **Pre-registration SHA-256:** `d85acda2631c79fbb342d6e62b9093b0ef5bc1c658936488f6c79d8686d4fd25`
- **Boundary Marker:** `NEVER_CERTIFIED_BY_FINITE_LOGS = True`
- **Scoreboard:** `3` SUPPORTED / `2` DEFEATED (defeats preserved verbatim per Rule 2)

## Pre-Registered Verdicts

| ID | Area | Verdict | Claim |
|---|---|---|---|
| `P_MG_1` | `sparse_mi_metric_geometry` | **SUPPORTED** | Thresholding the mutual-information graph at I_cut = 1e-6 (eliminating 1e-12 clamp-floor shortcuts) produces 0 disconnected pairs and 0.0 triangle-inequality violation rate across all N in {32, 64, 128, 256} and all three Hamiltonians (gapped_1d, gapless_1d, nonlocal_scrambled), restores linear Euclidean scaling on gapped_1d (corr_1d > 0.99 for all N, strictly beating the 1e-12 complete-graph baseline at N=256), and preserves locality collapse on nonlocal_scrambled (|corr_1d| < 0.10 for all N). |
| `P_MG_2` | `sparse_mi_ads2_chord_separation` | **SUPPORTED** | At I_cut = 1e-6 across all N in {32, 64, 128, 256}, gapped_1d is strictly more Euclidean-linear than logarithmic (corr_1d > corr_log1d), whereas gapless_1d exhibits sublinear AdS2/logarithmic chord scaling (corr_log1d > corr_1d, corr_chord > corr_1d, and corr_log1d > 0.90), and this gapped-linear vs gapless-logarithmic separation holds uniformly across I_cut in {1e-5, 1e-6, 1e-8}. |
| `P_NS_1` | `null_sheet_qnec_uv_vs_mesoscopic` | **DEFEATED** | On exact PBC free-fermion half-ring cuts A(x) = [x, x + N//2) for N in {64, 128, 256} (mu = 0.0) with a localized chiral right-moving wavepacket (sigma = 1.5, k0 = 0.58*pi), UV lattice scale h=1 violates QNEC (max(Delta_1^2 S(x) - 2*pi*<T_++(x)>) > 1e-4 and violation_fraction >= 0.15), whereas mesoscopic coarse-graining with the exact Fejer-smeared flux 2*pi*<T_++>_h(x) reduces violations monotonically and satisfies Delta_h^2 S(x) <= 2*pi*<T_++>_h(x) + 1e-5 everywhere at h in {4, 8} across all N in {64, 128, 256} and at the gapless mu = -0.35 N = 256 cross-check. |
| `P_NS_2` | `null_sheet_qnec_chirality_and_pointwise_controls` | **SUPPORTED** | On N = 256 (mu = 0.0), matching chirality is essential: testing Delta_h^2 S(x) against the opposite-chirality flux 2*pi*<T_-->_h(x) violates QNEC (max_residual > 1e-4) at h=1, 2, 4, and 8; moreover, comparing smeared Delta_h^2 S(x) against unsmeared pointwise 2*pi*<T_++(x)> still exhibits tail-shift violations (max_residual_pointwise > 1e-4) at h in {4, 8}, isolating why Fejer-matched smearing of T_++ is structurally required. |
| `P_NS_3` | `spacetime_null_ray_qnec` | **DEFEATED** | Evaluating the true spacetime null-ray second difference Delta_{h,null}^2 S(x, 0) = (S(x+h, -h/v_F) - 2*S(x, 0) + S(x-h, +h/v_F)) / (2h)^2 along the counter-propagating null ray v = x + v_F*t = const on N = 256 (mu = 0.0) satisfies Fejer-smeared QNEC (max_residual <= 1e-5) at both mesoscopic null scales h=4 (du=8) and h=8 (du=16). |

## Test (a): Sparse Thresholded MI Geodesic Metric (`I_cut = 1e-6` vs. `1e-12` Complete Baseline)

| N | Hamiltonian | Edges | Disc | Viol | Corr(Sparse, 1D) | Corr(Sparse, ln 1D) | Corr(Sparse, Chord) | Corr(Complete 1e-12, 1D) |
|---|---|---|---|---|---|---|---|---|
| 32 | `gapped_1d` | 312/496 | 0 | 0.0000 | 0.9978 | 0.9457 | 0.8934 | 0.9949 |
| 32 | `gapless_1d` | 489/496 | 0 | 0.0000 | 0.7705 | 0.9115 | 0.9375 | 0.7705 |
| 32 | `nonlocal_scrambled` | 493/496 | 0 | 0.0000 | -0.0161 | -0.0260 | -0.0270 | -0.0161 |
| 64 | `gapped_1d` | 696/2016 | 0 | 0.0000 | 0.9996 | 0.9192 | 0.8649 | 0.9170 |
| 64 | `gapless_1d` | 1986/2016 | 0 | 0.0000 | 0.7601 | 0.9203 | 0.9410 | 0.7601 |
| 64 | `nonlocal_scrambled` | 2005/2016 | 0 | 0.0000 | 0.0080 | 0.0054 | 0.0052 | 0.0080 |
| 128 | `gapped_1d` | 1464/8128 | 0 | 0.0000 | 0.9999 | 0.8996 | 0.8481 | 0.7319 |
| 128 | `gapless_1d` | 7732/8128 | 0 | 0.0000 | 0.7547 | 0.9288 | 0.9448 | 0.7547 |
| 128 | `nonlocal_scrambled` | 8059/8128 | 0 | 0.0000 | -0.0056 | -0.0022 | -0.0015 | -0.0056 |
| 256 | `gapped_1d` | 3000/32640 | 0 | 0.0000 | 1.0000 | 0.8837 | 0.8361 | 0.5470 |
| 256 | `gapless_1d` | 29559/32640 | 0 | 0.0000 | 0.7514 | 0.9350 | 0.9473 | 0.7514 |
| 256 | `nonlocal_scrambled` | 32214/32640 | 0 | 0.0000 | 0.0060 | 0.0039 | 0.0031 | 0.0060 |

## Test (a) Threshold Robustness (`I_cut in {1e-5, 1e-6, 1e-8}`, `N = 256`)

| I_cut | Hamiltonian | Edges | Disc | Viol | Corr(1D) | Corr(ln 1D) | Corr(Chord) |
|---|---|---|---|---|---|---|---|
| `1e-05` | `gapped_1d` | 2505 | 0 | 0.0000 | 1.0000 | 0.8837 | 0.8361 |
| `1e-05` | `gapless_1d` | 23629 | 0 | 0.0000 | 0.7516 | 0.9350 | 0.9472 |
| `1e-05` | `nonlocal_scrambled` | 31349 | 0 | 0.0000 | 0.0060 | 0.0039 | 0.0031 |
| `1e-06` | `gapped_1d` | 3000 | 0 | 0.0000 | 1.0000 | 0.8837 | 0.8361 |
| `1e-06` | `gapless_1d` | 29559 | 0 | 0.0000 | 0.7514 | 0.9350 | 0.9473 |
| `1e-06` | `nonlocal_scrambled` | 32214 | 0 | 0.0000 | 0.0060 | 0.0039 | 0.0031 |
| `1e-08` | `gapped_1d` | 4437 | 0 | 0.0000 | 1.0000 | 0.8836 | 0.8360 |
| `1e-08` | `gapless_1d` | 32325 | 0 | 0.0000 | 0.7514 | 0.9350 | 0.9473 |
| `1e-08` | `nonlocal_scrambled` | 32612 | 0 | 0.0000 | 0.0060 | 0.0039 | 0.0031 |

## Test (b): Spatial-Null-Sheet QNEC (`Delta_h^2 S(x) <= 2*pi*<T_++>_h(x)` across `h in {1, 2, 4, 8}`)

| Case | h | Fejer Viol | Fejer Max Resid | Pointwise Viol | Pointwise Max Resid | Wrong-Chirality `T_--` Viol | `T_--` Max Resid |
|---|---|---|---|---|---|---|---|
| N=64, mu=0.0 | 1 | 10/39 | +0.001395 | 10/39 | +0.001395 | 20/39 | +0.040966 |
| N=64, mu=0.0 | 2 | 14/37 | +0.000833 | 14/37 | +0.005385 | 22/37 | +0.026207 |
| N=64, mu=0.0 | 4 | 3/33 | +0.000043 | 13/33 | +0.014273 | 25/33 | +0.006811 |
| N=64, mu=0.0 | 8 | 0/25 | -0.000074 | 11/25 | +0.005583 | 9/25 | +0.002127 |
| N=128, mu=0.0 | 1 | 15/39 | +0.000973 | 15/39 | +0.000973 | 19/39 | +0.045321 |
| N=128, mu=0.0 | 2 | 12/37 | +0.000198 | 14/37 | +0.004037 | 19/37 | +0.022246 |
| N=128, mu=0.0 | 4 | 0/33 | -0.000024 | 13/33 | +0.015032 | 23/33 | +0.005510 |
| N=128, mu=0.0 | 8 | 0/25 | -0.000052 | 11/25 | +0.005191 | 9/25 | +0.001486 |
| N=256, mu=0.0 | 1 | 10/39 | +0.000902 | 10/39 | +0.000902 | 18/39 | +0.046784 |
| N=256, mu=0.0 | 2 | 7/37 | +0.000220 | 14/37 | +0.003127 | 23/37 | +0.020033 |
| N=256, mu=0.0 | 4 | 0/33 | -0.000017 | 13/33 | +0.015021 | 15/33 | +0.004656 |
| N=256, mu=0.0 | 8 | 0/25 | -0.000062 | 11/25 | +0.004955 | 6/25 | +0.001089 |
| N=256, mu=-0.35 | 1 | 15/39 | +0.001095 | 15/39 | +0.001095 | 17/39 | +0.071710 |
| N=256, mu=-0.35 | 2 | 10/37 | +0.000157 | 13/37 | +0.004841 | 12/37 | +0.031370 |
| N=256, mu=-0.35 | 4 | 0/33 | -0.000018 | 12/33 | +0.019470 | 4/33 | +0.007225 |
| N=256, mu=-0.35 | 8 | 0/25 | -0.000028 | 12/25 | +0.008143 | 4/25 | +0.001555 |

## Test (b) True Spacetime Null-Ray QNEC (`N = 256`, `mu = 0.0`, `v = x + v_F t = const`)

| h | du = 2h | Fejer Viol | Fejer Max Resid |
|---|---|---|---|
| 1 | 2 | 8/39 | +0.000210 |
| 2 | 4 | 4/37 | +0.000227 |
| 4 | 8 | 2/33 | +0.000113 |
| 8 | 16 | 0/25 | -0.032527 |

## Physical Diagnosis & Honest Boundary Notes

1. **Resolution of PF1 `P_QM_1A`/`P_QM_1B` (`I_cut = 1e-6`):** Dropping edges below `I_cut` eliminates the `1e-12` clamp-floor shortcut (`gapped_1d` at `N=256`: `corr_1d` jumps from `0.5470` to `1.0000` with `0.0000` triangle violations) while `gapless_1d` retains power-law chords (`corr_log1d = 0.9350 > corr_1d = 0.7514`) and `nonlocal_scrambled` stays collapsed (`|corr_1d| <= 0.0161`).
2. **Resolution of PF1 `P_QM_3A`/`P_QM_3B` (Bousso-Leichenauer-Wall QNEC):** Moving from a fixed subsystem time-quench to sliding half-ring spatial cuts `A(x) = [x, x + N//2)` against bond-aligned chiral flux `2*pi*<T_++(x)>` isolates the true UV-to-mesoscopic QNEC crossover: `2 k_F` lattice ringing violates QNEC at `h=1` across all sizes, while exact Fejer-matched coarse-graining restores QNEC (`0` violations) at `h in {4, 8}` for `N in {128, 256}` (both `mu = 0.0` and `mu = -0.35`). `P_NS_1` is honestly **DEFEATED** only by finite-size `N=64` (`W=32`, scan `halfwidth=20` brings the far cut `x+32` within 12 sites of `x0=16`), leaving `3/33` (`+0.000043`) at `h=4` before clearing `0/25` (`-0.000074`) at `h=8`.
3. **Structural Distinction (Fejer-Smeared vs. Pointwise vs. Spacetime Null Ray):** Comparing smeared `Delta_h^2 S(x)` against unsmeared pointwise `T_++(x)` leaves Gaussian-tail violations (`max > 1e-4`, `P_NS_2` **SUPPORTED**), proving the exact discrete Fejer kernel `K_h` is required, and wrong-chirality `T_--` fails across all `h`. Along the true spacetime null ray `v = x + v_F t = const` (`N=256`), `P_NS_3` is **DEFEATED** at `h=4` (`du=8`: `2/33`, `+0.000113`) due to nonlinear tight-binding dispersion `epsilon(k) = -2J cos k` deviating from linear `v_F (k - k_F)`, before clearing `0/25` (`-0.032527`) at `h=8` (`du=16`).
