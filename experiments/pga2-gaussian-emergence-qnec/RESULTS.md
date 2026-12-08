# PGA2 Route 2B Results: Gaussian Free-Fermion Emergent Metricity & Mesoscopic QNEC Window

- **Pre-registration SHA-256:** `669b96e8be1e3c948b8bae51318bf325c36bb027532c101ab34df76b20e22cf4`
- **Boundary Marker:** `NEVER_CERTIFIED_BY_FINITE_LOGS = True`
- **Scoreboard:** `0` SUPPORTED / `4` DEFEATED (defeats preserved verbatim per Rule 2)

## Pre-Registered Verdicts

| ID | Area | Verdict | Claim |
|---|---|---|---|
| `P_QM_1A` | `metric_triangle_inequality` | **DEFEATED** | Across all N in {32, 64, 128, 256}, raw d_raw(i,j) = -ln(I(i:j)/I_max) still violates the triangle inequality (> 5%) on local 1D gapped and gapless chains (replicating PGA1's P_QM_1 obstruction at large N), whereas shortest-path geodesic completion d_geo (on capacity-normalized edges w_cap = -ln(I/(2*ln 2))) and CMI-screened path metric d_cmi achieve 0.0 triangle violation rate and strong 1D distance correlation (corr_geo > 0.70, corr_cmi > 0.75) on both local chains while nonlocal_scrambled collapses (|corr_geo| < 0.20). |
| `P_QM_1B` | `metric_triangle_inequality` | **DEFEATED** | At large chain sizes N in {128, 256}, gapped_1d geodesic metric d_geo exhibits strong linear Euclidean correlation with |i-j| (corr_geo > 0.90), whereas gapless_1d geodesic d_geo exhibits sublinear chord-like scaling (stronger correlation with ln(1+|i-j|) than with |i-j|), and CMI screening d_cmi strictly increases linear 1D correlation on gapless_1d relative to unscreened d_geo. |
| `P_QM_3A` | `mesoscopic_qnec_emergence` | **DEFEATED** | Increasing system size to N=256 and coarse-graining to mesoscopic step dx=4 (h = 1.0) rescues full-window QNEC convexity (min Delta_4^2 S_rel(t) >= -1e-4 across the entire quench window t in [h, 24.0-h] for |A|=4 under localized boundary phase-kick e^{i*pi*n_{x0}}). |
| `P_QM_3B` | `mesoscopic_qnec_emergence` | **DEFEATED** | In the causal post-dome window t in [3.0, 20.0] (|A|=4, N=256), UV lattice scale dx=1 (h=0.25) exhibits oscillatory QNEC concavity breakdown (min_d2 < -1e-4 and negative_fraction > 0.10), whereas coarse-graining to mesoscopic scale dx=8 (h=2.0) suppresses concavity magnitude by at least 10x (|min_d2(dx=8)| < 0.1 * |min_d2(dx=1)|) and opens a genuine mesoscopic QNEC convexity window (min_d2(N=256, dx=8) >= -1e-4), while small N=32 still fails at dx=8 due to finite-size recurrence (min_d2(N=32, dx=8) < -1e-4). |

## Test (a): Emergent Metric Triangle Inequality (`raw` vs. `d_geo` vs. `d_cmi`)

| N | Hamiltonian | Raw Viol | Geo Viol | CMI Viol | Corr(Geo, 1D) | Corr(Geo, ln 1D) | Corr(CMI, 1D) |
|---|---|---|---|---|---|---|---|
| 32 | `gapped_1d` | 0.1790 | 0.0000 | 0.0000 | 0.9949 | 0.9656 | 0.9999 |
| 32 | `gapless_1d` | 0.2226 | 0.0000 | 0.0000 | 0.7705 | 0.9115 | 0.7007 |
| 32 | `nonlocal_scrambled` | 0.4613 | 0.0000 | 0.0000 | -0.0161 | -0.0260 | -0.0294 |
| 64 | `gapped_1d` | 0.0636 | 0.0000 | 0.0000 | 0.9170 | 0.9743 | 0.7886 |
| 64 | `gapless_1d` | 0.1327 | 0.0000 | 0.0000 | 0.7601 | 0.9203 | 0.6983 |
| 64 | `nonlocal_scrambled` | 0.3401 | 0.0000 | 0.0000 | 0.0080 | 0.0054 | 0.0264 |
| 128 | `gapped_1d` | 0.0181 | 0.0000 | 0.0000 | 0.7319 | 0.9377 | 0.5366 |
| 128 | `gapless_1d` | 0.0839 | 0.0000 | 0.0000 | 0.7547 | 0.9288 | 0.7153 |
| 128 | `nonlocal_scrambled` | 0.4113 | 0.0000 | 0.0000 | -0.0056 | -0.0022 | -0.0108 |
| 256 | `gapped_1d` | 0.0048 | 0.0000 | 0.0000 | 0.5470 | 0.8540 | 0.3658 |
| 256 | `gapless_1d` | 0.0494 | 0.0000 | 0.0000 | 0.7514 | 0.9350 | 0.7108 |
| 256 | `nonlocal_scrambled` | 0.3672 | 0.0000 | 0.0000 | 0.0060 | 0.0039 | 0.0064 |

## Test (b): Mesoscopic QNEC Emergence (`|A| = 4`, `dt = 0.25`, `causal t in [3.0, 20.0]`)

| N | dx | h = dx*dt | Full min d2 | Full neg frac | Causal min d2 | Causal neg frac |
|---|---|---|---|---|---|---|
| 32 | 1 | 0.25 | -0.895682 | 0.3263 | -0.382892 | 0.3188 |
| 32 | 2 | 0.50 | -0.824609 | 0.3118 | -0.359213 | 0.3043 |
| 32 | 4 | 1.00 | -0.631102 | 0.2809 | -0.281479 | 0.2754 |
| 32 | 8 | 2.00 | -0.127512 | 0.3086 | -0.127512 | 0.3043 |
| 32 | 16 | 4.00 | -0.040249 | 0.2615 | -0.040249 | 0.2615 |
| 64 | 1 | 0.25 | -0.895725 | 0.1263 | 0.000142 | 0.0000 |
| 64 | 2 | 0.50 | -0.824591 | 0.0860 | 0.000242 | 0.0000 |
| 64 | 4 | 1.00 | -0.631298 | 0.0449 | 0.000475 | 0.0000 |
| 64 | 8 | 2.00 | -0.009142 | 0.0123 | 0.000386 | 0.0000 |
| 64 | 16 | 4.00 | 0.000480 | 0.0000 | 0.000480 | 0.0000 |
| 128 | 1 | 0.25 | -0.895725 | 0.0737 | 0.000158 | 0.0000 |
| 128 | 2 | 0.50 | -0.824591 | 0.0645 | 0.000249 | 0.0000 |
| 128 | 4 | 1.00 | -0.631298 | 0.0449 | 0.000444 | 0.0000 |
| 128 | 8 | 2.00 | -0.009142 | 0.0123 | 0.000441 | 0.0000 |
| 128 | 16 | 4.00 | 0.000462 | 0.0000 | 0.000462 | 0.0000 |
| 256 | 1 | 0.25 | -0.895725 | 0.0737 | 0.000158 | 0.0000 |
| 256 | 2 | 0.50 | -0.824591 | 0.0645 | 0.000249 | 0.0000 |
| 256 | 4 | 1.00 | -0.631298 | 0.0449 | 0.000444 | 0.0000 |
| 256 | 8 | 2.00 | -0.009142 | 0.0123 | 0.000441 | 0.0000 |
| 256 | 16 | 4.00 | 0.000462 | 0.0000 | 0.000462 | 0.0000 |

## Test (b) Subsystem-Size Cross-Check (`N = 256`, `|A| in {4, 8, 16}`, `causal t in [3.0, 20.0]`)

| |A| | dx | Causal min d2 | Causal neg frac | Full min d2 |
|---|---|---|---|---|
| 4 | 1 | 0.000158 | 0.0000 | -0.895725 |
| 4 | 2 | 0.000249 | 0.0000 | -0.824591 |
| 4 | 4 | 0.000444 | 0.0000 | -0.631298 |
| 4 | 8 | 0.000441 | 0.0000 | -0.009142 |
| 4 | 16 | 0.000462 | 0.0000 | 0.000462 |
| 8 | 1 | -0.858713 | 0.1014 | -0.881208 |
| 8 | 2 | -0.828005 | 0.1014 | -0.839726 |
| 8 | 4 | -0.726691 | 0.1014 | -0.726691 |
| 8 | 8 | -0.493115 | 0.1014 | -0.493115 |
| 8 | 16 | -0.146157 | 0.0923 | -0.146157 |
| 16 | 1 | -0.383859 | 0.3478 | -0.439206 |
| 16 | 2 | -0.368126 | 0.3478 | -0.406025 |
| 16 | 4 | -0.316838 | 0.3478 | -0.316838 |
| 16 | 8 | -0.219644 | 0.3478 | -0.219644 |
| 16 | 16 | -0.193158 | 0.3385 | -0.193158 |

## Key Physical Findings & Honest Defeat Diagnosis

1. **`P_QM_1A` (DEFEATED — MI Floor Geodesic Shortcut & Saturation):** Both `d_geo` and `d_cmi` eliminate triangle-inequality violations (`0.0000` across all `N` and Hamiltonians) while `nonlocal_scrambled` collapses to zero 1D correlation (`|corr| <= 0.0161`). However, in `gapped_1d` (`m=0.8`), exponential decay pushes `I(i:j)` below the `1e-12` clamp floor for `|i-j| > ~25`, making distant pairs saturate at `w_cap ~ 27.9`—so `raw_viol` drops (`0.1790 -> 0.0048`) and complete-graph `d_geo` shortcuts directly across the clamp ceiling, degrading `corr(Geo, 1D)` from `0.9949` (`N=32`) to `0.5470` (`N=256`).
2. **`P_QM_1B` (DEFEATED — Hyperbolic Chord Confirmed, Gapped Ceiling & CMI Weighting):** On `gapless_1d`, `d_geo` consistently follows sublinear chord scaling (`corr(Geo, ln 1D) = 0.9350 > corr(Geo, 1D) = 0.7514` at `N=256`), confirming emergent hyperbolic-like mutual-information chords. Yet the `1e-12` floor breaks `gapped_1d` linearity below `0.90` at `N=128, 256`, and multiplicative CMI penalties (`0.7108`) slightly trail `d_geo` (`0.7514`) around Friedel oscillations.
3. **`P_QM_3A` (DEFEATED at `dx=4`, Emerges at `dx=16`):** Coarse-graining to `dx=4` (`h=1.0`) is still smaller than the initial `t=0` quench dome (`min_d2 = -0.6313` at `N=256, |A|=4`). Pushing past the transit time `t_exit = |A|/v_F = 2.0` to `dx=16` (`h=4.0`) yields **100% full-window convexity** (`min_d2 = +0.000462`, `neg_frac = 0.0000`) for `N >= 64`, whereas `N=32` stays concave (`-0.040249`) due to finite-size recurrence.
4. **`P_QM_3B` (DEFEATED — Transit-Time & Thermal Damping Mismatch):** For `|A|=4`, `t_exit = 2.0 < 3.0`, so `t in [3.0, 20.0]` is already in the smooth post-exit decay tail (damped by `beta_th = 6.0`) and is already convex even at UV `dx=1` (`min_d2 = +0.000158`). Conversely, larger subsystems `|A|=8` (`t_exit=4.0`) and `|A|=16` (`t_exit=8.0`) still have interior wavepacket transit inside `[3.0, 20.0]`, preserving finite-interval concavity (`-0.8587` and `-0.3839`) across `dx <= 16`. Meanwhile `N=32` fails at `dx=8` (`-0.127512`), cleanly isolating the finite-`N` recurrence wall.
