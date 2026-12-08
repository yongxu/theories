# SW2 Track 4 Results: Low-Dimensional Quantum Gravity Calibration Lab

- **Pre-registration SHA-256:** `49b93bba94b06ffa902913fbe81bfb7131b796b148c36736cc81306bd937c2f4`
- **Boundary Marker:** `NEVER_CERTIFIED_BY_FINITE_LOGS = True`
- **Scoreboard:** `4` SUPPORTED / `3` DEFEATED (defeats preserved verbatim per Rule 2)
- **Runtime:** `3.734s` (pure Python stdlib, `-B -O -W error`)

## Pre-Registered Verdicts

| ID | Pillar | Verdict | Claim |
|---|---|---|---|
| `P_LD_1` | `cs_1body_and_btz_holonomy_calibration` | **SUPPORTED** | In 2+1D SU(2)/SL(2,R) Chern-Simons gravity, 1-particle conical defect spinor holonomies U_spin(M) = exp(-i*pi*(1 - 4*G*M)*(n . sigma)) match Tr(U_spin) = 2*cos(pi*(1 - 4*G*M)) within 1e-12 across 4*G*M in {0.0, 0.1, 0.25, 0.45, 0.75}; hyperbolic BTZ holonomies U_BTZ(r_+/l) match Tr(U_BTZ) = 2*cosh(2*pi*r_+/l) within 1e-12 across r_+/l in {0.0, 0.2, 0.5, 1.0}, and reconstructed horizon entropy S_BTZ = (l/(4*G))*arccosh(0.5*Tr(U_BTZ)) matches the finite-capacity 1/(4*G) area law 2*pi*r_+/(4*G) within 1e-12 across G in {0.05, 0.1, 0.25}. |
| `P_LD_2` | `cs_2body_nonadditivity_and_gott_threshold` | **DEFEATED** | Two boosted equal-mass particles (4*G*m_1 = 4*G*m_2 = 0.22) in Lorentzian SL(2,R) Chern-Simons gravity preserve Abelian mass additivity (|M_eff - (m_1 + m_2)| / (m_1 + m_2) <= 0.05) and remain in the elliptic particle sector (0.5*|Tr(U_tot)| < 1.0) across relative rapidities xi in {0.0, 0.5, 1.0, 1.5, 2.0, 2.5}. |
| `P_LD_3` | `gue_jt_sff_slope_dip_ramp_plateau` | **SUPPORTED** | Exact Hermitian Jacobi diagonalization of ensemble-averaged GUE matrices (D in {8, 16, 32} with N_ens = {40, 30, 20}) reproduces the non-perturbative slope -> dip -> ramp -> plateau spectral form factor g(t) = <|Z(it)|^2>/D^2: for every D, g(t) dips strictly below the plateau (g_dip < 0.75 / D), ramps upward to a late-time plateau (t in [3*D, 6*D]) within 25% of 1/D (0.75/D <= g_plateau <= 1.25/D), and exceeds the semiclassical disconnected Bessel decay |J_1(2t)/t|^2 by at least 10x at late times. |
| `P_LD_4` | `gue_haar_bipartite_page_curve` | **SUPPORTED** | Mid-spectrum eigenstates of GUE ensembles at D = 2^n (n in {4, 5}, D in {16, 32}) follow the unitary bipartite Page curve across subsystem cuts k in {0, ..., n}: ensemble-averaged S(k) matches Page's exact formula S_Page(2^k, 2^(n-k)) within 0.05 nats at every cut, obeys pure-state symmetry |S(k) - S(n-k)| <= 1e-10, returns to S(n) <= 1e-10, and displays a half-cut Page deficit ln(2^(n//2)) - S(n//2) >= 0.12 nats below naive maximal/Hawking growth. |
| `P_LD_5` | `xxz_mutual_info_chord_metric_critical_vs_gapped` | **SUPPORTED** | In the exact S_z = 0 sector ground state of the 1+1D PBC XXZ spin chain (L in {6, 8, 10}), the emergent mutual-information distance d_MI(i, j) = -ln(min(1, I(i:j)/(2*ln(2)))) correlates strongly with the CFT log-chord distance ln(1 + (L/pi)*sin(pi*|i-j|/L)) at L = 10 (corr_log_chord >= 0.85) across both the critical Luttinger-liquid regime (Delta in {0.0, 0.5, 1.0}) and the gapped Neel phase (Delta = 2.0). |
| `P_LD_6` | `xxz_spatial_qnec_uv_vs_mesoscopic_interacting` | **DEFEATED** | On a localized right-moving chiral wavepacket state of the interacting 1+1D PBC XXZ chain (L in {8, 10}, Delta in {0.0, 0.5, 1.0}) using the exact Bethe-ansatz spinon velocity v_s(Delta) = (pi/2)*sqrt(1 - Delta^2)/arccos(Delta) (v_s(1) = pi/2), coarse-graining the spatial second difference Delta_h^2 S(x) <= 2*pi*<T_++>_h(x) from UV h = 1 to mesoscopic h = 2 reduces the maximum QNEC residual and satisfies max_resid_fejer(h=2) <= 1e-4 at L = 10 across all critical Delta in {0.0, 0.5, 1.0}. |
| `P_LD_7` | `xxz_spacetime_null_ray_qnec_and_gapped_breakdown` | **DEFEATED** | Evaluating the true spacetime null-ray second difference Delta_null^2 S(x, 0) = (S(A(x+1), -1/v_s) - 2*S(A(x), 0) + S(A(x-1), +1/v_s)) / 4 along the counter-propagating null ray v = x + v_s(Delta)*t = const on L = 10 satisfies Fejer-smeared QNEC (max_null_resid_fejer <= 1e-4) across both critical interactions (Delta in {0.0, 0.5, 1.0}) and the gapped Neel phase (Delta = 2.0, using v_s = pi/2). |

## Experiment 1: 2+1D `SU(2)/SL(2,R)` Chern-Simons Holonomy & Gott Mass Shift

- 1-body spinor holonomy max trace error: `0.00e+00` (unitarity error `1.57e-16`)
- BTZ hyperbolic holonomy max trace error: `0.00e+00`, `1/(4G)` entropy reconstruction max error: `0.00e+00`
- Non-collinear `SU(2)` perpendicular 2-body mass: `4GM_eff = 0.297670` vs. additive `0.440000` (sub-additive)

| Rapidity `xi` | `||[U1, U2]||_F` | `0.5*Tr(U_tot)` | Regime | `4GM_eff` | Rel Shift |
|---|---|---|---|---|---|
| 0.0 | 0.0000 | 0.187381 | Elliptic | 0.440000 | 0.0000 |
| 0.5 | 0.5989 | 0.135526 | Elliptic | 0.456728 | 0.0380 |
| 1.0 | 1.3506 | -0.033277 | Elliptic | 0.510594 | 0.1604 |
| 1.5 | 2.4470 | -0.362115 | Elliptic | 0.617945 | 0.4044 |
| 2.0 | 4.1680 | -0.934925 | Elliptic | 0.884533 | 1.0103 |
| 2.5 | 6.9530 | -1.897916 | Hyperbolic (BTZ/Gott) | N/A (hyperbolic) | N/A (>threshold) |

## Experiment 2: 1+1D JT / GUE SFF & Bipartite Page Curve

| `D` | `N_ens` | `t_dip` | `g_dip` | `g_plateau` | `1/D` | `g_disc_late` | `Plateau/Disc` |
|---|---|---|---|---|---|---|---|
| 8 | 40 | 1.75 | 0.01764 | 0.12498 | 0.12500 | 4.17e-06 | 29989.2x |
| 16 | 30 | 2.00 | 0.00676 | 0.06483 | 0.06250 | 5.86e-07 | 110697.3x |
| 32 | 20 | 3.50 | 0.00244 | 0.03081 | 0.03125 | 6.63e-08 | 464916.7x |

### Bipartite Page Curve (`D = 16` and `D = 32`)

- `D = 16` (`n = 4` qubits, `120` eigenstates): `max_page_err = 0.0123`, `sym_err = 0.00e+00`, `half_cut_deficit = 0.4516`
- `D = 32` (`n = 5` qubits, `80` eigenstates): `max_page_err = 0.0128`, `sym_err = 1.11e-16`, `half_cut_deficit = 0.2431`

## Experiment 3: Interacting 1+1D XXZ Spin-Chain MI Metric & QNEC

| `L` | `Delta` | `E_0` | Lanczos Res | `Corr(MI, 1D)` | `Corr(MI, log-Chord)` |
|---|---|---|---|---|---|
| 6 | 0.0 | -2.000000 | 6.12e-14 | 0.9273 | 0.9972 |
| 6 | 0.5 | -2.368034 | 4.12e-14 | 0.9336 | 0.9983 |
| 6 | 1.0 | -2.802776 | 5.60e-16 | 0.9378 | 0.9989 |
| 6 | 2.0 | -3.855773 | 7.98e-15 | 0.9253 | 0.9968 |
| 8 | 0.0 | -2.613126 | 9.58e-14 | 0.9282 | 0.9965 |
| 8 | 0.5 | -3.086994 | 1.72e-13 | 0.9292 | 0.9971 |
| 8 | 1.0 | -3.651093 | 1.81e-13 | 0.9339 | 0.9982 |
| 8 | 2.0 | -5.039429 | 1.23e-13 | 0.9080 | 0.9908 |
| 10 | 0.0 | -3.236068 | 4.07e-14 | 0.9203 | 0.9958 |
| 10 | 0.5 | -3.819033 | 9.31e-14 | 0.9200 | 0.9959 |
| 10 | 1.0 | -4.515446 | 6.39e-14 | 0.9276 | 0.9976 |
| 10 | 2.0 | -6.244584 | 1.37e-13 | 0.8819 | 0.9825 |

### XXZ Spatial (`h in {1, 2}`) & Spacetime Null-Ray QNEC (`L = 10`)

| `Delta` | `v_s` | `sum(j_E)` | `Max Resid (h=1)` | `Max Resid (h=2)` | `Max Wrong-Chir (h=2)` | `Max Null-Ray Resid` |
|---|---|---|---|---|---|---|
| 0.0 | 1.0000 | 0.0769 | +0.061238 | -0.003799 | +0.007389 | +0.003915 |
| 0.5 | 1.2990 | 0.0794 | +0.060871 | -0.000457 | +0.004899 | +0.009551 |
| 1.0 | 1.5708 | 0.0842 | +0.058879 | +0.000706 | +0.003415 | +0.011227 |
| 2.0 | 1.5708 | 0.0954 | +0.049124 | -0.003723 | -0.002411 | -0.000437 |

## Physical Diagnosis & Honest Boundary Notes

1. **2+1D CS/BTZ Calibration & Non-Abelian Gott Threshold (`P_LD_1` SUPPORTED, `P_LD_2` DEFEATED):** 1-body spinor holonomy traces match `2*cos(pi*(1 - 4GM))` to machine precision (`0.00e+00`), BTZ hyperbolic holonomies match `2*cosh(2*pi*r_+/l)` and recover `S_BTZ = 2*pi*r_+/(4G)` (`0.00e+00`). In contrast, boosted 2-particle `SL(2,R)` holonomies do not commute (`||[U1, U2]||_F` grows to `6.953`), driving super-additive mass shifts up to `+101.0%` at `xi = 2.0` and crossing into the hyperbolic BTZ/Gott sector (`0.5*Tr = -1.898 < -1`) at `xi = 2.5`, cleanly defeating naive Abelian additivity.
2. **1+1D JT/GUE Non-Perturbative SFF & Page Curve (`P_LD_3` SUPPORTED, `P_LD_4` SUPPORTED):** Across `D in {8, 16, 32}`, GUE ensemble SFF exhibits a sub-plateau dip (`g_dip < 0.75/D`), linear ramp, and late-time plateau converging to `1/D` within `4%` — exceeding the semiclassical disconnected Bessel decay `(J_1(2t)/t)^2` by `3.0e4x` to `4.6e5x`. Mid-spectrum eigenstates at `D in {16, 32}` match Page's exact bipartite formula within `0.013` nats, obey Schmidt pure-state symmetry `|S(A) - S(B)| <= 1.11e-16`, and bend back to `0.0` at `k = n`.
3. **Interacting 1+1D XXZ MI Metric & QNEC (`P_LD_5` SUPPORTED, `P_LD_6` DEFEATED, `P_LD_7` DEFEATED):** Exact `S_z = 0` Lanczos ground states (`residual <= 1.81e-13`) yield emergent MI log-chord correlations `>= 0.9825` across all `Delta in {0.0, 0.5, 1.0, 2.0}` at `L = 10` (`P_LD_5` SUPPORTED). For spatial QNEC on a localized chiral `S_r^z` wavepacket (`L = 10`), Fejer coarse-graining `h=1 -> h=2` clears violations at `Delta = 0.0` (`-0.0038`) and `Delta = 0.5` (`-0.00046`), but Heisenberg XXX `Delta = 1.0` retains a small finite-size/logarithmic residual `+0.000706 > 1e-4` (`P_LD_6` DEFEATED). Along the true spacetime null ray `v = x + v_s(Delta)*t = const` at lattice step `h = 1`, nonlinear lattice spinon dispersion (`v_g(q) != v_s`) produces residuals `+0.0039` to `+0.0112 > 1e-4` in the critical regime (`P_LD_7` DEFEATED).

## Reproduction (`-B -O -W error`)

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/sw2-lowdim-qg-calibration-lab -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/sw2-lowdim-qg-calibration-lab/lowdim_qg_calibration_lab.py --write
```
