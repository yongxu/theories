# PGA4 Track 3 Results: Exact CODATA SI-Unit Quantum Gravity & QRF Predictions

- **Pre-registration SHA-256:** `dfdcd77204a8b5592182f92f963782a0874841bbb327488bc1e7f69fe3002d85`
- **Boundary Marker:** `NEVER_CERTIFIED_BY_FINITE_LOGS = True`
- **Scoreboard:** `5` SUPPORTED / `4` DEFEATED (defeats preserved verbatim per Rule 2)
- **Derived Planck Units:** `l_P = 1.616255e-35 m`, `t_P = 5.391246e-44 s`, `m_P = 2.176434e-08 kg`, `E_P = 1.220890e+19 GeV`

## Pre-Registered Verdicts

| ID | Regime | Verdict | Claim |
|---|---|---|---|
| `P_SI_1A` | `bmv_2mass_3mass_compactness` | **SUPPORTED** | In the BMV micro-diamond interferometer (m = 1e-14 kg, d = 200 um, tau = 2 s), the 2-mass and 3-mass Newtonian entanglement phases reach O(1) rad (Delta_phi_N > 0.1 rad), while the O(G^2) non-Abelian QRF commutator phase satisfies the exact compactness scaling Delta_phi_NA / Delta_phi_N == G*m/(c^2*d) within 1e-12 relative error and suffers a ~1e-37 compactness suppression (1e-38 <= Phi_comp <= 1e-36). |
| `P_SI_1B` | `bmv_2mass_3mass_compactness` | **DEFEATED** | A 3-mass BMV tabletop micro-diamond interferometer (m = 1e-14 kg, d = 200 um, tau = 2 s) directly resolves the O(G^2) non-Abelian QRF commutator phase above standard tabletop phase noise (Delta_phi_NA >= 1e-6 rad). |
| `P_SI_2A` | `atom_interferometer_magis_aion_miga` | **SUPPORTED** | In L = 100 m atom interferometers (MAGIS-100 / AION-100 / MIGA, Sr 698 nm, T = 1.4 s), the GR/QRF clock-redshift differential phase across Delta_z = 100 m exceeds 10.0 rad (and the 1 cm wavepacket-clock QRF phase exceeds 1e-3 rad), clearing the 1e-5 rad shot-noise floor, while 4D Poisson causal-set discreteness strain N_4^(-1/2) and linear Planck strain ell_P/L remain < 1e-35. |
| `P_SI_2B` | `atom_interferometer_magis_aion_miga` | **DEFEATED** | A L = 100 m MAGIS-100 / AION-100 / MIGA atom interferometer directly detects 4D causal-set Poisson spacetime discreteness strain above its 1e-19 strain design floor (poisson_strain_n4_inv_sqrt >= 1e-20). |
| `P_SI_3A` | `bbh_ringdown_horizon_echoes` | **SUPPORTED** | At compact-binary black-hole horizons (compactness GM/(c^2 r_s) == 0.5 for M in [30, 1e6] M_sun), horizon compactness lifts BMV's suppression by > 1e37x; finite-capacity area-quantization echo delays Delta_t_echo = (4*G*M/c^3)*ln(r_s/ell_P) lie in [0.04 s, 0.2 s] for 30-65 M_sun (LVK O4/O5 band) and [1e3 s, 3e3 s] for 1e6 M_sun (LISA mHz band), separate cleanly from primary ringdown (Delta_t_echo / tau_QNM > 25), and 1/ln(r_s/ell_P) exceeds LISA's 1e-3 fractional SNR precision. |
| `P_SI_3B` | `bbh_ringdown_horizon_echoes` | **DEFEATED** | Purely local UV Planck-curvature corrections scaling as (ell_P / r_s)^2 produce an observable QNM frequency shift (>= 1e-4) in LVK O5 (30 M_sun) or LISA (1e6 M_sun). |
| `P_SI_4A` | `grb_vacuum_dispersion_cs_vs_liv` | **SUPPORTED** | Poisson causal-set Lorentz invariance predicts exact zero vacuum dispersion (Delta_t_CS == 0.0 s) across Fermi-LAT GRB 090510 (z = 0.903, E = 31 GeV, dt_obs < 0.859 s) and LHAASO GRB 221009A (z = 0.151, E = 18 TeV, dt_obs < 10.0 s), remaining consistent with both bounds while naive regular-lattice linear LIV is excluded by > 10x Planck scale on GRB 221009A. |
| `P_SI_4B` | `grb_vacuum_dispersion_cs_vs_liv` | **DEFEATED** | A naive regular-lattice Lorentz-violating model with c_1 = 1 linear O(E/E_P) vacuum dispersion survives both Fermi-LAT GRB 090510 and LHAASO GRB 221009A arrival-time bounds (dt_LIV1 <= dt_obs_bound). |
| `P_SI_5` | `analogue_quantum_simulators` | **SUPPORTED** | Across Trapped-Ion (J/2pi = 500 Hz, T2 = 50 ms), Superconducting-Qubit (J/2pi = 5 MHz, T2 = 100 us), and Cold-Atom (J/2pi = 250 Hz, T2 = 150 ms) hardware, exact SI mapping of 1+1D XXZ/Schwinger QNEC (h in {2, 4, 8}) yields tau_sim / T2 < 0.05 for all platforms, and 3-qubit non-Abelian QRF holonomy across g_eff in [0.05, 0.5] yields D_hol >= 0.05 exceeding circuit gate-noise floor (SNR >= 1.2 at g_eff = 0.05 and SNR >= 10 at g_eff = 0.5). |

## Regime (a): BMV 2-Mass & 3-Mass Micro-Diamond Interferometer

- Nominal (`m = 1.0e-14 kg`, `d = 200 um`, `tau = 2.0 s`):
  - 2-mass Newtonian phase: `Delta_phi_N = 0.632892 rad`
  - 3-mass collinear min/sum Newtonian phases: `0.316446` / `1.582230 rad` (equilateral sum `1.898676 rad`)
  - Compactness parameter: `Phi_comp = G*m/(c^2*d) = 3.713080e-38`
  - `O(G^2)` non-Abelian QRF commutator phase: `Delta_phi_NA = 2.349978e-38 rad`
  - Exact ratio error `|Delta_phi_NA/Delta_phi_N - Phi_comp|/Phi_comp = 0.000e+00`
  - Unobservability ceiling (**P_SI_1B DEFEATED**): `31.63` orders below `1e-6 rad` (`m >= 3.491e-04 kg` needed at `d=200 um`).

| Mass (kg) | Separation (um) | `Delta_phi_N` (rad) | Compactness `Gm/(c^2 d)` | `Delta_phi_NA` (rad) |
|---|---|---|---|---|
| `1.0e-15` | `50` | `2.5316e-02` | `1.4852e-38` | `3.7600e-40` |
| `1.0e-15` | `100` | `1.2658e-02` | `7.4262e-39` | `9.3999e-41` |
| `1.0e-15` | `200` | `6.3289e-03` | `3.7131e-39` | `2.3500e-41` |
| `1.0e-15` | `500` | `2.5316e-03` | `1.4852e-39` | `3.7600e-42` |
| `1.0e-14` | `50` | `2.5316e+00` | `1.4852e-37` | `3.7600e-37` |
| `1.0e-14` | `100` | `1.2658e+00` | `7.4262e-38` | `9.3999e-38` |
| `1.0e-14` | `200` | `6.3289e-01` | `3.7131e-38` | `2.3500e-38` |
| `1.0e-14` | `500` | `2.5316e-01` | `1.4852e-38` | `3.7600e-39` |
| `1.0e-13` | `50` | `2.5316e+02` | `1.4852e-36` | `3.7600e-34` |
| `1.0e-13` | `100` | `1.2658e+02` | `7.4262e-37` | `9.3999e-35` |
| `1.0e-13` | `200` | `6.3289e+01` | `3.7131e-37` | `2.3500e-35` |
| `1.0e-13` | `500` | `2.5316e+01` | `1.4852e-37` | `3.7600e-36` |

## Regime (b): Long-Baseline Atom Interferometers (MAGIS-100 / AION-100 / MIGA, `L = 100 m`)

- Earth surface `g = 9.82030 m/s^2`, Sr-87 `omega_0 = 2.698641e+15 rad/s`, `T = 1.4 s`:
  - GR/QRF clock-redshift differential phase across `Delta_z = 100 m`: `41.2816 rad`
  - Wavepacket-clock QRF phase across `dz = 1 cm`: `4.128161e-03 rad` (SNR `412.8` over `1e-5 rad` floor)
  - Earth tidal gravity-gradient phase across `L = 100 m`, `dz = 1 cm`: `1.295922e-07 rad`
  - 4D causal-set diamond `V_4 = 1.3090e+07 m^4`, `N_4 = 1.9182e+146` -> Poisson strain `N_4^(-1/2) = 7.2202e-74` (`54.1` orders below `1e-19` target; **P_SI_2B DEFEATED**)
  - Narrow-beam `N_4^(-1/2) = 1.2751e-73`, linear Planck strain `l_P/L = 1.6163e-37`

## Regime (c): Compact Binary BH Ringdown & Horizon Echoes (LVK O4/O5 & LISA)

- Horizon compactness `G*M/(c^2*r_s) = 0.5` exact (`1.3466e+37x` lift over BMV micro-diamonds).

| Mass (`M_sun`) | `r_s` (km) | `ln(r_s/l_P)` | `Delta_t_echo` (s) | `f_QNM` (Hz) | `Delta_t_echo / tau_QNM` | `1/ln(r_s/l_P)` | `(l_P/r_s)^2` |
|---|---|---|---|---|---|---|---|
| `30` | `88.60` | `91.50` | `5.4085e-02` | `4.0246e+02` | `32.56` | `1.0929e-02` | `3.328e-80` |
| `65` | `191.97` | `92.28` | `1.1817e-01` | `1.8575e+02` | `32.84` | `1.0837e-02` | `7.089e-81` |
| `1000` | `2953.34` | `95.01` | `1.8719e+00` | `1.2074e+01` | `33.81` | `1.0525e-02` | `2.995e-83` |
| `100000` | `295333.94` | `99.61` | `1.9627e+02` | `1.2074e-01` | `35.45` | `1.0039e-02` | `2.995e-87` |
| `1000000` | `2953339.38` | `101.92` | `2.0080e+03` | `1.2074e-02` | `36.27` | `9.8119e-03` | `2.995e-89` |

- Unobservability ceiling (**P_SI_3B DEFEATED**): local curvature corrections `(l_P/r_s)^2 <= 3.328e-80 << 1e-4`; only horizon-boundary finite-capacity physics at `O(1/ln(r_s/l_P))` (`~0.01`) enters LVK O5 (`1/SNR = 0.033`) / LISA (`1/SNR = 0.001`) reach.

## Regime (d): Astrophysical GRB Vacuum Dispersion (Causal-Set Lorentz Invariance vs Naive LIV)

| Event | `z` | `E` (GeV) | `dt_obs` bound (s) | `Delta_t_CS` (s) | Naive `dt_LIV1` (`c_1=1`, s) | `E_QG,1 / E_P` lower bound |
|---|---|---|---|---|---|---|
| Fermi-LAT GRB 090510 | `0.903` | `31.0` | `< 0.859` | `0.0` | `1.163` | `> 1.35x` |
| LHAASO GRB 221009A | `0.151` | `18000.0` | `< 10.000` | `0.0` | `105.519` | `> 10.55x` |

- Poisson causal-set Lorentz invariance predicts `Delta_t_CS = 0.0 s` (consistent with both Fermi-LAT and LHAASO), whereas naive regular-lattice `c_1 = 1` linear LIV is excluded (**P_SI_4B DEFEATED**) beyond `10.5x E_P` by LHAASO GRB 221009A.

## Regime (e): Analogue Quantum Simulators (1+1D XXZ/Schwinger QNEC & 3-Qubit QRF Holonomy)

| Platform | `J/2pi` (Hz) | `T_2` (s) | `tau_sim(h=8)/T_2` | Noise Floor (12 2Q) | `D_hol(g=0.05)` / SNR | `D_hol(g=0.5)` / SNR |
|---|---|---|---|---|---|---|
| `trapped_ion` | `5.0e+02` | `5.0e-02` | `0.02546` | `0.03355` | `0.0706` / `2.11` | `0.6379` / `19.01` |
| `superconducting_qubit` | `5.0e+06` | `1.0e-04` | `0.00127` | `0.03573` | `0.0706` / `1.98` | `0.6379` / `17.85` |
| `cold_atom` | `2.5e+02` | `1.5e-01` | `0.01698` | `0.05283` | `0.0706` / `1.34` | `0.6379` / `12.07` |

## Honest Boundary Notes

1. **Weak-field tabletop ceiling (`P_SI_1B`, `P_SI_2B`):** BMV resolves Newtonian `O(G)` entanglement (`~0.63 rad`), NOT `O(G^2)` non-Abelian QRF phases (`~2.35e-38 rad`). Atom interferometers resolve `O(g L / c^2)` QRF clock redshifts (`41.3 rad` at `100 m`, `4.13e-3 rad` at `1 cm`), NOT `10^-73` causal-set Poisson discreteness.
2. **Strong-field & UV vs Horizon Physics (`P_SI_3A`, `P_SI_3B`):** Black-hole horizons lift weak-field compactness by `1.35e37x` (`GM/(c^2 r_s) = 0.5`). Local UV curvature `(l_P/r_s)^2 < 1e-79` stays unobservable, whereas finite-capacity horizon boundary echoes at `O(1/ln(r_s/l_P))` reach LISA precision.
3. **Lorentz Invariance & Analogue Reach (`P_SI_4A`, `P_SI_4B`, `P_SI_5`):** Poisson causal sets predict zero linear GRB dispersion; regular-lattice linear LIV is excluded. Analogue hardware brings `g_eff in [0.05, 0.5]` QRF holonomy and `h in {2,4,8}` XXZ/Schwinger QNEC directly into today's `SNR > 1.2` to `> 10` laboratory regime.
4. **Empirical boundary (`NEVER_CERTIFIED_BY_FINITE_LOGS = True`):** Numerical agreement with preregistered criteria verifies dimensional consistency and falsifies naive ceilings under stated CODATA assumptions; it never certifies physical reality.
