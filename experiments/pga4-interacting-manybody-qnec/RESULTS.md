# PGA4 Track 1 Results: Interacting Many-Body Emergent Metric, Bethe-Ansatz Null-Ray QNEC & Gauge Confinement

- **Preregistration SHA-256:** `edfd3b1539404b1e3930f0a6307cab27aaca4798fde6ba6c74cfb613f2904ca6`
- **Verdict Tally:** `5 SUPPORTED / 2 DEFEATED` (`NEVER_CERTIFIED_BY_FINITE_LOGS = True`)

## 1. Preregistered Verdicts

| ID | Status | Key Measured Evidence |
|---|---|---|
| `P_MB_XXZ_CONV` | **SUPPORTED** | `L=10` ED-DMRG max `|dE|`=`7.99e-15`; `L=64` cont=`1.45e-05`, `E(64)`=`-23.82852039` <= `E(48)`=`-23.82851992` |
| `P_MB_XXZ_METRIC` | **DEFEATED** | `L=64 (Delta=0.5)` `corr_log1d`=`0.9819` > `corr_1d`=`0.9276`; `L=32 (Delta=2.0)` `MI(10)` rises `1.10e-01` vs `1.09e-02` (symmetry-broken Z2 Neel cat plateau) |
| `P_MB_XXZ_QNEC` | **DEFEATED** | `L=64 (Delta=0.5)`: `h=1` `+0.00017` (`<= 1e-3`, defeating predicted `> 1e-3` UV failure), `h=2` spat `+0.00001`, null-ray `du=4` `+0.00015`, `T_--` `+0.04594` |
| `P_MB_MFI_CHAOS` | **SUPPORTED** | `L=32 MFI`: `MI(10)`=`0.00683` vs TFIM `0.05160`; `h=2` res=`-0.00002`, slack=`1.6944` |
| `P_MB_SCHWINGER_CONFINEMENT` | **SUPPORTED** | `L=16` gap `0.3824` -> `0.6466` -> `1.8128`; `L=32` `S_half` `0.7978` -> `0.3805`; quench `var(3.0)` `8.45` vs `25.01` |
| `P_MB_Z2_TOPOLOGICAL` | **SUPPORTED** | `2x3` gap `0.0e+00`/`0.0172`/`1.8815`; `3x3 W_2x2` `1.0000` -> `0.7449` -> `0.0170` |
| `P_MB_Z2_EDGE_SPLIT` | **SUPPORTED** | `H_edge` `1.3863` -> `1.3397` -> `0.4157`; `S_distill` `0.6931` -> `0.6745` -> `0.1080` (res `<= 4.4e-16`) |

## 2. XXZ Luttinger-Liquid vs Gapped Antiferromagnet Summary

| Size | Delta | v_s | E0 | S_half | MI(10) | corr_1d | corr_log1d | h=1 spat | h=2 spat | h=2 du=4 null | h=2 T_-- |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 32 | 0.0 | 1.0000 | -10.008194 | 0.8468 | 2.98e-02 | 0.9392 | 0.9826 | +0.00006 | +0.00000 | +0.00017 | +0.05388 |
| 32 | 0.5 | 1.2990 | -11.830927 | 0.7605 | 1.09e-02 | 0.9269 | 0.9790 | +0.00021 | +0.00001 | +0.00015 | +0.04739 |
| 32 | 1.0 | 1.5708 | -13.997316 | 0.7215 | 5.06e-03 | 0.9198 | 0.9777 | +0.00071 | +0.00001 | +0.00016 | +0.04251 |
| 32 | 2.0 | 2.0659 | -19.360303 | 0.8894 | 1.10e-01 | 0.7896 | 0.8641 | n/a | n/a | n/a | n/a |
| 64 | 0.5 | 1.2990 | -23.828520 | 0.8890 | 1.31e-02 | 0.9276 | 0.9819 | +0.00017 | +0.00001 | +0.00015 | +0.04594 |

## 3. Why `P_MB_XXZ_METRIC` and `P_MB_XXZ_QNEC` Were Honestly Defeated

- **`P_MB_XXZ_METRIC` (Symmetry-Broken GHZ Cat Obstruction):** At `Delta=2.0` (`L=32`) with zero explicit staggered symmetry-breaking field, exact DMRG converges to the even-parity `Z_2` superposition `(|Neel_A> + |Neel_B>)/sqrt(2)`. Long-range GHZ cat correlations pin `MI(mid, mid+10) = 0.1099` and raise `S_half = 0.8894` (`~ ln 2` excess), preventing Euclidean linearization until explicit confinement/mass pins a unique vacuum (as seen cleanly in Schwinger `L=32` below).
- **`P_MB_XXZ_QNEC` (`h=1` Cleaner Than Predicted):** Using exact Bethe-ansatz spinon velocity `v_s(Delta)` and 3-site interacting energy current `J_E` under a smooth `sigma=2.5, k0=+0.25*pi` wavepacket, ALL `h=2` spatial (`<= +1e-5`) and spacetime null-ray `du=4` (`<= +1.7e-4`) QNEC bounds pass while opposite-chirality `T_--` violates (`>= +0.0425`); only the preregistered prediction that UV `h=1` would exceed `+1e-3` was defeated (`+6e-5..+7.1e-4`), though `h=1` residuals stay monotonically `6x–70x` larger than `h=2`.

## 4. Lattice Schwinger U(1) & Chaotic Mixed-Field Ising vs TFIM

| System | Coupling / Field | E0 | S_half | MI(10) | corr_1d | corr_log1d | Gap (`L=16`) / Cont Err (`L=32`) | Quench Var(3.0) / QNEC h=2 |
|---|---|---|---|---|---|---|---|---|
| Schwinger U(1) (`L=32`/`L=16`) | `g/J=0.0` | `-20.0481` | `0.7978` | `2.53e-02` | `0.95066` | `0.98523` | `gap=0.3824` | `var(3.0)=25.01` |
| Schwinger U(1) (`L=32`/`L=16`) | `g/J=0.5` | `-19.0523` | `0.6023` | `4.09e-03` | `0.99427` | `0.94668` | `gap=0.6466` | `var(3.0)=21.35` |
| Schwinger U(1) (`L=32`/`L=16`) | `g/J=1.5` | `-13.8736` | `0.3805` | `3.52e-06` | `0.99985` | `0.93983` | `gap=1.8128` | `var(3.0)=8.45` |
| Chaotic MFI (`L=32`) | `hx=1.05, hz=0.5` | `-42.2784` | `0.3290` | `6.83e-03` | `0.98972` | `0.95643` | `cont=2.42e-04` | `h2=-0.00002` (`slack=1.694`) |
| Integrable TFIM (`L=32`) | `hx=1.00, hz=0.0` | `-40.3843` | `0.4857` | `5.16e-02` | `0.96499` | `0.94818` | `cont=2.77e-04` | `h2=+0.00125` (`h4=+0.00050`) |

## 5. 2+1D Z2 Lattice Gauge Theory (`3x3` Planar & `2x3` Torus Edge-Mode Center Split)

| h/Jp | 2x3 Torus `E0` | `E1-E0` | `E3-E0` | `E4-E0` | `S_ext` | `H_edge(p_bdry)` | `S_distill` | Split Res | 3x3 `<W_2x2>` |
|---|---|---|---|---|---|---|---|---|---|
| `0.0` | `-6.00000` | `0.00000` | `0.0e+00` | `4.0000` | `2.07944` | `1.38629` | `0.69315` | `0.0e+00` | `1.00000` |
| `0.2` | `-6.19623` | `0.01722` | `1.4e-01` | `2.7614` | `2.01416` | `1.33970` | `0.67446` | `4.4e-16` | `0.74493` |
| `0.8` | `-10.56855` | `1.88151` | `3.4e+00` | `3.3821` | `0.52375` | `0.41570` | `0.10805` | `1.1e-16` | `0.01703` |
