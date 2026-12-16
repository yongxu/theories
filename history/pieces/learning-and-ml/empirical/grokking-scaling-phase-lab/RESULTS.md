# Results: Pre-Registered Grokking Coherence Ratios (`ρ_wc` vs `ρ_rms`) & `(d, f, λ)` Scaling Phase Diagram (`LAB12-GROKKING-SCALING-v1`)

**Overall Certification Status:** `NEVER_CERTIFIED_BY_FINITE_LOGS`  
**Runtime:** `97.36s` total CPU (`exp1 = 32.65s`, `exp2 = 64.68s`, `torch.set_num_threads(2)`, `python3 -B -O`, zero bare `assert`s).

---

## 1. Pre-Registration & SHA-256 Integrity Check

Frozen files in `FREEZE-SPEC.json` (`protocol_version = "LAB12-GROKKING-SCALING-v1"`):
- `PROTOCOL.md`: `fcc33bb80b4eee83d67b72b043677f75607b999a6274bcc4fec47f00d5e2ffac`
- `run_lab12.py`: `291a32d760552e19f22538160f6c610ccd57ff0c03674c8aabfced365721d179`

Verified at runtime by `run_lab12.py` before executing held-out seeds (`40001..40012` for Exp 1; `41001..41005` for Exp 2). All pre-registered `PASS` and `DEFEATED` verdicts are reported verbatim below.

---

## 2. Pre-Registered Verdicts Summary

| ID | Scope | Verdict | Key Observed Numbers |
| :--- | :--- | :--- | :--- |
| `H1_rms_tracks_grokking` | Exp 1 (`wd=1.0`, `N=12`) | **PASS** | `11/12` grokked (`val_acc >= 0.95`), mean final `val_acc = 0.9695 ± 0.0165`, `mean corr(val_acc, ρ_rms) = -0.9711`; `t_cross_rms = 477.3 ± 51.8` **leads** `t_grok = 1740.9 ± 174.4` by `1263.6 ± 195.1` steps (`11/11` grokking seeds have `ρ_rms(t_grok) < 1.0`). |
| `H2_wc_vs_rms_tightness` | Exp 1 (`wd=1.0`, `N=12`) | **PASS** | `11/11` grokking seeds (`0/12` ever reached `ρ_wc < 1.0`): at `t_grok`, `ρ_rms = 0.5058 ± 0.0172 < 1.0` while `ρ_wc = 6.0785 ± 0.2283 > 1.0` (~12× gap from signed/RMS cancellation). |
| `W_ZERO_WD` | Exp 1 (`wd=0.0`, `N=12`) | **PASS** | `train_acc = 1.0000`, `val_acc = 0.0460 ± 0.0225`, `ρ_rms = 1.8340 ± 0.1225 > 1.0`, `||W||_F^2 = 2230.0 ± 47.4`. |
| `W_OVER_WD` | Exp 1 (`wd=15.0`, `N=12`) | **PASS** | `train_acc = 0.0608 ± 0.0133`, `val_acc = 0.0569 ± 0.0132`, `S = 0.0000`, `||W||_F^2 = 0.0000` (signal collapsed). |
| `H3_width_scaling_phase` | Exp 2 (`wd=1.0`, `N=5/cell`) | **PASS** | At `f=0.50`: `val_acc` jumps `0.1614 (d=4) -> 0.2290 (d=8) -> 0.9683 (d=64)` (`+0.7393`); `μ_eff` drops `0.3668 (d=4) -> 0.0570 (d=64)`; `d_crit(f=0.70) = 32`, `d_crit(f=0.50) = 64`. |
| `H4_data_fraction_flip` | Exp 2 (`d=64`, `N=5/cell`) | **PASS** (`H4b` **DEFEATED**) | `H4_acc_flip`: **PASS** (`f=0.20` `va=0.0182` vs `f=0.50` `0.9683`, `f=0.70` `1.0000`). `H4a_gen_beats_matched_wd0_mem`: **PASS** (`wd=1.0` `922.2`/`960.4` < `wd=0.0` `2194.0`/`2464.7`). **`H4b_gen_beats_low_f_wd1_mem`: DEFEATED** (`l2(f=0.50, wd=1.0)=922.24 > l2(f=0.20, wd=1.0)=628.89`, confirming `N * e_0 < E_circ` below `f_c`). |

---

## 3. Experiment 1: Grokking Coherence-Ratio Trajectory & Dual Walls (`p=17, d=64, f=0.50, N=12`)

### Final State Summary (`step = 3000`, `mean ± std` over `40001..40012`)

| Weight Decay | `train_acc` | `val_acc` | `||W||_F^2` | `F_conc` | Signal Margin `S` | `ρ_rms` | `ρ_wc` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `wd = 1.0` | `1.0000 ± 0.0000` | `0.9695 ± 0.0165` | `923.92 ± 11.31` | `0.8827 ± 0.0040` | `12.2524 ± 0.1614` | `0.4726 ± 0.0095` | `5.6146 ± 0.1065` |
| `wd = 0.0` | `1.0000 ± 0.0000` | `0.0460 ± 0.0225` | `2229.96 ± 47.40` | `0.4251 ± 0.0294` | `11.6352 ± 0.5997` | `1.8340 ± 0.1225` | `23.4269 ± 1.6673` |
| `wd = 15.0` | `0.0608 ± 0.0133` | `0.0569 ± 0.0132` | `0.00 ± 0.00` | `0.0000 ± 0.0000` | `0.0000 ± 0.0000` | `0.0000 ± 0.0000` | `0.0000 ± 0.0000` |

### Mean Trajectory Along Training (`wd = 1.0`, `N = 12`)

| Step | `train_acc` | `val_acc` | `||W||_F^2` | `F_conc` | `S` | `ρ_rms` | `ρ_wc` |
| ---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `50` | `1.0000` | `0.0385` | `627.40` | `0.4540` | `2.5186` | `1.7405` | `21.6415` |
| `200` | `1.0000` | `0.1270` | `632.15` | `0.5900` | `3.7818` | `1.3236` | `15.7862` |
| `400` | `1.0000` | `0.2575` | `675.71` | `0.6652` | `5.0770` | `1.0488` | `12.5155` |
| `500` | `1.0000` | `0.3621` | `705.48` | `0.6958` | `5.7601` | `0.9402` | `11.2336` |
| `800` | `1.0000` | `0.5494` | `791.27` | `0.7569` | `7.7157` | `0.8301` | `9.9098` |
| `1200` | `1.0000` | `0.7322` | `896.62` | `0.7964` | `9.9964` | `0.7089` | `8.5085` |
| `1500` | `1.0000` | `0.8753` | `932.37` | `0.8341` | `11.4231` | `0.5766` | `6.9514` |
| `1750` | `1.0000` | `0.9483` | `932.91` | `0.8648` | `12.0276` | `0.4997` | `6.0012` |
| `2000` | `1.0000` | `0.9626` | `927.16` | `0.8769` | `12.1824` | `0.4810` | `5.7546` |
| `2500` | `1.0000` | `0.9667` | `924.35` | `0.8819` | `12.2394` | `0.4741` | `5.6389` |
| `3000` | `1.0000` | `0.9695` | `923.92` | `0.8827` | `12.2524` | `0.4726` | `5.6146` |

- **Per-seed note (`wd=1.0`):** `11/12` seeds (`40001..40008, 40010..40012`) crossed `val_acc >= 0.95` between steps `1500` and `2050`; seed `40009` reached `val_acc = 0.9241` by step `3000` (with `t_cross_rms = 450` and `corr = -0.9701`). All `11/11` grokking seeds had `ρ_rms(t_grok) ∈ [0.4849, 0.5406] < 1.0` while `ρ_wc(t_grok) ∈ [5.7664, 6.6307] > 1.0`.
- **Key scientific takeaway:** The worst-case $L_1$ interference threshold `ρ_wc < 1.0` is never reached (`0/12` seeds), remaining `~5.6` even at `97%` validation accuracy, because the `273` orthogonal nuisance Fourier modes undergo strong signed cancellation at readout (`ρ_rms ≈ 0.47–0.51`). Furthermore, `ρ_rms < 1.0` (with uncalibrated $\tau=1.0$) acts as a **leading geometric precursor**, crossing `~1264` steps before `val_acc >= 0.95`.

---

## 4. Experiment 2: `(d, f, λ)` Scaling Phase Diagram (`wd = 1.0`, `N = 5` per Cell, `41001..41005`)

| Width `d` (Welch RMS LB, $M=32$) | `f = 0.20` (`val_acc` / `||W||_F^2` / `μ_eff` / `μ_rms` / `F_conc`) | `f = 0.35` | `f = 0.50` | `f = 0.70` |
| :--- | :---: | :---: | :---: | :---: |
| `d = 4` (`0.475`) | `0.0468` / `152.7` / `0.4031` / `0.4902` / `0.3890` | `0.0894` / `154.9` / `0.4011` / `0.4959` / `0.6334` | `0.1614` / `156.8` / `0.3668` / `0.4974` / `0.8559` | `0.2046` / `155.5` / `0.3179` / `0.4946` / `0.9320` |
| `d = 8` (`0.311`) | `0.0468` / `335.4` / `0.2746` / `0.3378` / `0.3337` | `0.0830` / `325.5` / `0.2697` / `0.3387` / `0.5351` | `0.2290` / `320.4` / `0.2441` / `0.3474` / `0.7784` | `0.3402` / `316.6` / `0.2175` / `0.3394` / `0.8826` |
| `d = 16` (`0.180`) | `0.0502` / `506.3` / `0.1869` / `0.2358` / `0.3884` | `0.1340` / `614.2` / `0.1754` / `0.2288` / `0.6009` | `0.3269` / `657.4` / `0.1581` / `0.2283` / `0.7749` | `0.5448` / `665.2` / `0.1388` / `0.2252` / `0.8686` |
| `d = 32` (`0.000`) | `0.0251` / `578.5` / `0.1348` / `0.1711` / `0.3952` | `0.1904` / `733.2` / `0.1116` / `0.1506` / `0.6512` | `0.7862` / `810.0` / `0.0862` / `0.1341` / `0.8585` | `0.9471` / `862.5` / `0.0730` / `0.1318` / `0.9174` |
| `d = 64` (`0.000`) | `0.0182` / `628.9` / `0.1188` / `0.1497` / `0.3651` | `0.1926` / `829.3` / `0.0873` / `0.1157` / `0.6425` | `0.9683` / `922.2` / `0.0570` / `0.0883` / `0.8767` | `1.0000` / `960.4` / `0.0450` / `0.0847` / `0.9378` |

### Matched `wd = 0.0` Memorization Reference (`d = 64`, `N = 5`)

| Fraction `f` | `train_acc` (`wd=0.0`) | `val_acc` (`wd=0.0`) | `||W||_F^2` (`wd=0.0`) | `||W||_F^2` (`wd=1.0`) | `μ_eff` (`wd=0.0`) | `F_conc` (`wd=0.0`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `f = 0.20` | `1.0000` | `0.0251` | `1416.0` | `628.9` | `0.1115` | `0.3078` |
| `f = 0.35` | `1.0000` | `0.0372` | `1873.1` | `829.3` | `0.1000` | `0.3728` |
| `f = 0.50` | `1.0000` | `0.0538` | `2194.0` | `922.2` | `0.0945` | `0.4464` |
| `f = 0.70` | `1.0000` | `0.1517` | `2464.7` | `960.4` | `0.0887` | `0.5694` |

### Key Confrontation Takeaways (Exp 2)
1. **Welch Bound Enforces Capacity Wall (`H3`):** Observed unweighted RMS coherence `μ_rms` strictly obeys the $M=32$ Welch bound (`0.490–0.497 ≥ 0.475` at `d=4`; `0.338–0.347 ≥ 0.311` at `d=8`; `0.225–0.236 ≥ 0.180` at `d=16`). Notice that even at `d=4, 8` with `f=0.70`, neurons become monochromatic (`F_conc = 0.88–0.93`), yet `val_acc` stays capped (`0.20–0.34`) because `d < M` forces high coherence `μ` across modes; only once `d ≥ 32` (`Welch LB = 0`) does `μ_eff` drop below `0.09` and `val_acc` jump to `0.9471` (`d=32, f=0.70`) and `0.9683–1.0000` (`d=64`).
2. **Data-Fraction Norm Flip (`H4a` PASS / `H4b` DEFEATED):** Below $f_c$ (`f=0.20`, `58` pairs), even `wd = 1.0` locks onto memorization (`val_acc = 0.0182`) with `||W||_F^2 = 628.9 < 922.2` (`E_mem(58) < E_circ`), explaining why `H4b` is honestly `DEFEATED`. Above $f_c$ (`f ≥ 0.50`), generalizing `wd = 1.0` circuits (`922.2–960.4`) beat matched `wd = 0.0` memorization (`2194.0–2464.7`) by `> 2.3×` (`H4a PASS`).
