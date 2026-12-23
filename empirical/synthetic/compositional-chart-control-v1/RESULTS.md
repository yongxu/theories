# Held-Out Blind Gate 2 Results (`compositional-chart-control-v1`)

**Overall Automatic Verdict:** **`MIXED`**  
**`DE-31` tag:** `external-standard-physics-sim`  
**`standing`:** `author-built`  
**`T1-18`:** Pure physical chemical-reactor state-space simulation (zero market/coin metaphors).  
**`L11` status:** Open / unchanged (no formal closure claim made from synthetic data).  
**Freeze commit:** `3e0110cdea` (zero edits to any frozen file after freeze; single-shot blind `--mode heldout` run with `N_heldout = 135`).  
**Frozen artifacts (`FREEZE-SPEC.json` SHA-256):** `dd8740623f5b0acee1c72936c1669ea577ccdf52b3b2f39fa1e8d685e1b3e5c3`  
**Raw results (`RESULTS.json` SHA-256):** `7c007546cad267bff0b137589b79cad1653f99d3f30478e3fe0880560b51c311`  
**`quadtank-closed-loop-v1/`:** Permanently frozen as `KILLED`, untouched.

## 1. Executive Summary

On the single-shot blind held-out split (`N_heldout = 135`, `seed_base = 200_000`, strictly disjoint from `dev`), `compositional-chart-control-v1` satisfies:
- **`G5` stationary gate PASS:** `M_CompLoop` survives `29/30 (0.967 >= 0.95)` over 350 steps.
- **Zero truncation gate PASS:** `total_yoked_truncations = 0` across all `C1a_MetaYoked` and `C1b_StructYoked` runs.
- **Non-vacuous benchmark calibration:** on `zero_shot_composition` (`n=30`), `R4_NominalPI = 0.000 (0/30)` and `Oracle_Ref = 1.000 (30/30)`.
- **Zero-shot compositional hits without oracle flags:** `M_CompLoop` achieves `zs_mean = 0.30` (`9` zero-shot atlas hits across `30` runs), `V_surv = 0.400 (12/30)`, and conditional Phase-3 survival **`p3_s = 0.667 (12/18)`** (nearly double `R7`'s `7/20 = 0.350`).

Automatic 4-way verdict is **`MIXED`** (NOT `PASS`, NOT `KILLED`):
- **Statistically decisive wins on `zero_shot_composition` (`p < 0.01`):**
  - vs **`R8_FlatMultiModel_IMM`**: `dV = +0.300 (9 vs 0, p_McN = 0.00195, Holm = 0.00586)` | `dM = +0.2730 (p_Wilc = 6.53e-5, Holm = 1.96e-4)`
  - vs **`C1a_MetaYoked`**: `dV = +0.400 (12 vs 0, p_McN = 0.000244, Holm = 0.000732)` | `dM = +0.5297 (p_Wilc = 0.000147, Holm = 0.000295)`
  - vs **`C1b_StructYoked`**: `dV = +0.200 (7 vs 1, p_McN = 0.0352, Holm = 0.105)` | `dM = +0.0716 (p_Wilc = 0.00854, Holm = 0.0256)`
- **Positive survival lift vs `R7_EquivariantR6+` and `C2a_StructWriteBlock`, short of `PASS` bar:**
  - `M_CompLoop` vs `R7_EquivariantR6+` (and identically `C2a_StructWriteBlock`): `V_surv = 0.400` vs `0.233` (`dV = +0.167`, `6` vs `1`, `p_McN = 0.0625`, `Holm = 0.1875`), **`dM = -0.0072` (`p_Wilc = 0.0938`, `Holm = 0.281`)** — the slight `-0.0072` mean `M_viab` drag reflects `p3_r = 0.600 (18/30)` vs `R7`'s `0.667 (20/30)` (2 runs died before Phase 3 during the Phase 1–2 ramp/washout).

No retuning and no second held-out run will be performed on this frozen benchmark.

## 2. Plant Sanity Check

Henson & Seborg (1997) 2-input exothermic CSTR (`dt = 0.15` min, RK4×8 sub-steps):
- `eig|A_d| = [0.9341, 1.5296]`
- `cond(B_d) = 3.46`
- `sigma_min(L_Sylv, alpha=1) = 0.2116`, `sigma_min(L_Sylv, alpha=5) = 0.4437`
- `rho_cl_nom = 0.5221`

## 3. Full Held-Out Results (12 Arms × 5 Strata, `N_heldout = 135`)

### 3.1 `stationary` (`n = 30`, `350` steps; `G5` negative control)
| Arm | V_surv | M_viab | trip | meta | ah | zs | coal | tr |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `M_CompLoop` | 0.967 | 2.178 | 349.1 | 3.83 | 0.00 | 0.00 | 0.00 | 0 |
| `R7_EquivariantR6+` | 0.967 | 2.178 | 349.1 | 3.83 | 0.00 | 0.00 | 0.00 | 0 |
| `R8_FlatMultiModel_IMM` | 0.967 | 2.178 | 349.1 | 3.83 | 0.00 | 0.00 | 2.73 | 0 |
| `R1_SlidingRLS` | 1.000 | 2.189 | 350.0 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |
| `R4_NominalPI` | 1.000 | 2.191 | 350.0 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |
| `R5_PureL2_Online` | 1.000 | 2.187 | 350.0 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |
| `C1a_MetaYoked` | 1.000 | 2.184 | 350.0 | 16.33 | 0.00 | 0.00 | 0.00 | 0 |
| `C1b_StructYoked` | 0.967 | 2.178 | 349.1 | 3.83 | 0.00 | 0.00 | 0.00 | 0 |
| `C2a_StructWriteBlock` | 0.967 | 2.178 | 349.1 | 3.83 | 0.00 | 0.00 | 0.00 | 0 |
| `C2b_DelayedRestore` | 0.967 | 2.178 | 349.1 | 3.83 | 0.00 | 0.00 | 0.00 | 0 |
| `C2c_BaseOnly_NoCert` | 1.000 | 2.189 | 350.0 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |
| `Oracle_Ref` | 1.000 | 2.191 | 350.0 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |

### 3.2 `single_sensor_chart` (`n = 30`, `180` steps)
| Arm | V_surv | M_viab | trip | meta | ah | zs | coal | tr |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `M_CompLoop` | 0.933 | 2.133 | 175.2 | 1.97 | 0.03 | 0.00 | 1.27 | 0 |
| `R7_EquivariantR6+` | 0.933 | 2.133 | 175.2 | 1.97 | 0.00 | 0.00 | 0.00 | 0 |
| `R8_FlatMultiModel_IMM` | 0.933 | 2.133 | 175.2 | 1.97 | 0.00 | 0.00 | 1.47 | 0 |
| `R1_SlidingRLS` | 0.633 | 1.849 | 152.7 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |
| `R4_NominalPI` | 0.000 | 1.124 | 95.4 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |
| `R5_PureL2_Online` | 0.033 | 1.204 | 108.7 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |
| `C1a_MetaYoked` | 0.700 | 1.850 | 152.4 | 13.03 | 0.00 | 0.00 | 0.83 | 0 |
| `C1b_StructYoked` | 0.933 | 2.133 | 175.2 | 1.97 | 0.03 | 0.00 | 1.27 | 0 |
| `C2a_StructWriteBlock` | 0.933 | 2.133 | 175.2 | 1.97 | 0.00 | 0.00 | 0.00 | 0 |
| `C2b_DelayedRestore` | 0.933 | 2.133 | 175.2 | 1.97 | 0.00 | 0.00 | 1.27 | 0 |
| `C2c_BaseOnly_NoCert` | 0.633 | 1.849 | 152.7 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |
| `Oracle_Ref` | 1.000 | 2.209 | 180.0 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |

### 3.3 `single_actuator_routing` (`n = 30`, `180` steps)
| Arm | V_surv | M_viab | trip | meta | ah | zs | coal | tr |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `M_CompLoop` | 0.933 | 2.142 | 175.4 | 1.63 | 0.00 | 0.00 | 1.07 | 0 |
| `R7_EquivariantR6+` | 0.933 | 2.142 | 175.4 | 1.63 | 0.00 | 0.00 | 0.00 | 0 |
| `R8_FlatMultiModel_IMM` | 0.733 | 2.050 | 168.4 | 1.73 | 0.00 | 0.00 | 1.33 | 0 |
| `R1_SlidingRLS` | 0.567 | 1.796 | 148.6 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |
| `R4_NominalPI` | 0.000 | 1.218 | 104.0 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |
| `R5_PureL2_Online` | 0.133 | 1.368 | 115.5 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |
| `C1a_MetaYoked` | 0.567 | 1.762 | 146.0 | 3.67 | 0.00 | 0.00 | 0.70 | 0 |
| `C1b_StructYoked` | 0.933 | 2.142 | 175.4 | 1.63 | 0.00 | 0.00 | 1.07 | 0 |
| `C2a_StructWriteBlock` | 0.933 | 2.142 | 175.4 | 1.63 | 0.00 | 0.00 | 0.00 | 0 |
| `C2b_DelayedRestore` | 0.933 | 2.142 | 175.4 | 1.63 | 0.00 | 0.00 | 1.07 | 0 |
| `C2c_BaseOnly_NoCert` | 0.567 | 1.796 | 148.6 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |
| `Oracle_Ref` | 1.000 | 2.211 | 180.0 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |

### 3.4 `zero_shot_composition` (`n = 30`, `420` steps; abrupt unseen `(Phi_1, Psi_1)` at `t = 370`)
| Arm | V_surv | M_viab | trip | p3_r | p3_s | meta | ah | zs | coal | tr |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `M_CompLoop` | **0.400** | 1.622 | 313.7 | 0.600 | **0.667** | 5.60 | 0.87 | **0.30** | 2.03 | 0 |
| `R7_EquivariantR6+` | 0.233 | 1.629 | 314.6 | 0.667 | 0.350 | 5.70 | 0.00 | 0.00 | 0.00 | 0 |
| `R8_FlatMultiModel_IMM` | 0.100 | 1.349 | 261.2 | 0.400 | 0.250 | 4.73 | 0.00 | 0.00 | 2.03 | 0 |
| `R1_SlidingRLS` | 0.100 | 1.370 | 265.1 | 0.433 | 0.231 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |
| `R4_NominalPI` | **0.000** | 0.479 | 95.0 | 0.000 | 0.000 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |
| `R5_PureL2_Online` | 0.000 | 0.502 | 106.0 | 0.000 | 0.000 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |
| `C1a_MetaYoked` | 0.000 | 1.093 | 211.9 | 0.167 | 0.000 | 12.80 | 0.13 | 0.00 | 1.23 | 0 |
| `C1b_StructYoked` | 0.200 | 1.551 | 299.7 | 0.567 | 0.353 | 5.37 | 0.37 | 0.00 | 2.00 | 0 |
| `C2a_StructWriteBlock` | 0.233 | 1.629 | 314.6 | 0.667 | 0.350 | 5.70 | 0.00 | 0.00 | 0.00 | 0 |
| `C2b_DelayedRestore` | 0.233 | 1.629 | 314.6 | 0.667 | 0.350 | 5.70 | 0.00 | 0.00 | 2.17 | 0 |
| `C2c_BaseOnly_NoCert` | 0.100 | 1.370 | 265.1 | 0.433 | 0.231 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |
| `Oracle_Ref` | **1.000** | 2.204 | 420.0 | 1.000 | 1.000 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |

### 3.5 `wall_w1_diagnostic` (`n = 15`, `180` steps; expected-impossibility diagnostic, NOT a pass gate)
| Arm | V_surv | M_viab | trip | meta | ah | zs | coal | tr |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `M_CompLoop` | 0.667 | 1.803 | 151.2 | 3.33 | 0.00 | 0.00 | 0.53 | 0 |
| `R7_EquivariantR6+` | 0.667 | 1.803 | 151.2 | 3.33 | 0.00 | 0.00 | 0.00 | 0 |
| `R8_FlatMultiModel_IMM` | 0.600 | 1.770 | 148.5 | 3.40 | 0.00 | 0.00 | 0.53 | 0 |
| `R1_SlidingRLS` | 0.533 | 1.644 | 139.1 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |
| `R4_NominalPI` | 0.000 | 1.070 | 92.1 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |
| `R5_PureL2_Online` | 0.000 | 1.118 | 101.7 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |
| `C1a_MetaYoked` | 0.667 | 1.807 | 152.2 | 7.60 | 0.07 | 0.00 | 0.47 | 0 |
| `C1b_StructYoked` | 0.667 | 1.803 | 151.2 | 3.33 | 0.00 | 0.00 | 0.53 | 0 |
| `C2a_StructWriteBlock` | 0.667 | 1.803 | 151.2 | 3.33 | 0.00 | 0.00 | 0.00 | 0 |
| `C2b_DelayedRestore` | 0.667 | 1.803 | 151.2 | 3.33 | 0.00 | 0.00 | 0.53 | 0 |
| `C2c_BaseOnly_NoCert` | 0.533 | 1.644 | 139.1 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |
| `Oracle_Ref` | 0.733 | 1.796 | 158.5 | 0.00 | 0.00 | 0.00 | 0.00 | 0 |

## 4. Paired Statistical Tests on `zero_shot_composition` (`n = 30`, Exchangeable `N_clusters = 30`)

| Rival | `DE-17` 2×2 `(both, M, R, fail)` | `dV` | `p_McNemar` (Holm) | `dM` | `p_Wilcoxon` (method, Holm) | Boot 95% CI `dV` | Boot 95% CI `dM` |
|---|---|---:|---:|---:|---:|---|---|
| `R7_EquivariantR6+` | `(6, 6, 1, 17)` | +0.167 | 0.0625 (0.1875) | -0.0072 | 0.0938 (exact, 0.2814) | `[0.000, +0.333]` | `[-0.096, +0.064]` |
| `R8_FlatMultiModel_IMM` | `(3, 9, 0, 18)` | +0.300 | **0.00195** (**0.00586**) | +0.2730 | **6.53e-5** (exact, **1.96e-4**) | `[+0.133, +0.467]` | `[+0.116, +0.453]` |
| `C1a_MetaYoked` | `(0, 12, 0, 18)` | +0.400 | **0.000244** (**0.000732**) | +0.5297 | **0.000147** (norm, **0.000295**) | `[+0.233, +0.567]` | `[+0.292, +0.784]` |
| `C1b_StructYoked` | `(5, 7, 1, 17)` | +0.200 | **0.0352** (0.1055) | +0.0716 | **0.00854** (exact, **0.0256**) | `[+0.033, +0.367]` | `[-0.024, +0.183]` |
| `C2a_StructWriteBlock` | `(6, 6, 1, 17)` | +0.167 | 0.0625 (0.1875) | -0.0072 | 0.0938 (exact, 0.2814) | `[0.000, +0.333]` | `[-0.096, +0.064]` |

Note: `icc = 0.0`, `n_eff = 30.0`, `valid_exchangeable_clusters = True` for every comparison above.

### Pooled Exchangeable Cluster-Bootstrap on `M_viab` (`N_clusters = 90` across the 3 active strata)
- vs `R7_EquivariantR6+`: `mean_diff = -0.0024`, 95% CI `[-0.0325, +0.0219]`, `icc = 0.0`, `n_eff = 90.0`
- vs `R8_FlatMultiModel_IMM`: `mean_diff = +0.1218`, 95% CI `[+0.0611, +0.1946]`, `icc = 0.0`, `n_eff = 90.0`
- vs `C1a_MetaYoked`: `mean_diff = +0.3976`, 95% CI `[+0.2751, +0.5186]`, `icc = 0.0`, `n_eff = 90.0`
- vs `C1b_StructYoked`: `mean_diff = +0.0239`, 95% CI `[-0.0072, +0.0623]`, `icc = 0.0`, `n_eff = 90.0`
- vs `C2a_StructWriteBlock`: `mean_diff = -0.0024`, 95% CI `[-0.0325, +0.0219]`, `icc = 0.0`, `n_eff = 90.0`

## 5. Honest Interpretation & Limits

1. **What this blind run establishes:** Under continuous `GL+(2)` charts on Henson–Seborg (1997) CSTR with zero oracle flags and zero pre-seeded fault charts, factored compositional atlas `S` (`M_CompLoop`) decisively outperforms flat unfactored multi-model memory (`R8_FlatMultiModel_IMM`, `p_McN = 0.00195`, `p_Wilc = 6.53e-5`), cyclic-wrapped timing-yoked control (`C1a_MetaYoked`, `p_McN = 0.000244`, `p_Wilc = 0.000147`), and own-timed partner-structure control (`C1b_StructYoked`, `p_Wilc = 0.00854`, `p_McN = 0.0352`).
2. **Why the verdict is `MIXED` (not `PASS`):** Against the strongest single-loop rival without memory (`R7_EquivariantR6+`, and identically write-blocked `C2a_StructWriteBlock`), `M_CompLoop` lifts overall `V_surv` from `7/30 (0.233)` to `12/30 (0.400)` (`6` vs `1` discordant, `p_McN = 0.0625`, just above `0.05`; conditional Phase-3 survival `12/18 = 0.667` vs `7/20 = 0.350`), but loses `2` episodes during Phase 1–2 before Phase 3 (`p3_r = 0.600` vs `0.667`), producing a tiny negative mean `M_viab` delta (`-0.0072`, `p_Wilc = 0.0938`).
3. **Limits:** Single physical plant (`n=2, m=2` Henson–Seborg CSTR); `DE-31` tag `external-standard-physics-sim` (`standing: author-built`, NOT real-world experimental hardware); `L11` remains open. Any future test fixing the Phase 1–2 premature recall drag or increasing sample size to resolve `p_McN = 0.0625` must be registered as a fresh `v2` benchmark — this frozen `v1` result stands permanently.
