# Frontier Prerequisites Boundary Lab (`FP1`): Held-Out Results

- **Study ID:** `frontier-prereqs-fp1-v1`
- **Freeze Manifest:** [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (SHA-256 `d8ddfc7b0943d34e76a463c973755101f6753d40cd14709de992c88f84ca6d7c`)
- **Held-Out Cohort:** seeds `5001..5005` (`wall_seconds = 9.8178s`, pure Python 3.11.2 stdlib, `-B -O -W error`)
- **Overall Certification:** **`NEVER_CERTIFIED_BY_FINITE_LOGS`** (`Rule 2` / `验 ⊭` / `独 ⊭`)

---

## 1. Pre-Registered Hypothesis Verdict Summary (`6/6 SUPPORTED`)

| Hypothesis | Verdict | Key Held-Out Observation |
|---|---|---|
| `H1_FourierCFCAPP_Gain_vs_Wall1B2` | `SUPPORTED` | Low-rank $r=2$ ($n=18$) CF-DFT achieves `0.0` err at `3.056x` speedup; orthogonal Sylvester–Hadamard (`s1=4, 8`) CF-DP achieves `0.004746` / `0.003107` err at `25.6x` / `12.642x`; non-regular fails (`0.233229`); `Wall 1B-2` expander triggers `WALL_1B2_FOURIER_GRID_EXCEEDS_2N` & `0.363911`–`0.388859` correlated CF-DP err. |
| `H2_Depth3_ISCollapse_s2_ge_3` | `SUPPORTED` | Superlinear-width depth-3 ($n=18, s_1=19 > n$) exact `IS-Collapse` gets `0.0` error vs Gray ground truth across $s_2 \in \{3, 4, 5\}$ (`4.37x`, `2.756x`, `1.736x` over $2^n$); dense `Wall 1B-2` depth-3 hits `WALL_1B2_EXCEEDS_2N` (`|K| = 1.0`). |
| `H3_Joint_PNP2_x_PNP3_Wall1C_vs_pKt` | `SUPPORTED` | At $m=12$, `A` and `B` compress bilinearly (`46.222x–67.048x`), `C_spn_incompressible_wall1c` hits full rank `64/64` & `WALL_1C_INCOMPRESSIBLE`, while `D_spn_low_pkt_witness` breaks naive bilinear CAPP (`63/64`, `WALL_1C_FULL_RANK_BLOCKED`) yet `pK^t` de-obfuscation recovers `K_PF^t = 10` bits at `78.352x–97.939x` speedup with `0` missed faults. |
| `H4_Haar_Orthogonality_and_BlockSpin_RG` | `SUPPORTED` | Exact $U(1)$ (`4.65e-16`) & $SU(2)$ radial (`5.55e-16`) quadrature; $SU(2)$ MC improves `0.13829 -> 0.03539`; biased non-Haar fails (`1.99336`); stable block-spin RG ($\beta=0.9$) keeps gap $> 0$ across all 6 steps (`0.917861 -> 58.660118` LB) while excessive-defect control ($\beta=6.0$) breaks at step 1 (`-0.336811`). |
| `H5_AF_UHF_ModularFlow_and_Polar` | `SUPPORTED` | UHF $\mathbb{M}_2 \hookrightarrow \mathbb{M}_4 \hookrightarrow \mathbb{M}_8$ ($\lambda = 0.35$) satisfies `S_0 = J Δ^{1/2}` (`1.91e-15`), `S_0^2 = I` (`1.43e-15`), `J^2 = I` (`0.0`), KMS (`1.40e-15`), inductive compatibility (`7.96e-16`), Connes cocycle (`1.27e-15`), and intertwining (`3.23e-15`); non-faithful $\lambda=0$ fails (`min_eig = 0.0`). |
| `H6_Dynamic_Plaquette_Holonomy_KRW5_Door1` | `SUPPORTED` | `Parity_3` (`6` plaquettes) & `XOR_2` (`1` plaquette): coherent walk keeps `max_log_hol = 0.0`, bounded Oplax RG stays inside envelope (`0.2535 <= 3.232957`, `0` twists), `KRW5` Door-1 adversarial walk spikes to `6.164145` with `4` broken twists. |

---

## 2. Part A & Part B Key Tables

### Part 1: Fourier / CF-CAPP vs. `Wall 1B-2` (`THR ∘ THR`)

| Case | $n$ | MultiDim Status | MultiDim Err | MultiDim Speedup | Orth-CF-DP Err | Orth-CF-DP Speedup | $\max \eta$ | $\max |\cos|$ |
|---|---:|---|---:|---:|---:|---:|---:|---:|
| `gain_low_rank_regular` | 18 | `SUB_2N_GAIN` | `0.000000` | `3.056x` | `0.095399` | `85.333x` | `0.4346` | `1.0000` |
| `gain_sylvester_orthogonal_s4` | 16 | `WALL_1B2_FOURIER_GRID_EXCEEDS_2N` | — | `0.220x` | `0.004746` | `25.600x` | `0.2500` | `0.0000` |
| `gain_sylvester_orthogonal_s8` | 16 | `WALL_1B2_FOURIER_GRID_EXCEEDS_2N` | — | `0.000x` | `0.003107` | `12.642x` | `0.2500` | `0.0000` |
| `fail_non_regular_superinc` | 16 | `WALL_1B2_FOURIER_GRID_EXCEEDS_2N` | — | `0.002x` | `0.233229` | `25.600x` | `0.8938` | `0.9983` |
| `fail_wall_1b2_dense_expander_s8` | 16 | `WALL_1B2_FOURIER_GRID_EXCEEDS_2N` | — | `0.000x` | `0.363911` | `12.642x` | `0.3452` | `0.9188` |
| `fail_wall_1b2_dense_expander_s12` | 16 | `WALL_1B2_FOURIER_GRID_EXCEEDS_2N` | — | `0.000x` | `0.388859` | `8.325x` | `0.3553` | `0.9205` |

### Part 3: Joint `PNP2 × PNP3` (`D_{x,E}` at $m = 12$, `row_defect`) & `GAP_2`

- `A_structured_tc0`: rank `2/64`, `BILINEAR_COMPRESS_FAST` (`46.222x`), `COMPRESSIBLE_DIRECT` ($K_{\mathrm{PF}}^t = 8$ bits).
- `B_sparse_local`: rank `2/64`, `BILINEAR_COMPRESS_FAST` (`52.148x`), `COMPRESSIBLE_DIRECT` ($K_{\mathrm{PF}}^t = 8$ bits).
- `C_spn_incompressible_wall1c`: rank `64/64`, `WALL_1C_FULL_RANK_BLOCKED`, `WALL_1C_INCOMPRESSIBLE` (`3.061x` shift-shared only).
- `D_spn_low_pkt_witness`: rank `63/64`, `WALL_1C_FULL_RANK_BLOCKED` for bilinear CAPP, yet **`PKT_DEOBFUSCATED_FAST`** ($K_{\mathrm{PF}}^t = 10$ bits, **`78.352x`** speedup on `row_defect`, **`97.939x`** on `none`, `0` missed faults).
- Kraft mass $Z_{\mathrm{marg}} = 0.875 \le 1.0$; `pK^t` SoI defect drops `5.25 -> 0.75` bits; `GAP_2` Murray–Williams `NQP` crossovers: `m* = 5584` ($\delta = 0.5$), `112` ($\delta = 0.8$), `None` (`STALL_AT_DELTA_EQ_1` at $\delta = 1.0$).

---

## 3. Rule 2 & Scope Boundaries

Finite logs here (`NEVER_CERTIFIED_BY_FINITE_LOGS`) establish concrete finite-scale separations and falsify naive universal claims, without proving asymptotic `P ≠ NP`, `NEXP ⊄ TC^0`, 4D continuum Yang–Mills existence, general infinite-dimensional Tomita–Takesaki, or any normative choice (`独 ⊭`).
