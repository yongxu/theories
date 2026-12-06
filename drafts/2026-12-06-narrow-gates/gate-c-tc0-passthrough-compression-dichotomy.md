# Gate C: Finite $n=12$ Centered SVD Spectrum, Smooth Accuracy Tradeoff, and Random-Restriction Probe

*Workstream `NG1` (Three Narrow Gates, Gate C), 6 December 2026. Lab: [`gate_c_tc0_dichotomy_lab.py`](../../experiments/narrow-gates-lab/gate_c_tc0_dichotomy_lab.py). Reuses circuit generators from [`tc0_real_kernel_capp_lab.py`](../../experiments/williams-tc0-capp-lab/tc0_real_kernel_capp_lab.py) read-only under `EXACT_LEAN=0`.*

**Status labels.** **`[Certificate]`**: exact rational Gaussian elimination (`exact_q_rank`) on $n=12$ split-half matrices (`2^{n/2} = 64`). **`[Empirical/Numeric]`**: floating-point $64 \times 64$ symmetric Jacobi SVD eigenvalues (`max_off <= 1e-9 * scale`), smooth sigmoid temperature sweep, and 64-trial random-restriction probe on the single random circuit tested per `W`. **`[Open]`**: finite $n=12$ contrasts within `TC^0` imply nothing asymptotic about `TC^0` vs. `P/poly` (`Rule 2`).

---

## 0. Executive Summary

Gate C removes DC-mean, floating-point roundoff, and unvalidated smoothing artefacts and compares structured $n=12$ threshold circuits against an unstructured 3-round S-box+carry+MAJ `TC^0` control:

1. **`[Certificate]` Exact $\mathbb{Q}$ Rank Sweep on `THR o THR` (`n=12, s=3, W=1..32`):** Using exact `Fraction` Gaussian elimination (`exact_q_rank`, avoiding $M^T M$ square-root roundoff noise near `~1e-8`), the exact algebraic rank on our seeded circuit samples rises non-monotonically across **`W = 1, 2, 4, 8, 12, 16, 32`**: **`29, 35, 60, 64, 53, 64, 59`**.
2. **`[Empirical/Numeric]` Centered SVD Separates Structural Rank-24 Variance (`MAJ_12` vs `Nonlinear_SPN_Carry_n12`):** Subtracting matrix mean `M_c = M - mean(M)` removes rank-1 DC bias:
   - `MAJ_12(d=1)`: `exact_q_rank = 7`, **`centered_rank_frob_5pct = 5`**, `centered_stable_rank = 2.1161`, **`centered_tail_energy_r24_pct = 0.0%`**.
   - `THR o THR (W=1..16)` and `Depth3_THR3_W4_s6_5`: `centered_rank_frob_5pct = 23..47`, `centered_stable_rank = 1.9899..3.5039`, and **`centered_tail_energy_r24_pct = 0.1251% .. 4.0913%`** (95.9%–99.9% of centered variance resides inside rank 24).
   - `Nonlinear_SPN_Carry_n12` (12-bit 3-round 4-bit S-box + carry + `MAJ`, also a shallow `TC^0` circuit): `exact_q_rank = 64`, **`centered_rank_frob_5pct = 55/64`**, **`centered_stable_rank = 16.544`**, and **`centered_tail_energy_r24_pct = 21.0702%`** (`centered_rel_frob_err_r24 = 0.459023`).
3. **`[Empirical/Numeric]` Smooth Sigmoid Accuracy-vs-Rank Tradeoff (`THR o THR`, `W=16`):** Normalizing gate margins by analytic uniform-input std (`sqrt(0.25 * sum w_i^2)`) confirms there is no free low-rank smoothing lunch: heavy blurring (`beta=0.5`) drops `centered_rank_frob_5pct` to `2` at **`l1_err = 0.479392`** (`threshold_agreement = 0.852051`), whereas faithful discrete approximation (`beta=20.0`, **`l1_err = 0.006321`**, **`agreement = 0.997559`**) drives **`centered_rank_frob_5pct` back up to `46 / 64`**.
4. **`[Empirical]` Uniform Structural Classifier (`FLAT_CENTERED_SVD` v `CONTRACTING_RR` v `RESIDUAL_HIGH_VARIANCE`):** Running the exact same 64-trial `p_keep=0.35` uniform-sample random-restriction probe across all 8 circuits (without peeking at `exact_prob` or claiming brute-matrix SVD speedups) places `MAJ_12` & `THR o THR (W=1)` in `FLAT_CENTERED_SVD`, **`Depth3_THR3_W4_s6_5` in `CONTRACTING_RR` (`rr_nonconst_frac = 0.5781 <= 0.65`)**, and larger `THR o THR` / `Nonlinear_SPN_Carry_n12` in `RESIDUAL_HIGH_VARIANCE`, where `Nonlinear_SPN_Carry_n12` exhibits **`rr_nonconst_frac = 0.9531`** and **`~5x–168x` larger rank-24 tail energy** (`21.07%`) than all tested depth-2/3 threshold circuits.

---

## 1. `[Empirical/Numeric]` Centered SVD & Uniform Random-Restriction Ledger (`results/gate_c_tc0_dichotomy.json`)

| Circuit Probe (`n=12`, `64x64`) | Structural Regime | `exact_q_rank` | `centered_rank_5%` | `centered_stable_rk` | `r=24` Tail Energy | `rr_nonconst` (`RR err`) |
|---|---|---:|---:|---:|---:|---|
| `MAJ_12(d=1)` | `FLAT_CENTERED_SVD` | `7` | **`5`** | `2.1161` | **`0.0%`** | `0.7500` (`0.004395`) |
| `THR_o_THR(n=12,s=3,W=1)` | `FLAT_CENTERED_SVD` | `29` | `23` | `3.2419` | `0.1251%` | `0.8125` (`0.005860`) |
| `Depth3_THR3_W4_s6_5` | `CONTRACTING_RR` | `36` | `28` | `2.2400` | `0.6644%` | **`0.5781`** (`0.060547`) |
| `THR_o_THR(n=12,s=3,W=2)` | `RESIDUAL_HIGH_VARIANCE` | `35` | `27` | `1.9899` | `0.4955%` | `0.8594` (`0.039063`) |
| `THR_o_THR(n=12,s=3,W=4)` | `RESIDUAL_HIGH_VARIANCE` | `60` | `44` | `2.6730` | `3.4732%` | `0.7500` (`0.008301`) |
| `THR_o_THR(n=12,s=3,W=8)` | `RESIDUAL_HIGH_VARIANCE` | `64` | `47` | `3.5039` | `4.0913%` | `0.8281` (`0.034668`) |
| `THR_o_THR(n=12,s=3,W=16)` | `RESIDUAL_HIGH_VARIANCE` | `64` | `47` | `2.8128` | `3.8077%` | `0.6875` (`0.040283`) |
| `Nonlinear_SPN_Carry_n12` | `RESIDUAL_HIGH_VARIANCE` | `64` | **`55`** | **`16.5440`** | **`21.0702%`** | **`0.9531`** (`0.022705`) |

### Smooth Sigmoid Accuracy-vs-Rank Tradeoff (`THR o THR`, `W=16`)

| Sigmoid `beta` | `l1_err_vs_discrete` | `threshold_agree@0.5` | `centered_rank_frob_5%` | `centered_stable_rk` | `r=24` Tail Energy |
|---:|---:|---:|---:|---:|---:|
| `0.5` | `0.479392` | `0.852051` | `2` | `1.9093` | `0.0%` |
| `2.0` | `0.303606` | `0.894043` | `7` | `1.9530` | `0.0005%` |
| `8.0` | `0.060722` | `0.977539` | `38` | `2.4284` | `1.1511%` |
| `20.0` | `0.006321` | `0.997559` | **`46`** | `2.7515` | `3.3221%` |

- **`[Open]` Strict Rule-2 Finite-Scale Scope:** Every 12-bit function lies trivially in `TC^0`, and `Nonlinear_SPN_Carry_n12` is itself a constant-depth 3-round S-box+carry+`MAJ` `TC^0` circuit. These measurements document **finite $64 \times 64$ split-half spectral concentration contrasts inside `TC^0`** (`0%..4.09%` rank-24 tail energy on tested threshold circuits vs `21.07%` on carry-SPN) — they make zero asymptotic `TC^0` vs. `P/poly` separation claim and claim no online algorithmic CAPP speedup from offline matrix SVD.

---

## 2. Reproduction (`EXACT_LEAN=0`)

- `python3 -B -O experiments/narrow-gates-lab/gate_c_tc0_dichotomy_lab.py` → [`results/gate_c_tc0_dichotomy.json`](../../experiments/narrow-gates-lab/results/gate_c_tc0_dichotomy.json)
