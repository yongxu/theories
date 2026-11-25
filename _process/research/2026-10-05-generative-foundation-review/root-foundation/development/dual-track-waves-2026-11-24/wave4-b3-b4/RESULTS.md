# Prospective Verification Results — Track B3 DE/LDL & BBP Endpoint Study

*AI-written (Wave 4, 25 November 2026). Executed strictly under locked [`PROTOCOL.md`](PROTOCOL.md) (`prediction_sha256=332915a75d749c7f18a2238d8f0ff3ab4d264607ae0b5a10d3654a6bb02f4614`) with `PYTHONDONTWRITEBYTECODE=1 python3 -B` on local MacBook CPU (Rule 7). Zero edits to `PROTOCOL.md` or `predictions.json` post-prediction.*

## 1. Execution & Integrity Summary

- **Pre-registered script:** [`b3_de_ldl_check.py`](b3_de_ldl_check.py) (pure Python stdlib, `0` bare `assert`s).
- **Locked prediction SHA-256:** `332915a75d749c7f18a2238d8f0ff3ab4d264607ae0b5a10d3654a6bb02f4614` (`predictions.json`).
- **Negative `-O` SHA-gate test:** Passed (`python3 -B -O ... evaluate --prediction-sha deadbeef` exited code `1` raising `ValueError: Prediction SHA mismatch`).
- **Runtime:** `elapsed_cpu_sec = 11.191s` (`< 15.0s` cap: **PASS**), `elapsed_wall_sec = 12.332s`.
- **Overall pre-registered outcome (`all_pre_registered_passed`):** **`True`**.

---

## 2. Workload 1 — Dense Jacobi vs Exact Householder–QR–Woodbury–LDL (`exactness`)

- **Configuration:** $n = 256$, $d = 16$ ($\gamma = 1/16, m = 14$), `80` independent sample matrices (`16` per $b \in \{-1.0, -0.5, 0.0, 0.5, 1.0\}$), both solvers run on identical $X^{(t)}$.
- **Result:**
  - `max_eigval_err`: **`7.954e-11`** (`< 1e-9`: **PASS**)
  - `latch_mismatches`: **`0`** (`0 / 80`: **PASS**)

---

## 3. Workload 2 — Regime A Scaling ($\gamma = 1/16$, 400 trials per point)

### Endpoint Check at $n = 2048, d = 128$

- `rmse_G1D`: **`0.0844`**
- `rmse_G2D`: **`0.0194`**
- `rmse_G2D_BBP`: **`0.0215`**
- `max_abs_err_G2D_BBP`: **`0.0365`** ($\le 0.085$ simultaneous binomial bound: **PASS**; `rmse_G2D_BBP < rmse_G1D`: **PASS**)

At $\gamma = 1/16$, $\Delta \sigma_c^2 = 2.5/14 \approx 0.1786$ shifts predicted probabilities by at most `0.0045` vs `G2D` (well below single-point binomial SE `0.014–0.024`), while both `2×2` cone curves cut RMSE roughly `4×` relative to `G1D`.

### Full 15-Point Grid ($\gamma = 1/16$)

| $n$ | $d$ | $b$ | $B_n$ | $\hat{p}$ (`latched/400`) | `G1D` | `G2D` | `G2D_BBP` | $\hat{p} - \text{BBP}$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 256 | 16 | -1.0 | 112 | 0.0750 (`30/400`) | 0.1517 | 0.0951 | 0.0964 | -0.0214 |
| 256 | 16 | -0.5 | 120 | 0.2100 (`84/400`) | 0.3035 | 0.2098 | 0.2104 | -0.0004 |
| 256 | 16 | 0.0 | 128 | 0.3425 (`137/400`) | 0.5000 | 0.3800 | 0.3787 | -0.0362 |
| 256 | 16 | 0.5 | 136 | 0.5650 (`226/400`) | 0.6965 | 0.5774 | 0.5739 | -0.0089 |
| 256 | 16 | 1.0 | 144 | 0.7700 (`308/400`) | 0.8483 | 0.7564 | 0.7519 | +0.0181 |
| 512 | 32 | -1.0 | 233 | 0.0900 (`36/400`) | 0.1478 | 0.0923 | 0.0936 | -0.0036 |
| 512 | 32 | -0.5 | 244 | 0.1975 (`79/400`) | 0.2926 | 0.2011 | 0.2018 | -0.0043 |
| 512 | 32 | 0.0 | 256 | 0.3675 (`147/400`) | 0.5000 | 0.3800 | 0.3787 | -0.0112 |
| 512 | 32 | 0.5 | 267 | 0.5700 (`228/400`) | 0.6915 | 0.5719 | 0.5685 | +0.0015 |
| 512 | 32 | 1.0 | 278 | 0.7725 (`309/400`) | 0.8415 | 0.7476 | 0.7432 | +0.0293 |
| 2048 | 128 | -1.0 | 978 | 0.0825 (`33/400`) | 0.1478 | 0.0923 | 0.0936 | -0.0111 |
| 2048 | 128 | -0.5 | 1001 | 0.2275 (`91/400`) | 0.3005 | 0.2074 | 0.2080 | +0.0195 |
| 2048 | 128 | 0.0 | 1024 | 0.3875 (`155/400`) | 0.5000 | 0.3800 | 0.3787 | +0.0088 |
| 2048 | 128 | 0.5 | 1046 | 0.6050 (`242/400`) | 0.6915 | 0.5719 | 0.5685 | +0.0365 |
| 2048 | 128 | 1.0 | 1069 | 0.7700 (`308/400`) | 0.8469 | 0.7546 | 0.7501 | +0.0199 |

---

## 4. Workload 3 — High-$\gamma$ Regime C Contrast ($\gamma = 1/4, n = 1024, d = 256$, 400 trials per point)

At $\gamma = 1/4$, $\Delta \sigma_c^2 = 0.78125$ (`sig_c^2`: $4 \to 4.78125$, `sig_Delta^2`: $34 \to 37.125$) measurably improves calibration over both `G1D` and zero-dimension `G2D`:

- `rmse_G1D`: **`0.1083`**
- `rmse_G2D`: **`0.0171`**
- `rmse_G2D_BBP`: **`0.0087`** (`bbp_improves_over_G2D = True`, `bbp_improves_over_G1D = True`, cutting RMSE by ~`50%` vs `G2D` and `>12×` vs `G1D`)
- `max_abs_err_G2D_BBP`: **`0.0169`**

| $b$ | $B_n$ | $\hat{p}$ (`latched/400`) | `G1D` | `G2D` | `G2D_BBP` | $\hat{p} - \text{G2D}$ | $\hat{p} - \text{BBP}$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| -1.0 | 480 | 0.1175 (`47/400`) | 0.1517 | 0.0951 | 0.1006 | +0.0224 | +0.0169 |
| -0.5 | 496 | 0.2125 (`85/400`) | 0.3035 | 0.2098 | 0.2125 | +0.0027 | +0.0000 |
| 0.0 | 512 | 0.3700 (`148/400`) | 0.5000 | 0.3800 | 0.3750 | -0.0100 | -0.0050 |
| 0.5 | 528 | 0.5550 (`222/400`) | 0.6965 | 0.5774 | 0.5633 | -0.0224 | -0.0083 |
| 1.0 | 544 | 0.7375 (`295/400`) | 0.8483 | 0.7564 | 0.7377 | -0.0189 | -0.0002 |
