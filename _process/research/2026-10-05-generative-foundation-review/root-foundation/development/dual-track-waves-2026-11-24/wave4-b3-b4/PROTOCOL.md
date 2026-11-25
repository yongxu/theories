# Prospective Verification Protocol — Track B3 Exact DE/LDL & BBP Endpoint Study

*AI-written (Wave 4, 25 November 2026). Locked **before** generating `predictions.json` or running `b3_de_ldl_check.py evaluate`. Local MacBook CPU only, `< 15.0s` runtime cap (Rule 7, zero external calls).*

## 1. Fixed Parameters & Seeds

- **Master RNG seed:** `20261125` (`random.Random` pure Python stdlib).
- **Signal parameters:** $\lambda = 3.0$, $\sigma^2 = 1.0$, midpoint $B_n = \lfloor n/2 + b\sqrt{n} \rfloor$, $b \in \{-1.0, -0.5, 0.0, 0.5, 1.0\}$, latch condition $w_v^2 \ge 3 w_u^2$ on the top eigenvector of $S_t$.

## 2. Pre-Registered Workloads & Pass Thresholds

1. **Workload 1 — Exact Dense Householder/Jacobi vs Woodbury–QR–LDL Cross-Check (`exactness`):**
   - $n = 256, d = 16$ ($\gamma = 1/16, m = 14$), `80` independent sample matrices across $b \in \{-1.0, -0.5, 0.0, 0.5, 1.0\}$ (`16` per $b$).
   - **Check:** Dense $16 \times 16$ `jacobi_top_eigvec` vs exact Householder tridiagonalization of $Y_\perp^\top Y_\perp$ + $LDL^\top$ + $2 \times 2$ Woodbury–Schur solver on the **exact same matrix $X^{(t)}$**.
   - **Pre-registered pass criterion:** `max_eigval_err < 1e-9` AND `latch_mismatches == 0`.
2. **Workload 2 — Regime A Scaling ($\gamma = 1/16$, $O(d)$ Dumitriu–Edelman + $LDL^\top$ + Woodbury):**
   - Grid: $n \in \{256, 512, 2048\}$ ($d \in \{16, 32, 128\}$), `400` independent trials per $(n, b)$ point ($15$ grid points).
   - **Pre-registered check:** At $n = 2048, d = 128$ across all $5$ values of $b$, compare observed empirical endpoint latch probability $\hat{p}$ (with Wilson / normal binomial tolerance at $\alpha = 0.01$ simultaneous across 5 points: half-width $z_{0.999} \sqrt{0.25 / 400} \approx 0.082$) against `G2D_BBP`, raw `G2D`, and naive `G1D`:
     - `G2D_BBP` must match all $5$ points at $n = 2048$ within binomial sampling error ($\max_b |\hat{p} - p_{\text{G2D-BBP}}| \le 0.085$), AND achieve strictly lower RMSE across all 5 points than naive `G1D` (rejecting `G1D`).
3. **Workload 3 — High-$\gamma$ Regime C Contrast ($\gamma = 1/4$, $n = 1024, d = 256$):**
   - `400` independent trials per $b \in \{-1.0, -0.5, 0.0, 0.5, 1.0\}$.
   - **Pre-registered diagnostic:** Record empirical endpoint $\hat{p}$, `G2D_BBP`, `G2D`, and `G1D`, testing whether $\Delta \sigma_c^2 = \frac{\gamma \sigma^2 (\sigma^2 + \lambda/2)^2}{\ell^2 - \gamma}$ ($\Delta \sigma_\Delta^2 = 4 \Delta \sigma_c^2$) reduces prediction error vs `G1D` and `G2D` at $\gamma = 1/4$ (reported honestly even if finite-$n$ corrections leave residual gap).
4. **CPU & Gate Discipline:**
   - Total CPU time for `evaluate` strictly `< 15.0s`.
   - Single-read SHA-256 lock on `predictions.json` raising `ValueError("Prediction SHA mismatch")` under `-O` (`python3 -B -O`).
   - Zero modifications to `PROTOCOL.md` or `predictions.json` after `evaluate` runs.
