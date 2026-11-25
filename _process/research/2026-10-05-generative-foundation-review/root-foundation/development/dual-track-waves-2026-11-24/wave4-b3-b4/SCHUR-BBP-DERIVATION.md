# Analytic Schur–Woodbury & BBP Cone Derivation for Track B3

*AI-written (Wave 4, 25 November 2026). Analytical RMT companion to `MovingFeatureCone.lean` (`Wave 4`) and prospective verification script `b3_de_ldl_check.py`. Nothing pushed or sent out (Rule 7).*

## 1. Epistemic Boundaries (`AGENTS.md` Rules 1 & 2)

- **Proved in Lean (`MovingFeatureCone.lean`, `v4.30.0-rc2`):**
  - Exact arbitrary-$\tau$ $2 \times 2$ cone equivalence `eig2x2_cone_tau_iff` and $\tau = 3$ latch–cone specialization `eig2x2_latch3_iff_cone` / `top_cone_iff`: $w_v^2 \ge 3 w_u^2 \iff M_{11} - M_{00} \ge \frac{2}{\sqrt{3}}|M_{01}|$.
  - Exact block Schur complement (`schur_block_reduction`), algebraic QR–Woodbury–Schur eigenpair reduction `schur_woodbury_qr_reduction` (proving the exact eigenpair equation $M_{\text{eff}}(\lambda) x = \lambda x$ with $M_{\text{eff}}(\lambda) = \frac{1}{n} R_q^\top (I_2 - \frac{1}{n} H(\lambda))^{-1} R_q$ for arbitrary finite matrices with supplied inverses; the $O(d)$ per-trial-eigenvalue runtime belongs to the Python tridiagonal LDL evaluator, and selecting the largest eigenvalue is a separate top-root premise), effective latch-3 cone reduction (`schur_effective_latch3_iff_cone`, which takes that top-root and positive-discriminant premise explicitly), and bounded-perturbation stability (`schur_perturbation_cone_stability`).
  - Rolling path decomposition (`fp_sandwich`, `intra_boundary_or_osc`), `AlignmentReals` delay headroom bridges, and Wave 2 two-stage rotation-relapse sign flip (`two_stage_rotation_relapse`).
- **Derived Analytically Here (Not Formalized in Lean):**
  - High-dimensional Marchenko–Pastur / BBP asymptotic effective cone fluctuations `G2D_BBP` under independent-window sampling as $n, m \to \infty$ with $m / n \to \gamma \in (0, 1)$ and $\ell = \frac{\lambda}{2\sigma^2} > \sqrt{\gamma}$.
- **Tested Prospectively in Python (`b3_de_ldl_check.py`):**
  - Exact finite-sample Householder–Woodbury–LDL equivalence against dense symmetric Jacobi on $d = 16, n = 256$, and sub-15s $O(d)$ Dumitriu–Edelman/LDL independent-window endpoint tests up to $n = 2048, d = 128$ ($\gamma = 1/16$) and $n = 1024, d = 256$ ($\gamma = 1/4$).

---

## 2. Exact $O(d)$ QR–Woodbury–Schur Factorization

Partition $X^{(t)} = [X_{\text{sig}},\, X_\perp] \in \mathbb{R}^{n \times (2 + m)}$ ($m = d - 2$) for the independent window with $n - t$ pre-change rows $\mathcal{N}(0, \operatorname{diag}(\lambda + \sigma^2, \sigma^2, \dots, \sigma^2))$ and $t$ post-change rows $\mathcal{N}(0, \operatorname{diag}(\sigma^2, \lambda + \sigma^2, \sigma^2, \dots, \sigma^2))$. Taking a thin QR factorization $X_{\text{sig}} = Q_1 R_q$ with $Q = [Q_1, Q_2] \in O(n)$ ($Q_1 \in \mathbb{R}^{n \times 2}$, $R_q \in \mathbb{R}^{2 \times 2}$ upper triangular) and setting $G := Q_1^\top X_\perp \in \mathbb{R}^{2 \times m}$ and $Y_\perp := Q_2^\top X_\perp \in \mathbb{R}^{(n-2) \times m}$ gives:
$$S_t = \frac{1}{n} X^{(t)\top} X^{(t)} = \begin{pmatrix} \frac{1}{n} R_q^\top R_q & \frac{1}{n} R_q^\top G \\ \frac{1}{n} G^\top R_q & T_\perp + \frac{1}{n} G^\top G \end{pmatrix}, \qquad T_\perp := \frac{1}{n} Y_\perp^\top Y_\perp \in \mathbb{R}^{m \times m}.$$

Because $Y_\perp \sim \mathcal{N}(0, \sigma^2)^{(n-2) \times m}$ is independent of $(R_q, G)$ and $O(m)$-invariant on the right, applying the Householder tridiagonalization $V_1 \in O(m)$ of $T_\perp$ leaves the top $2$ signal eigenvector coordinates $(x_0, x_1)$ invariant, maps $G \mapsto G V_1^\top \stackrel{d}{=} G$, and distributes $T_\perp$ identically to the Dumitriu–Edelman $\beta = 1$ Laguerre matrix:
$$T_{\text{DE}} = \frac{\sigma^2}{n} B B^\top, \qquad B_{ii} \sim \chi_{n - 2 - i}\ (0 \le i < m), \qquad B_{i+1, i} \sim \chi_{m - 1 - i}\ (0 \le i < m - 1).$$

For any $\lambda > \lambda_{\max}(S_t) \ge \lambda_{\max}(T_\perp)$, solving $(\lambda I_m - T_\perp) u_a = g_a$ ($a \in \{0, 1\}$) via an $O(m)$ tridiagonal $LDL^\top$ factorization verifies $\lambda > \lambda_{\max}(T_\perp)$ exactly whenever all $m$ pivots of $\lambda I_m - T_\perp$ are strictly positive (`neg_pivots == 0`). Setting $H(\lambda) := G (\lambda I_m - T_\perp)^{-1} G^\top \in \mathbb{R}^{2 \times 2}$ and $W(\lambda) := (I_2 - \frac{1}{n} H(\lambda))^{-1}$, `Becoming.MovingFeatureCone.schur_woodbury_qr_reduction` establishes the exact algebraic eigenpair equation $M_{\text{eff}}(\lambda) x = \lambda x$ with $M_{\text{eff}}(\lambda) = \frac{1}{n} R_q^\top W(\lambda) R_q$ (for any eigenpair $(\lambda, (x, y))$ with supplied inverses $(\lambda I_m - T_\perp)^{-1}$ and $W(\lambda)$; the $O(d)$ per-trial-eigenvalue runtime belongs to the Python tridiagonal $LDL^\top$ evaluator). Selecting the largest eigenvalue $\lambda_1 = \lambda_{\max}(M_{\text{eff}}(\lambda_1))$ is a separate top-root premise (taken explicitly by `Becoming.MovingFeatureCone.schur_effective_latch3_iff_cone`), under which any nonzero top signal eigenvector $(x_0, x_1)$ with positive discriminant satisfies $x_1^2 \ge 3 x_0^2 \iff (M_{\text{eff}})_{11} - (M_{\text{eff}})_{00} \ge \frac{2}{\sqrt{3}} |(M_{\text{eff}})_{01}|$.

---

## 3. Midpoint BBP Location and Schur Variance Increment

Let $t = \lfloor n/2 + b\sqrt{n} \rfloor$, so $s = t/n = \frac{1}{2} + \frac{b}{\sqrt{n}} + O(n^{-1})$, and let $\ell := \frac{\lambda}{2\sigma^2} > \sqrt{\gamma}$ ($m/n \to \gamma < 1$).

1. **Mean signal matrix & BBP spike:** $\mathbb{E}[A_t] = \sigma^2 (1 + \ell) I_2 + O(n^{-1/2}) \operatorname{diag}(-\lambda, +\lambda)$, with bulk edge $\lambda_+ = \sigma^2(1 + \sqrt{\gamma})^2$ and BBP spike limit
   $$\lambda_{\text{BBP}} = \sigma^2 (1 + \ell)\left(1 + \frac{\gamma}{\ell}\right) = \left(\sigma^2 + \frac{\lambda}{2}\right)\left(1 + \frac{\gamma}{\ell}\right).$$
   At normalized coordinate $z = \lambda_{\text{BBP}} / \sigma^2 = \frac{(\ell + 1)(\ell + \gamma)}{\ell}$, the Stieltjes transform $\tilde{m}(z) = \frac{1}{m}\operatorname{Tr}(z I_m - \frac{1}{n\sigma^2} Y_\perp^\top Y_\perp)^{-1}$ solves $\gamma z \tilde{m}^2 - (z - 1 + \gamma)\tilde{m} + 1 = 0$ with exact root $\tilde{m}(\lambda_{\text{BBP}}) = \frac{1}{\ell + \gamma}$, matching $\sigma^2 \gamma \tilde{m}(\lambda_{\text{BBP}}) = \frac{\gamma}{\ell + \gamma}$ so $(1 - \sigma^2 \gamma \tilde{m})^{-1} = 1 + \frac{\gamma}{\ell}$.
2. **Baseline $2 \times 2$ Gaussian fluctuation variance (at $\gamma = 0$):**
   $$\mu_\Delta = 2 \lambda b, \qquad \sigma_{\Delta, 0}^2 = 2(\lambda + \sigma^2)^2 + 2\sigma^4, \qquad \sigma_{c, 0}^2 = \sigma^2 (\lambda + \sigma^2).$$
3. **First-order Schur variance correction (`G2D_BBP`):**
   Expanding $M_{\text{eff}}(\lambda) / (1 + \gamma/\ell) = A_t + \frac{\ell + \gamma}{\ell} (\sigma^2 + \frac{\lambda}{2}) (\frac{1}{n} H(\lambda_{\text{BBP}}) - \frac{\gamma}{\ell + \gamma} I_2) + o(n^{-1/2})$ and differentiating the MP equation at $\tilde{m}_1 = \frac{1}{\ell + \gamma}$ yields
   $$-\sigma^4 \gamma \tilde{m}'(\lambda_{\text{BBP}}) = \frac{\gamma \sigma^2 \ell^2}{(\ell + \gamma)^2 (\ell^2 - \gamma)}.$$
   By independence of the rows $g_0, g_1 \sim \mathcal{N}(0, \sigma^2 I_m)$ of $G$:
   $$\Delta \sigma_c^2 = \frac{\gamma \sigma^2 (\sigma^2 + \lambda/2)^2}{\ell^2 - \gamma}, \qquad \Delta \sigma_\Delta^2 = 4\,\Delta \sigma_c^2,$$
   giving the BBP-corrected $2\times 2$ cone prediction:
   $$p_{\text{G2D-BBP}}(b) = \mathbb{P}\!\left(Z_\Delta \sqrt{\sigma_{\Delta, 0}^2 + 4\,\Delta \sigma_c^2} + \mu_{\text{exact}} \ge \frac{2}{\sqrt{3}}\left|Z_c \sqrt{\sigma_{c, 0}^2 + \Delta \sigma_c^2}\right|\right), \quad Z_\Delta, Z_c \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1).$$
   For $\gamma = 1/16, \lambda = 3, \sigma^2 = 1$ ($\ell = 1.5$): $\Delta \sigma_c^2 = \frac{2.5}{14} \approx 0.1786$ (`sig_c^2`: $4 \to 4.1786$, `sig_Delta^2`: $34 \to 34.7143$, nearly indistinguishable from `G2D` at small $\gamma$). For $\gamma = 1/4$ ($\ell = 1.5$): $\Delta \sigma_c^2 = 0.78125$ (`sig_c^2`: $4 \to 4.78125$, `sig_Delta^2`: $34 \to 37.125$).
