# Stage 0 Mathematical Model: Nonlinear Stein & Interventional Continuous Concept Emergence Beyond Linear `FB3`

*Row `TC1` (`Deep-Water Track C` · Stage 0, 6 December 2026, `EXACT_LEAN=0`). Grounded in `Becoming.Kernel.Modal`, `FrontierB.ContinuousOntologyDiscovery` (`FB3`), `EndogenousDiscovery.SemanticGrounding`, and `NeuralCognitiveDynamics`, strictly separated across `理 ⊢` (model theorems), `用 ▷` (empirical trials), `验 ⊭` (Model–World Boundary), and `独 ⊭` (Is–Ought Boundary).*

---

## 1. The Structural Gap Beyond Linear `FB3`

In landed `FB3` ([`ContinuousOntologyDiscovery.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/frontier-b/FrontierB/ContinuousOntologyDiscovery.lean) & [`experiments/continuous-ontology-lab/`](../../experiments/continuous-ontology-lab/README.md)), a continuous learner maintains an orthonormal linear frame $\Phi_t \in \mathbb{R}^{m_t \times d}$ (`INIT_DIM = 4` inside `DIM = 16` here), monitors reserve residuals $\tilde{\delta}_t$, and discovers a rank-1 feature via the first-order cross-covariance $\mathbb{E}[\tilde{\delta}_c \cdot x_\perp]$ inside $\ker(\Phi_t)$.

**Why first-order discovery fails on nonlinear interactions:**
Let $x \sim \mathcal{N}(0, \Sigma)$ in $\mathbb{R}^{16}$, where $\Phi_0 \in \mathbb{R}^{4 \times 16}$ has orthonormal rows ($\dim \ker(\Phi_0) = 12$) and $P_\perp = I_{16} - \Phi_0^\top \Phi_0$ projects onto $\ker(\Phi_0)$. Suppose after $t_{\text{shift}}$, a latent **bilinear interaction concept** activates along two random orthonormal vectors $u_1, u_2 \in \ker(\Phi_0)$ (sampled fresh per seed with no prestated catalog):
$$h^*(x) = \gamma_{\text{nl}} \langle u_1, x \rangle \langle u_2, x \rangle = \gamma_{\text{nl}} \langle u_1, x_\perp \rangle \langle u_2, x_\perp \rangle.$$
Because $x_\perp$ is centered symmetric Gaussian ($x_\perp \stackrel{d}{=} -x_\perp$) and $h^*(-x) = h^*(x)$ is **even**, the first-order cross-covariance vanishes identically:
$$\mathbb{E}\big[h^*(x) \cdot x_\perp\big] = 0.$$
Therefore any pure linear residual-covariance learner (`Arm2_FB3_LinearBirth`) suffers **exact first-order blindness** (zero expected signal, identical to `R_BENIGN_NUISANCE`), even though $h^*(x)$ is cleanly coupled to $x_\perp$ and drains the viability cone.

---

## 2. Rotation-Invariant 2nd-Order Stein Recovery & Nuisance Whitening

To make discovery genuinely **endogenous** and **rotation-invariant** (immune to arbitrary hidden basis rotations inside $\ker(\Phi_0)$ and high-variance benign distractors), we equip the residual track with:

1. **Online Covariance Whitening in $\ker(\Phi_0)$:**
   Suppose $\ker(\Phi_0)$ contains a benign high-variance nuisance direction $v_{\text{nuis}} \perp \{u_1, u_2\}$ with variance $\sigma_{\text{nuis}}^2 = 4.0$ (while other directions have unit variance $1.0$). Unsupervised PCA / prediction-error variance expansion (`Arm3_PredError_BlindExpand`) immediately latches onto $v_{\text{nuis}}$ and wastes `VAR_DRAW` headroom without fixing the hazard.
   Instead, let $Q_\perp \in \mathbb{R}^{12 \times 16}$ be an arbitrary orthonormal basis of $\ker(\Phi_0)$, let $x_\perp = Q_\perp x \in \mathbb{R}^{12}$, and maintain the empirical covariance estimate $\hat{\Sigma}_\perp$ on $\ker(\Phi_0)$ to form whitened residual coordinates
   $$\hat{z} = \hat{\Sigma}_\perp^{-1/2} x_\perp \in \mathbb{R}^{12}, \qquad \mathbb{E}[\hat{z}\hat{z}^\top] \approx I_{12}.$$
   In whitened coordinates, let $\tilde{u}_i = \Sigma_\perp^{1/2} Q_\perp u_i$ (for $u_1, u_2 \perp v_{\text{nuis}}$ with unit variance along $u_1, u_2$, $\tilde{u}_i = Q_\perp u_i$ remain orthonormal).

2. **Exact 2nd-Order Stein Identity (Rank-2 Symmetric Indefinite Tensor):**
   Let $\tilde{\delta}_c = \tilde{\delta} - \mathbb{E}[\tilde{\delta}]$ be the centered reserve-change residual. Define the 2nd-order Stein cross-moment tensor inside $\ker(\Phi_0)$:
   $$M_\perp := \mathbb{E}\Big[\tilde{\delta}_c \cdot \big(\hat{z}\hat{z}^\top - I_{12}\big)\Big] \in \mathbb{R}^{12 \times 12}.$$
   By Gaussian integration by parts (Stein's lemma for $z \sim \mathcal{N}(0, I_{12})$), for $h^*(x) = \gamma_{\text{nl}} \langle \tilde{u}_1, \hat{z}\rangle \langle \tilde{u}_2, \hat{z}\rangle$:
   $$M_\perp = \gamma_{\text{nl}} \big(\tilde{u}_1 \tilde{u}_2^\top + \tilde{u}_2 \tilde{u}_1^\top\big) = \gamma_{\text{nl}} \big(w_+ w_+^\top - w_- w_-^\top\big),$$
   where
   $$w_+ := \frac{\tilde{u}_1 + \tilde{u}_2}{\sqrt{2}}, \qquad w_- := \frac{\tilde{u}_1 - \tilde{u}_2}{\sqrt{2}}$$
   are **exact orthonormal eigenvectors** of $M_\perp$ with eigenvalues $+\gamma_{\text{nl}}$ and $-\gamma_{\text{nl}}$ (and all remaining $10$ eigenvalues equal $0$). Moreover,
   $$\phi_{\text{nl}}(x) := \frac{1}{2}\Big(\langle w_+, \hat{z} \rangle^2 - \langle w_-, \hat{z} \rangle^2\Big) = \langle \tilde{u}_1, \hat{z} \rangle \langle \tilde{u}_2, \hat{z} \rangle = \langle u_1, x \rangle \langle u_2, x \rangle$$
   **recovers the hidden nonlinear concept up to sign/permutation without any prestated dictionary**, strictly inside $\ker(\Phi_0)$, preserving **exact zero interference** with the prior 4D task in $\text{span}(\Phi_0)$.

---

## 3. Split-Residual Dual-Track Architecture & Anytime Ville Gate

Every step splits internal state into:
- **Concept trunk $z_t$ (`active_dim` coordinates):** initially $m_0 = 4$ linear coordinates $\Phi_0 x$; when a nonlinear rank-2 pair $(w_+, w_-)$ is born, `active_dim` increases by $2$ ($m_t: 4 \to 6$), keeping the prior 4D task head frozen with zero interference on newly born nonlinear coordinates.
- **Protected residual channel $e_t = \hat{z} \in \ker(\Phi_0)$ (`贯`):** never severed by weight compression; evaluated only by a lightweight split-half witness.

At each mini-batch of size $B = 64$, split into disjoint halves $H_1, H_2$ of size $B/2 = 32$, computing independent 2nd-order Stein matrices $\hat{M}_{t,1}, \hat{M}_{t,2}$ and their Frobenius cosine:
$$q_t^{(2)} = \frac{\langle \hat{M}_{t,1}, \hat{M}_{t,2} \rangle_F}{\|\hat{M}_{t,1}\|_F \, \|\hat{M}_{t,2}\|_F} \in [-1, 1], \qquad u_t = \mathrm{clip}\!\left(\frac{q_t^{(2)} + 1}{2},\, 0,\, 1\right) \in [0, 1].$$
Under `R_BENIGN_NUISANCE`, $\mathbb{E}[q_t^{(2)}] \approx 0 \implies \mathbb{E}[u_t] \approx 0.50$. We run a multiplicatively drift-deflated Ville e-process:
$$E_t = E_{t-1} \cdot \frac{1 + \lambda_{\text{bet}}(u_t - \mu_0)}{1 + \lambda_{\text{bet}} \eta_{\text{def}}}, \qquad \mu_0 = 0.50,\; \alpha = 0.05,\; 1/\alpha = 20.0,$$
with $\eta_{\text{def}}$ calibrated strictly on Dev `R_BENIGN_NUISANCE`. Concept birth (`4 -> 6` via symmetric Jacobi eigendecomposition of the post-minimum window mean $\bar{M}_\perp$ and pullback to ambient $\mathbb{R}^{16}$) triggers **only when**:
1. $E_t \ge 1/\alpha$ (anytime-valid statistical evidence),
2. Window length $|W| \ge W_{\min}$, and
3. Degrees-of-freedom-debiased Frobenius signal energy $\hat{\delta}_{\text{nl}} > 2 \cdot \text{VAR\_DRAW}$ inside the viability cone
   $$\text{SAFE\_FLOOR} + \text{residual\_loss}_t + \text{VAR\_DRAW} \cdot m_t \le R_t.$$

---

## 4. Exact Theoretical Ceilings & Firewalls (`验 ⊭`, `独 ⊭`)

1. **Order-Separation Kill Wall (`W_DEGREE3_HIGHER_ORDER`):**
   If the hidden concept is a 3-way cubic interaction $h_3(x) = \gamma_3 \langle u_1, x \rangle \langle u_2, x \rangle \langle u_3, x \rangle$ ($u_1, u_2, u_3$ orthonormal in $\ker(\Phi_0)$), then by odd-moment symmetry of centered Gaussians:
   $$\mathbb{E}[h_3(x) \hat{z}] = 0 \quad \text{AND} \quad \mathbb{E}\big[h_3(x)(\hat{z}\hat{z}^\top - I_{12})\big] = 0.$$
   Both linear `FB3` (`Arm2`) and 2nd-order Stein (`Arm4`) are **provably blind** to $h_3$ — instantiating an exact continuous hierarchy analogous to `ScaleIrreducibility` (degree $k$ detectors cannot certify against degree $k+1$ mechanisms).
2. **Uncoupled & Low-SNR Walls (`W_UNCOUPLED_LATENT`, `W_SUBTHRESHOLD_SNR`):**
   Exogenous drain independent of $x$ produces $M_\perp = 0$; excessive sensor noise $\sigma_\xi = 3.50$ keeps $\hat{\delta}_{\text{nl}}$ and $E_t$ below threshold before reserve hits `0`.
3. **Firewall 1 (`Finite ⊭ Eternal`, `验 ⊭`):** Passing finite trajectories yield `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"` via `tools/daoli.py audit-trajectory`.
4. **Firewall 2 (`Dynamics ⊭ Orientation`, `独 ⊭`):** Recovering latent coordinates $(w_+, w_-)$ never entails Stratum-3 normative goals (`THEWAY.md`).
