# Pre-Registered Experimental Design: Transition-Gluing Split, Stabilization Illusion, Codimension Routing, and Pinch-Off Walls (`LAB-TGS-v1`)

**Protocol Version:** `LAB-TGS-v1`  
**Certification Policy:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (Rule 2: finite runs can falsify or corroborate under stated premises; they never certify arbitrary unseen systems).  
**Compute Budget:** Pure CPU NumPy / PyTorch (`torch.set_num_threads(2)`, `$0` paid compute, target total wall-clock `< 60s`).  
**Pre-Registration Discipline:** This document (`DESIGN.md`) is written and SHA-256 hashed **before** running `run_lab.py` on any held-out seeds (`60001..60012`, `61001..61008`, `62001..62008`). Dev calibration prior to freeze used disjoint seeds `101..103`. All pre-registered quantitative criteria, statistical tests, and falsifier conditions below are frozen; every `PASS` and `DEFEATED` verdict will be reported verbatim in `RESULTS.md` and `RESULTS.json`.

---

## 1. Experiment 1 — Transition-Gluing Split & Paired Opposite-Orientation Commutator Probe

### Setup & Exact State-Level Bijection
- **Manifold & Coordinate Mixing:** Ambient state space $\mathbb{R}^8$. For each seed, draw a fresh orthogonal mixing matrix $Q \in O(8)$ (`QR` of standard normal matrix) so the underlying canonical coordinates $z = x Q$ are unknown to all probes.
- **Two Continuous Nonlinear Flows ($F_A$ integrable vs. $F_B$ twisted):**
  Under control direction $u = (u_1, u_2) \in \mathbb{R}^2$, canonical velocities are:
  $$\dot{z}_0 = u_1, \quad \dot{z}_1 = u_2, \quad \dot{z}_2 = \frac{\omega}{2}\,\mathrm{sech}^2(z_0 z_1)\,\big(s_{\text{glue}} u_1 z_1 + u_2 z_0\big),$$
  $$\dot{z}_3 = 0.3\sin(z_0) u_1 + 0.3\sin(z_1) u_2, \quad \dot{z}_4 = 0.2\tanh(z_2)(u_1 + u_2), \quad \dot{z}_{5:8} = 0,$$
  with $\omega = 2.5$, integrated via 4th-order Runge–Kutta (`RK4`) with step $\epsilon = 0.22$.
  - **System A (`s_glue = +1`):** Fiber $\dot{z}_2$ is the exact differential of $\phi(z_0, z_1) = \frac{\omega}{2}\tanh(z_0 z_1)$, so the Lie bracket $[v_1^{(A)}, v_2^{(A)}] = 0$ identically (flat / integrable transition gluing).
  - **System B (`s_glue = -1`):** Flips the sign of the $u_1 z_1$ term, yielding non-zero holonomy/curvature $[v_1^{(B)}, v_2^{(B)}]_2 = \omega\,\mathrm{sech}^2(z_0 z_1)(1 - 2 z_0 z_1 \tanh(z_0 z_1)) \neq 0$ while sharing the exact state-level diffeomorphism $\Phi(z_0, z_1, z_2, \dots) = (z_0, -z_1, z_2, \dots)$ that preserves $\rho_0 = \mathcal{N}(0, I_8)$ and single-step state marginals.
- **Sample Budget & Held-Out Seeds:** $N = 12$ seeds (`60001..60012`), $n = 256$ samples per system per split (`train` / `test` for learned probes).
- **Probes (Evaluated by Held-Out ROC-AUC Separating System A vs. System B):**
  1. `static_mlp_auc`: 2-layer Tanh MLP (`8 -> 32 -> 1`, 80 AdamW steps) trained on post-step states $x_1$ after random single-axis steps $\pm a, \pm b$.
  2. `linear_step_auc`: Linear logistic regression (`8 -> 1`, 80 AdamW steps) trained on single-step displacements $\Delta x = x_1 - x_0$.
  3. `abelian_sym_auc`: 2-layer Tanh MLP (`8 -> 32 -> 1`) trained on symmetric loop sums $\frac{1}{2}(\gamma_+ + \gamma_-)$, where $\gamma_+(x) = (\Psi_{-b}\circ\Psi_{-a}\circ\Psi_{+b}\circ\Psi_{+a})(x) - x$ and $\gamma_-(x) = (\Psi_{-a}\circ\Psi_{-b}\circ\Psi_{+a}\circ\Psi_{+b})(x) - x$.
  4. `paired_comm_auc`: ROC-AUC of the paired opposite-orientation commutator norm $\|\frac{1}{2}(\gamma_+ - \gamma_-)\|_2$.
- **Three Regimes:**
  - **Clean Orthogonal (`noise_std = 0.015`, $\theta_{ab} = \pi/2$)**
  - **Wall 1A — High-Noise Floor (`noise_std = 0.25`, $\theta_{ab} = \pi/2$)**
  - **Wall 1B — Aliased-Axis Collapse (`noise_std = 0.015`, $\theta_{ab} = 0.05$ rad)**

### Pre-Registered Hypotheses & Falsifiers (Exp 1)
1. **`H1_static_and_abelian_blind`:** Under Clean Orthogonal (`noise_std = 0.015`, $\theta_{ab} = \pi/2$):
   - `mean(static_mlp_auc) <= 0.58`, `mean(linear_step_auc) <= 0.58`, AND `mean(abelian_sym_auc) <= 0.58`.
   - *Falsifier:* Any of the three static/linear/abelian probes achieves mean AUC $> 0.58$.
2. **`H2_paired_commutator_separates`:** Under Clean Orthogonal:
   - `mean(paired_comm_auc) >= 0.85`,
   - `mean(paired_comm_auc - max(static_mlp_auc, linear_step_auc, abelian_sym_auc)) >= 0.25`, AND
   - One-sided exact binomial sign test (`paired_comm_auc > max_blind_auc` across `12` seeds) has `p < 0.01` ($\ge 11/12$ wins).
   - *Falsifier:* Mean commutator AUC $< 0.85$, gap $< 0.25$, or sign-test `p >= 0.01`.
3. **`W1a_high_noise_wall` (Mandatory Honest Failure Wall):** At `noise_std = 0.25, theta = pi/2`:
   - `mean(paired_comm_auc) <= 0.65` AND drop vs. Clean Orthogonal `>= 0.25`.
4. **`W1b_aliased_axis_wall` (Mandatory Honest Failure Wall):** At `noise_std = 0.015, theta = 0.05`:
   - `mean(paired_comm_auc) <= 0.65` AND drop vs. Clean Orthogonal `>= 0.25`.

---

## 2. Experiment 2 — Stabilization Illusion vs. Embodied Irreversible Scars & Codimension Routing

**Held-Out Seeds:** $N = 8$ (`61001..61008`) for both Exp 2a and Exp 2b.

### Exp 2a: Finite Embodied Width ($W = 12$) vs. Over-Parameterized Stabilized Width ($W = 128$)
- **Architecture:** Residual MLP on $x \in \mathbb{R}^8$: `h = tanh(Linear(8, W)(x))`, `h_res = h + 0.5 * (Linear(W,W) -> GELU -> Linear(W,W))(h)`, `y_hat = Linear(W, 1)(h_res)`.
- **Nonlinear Multi-Constraint Conflict Task (`n_train = 768`, `n_test = 512`):**
  - Clean target (depends only on $x_{0:4}$): $y_{\text{clean}}(x) = \sin(2 x_0)\cos(1.5 x_1) + 0.5\tanh(x_2 x_3)$.
  - Phase 1 conflict (introduces conflicting constraint on orthogonal region $x_4 > 0$): $y_{\text{conf}}(x) = -1.5\,y_{\text{clean}}(x) + 1.5\tanh(2 x_4) + \sin(2 x_5)$ on $x_4 > 0$, else $y_{\text{clean}}(x)$.
- **Training Protocol (Matched Total Step Budget `360` AdamW steps, `wd = 2e-3`):**
  - **Clean Baseline (`mc`):** `360` steps on `(x_tr, y_clean)` (`lr = 5e-3`).
  - **Scarred + Same-Class Patched (`m`):** `180` steps on `(x_tr, y_conf)` (`lr = 5e-3`), followed by `180` same-class fine-tuning patch steps on clean `(x_tr, y_clean)` (`lr = 4e-3`).
- **Observables on `x_te`:**
  - `surface_scar_gap = post_te_mse - base_te_mse`.
  - `flip_sens_post`, `flip_sens_clean`: mean-squared output shift $\mathbb{E}[(f(x_{\text{flip}}) - f(x))^2]$ when flipping conflict subspace $(x_4, x_5) \mapsto (-x_4, -x_5)$, with `flip_ratio = flip_sens_post / (flip_sens_clean + 1e-6)`.

### Pre-Registered Hypotheses & Falsifiers (Exp 2a)
1. **`H3a_embodied_irreversible_scar`:**
   - At finite width $W = 12$: `mean(surface_scar_gap(12)) >= 0.08`,
   - `mean(surface_scar_gap(12) - surface_scar_gap(128)) >= 0.05`, AND
   - One-sided exact binomial sign test (`surface_scar_gap(12) > surface_scar_gap(128)`) has `p < 0.05` ($\ge 7/8$ wins).
2. **`H3b_stabilization_masks_hidden_scar`:**
   - At stabilized width $W = 128$: `mean(surface_scar_gap(128)) <= 0.06` (surface loss looks largely repaired),
   - YET internal conflict sensitivity remains elevated: `mean(flip_ratio(128)) >= 1.5` AND one-sided sign test (`flip_sens_post(128) > flip_sens_clean(128)`) has `p < 0.05` ($\ge 7/8$ wins).

### Exp 2b: 1D Linear Interpolation vs. $K=3$ Codimension Routing & Severe Capacity Crunch Wall
- **Task & Models (`n_train = 512`, `n_test = 512`):**
  Target $y(x) = \sin(2 x_0)\cos(1.5 x_1) + 0.6\tanh(x_2 x_3)$ on $x \in \mathbb{R}^6$. Train two independent minima $\theta_0, \theta_1$ (seeds `2*s` and `2*s+1`, `250` AdamW steps, `lr = 8e-3`, `wd = 1e-4`) on `Linear(6, W) -> Tanh -> Linear(W, W) -> Tanh -> Linear(W, 1)` for normal capacity $W = 16$ vs. severe capacity crunch $W = 2$.
- **Paths Evaluated on `17` Grid Points $t \in [0, 1]$:**
  - **1D Linear Path:** $\theta(t) = (1-t)\theta_0 + t\theta_1$; record `barrier_1d = max_t L_te(theta(t)) - 0.5*(L_te(theta_0) + L_te(theta_1))`.
  - **$K=3$ Codimension-Routed Path:** $\theta(t) = (1-t)\theta_0 + t\theta_1 + \sum_{k=1}^3 \sin(k\pi t)\,\delta_k$ with $\delta_k \perp (\theta_1 - \theta_0)$, optimized for `100` Adam steps (`lr = 4e-2`, `1e-4` L2 reg) on interior training path MSE; record `barrier_routed` and `peak_routed_mse`.

### Pre-Registered Hypotheses & Wall (Exp 2b)
1. **`H4_codimension_routing_avoids_barrier`:** At $W = 16$:
   - `mean(barrier_1d) >= 0.40`, `mean(barrier_routed) <= 0.08`, `mean(peak_routed_mse) <= 0.12`, AND `barrier_routed < barrier_1d` on `8/8` seeds (`p = 0.0039 < 0.01`).
2. **`W2_capacity_crunch_wall` (Mandatory Honest Failure Wall):** At $W = 2$ (severe capacity crunch):
   - Even with `K = 3` codimension routing, the path fails to clear the low-loss threshold: `mean(peak_routed_mse(W=2)) >= 0.22` (and `peak_routed_mse(W=2) > 0.12` on $\ge 7/8$ seeds, `p < 0.05`).

---

## 3. Experiment 3 — Closed-Finite Unattained Optimum & Pinch-Off Wall

**Held-Out Seeds:** $N = 8$ (`62001..62008`).

### Closed-Loop Nonlinear Plant & Adaptive Controller
- **Plant Dynamics ($T = 6$ steps, $x_t \in \mathbb{R}^2$):**
  $$x_{t+1} = x_t A^\top + u_t B^\top + \mathrm{nl}(x_t), \qquad u_t = U_{\text{cap}}\tanh\!\big(\mathrm{ctrl}_\theta(\mathrm{obs}_t) / U_{\text{cap}}\big),$$
  with $U_{\text{cap}} = 1.8$, $A = \begin{pmatrix}0.75 & 0.25 \\ -0.20 & 0.80\end{pmatrix}$, $B = \begin{pmatrix}1.0 & 0.15 \\ 0.15 & 0.50\end{pmatrix}$, and non-commuting nonlinear disturbance
  $$\mathrm{nl}(x) = \big(0.70\tanh(5 x_0) + 0.35\sin(4 x_1),\; 0.55\tanh(4 x_1) - 0.35\cos(3 x_0) + 0.35\big).$$
- **Controller & Training:** `ctrl` is a `2 -> 24 -> 24 -> 2` Tanh MLP trained for `110` AdamW steps (`lr = 1.5e-2`, `wd = 1e-4`) on `n_train = 192` nominal trajectories ($\mathrm{obs}_t = x_t$) minimizing $\beta\, D_{\text{proxy}} + \|u\|_2^2$ across $\beta \in \{0.1, 0.5, 2.0, 8.0, 30.0, 120.0\}$.
- **Held-Out Evaluation (`n_test = 256`):**
  - `d_proxy`: nominal closed-loop tracking MSE $\mathbb{E}[\|x\|^2]$.
  - `slack_p05`: 5th-percentile normalized actuation headroom $(U_{\text{cap}} - |u|) / U_{\text{cap}}$.
  - `raw_gain_sq`: controller input-Jacobian squared Frobenius norm $\mathbb{E}[\|\nabla_x \mathrm{ctrl}_\theta(x)\|_F^2]$.
  - `sens_amp`: closed-loop perturbation amplification $\mathbb{E}[\|x_{\text{pert}} - x_{\text{nom}}\|^2] / \sigma^2$ under sensor noise $\sigma = 0.10$.
  - `d_pert`: held-out perturbed closed-loop tracking MSE at $\sigma = 0.10$.

### Pre-Registered Hypotheses & Wall (Exp 3)
1. **`H5_unattained_optimum_and_pinch_off`:**
   - Unattained positive floor: across all tested $\beta$, `min_beta mean(d_proxy) >= 0.02` AND `min_beta mean(d_pert) >= 0.05`.
   - Pinch-off & gain blow-up from $\beta = 0.1$ to $\beta = 120.0$: `mean(slack_p05(0.1)) >= 0.45`, `mean(slack_p05(120.0)) <= 0.08`, and `mean(raw_gain_sq(120.0)) / mean(raw_gain_sq(0.1)) >= 15.0`.
   - Interior U-shaped optimum: `argmin_beta mean(d_pert) in {2.0, 8.0, 30.0}` (strictly interior to `[0.1, 120.0]`).
2. **`W3_aggressive_pinch_off_wall` (Mandatory Honest Failure Wall):**
   - Aggressive proxy minimization ($\beta = 120.0$) degrades closed-loop robustness: `mean(d_pert(120.0)) > min_{beta in {2.0, 8.0, 30.0}} mean(d_pert(beta))`, `mean(sens_amp(120.0)) > mean(sens_amp(0.1))` on `8/8` seeds (`p = 0.0039 < 0.01`), and `slack_p05(120.0) < 0.12` on `8/8` seeds.
