# Pre-Registration Protocol: SLB4 Non-Homogeneous & Large-Step Edge of Stability Lab

- **Lab ID:** `SLB4-EOS-LAB-v1`
- **Status:** Calibrated & locked **prior** to generating `RESULTS.json` (`AGENTS.md` Rule 2).
- **Correspondence:** Mirrors the Lean 4 formalization in `StatisticalLearningBounds` (`EdgeOfStabilitySelfStabilization`, `NonHomogeneousDiscreteEoS`, `EdgeOfStabilityWalls`) and probes the open multi-eigenvalue frontier (`P5`).
- **Implementation Constraints:** Pure Python standard library only (`math`, `random`, `json`, `argparse`, `unittest`, `pathlib`); zero bare `assert` statements in `run_lab.py`; deterministic seeded runs; valid finite RFC 8259 JSON; zero hardcoded local user paths; zero restricted vocabulary tokens.

---

## 1. Predictions & Falsification Criteria (P1–P6)

### P1 — Cubic Self-Stabilization & Central Flow (`EdgeOfStabilitySelfStabilization`)
Tests non-homogeneous cubic self-stabilization and Cohen et al. (2025) Central Flow in two regimes:

1. **P1a (Coupled Non-Homogeneous 3D `(x, z_1, z_2)` Cubic System):**
   - Potential:
     $$L(x, z_1, z_2) = \frac{1}{2}\big((z_1 - 3.34)^2 + 0.5(z_2 - 1.0)^2\big) + \frac{1}{2} S(z_1) x^2, \qquad S(z_1) = 5.0 + 6.0 z_1.$$
   - Note $L$ is strictly non-homogeneous (contains offsets $3.34, 1.0, 5.0$).
   - Fixed parameters: $\eta = 0.1$ ($2/\eta = 20.0$), $x_0 = 0.05$, $z_0 = (0.0, 0.0)$ ($S_0 = 5.0 < 2/\eta$), $T = 600$ GD steps.
   - Analytical equilibrium at $S(z_1^*) = 20.0$ ($z_1^* = 2.5$): $g_S = (6.0, 0.0)$, $\nabla_{z} L_0(2.5, z_2) = (-0.84, 0.5(z_2 - 1.0))$, Central Flow variance
     $$\sigma_{\mathrm{CF}}^2 = \frac{-2\langle g_S, \nabla L_0\rangle}{\|g_S\|^2} = \frac{10.08}{36.0} = 0.28.$$
   - **Pre-registered pass criteria:**
     - Progressive sharpening: $S_0 = 5.0 < 0.5(2/\eta)$ rises to cross $2/\eta = 20.0$.
     - Oscillatory self-stabilization on $t \in [200, 600)$: time-averaged sharpness $|\bar{S} - 2/\eta| / (2/\eta) \le 0.02$, bounded $x_t$ oscillations ($\max_{t \ge 200} |x_t| \le 2.0$, sign flips occur in $> 90\%$ of consecutive steps), and slow coordinate $z_2$ descends toward $1.0$ ($|z_{2,T} - 1.0| < 10^{-3}$).
     - Central Flow match: empirical time-averaged $\bar{\sigma}^2 = \frac{1}{N}\sum x_t^2$ matches $\sigma_{\mathrm{CF}}^2$ within $5\%$ relative error ($|\bar{\sigma}^2 - \sigma_{\mathrm{CF}}^2| / \sigma_{\mathrm{CF}}^2 \le 0.05$).
   - **Falsification:** Fails if $x_t$ diverges ($\max |x_t| > 5.0$), $S$ fails to cross $2/\eta$, $\bar{S}$ drifts $> 2\%$ from $2/\eta$, or $|\bar{\sigma}^2 - \sigma_{\mathrm{CF}}^2|/\sigma_{\mathrm{CF}}^2 > 0.05$.

2. **P1b (Biased Smooth 2-Layer `tanh` MLP):**
   - Architecture: $f_\theta(x) = \sum_{k=1}^6 v_k \tanh(w_{k,1} x_1 + w_{k,2} x_2 + b_{1,k}) + b_2$ ($d = 25$ parameters, explicit biases $b_1, b_2$).
   - Deterministic dataset: $N = 12$ points in $[-1, 1]^2$, target $y_i = 0.8 x_{i,1} + 0.35 \sin(1.5 x_{i,2}) + 0.15$, MSE loss $L(\theta) = \frac{1}{2N}\sum_i (f_\theta(x_i) - y_i)^2$.
   - Step size $\eta = 1.25$ ($2/\eta = 1.60$), $T = 500$ steps, evaluated across 3 deterministic seeds `[2026120801, 2026120802, 2026120803]` with small init ($\mathrm{std} = 0.08$) so initial sharpness $S_0 < 0.7 (2/\eta) = 1.12$.
   - Central trajectory filter $\bar{\theta}_t = (\theta_{t-1} + 2\theta_t + \theta_{t+1})/4$, normal oscillation $d_t = (-\theta_{t-1} + 2\theta_t - \theta_{t+1})/4$, empirical variance $\sigma_{\mathrm{emp}}^2 = \langle u_t, d_t\rangle^2$ along oriented top eigenvector $u_t$ of $H(\bar{\theta}_t)$, and Central Flow prediction $\sigma_{\mathrm{CF}}^2(\bar{\theta}_t) = -2\langle \nabla S(\bar{\theta}_t), \nabla L(\bar{\theta}_t)\rangle / \|\nabla S(\bar{\theta}_t)\|^2$ computed via Hellmann–Feynman finite difference of $\nabla L$.
   - **Pre-registered pass criteria (on $\ge 2$ of 3 seeds):**
     - Progressive sharpening: $S_0 < 0.7(2/\eta)$ and $S_t$ reaches $\ge 0.98(2/\eta)$ within $T$ steps.
     - EoS self-stabilization after crossing (`post_cross` window): $|\mathrm{mean}(S_t) - 2/\eta| / (2/\eta) \le 0.12$, loss decreases overall ($L(\theta_T) < L(\theta_{\mathrm{cross}})$), and single-eigenvalue gap holds on average ($\mathrm{mean}(\lambda_2) < 0.95 (2/\eta)$).
     - Central Flow variance agreement over active positive-sharpening EoS steps: $\mathrm{mean}(\sigma_{\mathrm{emp}}^2)$ and $\mathrm{mean}(\sigma_{\mathrm{CF}}^2)$ agree within $40\%$ relative difference ($|\mathrm{mean}(\sigma_{\mathrm{emp}}^2) - \mathrm{mean}(\sigma_{\mathrm{CF}}^2)| / \max(\mathrm{mean}(\sigma_{\mathrm{CF}}^2), 10^{-12}) \le 0.40$).
   - **Falsification:** Fails if sharpness never reaches $2/\eta$, loss blows up ($L(\theta_T) > 10 L(\theta_0)$), or Central Flow variance differs by $> 40\%$ despite single-eigengap self-stabilization.

---

### P2 — Exact Bifurcation of Non-Homogeneous Softening Potential `L_soft` (`NonHomogeneousDiscreteEoS`)
- Loss: $L_{\mathrm{soft}}(x) = \frac{a}{2} \log(1 + (x - c)^2)$ with $c = 1.5 \neq 0$, $\eta = 1.0$ ($2/\eta = 2.0$, $4/\eta = 4.0$).
- **Regime P2a (Symmetric Period-2 Window $2/\eta < a < 4/\eta$):**
  - Test $a \in \{2.4, 3.0, 3.6\}$, starting from $x_0 = c + 0.35$, $T = 400$ GD steps.
  - Exact predictions:
    - Radius $r_{\mathrm{exact}} = \sqrt{\eta a / 2 - 1}$: $| |x_t - c| - r_{\mathrm{exact}} | \le 10^{-8}$ for $t \ge 350$.
    - Loss $L_{\mathrm{exact}} = \frac{a}{2}\log(\eta a / 2) > 0$ (also verifying Wall 3 positive-loss limit-cycle trap): $|L(x_t) - L_{\mathrm{exact}}| \le 10^{-8}$ for $t \ge 350$.
    - Period-2 multiplier $(3 - 8/(\eta a))^2 < 1$.
- **Regime P2b (Symmetric Period-2 Destabilization & Cascade $a > 4/\eta$):**
  - Test $a \in \{4.3, 5.2, 5.5\}$, starting from $x_0 = c + 0.35$, $T = 800$ GD steps.
  - Exact predictions:
    - Period-2 multiplier $(3 - 8/(\eta a))^2 > 1$ for all $a > 4/\eta$.
    - Symmetric 2-cycle $c \pm r_{\mathrm{exact}}$ destabilizes for all $a > 4/\eta$: $\max_{t \ge 600} ||x_t - c| - r_{\mathrm{exact}}| > 0.05$ (pitchfork into asymmetric 2-cycle at $a = 4.3$, then period-doubling / chaos at $a \in \{5.2, 5.5\}$ where distinct tail clusters $\ge 4$, and positive empirical Lyapunov exponent at $a = 5.5$).
- **Falsification:** Fails if any $a \in (2/\eta, 4/\eta)$ misses $r_{\mathrm{exact}}$ or $L_{\mathrm{exact}}$ by $> 10^{-8}$, if any $a > 4/\eta$ stays on $c \pm r_{\mathrm{exact}}$, or if $a \in \{5.2, 5.5\}$ fails to reach $\ge 4$ clusters.

---

### P3 — Wall 1: Hardening Cubic/Quartic Blowup (`EdgeOfStabilityWalls`)
- Loss: $L_{\mathrm{hard}}(x) = \frac{a}{2}(x - c)^2 + \frac{\gamma}{4}(x - c)^4$ with $c = 1.5$, $\gamma = 0.25 > 0$, $\eta = 1.0$, $a \in \{2.2, 2.5, 3.0\}$ (all satisfying $a > 2/\eta = 2.0$), initial perturbation $x_0 = c + 0.05$.
- Iterate $T = 20$ steps (halting early if $|x_t - c| > 10^{12}$ to stay float-safe).
- **Pre-registered pass criteria:**
  - At every recorded step $t$, $|x_{t+1} - c| \ge (\eta a - 1)|x_t - c|$ and $|x_t - c| \ge (\eta a - 1)^t |x_0 - c|$ with $\eta a - 1 > 1$.
  - Final loss $L_{\mathrm{hard}}(x_{\mathrm{end}}) > 10^2 \cdot L_{\mathrm{hard}}(x_0)$ (exponentially growing divergence).
- **Falsification:** Fails if $|x_t - c|$ remains bounded or violates the lower bound $(\eta a - 1)^t |x_0 - c|$.

---

### P4 — Wall 2: Biased ReLU Kink Discontinuity (`EdgeOfStabilityWalls`)
- **P4a (Exact 1D Biased ReLU Kink):** $L_{\mathrm{relu}}(b) = \frac{1}{2}(\max(0, b) - 1)^2$ across $b = 0$:
  - One-sided gradients: $(L(h) - L(0))/h \to -1.0$ ($h \to 0^+$) vs $(L(0) - L(-h))/h = 0.0$ ($h \to 0^-$), jump $= 1.0$.
  - Centered finite-difference second derivative $(L(h) - 2 L(0) + L(-h))/h^2 = \frac{1}{2} - \frac{1}{h}$ diverges as $-1/h$ ($\le -999.0$ at $h = 10^{-3}$ and $\le -99999.0$ at $h = 10^{-5}$), while left vs right one-sided curvatures jump from $0.0$ to $1.0$.
- **P4b (Biased ReLU Neuron Trajectory Crossing Kink):**
  - Single biased ReLU neuron $f(w, b; x) = \max(0, w x + b)$ on $N = 4$ points $x \in \{-1.0, -0.3, 0.4, 1.0\}$, targets $y \in \{0.1, 0.3, 0.8, 1.2\}$, initialized at $(w_0, b_0) = (0.4, -0.1)$ with $\eta = 0.15$, $T = 80$.
  - **Pre-registered pass criteria:**
    - At least one training sample changes activation sign along the GD path.
    - At every kink-crossing step, the active-set Hessian sharpness jumps discontinuously ($\Delta S_{\mathrm{kink}} \ge 0.01$).
- **Falsification:** Fails if centered finite-difference curvature remains bounded near $b = 0$ as $h \to 0$, or if no kink crossing / Hessian jump occurs in P4b.

---

### P5 — Open-Frontier Probe: Multi-Eigenvalue Crossing (Mixed / Open Regime)
- Wider biased `tanh` 2-layer MLP ($m = 10$ hidden units, $d = 41$ parameters) on $N = 16$ points in $[-1, 1]^2$ with multi-frequency non-collinear target $y_i = 0.9 \sin(2 x_{i,1}) + 0.9 \cos(2 x_{i,2}) + 0.4 x_{i,1} x_{i,2}$, large step size $\eta = 1.32$ ($2/\eta \approx 1.5152$), $T = 450$ steps, 3 deterministic seeds `[2026120811, 2026120812, 2026120813]`, init scale $0.30$.
- Track top-3 exact Hessian eigenvalues $\lambda_1(t) \ge \lambda_2(t) \ge \lambda_3(t)$ at every finite step (halting cleanly if loss $> 10^8$ or non-finite, recording divergence honestly).
- **Pre-registered probe criteria:**
  - **Frontier access (`>= 2` eigenvalues cross):** On $\ge 2$ of 3 seeds, there exist steps where $\lambda_1(t) > 2/\eta$ AND $\lambda_2(t) > 2/\eta$ simultaneously ($\max_t \#\{j : \lambda_j(t) > 2/\eta\} \ge 2$).
  - **Honest open-frontier measurement (no forced outcome):** Record whether trajectories remain bounded or diverge, whether single-mode Central Flow $\sigma_{\mathrm{CF},1}^2$ matches or diverges from $\sigma_{\mathrm{emp},1}^2$, and how $\lambda_2$ behaves relative to $2/\eta$. Expected status: `mixed_or_open`.
- **Falsification of probe setup:** Only the setup probe fails if $\lambda_2(t)$ never crosses $2/\eta$ on at least 2 seeds.

---

### P6 — Wall 4: Uncoupled OOD `FiberSplit` (`EdgeOfStabilityWalls`)
- Model: $f_\theta(x) = \theta_1 x_1 + \theta_2 x_2 + b$ ($\theta = (\theta_1, \theta_2, b)$).
- Training distribution $D_{\mathrm{train}}$: $N = 8$ points with $x_{i,1} \in \{-1.0, -0.75, -0.5, -0.25, 0.25, 0.5, 0.75, 1.0\}$, $x_{i,2} = 0.0$ identically, $y_i = x_{i,1}$.
- OOD shifted distribution $D_{\mathrm{ood}}$: same $x_{i,1}, y_i$, with uncoupled feature shifted to $x_{i,2} = 1.0$.
- Train two initializations with GD ($\eta = 0.5$, $2/\eta = 4.0$, $T = 150$ steps):
  - Model A: $\theta_A(0) = (0.0, 0.0, 0.0)$
  - Model B: $\theta_B(0) = (0.0, 1.0, 0.0)$
- Accuracy metric: fraction of samples with $|f_\theta(x) - y| \le 0.1$.
- **Pre-registered pass criteria:**
  - Both $\theta_A^*$ and $\theta_B^*$ are EoS-flat: $S_{\mathrm{train}}(\theta_A^*) = S_{\mathrm{train}}(\theta_B^*) \le 2/\eta$.
  - Identical training loss ($\le 10^{-12}$), identical training gradient ($\|\nabla L_{\mathrm{train}}\| \le 10^{-12}$), and identical training Hessian ($\|H_{\mathrm{train}}(\theta_A^*) - H_{\mathrm{train}}(\theta_B^*)\|_\infty \le 10^{-12}$).
  - Exact `FiberSplit` on $D_{\mathrm{ood}}$: Model A achieves `1.0` (`100%`) OOD accuracy, while Model B achieves `0.0` (`0%`) OOD accuracy.
- **Falsification:** Fails if training observables differ by $> 10^{-12}$, either model exceeds $S \le 2/\eta$, or OOD accuracy fails to split `100%` vs `0%`.
