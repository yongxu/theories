# Pre-Registered Protocol: Multi-Eigenvalue Edge-of-Stability Cone Projection & Hypocoercive Tube Lab (`MEOS1`)

- **Protocol ID:** `MEOS1-MULTI-EIG-EOS-TUBE-v1`
- **Lean Anchor:** `experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/MultiEigenvalueEoSTube.lean`
- **Compute Policy:** `$0.00` local CPU (`torch.set_num_threads(2)` for Track B PyTorch MLPs; pure Python stdlib for Track A + scoring + tests). Zero paid compute.
- **Held-Out Split:** Strictly isolated held-out seeds `50001..50012` (`n = 12`), executed ONCE after `FREEZE-SPEC.json` hashes lock `PROTOCOL.md`, `models.py`, `run_lab.py`, and `score_lab.py`. Thresholds and success criteria are never modified after inspecting held-out seeds.
- **Multiple-Testing Correction:** `7` formal hypotheses (`A1..A4`, `B1..B3`), Bonferroni family-wise threshold $\alpha_{\mathrm{Bonf}} = 0.05 / 7 \approx 0.00714286$.

---

## Track A: Exact Coupled $k$-Mode Valleys (Testing Pillars 1–4)

- **`A1` — LCP Mode Selection, Cone Projection & Suppressed-Mode Extinction ($k = 4, m = 5$):**
  - Generate rank-deficient and full-rank sharpness-gradient matrices $\Gamma \in \mathbb{R}^{5 \times 4}$ and progressive-sharpening drivers $d \in \mathbb{R}^5$ with mixed active modes ($u^*_i > 0$) and strictly suppressed modes ($\mathrm{slack}_j = (\Gamma^\top v_{\mathrm{CF}})_j \cdot (-1)$? Recall $\mathrm{slack}_j = (\frac{1}{2}\Gamma^\top \Gamma u^* - \Gamma^\top d)_j > 0$, i.e. $(\Gamma^\top v_{\mathrm{CF}})_j = -\mathrm{slack}_j < 0$).
  - Pass criteria (`12 / 12` seeds):
    1. NNLS/LCP solver satisfies $\max |u^*_i \cdot \mathrm{slack}_i| \le 10^{-9}$, $u^*_i \ge 0$, $\mathrm{slack}_i \ge -10^{-9}$;
    2. Central-Flow drift $v_{\mathrm{CF}} = d - \frac{1}{2}\Gamma u^*$ satisfies Euclidean cone-projection optimality onto $C_\Gamma = \{v \mid \forall i, (\Gamma^\top v)_i \le 0\}$ ($\langle v_{\mathrm{CF}} - d, w - v_{\mathrm{CF}}\rangle$ -> specifically $\langle d - v_{\mathrm{CF}}, w - v_{\mathrm{CF}} \rangle \le 10^{-9}$ for feasible cone probes $w \in C_\Gamma$);
    3. Discrete coupled trajectory under SPD quartic softening $Q \succ 0$ suppresses every strictly inactive mode ($u_{T,j} / u_{0,j} < 10^{-6}$ at $T = 800$).

- **`A2` — Pure Cubic Anti-Symplectic Discrete Energy Growth When $Q = 0$ ($k = 3, m = 4$):**
  - Set $Q = 0$, SPD-coercive $\Gamma$, off-equilibrium starts inside $1 + \eta \Delta\delta_i > 0$, across step sizes $\eta \in \{0.005, 0.01, 0.02, 0.05\}$ for $T = 80$ steps.
  - Pass criteria (`12 / 12` seeds):
    1. Exact discrete identity `|(V_{t+1} - V_t) - RHS| <= 1e-11` on every step;
    2. Strict energy growth `V_{t+1} - V_t > 0` for every positive step size $\eta > 0$ (`V_T - V_0 > 0` across all 4 step sizes).

- **`A3` — Hypocoercive Lyapunov Contraction & ISS Stability Tube Under Bounded Remainders ($k = 3, m = 4$):**
  - With symmetric softening $Q \succeq \mu_Q I \succ 0$ and $\gamma > 0$ satisfying `hγCoercive` and `hγDiss`, evolve both the unperturbed trajectory and an ISS-disturbed trajectory with non-zero bounded step remainders $(r_z, r_u)$ (`r_z ∈ range(Γ)`, `||r_z||, ||r_u|| ≤ eps * η`).
  - Pass criteria (`12 / 12` seeds):
    1. Unperturbed trajectory contracts monotonically at every step `W_γ(next) <= (1 - η c_diss) W_γ(s)` down to `W_γ(T) / W_γ(0) < 1e-6`;
    2. Perturbed ISS trajectory remains forward-invariant (`u_min <= u_i <= u_max` and `W_γ <= R`) for all $T = 600$ steps.

- **`A4` — Multi-Mode Cross-Coupling Escape Wall Despite Positive 1D Softening Slices ($k = 2, m = 2$):**
  - Set $\Gamma = I_2$, $Q = \begin{pmatrix} q & -c \\ -c & q \end{pmatrix}$ with $0 < q < c$.
  - Pass criteria (`12 / 12` seeds):
    1. Both isolated 1D coordinate slices (`e_0`, `e_1`) exhibit positive softening $q > 0$ and contract to $(z^*, u^*)$;
    2. Coupled 2D diagonal trajectory starting inside bounded positive tube $K_R = \{(z, u) \mid u_i > 0, V(z, u) \le R\}$ exhibits strictly increasing Hamiltonian `V_{t+1} > V_t` on every step in-tube and escapes `V > R` in finite time ($T_{\mathrm{esc}} \le 2000$).

---

## Track B: Real PyTorch Multi-Layer MLPs in the $k \ge 2$ EoS Regime

For each held-out seed `seed ∈ 50001..50012`:
- Draw fixed dataset `(x, y)` (`N = 48`, `in_dim = 4`, `out_dim = 3`, nonlinear `sin`/`cos`/`tanh`/bilinear targets).
- Construct TWO paired 2-hidden-layer smooth MLPs sharing identical `(x, y)` and identical PyTorch parameter initialization (`float64`, `torch.set_num_threads(2)`, architecture `4 -> 10 -> 10 -> 3`, `183` parameters):
  - **Variant `tanh`:** `nn.Tanh()` activations, trained with full-batch GD (`MSE / 2`) at $\eta = 1.25$ ($2/\eta = 1.60$) for `900` steps.
  - **Variant `gelu`:** `nn.GELU()` activations, trained with full-batch GD at the same $\eta = 1.25$ for `900` steps.
- Over the late EoS window `t ∈ [860, 899]`: compute midpoint/mean weights $\bar\theta$, exact full Hessian $H(\bar\theta) \in \mathbb{R}^{183 \times 183}$, top-$k$ ($k = 3$) eigenpairs $(\lambda_i, v_i)$, exact sharpness gradients $g_i = \nabla_\theta(v_i^\top H(\theta) v_i)$ via `autograd`, slow driver $d = -\nabla L(\bar\theta)$, progressive sharpening $a = \Gamma^\top d$, empirical oscillation energies $u_{\mathrm{emp}, i} = \mathrm{mean}_t \langle \theta_t - \bar\theta, v_i\rangle^2$, empirical $k \times k$ quartic softening matrix $Q_{ij} = -\frac{1}{2}\partial_{x_j}^2 (v_i^\top H(\bar\theta + x_j v_j) v_i)$ (`h = 1e-2`), multi-mode LCP solution $u^*_{\mathrm{LCP}}$ (`v_CF = d - 0.5 Γ u^*_LCP`), and single-mode Central Flow solution $u^*_1 = \max(0, 2 a_1 / \|g_1\|^2)$ (`v_1CF = d - 0.5 u^*_1 g_1`).
- Compute mean drift across `t ∈ [820, 899]`: $\hat{v}_{\mathrm{emp}} = (\bar\theta_{[880,900)} - \bar\theta_{[820,840)}) / (60 \eta)$.

### Pre-Registered Track B Predictions (`B1..B3`)
- **`B1` (`tanh` Simultaneous $k \ge 2$ EoS & Strictly Tighter Cone Projection):**
  - In `tanh` MLPs across `12` seeds: (i) mean `λ_2(θ̄) >= 0.90 * (2/η) = 1.44` with $\ge 9 / 12$ seeds entering $\lambda_2 \ge 1.44$, AND (ii) multi-mode LCP cone projection $v_{\mathrm{CF}}$ strictly reduces sharpness-cone violation `||(Γ^T v)_+||_2` relative to single-mode Central Flow $v_{1\mathrm{CF}}$ on paired contrast ($p_{\mathrm{sign}} < \alpha_{\mathrm{Bonf}} \approx 0.00714$).
- **`B2` (`tanh` Softening $Q \succ 0$ vs. `GELU` Indefinite / Hardening $\lambda_{\min}(Q_{[:2,:2]})$):**
  - Across `12` paired `(x, y)` seeds: on the active top-$2$ subspace $Q_{\mathrm{sym}, [:2,:2]}$, `tanh` achieves strictly positive and strictly larger $\lambda_{\min}(Q_{\mathrm{sym}, [:2,:2]})$ than `GELU` ($p_{\mathrm{sign}} < \alpha_{\mathrm{Bonf}}$).
- **`B3` (Multi-Mode LCP Drift `v_CF` vs. Raw GD `d` and Single-Mode `v_1CF` Against Empirical Slow Drift $\hat{v}_{\mathrm{emp}}$):**
  - Across `12` `tanh` seeds: normalized residual $\|\hat{v}_{\mathrm{emp}} - v_{\mathrm{CF}}\|_2$ is strictly smaller than BOTH $\|\hat{v}_{\mathrm{emp}} - d\|_2$ and $\|\hat{v}_{\mathrm{emp}} - v_{1\mathrm{CF}}\|_2$ ($p_{\mathrm{sign}} < \alpha_{\mathrm{Bonf}}$ on both contrasts). *(Genuine falsifiable empirical test: higher-order slow drift / non-constant Hessian eigenbasis in finite networks may align with or defeat $v_{\mathrm{CF}}$; any defeat is preserved verbatim.)*
