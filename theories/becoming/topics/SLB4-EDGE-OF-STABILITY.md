# Non-Homogeneous & Large-Step Edge of Stability (`SLB4`)

[中文](SLB4-EDGE-OF-STABILITY.zh.md) · [Formal Kernel](../KERNEL.md) · [08-METHOD §8](../chapters/08-METHOD.md#known-results) · [Deep Formal Closures (`DFC1`)](DEEP-FORMAL-CLOSURES.md) · [Tests Ledger](../../../TESTS.md) · [Empirical Lab](../../../experiments/slb4-eos-lab/README.md) · [Source Note](../../../sources/15-codex-theory-conversations/2026-12-08-slb4-nonhomogeneous-edge-of-stability.md)

*Row `SLB4` (`order: 321`) · 8 December 2026 (`Seeing the Way` `见道`: `理 ⊢ · 验 ⊭ · 独 ⊭ · 用 ▷`).*
*Verification status: **All 17 modules of `StatisticalLearningBounds` (`263` theorems, `423` declarations, `tamper_count: 27`, `0` warnings, `0` custom axioms) machine-verified under Lean `v4.30.0-rc2` (`sha256: d2745c5f73c753b57c93a7017313f1653c890d798bb966c774a6d9d7fa842be9`), and pre-registered empirical lab verified (`13/13` unit tests OK, `all_passed: true`).***

> **Scope & Honesty Note:** `SLB4` formalizes inside [`StatisticalLearningBounds`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds.lean) (`+0` net Lean packages) the **mathematically provable core** of non-homogeneous and large-step Edge of Stability (EoS) dynamics—building beyond linear/homogeneous `SLB2` (`FlatnessStability`) and `SLB3` (`HomogeneousKKTImplicitBias`, `DeepMatrixBalanceAndRank`, `ManifoldFlatnessDriftAndFiberWall`)—paired with **four explicit failure walls (`Wall 1–4`)**, **dual non-entailment boundaries (`验 ⊭` and `独 ⊭`)**, a **pre-registered empirical lab (`P1–P6`)**, and a sharp boundary listing **open deep-learning frontiers** that current mathematics does *not* close.

---

## 1. Epistemic Architecture: What Is Proved, What Fails, and What Remains Open

Classical gradient descent stability theory requires step size $\eta < 2 / \lambda_{\max}(\nabla^2 L(\theta))$. Yet modern non-homogeneous and deep networks routinely train stably when $\lambda_{\max}(\nabla^2 L(\theta)) \approx 2 / \eta$ (**Progressive Sharpening** followed by **Edge of Stability** oscillation and **Self-Stabilization**), without exploding even when no positive homogeneity holds. `SLB4` separates this phenomenon into four strictly stratified layers:

| Layer | Epistemic Status | Domain Covered in `SLB4` | Formal / Empirical Locus |
|---|---|---|---|
| **1. Provable Mechanism (`理 ⊢`)** | Machine-verified Lean 4 theorems (Mathlib standard 3 axioms, zero custom axioms) | Spectral Rayleigh sharpness, Hellmann–Feynman derivative, Damian–Nichani–Lee local cubic `(x_t, z_t)` self-stabilization, Cohen et al. Central Flow tangency & projected descent, exact biased factorization `u*v + b - 1` sharpness & layer-balance breaking, exact softening potential `(a/2) log(1 + (x - c)^2)` period-2 orbit & `2/η < a < 4/η` bifurcation | `EdgeOfStabilitySelfStabilization.lean`, `NonHomogeneousDiscreteEoS.lean` |
| **2. Proved Failure Walls (`Wall 1–4`)** | Machine-verified Lean 4 countermodels | **Wall 1:** Hardening blowup (`a > 2/η`); **Wall 2:** Non-smooth biased ReLU kink (`¬ DifferentiableAt` at `0`); **Wall 3:** Period-2 positive-loss trapping (`(a/2) log(ηa/2) > 0`); **Wall 4:** Uncoupled OOD `FiberSplit` blindness (`![1, 0]` vs. `![1, 1]`) | `EdgeOfStabilityWalls.lean` |
| **3. Dual Boundaries (`验 ⊭` / `独 ⊭`)** | Machine-verified kernel theorems (`Becoming.Kernel.Modal`) | Finite prefix agreement never certifies asymptotic stability (`agree_refutes_closed_cert`); training/EoS laws never entail evaluative or normative targets (`ParamIndep.cannot_entail`) | `EdgeOfStabilityWalls.lean` |
| **4. Pre-Registered Lab & Open Frontiers (`用 ▷` / `Rule 2`)** | Pre-registered pure-stdlib simulation + explicit open problem list | Predictions `P1–P6` verified (`13/13` tests, `all_passed: true`); **Open:** global arbitrary-depth non-smooth EoS, multi-eigenvalue chaos, mini-batch + Adam coupling, unconditional OOD generalization | [`experiments/slb4-eos-lab/`](../../../experiments/slb4-eos-lab/README.md) |

---

## 2. Core Provable Mechanisms (`理 ⊢`)

### 2.1 Spectral Sharpness, Cubic Self-Stabilization & Central Flow (`EdgeOfStabilitySelfStabilization.lean`)

*Verification receipt ([`EdgeOfStabilitySelfStabilization.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/EdgeOfStabilitySelfStabilization.lean)): **`10` theorems, `17` declarations (`25` env constants), Mathlib standard axioms only (`['Classical.choice', 'Quot.sound', 'propext']`), `0` warnings**; part of [`statistical-learning-bounds-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/statistical-learning-bounds-verification.json) (`sha256: d2745c5f73c753b57c93a7017313f1653c890d798bb966c774a6d9d7fa842be9`).*

Building on `FlatnessStability.lean` (which established the `2 / η` scalar rate threshold on `Becoming.Representation.rate` and the homogeneous 2-layer hyperbola normal curvature), `EdgeOfStabilitySelfStabilization.lean` moves to general $d$-dimensional symmetric Hessians and coupled non-homogeneous dynamics:

1. **Spectral Sharpness (`Mathlib.Analysis.Matrix.Spectrum`):**
   - Defines top Hessian eigenvalue sharpness `eos_sharpness` for any real symmetric $d \times d$ matrix $H$ (`1 ≤ d`).
   - Proves Rayleigh upper bound (`eos_sharpness_ge_rayleigh`: $\langle u, H u \rangle \le S(H)$ for all unit vectors $u$) and exact attainment at the top eigenvector (`eos_sharpness_eq_top_eigval`).
2. **Hellmann–Feynman / Cubic Sharpness Derivative:**
   - Proves `eos_top_eigval_deriv_eq_cubic`: along a differentiable family of symmetric matrices $H(t)$ at a fixed unit eigenvector $u$, the eigenvalue derivative tracks the directional third-order variation $\langle u, H'(t) u \rangle$ (connecting local sharpness change to third derivatives without assuming homogeneity).
3. **Damian–Nichani–Lee (2023) Local Non-Homogeneous Cubic Self-Stabilization:**
   - Models the coupled third-order local dynamics $(x_t, z_t)$ where $x_t$ is the unstable top-eigenvector coordinate, $z_t$ represents the remaining coordinates, $S_t = S_0 + \langle g_S, z_t \rangle$ (`g_S ≠ 0`), and
     $$x_{t+1} = (1 - \eta S_t) x_t, \qquad z_{t+1} = z_t - \eta g_\perp - \frac{\eta}{2} x_t^2 g_S.$$
   - `eos_cubic_self_stabilization_step`: proves sign alternation and amplitude growth whenever $S_t > 2 / \eta$, together with the exact sharpness drop $-\eta \langle g_S, g_\perp \rangle - \frac{\eta}{2} x_t^2 \|g_S\|^2$.
   - `eos_self_stabilization_restores_below_threshold`: proves finite-step restoration back below $2 / \eta$ with zero homogeneity assumption.
4. **Cohen et al. (ICLR 2025) Central Flow:**
   - Defines `eos_centralFlowDrift η g gS σSq := -(η • (g + ((1/2) * σSq) • gS))`.
   - `eos_central_flow_equilibrium_variance`: proves tangency $\langle g_S, v_{\mathrm{CF}} \rangle = 0$ holds if and only if the equilibrium oscillation variance satisfies
     $$\sigma^2 = \frac{-2 \langle g_S, g \rangle}{\|g_S\|^2} > 0$$
     under Progressive Sharpening ($\langle g_S, g \rangle < 0$).
   - `eos_central_flow_effective_drift` & `eos_central_flow_strict_loss_descent`: proves equality with the projected gradient flow $-\eta P_{g_S^\perp}(g)$ and strict loss descent whenever $g$ is not collinear with $g_S$.

### 2.2 Exact Closed-Form Discrete Non-Homogeneous EoS Models (`NonHomogeneousDiscreteEoS.lean`)

*Verification receipt ([`NonHomogeneousDiscreteEoS.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/NonHomogeneousDiscreteEoS.lean)): **`21` theorems, `39` declarations (`94` env constants), Mathlib standard axioms only, `0` warnings**; part of [`statistical-learning-bounds-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/statistical-learning-bounds-verification.json) (`sha256: d2745c5f73c753b57c93a7017313f1653c890d798bb966c774a6d9d7fa842be9`).*

To complement local cubic approximations with 100% exact global discrete-time models, `NonHomogeneousDiscreteEoS.lean` formalizes two closed-form non-homogeneous landscapes:

1. **Model A — Non-Homogeneous Biased Factorization:**
   $$L_{\mathrm{bias}}(u, v, b) = \frac{1}{2}(u v + b - 1)^2.$$
   - `eos_biased_not_homogeneous`: proves $f(u, v, b) = u v + b$ fails positive $L$-homogeneity for every $L \in \mathbb{R}$ (breaking `HomogeneousKKTImplicitBias` assumptions).
   - `eos_biased_breaks_layer_balance`: along gradient flow $(u', v', b') = (-r v, -r u, -r)$ (`r = uv + b - 1`), while $u^2 - v^2$ remains conserved (as in `DeepMatrixBalanceAndRank`), $d/dt(u^2 - b^2) = -2 r (u v - b) \ne 0$ at an explicit witness.
   - `eos_biased_manifold_sharpness_eq` & `eos_biased_flatness_region_iff`: on the zero-loss manifold $u v + b = 1$, the exact $3 \times 3$ Gauss–Newton Hessian $g \otimes g$ has unique nonzero normal sharpness $u^2 + v^2 + 1 \ge 1$, so linear GD stability holds iff $u^2 + v^2 < 2/\eta - 1$ (empty for $\eta \ge 2$).
2. **Model B — Exact Non-Homogeneous Softening Potential:**
   $$L_{\mathrm{soft}}(x) = \frac{a}{2} \log\bigl(1 + (x - c)^2\bigr) \quad (a > 0,\ c \ne 0).$$
   - `eos_soft_grad_eq` & `eos_soft_hess_eq`: exact `HasDerivAt` first and second derivatives:
     $$g(x) = \frac{a(x - c)}{1 + (x - c)^2}, \qquad S(x) = \frac{a\bigl(1 - (x - c)^2\bigr)}{\bigl(1 + (x - c)^2\bigr)^2}.$$
   - `eos_soft_progressive_sharpening`: for $0 \le z_1 < z_2 \le 1$, $S(c + z_2) < S(c + z_1)$—moving toward the minimum $c$ strictly sharpens curvature toward $a$.
   - `eos_soft_exact_period2_orbit` & `eos_soft_period2_exists_iff_above_threshold`: for the GD map $\Phi(x) = x - \eta g(x)$, a nontrivial symmetric period-2 cycle $x_\pm = c \pm r$ ($r > 0$) exists if and only if $a > 2/\eta$, with unique radius
     $$r = \sqrt{\frac{\eta a}{2} - 1}.$$
   - `eos_soft_period2_multiplier_eq` & `eos_soft_period2_stable_iff`: via exact two-step `HasDerivAt` chain rule, $(\Phi \circ \Phi)'(c + r) = (3 - 8/(\eta a))^2$, so the period-2 EoS cycle is linearly stable ($|(\Phi \circ \Phi)'(c + r)| < 1$) if and only if
     $$\frac{2}{\eta} < a < \frac{4}{\eta}.$$

---

## 3. Four Proved Failure Walls (`Wall 1–4`) & Dual Boundaries (`验 ⊭`, `独 ⊭`)

*Verification receipt ([`EdgeOfStabilityWalls.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/EdgeOfStabilityWalls.lean)): **`17` theorems, `31` declarations (`70` env constants), Mathlib standard axioms only, `0` warnings**; part of [`statistical-learning-bounds-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/statistical-learning-bounds-verification.json) (`sha256: d2745c5f73c753b57c93a7017313f1653c890d798bb966c774a6d9d7fa842be9`).*

Every positive EoS theorem depends on structural premises (locally cubic softening, smoothness, gap isolation, and aligned evaluation). `EdgeOfStabilityWalls.lean` proves four exact failure walls and two kernel non-entailment boundaries:

1. **Wall 1 — Hardening / Super-Quadratic Blowup (`eos_hardening_cubic_blowup_wall`):**
   On $L_{\mathrm{hard}}(x) = \frac{a}{2}(x - c)^2 + \frac{\gamma}{4}(x - c)^4$ with $a > 2/\eta$ and $\gamma > 0$, curvature *increases* away from $c$, forcing $|\Phi(x) - c| \ge (\eta a - 1)|x - c|$ with $\eta a - 1 > 1$, so GD diverges unboundedly for every $x_0 \ne c$ instead of self-stabilizing.
2. **Wall 2 — Non-Smooth Biased ReLU Kink (`eos_nonsmooth_relu_kink_wall`):**
   With $\mathrm{relu}(t) = \max(0, t)$, `eos_relu` fails differentiability at $0$, and the biased ReLU squared loss $L(b) = \frac{1}{2}(\max(0, b) - 1)^2$ satisfies $\neg \mathrm{DifferentiableAt}\ \mathbb{R}\ L\ 0$, refuting global $C^2$/$C^3$ Hessian sharpness and cubic Taylor premises across activation kinks.
3. **Wall 3 — Period-2 Positive-Loss Trapping (`eos_period2_limit_cycle_traps_positive_loss_wall`):**
   On $L_{\mathrm{soft}}$ in the stable EoS window $2/\eta < a < 4/\eta$, initializing at $x_0 = c + \sqrt{\eta a / 2 - 1}$ traps GD for all $t \in \mathbb{N}$ at strictly positive loss $L_{\mathrm{soft}}(\Phi^t(x_0)) = \frac{a}{2}\log(\eta a / 2) > 0$: EoS stability does *not* imply convergence to zero loss.
4. **Wall 4 — Uncoupled OOD `FiberSplit` (`eos_flatness_blind_to_uncoupled_ood_fiber_wall`):**
   Reusing `Becoming.Kernel.Modal` (`FiberSplit`, `fiberSplit_refutes_reads_off`, `fiberSplit_refutes_closed_cert`), concrete EoS-flat parameter states `![1, 0]` vs. `![1, 1]` prove that any flatness selector or certificate factoring through training-manifold observables remains structurally blind to an uncoupled OOD predicate.
5. **Model–World Boundary (`验 ⊭`, `eos_prefix_twin_cannot_certify_asymptotic_wall`):**
   Via `agree_refutes_closed_cert`, finite passing training logs never certify asymptotic convergence or non-divergence.
6. **Is–Ought Boundary (`独 ⊭`, `eos_evaluative_non_entails`, `eos_evaluative_witness_non_entails`):**
   Via `ParamIndep.cannot_entail`, no EoS trajectory, sharpness floor, or Central Flow drift entails normative targets or deployment criteria.
7. **Synthesis (`eos_SLB4Synthesis`, `eos_slb4_synthesis`):**
   Unites all positive EoS mechanisms (`EdgeOfStabilitySelfStabilization`, `NonHomogeneousDiscreteEoS`) and all four walls plus dual non-entailment boundaries in a single named record structure.

---

## 4. Pre-Registered Empirical Lab (`用 ▷`, `experiments/slb4-eos-lab/`)

*Verification receipt: **`13/13` unit tests passed (`94.03s`, `-B -O -W error`) and `run_lab.py --check` confirmed `all_passed: true` (`protocol_id: SLB4-EOS-LAB-v1`) in [`RESULTS.json`](../../../experiments/slb4-eos-lab/RESULTS.json).***

All empirical tests were pre-registered in [`PREREGISTRATION.md`](../../../experiments/slb4-eos-lab/PREREGISTRATION.md) prior to execution in pure Python stdlib ([`run_lab.py`](../../../experiments/slb4-eos-lab/run_lab.py)):

| Prediction | System & Mechanism Tested | Pre-Registered Outcome / Role | Measured Result (`RESULTS.json`) |
|---|---|---|---|
| **P1** | Coupled 3D cubic dynamics `(x, z₁, z₂)` + biased smooth 2-layer `tanh` MLP (`d=25`) | Progressive Sharpening to `S ≈ 2/η`, oscillatory self-stabilization, time-averaged variance matching Central Flow `σ² ≈ -2⟨∇S, ∇L⟩/‖∇S‖²` | **PASS** — P1a (`η=0.1`, `2/η=20.0`): sharpens `5.0 → 20.2667` (`1.33%` err), `100%` sign flips, `σ²_emp=0.2675` vs `σ²_CF=0.2800` (`4.45%` err). P1b (`η=1.25`, `2/η=1.60`): `2/3` seeds pass all strict bounds (`S1_post=1.5972, 1.6054`, CF diff `20.1%, 9.2%`); seed 2 starts slightly above `0.7·(2/η)` (`1.1215 > 1.12`) yet stabilizes at `1.5365` (`30.3%` CF diff) |
| **P2** | Exact softening potential `L_soft` (`c=1.5, η=1.0`) across `2/η < a < 4/η` and `a > 4/η` | Exact period-2 convergence `r = √(ηa/2 - 1)` & loss `(a/2) log(ηa/2)` below `4/η`; destabilization above `4/η` | **PASS** — `a ∈ {2.4, 3.0, 3.6}` matches `r_exact` and `loss_exact` within `≤ 1.33e-15`; `a ∈ {4.3, 5.2, 5.5}` destabilizes `c ± r` (`a=4.3` asymmetric 2-cycle `dev=0.3094`, `a=5.2` 4-cycle, `a=5.5` 200-cluster chaos with empirical Lyapunov `+0.2004`) |
| **P3 (Wall 1)** | Hardening quartic potential `L_hard` (`γ=0.25, η=1.0, a ∈ {2.2, 2.5, 3.0} > 2/η`) | Exponential divergence `|x_t - c| ≥ (ηa - 1)^t |x_0 - c|` at every step | **PASS** — lower bound verified at every step across all 3 `a` values (`loss_amplification` `3.45e11`–`1.06e101`) |
| **P4 (Wall 2)** | Biased ReLU 1D kink & 1-neuron GD trajectory crossing `w x + b = 0` | Centered 2nd-difference curvature diverges across kink; active-set sharpness jumps | **PASS** — 1D centered 2nd-diff diverges as `-1/h` (`-99999.5` at `h=1e-5`, one-sided jump `1.0`); neuron GD crosses kink at step `7` with discontinuous jump `ΔS = 0.1222` |
| **P5 (Open Probe)** | Wider biased `tanh` MLP (`m=10, d=41`) with `η=1.32` (`2/η=1.5152`) | Probe regime where `≥ 2` eigenvalues cross `2/η` simultaneously (`mixed_or_open`) | **PROBE ACCESS PASS (`mixed_or_open`)** — `3/3` seeds drive `≥ 2` eigenvalues above `2/η` simultaneously (`max_simul = 2, 2, 3`); 2 seeds stay bounded (`loss_final = 0.0520, 0.0606`, CF diff `41.3%, 17.3%`), seed 3 diverges at step `10` (`loss = 5.55e6`) |
| **P6 (Wall 4)** | Two EoS-flat (`S ≤ 2/η`) linear-biased models with identical training loss/Hessian | Splits `100%` vs `0%` on uncoupled OOD shift | **PASS** — both have `S = 1.0 ≤ 4.0`, `train_loss_diff = 0.0`, `train_hessian_linf_diff = 0.0`, `train_accuracy = 1.0`, yet split `100%` vs `0%` (`ood_accuracy_split = 1.0`) |

---

## 5. Open Deep-Learning Frontiers (Explicitly Unclosed)

Consistent with `Rule 2` and `验 ⊭`, `SLB4` marks the boundary between what is strictly proved today and what remains mathematically **open** in deep learning:

1. **Global arbitrary-depth non-smooth EoS:** Extending local $C^3$ single-step self-stabilization to global multi-layer networks with piecewise-linear ReLU/LeakyReLU kinks or non-Lipschitz curvature transitions (`Wall 2`).
2. **Multi-eigenvalue crossing & high-dimensional chaos:** Rigorous characterization when multiple Hessian eigenvalues simultaneously cross $2/\eta$ without a spectral gap (probed empirically in `P5`, where single-mode Central Flow can destabilize into multi-mode chaos).
3. **Mini-batch stochasticity + Adam / momentum coupling:** Combining discrete finite-step self-stabilization with adaptive coordinate-wise second-moment preconditioning (Adam/RMSProp) and non-isotropic mini-batch noise.
4. **Unconditional OOD generalization from EoS flatness:** By `Wall 4` (`FiberSplit`), flatness alone never determines uncoupled OOD behavior without additional structural coupling or active probing.

---

## 6. Verification Reproducibility & Repo-Wide Gate Status

- **Lean package (`statistical-learning-bounds`, `--with-tampers`):** **PASSED** (`17` modules, `263` theorems, `423` declarations; new `SLB4` modules `48` theorems / `87` declarations / `189` env constants; `tamper_count = 27` passed, `0` warnings, `0` custom axioms; [`statistical-learning-bounds-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/statistical-learning-bounds-verification.json) SHA-256 `d2745c5f73c753b57c93a7017313f1653c890d798bb966c774a6d9d7fa842be9`).
- **Empirical lab (`experiments/slb4-eos-lab/`):** **`13/13` unit tests passed (`94.03s`, `-B -O -W error`) and `run_lab.py --check` passed (`all_passed: true`)** (`RESULTS.json`).
- **Repo-wide gates:** Run on `theories-fork-20261208-2256-32a5a63a` (`EXACT_LEAN=0 check_periphery.py --check-stale`, `test_lean_manifest_sync`, `test_anti_drift_gates`, `test_duplicate_theorems`, `board.py check`, `papers/verify_collection.py --gate`, `research.py links`, and `experiments/slb4-eos-lab` unittest suite); `living-lenses.json` left untouched for `HC1`.
