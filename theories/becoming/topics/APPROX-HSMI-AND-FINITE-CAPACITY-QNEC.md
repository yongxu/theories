# Approaching Wall 2 & Bypassing Wall 1: Perturbative Curved QFC & Finite-Capacity QNEC (`CFP15`)

[Home](../../../README.md) · [中文](APPROX-HSMI-AND-FINITE-CAPACITY-QNEC.zh.md) · [Formal Kernel `KERNEL`](../KERNEL.md) · [Living Lenses](../LIVING-LENSES.md) · [Wall 2 No-Go (`CFP14`)](WALL2-QUANTUM-GRAVITY-NOGO.md) · [`TypeIIIQNEC` (`CFP11C`)](TYPEIII-AQFT-QNEC-AND-HSMI.md) · [Gravity Emergence (`CFP10B`)](GRAVITY-EMERGENCE-ON-THE-MAP.md) · [`ApproxHSMIAndFiniteCapacityQNEC.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-finite-capacity/ApproxHSMIAndFiniteCapacityQNEC.lean) · [CFP15 Lab](../../../experiments/cfp15-approx-hsmi-finite-capacity-lab/approx_hsmi_finite_capacity_lab.py) · [`THEWAY`](../../../THEWAY.md) · [`TESTS`](../../../TESTS.md) · [Direction](../../../_process/DIRECTION.md) · [Workboard](../../../_process/BECOMING-WORKBOARD.md)

*8 December 2026 (Row `CFP15` · `ApproxHSMIAndFiniteCapacityQNEC` + `experiments/cfp15-approx-hsmi-finite-capacity-lab/`). Every claim marks its epistemic register (`理 ⊢` Lean 4 / Mathlib `Std 3` theorem, `用 ▷` pure-stdlib `-B -O -W error` boundary trial, `验 ⊭` Model–World Boundary, `独 ⊭` Is–Ought Boundary, `向〔生〕` uncoerced orientation in [`THEWAY.md`](../../../THEWAY.md)). Phase-1 verification ready; Phase-2 Lean 4.30 build & receipt audit queued.*

> **Core Structural Finding:** After [`Wall2QuantumGravityNoGo` (`CFP14`)](WALL2-QUANTUM-GRAVITY-NOGO.md) pinned why naive flat/semiclassical axioms strictly fail across Wall 2, `CFP15` formalizes the two constructive research cuts forward:
> 1. **Approaching Wall 2 (`PerturbativeCurvedQFC`):** Deepens `Wall2QuantumGravityNoGo.ApproxHSMIData` with the explicit Raychaudhuri + tidal + modular-defect envelope
>    $$\varepsilon_{\mathrm{curv}} = \frac{|\theta^2 / 2 - \sigma^2| A}{4 G} + R_{\mathrm{tidal}} A + \delta_{\mathrm{HSMI}}.$$
>    Whenever Araki QNEC dominates $\varepsilon_{\mathrm{curv}}$, perturbative curved QFC ($S_{\mathrm{gen}}'' \le 0$) survives rigorously—and in the sub-expansion shear regime ($\theta^2/2 \le \sigma^2$), nonzero null shear $\sigma^2 > 0$ actively helps focusing even outside exact HSMI, while setting curvature/expansion/defect to zero recovers exact flat CLPW `ParamIndep` equivalence.
> 2. **Bypassing Wall 1 (`FiniteCapacityCoarseGraining`):** Works natively inside finite-information-capacity coarse-graining windows ($0 < \eta_S < \infty$, cutoff $0 < a < \Delta x$, $G = 1/(4\hbar \eta_S)$) without assuming $a = 0$ continuum 4D interacting QFT existence. Via Mathlib `HasDerivAt` and twice-applied `antitoneOn_of_deriv_nonpos`, the discrete symmetric second difference obeys $|\Delta_a^2 f(\lambda) - f''(\lambda)| \le L_3 a = L_{\mathrm{dimless}} (a/\Delta x)$, paired with finite-cutoff Powers $R_\lambda$ Connes cocycles and UV-finite Araki relative entropy.

---

## 1. Two Constructive Frontiers & Exact Sharp Countermodels (`理 ⊢`)

| Pillar Module | Proved Quantitative Bounds | Sharp Out-of-Regime Countermodels & Recovery |
|---|---|---|
| [`PerturbativeCurvedQFC.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-finite-capacity/ApproxHSMIAndFiniteCapacityQNEC/PerturbativeCurvedQFC.lean) | `perturbative_curved_cut_realizes_approx_hsmi`, `sub_expansion_shear_assists_focusing`, `small_curvature_neighborhood_preserves_qfc`, `perturbative_approx_hsmi_operator_bound` | `flat_stationary_limit_recovers_exact_clpw_qfc` ($\varepsilon_{\mathrm{curv}}=0$); `strong_expansion_tidal_defect_breaks_perturbative_qfc` ($\theta \neq 0$ at $S_{\mathrm{rel}}''=0 \implies S_{\mathrm{gen}}'' > 0$) |
| [`FiniteCapacityCoarseGraining.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-finite-capacity/ApproxHSMIAndFiniteCapacityQNEC/FiniteCapacityCoarseGraining.lean) | `finite_capacity_fixes_planck_area_and_newton_G`, `discrete_second_diff_between_bounds`, `discrete_second_diff_qnec_error_bound`, `coarse_grained_dimensionless_error_shrinks`, `finite_capacity_window_powers_cocycle_and_approx_qnec` | `sub_planck_aliasing_breaks_discrete_qnec` ($f''(0)=2 > 0$ yet $\Delta_a^2 f(0) = -2 < 0$ for $f(x)=x^2 - (2/a^2)x^4$) |
| [`ApproxHSMIAndFiniteCapacityQNEC.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/approx-hsmi-finite-capacity/ApproxHSMIAndFiniteCapacityQNEC.lean) | `approxHSMIFiniteCapacityLaw_holds`, `joint_wall1_bypass_wall2_approach_qfc` ($\varepsilon_{\mathrm{curv}} + L_3 a \le \Delta_a^2 f \implies S_{\mathrm{gen}}'' \le 0$) | Wall 1 & Strong Wall 2 `ParamIndep` locks + Boundary 1 (`验 ⊭`) + Boundary 2 (`独 ⊭`) |

---

## 2. Numerical Boundary Lab (`experiments/cfp15-approx-hsmi-finite-capacity-lab/` · `用 ▷`)

The pure-stdlib boundary lab ([`approx_hsmi_finite_capacity_lab.py`](../../../experiments/cfp15-approx-hsmi-finite-capacity-lab/approx_hsmi_finite_capacity_lab.py), [`test_approx_hsmi_finite_capacity_lab.py`](../../../experiments/cfp15-approx-hsmi-finite-capacity-lab/test_approx_hsmi_finite_capacity_lab.py)) exports `NEVER_CERTIFIED_BY_FINITE_LOGS = True` and tests:
1. **Perturbative Curved QFC (`verify_perturbative_curved_qfc`):** Verifies `curvedErrorBudget` enclosure, shear-assisted focusing ($\sigma^2 = 1.2 > \theta^2/2 = 0.02$), exact flat CLPW recovery, and strong-expansion ($\theta = 1.5$) violation at QNEC saturation.
2. **Finite-Capacity Coarse-Graining (`verify_finite_capacity_coarse_graining`):** Verifies $4\hbar \eta_S G = 1$ across $\eta_S \in \{0.5, 1, 4, 1000\}$, strict linear shrinkage of $|\Delta_a^2 f(\lambda) - f''(\lambda)| \le L_3 a$ across $a \in \{0.4, 0.2, 0.1, 0.02\}$, and sub-Planck aliasing $\Delta_a^2 f(0) = -2 < 0$.

---

## 3. Epistemic Boundaries (`验 ⊭` · `独 ⊭` · `Not proved`)

- **Not proved — 4D continuum QFT (`a = 0`) existence (Wall 1):** `approx_hsmi_finite_capacity_cannot_entail_4d_continuum_qft` (`ParamIndep`) confirms finite-capacity `O(a)` bounds never prove continuum `a = 0` interacting QFT existence.
- **Not proved — General strong non-perturbative quantum gravity (Strong Wall 2):** `approx_hsmi_finite_capacity_cannot_entail_nonperturbative_strong_qg` (`ParamIndep`) confirms perturbative error envelopes never solve strong non-perturbative quantum gravity.
- **Model–World Boundary (`验 ⊭`):** `finite_window_error_check_cannot_certify_global_approx_qfc` proves finite-horizon residual checks never certify global approximate QFC.
- **Is–Ought Boundary (`独 ⊭`):** `approx_hsmi_finite_capacity_evaluative_non_entails` and `approx_hsmi_finite_capacity_cannot_entail_target` preserve strict `ParamIndep` separation from [`THEWAY.md`](../../../THEWAY.md).
