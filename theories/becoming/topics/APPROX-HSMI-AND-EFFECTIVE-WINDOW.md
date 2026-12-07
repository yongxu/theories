# Approximate HSMI, Weakly Curved Effective QNEC/QFC, and the Two-Sided Mesoscopic Window (`CFP14`)

[Home](../../../README.md) · [中文](APPROX-HSMI-AND-EFFECTIVE-WINDOW.zh.md) · [Formal Kernel `KERNEL`](../KERNEL.md) · [Living Lenses](../LIVING-LENSES.md) · [`CFP9b` (`UnifiedMotherLaw`)](../../../experiments/integrated-correction/general-framework/generative-basis/lean/cfp9-analytic-quantum-frontiers/CFP9AnalyticFrontiers/UnifiedMotherLaw.lean) · [`CFP10A` (`CausalMetricEquivalence`)](../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-metric-equivalence/CausalMetricEquivalence.lean) · [`CFP10B` (`GravityAttractionBridge`)](../../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge.lean) · [`CFP11A` (`CausalContinuumPreGeometry`)](../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-continuum-pregeometry/CausalContinuumPreGeometry.lean) · [`CFP11B` (`LorentzianContinuumEmergence`)](../../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-continuum-emergence/LorentzianContinuumEmergence.lean) · [`CFP11C` (`TypeIIIQNEC`)](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC.lean) · [Approx-HSMI Window Lab](../../../experiments/cfp14-approx-hsmi-window-lab/approx_hsmi_window_lab.py) · [`THEWAY`](../../../THEWAY.md) · [`TESTS`](../../../TESTS.md) · [Direction](../../../_process/DIRECTION.md) · [Workboard](../../../_process/BECOMING-WORKBOARD.md)

*8 December 2026 (Row `CFP14` · `ApproxHSMIAndEffectiveQNEC` + `experiments/cfp14-approx-hsmi-window-lab/`). Every claim marks its epistemic register (`理 ⊢` Lean 4 / Mathlib `Std 3` theorem, `用 ▷` pure-stdlib `-B -O -W error` boundary trial, `验 ⊭` Model–World Boundary, `独 ⊭` Is–Ought Boundary, `向〔生〕` uncoerced orientation in [`THEWAY.md`](../../../THEWAY.md)).*

> **Core Structural Finding:** Exact Half-Sided Modular Inclusion (`TypeIIIQNEC`, `CFP11C`) collapses at both physical ends of a realistic spacetime patch: in the **infrared (IR)**, nonzero null shear $\sigma_{ab}$ and Riemann curvature $R$ bend the null congruence away from bifurcate Killing symmetry, injecting an affine commutator defect $\varepsilon_{\mathrm{IR}} = c_\sigma \sigma^2 \Delta x^2 + c_R |R| \Delta x^2$; in the **ultraviolet (UV)**, finite horizon entropy capacity $\eta_S < \infty$ sets a nonzero Planck localization floor $\ell_P = 1/(2\sqrt{\eta_S c^3}) > 0$ (`InevitableLaws`), while Kleitman–Rothschild (KR) combinatorics (`CFP11B`) require supercritical action $\beta > \beta_c = \frac{\ln 2}{4 c_{\mathrm{act}}}$ and coarse-grained null steps $\Delta x \gg \ell_P$, yielding a centered second-difference UV remainder $\varepsilon_{\mathrm{UV}}(\Delta x) = c_{\mathrm{UV}} (\ell_P / \Delta x)^2 + c_{\mathrm{KR}} e^{-\gamma (\Delta x / \ell_P)^2}$. Combining both walls produces a strict **U-shaped two-sided defect curve** $\varepsilon(\Delta x) = c_{\mathrm{UV}} (\ell_P / \Delta x)^2 + c_{\mathrm{IR}} (\Delta x / L_{\mathrm{curv}})^2$: exact QNEC/QFC survives **without** taking $\ell_P \to 0$ or $R \to 0$ inside a non-empty mesoscopic window $\Delta x \in [\Delta x_-, \Delta x_+]$ whenever $2\sqrt{c_{\mathrm{UV}} c_{\mathrm{IR}}} (\ell_P / L_{\mathrm{curv}}) \le \tau$, centered on the unique optimum $\Delta x_* = (c_{\mathrm{UV}} / c_{\mathrm{IR}})^{1/4}\sqrt{\ell_P L_{\mathrm{curv}}}$, and folds directly into `CFP9b` (`UnifiedMotherLaw.MotherSystem`). Four hard boundaries stay open: **Wall 1** (4D continuum QFT existence), **Wall 2** (strong non-perturbative curved-spacetime QG/QFC), **`验 ⊭`** (finite defect logs never certify eternal validity), and **`独 ⊭`** (normative non-entailment).

---

## 1. Warp & Weft Seat: `一动 -> P1–P4 × L-physics-geometry` (`公 ⇄`)

Inside the repository's Warp & Weft architecture ([`KERNEL.md`](../KERNEL.md) · [`LIVING-LENSES.md`](../LIVING-LENSES.md)), `CFP14` (`ApproxHSMIAndEffectiveQNEC`, board row `CFP14`) sits at the mesoscopic heart of **`一动` (Finite Boundary Formation ↔ Unbounded Relational Web)** inside the **`L-physics-geometry`** lens:

- **Why the two-sided effective window is `一动` at finite scale:** Exact continuum AQFT assumes a zero-width null cut ($\Delta x \to 0$, $a \to 0$) on an infinitely symmetric Killing horizon ($L_{\mathrm{curv}} \to \infty$). Neither limit exists in a finite-capacity curved universe. Drawing an operationally real causal boundary of width $\Delta x$ forces a **two-sided squeeze**: probing below $\ell_P$ hits Schwarzschild localization collapse and sub-Planck phase oscillations; stretching past $L_{\mathrm{curv}}$ lets curvature and shear overwhelm the Raychaudhuri focusing margin $\sigma^2 A / (4G)$. The effective physical law lives exclusively in the mesoscopic corridor $\ell_P \ll \Delta x_* \ll L_{\mathrm{curv}}$.

| Warp Pillar | Role in `CFP14` (`L-physics-geometry`) | Block (`阻 ⊥`) | Construct (`构 ⊤`) |
|---|---|---|---|
| **P1 · Observation & Closure (`观与盲`)** | Finite-scale defect logs and finite null-cut prefixes project divergent future curvatures onto identical local records; Type II `cShift` & Wall parameters remain outside closure | Finite-window prefix blindness (`验 ⊭`: identical logs on $[0, \lambda_{\mathrm{cut}}]$ breaking down past $\lambda_{\mathrm{cut}}$); `ParamIndep` for Wall 1, Wall 2, `cShift`, and `生生` | Centered discrete second difference $\Delta_h^2 S_{\mathrm{rel}}$ averages out Planck-scale UV oscillations while `cShift` cancels exactly in CLPW $S_{\mathrm{gen,II}}''$ |
| **P2 · Persistence & Dissipation (`存与耗`)** | Effective second-order convexity persists only where focusing dissipation $\sigma^2 A / (4G)$ outpaces curvature defect $\varepsilon_{\mathrm{IR}}$ and coarse-graining outruns $\varepsilon_{\mathrm{UV}}$ | Sub-Planck collapse ($\Delta x \le \ell_P$, $r_s > \Delta x$); subcritical KR entropy dominance ($\beta < \beta_c$); strong-curvature breakdown ($\Delta x > L_{\mathrm{curv}}$, $\varepsilon_{\mathrm{IR}} > \sigma^2 A / (4G)$) | Approximate KMS sum rule $S_{\mathrm{rel}}'' \ge -\varepsilon_{\mathrm{IR}}$, CLPW survival $S_{\mathrm{gen,II}}'' \le \varepsilon_{\mathrm{IR}} - \sigma^2 A/(4G) \le 0$ below $L_{\mathrm{curv}}$, and U-shaped optimum $\Delta x_*$ |
| **P3 · Gluing & Anti-Scalarity (`合与阻`)** | Cross-scale gluing between discrete finite-capacity UV geometry (`CFP11A/B`), Raychaudhuri null focusing (`CFP10B`), and Type III modular inclusions (`CFP11C`) | Anti-scalarity at both ends: $\varepsilon_{\mathrm{total}}(\Delta x) \to +\infty$ as $\Delta x \to 0^+$ (UV wall) and as $\Delta x \to +\infty$ (IR curvature wall) | Thin Rule-4 fold into `CFP9b` [`UnifiedMotherLaw.MotherSystem`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/cfp9-analytic-quantum-frontiers/CFP9AnalyticFrontiers/UnifiedMotherLaw.lean#L103) with bidirectional `Gfp` and `OpenFuture` transport |
| **P4 · Diagonal & Unfolding (`展与开`)** | Perturbative mesoscopic QNEC/QFC neither constructs 4D continuum interacting QFT nor settles non-perturbative quantum gravity | **Wall 1** (4D continuum QFT existence) & **Wall 2** (strong non-perturbative curved-spacetime QG) remain strictly unentailed (`ParamIndep`) | Explicit open-frontier contracts and `NEVER_CERTIFIED_BY_FINITE_LOGS = True` keeping the mesoscopic window falsifiable |

---

## 2. Continuity Across `CFP9b`, `CFP10A/B`, and `CFP11A/B/C`

`CFP14` folds the upstream physics-geometry ladder into a single mesoscopic phase diagram without duplicating upstream primitives:

1. **Folding into `CFP9b` ([`UnifiedMotherLaw.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/cfp9-analytic-quantum-frontiers/CFP9AnalyticFrontiers/UnifiedMotherLaw.lean)):**
   Instead of introducing a parallel renormalization framework, `CFP14` instantiates `CFP9AnalyticFrontiers.MotherSystem` directly (`effectiveWindowMotherSystem`) so coarse-grained null-cut steps inherit bidirectional `Gfp` invariance and `OpenFuture` preservation from `UnifiedMotherLaw`.
2. **Connecting to `CFP10A` & `CFP10B` ([`GRAVITY-EMERGENCE-ON-THE-MAP.md`](GRAVITY-EMERGENCE-ON-THE-MAP.md), [`CausalMetricEquivalence.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-metric-equivalence/CausalMetricEquivalence.lean), [`GravityAttractionBridge.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge.lean)):**
   `CFP10B`'s `RaychaudhuriToEinstein` proved $(\sqrt{A})'' = -\frac{1}{2}\sqrt{A}(\sigma^2 + R_{kk})$ and fixed $G = (4\hbar \eta_S)^{-1} > 0$ (`InevitableLaws`). `CFP14` turns that classical shear term $\sigma^2 A / (4G)$ into an explicit **focusing margin** absorbing weak curvature defects $\varepsilon_{\mathrm{IR}}$ so exact QFC ($S_{\mathrm{gen,II}}'' \le 0$) survives whenever $\Delta x \le L_{\mathrm{curv}}$.
3. **Connecting to `CFP11A` & `CFP11B` ([`CONTINUUM-SPACETIME-EMERGENCE.md`](CONTINUUM-SPACETIME-EMERGENCE.md), [`CausalContinuumPreGeometry.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-continuum-pregeometry/CausalContinuumPreGeometry.lean), [`LorentzianContinuumEmergence.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-continuum-emergence/LorentzianContinuumEmergence.lean)):**
   From `CFP11B`'s `KRPhaseSuppression`, `CFP14` imports the Loomis–Carlip phase boundary $\beta_c = \frac{\ln 2}{4 c_{\mathrm{act}}}$: only in the supercritical manifold phase ($\beta > \beta_c$) are Kleitman–Rothschild pancake posets exponentially suppressed as $e^{-\gamma (\Delta x / \ell_P)^2}$, enabling coarse-grained discrete second differences $\Delta_h^2 S_{\mathrm{rel}}$ above $\ell_P$.
4. **Extending `CFP11C` ([`TYPEIII-AQFT-QNEC-AND-HSMI.md`](TYPEIII-AQFT-QNEC-AND-HSMI.md), [`TypeIIIQNEC.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/typeiii-qnec/TypeIIIQNEC.lean)):**
   `CFP11C` treated curved-spacetime shear as a binary wall breaking exact HSMI (`curved_shear_breaks_exact_hsmi`). `CFP14` promotes exact `HSMI` to quantitative **`ApproxHSMI`** ($\|U(t)V(\lambda)U(-t) - V(e^{-2\pi t}\lambda)\| \le \varepsilon_{\mathrm{IR}}(1 + |\lambda| e^{-2\pi t})$), proving exact `HSMI` is recovered at $\varepsilon_{\mathrm{IR}} = 0$ while weak curvature remains quantitatively controlled up to $L_{\mathrm{curv}}$.

---

## 3. Formal Lean 4 Spine (`ApproxHSMIAndEffectiveQNEC` · `理 ⊢`)

*(Phase 1 draft: pending `@cfp14-lean` `[done]` compilation receipt in `CFP14`; exact `#L` theorem anchors across `WeaklyCurvedApproxHSMI.lean`, `FiniteCapacityCoarseGrainedQNEC.lean`, `TwoSidedWindowAndMotherFold.lean`, `ApproxHSMIAndEffectiveQNEC.lean`, `HeadlineContracts.lean`, board row `CFP14`, and receipt SHA-256 will be filled immediately upon `@cfp14-lean` Phase-2 completion.)*

---

## 4. Pure-Stdlib Numerical Boundary Laboratory (`用 ▷`)

The companion pure-stdlib laboratory ([`approx_hsmi_window_lab.py`](../../../experiments/cfp14-approx-hsmi-window-lab/approx_hsmi_window_lab.py), [`test_approx_hsmi_window_lab.py`](../../../experiments/cfp14-approx-hsmi-window-lab/test_approx_hsmi_window_lab.py)) passes **`7/7` unit tests** under `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/cfp14-approx-hsmi-window-lab -v` (`0` bare `assert` statements, `0` third-party dependencies, `NEVER_CERTIFIED_BY_FINITE_LOGS = True`):

1. **Sheared $L^2(\mathbb{R}, du)$ Unitary Approx-HSMI Defect Scaling (`verify_sheared_l2_approx_hsmi`):**
   Realized via the exact unitary flow pullback $U_{\mathrm{curv}}(t)\phi(u) = \sqrt{g_t'(u)}\,\phi(g_t(u))$ generated by $g_t(u) = \psi^{-1}(\psi(u) - 2\pi t)$ with $\psi(u) = u + \delta_{\mathrm{IR}}\tanh(u)$ and $V(\lambda)\phi(u) = e^{i\lambda p(u)}\phi(u)$:
   - Unitarity holds to $\le 8.76 \times 10^{-16}$; at $\Delta x = 0$ exact affine HSMI holds to `0.0`.
   - Across $\Delta x \in \{0.05, 0.10, 0.20, 0.40\}$ ($c_\sigma = 0.25, c_R = 0.15, \sigma^2 = 0.4, R = 0.6$), the normalized commutator defect scales quadratically ($1.851 \times 10^{-5} \to 7.404 \times 10^{-5} \to 2.961 \times 10^{-4} \to 1.183 \times 10^{-3}$) with `defect / Δx² ≈ 0.00740` (spread $1.24 \times 10^{-5}$) and scales linearly across perturbation amplitudes ($0.25\times \to 2.0\times$), satisfying `ApproxHSMI` everywhere (`all_bounded_by_approx_hsmi = True`).
2. **Weakly Curved CLPW Focusing Phase Diagram (`verify_weakly_curved_clpw_focusing_phase`, `cShift ∈ {0.0, 2.5, -4.75}`):**
   Evaluated across 18 phase points (`weak_shear_dominated`, `balanced_curvature`, `high_curvature` $\times$ $\Delta x / L_{\mathrm{curv}} \in \{0.25, 0.50, 0.85, 1.00, 1.25, 1.80\}$) with CLPW clock quadrature $\tau_c(\hat{\rho}) = 1$ (error $\le 9.99 \times 10^{-16}$):
   - **Below $L_{\mathrm{curv}}$ ($\Delta x < L_{\mathrm{curv}}$):** 100% survival (`below_l_curv_all_survive = True`), with $S_{\mathrm{gen,II}}'' \le \varepsilon_{\mathrm{IR}} - \sigma^2 A / (4G) < 0$ (e.g., $-2.25, -1.80, -0.666$ in the shear-dominated branch).
   - **Boundary ($\Delta x = L_{\mathrm{curv}}$):** $\varepsilon_{\mathrm{IR}} = \sigma^2 A / (4G)$ ($2.4 = 2.4$ in the shear-dominated branch) and $S_{\mathrm{gen,II}}'' \approx -2.22 \times 10^{-12} \le 0$.
   - **Above $L_{\mathrm{curv}}$ ($\Delta x > L_{\mathrm{curv}}$):** 100% breakdown (`above_l_curv_all_break = True`; e.g., at $1.8\,L_{\mathrm{curv}}$ in `high_curvature`, $\varepsilon_{\mathrm{IR}} \approx 2.592 > 0.8 = \sigma^2 A / (4G)$, driving $S_{\mathrm{gen,II}}'' \approx +1.792 > 0$).
   - **`cShift` invariance:** maximum drift across `cShift ∈ {0.0, 2.5, -4.75}` is $\le 2.22 \times 10^{-12}$.
3. **Finite-Capacity UV Remainder & Two UV Countermodels (`verify_finite_capacity_uv_remainder`):**
   - For $\eta_S = 2500.0$ ($\hbar = c = 1$), $G_{\mathrm{eff}} = 10^{-4}$ and $\ell_P = 0.01$ with $\ell_P^2 - (4\eta_S c^3)^{-1} = 0.0$; as $\eta_S$ increases $25 \to 250 \to 2500 \to 25000$, $\ell_P$ contracts $0.1 \to 0.03162 \to 0.01 \to 0.003162$.
   - Across $\Delta x / \ell_P \in \{2, 4, 8, 16, 32\}$, $\mathrm{uvDefect}$ decays strictly ($0.2236 \to 0.03273 \to 0.00781 \to 0.00195 \to 0.000488$) while $\Delta_h^2 S_{\mathrm{rel}} \ge -\mathrm{uvDefect}$ holds everywhere ($0.4280 \to 0.4856$).
   - **Sub-Planck breakdown ($\Delta x = 0.65\,\ell_P$):** Schwarzschild localization radius exceeds cell size ($r_s / \Delta x \approx 2.367 > 1$), $\mathrm{uvDefect}$ rises to $\approx 1.528$, and Planck oscillations drive $\Delta_h^2 S_{\mathrm{rel}} \approx -1.929 < 0$.
   - **Subcritical KR phase ($\beta = 0.55\,\beta_c < \beta_c \approx 0.6931$):** `Z_KR / Z_manifold` explodes from $3.88 \times 10^7$ ($n = 16$) to $1.18 \times 10^{77}$ ($n = 48$), destroying the coarse-grained manifold window (versus supercritical $\beta = 1.45\,\beta_c \implies 4.14 \times 10^{-77}$).
4. **Full U-Shaped Two-Sided Defect Curve & Mesoscopic Optimum (`verify_two_sided_u_shaped_window`):**
   With $c_{\mathrm{UV}} = 0.5, c_{\mathrm{IR}} = 0.2, \ell_P = 0.01, L_{\mathrm{curv}} = 10.0$:
   - Golden-section minimization matches $\Delta x_* = (c_{\mathrm{UV}}/c_{\mathrm{IR}})^{1/4}\sqrt{\ell_P L_{\mathrm{curv}}} \approx 0.397635364$ (relative error $5.87 \times 10^{-9}$) and $\varepsilon_{\min} = 2\sqrt{c_{\mathrm{UV}} c_{\mathrm{IR}}}(\ell_P / L_{\mathrm{curv}}) \approx 0.000632455532$ (relative error `0.0`).
   - Both walls blow up (`uv_wall_defect ≈ 50.0` at $0.1\,\ell_P$, `ir_wall_defect ≈ 20.0` at $10\,L_{\mathrm{curv}}$) with negative derivative below $\Delta x_*$ and positive derivative above.
   - Tolerance iff check: $\tau = 0.5\,\varepsilon_{\min}$ yields an empty window; $\tau = \varepsilon_{\min}$ is achieved at $\Delta x_*$; $\tau = 4\,\varepsilon_{\min} \approx 0.002530$ opens the mesoscopic corridor $[\Delta x_-, \Delta x_+] \approx [0.141715, 1.115719]$.
5. **Finite-Window Defect Log Prefix Blindness (`verify_finite_window_prefix_counterexample`, `验 ⊭`):**
   Two causal-patch histories agree to `0.0` across all logged prefix cuts ($\lambda \in \{0.10, 0.30, 0.55, 0.80, 1.00\}$) and window scales ($\Delta x \in \{0.5\Delta x_*, \Delta x_*, 1.8\Delta x_*\}$) within $\tau = 0.01$, yet diverge at $\lambda_{\mathrm{post}} = 1.75$ (`safe`: defect $\approx 0.000632$, $\Delta_h^2 S_{\mathrm{rel}} \approx +0.2886$; `blind`: defect $\approx 3.3065 > \tau$, $\Delta_h^2 S_{\mathrm{rel}} \approx -3.2451 < -\tau$; `certified_by_prefix = False`).

---

## 5. Honest Open Boundaries: Wall 1, Wall 2, `验 ⊭`, & `独 ⊭`

- **Wall 1 — 4D Interacting Continuum QFT Existence (`Not proved`):**
  Mesoscopic `ApproxHSMI`, finite-capacity discrete differences, and `L2Real` unitary flow models do **not** construct or prove the existence of non-trivial 4D continuum interacting Haag–Kastler / Wightman QFTs (`effective_window_cannot_entail_4d_continuum_qft`).
- **Wall 2 — Strong Non-Perturbative Curved-Spacetime QG (`Not proved`):**
  Perturbative weak-curvature QFC survival below $L_{\mathrm{curv}}$ explicitly fails above $L_{\mathrm{curv}}$ and never entails strong non-perturbative quantum gravity or global singularity resolution (`perturbative_curved_qfc_cannot_entail_strong_nonperturbative_qg`).
- **Model–World Boundary (`验 ⊭`, `AGENTS.md` Rule 2):**
  Finite-window defect logs (`NEVER_CERTIFIED_BY_FINITE_LOGS = True`) can falsify violated regimes but can never certify eternal satisfaction of weak curvature, supercritical $\beta > \beta_c$, or mesoscopic QNEC/QFC.
- **Is–Ought Boundary (`独 ⊭`, `ParamIndep`):**
  Two-sided physical window bounds ($\varepsilon_{\min} \le \tau$, $S_{\mathrm{gen,II}}'' \le 0$) never entail normative commitments (`Becoming.Unrestricted` or `生生`); open orientation stands independently in [`THEWAY.md`](../../../THEWAY.md).

---

## 6. Local Reproducible Verification (`AGENTS.md` Rule 7)

```bash
# 1. Pure-stdlib -B -O -W error CFP14 numerical laboratory (7/7 tests):
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/cfp14-approx-hsmi-window-lab -v

# 2. Compact JSON boundary summary:
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/cfp14-approx-hsmi-window-lab/approx_hsmi_window_lab.py

# 3. Markdown link check:
PYTHONDONTWRITEBYTECODE=1 python3 -B -O tools/research/research.py links --paths \
  theories/becoming/topics/APPROX-HSMI-AND-EFFECTIVE-WINDOW.md \
  theories/becoming/topics/APPROX-HSMI-AND-EFFECTIVE-WINDOW.zh.md
```
