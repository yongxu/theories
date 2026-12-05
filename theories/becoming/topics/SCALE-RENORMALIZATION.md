# Unified Theory of Structural Axes and Cross-Scale Renormalization (`SCALE-RENORMALIZATION` · Rows `RG1` + `RG2`)

[Home](../../../README.md) · [中文](SCALE-RENORMALIZATION.zh.md) · [Formal Kernel `KERNEL`](../KERNEL.md) · [Canonical Map `CANONICAL-MAP`](CANONICAL-MAP.md) · [Structural Basis `StructuralBasis`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-basis/StructuralBasis.lean) · [Causal Flow Physics](CAUSAL-FLOW-PHYSICS.md) · [Interconnected Becoming](INTERCONNECTED-BECOMING.md) · [Inevitable Laws & Loss](INEVITABLE-LAWS-AND-LOSS.md) · [Terminology Standard](../../../TERMINOLOGY.md) · [`THEWAY`](../../../THEWAY.md) · [`TESTS`](../../../TESTS.md) · [Direction `_process/DIRECTION`](../../../_process/DIRECTION.md)

*5–6 December 2026 (Row `RG1` + Row `RG2`, anchored to [Ren's 5 December directive](../../../sources/15-codex-theory-conversations/2026-12-05-unified-structural-axes-and-cross-scale-renormalization.md) and [Ren's 6 December complete time-scale boundary directive](../../../sources/15-codex-theory-conversations/2026-12-06-complete-time-scale-self-similarity-boundary.md)).*

> **Core Thesis — One Coupled Space–Time Renormalization System (`(Unfolding, R_{k, π})`):**
> Rather than scattering disconnected maps across physics, biology, cognition, and alignment, the structural axes of becoming—**Past–Present–Future**, **Structure–Dynamics**, **Wave–Particle / Complementarity**, **Part–Whole**, **Coarse–Fine**, **Open–Closed**, **Fast–Slow**, and **Bidirectional Pass-Through**—arise inside **one unified object**: a relational unfolding $U$ acted on by space–time renormalization morphisms $R_{k, \pi} : U_1 \to U_2$ (blocking $k \ge 1$ micro-steps into one macro-step along spatial coarse-graining $\pi$).
> Across scales, what is **self-similar** vs. what **breaks** obeys an exact **Three-Way Cross-Scale Trichotomy**:
> 1. **Exact Self-Similarity:** Under `ExactLifting` (and subcritical $\alpha < 1$, Willems small-gain $\gamma_1\gamma_2 \le 1$, or classical pinch fixed points), modal closure, `Gfp` viability, `AG EF` open future, dissipation inequalities, and base-norm DPI transfer identically across scales.
> 2. **Quantitative & Fiber-Irreducible Breaking:** A macro certificate recovers micro `Gfp` viability **if and only if** the micro `Gfp` kernel is `Closed` under `FiberRel R.proj` (`rg_macro_pullback_exact_iff_fiber_closed`); any `FiberSplit`, fiber-blind top-down imposition, or supercritical perturbation ($\alpha > 1$, $\gamma_1\gamma_2 > 1$) shatters cross-scale self-similarity.
> 3. **Qualitative Axis Rotation & Algebraic Collapse:** Cross-scale coarse-graining rotates fast micro-**Dynamics** into invariant macro-**Structure** while rotating static micro-**Structure** into active macro-**Dynamics** (`axis_rotation_fast_dynamics_to_slow_structure`), folds $k$-step micro-histories into single macro-**Present** transitions (`temporal_folding_micro_history_to_macro_present`), and collapses quantum wave coherence $V(\rho)$ exponentially onto the classical idempotent pinch fixed point where non-commuting incompatibilities vanish (`quantum_to_classical_rg_axis_collapse`).

---

## 1. Unified Architecture & Three-Way Cross-Scale Trichotomy

```mermaid
flowchart TD
    Core["Coupled Space–Time Renormalization System<br/>Unfolding U + RG Morphism R_{k, π} (stride k ≥ 1, projection π)"]

    Core --> R1["Regime 1 · Cross-Scale Self-Similarity<br/>ExactLifting · FiberClosed · α < 1 · γ₁γ₂ ≤ 1<br/>Preserves Modal.Closed, Gfp, AG EF, Dissipation & DPI"]
    Core --> R2["Regime 2 · Cross-Scale Breaking<br/>FiberSplit · Blind Top-Down Gate · α > 1 · γ₁γ₂ > 1<br/>Refutes Macro Monitors & Escapes Finite Sublevels"]
    Core --> R3["Regime 3 · Axis Rotation & Algebraic Collapse<br/>Fast Dynamics ↔ Slow Structure · k-History → Present<br/>Wave V(ρ) → 0 onto Classical Pinch (L3 → L2)"]

    Axes["Irreducible Structural Axes (Padoa / ParamIndep)<br/>Past–Present–Future · Structure–Dynamics · Part–Whole<br/>Coarse–Fine · Bidirectional Pass-Through · Contextuality"]
    Core --> Axes
    Axes --> Diag["Internal Observer Wall<br/>Lawvere Diagonal gap_unsaid + Finite Pigeonhole"]

    R1 & R2 & R3 -. "Bounded by" .-> FW1["Firewall 1 (FinitePrefixFirewall)<br/>Finite prefix T never certifies eternal self-similarity"]
    R1 & R2 & R3 -. "Independent of" .-> FW2["Firewall 2 (ParamIndep · metaethical_firewall_universal)<br/>Dynamics & RG never entail 生生 or Unrestricted"]
```

---

## 2. How Every Axis Emerges From `(Unfolding, R_{k, π})`

| Structural Axis | Micro / Pre-RG Form | Cross-Scale RG Behavior | Machine-Checked Lean Anchor |
|---|---|---|---|
| **Past–Present–Future** | `pastReach` (`«所闭» («逆» step)`), atomic `step`, future `reach` (`«所闭» step`) | `TimeReversible` equates past and future; any `Closed` trap breaks symmetry; $k$-step micro-histories fold into one macro `Present` step | `pastReach_iff_reverse_reach`, `reversible_past_eq_future`, `absorbing_trap_breaks_reversibility`, `temporal_folding_micro_history_to_macro_present` |
| **Structure–Dynamics & Fast–Slow** | `Gfp` viability (Structure) vs. `NonStagnant` phase change (Dynamics) inside `LivingDance` | Fast intra-block dynamics condenses into invariant 2-block Structure while static micro-`slow` rotates into active macro-Dynamics (`LivingDance`); L2 fast residual decays as $\rho^n \to 0$; locking fast mode collapses macro viability | `axis_rotation_fast_dynamics_to_slow_structure`, `fast_lock_collapses_macro_structure`, `l2_fast_residual_decays_to_slow_manifold`, `l2_slow_macro_dynamics` |
| **Wave–Particle & Quantum→Classical** | Qubit complementarity $V(\rho)^2 + Z(\rho)^2 \le 1$ (`|+⟩` wave pole $V=1$, `|0⟩` particle pole $Z=1$); Pauli `X/Z` incompatibility | 2-Kraus dephasing RG `dephaseChannel η` preserves `traceDist` DPI and particle bias $Z$, contracts $V$ as $\eta^n \to 0$, and lands at $\eta=0$ on idempotent `LayerJoins.pinch` where all effects become jointly compatible | `qubit_wave_particle_tradeoff`, `ketPlus_wave_pole`, `ket0_particle_pole`, `dephaseChannel_obeys_baseDist_dpi`, `dephaseChannel_iter_visibility_tendsto_zero`, `dephaseChannel_fixes_particle_bias`, `pinch_is_rg_idempotent_fixed_point`, `quantum_to_classical_rg_axis_collapse` |
| **Part–Whole & Dissipation** | `Network` nodes and `k`-step `Trace` stretches over any `Interchange` `OrderedScale` | Temporal blocking (`trace_paired_le`) and spatial pooling (`Network.pooled`) map dissipative components to dissipative components; Willems $\gamma_1\gamma_2 \le 1$ certifies kernel vs. $\gamma_1\gamma_2 > 1$ escape | `rg_dissipative_temporal_blocking`, `rg_dissipative_spatial_pooling`, `rg_willems_small_gain_vs_escape_trichotomy` |
| **Coarse–Fine & Risk-Sensitivity** | `FiberRel R.proj` vs. `ExactLifting`; `DonskerVaradhan` $\theta \in (0, \infty)$ | Exact macro certificates exist **iff** micro `Gfp` is `FiberRel`-closed; `FiberSplit` refutes every macro monitor; $\theta \in (0,\infty)$ interpolates expectation ($\theta \to 0^+$) to minimax ($\theta \to +\infty$) | `rg_macro_pullback_exact_iff_fiber_closed`, `rg_fiber_split_refutes_macro_cert`, `rg_non_lifting_breaks_viability_witness`, `rg_dv_averaging_to_minimax_axis` |
| **Bidirectional Pass-Through** | `BidirectionalScaleLoop` pairing upward `proj` with downward `gatedStep π` | Compatible downward gating preserves micro `LivingDance`; fiber-blind top-down policies force at least one micro-fiber out of its guard in 1 step | `compatible_bidirectional_preserves_living_dance`, `blind_top_down_imposition_breaks_micro_viability` |
| **Internal Observer Wall** | Self-indexed observer `ψ` and finite-code stream `J : Nat → Nat` | Observer misses its diagonal (`gap_unsaid`), open unfolding never returns (`Unfolds.never_returns`), finite codes collide (`nat_pigeonhole_bounded`) | `internal_observer_diagonal_and_pigeonhole_wall` |

---

## 3. Padoa Independence of the Structural Axes (`AxisIndependence`)

Every independence theorem is routed through `Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep` (zero axioms `[]`):
1. `axis_temporal_asymmetry_independent_of_closure`: `Closed` invariance never entails `TimeReversible`.
2. `axis_living_dynamics_independent_of_structure`: `Gfp` viability (Structure) never entails `NonStagnant` Dynamics.
3. `axis_exact_self_similarity_independent_of_micro_viability`: micro `Gfp` viability never entails `ExactLifting`.
4. `axis_bidirectional_passthrough_independent_of_upward_soundness`: upward `forward_sound` never entails joint downward viability.
5. `axis_contextual_incompatibility_independent_of_local_viability`: local 2-context satisfiability never entails global 3-context gluing.

---

## 4. Module Ledger, Verified Receipt, Firewalls, and Honest Boundaries

**Verified Lean 4 Receipt (`leanprover/lean4:v4.30.0-rc2` · 6 December 2026 · Rows `RG1+RG2`):**
- Receipt JSON: [`scale-renormalization-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/scale-renormalization-verification.json) (SHA-256: `def2279b513cc493bb0b2daa2dd03ebbc416597af480746a2a60174ab17496e5`)
- Totals: **`160` authored theorems** (`110` strictly zero-axiom `[]` `L1` theorems), **`322` authored declarations** (`L1` union axioms `[]`; `L2`/`L3`/Root axioms strictly `⊆ {Classical.choice, Quot.sound, propext}`), **`14` negative tamper & live Lean semantic-wall tests** passing (`tampers_checked: true`, `frozen_paths_checked_untouched: true`, `--check-only` `receipt_preserved: true`).

| Module | Layer & Axiom Policy | Verified Counts | Scope & Key Theorems |
|---|---|---|---|
| [`RenormalizationCore.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/RenormalizationCore.lean) | `L1` (`Init`-only, **`0` axioms `[]`**, zero Mathlib) | `19` thms · `47` defs | `stepPow`, `RGMorphism`, `rg_comp_exactLifting`, `rg_exact_preserves_gfp_viability`, `rg_exact_preserves_open_future`, `rg_dissipative_temporal_blocking`, `rg_dissipative_spatial_pooling_neutral`, `rg_macro_pullback_exact_iff_fiber_closed`, `rg_non_lifting_breaks_viability_witness` |
| [`AxisRotationAndDuality.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/AxisRotationAndDuality.lean) | `L1` (`Init`-only, **`0` axioms `[]`**, zero Mathlib) | `11` thms · `21` defs | `pastReach_iff_reverse_reach`, `reversible_past_eq_future`, `absorbing_trap_breaks_reversibility`, `temporal_folding_micro_history_to_macro_present`, `axis_rotation_fast_dynamics_to_slow_structure`, `fast_lock_collapses_macro_structure`, `compatible_bidirectional_preserves_living_dance`, `blind_top_down_imposition_breaks_micro_viability`, `internal_observer_diagonal_and_pigeonhole_wall` |
| [`AxisIndependence.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/AxisIndependence.lean) | `L1` (`Init`-only, **`0` axioms `[]`**, zero Mathlib) | `12` thms · `10` defs | Padoa independence of the 5 axes + `l1_firewall1_finite_horizon_never_certifies_eternal_self_similarity` + `l1_firewall2_unified_axes_never_entail_normative_target` |
| [`StrideDivisibilityBoundary.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/StrideDivisibilityBoundary.lean) | `L1` (`Init`-only, **`0` axioms `[]`**, zero Mathlib) | `24` thms · `21` defs | `stepPow_mul_iff`, `rg_divisibility_preserves_exactLifting`, `rg_divisibility_preserves_gfp_viability`, `rg_divisibility_preserves_open_future`, `lax_divisibility_preserves_kernel`, `parity_even_stride_exactLifting`, `parity_odd_stride_no_macro_cert`, `stride_monotonicity_complete_boundary` |
| [`BilateralTower.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/BilateralTower.lean) | `L1` (`Init`-only, **`0` axioms `[]`**, zero Mathlib) | `44` thms · `35` defs | `BilateralTower`, `readsDelta_strict`, `readsDelta_cocycle`, `balances_coarser_bilateral`, `dissipative_coarser_bilateral`, `changes_within_relative`, `origin_aligned_stock_invariant`, `origin_aligned_global_change_ceiling`, `unaligned_bilateral_no_global_ceiling`, `bilateral_tower_complete_boundary` |
| [`PhaseTransitionAndRG.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/PhaseTransitionAndRG.lean) | `L2` (Mathlib `⊆ {Classical.choice, Quot.sound, propext}`, zero `UniversalKernel`) | `8` thms · `6` defs | `rg_subcritical_irrelevant_tendsto_zero`, `rg_critical_marginal_fixed_line`, `rg_supercritical_relevant_escapes`, `rg_willems_small_gain_vs_escape_trichotomy`, `rg_dv_averaging_to_minimax_axis`, `l2_fast_residual_decays_to_slow_manifold`, `l2_slow_macro_dynamics` |
| [`ContinuousTimeScaling.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/ContinuousTimeScaling.lean) | `L2` (Mathlib `⊆ {Classical.choice, Quot.sound, propext}`, zero `UniversalKernel`) | `18` thms · `11` defs | `ContSemigroup`, `dyadicTime`, `dyadic_nonneg_dense`, `contSemigroup_viability_iff_dyadic`, `continuous_additive_eq_linear`, `continuous_scaling_factor_unique_power_law`, `self_similar_observable_forced_power_law`, `cont_gronwall_to_discrete_rg_isomorphism`, `fbmCov_scale_self_similar`, `fbmCov_hurst_half_brownian`, `fbmCov_hurst_regime_sign`, `fbm_sub_ballistic_breaks_smoothness_wall`, `continuous_finite_horizon_cutoff_wall` |
| [`WaveParticleDecoherenceRG.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/WaveParticleDecoherenceRG.lean) | `L3` (Mathlib `⊆ {Classical.choice, Quot.sound, propext}`, zero `UniversalKernel`) | `13` thms · `6` defs | `qubit_wave_particle_tradeoff`, `ketPlus_wave_pole`, `ket0_particle_pole`, `dephaseChannel`, `dephaseChannel_obeys_baseDist_dpi`, `dephaseChannel_iter_visibility_tendsto_zero`, `dephaseChannel_fixes_particle_bias`, `pinch_is_rg_idempotent_fixed_point`, `quantum_to_classical_rg_axis_collapse` |
| [`ScaleRenormalization.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization.lean) | Root (`⊆ {Classical.choice, Quot.sound, propext}`, zero `UniversalKernel`) | `11` thms · `5` defs | `UnifiedScaleRenormalizationLaw`, `unifiedWitness`, `unified_scale_renormalization_master_theorem`, `complete_time_scale_self_similarity_boundary_theorem`, `unified_rg_firewall1_finite_prefix_cannot_certify_eternal_self_similarity` (`[]`), `unified_rg_firewall2_not_entails_unrestricted`, `unified_rg_firewall2_cannot_entail_target`, `complete_time_scale_boundary_non_entails` |

---

## 4A. Complete Time-Scale Self-Similarity Boundary (Row `RG2`)

Row `RG2` replaces the former discrete/finite-horizon gaps with necessary-and-sufficient theorems and sharp impossibility walls across three additional modules (`complete_time_scale_self_similarity_boundary_theorem`):

| Former Gap (`RG1`) | Complete Boundary (`RG2`) | Module & Axiom Policy | Key Theorems |
|---|---|---|---|
| Arbitrary stride coarsening assumed linear order `≤` | Multiplicative divisibility `(ℕ₊, ∣)` preserves `ExactLifting`, `Gfp`, `AG EF`, and `Becoming.LaxSim` kernels; `ParityStrideWitness` closes at every even `2 * m` (`m > 0`) and refutes macro `Gfp` certificates at `k = 3` and every odd `2 * m + 1` | [`StrideDivisibilityBoundary.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/StrideDivisibilityBoundary.lean) (`L1` `Init`-only, **`0` axioms `[]`**) | `rg_divisibility_preserves_exactLifting`, `rg_divisibility_preserves_gfp_viability`, `rg_divisibility_preserves_open_future`, `lax_divisibility_preserves_kernel`, `parity_even_stride_exactLifting`, `parity_odd_stride_no_macro_cert`, `stride_monotonicity_complete_boundary` |
| One-sided `ℕ`-indexed scale towers with fixed bottom level `0` | Bilateral `ℤ`-indexed `BilateralTower` proves unconditional relative balance, dissipation, and step-change bounds for any `m : ℤ, d : ℕ`, proves a global ceiling under `OriginAligned`, and refutes every global ceiling `B : ℕ` via `shiftBilateralTower` when alignment / IR cap is absent | [`BilateralTower.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/BilateralTower.lean) (`L1` `Init`-only, **`0` axioms `[]`**) | `BilateralTower.balances_coarser_bilateral`, `BilateralTower.dissipative_coarser_bilateral`, `BilateralTower.changes_within_relative`, `BilateralTower.origin_aligned_global_change_ceiling`, `unaligned_bilateral_no_global_ceiling`, `bilateral_tower_complete_boundary` |
| Discrete-time only; continuous scaling, power laws & roughness open | `ContSemigroup` ↔ bilateral dyadic tower viability iff (`[0, ∞)` on closed guard `K`); Cauchy/Lamperti forced unique power law `t ^ H * S 1`; continuous Grönwall `K ⋚ 0 ↔ exp(Kh) ⋚ 1` RG isomorphism; `fbmCov` `2H`-homogeneity with `H = 1/2` Brownian boundary & `H < 1` divergence `h^{2H}/h^2 → +∞` smoothness wall; continuous finite-horizon cutoff `(0, T]` wall | [`ContinuousTimeScaling.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/ContinuousTimeScaling.lean) (`L2` Mathlib `⊆ {Classical.choice, Quot.sound, propext}`) | `contSemigroup_viability_iff_dyadic`, `continuous_scaling_factor_unique_power_law`, `self_similar_observable_forced_power_law`, `cont_gronwall_to_discrete_rg_isomorphism`, `fbmCov_scale_self_similar`, `fbmCov_hurst_half_brownian`, `fbmCov_hurst_regime_sign`, `fbm_sub_ballistic_breaks_smoothness_wall`, `continuous_finite_horizon_cutoff_wall` |

**Non-Entailment & Scope Boundaries (`Rule 2`, `验 ⊭`, `独 ⊭`):**
- **Model–World Boundary (`验 ⊭`):** Matching a discrete prefix (`unified_rg_firewall1_finite_prefix_cannot_certify_eternal_self_similarity`) or matching a continuous power law `t ^ H` on `(0, T]` (`continuous_finite_horizon_cutoff_wall`) never certifies eternal self-similarity; empirical identification on physical, stochastic, or neural systems remains under `Rule 2`.
- **Is–Ought Boundary (`独 ⊭`):** Renormalization and time-scale invariance laws never entail `Becoming.Unrestricted` (`生生`) or any target possessing a counter-parameter (`unified_rg_firewall2_not_entails_unrestricted`, `complete_time_scale_boundary_non_entails`). Normative orientation (`生生`, [`THEWAY.md`](../../../THEWAY.md)) stands openly beside dynamics.
- **Open Mathematical Frontiers:** Full pathwise stochastic integrals / SPDEs, continuous-spacetime quantum field RG, and infinite-dimensional Type II/III von Neumann operator algebras remain beyond these discrete, bilateral-tower, continuous-semigroup, and second-moment covariance theorems.

---

## 5. Reproducible Local Verification (`AGENTS.md` Rule 7: Local Only)

```sh
cd experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization
python3 -B -O check_scale_renormalization.py
python3 -B -O check_scale_renormalization.py --check-only
```
