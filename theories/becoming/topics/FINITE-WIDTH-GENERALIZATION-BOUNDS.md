# Finite-Width Non-Asymptotic Generalization Bounds: Five Closed Routes, Three Structural Walls, and the Rich-Regime Frontier (`SLB5`)

[Formal Kernel](../KERNEL.md) · [08-METHOD §8](../chapters/08-METHOD.md#known-results) · [Deep Formal Closures (`DFC1`)](DEEP-FORMAL-CLOSURES.md) · [Tests Ledger](../../../TESTS.md) · [The Way](../../../THEWAY.md) · **English** · [中文](FINITE-WIDTH-GENERALIZATION-BOUNDS.zh.md)

*Row `SLB5`, 8–9 December 2026 (`Seeing the Way` `见道`: `理 ⊢ · 验 ⊭ · 独 ⊭`).*
*Verification status: **Machine-verified under Lean `v4.30.0-rc2` (`0` warnings, `0` custom axioms — standard `[propext, Classical.choice, Quot.sound]` only, `--with-tampers` `33/33` passed, `kernel_checked: True` across all `22` submodules + root). Package totals: `476` theorems / `744` declarations / `1,821` environment constants (`6` new `SLB5` modules: `213` theorems / `321` declarations / `865` env constants); receipt SHA-256 `043f0ee5d084199847b99c7e23cfad36efd7453abdb06300224a24ffc61648c1`.***

> **Worktree & hotspot isolation note:** Per `AGENTS.md` Rule 6 and Rule 7, all `SLB5` work executes strictly locally on `antigravity/slb5-finite-width-gen-20261208` with zero remote pushes, zero metered compute, zero edits to `HOTSPOT_GENERATED` files, `living-lenses.json`, or `08-METHOD.md`, wired cleanly atop sibling `SLB4` (`8f925a490e1a` on `main`).

---

## 1. Scope, Problem Statement & Epistemic Discipline

Following [Ren's 8 December directives](../../../sources/15-codex-theory-conversations/2026-12-08-slb5-finite-width-generalization.md), `SLB5` closes the remaining analytic and probability gaps required to formalize **all five mainstream finite-width, non-asymptotic generalization bound routes** of modern statistical learning theory inside [`StatisticalLearningBounds`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds.lean), alongside the **three structural impossibility walls** showing where uniform-convergence, static-regularizer, and manifold-only bounds break, and a sharp statement of what remains genuinely open in contemporary theory.

Building atop the existing `main` foundation (`VCRademacher`, `PACBayes`, `UniformStability`, `AlmostSureConsistency`, `ImplicitBias`, `NoStaticRegularizerWall`, `LazyRichPhaseTransition`, `MaxMarginOptimizerGeometry`, `FlatnessStability`, `HomogeneousKKTImplicitBias`, `DeepMatrixBalanceAndRank`, `ManifoldFlatnessDriftAndFiberWall`), `SLB5` adds six Lean 4 Mathlib-periphery modules using only Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Five closed finite-width non-asymptotic routes (`Proved`):**
   - **Route 1 — Continuous PAC-Bayes & Compression (`ContinuousPACBayesAndCompression`):** Arbitrary measurable parameter spaces, closed-form isotropic Gaussian KL, `L`-layer spectral perturbation stability, Neyshabur–Bhojanapalli–Srebro (2018) finite-width spectral PAC-Bayes margin bound, Arora–Ge–Neyshabur–Zhang (2018) compression bound, and flat-vs-sharp non-vacuous witness.
   - **Route 2 — Width-Free Rademacher & Covering / Dudley / BFT (`WidthFreeRademacherAndCovering`):** Finite-sample Ledoux–Talagrand contraction, positive-homogeneous `exp`/`cosh` ReLU peeling, Golowich–Rakhlin–Shamir (2018) width-free Rademacher bound, dyadic Dudley entropy-integral chaining, Maurey empirical `L_{2,1}` covering, Bartlett–Foster–Telgarsky (2017) spectral-norm margin generalization bound, and norm-product blowup wall.
   - **Route 3 — Information-Theoretic MI & CMI (`InformationTheoreticCMI`):** Variational KL decoupling via Donsker–Varadhan, Xu–Raginsky (2017) mutual-information bound, Steinke–Zakynthinou (2020) supersample conditional mutual-information (CMI) bound (`≤ m log 2` always finite), and deterministic MI-infinite vs. CMI-finite wall.
   - **Route 4 — Finite-Step HRS SGD Stability (`FiniteStepSGDStability`):** Hardt–Recht–Singer (2016) convex `1`-Lipschitz non-expansiveness (`η ≤ 2 / β`), nonconvex `(1 + η β)`-expansiveness, convex `T`-step stability, nonconvex Theorem 3.12 burn-in stability with decaying step size `η_t ≤ c / t`, and large-step exponential divergence wall.
   - **Route 5 — Matrix Concentration, Finite-Width NTK & Benign Overfitting (`FiniteWidthNTKAndBenignOverfitting`):** Frobenius-Hoeffding and `1/4`-sphere-net operator concentration, Weyl `λ_min(K_0)` initialization stability, finite-width GD exponential convergence with `O(1 / sqrt w)` drift, Arora–Du–Hu–Li–Wang (2019) finite-width NTK generalization bound, Bartlett–Long–Lugosi–Tsigler (2020) diagonal covariance effective-rank benign overfitting decomposition, and small-effective-rank variance wall.
2. **Three structural walls (`NagarajanKolterWall` + existing `NoStaticRegularizerWall` & `ManifoldFlatnessDriftAndFiberWall`):**
   - **Wall 1 — Nagarajan–Kolter Uniform-Convergence Vacuity (`nagarajanKolter_uniform_convergence_vacuous_wall`):** High-probability SGD outputs admit sign-flipped twin datasets with identical marginal distribution where empirical risk flips from `0` to `1`, forcing two-sided uniform convergence over any covering hypothesis class to be vacuous (`≥ 1 - ε`).
   - **Wall 2 — No Static Regularizer (`NoStaticRegularizerWall`):** Razin–Cohen `2 × 2` matrix completion norm divergence, initialization-dependent GD non-representability, and cyclic choice argmin impossibility.
   - **Wall 3 — Uncoupled OOD `FiberSplit` (`ManifoldFlatnessDriftAndFiberWall`):** Any implicit-bias selector reading only training-manifold observables is blind to parameter states splitting on an uncoupled out-of-distribution predicate (`Becoming.Kernel.Modal.FiberSplit`).
3. **Dual Non-Entailment Boundaries (`验 ⊭`, `独 ⊭`) & Open Frontier:**
   - **Model–World Boundary (`验 ⊭`):** Finite passing training/validation prefixes never certify asymptotic or out-of-sample generalization (`Becoming.Kernel.Modal.agree_refutes_closed_cert`).
   - **Is–Ought Boundary (`独 ⊭`):** Generalization laws never entail normative goals, risk tolerances, or evaluative choices (`Becoming.Kernel.Modal.ParamIndep`; stance lives openly in [`THEWAY.md`](../../../THEWAY.md)).
   - **Open Frontier (Rich-Regime General Distributions):** Non-vacuous, algorithm-tight, distribution-general bounds for deep non-linear feature-learning ("rich-regime") networks trained beyond the NTK kernel regime on arbitrary natural data remain genuinely open in statistical learning theory and are explicitly *not* claimed as closed.

---

## 2. Five Closed Finite-Width Non-Asymptotic Routes

| Route | Module | Upstream Reuse | Core Verified Theorems (`Proved`) | Sharpness / Failure Wall (`Wall`) |
|---|---|---|---|---|
| **1. Continuous PAC-Bayes & Compression** | [`ContinuousPACBayesAndCompression.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/ContinuousPACBayesAndCompression.lean) | `InfiniteDimOperational.MeasureDonskerVaradhan`, `StatisticalLearningBounds.PACBayes`, `ProbabilisticLearning.Agnostic` | `contPacBayes_catoni_high_prob`, `contPacBayes_gaussian_kl_closed_form`, `contPacBayes_deep_layer_perturbation_bound`, `contPacBayes_spectral_margin_generalization`, `contPacBayes_compression_generalization` | `contPacBayes_flatness_nonvacuous_wall` (sharp zero-loss interpolant vacuous vs. flat minimum non-vacuous) |
| **2. Width-Free Rademacher & Covering (BFT)** | [`WidthFreeRademacherAndCovering.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/WidthFreeRademacherAndCovering.lean) | `StatisticalLearningBounds.VCRademacher` (`empRademacher`, `massart_finite_bound`) | `rademacher_ledoux_talagrand_contraction`, `rademacher_relu_peeling_step`, `rademacher_golowich_rakhlin_shamir_width_free`, `covering_dudley_chaining_bound`, `covering_maurey_matrix_l21_bound`, `covering_bartlett_foster_telgarsky_bound` | `rademacher_norm_blowup_wall` (`∏ M_l = 2^L` makes norm-based bound `> 1` on 1-bit linear separator) |
| **3. Information-Theoretic MI & CMI** | [`InformationTheoreticCMI.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/InformationTheoreticCMI.lean) | `InfiniteDimOperational.MeasureDonskerVaradhan`, `ProbabilityCore.DonskerVaradhan` | `infoGen_decoupling_kl_bound`, `infoGen_xu_raginsky_mi_bound`, `infoGen_steinke_zakynthinou_cmi_bound` | `infoGen_deterministic_mi_infinite_cmi_finite_wall` (deterministic injective learner has unbounded/`⊤` MI yet `CMI ≤ log 2`) |
| **4. Finite-Step HRS SGD Stability** | [`FiniteStepSGDStability.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/FiniteStepSGDStability.lean) | `StatisticalLearningBounds.UniformStability` | `hrs_convex_smooth_gd_nonexpansive`, `hrs_nonconvex_smooth_gd_expansive`, `hrs_convex_sgd_expected_stability`, `hrs_nonconvex_sgd_burnin_stability` | `hrs_large_step_instability_wall` (`η > 2 / β` causes exponential `\|η β - 1\|^T → ∞` divergence) |
| **5. Matrix Conc., NTK & Benign Overfitting** | [`FiniteWidthNTKAndBenignOverfitting.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/FiniteWidthNTKAndBenignOverfitting.lean) | `InfiniteDimOperational.HighDimProbAndSmoothing`, `StatisticalLearningBounds.ImplicitBias` | `matrixConc_frob_hoeffding_tail`, `matrixConc_sphere_net_operator_tail`, `ntk_finite_width_gram_init_concentration`, `ntk_finite_width_trajectory_stability_and_convergence`, `ntk_finite_width_nonasymptotic_generalization`, `benignOverfitting_minNorm_excess_risk_decomp` | `benignOverfitting_small_effective_rank_wall` (`R_k(Σ) = O(n)` forces non-vanishing variance) |

### 2.1 Continuous PAC-Bayes & Compression (`ContinuousPACBayesAndCompression`)

1. **Measurable-space Catoni lifting (`contPacBayes_catoni_high_prob`):** Lifts the finite-set PAC-Bayes bound from [`PACBayes.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/PACBayes.lean) (`empRisk_neg_centered_mgf_le`) to arbitrary `[MeasurableSpace W]` posteriors `Q` and priors `P` via measure-theoretic Donsker–Varadhan (`measure_dv_gap_eq_kl`).
2. **Closed-form Gaussian KL (`contPacBayes_gaussian_kl_closed_form`):** Proves `KL(N(w, σ² I_d) ‖ N(w_0, σ² I_d)) = (1 / (2 * σ²)) * ∑ i, (w i - w_0 i)^2` for product `gaussianReal` measures on `Fin d → ℝ`, eliminating any finite-discretization proxy.
3. **Finite-width `L`-layer perturbation & spectral margin (`contPacBayes_deep_layer_perturbation_bound`, `contPacBayes_spectral_margin_generalization`):** Bounds `‖f_{W+U}(x) - f_W(x)‖` across `L` layers with `1`-Lipschitz zero-preserving activations and combines it with Gaussian posterior perturbation to yield the finite-width Neyshabur–Bhojanapalli–Srebro (2018) spectral-norm margin generalization bound.
4. **Compression & flatness separation (`contPacBayes_compression_generalization`, `contPacBayes_flatness_nonvacuous_wall`):** Formalizes Arora–Ge–Neyshabur–Zhang (2018) compression over `r`-parameter discrete codes and exhibits an explicit sharpness-vs-flatness witness where a flat minimum achieves a strictly non-vacuous PAC-Bayes risk certificate while a sharp zero-empirical-risk interpolant becomes vacuous.

### 2.2 Width-Free Rademacher & Covering / Dudley / BFT (`WidthFreeRademacherAndCovering`)

1. **Contraction & ReLU peeling (`rademacher_ledoux_talagrand_contraction`, `rademacher_relu_peeling_step`):** Proves finite-sample Ledoux–Talagrand contraction `empRademacher m (φ ∘ F) ≤ L * empRademacher m F` by coordinate induction over `Fin m`, plus one-layer `exp`/`cosh` moment peeling for `1`-Lipschitz positive-homogeneous activations under Frobenius norm bounds `‖W‖_F ≤ M`.
2. **Width-free depth scaling (`rademacher_golowich_rakhlin_shamir_width_free`):** Iterates peeling across `L` layers to obtain `O(sqrt L * (∏ M_l) * B_X / sqrt m)` finite-sample Rademacher and margin bounds with **zero dependence on layer widths**.
3. **Dudley chaining, Maurey `L_{2,1}` & BFT (`covering_dudley_chaining_bound`, `covering_maurey_matrix_l21_bound`, `covering_bartlett_foster_telgarsky_bound`):** Derives dyadic Dudley entropy-integral chaining from [`VCRademacher.massart_finite_bound`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/VCRademacher.lean#L330), Maurey empirical covering for matrix products, and the Bartlett–Foster–Telgarsky (2017) finite-width spectral/`L_{2,1}` margin generalization bound.
4. **Norm-blowup wall (`rademacher_norm_blowup_wall`):** Demonstrates that rescaling/redundant layers with `∏ M_l = 2^L` drive norm-based Rademacher bounds above `1` even on a 1-bit linear separator.

### 2.3 Information-Theoretic MI & CMI (`InformationTheoreticCMI`)

1. **Variational decoupling (`infoGen_decoupling_kl_bound`):** Combines `measure_dv_gap_eq_kl` with sub-Gaussian MGF bounds to prove `|E_{P_{W,S}}[f] - E_{P_W ⊗ P_S}[f]| ≤ sqrt(2 * σ^2 * klDiv P_{W,S} (P_W ⊗ P_S))`.
2. **Xu–Raginsky MI (`infoGen_xu_raginsky_mi_bound`):** Specializes decoupling to empirical generalization error bounded by `sqrt(2 * σ^2 / m * I(W; S))` (and `sqrt(I(W; S) / (2 * m))` for `[0, 1]`-bounded loss).
3. **Steinke–Zakynthinou CMI (`infoGen_steinke_zakynthinou_cmi_bound`):** Introduces a paired supersample `Z_tilde : Fin m → Bool → Z` and uniform selector `U : Fin m → Bool`, bounding generalization by `sqrt(2 / m * I(W; U | Z_tilde))`, which is **always finite** (`I(W; U | Z_tilde) ≤ m * log 2`).
4. **MI vs. CMI wall (`infoGen_deterministic_mi_infinite_cmi_finite_wall`):** Constructs a deterministic injective learner on continuous/infinite support whose mutual information `I(W; S)` diverges while supersample CMI remains bounded by `log 2`.

### 2.4 Finite-Step HRS SGD Stability (`FiniteStepSGDStability`)

1. **Gradient-step Lipschitz moduli (`hrs_convex_smooth_gd_nonexpansive`, `hrs_nonconvex_smooth_gd_expansive`):** Proves `1`-Lipschitz non-expansiveness for `β`-smooth convex objectives when `0 < η ≤ 2 / β`, and `(1 + η * β)`-Lipschitz expansiveness for `β`-smooth nonconvex objectives.
2. **Convex `T`-step SGD (`hrs_convex_sgd_expected_stability`):** Chains non-expansiveness into [`UniformStability.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/UniformStability.lean) to derive `≤ (2 * L^2 / m) * ∑ η_t` replace-one stability and expected generalization gap.
3. **Nonconvex burn-in stability (`hrs_nonconvex_sgd_burnin_stability`):** Formalizes Hardt–Recht–Singer (2016) Theorem 3.12: conditioning on the first `t_0` steps before the differing sample is drawn yields `≤ t_0 / m + (2 * L^2 / m) * ∑_{t > t_0} η_t ∏_{s > t} (1 + η_s * β)` and for `η_t ≤ c / t` gives the explicit `O(T^(c * β / (c * β + 1)) / m)` nonconvex finite-step generalization bound.
4. **Large-step instability wall (`hrs_large_step_instability_wall`):** Shows explicitly on a quadratic objective that `η > 2 / β` produces exponential divergence `|η * β - 1|^T → ∞`.

### 2.5 Matrix Concentration, Finite-Width NTK & Benign Overfitting (`FiniteWidthNTKAndBenignOverfitting`)

1. **Finite-sample matrix concentration (`matrixConc_frob_hoeffding_tail`, `matrixConc_sphere_net_operator_tail`):** Combines entrywise Hoeffding tails (`HighDimProbAndSmoothing.hoeffding_sample_mean_two_sided_tail`) with `‖M‖_op ≤ ‖M‖_F`, and establishes a `1/4`-sphere-net operator-norm tail bound (`‖M‖_op ≤ 2 * sup_{u ∈ N} |uᵀ M u|`).
2. **Finite-width NTK convergence & generalization (`ntk_finite_width_gram_init_concentration`, `ntk_finite_width_trajectory_stability_and_convergence`, `ntk_finite_width_nonasymptotic_generalization`):** Via Weyl's inequality `λ_min(K_0) ≥ λ_min(K_∞) - ‖K_0 - K_∞‖_op`, proves an explicit finite-width threshold `w ≥ C(n, B, λ_0, δ)` guaranteeing `λ_min(K_0) ≥ λ_0 / 2`, exponential GD convergence `(1 - η * λ_0 / 4)^t * ‖f_0 - y‖`, `O(1 / sqrt w)` parameter drift, and the Arora–Du–Hu–Li–Wang (2019) non-asymptotic generalization bound `O(sqrt(yᵀ K_∞⁻¹ y / n) + poly(n, 1/λ_0) / sqrt w + sqrt(log(1/δ)/n))`.
3. **Benign overfitting & effective-rank wall (`benignOverfitting_minNorm_excess_risk_decomp`, `benignOverfitting_small_effective_rank_wall`):** Formalizes the Bartlett–Long–Lugosi–Tsigler (2020) bias-variance decomposition on diagonal covariance `Σ = diag(λ_j)` with effective ranks `r_k(Σ), R_k(Σ)`, proving vanishing excess variance when `R_k(Σ) ≫ n` and exhibiting an explicit variance lower-bound wall when `R_k(Σ) = O(n)`.

---

## 3. Three Structural Walls & Dual Non-Entailment Boundaries (`验 ⊭`, `独 ⊭`)

| Wall / Boundary | Formal Module & Theorem | What Fails |
|---|---|---|
| **Wall 1: Uniform-Convergence Vacuity** | [`NagarajanKolterWall.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/NagarajanKolterWall.lean) (`nagarajanKolter_uniform_convergence_vacuous_wall`) | On `(y * μ, x_tilde)` with identical-law sign-flipped twin sample `S_neg`, SGD output `A(S)` achieves `empRisk S = 0` and tiny test risk, yet `empRisk S_neg (A S) = 1`, making two-sided uniform convergence `≥ 1 - ε` vacuous over any class covering high-probability SGD outputs. |
| **Wall 2: No Static Regularizer** | [`NoStaticRegularizerWall.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/NoStaticRegularizerWall.lean) (`no_coercive_static_regularizer_explains_rank1_limit`, `no_static_regularizer_for_path_dependent_choice`, `cyclic_choice_refutes_any_static_regularizer`) | Gradient-based implicit bias cannot in general be represented as minimizing a static regularizer `R(w)` (Razin–Cohen `2 × 2` rank-1 norm divergence, initialization-dependent GD endpoints, cyclic choice). |
| **Wall 3: Uncoupled OOD `FiberSplit`** | [`ManifoldFlatnessDriftAndFiberWall.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/ManifoldFlatnessDriftAndFiberWall.lean) (`manifoldDrift_implicit_bias_blind_to_uncoupled_fiber`, `manifoldDrift_uncoupled_ood_fiber_witness`) | Any selector depending solely on training-manifold observables is blind to parameter pairs splitting on an uncoupled out-of-distribution predicate. |
| **Synthesis & Dual `⊭`** | [`NagarajanKolterWall.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/NagarajanKolterWall.lean) (`slb5_three_wall_boundary_synthesis`) | Joins all three structural walls with `验 ⊭` (`agree_refutes_closed_cert`) and `独 ⊭` (`ParamIndep`). |

### Honest Open Frontier: Rich-Regime General Distributions

While `SLB5` closes all five established finite-width non-asymptotic routes and the three structural walls, **one frontier remains genuinely open in contemporary statistical learning theory** and is explicitly marked open here:

- **Rich-regime general-distribution generalization:** Beyond the lazy/NTK kernel regime (where weights stay within `O(1 / sqrt w)` of initialization), deep non-linear neural networks undergo genuine feature learning (`SLB3` `LazyRichPhaseTransition`, `HomogeneousKKTImplicitBias`, `DeepMatrixBalanceAndRank`), yet no tight, non-vacuous, algorithm-specific, distribution-general finite-width generalization theorem is known in full generality without restrictive data, margin, compression, or stability assumptions.

---

## 4. Verification Reproducibility & Repo-Wide Gate Status

- **Package verification (`check_statistical_learning_bounds.py --with-tampers`, Lean `v4.30.0-rc2`, `0` warnings, `0` custom axioms, `33/33` tampers passed, `kernel_checked: True`):**
  - Receipt: [`statistical-learning-bounds-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/statistical-learning-bounds-verification.json) (SHA-256 `043f0ee5d084199847b99c7e23cfad36efd7453abdb06300224a24ffc61648c1`).
  - Package totals across `22` submodules + import-only root `StatisticalLearningBounds`: **`476` theorems / `744` declarations (`1,821` environment constants)** (prior `16` modules including `SLB4` EoS: `263` theorems / `423` declarations / `956` env constants; `6` new `SLB5` modules: **`213` theorems / `321` declarations / `865` env constants**):
    - `ContinuousPACBayesAndCompression`: `30` theorems / `36` declarations (`103` env constants)
    - `WidthFreeRademacherAndCovering`: `75` theorems / `99` declarations (`221` env constants)
    - `InformationTheoreticCMI`: `16` theorems / `27` declarations (`75` env constants)
    - `FiniteStepSGDStability`: `22` theorems / `36` declarations (`108` env constants)
    - `FiniteWidthNTKAndBenignOverfitting`: `47` theorems / `81` declarations (`276` env constants)
    - `NagarajanKolterWall`: `23` theorems / `42` declarations (`82` env constants)
- **Repo-wide non-Lean gates (`EXACT_LEAN=0` on `antigravity/slb5-finite-width-gen-20261208`):**
  - Verified clean (`check_periphery.py --check-stale`, `unittest` `test_lean_manifest_sync` + `test_anti_drift_gates` + `test_duplicate_theorems`, `board.py check`, `research.py links`), with `theories/becoming/results/data/living-lenses.json` left untouched for `HC1`.
