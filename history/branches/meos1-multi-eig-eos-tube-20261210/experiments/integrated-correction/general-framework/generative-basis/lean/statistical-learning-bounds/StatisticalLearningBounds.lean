import StatisticalLearningBounds.VCRademacher
import StatisticalLearningBounds.PACBayes
import StatisticalLearningBounds.BanditBlindness
import StatisticalLearningBounds.ImplicitBias
import StatisticalLearningBounds.UniformStability
import StatisticalLearningBounds.AlmostSureConsistency
import StatisticalLearningBounds.NoStaticRegularizerWall
import StatisticalLearningBounds.LazyRichPhaseTransition
import StatisticalLearningBounds.MaxMarginOptimizerGeometry
import StatisticalLearningBounds.FlatnessStability
import StatisticalLearningBounds.HomogeneousKKTImplicitBias
import StatisticalLearningBounds.DeepMatrixBalanceAndRank
import StatisticalLearningBounds.ManifoldFlatnessDriftAndFiberWall
import StatisticalLearningBounds.EdgeOfStabilitySelfStabilization
import StatisticalLearningBounds.NonHomogeneousDiscreteEoS
import StatisticalLearningBounds.EdgeOfStabilityWalls
import StatisticalLearningBounds.ContinuousPACBayesAndCompression
import StatisticalLearningBounds.InformationTheoreticCMI
import StatisticalLearningBounds.WidthFreeRademacherAndCovering
import StatisticalLearningBounds.FiniteStepSGDStability
import StatisticalLearningBounds.NagarajanKolterWall
import StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting
import StatisticalLearningBounds.AttentionTrainingAndICL
import StatisticalLearningBounds.LoRATangentAndNonlinearAblation
import StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1
import StatisticalLearningBounds.AdamWLayerNormResidualDynamics
import StatisticalLearningBounds.DiscreteMetastabilityAndStaircase
import StatisticalLearningBounds.OnlineRLVRAndMuPGeometry
import StatisticalLearningBounds.MultiEigenvalueEoSTube

/-!
# Statistical Learning Bounds Root Umbrella (`StatisticalLearningBounds`)

Frontier F1 (Row WF0) + Row I67 + Row SLB2 + Row SLB4 + Row SLB5 + Row TAD1 + Row SLB6 + Row SLB7 + Row DLF1 + Row MEOS1 import-only root barrel uniting:
- `StatisticalLearningBounds.VCRademacher` (Sauer–Shelah, signed Rademacher / Massart bound,
  VC expected & high-probability uniform convergence, Wall A + `Becoming.FreeMass.shattering_wall`).
- `StatisticalLearningBounds.PACBayes` (Catoni high-probability PAC-Bayes bound via
  `ProbabilityCore.DonskerVaradhan` + `ProbabilisticLearning.Agnostic`, Gibbs posterior optimality
  & uniqueness, Wall B zero-support & vanishing-prior blowup).
- `StatisticalLearningBounds.BanditBlindness` (finite discrete adaptive bandit transcripts,
  modal blindness refutation, finite Pinsker, adaptive KL chain rule, `WaldChernoff.binary_kl_dpi`
  join, `Ω(√T)` minimax lower bound, Explore-Then-Commit upper bound, active-probe widening
  separation via `Becoming.Kernel.Modal.widening_refines_separates`, Wall C linear regret).
- `StatisticalLearningBounds.ImplicitBias` (minimum-norm interpolant span characterization,
  genuine finite-sample Gram cocoercivity on feature span, GD linear convergence, two-layer
  variational `ℓ₂`-to-`ℓ₁` identity & strict separation, Wall D off-span initialization via
  `ProbabilisticLearning.UpdatesKeepFree.trajectory_keeps_orthogonal`).
- `StatisticalLearningBounds.UniformStability` (replace-one uniform stability expected gap via
  coordinate-swap symmetry, inductive McDiarmid bounded-difference concentration, Bousquet–Elisseeff
  high-probability generalization bound, `λ`-ridge regularized ERM `O(L²/(λm))` stability, and
  Wall E unstable lookup memorizer vs. `0`-stable constant learner).
- `StatisticalLearningBounds.AlmostSureConsistency` (infinite product `streamDraws`, prefix
  projection, countable finite-VC uniform tail bound, Borel–Cantelli almost-sure uniform
  convergence & approximate ERM consistency, and Wall F infinite-VC memorizer failure).
- `StatisticalLearningBounds.NoStaticRegularizerWall` (Razin–Cohen `2 × 2` matrix completion
  rank-1 norm-divergence wall, path-dependent GD initialization non-representability joined to
  `ImplicitBias.off_span_init_defeats_min_norm`, and cyclic choice argmin impossibility).
- `StatisticalLearningBounds.LazyRichPhaseTransition` (Woodworth et al. diagonal-network
  hyperbolic Bregman potential `QAlpha`, KKT global optimality, `α → ∞` lazy `ℓ₂` limit,
  `α → 0⁺` rich `ℓ₁` limit, and concrete `![2, 1]` phase-separation witness).
- `StatisticalLearningBounds.MaxMarginOptimizerGeometry` (exponential loss norm divergence,
  Soudry log-loss margin ratio & directional floor, `ℓ₂` GD vs `ℓ₁` SignGD dual steepest descent,
  and concrete 2D max-`ℓ₂` vs max-`ℓ_∞` generalization sign separation).
- `StatisticalLearningBounds.FlatnessStability` (Edge-of-Stability `2 / η` spectral threshold
  on `Becoming.Representation.rate`, 2-layer hyperbola normal-curvature flatness filter, tighter
  label-noise SGD stability bound, and Wall H non-normal transient kickout via
  `Becoming.Representation.nonnormal_damped_transient_amplification_wall`).
- `StatisticalLearningBounds.HomogeneousKKTImplicitBias` (Lyu–Li Euler homogeneous identity,
  normalized margin monotonicity along gradient flow, KKT stationarity of aligned limit
  directions, and nonconvex `2`-homogeneous KKT suboptimality wall).
- `StatisticalLearningBounds.DeepMatrixBalanceAndRank` (deep linear network layerwise Gram
  balance conservation `W_{l+1}ᵀ W_{l+1} - W_l W_lᵀ` and depth-2 logistic singular-mode
  exponential separation).
- `StatisticalLearningBounds.ManifoldFlatnessDriftAndFiberWall` (zero-loss manifold 2-step
  label-noise SGD trace-sharpness drift along `-∇_M Tr(H)` and `Becoming.Kernel.Modal.FiberSplit`
  uncoupled OOD deployment blindness wall).
- `StatisticalLearningBounds.EdgeOfStabilitySelfStabilization` (Mathlib symmetric-matrix
  spectral sharpness `eos_sharpness`, Hellmann–Feynman cubic derivative, local non-homogeneous
  cubic self-stabilization below `2 / η`, and Central Flow equilibrium variance / projected
  gradient drift / strict descent).
- `StatisticalLearningBounds.NonHomogeneousDiscreteEoS` (biased non-homogeneous factorization
  breaking homogeneity and layer balance with exact `u^2 + v^2 < 2 / η - 1` flatness region,
  plus exact softening potential progressive sharpening and period-2 bifurcation `2/η < a < 4/η`).
- `StatisticalLearningBounds.EdgeOfStabilityWalls` (hardening blowup Wall 1, ReLU kink
  non-differentiability Wall 2, period-2 positive-loss trap Wall 3, uncoupled OOD `FiberSplit` +
  finite-prefix `验 ⊭` + evaluative `独 ⊭` Wall 4, and `eos_SLB4Synthesis`).
- `StatisticalLearningBounds.ContinuousPACBayesAndCompression` (continuous-measure Catoni
  PAC-Bayes via `MeasureDonskerVaradhan`, product/Gaussian KL closed form, multi-layer
  perturbation & spectral-margin PAC-Bayes, finite-code compression generalization, and flat vs.
  sharp non-vacuous PAC-Bayes witness).
- `StatisticalLearningBounds.InformationTheoreticCMI` (Xu–Raginsky subgaussian mutual-information
  generalization bound, Steinke–Zakynthinou conditional mutual information `CMI ≤ m log 2` bound,
  and deterministic injective learner `MI = ⊤` vs. `CMI ≤ log 2` separation wall).
- `StatisticalLearningBounds.WidthFreeRademacherAndCovering` (Ledoux–Talagrand vector contraction,
  Golowich–Rakhlin–Shamir moment-peeling width-free depth-`√L` bound, dyadic Dudley chaining,
  Maurey `L_{2,1}` covering & Bartlett–Foster–Telgarsky spectral-normalized bound, and exponential
  layer-norm product sharpness wall).
- `StatisticalLearningBounds.FiniteStepSGDStability` (Hardt–Recht–Singer convex smooth
  non-expansiveness and `O(T/m)` stability, nonconvex `O(T^{c/(1+c)}/m)` burn-in stability, and
  `η > 2/β` large-step quadratic instability wall).
- `StatisticalLearningBounds.NagarajanKolterWall` (high-dimensional `1`-epoch SGD twin-sample
  Nagarajan–Kolter uniform-convergence vacuity wall and `slb5_ThreeWallBoundarySynthesis` uniting
  Nagarajan–Kolter, Razin–Cohen, OOD `FiberSplit`, `验 ⊭`, and `独 ⊭`).
- `StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting` (matrix Frobenius/operator-norm
  concentration, Weyl `λ_min` stability & finite-width NTK initialization/trajectory stability
  and Rademacher generalization, plus Bartlett–Long–Lugosi–Tsigler benign overfitting excess-risk
  decomposition, vanishing-variance bound, and `R_k(Σ) = O(n)` small-effective-rank wall).
- `StatisticalLearningBounds.AttentionTrainingAndICL` (Tarzanagh–Li–Thrampoulidis–Oymak single-layer
  Softmax Attention-SVM score-gradient alignment, KKT stationarity & local suboptimality wall,
  unnormalized linear attention 1-step GD equivalence, zero-weight-update continuous ICL hijack
  `Becoming.Kernel.Modal.FiberSplit` blindness wall, and two-layer causal induction-head Stage-1
  previous-token alignment, Stage-2 exact bigram copy convergence, and 1-layer bigram `FiberSplit`
  impossibility wall).
- `StatisticalLearningBounds.LoRATangentAndNonlinearAblation` (explicit bilinear LoRA `W_0 + B A`
  tangent space `rank ≤ 2r` & Frobenius orthogonal complement, exact GD curvature decomposition,
  zero-init saddle wall, continuous layer balance conservation, `finrank` + Bessel rank-deficiency
  Frobenius lower bound `≥ (k - r) σ_min²`, `k`-dim subspace & Frobenius matrix ablation Pareto
  walls for `CONV2-H2`, Rank-1 conjunctive ablation backlash for `EX5-H2`, and 3-XOR degree-≤2
  orthogonality + cubic `Ω(1/ε)` trap vs. depth-sufficient countermodel for `EX7-H3`/`CONV2-H3`).
- `StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1` (anisotropic SGD noise covariance
  `Σ` strict-saddle exponential escape vs. orthogonal-noise trapping wall, exact discrete
  Fokker–Planck generator `O(η²)` remainder without Brownian/Itô axioms, `MeanValue` Euler defect
  + `DiscreteGronwall` finite-horizon `L²` ODE shadowing, state-dependent discrete Chernoff–Azuma
  & Mathlib `HasCondSubgaussianMGF` bridge, `η > 2/L` shadowing breakdown, endogenous Woodworth
  `Q_α` ↔ `CS1` bidirectional care-cliff reversal, Lyu–Li eval-cue KKT local attractor + `FiberSplit`
  for `EX1-LLM G1b H1`, and dual boundaries `验 ⊭` / `独 ⊭`).
- `StatisticalLearningBounds.AdamWLayerNormResidualDynamics` (decoupled AdamW EMA Cauchy–Schwarz
  step bound & absorbing `L_∞` box contraction vs. `η λ > 2` overshoot wall, Pre-RMSNorm scale
  invariance -> exact Kosson–Messmer–Jaggi spherical rotational equilibrium `η_eff = √(η λ (2 - η λ))`
  for BOTH scale-invariant SGD-WD and normalized-step AdamW vs. `λ = 0` norm inflation, exponential
  decay of LoRA layer imbalance `Bᵀ B - A Aᵀ` breaking GD conservation, 2-layer rank `≤ 2r` vs.
  3-layer residual LoRA rank-3 breakdown & `O(1/R)` RMSNorm weak slow-harm suppression,
  optimizer-driven GD `L₂` vs. SignGD/AdamW `L_∞` endogenous `CS1` bidirectional care-cliff reversal,
  and dual boundaries `验 ⊭` / `独 ⊭`).
- `StatisticalLearningBounds.DiscreteMetastabilityAndStaircase` (zero-Itô finite-state Markov
  killed-distribution dominance & Cheeger conductance bounds `P(τ ≤ T) ≤ T Φ(A)` and
  `E[τ] > 1 / (2 Φ(A))`, exponential false-safety audit window, exact discrete birth–death Poisson
  hitting-time formula with matching Freidlin–Wentzell bounds `2 exp(β ΔV) ≤ T_β(0) ≤ 2 N² exp(β ΔV)`
  and sharp large-deviation limit `log(T_β(0)) / β → ΔV`, RLVR verifier-tilt exponential barrier
  collapse + verifier `FiberSplit`, arbitrary-`n` Boolean Walsh–Fourier orthonormality, pure `k`-parity
  low-order zero-gradient wall vs. Abbe leap-1 staircase sequential unlocking resolving `EMP1-E2b`,
  and dual boundaries `验 ⊭` / `独 ⊭`).
- `StatisticalLearningBounds.OnlineRLVRAndMuPGeometry` (Gap 4 / `DLF1`: exact equivalence between
  online multiplicative RLVR/GRPO and `tiltedLaw`, monotone `pass@1` rise with `H(π_t) → 0` and
  exponential `pass@k` coverage collapse under zero KL, Donsker–Varadhan KL-floor support and
  `pass@k` / entropy preservation, verifier-only `FiberSplit`, two-layer `abc`-parametrized μP
  critical scaling trichotomy & uniqueness, block-heterogeneous `O(κ)` SGD stagnation vs.
  `κ`-independent preconditioning + mis-estimated noise amplification wall, explicit 2-eigenvalue
  simultaneous `> 2/η` crossing breakdown of single-mode Central Flow for `slb4` P5, and dual
  boundaries `验 ⊭` / `独 ⊭`).
- `StatisticalLearningBounds.MultiEigenvalueEoSTube` (`MEOS1`: exact non-asymptotic multi-eigenvalue
  EoS LCP ↔ NNLS ↔ Euclidean cone projection onto `{v | ∀ i, (Γᵀ v)_i ≤ 0}` for arbitrary `(k, m)`,
  SPD existence/uniqueness & suppressed-mode exponential extinction, discrete anti-symplectic energy
  growth identity under zero quartic softening `Q = 0`, analytic Bregman quadratic bounds +
  hypocoercive perturbed Lyapunov contraction `W_γ' ≤ (1 - η c_diss) W_γ` & ISS `Viability.Kernel`
  certification under `Q ≻ 0`, genuine `k = 2, m = 2` cross-mode hardening escape wall despite
  positive 1D softening slices, and dual boundaries `验 ⊭` / `独 ⊭`).
-/
