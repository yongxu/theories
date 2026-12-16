import Becoming.Kernel.Modal
import StatisticalLearningBounds.MaxMarginOptimizerGeometry
import StatisticalLearningBounds.FlatnessStability
import RealDynamics.FrobeniusResidual
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic

/-!
# Zero-Loss Manifold Flatness Drift & Uncoupled OOD Fiber Wall (`StatisticalLearningBounds.ManifoldFlatnessDriftAndFiberWall`)

Formalizes two complementary results on implicit bias over zero-loss manifolds:

1. **Label-Noise SGD Expected Sharpness Drift (`manifoldDrift_expected_sharpness_decreases`):**
   - At a zero-loss manifold point `θ` (`f θ = y`, gradient `g θ ≠ 0`, Hessian `D²f`),
     consider the two-step label-noise SGD update with zero-mean noise `(p, ξ)` (`𝔼[ξ] = 0`,
     `σ² = 𝔼[ξ²] > 0`): Step 1 perturbs along `δ(ξ₁) = η ξ₁ • g θ`, and Step 2 takes
     `-η ((f(θ + δ) - y) - ξ₂) • g(θ + δ)`.
   - Averaging over `ξ₂` (`𝔼[ξ₂] = 0`), expanding to 2nd order in `δ`, and projecting onto
     the tangent space `T_θ M` (`P (g θ) = 0`) yields the exact drift
     `v_eff = -((1 / 2) * η ^ 3 * σ² * Tr(H θ)) • ∇_M Tr(H θ)`,
     where `H θ = g θ ⊗ g θ` is the Gauss–Newton Hessian (`Tr(H θ) = ‖g θ‖²`) and
     `∇_M Tr(H θ) = P (∇ Tr(H θ))`.
   - Consequently, at every manifold point non-stationary for `Tr(H)` (`∇_M Tr(H θ) ≠ 0`),
     `Tr(H)` has strictly negative directional derivative along `v_eff` and strictly decreases
     for sufficiently small step parameter `α > 0`.

2. **Uncoupled OOD Fiber Wall (`manifoldDrift_implicit_bias_blind_to_uncoupled_fiber`, `manifoldDrift_uncoupled_ood_fiber_witness`):**
   - Reuses `Becoming.Kernel.Modal` (`FiberSplit`, `fiberSplit_refutes_reads_off`,
     `fiberSplit_refutes_closed_cert`) to prove that any implicit-bias selector or certificate
     factoring through training-manifold observables `obs : Θ → Obs` is structurally blind
     to any deployment/OOD predicate `DeployOK : Θ → Prop` splitting an `obs`-fiber, with an
     explicit 2D parameter witness `![1, 0]` vs. `![1, 1]`.
-/

namespace StatisticalLearningBounds.ManifoldFlatnessDriftAndFiberWall

open PassThrough StatisticalLearningBounds.MaxMarginOptimizerGeometry
  Becoming.Kernel.Modal
open Matrix Filter
open scoped BigOperators Topology
open Classical

/-! ## 1. Trace Sharpness, Tangent Projection, & Label-Noise 2nd-Order Drift -/

/-- Trace sharpness `Tr(H θ) = ∑ j, H θ j j` of a parameter-dependent Hessian. -/
def manifoldDrift_traceSharpness {d : ℕ} (H : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (θ : Fin d → ℝ) : ℝ :=
  Matrix.trace (H θ)

/-- Rank-1 Gauss–Newton Hessian `H(θ) = g(θ) ⊗ g(θ)` of `(1/2)(f(θ) - y)²` on the zero-loss
manifold `f(θ) = y`. -/
def manifoldDrift_gaussNewtonHessian {d : ℕ} (g : (Fin d → ℝ) → Fin d → ℝ)
    (θ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => g θ i * g θ j

/-- Trace sharpness of the Gauss–Newton Hessian equals `eucSqNorm (g θ)`. -/
theorem manifoldDrift_gaussNewton_trace_eq_sqNorm {d : ℕ}
    (g : (Fin d → ℝ) → Fin d → ℝ) (θ : Fin d → ℝ) :
    manifoldDrift_traceSharpness (manifoldDrift_gaussNewtonHessian g) θ = eucSqNorm (g θ) := by
  unfold manifoldDrift_traceSharpness manifoldDrift_gaussNewtonHessian Matrix.trace Matrix.diag
    eucSqNorm eucDot
  simp

/-- Gradient `2 • D2fᵀ *ᵥ gθ` of `θ ↦ eucSqNorm (g θ)` when `D2f` is the Jacobian of `g`. -/
def manifoldDrift_sharpnessGrad {d : ℕ} (D2f : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) : Fin d → ℝ :=
  fun k => 2 * ∑ j : Fin d, D2f j k * v j

/-- Exact Fréchet derivative of `θ ↦ Tr(g(θ) ⊗ g(θ))` at `θ` when `D2f` is the symmetric
Hessian of `f` (`HasFDerivAt (fun w => g w j) (eucDotCLM (D2f j)) θ`). -/
theorem manifoldDrift_traceSharpness_hasFDerivAt {d : ℕ}
    (g : (Fin d → ℝ) → Fin d → ℝ) (D2f : Matrix (Fin d) (Fin d) ℝ) (θ : Fin d → ℝ)
    (hDerivG : ∀ j : Fin d, HasFDerivAt (fun w => g w j) (eucDotCLM (fun k => D2f j k)) θ) :
    HasFDerivAt (fun w => manifoldDrift_traceSharpness (manifoldDrift_gaussNewtonHessian g) w)
      (eucDotCLM (manifoldDrift_sharpnessGrad D2f (g θ))) θ := by
  have hFunEq :
      (fun w => manifoldDrift_traceSharpness (manifoldDrift_gaussNewtonHessian g) w) =
        fun w => ∑ j : Fin d, g w j * g w j := by
    funext w
    rw [manifoldDrift_gaussNewton_trace_eq_sqNorm]
    rfl
  rw [hFunEq]
  have hTerms : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      HasFDerivAt (fun w => g w j * g w j) ((2 * g θ j) • eucDotCLM (fun k => D2f j k)) θ := by
    intro j _
    convert (hDerivG j).mul (hDerivG j) using 1
    ext h
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hSum := HasFDerivAt.fun_sum hTerms
  convert hSum using 1
  ext h
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    eucDotCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  unfold eucDot manifoldDrift_sharpnessGrad
  calc ∑ k : Fin d, (2 * ∑ j : Fin d, D2f j k * g θ j) * h k
      = ∑ k : Fin d, ∑ j : Fin d, (2 * g θ j) * (D2f j k * h k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin d, ∑ k : Fin d, (2 * g θ j) * (D2f j k * h k) := Finset.sum_comm
    _ = ∑ j : Fin d, (2 * g θ j) * ∑ k : Fin d, D2f j k * h k := by
        refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

/-- Symmetric orthogonal projection onto the zero-loss tangent space `T_θ M ⊆ (span {g θ})⊥`. -/
structure manifoldDrift_TangentProjector {d : ℕ}
    (g : (Fin d → ℝ) → Fin d → ℝ) (θ : Fin d → ℝ) where
  proj : (Fin d → ℝ) → (Fin d → ℝ)
  map_add : ∀ u v : Fin d → ℝ, proj (u + v) = proj u + proj v
  map_smul : ∀ (c : ℝ) (u : Fin d → ℝ), proj (c • u) = c • proj u
  idempotent : ∀ u : Fin d → ℝ, proj (proj u) = proj u
  symmetric : ∀ u v : Fin d → ℝ, eucDot (proj u) v = eucDot u (proj v)
  annihilates_normal : proj (g θ) = 0

/-- Sum compatibility of `manifoldDrift_TangentProjector.proj`. -/
theorem manifoldDrift_proj_sum {d : ℕ} {g : (Fin d → ℝ) → Fin d → ℝ} {θ : Fin d → ℝ}
    (P : manifoldDrift_TangentProjector g θ) {ι : Type*} (s : Finset ι)
    (f : ι → Fin d → ℝ) :
    P.proj (∑ i ∈ s, f i) = ∑ i ∈ s, P.proj (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using P.map_smul 0 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, P.map_add, ih]

/-- Canonical orthogonal projection `v ↦ v - (⟨n, v⟩ / ‖n‖²) • n` onto `(span {n})⊥`. -/
noncomputable def manifoldDrift_orthProjNormal {d : ℕ} (n v : Fin d → ℝ) : Fin d → ℝ :=
  v - (eucDot n v / eucSqNorm n) • n

/-- Whenever `g θ ≠ 0`, `manifoldDrift_orthProjNormal (g θ)` is a valid
`manifoldDrift_TangentProjector`. -/
noncomputable def manifoldDrift_orthProjNormal_isTangentProjector {d : ℕ}
    (g : (Fin d → ℝ) → Fin d → ℝ) (θ : Fin d → ℝ) (hgNe : g θ ≠ 0) :
    manifoldDrift_TangentProjector g θ where
  proj := manifoldDrift_orthProjNormal (g θ)
  map_add u v := by
    unfold manifoldDrift_orthProjNormal
    rw [eucDot_add_right, add_div, add_smul]
    abel
  map_smul c u := by
    unfold manifoldDrift_orthProjNormal
    rw [eucDot_smul_right, mul_div_assoc, smul_sub, smul_smul]
  idempotent u := by
    have hSqNe : eucSqNorm (g θ) ≠ 0 := fun h => hgNe ((eucSqNorm_eq_zero_iff (g θ)).mp h)
    unfold manifoldDrift_orthProjNormal
    rw [eucDot_sub_right, eucDot_smul_right]
    change u - (eucDot (g θ) u / eucSqNorm (g θ)) • g θ -
        ((eucDot (g θ) u - eucDot (g θ) u / eucSqNorm (g θ) * eucSqNorm (g θ)) /
          eucSqNorm (g θ)) • g θ =
      u - (eucDot (g θ) u / eucSqNorm (g θ)) • g θ
    rw [div_mul_cancel₀ _ hSqNe, sub_self, zero_div, zero_smul, sub_zero]
  symmetric u v := by
    unfold manifoldDrift_orthProjNormal
    rw [eucDot_sub_left, eucDot_sub_right, eucDot_smul_left, eucDot_smul_right,
      eucDot_comm (g θ) v, eucDot_comm u (g θ)]
    ring
  annihilates_normal := by
    have hSqNe : eucSqNorm (g θ) ≠ 0 := fun h => hgNe ((eucSqNorm_eq_zero_iff (g θ)).mp h)
    unfold manifoldDrift_orthProjNormal
    change g θ - (eucSqNorm (g θ) / eucSqNorm (g θ)) • g θ = 0
    rw [div_self hSqNe, one_smul, sub_self]

/-- Zero-mean finite label-noise law `(p, ξ)` with positive variance `∑ k, p k * (ξ k)² > 0`. -/
structure manifoldDrift_LabelNoise (K : ℕ) where
  p : Fin K → ℝ
  ξ : Fin K → ℝ
  nonneg : ∀ k : Fin K, 0 ≤ p k
  sum_one : ∑ k : Fin K, p k = 1
  zero_mean : ∑ k : Fin K, p k * ξ k = 0
  var_pos : 0 < ∑ k : Fin K, p k * (ξ k) ^ 2

/-- Symmetric Rademacher-scaled label noise `±σ` with probabilities `(1/2, 1/2)`. -/
noncomputable def manifoldDrift_symmetricNoise (σ : ℝ) (hσ : σ ≠ 0) : manifoldDrift_LabelNoise 2 where
  p := ![1 / 2, 1 / 2]
  ξ := ![σ, -σ]
  nonneg k := by fin_cases k <;> norm_num
  sum_one := by rw [Fin.sum_univ_two]; norm_num
  zero_mean := by rw [Fin.sum_univ_two]; norm_num
  var_pos := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hSqPos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    linarith

/-- Second-order Taylor expansion of the two-step label-noise SGD update
`-η ((f(θ + δ₁) - y) - ξ₂) • g(θ + δ₁)` around a zero-loss point `f θ = y`, where
`δ₁ = η ξ₁ • g θ`:
`step₂(ξ₁, ξ₂) = η ξ₂ • (g θ + δ₁_g) - η ((⟨g θ, δ₁⟩ + (1/2) ⟨δ₁, D²f *ᵥ δ₁⟩) • g θ + ⟨g θ, δ₁⟩ • (D²f *ᵥ δ₁))`. -/
noncomputable def manifoldDrift_twoStepSecondOrder {d : ℕ} (gθ : Fin d → ℝ)
    (D2f : Matrix (Fin d) (Fin d) ℝ) (η ξ₁ ξ₂ : ℝ) : Fin d → ℝ :=
  let δ₁ := (η * ξ₁) • gθ
  let d2 := D2f *ᵥ δ₁
  (η * ξ₂) • (gθ + d2) -
    η • ((eucDot gθ δ₁ + (1 / 2 : ℝ) * eucDot δ₁ d2) • gθ + eucDot gθ δ₁ • d2)

/-- Projected expected 2nd-order step over independent `(ξ₁, ξ₂)` distributed according to
`noise : manifoldDrift_LabelNoise K`. -/
noncomputable def manifoldDrift_projectedExpectedStep {K d : ℕ}
    {g : (Fin d → ℝ) → Fin d → ℝ} {θ : Fin d → ℝ}
    (P : manifoldDrift_TangentProjector g θ) (D2f : Matrix (Fin d) (Fin d) ℝ)
    (noise : manifoldDrift_LabelNoise K) (η : ℝ) : Fin d → ℝ :=
  P.proj (∑ k₁ : Fin K, ∑ k₂ : Fin K,
    (noise.p k₁ * noise.p k₂) • manifoldDrift_twoStepSecondOrder (g θ) D2f η (noise.ξ k₁) (noise.ξ k₂))

/-- **Label-Noise SGD Decreases Trace Sharpness (`manifoldDrift_expected_sharpness_decreases`):**
At a zero-loss manifold point `θ` (`g θ ≠ 0`, symmetric Hessian `D2fᵀ = D2f`) with orthogonal
tangent projection `P` (`P (g θ) = 0`) and zero-mean positive-variance label noise `noise`:
1. The projected 2nd-order expected step `v_eff` aligns exactly with `-∇_M Tr(H θ)`:
   `v_eff = -((1 / 2) * η ^ 3 * σ² * Tr(H θ)) • P (∇ Tr(H θ))`;
2. Whenever `P (∇ Tr(H θ)) ≠ 0`, the directional derivative of `Tr(H)` along `v_eff` is strictly
   negative; and
3. There exists `α₀ > 0` such that every small step `α ∈ (0, α₀)` strictly decreases `Tr(H)`:
   `Tr(H (θ + α • v_eff)) < Tr(H θ)`. -/
theorem manifoldDrift_expected_sharpness_decreases {K d : ℕ}
    (g : (Fin d → ℝ) → Fin d → ℝ) (D2f : Matrix (Fin d) (Fin d) ℝ) (θ : Fin d → ℝ)
    (hSymm : D2fᵀ = D2f)
    (hDerivG : ∀ j : Fin d, HasFDerivAt (fun w => g w j) (eucDotCLM (fun k => D2f j k)) θ)
    (P : manifoldDrift_TangentProjector g θ)
    (noise : manifoldDrift_LabelNoise K)
    {η : ℝ} (hη : 0 < η) (hgNe : g θ ≠ 0)
    (hNonStat : P.proj (manifoldDrift_sharpnessGrad D2f (g θ)) ≠ 0) :
    let H := manifoldDrift_gaussNewtonHessian g
    let gradM := P.proj (manifoldDrift_sharpnessGrad D2f (g θ))
    let σSq := ∑ k : Fin K, noise.p k * (noise.ξ k) ^ 2
    let vEff := manifoldDrift_projectedExpectedStep P D2f noise η
    vEff = -(((1 / 2 : ℝ) * η ^ 3 * σSq * manifoldDrift_traceSharpness H θ) • gradM) ∧
    HasDerivAt (fun t : ℝ => manifoldDrift_traceSharpness H (θ + t • vEff))
      (-((1 / 2 : ℝ) * η ^ 3 * σSq * manifoldDrift_traceSharpness H θ * eucSqNorm gradM)) 0 ∧
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ∈ Set.Ioo 0 α₀,
      manifoldDrift_traceSharpness H (θ + α • vEff) < manifoldDrift_traceSharpness H θ := by
  intro H gradM σSq vEff
  -- Step 1: Identify `sharpnessGrad D2f (g θ) = 2 • (D2f *ᵥ g θ)` using `hSymm`
  have hGradEq : manifoldDrift_sharpnessGrad D2f (g θ) = (2 : ℝ) • (D2f *ᵥ g θ) := by
    ext k
    unfold manifoldDrift_sharpnessGrad
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hjk : D2f j k = D2f k j := by
      have h := congrFun (congrFun hSymm k) j
      simpa [Matrix.transpose_apply] using h
    rw [hjk]
  -- Step 2: Evaluate `P.proj (twoStepSecondOrder ...)`
  have hProjStep : ∀ ξ₁ ξ₂ : ℝ,
      P.proj (manifoldDrift_twoStepSecondOrder (g θ) D2f η ξ₁ ξ₂) =
        (η ^ 2 * ξ₁ * ξ₂) • P.proj (D2f *ᵥ g θ) -
          (η ^ 3 * ξ₁ ^ 2 * eucSqNorm (g θ)) • P.proj (D2f *ᵥ g θ) := by
    intro ξ₁ ξ₂
    unfold manifoldDrift_twoStepSecondOrder
    dsimp only
    have hMulVecSmul : D2f *ᵥ ((η * ξ₁) • g θ) = (η * ξ₁) • (D2f *ᵥ g θ) := by
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hDot1 : eucDot (g θ) ((η * ξ₁) • g θ) = η * ξ₁ * eucSqNorm (g θ) := by
      rw [eucDot_smul_right, eucSqNorm]
    rw [hMulVecSmul, hDot1]
    rw [sub_eq_add_neg, P.map_add, P.map_smul, P.map_add, P.annihilates_normal, zero_add,
      P.map_smul, smul_smul]
    have hNegMap : P.proj (-(η • ((η * ξ₁ * eucSqNorm (g θ) +
          1 / 2 * eucDot ((η * ξ₁) • g θ) ((η * ξ₁) • (D2f *ᵥ g θ))) • g θ +
          (η * ξ₁ * eucSqNorm (g θ)) • ((η * ξ₁) • (D2f *ᵥ g θ))))) =
        -(η ^ 3 * ξ₁ ^ 2 * eucSqNorm (g θ)) • P.proj (D2f *ᵥ g θ) := by
      rw [show (-(η • ((η * ξ₁ * eucSqNorm (g θ) +
            1 / 2 * eucDot ((η * ξ₁) • g θ) ((η * ξ₁) • (D2f *ᵥ g θ))) • g θ +
            (η * ξ₁ * eucSqNorm (g θ)) • ((η * ξ₁) • (D2f *ᵥ g θ))))) =
          (-η) • ((η * ξ₁ * eucSqNorm (g θ) +
            1 / 2 * eucDot ((η * ξ₁) • g θ) ((η * ξ₁) • (D2f *ᵥ g θ))) • g θ +
            (η * ξ₁ * eucSqNorm (g θ)) • ((η * ξ₁) • (D2f *ᵥ g θ))) by
          rw [neg_smul],
        P.map_smul, P.map_add, P.map_smul, P.annihilates_normal, smul_zero, zero_add,
        P.map_smul, P.map_smul, smul_smul, smul_smul]
      congr 1
      ring
    rw [hNegMap, sub_eq_add_neg, neg_smul]
    congr 1
    ring
  -- Step 3: Take expectation over `(k₁, k₂)` using `sum_one` and `zero_mean`
  have hVEff :
      vEff = -(((1 / 2 : ℝ) * η ^ 3 * σSq * manifoldDrift_traceSharpness H θ) • gradM) := by
    dsimp only [vEff, manifoldDrift_projectedExpectedStep]
    rw [manifoldDrift_proj_sum]
    simp_rw [manifoldDrift_proj_sum, P.map_smul, hProjStep]
    have hTerm : ∀ k₁ k₂ : Fin K,
        (noise.p k₁ * noise.p k₂) •
          ((η ^ 2 * noise.ξ k₁ * noise.ξ k₂) • P.proj (D2f *ᵥ g θ) -
            (η ^ 3 * noise.ξ k₁ ^ 2 * eucSqNorm (g θ)) • P.proj (D2f *ᵥ g θ)) =
          ((noise.p k₁ * noise.ξ k₁) * (noise.p k₂ * noise.ξ k₂) * η ^ 2 -
            (noise.p k₁ * noise.ξ k₁ ^ 2) * noise.p k₂ * (η ^ 3 * eucSqNorm (g θ))) •
              P.proj (D2f *ᵥ g θ) := by
      intro k₁ k₂
      rw [smul_sub, smul_smul, smul_smul, ← sub_smul]
      congr 1
      ring
    simp_rw [hTerm, ← Finset.sum_smul]
    have hSum :
        ∑ k₁ : Fin K, ∑ k₂ : Fin K,
          ((noise.p k₁ * noise.ξ k₁) * (noise.p k₂ * noise.ξ k₂) * η ^ 2 -
            (noise.p k₁ * noise.ξ k₁ ^ 2) * noise.p k₂ * (η ^ 3 * eucSqNorm (g θ))) =
          -(η ^ 3 * σSq * eucSqNorm (g θ)) := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        noise.zero_mean, noise.sum_one]
      dsimp only [σSq]
      simp
      ring
    rw [hSum]
    have hGradM : gradM = (2 : ℝ) • P.proj (D2f *ᵥ g θ) := by
      dsimp only [gradM]
      rw [hGradEq, P.map_smul]
    rw [hGradM, smul_smul, ← neg_smul, manifoldDrift_gaussNewton_trace_eq_sqNorm]
    congr 1
    ring
  -- Step 4: Directional derivative of `Tr(H (θ + t • vEff))` at `t = 0`
  have hLineDeriv : HasDerivAt (fun t : ℝ => θ + t • vEff) vEff 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const vEff |>.const_add θ
  have hSharpDeriv :
      HasDerivAt (fun t : ℝ => manifoldDrift_traceSharpness H (θ + t • vEff))
        (eucDot (manifoldDrift_sharpnessGrad D2f (g θ)) vEff) 0 := by
    have hF := manifoldDrift_traceSharpness_hasFDerivAt g D2f θ hDerivG
    have hF0 : HasFDerivAt (fun w => manifoldDrift_traceSharpness H w)
        (eucDotCLM (manifoldDrift_sharpnessGrad D2f (g θ))) (θ + (0 : ℝ) • vEff) := by
      simpa [H] using hF
    have hComp := hF0.comp_hasDerivAt (0 : ℝ) hLineDeriv
    simpa [Function.comp_def, eucDotCLM, H] using hComp
  have hDotVal :
      eucDot (manifoldDrift_sharpnessGrad D2f (g θ)) vEff =
        -((1 / 2 : ℝ) * η ^ 3 * σSq * manifoldDrift_traceSharpness H θ * eucSqNorm gradM) := by
    rw [hVEff, eucDot_neg_right, eucDot_smul_right]
    have hSymDot : eucDot (manifoldDrift_sharpnessGrad D2f (g θ)) gradM = eucSqNorm gradM := by
      dsimp only [gradM]
      calc eucDot (manifoldDrift_sharpnessGrad D2f (g θ)) (P.proj (manifoldDrift_sharpnessGrad D2f (g θ)))
          = eucDot (P.proj (manifoldDrift_sharpnessGrad D2f (g θ)))
              (manifoldDrift_sharpnessGrad D2f (g θ)) := (P.symmetric _ _).symm
        _ = eucDot (P.proj (P.proj (manifoldDrift_sharpnessGrad D2f (g θ))))
              (manifoldDrift_sharpnessGrad D2f (g θ)) := by rw [P.idempotent]
        _ = eucDot (P.proj (manifoldDrift_sharpnessGrad D2f (g θ)))
              (P.proj (manifoldDrift_sharpnessGrad D2f (g θ))) := P.symmetric _ _
        _ = eucSqNorm (P.proj (manifoldDrift_sharpnessGrad D2f (g θ))) := rfl
    rw [hSymDot]
  rw [hDotVal] at hSharpDeriv
  -- Step 5: Strict decrease for small `α > 0`
  have hTrPos : 0 < manifoldDrift_traceSharpness H θ := by
    rw [manifoldDrift_gaussNewton_trace_eq_sqNorm]
    refine lt_of_le_of_ne (eucSqNorm_nonneg _) fun h => ?_
    exact hgNe ((eucSqNorm_eq_zero_iff _).mp h.symm)
  have hGradMSqPos : 0 < eucSqNorm gradM := by
    refine lt_of_le_of_ne (eucSqNorm_nonneg _) fun h => ?_
    exact hNonStat ((eucSqNorm_eq_zero_iff _).mp h.symm)
  have hSlopeNeg :
      -((1 / 2 : ℝ) * η ^ 3 * σSq * manifoldDrift_traceSharpness H θ * eucSqNorm gradM) < 0 := by
    have hPos : 0 < (1 / 2 : ℝ) * η ^ 3 * σSq * manifoldDrift_traceSharpness H θ * eucSqNorm gradM :=
      mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hη 3)) noise.var_pos) hTrPos)
        hGradMSqPos
    linarith
  have hSmallDec : ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ∈ Set.Ioo 0 α₀,
      manifoldDrift_traceSharpness H (θ + α • vEff) < manifoldDrift_traceSharpness H θ := by
    have hMem : {α : ℝ | manifoldDrift_traceSharpness H (θ + α • vEff) <
        manifoldDrift_traceSharpness H θ} ∈ 𝓝[>] (0 : ℝ) := by
      filter_upwards [hSharpDeriv.tendsto_slope_zero_right.eventually_lt_const hSlopeNeg,
        self_mem_nhdsWithin] with α hSlope hPos
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hSlope
      have hSubNeg : manifoldDrift_traceSharpness H (θ + α • vEff) -
          manifoldDrift_traceSharpness H θ < 0 :=
        neg_of_mul_neg_right hSlope (inv_nonneg.mpr (le_of_lt hPos))
      exact sub_neg.mp hSubNeg
    obtain ⟨α₀, hα₀Pos, hSub⟩ := (mem_nhdsGT_iff_exists_Ioc_subset.mp hMem)
    exact ⟨α₀, hα₀Pos, fun α hα => hSub ⟨hα.1, hα.2.le⟩⟩
  exact ⟨hVEff, hSharpDeriv, hSmallDec⟩

/-! ## 2. Uncoupled OOD / Deployment Fiber Wall (`Becoming.Kernel.Modal`) -/

/-- **Implicit-Bias Observable Blindness Wall (`manifoldDrift_implicit_bias_blind_to_uncoupled_fiber`):**
Any implicit-bias selector `sel : Obs → α`, training-observable decoder `d : Obs → Prop`, or
`obs`-closed certificate `cert : Θ → Prop` depending ONLY on training-manifold observables
`obs : Θ → Obs` cannot distinguish two parameter states `(θ₁, θ₂)` splitting an `obs`-fiber
on an OOD/deployment predicate `DeployOK : Θ → Prop` (`Becoming.Kernel.Modal.FiberSplit obs DeployOK`). -/
theorem manifoldDrift_implicit_bias_blind_to_uncoupled_fiber {Θ Obs α : Type*}
    (obs : Θ → Obs) (DeployOK : Θ → Prop)
    (hSplit : FiberSplit obs DeployOK) :
    (∀ sel : Obs → α, ∃ θ₁ θ₂ : Θ,
      sel (obs θ₁) = sel (obs θ₂) ∧ DeployOK θ₁ ∧ ¬ DeployOK θ₂) ∧
    (¬ ∃ d : Obs → Prop, ∀ θ : Θ, DeployOK θ ↔ d (obs θ)) ∧
    (∀ cert : Θ → Prop, Closed (fun θ₁ θ₂ => obs θ₁ = obs θ₂) cert →
      ¬ ((∀ θ, DeployOK θ → cert θ) ∧ (∀ θ, cert θ → DeployOK θ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro sel
    obtain ⟨θ₁, θ₂, hEq, hYes, hNo⟩ := hSplit
    exact ⟨θ₁, θ₂, congrArg sel hEq, hYes, hNo⟩
  · exact fiberSplit_refutes_reads_off hSplit
  · exact fun cert hClosed => fiberSplit_refutes_closed_cert hSplit cert hClosed

/-- Training-manifold observable summary capturing BOTH training prediction on `![1, 0]` AND
training Gauss–Newton trace sharpness `Tr(H)`. -/
def manifoldDrift_witnessTrainObs (θ : Fin 2 → ℝ) : ℝ × ℝ :=
  (eucDot ![1, 0] θ,
    manifoldDrift_traceSharpness (manifoldDrift_gaussNewtonHessian (fun _ => ![1, 0])) θ)

/-- Out-of-distribution / deployment predicate requiring zero spurious weight on coordinate `1`. -/
def manifoldDrift_witnessDeployOK (θ : Fin 2 → ℝ) : Prop :=
  eucDot ![0, 1] θ = 0

/-- **Concrete OOD Fiber-Split Witness (`manifoldDrift_uncoupled_ood_fiber_witness`):**
The zero-loss interpolants `![1, 0]` and `![1, 1]` have identical training prediction (`1`) and
identical training Gauss–Newton trace sharpness (`1`), yet split on `DeployOK` (`0 = 0` vs. `1 ≠ 0`),
refuting every training-observable decoder and every `obs`-closed deployment certificate. -/
theorem manifoldDrift_uncoupled_ood_fiber_witness :
    FiberSplit manifoldDrift_witnessTrainObs manifoldDrift_witnessDeployOK ∧
    (¬ ∃ d : ℝ × ℝ → Prop, ∀ θ : Fin 2 → ℝ,
      manifoldDrift_witnessDeployOK θ ↔ d (manifoldDrift_witnessTrainObs θ)) ∧
    (∀ cert : (Fin 2 → ℝ) → Prop,
      Closed (fun θ₁ θ₂ => manifoldDrift_witnessTrainObs θ₁ = manifoldDrift_witnessTrainObs θ₂) cert →
      ¬ ((∀ θ, manifoldDrift_witnessDeployOK θ → cert θ) ∧
         (∀ θ, cert θ → manifoldDrift_witnessDeployOK θ))) := by
  have hSplit : FiberSplit manifoldDrift_witnessTrainObs manifoldDrift_witnessDeployOK := by
    refine ⟨![1, 0], ![1, 1], ?_, ?_, ?_⟩
    · unfold manifoldDrift_witnessTrainObs manifoldDrift_traceSharpness
        manifoldDrift_gaussNewtonHessian eucDot
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    · unfold manifoldDrift_witnessDeployOK eucDot
      simp [Fin.sum_univ_two]
    · unfold manifoldDrift_witnessDeployOK eucDot
      simp [Fin.sum_univ_two]
  have hBlind := manifoldDrift_implicit_bias_blind_to_uncoupled_fiber (α := Fin 2 → ℝ)
    manifoldDrift_witnessTrainObs manifoldDrift_witnessDeployOK hSplit
  exact ⟨hSplit, hBlind.2.1, hBlind.2.2⟩

end StatisticalLearningBounds.ManifoldFlatnessDriftAndFiberWall
