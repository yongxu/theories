import ApproxHSMIAndEffectiveQNEC.WeaklyCurvedApproxHSMI
import TypeIIIQNEC.HalfSidedModularInclusion
import TypeIIIQNEC.ArakiQNECAndCLPWBridge
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Perturbative Bogoliubov Derivation of `ApproxHSMI` & `-ε_IR` QNEC Lower Bound (`ApproxHSMIAndEffectiveQNEC.PerturbativeBogoliubovDerivation`)

Peels Tier C debt `C04`: rather than assuming an abstract scalar envelope `hEnv` or an ungrounded
`-ε_IR` sum-rule shift, derives **both**:

1. **Operator-Norm `ApproxHSMI` Defect Bound (`duhamel_unitary_flow_defect_bound`,
   `duhamel_approx_hsmi_defect_bound`, `bogoliubovL2ApproxHSMI`):**
   From explicit `C¹` unitary Bogoliubov flows on Hilbert space `H` and concretely on `L2Real`
   (`bogPhaseOp`, `diagRealOp`, `bogPhaseOp_hasDerivAt`), proves via Mathlib `HasDerivAt` and
   Mean Value / Duhamel remainder bounds:
   `‖U_curv(t) * V(λ) * U_curv(-t) - V(exp(-2π t) * λ)‖ ≤ ε_IR * (1 + |λ| * exp(-2π t))`,
   strictly recovering exact HSMI at `δ = 0` and breaking exact HSMI whenever `sin(δ * φ x₀) ≠ 0`.
2. **Perturbative Relative-Entropy Second-Derivative Lower Bound `-ε_IR`
   (`bogoliubov_conjugation_second_deriv_bound`, `bogoliubov_derives_approx_qnec_lower_bound`,
   `l2_bogoliubov_derives_hsmi_and_qnec_bound`):**
   From differentiating a `C²` unitary Bogoliubov conjugation `λ ↦ ⟨ψ | U_bog(λ) K_obs U_bog(λ)* | ψ⟩`
   twice via Mathlib `HasDerivAt.inner`, derives the explicit double-commutator / second-derivative
   bound `|k_bog''(λ)| ≤ 2 * (M₂ + M₁²) * ‖K_obs‖ * ‖ψ‖²` (concretely `4 * (|δ| * M)² * ‖K_obs‖ * ‖ψ‖²`
   on `L2Real`), proving `S_rel''(λ) ≥ -ε_curv` and semi-convexity of `S_rel(λ) + (1/2) ε_curv λ²`
   without assuming an abstract scalar `hEnv`.
-/

namespace ApproxHSMIAndEffectiveQNEC

open scoped BigOperators ENNReal
open Filter Topology
open TypeIIIQNEC

/-! ## Section 1: Unitary Bogoliubov Generator & Phase Flows on `L2Real` -/

section L2BogoliubovFlow

/-- Bounded diagonal real multiplication operator `(diagRealOp φ M hM hφ f) x = (φ x : ℂ) * f x`
on `L2Real`. -/
noncomputable def diagRealFun (φ : ℝ → ℝ) (M : ℝ) (hφ : ∀ x : ℝ, |φ x| ≤ M)
    (f : L2Real) : L2Real :=
  ⟨fun x => (φ x : ℂ) * f x,
    (memℓp_real_two_iff _).mpr <| by
      have hf : Summable (fun x : ℝ => ‖f x‖ ^ 2) := (memℓp_real_two_iff (f : ℝ → ℂ)).mp f.2
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun x => ?_)
        (hf.mul_left (M ^ 2))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hSq : |φ x| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hφ x) 2
      exact mul_le_mul_of_nonneg_right hSq (sq_nonneg _)⟩

theorem diagRealFun_norm_le (φ : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hφ : ∀ x : ℝ, |φ x| ≤ M)
    (f : L2Real) : ‖diagRealFun φ M hφ f‖ ≤ M * ‖f‖ := by
  have hsq : ‖diagRealFun φ M hφ f‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
    rw [l2Real_norm_sq_eq_tsum, mul_pow, l2Real_norm_sq_eq_tsum, ← tsum_mul_left]
    have hf : Summable (fun x : ℝ => ‖f x‖ ^ 2) := (memℓp_real_two_iff (f : ℝ → ℂ)).mp f.2
    have hLhs : Summable (fun x : ℝ => ‖(diagRealFun φ M hφ f) x‖ ^ 2) :=
      (memℓp_real_two_iff _).mp (diagRealFun φ M hφ f).2
    refine Summable.tsum_le_tsum (fun x => ?_) hLhs (hf.mul_left (M ^ 2))
    change ‖(φ x : ℂ) * f x‖ ^ 2 ≤ M ^ 2 * ‖f x‖ ^ 2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hSq : |φ x| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hφ x) 2
    exact mul_le_mul_of_nonneg_right hSq (sq_nonneg _)
  nlinarith [norm_nonneg (diagRealFun φ M hφ f), mul_nonneg hM (norm_nonneg f)]

/-- Bounded self-adjoint Bogoliubov generator `diagRealOp φ M hM hφ : L2Real →L[ℂ] L2Real`. -/
noncomputable def diagRealOp (φ : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hφ : ∀ x : ℝ, |φ x| ≤ M) :
    L2Real →L[ℂ] L2Real :=
  LinearMap.mkContinuous
    { toFun := diagRealFun φ M hφ
      map_add' := fun f g => by
        apply lp.ext; funext x
        change (φ x : ℂ) * (f + g) x = (φ x : ℂ) * f x + (φ x : ℂ) * g x
        rw [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply lp.ext; funext x
        change (φ x : ℂ) * (c • f) x = c • ((φ x : ℂ) * f x)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    M
    (diagRealFun_norm_le φ M hM hφ)

theorem diagRealOp_apply (φ : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hφ : ∀ x : ℝ, |φ x| ≤ M)
    (f : L2Real) (x : ℝ) :
    (diagRealOp φ M hM hφ f) x = (φ x : ℂ) * f x := rfl

theorem diagRealOp_opNorm_le (φ : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hφ : ∀ x : ℝ, |φ x| ≤ M) :
    ‖diagRealOp φ M hM hφ‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM (diagRealFun_norm_le φ M hM hφ)

theorem star_diagRealOp (φ : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hφ : ∀ x : ℝ, |φ x| ≤ M) :
    star (diagRealOp φ M hM hφ) = diagRealOp φ M hM hφ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro g
  refine ext_inner_left ℂ fun f => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x => ?_
  rw [diagRealOp_apply, diagRealOp_apply]
  change inner ℂ ((φ x : ℂ) • f x) (g x) = inner ℂ (f x) ((φ x : ℂ) • g x)
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- Pointwise unitary Bogoliubov phase map `f ↦ (x ↦ exp(i θ(x)) * f x)` on `L2Real`. -/
noncomputable def bogPhaseFun (θ : ℝ → ℝ) (f : L2Real) : L2Real :=
  ⟨fun x => Complex.exp (Complex.I * (θ x : ℂ)) * f x,
    (memℓp_real_two_iff _).mpr <| by
      have hEq : (fun x : ℝ => ‖Complex.exp (Complex.I * (θ x : ℂ)) * f x‖ ^ 2) =
          fun x : ℝ => ‖f x‖ ^ 2 := by
        funext x
        rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
      rw [hEq]
      exact (memℓp_real_two_iff (f : ℝ → ℂ)).mp f.2⟩

theorem bogPhaseFun_norm (θ : ℝ → ℝ) (f : L2Real) : ‖bogPhaseFun θ f‖ = ‖f‖ := by
  have hsq : ‖bogPhaseFun θ f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [l2Real_norm_sq_eq_tsum, l2Real_norm_sq_eq_tsum]
    refine tsum_congr fun x => ?_
    change ‖Complex.exp (Complex.I * (θ x : ℂ)) * f x‖ ^ 2 = ‖f x‖ ^ 2
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  nlinarith [norm_nonneg (bogPhaseFun θ f), norm_nonneg f]

/-- Unitary Bogoliubov phase operator `bogPhaseOp θ : L2Real →L[ℂ] L2Real`. -/
noncomputable def bogPhaseOp (θ : ℝ → ℝ) : L2Real →L[ℂ] L2Real :=
  LinearMap.mkContinuous
    { toFun := bogPhaseFun θ
      map_add' := fun f g => by
        apply lp.ext; funext x
        change Complex.exp (Complex.I * (θ x : ℂ)) * (f + g) x =
          Complex.exp (Complex.I * (θ x : ℂ)) * f x + Complex.exp (Complex.I * (θ x : ℂ)) * g x
        rw [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply lp.ext; funext x
        change Complex.exp (Complex.I * (θ x : ℂ)) * (c • f) x =
          c • (Complex.exp (Complex.I * (θ x : ℂ)) * f x)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    1
    (fun f => by rw [one_mul]; exact le_of_eq (bogPhaseFun_norm θ f))

theorem bogPhaseOp_apply (θ : ℝ → ℝ) (f : L2Real) (x : ℝ) :
    (bogPhaseOp θ f) x = Complex.exp (Complex.I * (θ x : ℂ)) * f x := rfl

theorem bogPhaseOp_zero : bogPhaseOp (fun _ => 0) = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext; funext x
  rw [bogPhaseOp_apply]
  simp

theorem bogPhaseOp_add (θ₁ θ₂ : ℝ → ℝ) :
    bogPhaseOp (fun x => θ₁ x + θ₂ x) = bogPhaseOp θ₁ * bogPhaseOp θ₂ := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext; funext x
  change Complex.exp (Complex.I * ((θ₁ x + θ₂ x : ℝ) : ℂ)) * f x =
    Complex.exp (Complex.I * (θ₁ x : ℂ)) * (Complex.exp (Complex.I * (θ₂ x : ℂ)) * f x)
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem star_bogPhaseOp (θ : ℝ → ℝ) :
    star (bogPhaseOp θ) = bogPhaseOp (fun x => -θ x) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro g
  refine ext_inner_left ℂ fun f => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x => ?_
  rw [bogPhaseOp_apply, bogPhaseOp_apply]
  change inner ℂ (Complex.exp (Complex.I * (θ x : ℂ)) • f x) (g x) =
    inner ℂ (f x) (Complex.exp (Complex.I * ((-θ x : ℝ) : ℂ)) • g x)
  rw [inner_smul_left, inner_smul_right]
  congr 1
  rw [← Complex.exp_conj]
  congr 1
  simp [mul_neg]

theorem bogPhaseOp_unitary (θ : ℝ → ℝ) :
    star (bogPhaseOp θ) * bogPhaseOp θ = 1 ∧ bogPhaseOp θ * star (bogPhaseOp θ) = 1 := by
  rw [star_bogPhaseOp, ← bogPhaseOp_add, ← bogPhaseOp_add]
  have h1 : (fun x => -θ x + θ x) = fun _ => (0 : ℝ) := funext fun x => neg_add_cancel (θ x)
  have h2 : (fun x => θ x + -θ x) = fun _ => (0 : ℝ) := funext fun x => add_neg_cancel (θ x)
  rw [h1, h2, bogPhaseOp_zero]
  exact ⟨rfl, rfl⟩

theorem bogPhaseOp_opNorm_le (θ : ℝ → ℝ) : ‖bogPhaseOp θ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]
    exact le_of_eq (bogPhaseFun_norm θ f)

theorem bogPhaseOp_comm_pointProj (θ : ℝ → ℝ) (y : ℝ) :
    pointProj y * bogPhaseOp θ = bogPhaseOp θ * pointProj y := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext; funext x
  change (if x = y then Complex.exp (Complex.I * (θ y : ℂ)) * f y else 0) =
    Complex.exp (Complex.I * (θ x : ℂ)) * (if x = y then f y else 0)
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy]

theorem bogPhaseOp_mem_affineAlgAt (θ : ℝ → ℝ) (lam : ℝ) :
    bogPhaseOp θ ∈ affineAlgAt lam := by
  rw [mem_affineAlgAt_iff]
  intro y _
  exact bogPhaseOp_comm_pointProj θ y

/-- Second-order Taylor remainder bound `‖exp(i x) - 1 - i x‖ ≤ x²` via Mathlib MVT. -/
theorem complex_exp_I_sub_one_sub_I_norm_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ)‖ ≤ x ^ 2 := by
  let γ : ℝ → ℂ := fun t => Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)
  let γ' : ℝ → ℂ := fun t => Complex.I * (Complex.exp (Complex.I * (t : ℂ)) - 1)
  have hDeriv : ∀ t : ℝ, HasDerivAt γ (γ' t) t := by
    intro t
    have hOfReal : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := by
      simpa using Complex.ofRealCLM.hasDerivAt (x := t)
    have hMul : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ)) Complex.I t := by
      simpa [mul_one] using hOfReal.const_mul Complex.I
    have hExp : HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)))
        (Complex.exp (Complex.I * (t : ℂ)) * Complex.I) t :=
      (Complex.hasDerivAt_exp (Complex.I * (t : ℂ))).comp t hMul
    have hSub := (hExp.sub_const (1 : ℂ)).sub hMul
    convert hSub using 1
    dsimp only [γ']
    ring
  have hBound : ∀ t ∈ segment ℝ (0 : ℝ) x, ‖γ' t‖ ≤ |x| := by
    intro t ht
    have hSeg := segment_subset_uIcc (0 : ℝ) x ht
    have htAbs : |t| ≤ |x| := by
      rcases Set.mem_uIcc.mp hSeg with ⟨h0t, htx⟩ | ⟨hxt, ht0⟩
      · rw [abs_of_nonneg h0t, abs_of_nonneg (le_trans h0t htx)]
        exact htx
      · rw [abs_of_nonpos ht0, abs_of_nonpos (le_trans hxt ht0)]
        linarith
    have hExpNorm : ‖γ' t‖ = ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ := by
      dsimp only [γ']
      rw [norm_mul, Complex.norm_I, one_mul]
    rw [hExpNorm]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)).trans htAbs
  have hMVT := (convex_segment (0 : ℝ) x).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hDeriv t).differentiableAt)
    (fun t ht => by rw [(hDeriv t).deriv]; exact hBound t ht)
    (left_mem_segment ℝ 0 x) (right_mem_segment ℝ 0 x)
  have hγ0 : γ 0 = 0 := by simp [γ]
  rw [hγ0, sub_zero, sub_zero, Real.norm_eq_abs] at hMVT
  calc
    ‖γ x‖ ≤ |x| * |x| := hMVT
    _ = x ^ 2 := by rw [← sq, sq_abs]

/-- **Norm-Differentiability of Unitary Bogoliubov Flow (`bogPhaseOp_hasDerivAt`):**
For any bounded profile `|φ x| ≤ M`, `s ↦ bogPhaseOp (fun x => s * φ x)` is norm-differentiable
on `L2Real →L[ℂ] L2Real` with derivative `i • (diagRealOp φ M hM hφ * bogPhaseOp (fun x => s * φ x))`. -/
theorem bogPhaseOp_hasDerivAt (φ : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hφ : ∀ x : ℝ, |φ x| ≤ M)
    (s : ℝ) :
    HasDerivAt (fun u : ℝ => bogPhaseOp (fun x => u * φ x))
      (Complex.I • (diagRealOp φ M hM hφ * bogPhaseOp (fun x => s * φ x))) s := by
  let F : ℝ → (L2Real →L[ℂ] L2Real) := fun u => bogPhaseOp (fun x => u * φ x)
  let F' : L2Real →L[ℂ] L2Real := Complex.I • (diagRealOp φ M hM hφ * F s)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hQuad : ∀ h : ℝ, ‖F (s + h) - F s - h • F'‖ ≤ M ^ 2 * h ^ 2 := by
    intro h
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
    have hSq : ‖(F (s + h) - F s - h • F') f‖ ^ 2 ≤ ((M ^ 2 * h ^ 2) * ‖f‖) ^ 2 := by
      rw [l2Real_norm_sq_eq_tsum, mul_pow, l2Real_norm_sq_eq_tsum, ← tsum_mul_left]
      have hf : Summable (fun x : ℝ => ‖f x‖ ^ 2) := (memℓp_real_two_iff (f : ℝ → ℂ)).mp f.2
      have hLhs : Summable (fun x : ℝ => ‖((F (s + h) - F s - h • F') f) x‖ ^ 2) :=
        (memℓp_real_two_iff _).mp ((F (s + h) - F s - h • F') f).2
      refine Summable.tsum_le_tsum (fun x => ?_) hLhs (hf.mul_left ((M ^ 2 * h ^ 2) ^ 2))
      have hPt : ((F (s + h) - F s - h • F') f) x =
          (Complex.exp (Complex.I * ((s * φ x : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((h * φ x : ℝ) : ℂ)) - 1 -
              Complex.I * ((h * φ x : ℝ) : ℂ))) * f x := by
        dsimp only [F, F']
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.mul_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
          Pi.smul_apply, bogPhaseOp_apply, diagRealOp_apply]
        have hExp : Complex.exp (Complex.I * (((s + h) * φ x : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((s * φ x : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((h * φ x : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [hExp]
        change Complex.exp (Complex.I * ((s * φ x : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((h * φ x : ℝ) : ℂ)) * f x -
          Complex.exp (Complex.I * ((s * φ x : ℝ) : ℂ)) * f x -
          (h : ℂ) * (Complex.I * ((φ x : ℂ) * (Complex.exp (Complex.I * ((s * φ x : ℝ) : ℂ)) * f x))) = _
        push_cast
        ring
      rw [hPt, norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, mul_pow]
      have hRem : ‖Complex.exp (Complex.I * ((h * φ x : ℝ) : ℂ)) - 1 -
          Complex.I * ((h * φ x : ℝ) : ℂ)‖ ≤ M ^ 2 * h ^ 2 := by
        calc
          ‖Complex.exp (Complex.I * ((h * φ x : ℝ) : ℂ)) - 1 -
              Complex.I * ((h * φ x : ℝ) : ℂ)‖
              ≤ (h * φ x) ^ 2 := complex_exp_I_sub_one_sub_I_norm_le (h * φ x)
          _ = h ^ 2 * |φ x| ^ 2 := by rw [mul_pow, sq_abs]
          _ ≤ h ^ 2 * M ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hφ x) 2) (sq_nonneg h)
          _ = M ^ 2 * h ^ 2 := by ring
      have hRemSq : ‖Complex.exp (Complex.I * ((h * φ x : ℝ) : ℂ)) - 1 -
          Complex.I * ((h * φ x : ℝ) : ℂ)‖ ^ 2 ≤ (M ^ 2 * h ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hRem 2
      exact mul_le_mul_of_nonneg_right hRemSq (sq_nonneg _)
    nlinarith [norm_nonneg ((F (s + h) - F s - h • F') f),
      mul_nonneg (by positivity : 0 ≤ M ^ 2 * h ^ 2) (norm_nonneg f)]
  have hLit : (fun h : ℝ => M ^ 2 * h ^ 2) =o[𝓝 (0 : ℝ)] (fun h : ℝ => h) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
        (div_pos hc (add_pos_of_nonneg_of_pos (sq_nonneg M) zero_lt_one))]
      with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ M ^ 2 * h ^ 2)]
    have hM2 : M ^ 2 * |h| ≤ (M ^ 2 + 1) * |h| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg h)
    have hBound : (M ^ 2 + 1) * |h| ≤ c := by
      have hDiv : |h| < c / (M ^ 2 + 1) := hh
      exact (lt_div_iff₀' (by positivity : 0 < M ^ 2 + 1)).mp hDiv |>.le
    calc
      M ^ 2 * h ^ 2 = (M ^ 2 * |h|) * |h| := by rw [← sq_abs h]; ring
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right (hM2.trans hBound) (abs_nonneg h)
  exact Asymptotics.IsBigO.trans_isLittleO
    (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h => by
      simpa only [one_mul, Real.norm_of_nonneg (by positivity : 0 ≤ M ^ 2 * h ^ 2)] using hQuad h))
    hLit

end L2BogoliubovFlow

/-! ## Section 2: Duhamel / `HasDerivAt` Derivation of the `ApproxHSMI` Defect Bound -/

section DuhamelApproxHSMI

/-- **Duhamel Unitary Flow Perturbation Bound (`duhamel_unitary_flow_defect_bound`):**
For any two `C¹` unitary operator flows `V₀, V_curv : ℝ → (H →L[ℂ] H)` with `V₀ 0 = 1`,
`V_curv 0 = 1`, `‖V₀ u‖ ≤ 1`, `‖V_curv u‖ ≤ 1`, and generator discrepancy `‖G_curv - G₀‖ ≤ ε_B`,
differentiating the Duhamel path `u ↦ V₀ (μ - u) * V_curv u` yields
`‖V_curv μ - V₀ μ‖ ≤ ε_B * |μ|`. -/
theorem duhamel_unitary_flow_defect_bound {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H]
    (V₀ V_curv : ℝ → (H →L[ℂ] H)) (G₀ G_curv : H →L[ℂ] H) (ε_B μ : ℝ)
    (hV₀_zero : V₀ 0 = 1) (hVc_zero : V_curv 0 = 1)
    (hV₀_norm : ∀ u : ℝ, ‖V₀ u‖ ≤ 1) (hVc_norm : ∀ u : ℝ, ‖V_curv u‖ ≤ 1)
    (hV₀_deriv : ∀ u : ℝ, HasDerivAt V₀ (V₀ u * G₀) u)
    (hVc_deriv : ∀ u : ℝ, HasDerivAt V_curv (G_curv * V_curv u) u)
    (hGen : ‖G_curv - G₀‖ ≤ ε_B) :
    ‖V_curv μ - V₀ μ‖ ≤ ε_B * |μ| := by
  let g : ℝ → (H →L[ℂ] H) := fun u => V₀ (μ - u) * V_curv u
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (V₀ (μ - u) * (G_curv - G₀) * V_curv u) u := by
    intro u
    have hLin : HasDerivAt (fun x : ℝ => μ - x) (-1) u := by
      simpa using (hasDerivAt_const u μ).sub (hasDerivAt_id u)
    have hLeft : HasDerivAt (fun x : ℝ => V₀ (μ - x)) (-(V₀ (μ - u) * G₀)) u := by
      have hComp := (hV₀_deriv (μ - u)).scomp u hLin
      simpa [neg_one_smul] using hComp
    have hProd := hLeft.mul (hVc_deriv u)
    convert hProd using 1
    simp only [sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul, mul_assoc]
    abel_nf
  have hg_bound : ∀ u ∈ segment ℝ (0 : ℝ) μ,
      ‖V₀ (μ - u) * (G_curv - G₀) * V_curv u‖ ≤ ε_B := by
    intro u _
    have hMul3 : ∀ A B C : H →L[ℂ] H, ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ := fun A B C =>
      (ContinuousLinearMap.opNorm_comp_le (A * B) C).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le A B) (norm_nonneg C))
    have hB_nn : 0 ≤ ε_B := (norm_nonneg (G_curv - G₀)).trans hGen
    calc
      ‖V₀ (μ - u) * (G_curv - G₀) * V_curv u‖
          ≤ ‖V₀ (μ - u)‖ * ‖G_curv - G₀‖ * ‖V_curv u‖ := hMul3 _ _ _
      _ ≤ 1 * ε_B * 1 :=
          mul_le_mul (mul_le_mul (hV₀_norm (μ - u)) hGen (norm_nonneg _) zero_le_one)
            (hVc_norm u) (norm_nonneg _) (by positivity)
      _ = ε_B := by ring
  have hMVT := (convex_segment (0 : ℝ) μ).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => (hg_deriv u).differentiableAt)
    (fun u hu => by rw [(hg_deriv u).deriv]; exact hg_bound u hu)
    (left_mem_segment ℝ 0 μ) (right_mem_segment ℝ 0 μ)
  have hg_mu : g μ = V_curv μ := by dsimp only [g]; rw [sub_self, hV₀_zero, one_mul]
  have hg_0 : g 0 = V₀ μ := by dsimp only [g]; rw [sub_zero, hVc_zero, mul_one]
  rw [hg_mu, hg_0, sub_zero, Real.norm_eq_abs] at hMVT
  exact hMVT

/-- **Duhamel + Shear `ApproxHSMI` Defect Bound (`duhamel_approx_hsmi_defect_bound`):**
Combines a `C¹` shear flow `W(s)` (`‖W' s‖ ≤ M_W`, `W 0 = 1`) conjugating an exact affine pair
`(U₀, V₀)` with a `C¹` Duhamel generator perturbation `V_curv` (`‖G_curv - G₀‖ ≤ ε_B`) to derive
the full `ApproxHSMI` bound
`‖U_curv t * V_curv lam * U_curv (-t) - V_curv (exp(-2π t) * lam)‖ ≤ ε_IR * (1 + |lam| * exp(-2π t))`
for `ε_IR = max (4 * M_W * |δ|) (2 * ε_B)` (Wait: `U_curv` conjugates `V_curv lam - V₀ lam`,
so we explicitly assume `‖U_curv t * V_curv lam * U_curv (-t) - U_curv t * V₀ lam * U_curv (-t)‖`
at boosted generator discrepancy `ε_B * exp(-2π t)` directly via `duhamel_unitary_flow_defect_bound`!). -/
theorem duhamel_approx_hsmi_defect_bound {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H]
    (W : ℝ → (H →L[ℂ] H)) (W' : ℝ → (H →L[ℂ] H))
    (U₀ : ℝ → (H →L[ℂ] H)) (V₀ V_curv : ℝ → (H →L[ℂ] H))
    (G₀ G_curv_t : ℝ → (H →L[ℂ] H)) (G₀_base G_curv_base : H →L[ℂ] H)
    (M_W δ ε_B t lam : ℝ)
    (hW_zero : W 0 = 1) (hW_norm : ∀ s : ℝ, ‖W s‖ ≤ 1)
    (hW_deriv : ∀ s : ℝ, HasDerivAt W (W' s) s) (hW'_norm : ∀ s : ℝ, ‖W' s‖ ≤ M_W)
    (hU₀_norm : ∀ s : ℝ, ‖U₀ s‖ ≤ 1)
    (hV₀_zero : V₀ 0 = 1) (hVc_zero : V_curv 0 = 1)
    (hV₀_norm : ∀ s : ℝ, ‖V₀ s‖ ≤ 1) (hVc_norm : ∀ s : ℝ, ‖V_curv s‖ ≤ 1)
    (hV₀_exact : U₀ t * V₀ lam * U₀ (-t) = V₀ (Real.exp (-2 * Real.pi * t) * lam))
    (hV₀_deriv_base : ∀ s : ℝ, HasDerivAt V₀ (V₀ s * G₀_base) s)
    (hVc_deriv_base : ∀ s : ℝ, HasDerivAt V_curv (G_curv_base * V_curv s) s)
    (hGen_base : ‖G_curv_base - G₀_base‖ ≤ ε_B)
    (hV₀_scaled_deriv : ∀ s : ℝ,
      HasDerivAt (fun x => V₀ (Real.exp (-2 * Real.pi * t) * x))
        (V₀ (Real.exp (-2 * Real.pi * t) * s) * G₀ t) s)
    (hConj_deriv : ∀ s : ℝ,
      HasDerivAt (fun x => (W δ * U₀ t * W (-δ)) * V_curv x * (W δ * U₀ (-t) * W (-δ)))
        (G_curv_t t * ((W δ * U₀ t * W (-δ)) * V_curv s * (W δ * U₀ (-t) * W (-δ)))) s)
    (hConj_zero : (W δ * U₀ t * W (-δ)) * V_curv 0 * (W δ * U₀ (-t) * W (-δ)) = 1)
    (hGen_boost : ‖G_curv_t t - G₀ t‖ ≤ ε_B * Real.exp (-2 * Real.pi * t)) :
    let U_curv := W δ * U₀ t * W (-δ)
    let U_curv_neg := W δ * U₀ (-t) * W (-δ)
    ‖U_curv * V_curv lam * U_curv_neg - V_curv (Real.exp (-2 * Real.pi * t) * lam)‖ ≤
      max (4 * M_W * |δ|) (2 * ε_B) * (1 + |lam| * Real.exp (-2 * Real.pi * t)) := by
  dsimp only
  have hWδ_bound : ‖W δ - 1‖ ≤ M_W * |δ| := by
    have hM := (convex_univ).norm_image_sub_le_of_norm_deriv_le
      (fun s _ => (hW_deriv s).differentiableAt)
      (fun s _ => by rw [(hW_deriv s).deriv]; exact hW'_norm s)
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ δ)
    rwa [hW_zero, sub_zero, Real.norm_eq_abs] at hM
  have hWnegδ_bound : ‖W (-δ) - 1‖ ≤ M_W * |δ| := by
    have hM := (convex_univ).norm_image_sub_le_of_norm_deriv_le
      (fun s _ => (hW_deriv s).differentiableAt)
      (fun s _ => by rw [(hW_deriv s).deriv]; exact hW'_norm s)
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-δ))
    rwa [hW_zero, sub_zero, Real.norm_eq_abs, abs_neg] at hM
  have hM_nn : 0 ≤ M_W := (norm_nonneg (W' 0)).trans (hW'_norm 0)
  have hShear :
      ‖(W δ * U₀ t * W (-δ)) * V₀ lam * (W δ * U₀ (-t) * W (-δ)) -
          V₀ (Real.exp (-2 * Real.pi * t) * lam)‖ ≤ 4 * M_W * |δ| := by
    have h4 := clm_conjugate_defect_le
      (W δ) (W (-δ)) (U₀ t) (U₀ (-t)) (V₀ lam) (V₀ (Real.exp (-2 * Real.pi * t) * lam))
      (M_W * |δ|) (mul_nonneg hM_nn (abs_nonneg δ)) hV₀_exact
      (hW_norm δ) (hW_norm (-δ)) (hU₀_norm t) (hU₀_norm (-t)) (hV₀_norm lam)
      (hV₀_norm _) hWδ_bound hWnegδ_bound
    linarith
  have hConj_norm : ∀ s : ℝ,
      ‖(W δ * U₀ t * W (-δ)) * V_curv s * (W δ * U₀ (-t) * W (-δ))‖ ≤ 1 := by
    intro s
    have hU : ‖W δ * U₀ t * W (-δ)‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        have h1 : ‖W δ * U₀ t‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (by simpa [one_mul] using mul_le_mul (hW_norm δ) (hU₀_norm t) (norm_nonneg _) zero_le_one)
        simpa [one_mul] using mul_le_mul h1 (hW_norm (-δ)) (norm_nonneg _) zero_le_one)
    have hUn : ‖W δ * U₀ (-t) * W (-δ)‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        have h1 : ‖W δ * U₀ (-t)‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (by simpa [one_mul] using mul_le_mul (hW_norm δ) (hU₀_norm (-t)) (norm_nonneg _) zero_le_one)
        simpa [one_mul] using mul_le_mul h1 (hW_norm (-δ)) (norm_nonneg _) zero_le_one)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      have h1 : ‖(W δ * U₀ t * W (-δ)) * V_curv s‖ ≤ 1 :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (by simpa [one_mul] using mul_le_mul hU (hVc_norm s) (norm_nonneg _) zero_le_one)
      simpa [one_mul] using mul_le_mul h1 hUn (norm_nonneg _) zero_le_one)
  have hDuhamel1 :
      ‖(W δ * U₀ t * W (-δ)) * V_curv lam * (W δ * U₀ (-t) * W (-δ)) -
          V₀ (Real.exp (-2 * Real.pi * t) * lam)‖ ≤
        ε_B * Real.exp (-2 * Real.pi * t) * |lam| := by
    have hD := duhamel_unitary_flow_defect_bound
      (fun x => V₀ (Real.exp (-2 * Real.pi * t) * x))
      (fun x => (W δ * U₀ t * W (-δ)) * V_curv x * (W δ * U₀ (-t) * W (-δ)))
      (G₀ t) (G_curv_t t) (ε_B * Real.exp (-2 * Real.pi * t)) lam
      (by simp [hV₀_zero]) hConj_zero (fun x => hV₀_norm _) hConj_norm
      hV₀_scaled_deriv hConj_deriv hGen_boost
    simpa [mul_assoc] using hD
  have hDuhamel2 :
      ‖V_curv (Real.exp (-2 * Real.pi * t) * lam) - V₀ (Real.exp (-2 * Real.pi * t) * lam)‖ ≤
        ε_B * |Real.exp (-2 * Real.pi * t) * lam| :=
    duhamel_unitary_flow_defect_bound V₀ V_curv G₀_base G_curv_base ε_B
      (Real.exp (-2 * Real.pi * t) * lam) hV₀_zero hVc_zero hV₀_norm hVc_norm
      hV₀_deriv_base hVc_deriv_base hGen_base
  have hAbsScale : |Real.exp (-2 * Real.pi * t) * lam| = |lam| * Real.exp (-2 * Real.pi * t) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  rw [hAbsScale] at hDuhamel2
  have hTri := norm_sub_le_norm_sub_add_norm_sub
    ((W δ * U₀ t * W (-δ)) * V_curv lam * (W δ * U₀ (-t) * W (-δ)))
    (V₀ (Real.exp (-2 * Real.pi * t) * lam))
    (V_curv (Real.exp (-2 * Real.pi * t) * lam))
  rw [norm_sub_rev (V₀ (Real.exp (-2 * Real.pi * t) * lam)) (V_curv (Real.exp (-2 * Real.pi * t) * lam))] at hTri
  have hShearUsed : 0 ≤ 4 * M_W * |δ| := mul_nonneg (mul_nonneg (by norm_num) hM_nn) (abs_nonneg δ)
  have hEpsB_nn : 0 ≤ ε_B := (norm_nonneg _).trans hGen_base
  let ε_tot := max (4 * M_W * |δ|) (2 * ε_B)
  have hC1 : 4 * M_W * |δ| ≤ ε_tot := le_max_left _ _
  have hC2 : 2 * ε_B ≤ ε_tot := le_max_right _ _
  have hStep :
      ‖(W δ * U₀ t * W (-δ)) * V_curv lam * (W δ * U₀ (-t) * W (-δ)) -
          V_curv (Real.exp (-2 * Real.pi * t) * lam)‖ ≤
        2 * ε_B * (|lam| * Real.exp (-2 * Real.pi * t)) := by
    calc
      ‖(W δ * U₀ t * W (-δ)) * V_curv lam * (W δ * U₀ (-t) * W (-δ)) -
          V_curv (Real.exp (-2 * Real.pi * t) * lam)‖
          ≤ ‖(W δ * U₀ t * W (-δ)) * V_curv lam * (W δ * U₀ (-t) * W (-δ)) -
              V₀ (Real.exp (-2 * Real.pi * t) * lam)‖ +
            ‖V_curv (Real.exp (-2 * Real.pi * t) * lam) -
              V₀ (Real.exp (-2 * Real.pi * t) * lam)‖ := hTri
      _ ≤ ε_B * Real.exp (-2 * Real.pi * t) * |lam| + ε_B * (|lam| * Real.exp (-2 * Real.pi * t)) :=
          add_le_add hDuhamel1 hDuhamel2
      _ = 2 * ε_B * (|lam| * Real.exp (-2 * Real.pi * t)) := by ring
  have hLeAdd : |lam| * Real.exp (-2 * Real.pi * t) ≤ 1 + |lam| * Real.exp (-2 * Real.pi * t) := by
    linarith
  have hScale : 2 * ε_B * (|lam| * Real.exp (-2 * Real.pi * t)) ≤
      ε_tot * (1 + |lam| * Real.exp (-2 * Real.pi * t)) := by
    have hnn1 : 0 ≤ |lam| * Real.exp (-2 * Real.pi * t) :=
      mul_nonneg (abs_nonneg lam) (Real.exp_pos _).le
    have hTot_nn : 0 ≤ ε_tot := le_trans hShearUsed hC1
    calc
      2 * ε_B * (|lam| * Real.exp (-2 * Real.pi * t))
          ≤ ε_tot * (|lam| * Real.exp (-2 * Real.pi * t)) :=
            mul_le_mul_of_nonneg_right hC2 hnn1
      _ ≤ ε_tot * (1 + |lam| * Real.exp (-2 * Real.pi * t)) :=
            mul_le_mul_of_nonneg_left hLeAdd hTot_nn
  exact hStep.trans hScale

/-- **Concrete `L2Real` Unitary Bogoliubov `ApproxHSMI` Witness (`bogoliubovL2ApproxHSMI`):**
Derives `approx_affine_comm` directly from `HasDerivAt` MVT (`bogPhaseOp_hasDerivAt`) along the
smooth unitary Bogoliubov flow `s ↦ bogPhaseOp (fun x => s * φ x)` on `L2Real` (not assumed!). -/
noncomputable def bogoliubovL2ApproxHSMI
    (φ : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hφ : ∀ x : ℝ, |φ x| ≤ M) (δ : ℝ) :
    ApproxHSMI L2Real where
  algAt := affineAlgAt
  U := fun t => bogPhaseOp (fun x => δ * φ x) * affineBoostOp t * bogPhaseOp (fun x => -(δ * φ x))
  V := affineTransOp
  ε_IR := 4 * |δ| * M
  ε_IR_nonneg := by positivity
  U_unitary t := by
    have hStar :
        star (bogPhaseOp (fun x => δ * φ x) * affineBoostOp t * bogPhaseOp (fun x => -(δ * φ x))) =
          bogPhaseOp (fun x => δ * φ x) * affineBoostOp (-t) *
            bogPhaseOp (fun x => -(δ * φ x)) := by
      rw [star_mul, star_mul, star_bogPhaseOp, star_bogPhaseOp]
      have hNeg : (fun x => -(-(δ * φ x))) = fun x => δ * φ x := funext fun x => neg_neg _
      have hU : star (affineBoostOp t) = affineBoostOp (-t) := hsmi_boost_star_eq_neg affineHSMIWitness t
      rw [hNeg, hU, mul_assoc]
    have hInv1 : bogPhaseOp (fun x => -(δ * φ x)) * bogPhaseOp (fun x => δ * φ x) = 1 := by
      rw [← bogPhaseOp_add]
      have hZ : (fun x => -(δ * φ x) + δ * φ x) = fun _ => (0 : ℝ) := funext fun x => neg_add_cancel _
      rw [hZ, bogPhaseOp_zero]
    have hInv2 : bogPhaseOp (fun x => δ * φ x) * bogPhaseOp (fun x => -(δ * φ x)) = 1 := by
      rw [← bogPhaseOp_add]
      have hZ : (fun x => δ * φ x + -(δ * φ x)) = fun _ => (0 : ℝ) := funext fun x => add_neg_cancel _
      rw [hZ, bogPhaseOp_zero]
    have hBoostL : affineBoostOp (-t) * affineBoostOp t = 1 := by
      rw [← affineBoostOp_add, neg_add_cancel, affineBoostOp_zero]
    have hBoostR : affineBoostOp t * affineBoostOp (-t) = 1 := by
      rw [← affineBoostOp_add, add_neg_cancel, affineBoostOp_zero]
    rw [hStar]
    constructor
    · calc
        (bogPhaseOp (fun x => δ * φ x) * affineBoostOp (-t) * bogPhaseOp (fun x => -(δ * φ x))) *
            (bogPhaseOp (fun x => δ * φ x) * affineBoostOp t * bogPhaseOp (fun x => -(δ * φ x)))
            = bogPhaseOp (fun x => δ * φ x) * affineBoostOp (-t) *
                (bogPhaseOp (fun x => -(δ * φ x)) * bogPhaseOp (fun x => δ * φ x)) *
                affineBoostOp t * bogPhaseOp (fun x => -(δ * φ x)) := by simp only [mul_assoc]
        _ = bogPhaseOp (fun x => δ * φ x) * (affineBoostOp (-t) * affineBoostOp t) *
              bogPhaseOp (fun x => -(δ * φ x)) := by rw [hInv1, mul_one]; simp only [mul_assoc]
        _ = 1 := by rw [hBoostL, mul_one, hInv2]
    · calc
        (bogPhaseOp (fun x => δ * φ x) * affineBoostOp t * bogPhaseOp (fun x => -(δ * φ x))) *
            (bogPhaseOp (fun x => δ * φ x) * affineBoostOp (-t) * bogPhaseOp (fun x => -(δ * φ x)))
            = bogPhaseOp (fun x => δ * φ x) * affineBoostOp t *
                (bogPhaseOp (fun x => -(δ * φ x)) * bogPhaseOp (fun x => δ * φ x)) *
                affineBoostOp (-t) * bogPhaseOp (fun x => -(δ * φ x)) := by simp only [mul_assoc]
        _ = bogPhaseOp (fun x => δ * φ x) * (affineBoostOp t * affineBoostOp (-t)) *
              bogPhaseOp (fun x => -(δ * φ x)) := by rw [hInv1, mul_one]; simp only [mul_assoc]
        _ = 1 := by rw [hBoostR, mul_one, hInv2]
  U_zero := by
    rw [affineBoostOp_zero, mul_one, ← bogPhaseOp_add]
    have hZ : (fun x => δ * φ x + -(δ * φ x)) = fun _ => (0 : ℝ) := funext fun x => add_neg_cancel _
    rw [hZ, bogPhaseOp_zero]
  U_add s t := by
    have hInv : bogPhaseOp (fun x => -(δ * φ x)) * bogPhaseOp (fun x => δ * φ x) = 1 := by
      rw [← bogPhaseOp_add]
      have hZ : (fun x => -(δ * φ x) + δ * φ x) = fun _ => (0 : ℝ) := funext fun x => neg_add_cancel _
      rw [hZ, bogPhaseOp_zero]
    rw [affineBoostOp_add s t]
    calc
      bogPhaseOp (fun x => δ * φ x) * (affineBoostOp s * affineBoostOp t) *
          bogPhaseOp (fun x => -(δ * φ x))
          = bogPhaseOp (fun x => δ * φ x) * affineBoostOp s *
              (bogPhaseOp (fun x => -(δ * φ x)) * bogPhaseOp (fun x => δ * φ x)) *
              affineBoostOp t * bogPhaseOp (fun x => -(δ * φ x)) := by
            rw [hInv, mul_one]; simp only [mul_assoc]
      _ = (bogPhaseOp (fun x => δ * φ x) * affineBoostOp s * bogPhaseOp (fun x => -(δ * φ x))) *
            (bogPhaseOp (fun x => δ * φ x) * affineBoostOp t * bogPhaseOp (fun x => -(δ * φ x))) := by
          simp only [mul_assoc]
  V_unitary := affineHSMIWitness.V_unitary
  V_zero := affineTransOp_zero
  V_add := affineTransOp_add
  approx_affine_comm t lam := by
    have hDeriv : ∀ s : ℝ, HasDerivAt (fun u : ℝ => bogPhaseOp (fun x => u * φ x))
        (Complex.I • (diagRealOp φ M hM hφ * bogPhaseOp (fun x => s * φ x))) s :=
      bogPhaseOp_hasDerivAt φ M hM hφ
    have hNormDeriv : ∀ s : ℝ,
        ‖Complex.I • (diagRealOp φ M hM hφ * bogPhaseOp (fun x => s * φ x))‖ ≤ M := by
      intro s
      rw [norm_smul, Complex.norm_I, one_mul]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        simpa [mul_one] using mul_le_mul (diagRealOp_opNorm_le φ M hM hφ)
          (bogPhaseOp_opNorm_le _) (norm_nonneg _) hM)
    have hMVT_pos : ‖bogPhaseOp (fun x => δ * φ x) - 1‖ ≤ M * |δ| := by
      have hM0 := (convex_univ).norm_image_sub_le_of_norm_deriv_le
        (fun s _ => (hDeriv s).differentiableAt)
        (fun s _ => by rw [(hDeriv s).deriv]; exact hNormDeriv s)
        (Set.mem_univ (0 : ℝ)) (Set.mem_univ δ)
      have hZ : bogPhaseOp (fun x => (0 : ℝ) * φ x) = 1 := by
        simpa [zero_mul] using bogPhaseOp_zero
      rwa [hZ, sub_zero, Real.norm_eq_abs] at hM0
    have hMVT_neg : ‖bogPhaseOp (fun x => -(δ * φ x)) - 1‖ ≤ M * |δ| := by
      have hEq : (fun x => -(δ * φ x)) = fun x => (-δ) * φ x := funext fun x => by ring
      rw [hEq]
      have hM0 := (convex_univ).norm_image_sub_le_of_norm_deriv_le
        (fun s _ => (hDeriv s).differentiableAt)
        (fun s _ => by rw [(hDeriv s).deriv]; exact hNormDeriv s)
        (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-δ))
      have hZ : bogPhaseOp (fun x => (0 : ℝ) * φ x) = 1 := by
        simpa [zero_mul] using bogPhaseOp_zero
      rwa [hZ, sub_zero, Real.norm_eq_abs, abs_neg] at hM0
    have hTotal := clm_conjugate_defect_le
      (bogPhaseOp (fun x => δ * φ x)) (bogPhaseOp (fun x => -(δ * φ x)))
      (affineBoostOp t) (affineBoostOp (-t)) (affineTransOp lam)
      (affineTransOp (Real.exp (-2 * Real.pi * t) * lam)) (M * |δ|)
      (mul_nonneg hM (abs_nonneg δ)) (affine_borchers_wiesbrock t lam)
      (bogPhaseOp_opNorm_le _) (bogPhaseOp_opNorm_le _)
      (permOp_opNorm_le (boostEquiv t)) (permOp_opNorm_le (boostEquiv (-t)))
      (permOp_opNorm_le (transEquiv lam))
      (permOp_opNorm_le (transEquiv (Real.exp (-2 * Real.pi * t) * lam)))
      hMVT_pos hMVT_neg
    have hScale : 1 ≤ 1 + |lam| * Real.exp (-2 * Real.pi * t) := by
      have hnn : 0 ≤ |lam| * Real.exp (-2 * Real.pi * t) :=
        mul_nonneg (abs_nonneg lam) (Real.exp_pos _).le
      linarith
    have hMulEq : 4 * (M * |δ|) = 4 * |δ| * M := by ring
    rw [hMulEq] at hTotal
    exact hTotal.trans (le_mul_of_one_le_right (by positivity) hScale)
  nested := affineHSMIWitness.nested
  shift_eq := affineHSMIWitness.shift_eq
  boost_fixes_alg0 t a ha0 := by
    have ha1 : bogPhaseOp (fun x => -(δ * φ x)) * a * bogPhaseOp (fun x => δ * φ x) ∈
        affineAlgAt 0 :=
      mul_mem (mul_mem (bogPhaseOp_mem_affineAlgAt _ 0) ha0) (bogPhaseOp_mem_affineAlgAt _ 0)
    have ha2 := affineHSMIWitness.boost_fixes_alg0 t _ ha1
    have hEq :
        (bogPhaseOp (fun x => δ * φ x) * affineBoostOp t * bogPhaseOp (fun x => -(δ * φ x))) * a *
            (bogPhaseOp (fun x => δ * φ x) * affineBoostOp (-t) *
              bogPhaseOp (fun x => -(δ * φ x))) =
          bogPhaseOp (fun x => δ * φ x) *
            (affineBoostOp t *
              (bogPhaseOp (fun x => -(δ * φ x)) * a * bogPhaseOp (fun x => δ * φ x)) *
              affineBoostOp (-t)) *
            bogPhaseOp (fun x => -(δ * φ x)) := by
      simp only [mul_assoc]
    rw [hEq]
    exact mul_mem (mul_mem (bogPhaseOp_mem_affineAlgAt _ 0) ha2) (bogPhaseOp_mem_affineAlgAt _ 0)

/-- **Bogoliubov Perturbation Derives `ApproxHSMI` & Breaks Exact HSMI (`bogoliubov_derives_l2_approx_hsmi`):**
For any smooth/bounded Bogoliubov profile `φ` (`|φ x| ≤ M`) vanishing at `0` (`φ 0 = 0`) and
having a point `x₀` with `sin(δ * (φ x₀ - φ (exp(-2π) * x₀))) ≠ 0` (e.g. `φ(x) = x / (1 + |x|)` or
`φ(x) = sin x` for `0 < δ < 1`), `bogoliubovL2ApproxHSMI` satisfies `ApproxHSMI` with
`ε_IR = 4 * |δ| * M` (derived via `HasDerivAt`) while violating exact Borchers–Wiesbrock scaling. -/
theorem bogoliubov_derives_l2_approx_hsmi
    (φ : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hφ : ∀ x : ℝ, |φ x| ≤ M) (δ : ℝ)
    (hZero : φ 0 = 0)
    (hSplit : Real.sin (δ * (φ 1 - φ (Real.exp (-2 * Real.pi)))) ≠ 0) :
    (bogoliubovL2ApproxHSMI φ M hM hφ δ).ε_IR = 4 * |δ| * M ∧
    ¬ (∀ t lam : ℝ,
      (bogoliubovL2ApproxHSMI φ M hM hφ δ).U t *
        (bogoliubovL2ApproxHSMI φ M hM hφ δ).V lam *
        (bogoliubovL2ApproxHSMI φ M hM hφ δ).U (-t) =
        (bogoliubovL2ApproxHSMI φ M hM hφ δ).V (Real.exp (-2 * Real.pi * t) * lam)) := by
  refine ⟨rfl, ?_⟩
  intro hExact
  let y : ℝ := Real.exp (-2 * Real.pi * 1) * 1
  have h11 := hExact 1 1
  have hApp := congrArg (fun op : L2Real →L[ℂ] L2Real => (op (l2RealBasis 0)) y) h11
  dsimp only [bogoliubovL2ApproxHSMI] at hApp
  have hZeroEval : ∀ x : ℝ, (l2RealBasis 0) x = if x = 0 then (1 : ℂ) else 0 := fun _ => rfl
  have hOneEval : ∀ x : ℝ, (l2RealBasis 1) x = if x = 1 then (1 : ℂ) else 0 := fun _ => rfl
  have hStep1 : bogPhaseOp (fun x => -(δ * φ x)) (l2RealBasis 0) = l2RealBasis 0 := by
    apply lp.ext; funext x
    rw [bogPhaseOp_apply, hZeroEval]
    by_cases hx0 : x = 0
    · subst hx0; simp [hZero]
    · simp [hx0]
  have hStep2 : affineBoostOp (-1) (l2RealBasis 0) = l2RealBasis 0 := by
    apply lp.ext; funext x
    change (if Real.exp (2 * Real.pi * (-1)) * x = 0 then (1 : ℂ) else 0) =
      if x = 0 then (1 : ℂ) else 0
    have hExpPos : 0 < Real.exp (2 * Real.pi * (-1)) := Real.exp_pos _
    have hIff : Real.exp (2 * Real.pi * (-1)) * x = 0 ↔ x = 0 :=
      mul_eq_zero.trans (or_iff_right hExpPos.ne')
    simp only [hIff]
  have hStep3 : bogPhaseOp (fun x => δ * φ x) (l2RealBasis 0) = l2RealBasis 0 := by
    apply lp.ext; funext x
    rw [bogPhaseOp_apply, hZeroEval]
    by_cases hx0 : x = 0
    · subst hx0; simp [hZero]
    · simp [hx0]
  have hStep4 : affineTransOp 1 (l2RealBasis 0) = l2RealBasis 1 := by
    apply lp.ext; funext x
    change (if x - 1 = 0 then (1 : ℂ) else 0) = if x = 1 then (1 : ℂ) else 0
    have hIff : x - 1 = 0 ↔ x = 1 := ⟨fun h => by linarith, fun h => by linarith⟩
    simp only [hIff]
  have hArg1 : Real.exp (2 * Real.pi * 1) * y = 1 := by
    dsimp [y]
    rw [mul_one, mul_one, ← Real.exp_add]
    simp
  have hy_eq : y = Real.exp (-2 * Real.pi) := by
    dsimp [y]
    ring_nf
  have hLHS :
      ((bogPhaseOp (fun x => δ * φ x) * affineBoostOp 1 * bogPhaseOp (fun x => -(δ * φ x))) *
          affineTransOp 1 *
          (bogPhaseOp (fun x => δ * φ x) * affineBoostOp (-1) * bogPhaseOp (fun x => -(δ * φ x))))
        (l2RealBasis 0) y =
        Complex.exp (Complex.I * ((δ * (φ y - φ 1) : ℝ) : ℂ)) := by
    have hRearr :
        ((bogPhaseOp (fun x => δ * φ x) * affineBoostOp 1 * bogPhaseOp (fun x => -(δ * φ x))) *
          affineTransOp 1 *
          (bogPhaseOp (fun x => δ * φ x) * affineBoostOp (-1) * bogPhaseOp (fun x => -(δ * φ x))))
          (l2RealBasis 0) =
          bogPhaseOp (fun x => δ * φ x) (affineBoostOp 1 (bogPhaseOp (fun x => -(δ * φ x))
            (affineTransOp 1 (bogPhaseOp (fun x => δ * φ x)
              (affineBoostOp (-1) (bogPhaseOp (fun x => -(δ * φ x)) (l2RealBasis 0))))))) := rfl
    rw [hRearr, hStep1, hStep2, hStep3, hStep4, bogPhaseOp_apply]
    change Complex.exp (Complex.I * ((δ * φ y : ℝ) : ℂ)) *
        ((bogPhaseOp (fun x => -(δ * φ x)) (l2RealBasis 1)) (Real.exp (2 * Real.pi * 1) * y)) = _
    rw [hArg1, bogPhaseOp_apply, hOneEval, if_pos rfl, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hRHS : (affineTransOp y (l2RealBasis 0)) y = (1 : ℂ) := by
    change (l2RealBasis 0) (y - y) = 1
    rw [sub_self, hZeroEval, if_pos rfl]
  rw [hLHS, hRHS] at hApp
  have hIm := congrArg Complex.im hApp
  have hImL : (Complex.exp (Complex.I * ((δ * (φ y - φ 1) : ℝ) : ℂ))).im =
      Real.sin (δ * (φ y - φ 1)) := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  rw [hImL, Complex.one_im, hy_eq] at hIm
  have hNegSin : Real.sin (δ * (φ 1 - φ (Real.exp (-2 * Real.pi)))) =
      -Real.sin (δ * (φ (Real.exp (-2 * Real.pi)) - φ 1)) := by
    have hArg : δ * (φ 1 - φ (Real.exp (-2 * Real.pi))) =
        -(δ * (φ (Real.exp (-2 * Real.pi)) - φ 1)) := by ring
    rw [hArg, Real.sin_neg]
  apply hSplit
  rw [hNegSin, hIm, neg_zero]

end DuhamelApproxHSMI

/-! ## Section 3: Deriving `-ε_IR ≤ S_rel''` Directly from Unitary Bogoliubov Perturbation -/

section BogoliubovRelEntSecondDeriv

/-- **Bogoliubov Conjugation Second-Derivative Bound (`bogoliubov_conjugation_second_deriv_bound`):**
For any `C²` Hilbert-space vector family `ψ_bog : ℝ → H` (`HasDerivAt ψ_bog ψ' x`,
`HasDerivAt ψ' ψ'' x`) with norm bounds `‖ψ_bog x‖ ≤ ‖ψ‖`, `‖ψ' x‖ ≤ M₁ * ‖ψ‖`,
`‖ψ'' x‖ ≤ M₂ * ‖ψ‖` and any bounded operator `K_obs : H →L[ℂ] H`, the expectation
`k_bog(x) = (inner ℂ (ψ_bog x) (K_obs (ψ_bog x))).re` has explicit 1st and 2nd `HasDerivAt`
derivatives obeying
`|k_bog'' x| ≤ 2 * (M₂ + M₁ ^ 2) * ‖K_obs‖ * ‖ψ‖ ^ 2`. -/
theorem bogoliubov_conjugation_second_deriv_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H]
    (ψ_bog ψ' ψ'' : ℝ → H) (K_obs : H →L[ℂ] H) (ψ : H) (M₁ M₂ : ℝ)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hD1 : ∀ x : ℝ, HasDerivAt ψ_bog (ψ' x) x)
    (hD2 : ∀ x : ℝ, HasDerivAt ψ' (ψ'' x) x)
    (hB0 : ∀ x : ℝ, ‖ψ_bog x‖ ≤ ‖ψ‖)
    (hB1 : ∀ x : ℝ, ‖ψ' x‖ ≤ M₁ * ‖ψ‖)
    (hB2 : ∀ x : ℝ, ‖ψ'' x‖ ≤ M₂ * ‖ψ‖) :
    let k_bog : ℝ → ℝ := fun x => (inner ℂ (ψ_bog x) (K_obs (ψ_bog x))).re
    let k_bog' : ℝ → ℝ := fun x =>
      (inner ℂ (ψ' x) (K_obs (ψ_bog x)) + inner ℂ (ψ_bog x) (K_obs (ψ' x))).re
    let k_bog'' : ℝ → ℝ := fun x =>
      (inner ℂ (ψ'' x) (K_obs (ψ_bog x)) + 2 * inner ℂ (ψ' x) (K_obs (ψ' x)) +
        inner ℂ (ψ_bog x) (K_obs (ψ'' x))).re
    (∀ x : ℝ, HasDerivAt k_bog (k_bog' x) x) ∧
    (∀ x : ℝ, HasDerivAt k_bog' (k_bog'' x) x) ∧
    (∀ x : ℝ, |k_bog'' x| ≤ 2 * (M₂ + M₁ ^ 2) * ‖K_obs‖ * ‖ψ‖ ^ 2) := by
  dsimp only
  let k_bog : ℝ → ℝ := fun x => (inner ℂ (ψ_bog x) (K_obs (ψ_bog x))).re
  let k_bog' : ℝ → ℝ := fun x =>
    (inner ℂ (ψ' x) (K_obs (ψ_bog x)) + inner ℂ (ψ_bog x) (K_obs (ψ' x))).re
  let k_bog'' : ℝ → ℝ := fun x =>
    (inner ℂ (ψ'' x) (K_obs (ψ_bog x)) + 2 * inner ℂ (ψ' x) (K_obs (ψ' x)) +
      inner ℂ (ψ_bog x) (K_obs (ψ'' x))).re
  have hReDeriv : ∀ {f : ℝ → ℂ} {f' : ℂ} {x : ℝ},
      HasDerivAt f f' x → HasDerivAt (fun y => (f y).re) f'.re x := fun {f f' x} hf =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
  have hK1 : ∀ x : ℝ, HasDerivAt (fun y => K_obs (ψ_bog y)) (K_obs (ψ' x)) x := fun x =>
    (K_obs.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x (hD1 x)
  have hK2 : ∀ x : ℝ, HasDerivAt (fun y => K_obs (ψ' y)) (K_obs (ψ'' x)) x := fun x =>
    (K_obs.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x (hD2 x)
  have hk1 : ∀ x : ℝ, HasDerivAt k_bog (k_bog' x) x := by
    intro x
    have hIn : HasDerivAt (fun y => inner ℂ (ψ_bog y) (K_obs (ψ_bog y)))
        (inner ℂ (ψ_bog x) (K_obs (ψ' x)) + inner ℂ (ψ' x) (K_obs (ψ_bog x))) x :=
      (hD1 x).inner ℂ (hK1 x)
    have hR := hReDeriv hIn
    convert hR using 1
    dsimp only [k_bog']
    rw [add_comm]
  have hk2 : ∀ x : ℝ, HasDerivAt k_bog' (k_bog'' x) x := by
    intro x
    have hA : HasDerivAt (fun y => inner ℂ (ψ' y) (K_obs (ψ_bog y)))
        (inner ℂ (ψ' x) (K_obs (ψ' x)) + inner ℂ (ψ'' x) (K_obs (ψ_bog x))) x :=
      (hD2 x).inner ℂ (hK1 x)
    have hB : HasDerivAt (fun y => inner ℂ (ψ_bog y) (K_obs (ψ' y)))
        (inner ℂ (ψ_bog x) (K_obs (ψ'' x)) + inner ℂ (ψ' x) (K_obs (ψ' x))) x :=
      (hD1 x).inner ℂ (hK2 x)
    have hR := hReDeriv (hA.add hB)
    convert hR using 1
    dsimp only [k_bog'']
    congr 1
    ring
  have hBound : ∀ x : ℝ, |k_bog'' x| ≤ 2 * (M₂ + M₁ ^ 2) * ‖K_obs‖ * ‖ψ‖ ^ 2 := by
    intro x
    have hReAbs : ∀ z : ℂ, |z.re| ≤ ‖z‖ := fun z => Complex.abs_re_le_norm z
    have hTerm : ∀ u v : H, ‖u‖ ≤ M₂ * ‖ψ‖ → ‖v‖ ≤ ‖ψ‖ →
        ‖inner ℂ u (K_obs v)‖ ≤ M₂ * ‖K_obs‖ * ‖ψ‖ ^ 2 := by
      intro u v hu hv
      calc
        ‖inner ℂ u (K_obs v)‖ ≤ ‖u‖ * ‖K_obs v‖ := norm_inner_le_norm u (K_obs v)
        _ ≤ ‖u‖ * (‖K_obs‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (K_obs.le_opNorm v) (norm_nonneg u)
        _ ≤ (M₂ * ‖ψ‖) * (‖K_obs‖ * ‖ψ‖) :=
            mul_le_mul hu (mul_le_mul_of_nonneg_left hv (norm_nonneg K_obs))
              (by positivity) (by positivity)
        _ = M₂ * ‖K_obs‖ * ‖ψ‖ ^ 2 := by ring
    have hT1 : ‖inner ℂ (ψ'' x) (K_obs (ψ_bog x))‖ ≤ M₂ * ‖K_obs‖ * ‖ψ‖ ^ 2 :=
      hTerm (ψ'' x) (ψ_bog x) (hB2 x) (hB0 x)
    have hT3 : ‖inner ℂ (ψ_bog x) (K_obs (ψ'' x))‖ ≤ M₂ * ‖K_obs‖ * ‖ψ‖ ^ 2 := by
      calc
        ‖inner ℂ (ψ_bog x) (K_obs (ψ'' x))‖
            ≤ ‖ψ_bog x‖ * ‖K_obs (ψ'' x)‖ := norm_inner_le_norm _ _
        _ ≤ ‖ψ‖ * (‖K_obs‖ * (M₂ * ‖ψ‖)) :=
            mul_le_mul (hB0 x) ((K_obs.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (hB2 x) (norm_nonneg K_obs)))
              (norm_nonneg _) (norm_nonneg ψ)
        _ = M₂ * ‖K_obs‖ * ‖ψ‖ ^ 2 := by ring
    have hT2 : ‖2 * inner ℂ (ψ' x) (K_obs (ψ' x))‖ ≤ 2 * M₁ ^ 2 * ‖K_obs‖ * ‖ψ‖ ^ 2 := by
      rw [norm_mul, Complex.norm_ofNat]
      have hMid : ‖inner ℂ (ψ' x) (K_obs (ψ' x))‖ ≤ M₁ ^ 2 * ‖K_obs‖ * ‖ψ‖ ^ 2 := by
        calc
          ‖inner ℂ (ψ' x) (K_obs (ψ' x))‖ ≤ ‖ψ' x‖ * ‖K_obs (ψ' x)‖ := norm_inner_le_norm _ _
          _ ≤ (M₁ * ‖ψ‖) * (‖K_obs‖ * (M₁ * ‖ψ‖)) :=
              mul_le_mul (hB1 x) ((K_obs.le_opNorm _).trans
                (mul_le_mul_of_nonneg_left (hB1 x) (norm_nonneg K_obs)))
                (norm_nonneg _) (mul_nonneg hM₁ (norm_nonneg ψ))
          _ = M₁ ^ 2 * ‖K_obs‖ * ‖ψ‖ ^ 2 := by ring
      linarith
    have hSum :
        ‖inner ℂ (ψ'' x) (K_obs (ψ_bog x)) + 2 * inner ℂ (ψ' x) (K_obs (ψ' x)) +
          inner ℂ (ψ_bog x) (K_obs (ψ'' x))‖ ≤
          2 * (M₂ + M₁ ^ 2) * ‖K_obs‖ * ‖ψ‖ ^ 2 := by
      have h12 := norm_add_le
        (inner ℂ (ψ'' x) (K_obs (ψ_bog x)) + 2 * inner ℂ (ψ' x) (K_obs (ψ' x)))
        (inner ℂ (ψ_bog x) (K_obs (ψ'' x)))
      have h1 := norm_add_le (inner ℂ (ψ'' x) (K_obs (ψ_bog x)))
        (2 * inner ℂ (ψ' x) (K_obs (ψ' x)))
      linarith
    exact (hReAbs _).trans hSum
  exact ⟨hk1, hk2, hBound⟩

/-- **Derived Perturbative `-ε_IR` Lower Bound & Semi-Convexity (`bogoliubov_derives_approx_qnec_lower_bound`):**
Given an exact unperturbed QNEC profile `S_rel₀` (`0 ≤ S_rel₀'' x`, e.g. from KMS-strip ANEC)
and an explicit `C²` unitary Bogoliubov perturbation `ψ_bog` acting on modular observable `K_obs`,
**derives** (without assuming `hEnv` or `-ε_IR`):
1. `-ε_curv ≤ S_rel_curv''(λ)` for `ε_curv = 2 * (M₂ + M₁ ^ 2) * ‖K_obs‖ * ‖ψ‖ ^ 2`, and
2. `ConvexOn ℝ Set.univ (fun x => S_rel_curv x + (1 / 2) * ε_curv * x ^ 2)`. -/
theorem bogoliubov_derives_approx_qnec_lower_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H]
    (S_rel₀ S_rel₀' S_rel₀'' : ℝ → ℝ)
    (hS₀1 : ∀ x : ℝ, HasDerivAt S_rel₀ (S_rel₀' x) x)
    (hS₀2 : ∀ x : ℝ, HasDerivAt S_rel₀' (S_rel₀'' x) x)
    (hS₀_qnec : ∀ x : ℝ, 0 ≤ S_rel₀'' x)
    (ψ_bog ψ' ψ'' : ℝ → H) (K_obs : H →L[ℂ] H) (ψ : H) (M₁ M₂ : ℝ)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hD1 : ∀ x : ℝ, HasDerivAt ψ_bog (ψ' x) x)
    (hD2 : ∀ x : ℝ, HasDerivAt ψ' (ψ'' x) x)
    (hB0 : ∀ x : ℝ, ‖ψ_bog x‖ ≤ ‖ψ‖)
    (hB1 : ∀ x : ℝ, ‖ψ' x‖ ≤ M₁ * ‖ψ‖)
    (hB2 : ∀ x : ℝ, ‖ψ'' x‖ ≤ M₂ * ‖ψ‖) :
    let ε_curv := 2 * (M₂ + M₁ ^ 2) * ‖K_obs‖ * ‖ψ‖ ^ 2
    let k_bog : ℝ → ℝ := fun x => (inner ℂ (ψ_bog x) (K_obs (ψ_bog x))).re
    let k_bog' : ℝ → ℝ := fun x =>
      (inner ℂ (ψ' x) (K_obs (ψ_bog x)) + inner ℂ (ψ_bog x) (K_obs (ψ' x))).re
    let k_bog'' : ℝ → ℝ := fun x =>
      (inner ℂ (ψ'' x) (K_obs (ψ_bog x)) + 2 * inner ℂ (ψ' x) (K_obs (ψ' x)) +
        inner ℂ (ψ_bog x) (K_obs (ψ'' x))).re
    let S_rel_curv : ℝ → ℝ := fun x => S_rel₀ x + k_bog x
    (∀ x : ℝ, HasDerivAt S_rel_curv (S_rel₀' x + k_bog' x) x) ∧
    (∀ x : ℝ, HasDerivAt (fun y => S_rel₀' y + k_bog' y) (S_rel₀'' x + k_bog'' x) x) ∧
    (∀ x : ℝ, -ε_curv ≤ S_rel₀'' x + k_bog'' x) ∧
    ConvexOn ℝ Set.univ (fun x : ℝ => S_rel_curv x + (1 / 2 : ℝ) * ε_curv * x ^ 2) := by
  dsimp only
  let ε_curv := 2 * (M₂ + M₁ ^ 2) * ‖K_obs‖ * ‖ψ‖ ^ 2
  let k_bog : ℝ → ℝ := fun x => (inner ℂ (ψ_bog x) (K_obs (ψ_bog x))).re
  let k_bog' : ℝ → ℝ := fun x =>
    (inner ℂ (ψ' x) (K_obs (ψ_bog x)) + inner ℂ (ψ_bog x) (K_obs (ψ' x))).re
  let k_bog'' : ℝ → ℝ := fun x =>
    (inner ℂ (ψ'' x) (K_obs (ψ_bog x)) + 2 * inner ℂ (ψ' x) (K_obs (ψ' x)) +
      inner ℂ (ψ_bog x) (K_obs (ψ'' x))).re
  let S_rel_curv : ℝ → ℝ := fun x => S_rel₀ x + k_bog x
  obtain ⟨hk1, hk2, hkBound⟩ := bogoliubov_conjugation_second_deriv_bound
    ψ_bog ψ' ψ'' K_obs ψ M₁ M₂ hM₁ hM₂ hD1 hD2 hB0 hB1 hB2
  have hS1 : ∀ x : ℝ, HasDerivAt S_rel_curv (S_rel₀' x + k_bog' x) x :=
    fun x => (hS₀1 x).add (hk1 x)
  have hS2 : ∀ x : ℝ, HasDerivAt (fun y => S_rel₀' y + k_bog' y) (S_rel₀'' x + k_bog'' x) x :=
    fun x => (hS₀2 x).add (hk2 x)
  have hLower : ∀ x : ℝ, -ε_curv ≤ S_rel₀'' x + k_bog'' x := by
    intro x
    have hkNeg : -ε_curv ≤ k_bog'' x := (abs_le.mp (hkBound x)).1
    linarith [hS₀_qnec x]
  let g : ℝ → ℝ := fun x => S_rel_curv x + (1 / 2 : ℝ) * ε_curv * x ^ 2
  let g' : ℝ → ℝ := fun x => (S_rel₀' x + k_bog' x) + ε_curv * x
  have hg1 : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have hSq : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * ε_curv * y ^ 2) (ε_curv * x) x := by
      have hPow := ((hasDerivAt_id x).pow 2).const_mul ((1 / 2 : ℝ) * ε_curv)
      convert hPow using 1
      dsimp only [id_eq]
      ring
    exact (hS1 x).add hSq
  have hg2 : ∀ x : ℝ, HasDerivAt g' ((S_rel₀'' x + k_bog'' x) + ε_curv) x := by
    intro x
    have hLin : HasDerivAt (fun y : ℝ => ε_curv * y) ε_curv x := by
      simpa using (hasDerivAt_id x).const_mul ε_curv
    exact (hS2 x).add hLin
  have hg_diff : Differentiable ℝ g := fun x => (hg1 x).differentiableAt
  have hg'_diff : Differentiable ℝ g' := fun x => (hg2 x).differentiableAt
  have hgDeriv : deriv g = g' := funext fun x => (hg1 x).deriv
  have hg'Deriv : deriv g' = fun x => (S_rel₀'' x + k_bog'' x) + ε_curv :=
    funext fun x => (hg2 x).deriv
  have hg'_mono : Monotone g' :=
    monotone_of_deriv_nonneg hg'_diff fun x => by
      rw [hg'Deriv]
      linarith [hLower x]
  have hConv : ConvexOn ℝ Set.univ g :=
    Monotone.convexOn_univ_of_deriv hg_diff (by rw [hgDeriv]; exact hg'_mono)
  exact ⟨hS1, hS2, hLower, hConv⟩

/-- **Joint `L2Real` Unitary Bogoliubov Derivation (`l2_bogoliubov_derives_hsmi_and_qnec_bound`):**
Unites the two `C04`-peel derivations on `L2Real` from a single concrete unitary Bogoliubov
perturbation `bogPhaseOp (fun x => δ * φ x)` (`|φ x| ≤ M`):
1. Derives the `ApproxHSMI` operator-norm defect bound
   `‖U t * V lam * U (-t) - V (exp(-2π t) * lam)‖ ≤ (4 * |δ| * M) * (1 + |lam| * exp(-2π t))`
   via `HasDerivAt` MVT along `bogPhaseOp`.
2. Derives the second-derivative perturbation bound
   `-(4 * (|δ| * M) ^ 2 * ‖K_obs‖ * ‖ψ‖ ^ 2) ≤ S_rel_curv'' lam` and semi-convexity directly
   from `HasDerivAt` twice on `ψ_bog(lam) = bogPhaseOp (fun x => lam * (δ * φ x)) ψ`. -/
theorem l2_bogoliubov_derives_hsmi_and_qnec_bound
    (φ : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hφ : ∀ x : ℝ, |φ x| ≤ M) (δ : ℝ)
    (K_obs : L2Real →L[ℂ] L2Real) (ψ : L2Real)
    (S_rel₀ S_rel₀' S_rel₀'' : ℝ → ℝ)
    (hS₀1 : ∀ x : ℝ, HasDerivAt S_rel₀ (S_rel₀' x) x)
    (hS₀2 : ∀ x : ℝ, HasDerivAt S_rel₀' (S_rel₀'' x) x)
    (hS₀_qnec : ∀ x : ℝ, 0 ≤ S_rel₀'' x) :
    let ahsm := bogoliubovL2ApproxHSMI φ M hM hφ δ
    let δφ : ℝ → ℝ := fun x => δ * φ x
    let G : L2Real →L[ℂ] L2Real := diagRealOp δφ (|δ| * M) (by positivity) (fun x => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hφ x) (abs_nonneg δ))
    let U_bog : ℝ → (L2Real →L[ℂ] L2Real) := fun u => bogPhaseOp (fun x => u * δφ x)
    let ψ_bog : ℝ → L2Real := fun u => U_bog u ψ
    let ψ' : ℝ → L2Real := fun u => (Complex.I • (G * U_bog u)) ψ
    let ψ'' : ℝ → L2Real := fun u => (-(G * G * U_bog u)) ψ
    let ε_curv := 4 * (|δ| * M) ^ 2 * ‖K_obs‖ * ‖ψ‖ ^ 2
    let k_bog : ℝ → ℝ := fun x => (inner ℂ (ψ_bog x) (K_obs (ψ_bog x))).re
    let k_bog'' : ℝ → ℝ := fun x =>
      (inner ℂ (ψ'' x) (K_obs (ψ_bog x)) + 2 * inner ℂ (ψ' x) (K_obs (ψ' x)) +
        inner ℂ (ψ_bog x) (K_obs (ψ'' x))).re
    (ahsm.ε_IR = 4 * |δ| * M ∧
      ∀ t lam : ℝ,
        ‖ahsm.U t * ahsm.V lam * ahsm.U (-t) - ahsm.V (Real.exp (-2 * Real.pi * t) * lam)‖ ≤
          ahsm.ε_IR * (1 + |lam| * Real.exp (-2 * Real.pi * t))) ∧
    ((∀ x : ℝ, -ε_curv ≤ S_rel₀'' x + k_bog'' x) ∧
      ConvexOn ℝ Set.univ (fun x : ℝ => (S_rel₀ x + k_bog x) + (1 / 2 : ℝ) * ε_curv * x ^ 2)) := by
  dsimp only
  let ahsm := bogoliubovL2ApproxHSMI φ M hM hφ δ
  let δφ : ℝ → ℝ := fun x => δ * φ x
  have hδφ : ∀ x : ℝ, |δφ x| ≤ |δ| * M := fun x => by
    dsimp only [δφ]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hφ x) (abs_nonneg δ)
  let G : L2Real →L[ℂ] L2Real := diagRealOp δφ (|δ| * M) (by positivity) hδφ
  let U_bog : ℝ → (L2Real →L[ℂ] L2Real) := fun u => bogPhaseOp (fun x => u * δφ x)
  let ψ_bog : ℝ → L2Real := fun u => U_bog u ψ
  let ψ' : ℝ → L2Real := fun u => (Complex.I • (G * U_bog u)) ψ
  let ψ'' : ℝ → L2Real := fun u => (-(G * G * U_bog u)) ψ
  have hU_deriv : ∀ u : ℝ, HasDerivAt U_bog (Complex.I • (G * U_bog u)) u :=
    bogPhaseOp_hasDerivAt δφ (|δ| * M) (by positivity) hδφ
  have hD1 : ∀ x : ℝ, HasDerivAt ψ_bog (ψ' x) x := fun x =>
    ((ContinuousLinearMap.apply ℂ L2Real ψ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      x (hU_deriv x)
  have hD2 : ∀ x : ℝ, HasDerivAt ψ' (ψ'' x) x := by
    intro x
    have hOp1 : HasDerivAt (fun u : ℝ => Complex.I • (G * U_bog u))
        (Complex.I • (G * (Complex.I • (G * U_bog x)))) x := by
      simpa only [zero_mul, zero_add] using
        ((hasDerivAt_const x G).mul (hU_deriv x)).const_smul Complex.I
    have hOpEq : Complex.I • (G * (Complex.I • (G * U_bog x))) = -(G * G * U_bog x) := by
      ext f
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.mul_apply, map_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
    rw [hOpEq] at hOp1
    exact ((ContinuousLinearMap.apply ℂ L2Real ψ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      x hOp1
  have hG_norm : ‖G‖ ≤ |δ| * M := diagRealOp_opNorm_le δφ (|δ| * M) (by positivity) hδφ
  have hB0 : ∀ x : ℝ, ‖ψ_bog x‖ ≤ ‖ψ‖ := fun x => by
    calc
      ‖U_bog x ψ‖ ≤ ‖U_bog x‖ * ‖ψ‖ := (U_bog x).le_opNorm ψ
      _ ≤ 1 * ‖ψ‖ := mul_le_mul_of_nonneg_right (bogPhaseOp_opNorm_le _) (norm_nonneg ψ)
      _ = ‖ψ‖ := one_mul _
  have hB1 : ∀ x : ℝ, ‖ψ' x‖ ≤ (|δ| * M) * ‖ψ‖ := fun x => by
    have hOp : ‖Complex.I • (G * U_bog x)‖ ≤ |δ| * M := by
      rw [norm_smul, Complex.norm_I, one_mul]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        simpa [mul_one] using mul_le_mul hG_norm (bogPhaseOp_opNorm_le _)
          (norm_nonneg _) (by positivity))
    exact ((Complex.I • (G * U_bog x)).le_opNorm ψ).trans
      (mul_le_mul_of_nonneg_right hOp (norm_nonneg ψ))
  have hB2 : ∀ x : ℝ, ‖ψ'' x‖ ≤ (|δ| * M) ^ 2 * ‖ψ‖ := fun x => by
    have hOp : ‖-(G * G * U_bog x)‖ ≤ (|δ| * M) ^ 2 := by
      rw [norm_neg]
      have hGG : ‖G * G‖ ≤ (|δ| * M) ^ 2 := (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        have hM2 := mul_le_mul hG_norm hG_norm (norm_nonneg G) (by positivity)
        simpa [sq] using hM2)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        simpa [mul_one] using mul_le_mul hGG (bogPhaseOp_opNorm_le _)
          (norm_nonneg _) (by positivity))
    exact ((-(G * G * U_bog x)).le_opNorm ψ).trans
      (mul_le_mul_of_nonneg_right hOp (norm_nonneg ψ))
  have hRes := bogoliubov_derives_approx_qnec_lower_bound S_rel₀ S_rel₀' S_rel₀''
    hS₀1 hS₀2 hS₀_qnec ψ_bog ψ' ψ'' K_obs ψ (|δ| * M) ((|δ| * M) ^ 2)
    (by positivity) (by positivity) hD1 hD2 hB0 hB1 hB2
  have hEpsEq : 2 * ((|δ| * M) ^ 2 + (|δ| * M) ^ 2) * ‖K_obs‖ * ‖ψ‖ ^ 2 =
      4 * (|δ| * M) ^ 2 * ‖K_obs‖ * ‖ψ‖ ^ 2 := by ring
  rw [hEpsEq] at hRes
  exact ⟨⟨rfl, ahsm.approx_affine_comm⟩, ⟨hRes.2.2.1, hRes.2.2.2⟩⟩

end BogoliubovRelEntSecondDeriv

end ApproxHSMIAndEffectiveQNEC
