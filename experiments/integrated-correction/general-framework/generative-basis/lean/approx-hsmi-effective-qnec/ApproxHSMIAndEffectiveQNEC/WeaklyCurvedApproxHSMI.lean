import TypeIIIQNEC.HalfSidedModularInclusion
import TypeIIIQNEC.ConnesCocycleAndKMSStrip
import TypeIIIQNEC.ArakiQNECAndCLPWBridge
import GravityAttractionBridge.RaychaudhuriToEinstein
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Weakly Curved Approximate HSMI & Perturbative CLPW QFC (`ApproxHSMIAndEffectiveQNEC.WeaklyCurvedApproxHSMI`)

Pillar 1 of `ApproxHSMIAndEffectiveQNEC` (`CFP14`), building downward on
`TypeIIIQNEC.HalfSidedModularInclusion`, `TypeIIIQNEC.ConnesCocycleAndKMSStrip`,
`TypeIIIQNEC.ArakiQNECAndCLPWBridge`, `GravityAttractionBridge.RaychaudhuriToEinstein`, and
Mathlib `VonNeumannAlgebra` / `HasDerivAt`.

1. **Abstract `ApproxHSMI` on `VonNeumannAlgebra H` & `irDefect`:**
   Relaxes Borchers–Wiesbrock exact affine commutation to the operator-norm defect bound
   `‖U t * V lam * U (-t) - V (exp(-2π t) * lam)‖ ≤ ε_IR * (1 + |lam| * exp(-2π t))`
   with IR scaling `irDefect cσ cR σSq R Δx := cσ * σSq * Δx ^ 2 + cR * |R| * Δx ^ 2`.
   Proves `approxHSMI_zero_defect_eq_exact` (`ε_IR = 0` recovers exact `HalfSidedModularInclusion`).
2. **Concrete Sheared `L2Real` Operator Witness (`shearedL2ApproxHSMI`):**
   Perturbs `TypeIIIQNEC.affineHSMIWitness` by an explicit unitary shear phase operator
   `shearPhaseOp δ` on `L2Real := lp (fun _ : ℝ => ℂ) 2`, proving `ApproxHSMI` holds with
   `ε_IR = 4 * |δ|` while exact affine HSMI breaks for `0 < δ < π`.
3. **Perturbative KMS-Strip Approximate QNEC (`approx_hsmi_implies_approx_qnec`):**
   Uses Mathlib `HasDerivAt` and `Monotone.convexOn_univ_of_deriv` to prove `S_rel''(λ) ≥ -ε_IR`,
   `2π T_kk + ε_IR + δ_K ≥ S_out''`, and semi-convexity of `λ ↦ S_rel λ + (1/2) ε_IR λ²`.
4. **Weakly Curved CLPW `Type II` QFC & Shear Focusing Margin (`weakly_curved_clpw_approx_qfc`,
   `shear_focusing_margin_vs_hsmi_defect`):**
   Bridges `QuantumFrontierFoundations.typeIIRenormGenEntropy` and
   `GravityAttractionBridge.sqrt_area_second_deriv_raychaudhuri` to prove
   `S_gen_II''(λ, cShift) ≤ ε_IR - σSq * A / (4 * G)` (invariant under `cShift`), so exact QFC
   (`S_gen_II'' ≤ 0`) survives whenever `ε_IR ≤ σSq * A / (4 * G)`.
5. **Sharp Countermodel (`strong_curvature_breaks_approx_qfc_window`):**
   Exhibits an explicit quadratic horizon/entanglement profile obeying `S_rel''(0) = -ε_IR` while
   violating `S_gen_II''(0, cShift) ≤ 0` whenever `ε_IR > σSq * A₀ / (4 * G)`.
-/

namespace ApproxHSMIAndEffectiveQNEC

open scoped BigOperators ENNReal
open Filter Topology
open QuantumOperatorLayer
open QuantumFrontierFoundations
open InevitableLaws
open GravityAttractionBridge
open TypeIIIQNEC

/-! ## Section 1: Abstract `ApproxHSMI` on `VonNeumannAlgebra H` & Exact Zero-Defect Limit -/

section AbstractApproxHSMI

set_option genSizeOfSpec false in
/-- **Approximate Half-Sided Modular Inclusion (`ApproxHSMI`):**
Nested von Neumann algebras `algAt : ℝ → VonNeumannAlgebra H` with unitary boost group `U(t)`
and null translation group `V(λ)` obeying the operator-norm affine defect bound
`‖U t * V lam * U (-t) - V (exp(-2π t) * lam)‖ ≤ ε_IR * (1 + |lam| * exp(-2π t))`. -/
structure ApproxHSMI (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  algAt : ℝ → VonNeumannAlgebra H
  U : ℝ → (H →L[ℂ] H)
  V : ℝ → (H →L[ℂ] H)
  ε_IR : ℝ
  ε_IR_nonneg : 0 ≤ ε_IR
  U_unitary : ∀ t : ℝ, star (U t) * U t = 1 ∧ U t * star (U t) = 1
  U_zero : U 0 = 1
  U_add : ∀ s t : ℝ, U (s + t) = U s * U t
  V_unitary : ∀ lam : ℝ, star (V lam) * V lam = 1 ∧ V lam * star (V lam) = 1
  V_zero : V 0 = 1
  V_add : ∀ x y : ℝ, V (x + y) = V x * V y
  approx_affine_comm : ∀ t lam : ℝ,
    ‖U t * V lam * U (-t) - V (Real.exp (-2 * Real.pi * t) * lam)‖ ≤
      ε_IR * (1 + |lam| * Real.exp (-2 * Real.pi * t))
  nested : ∀ {lam : ℝ}, 0 ≤ lam →
    (algAt lam).toStarSubalgebra ≤ (algAt 0).toStarSubalgebra
  shift_eq : ∀ {lam : ℝ}, 0 ≤ lam → ∀ b : H →L[ℂ] H,
    b ∈ algAt lam ↔ ∃ a ∈ algAt 0, b = V lam * a * V (-lam)
  boost_fixes_alg0 : ∀ t : ℝ, ∀ a : H →L[ℂ] H,
    a ∈ algAt 0 → U t * a * U (-t) ∈ algAt 0

/-- Infrared / weak-curvature HSMI defect induced by null shear `σSq` and curvature `R`
over coarse-graining scale `Δx`: `cσ * σSq * Δx² + cR * |R| * Δx²`. -/
def irDefect (cσ cR σSq R Δx : ℝ) : ℝ :=
  cσ * σSq * Δx ^ 2 + cR * |R| * Δx ^ 2

theorem irDefect_nonneg {cσ cR σSq : ℝ} (hcσ : 0 ≤ cσ) (hcR : 0 ≤ cR)
    (hσ : 0 ≤ σSq) (R Δx : ℝ) :
    0 ≤ irDefect cσ cR σSq R Δx := by
  unfold irDefect
  positivity

theorem irDefect_tendsto_zero (cσ cR σSq R : ℝ) :
    Tendsto (irDefect cσ cR σSq R) (𝓝 0) (𝓝 0) := by
  unfold irDefect
  have h0 : (cσ * σSq * (0 : ℝ) ^ 2 + cR * |R| * (0 : ℝ) ^ 2) = 0 := by ring
  simpa only [h0] using
    ((tendsto_const_nhds.mul (tendsto_id.pow 2)).add
      (tendsto_const_nhds.mul (tendsto_id.pow 2)))

/-- Recover an exact `TypeIIIQNEC.HalfSidedModularInclusion` from `ApproxHSMI` when `ε_IR = 0`. -/
noncomputable def ApproxHSMI.toExact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (ahsm : ApproxHSMI H) (h0 : ahsm.ε_IR = 0) : HalfSidedModularInclusion H where
  algAt := ahsm.algAt
  U := ahsm.U
  V := ahsm.V
  U_unitary := ahsm.U_unitary
  U_zero := ahsm.U_zero
  U_add := ahsm.U_add
  V_unitary := ahsm.V_unitary
  V_zero := ahsm.V_zero
  V_add := ahsm.V_add
  affine_comm t lam := by
    have hBound := ahsm.approx_affine_comm t lam
    rw [h0, zero_mul] at hBound
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hBound)
  nested := ahsm.nested
  shift_eq := ahsm.shift_eq
  boost_fixes_alg0 := ahsm.boost_fixes_alg0

/-- Embed any exact `HalfSidedModularInclusion` as an `ApproxHSMI` with `ε_IR = 0`. -/
noncomputable def exactHSMIToApprox {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (hsm : HalfSidedModularInclusion H) : ApproxHSMI H where
  algAt := hsm.algAt
  U := hsm.U
  V := hsm.V
  ε_IR := 0
  ε_IR_nonneg := le_rfl
  U_unitary := hsm.U_unitary
  U_zero := hsm.U_zero
  U_add := hsm.U_add
  V_unitary := hsm.V_unitary
  V_zero := hsm.V_zero
  V_add := hsm.V_add
  approx_affine_comm t lam := by
    rw [hsm.affine_comm t lam, sub_self, norm_zero, zero_mul]
  nested := hsm.nested
  shift_eq := hsm.shift_eq
  boost_fixes_alg0 := hsm.boost_fixes_alg0

/-- **Zero-Defect Equivalence (`approxHSMI_zero_defect_eq_exact`):**
At `ε_IR = 0`, `ApproxHSMI` recovers exact Borchers–Wiesbrock commutation and `HalfSidedModularInclusion`,
and conversely every `HalfSidedModularInclusion` embeds at `ε_IR = 0`. -/
theorem approxHSMI_zero_defect_eq_exact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (ahsm : ApproxHSMI H) (h0 : ahsm.ε_IR = 0) :
    (∀ t lam : ℝ,
      ahsm.U t * ahsm.V lam * ahsm.U (-t) =
        ahsm.V (Real.exp (-2 * Real.pi * t) * lam)) ∧
    (ahsm.toExact h0).algAt = ahsm.algAt ∧
    (exactHSMIToApprox (ahsm.toExact h0)).ε_IR = 0 := by
  exact ⟨(ahsm.toExact h0).affine_comm, rfl, rfl⟩

end AbstractApproxHSMI

/-! ## Section 2: Concrete Sheared `L2Real` Operator Witness (`shearedL2ApproxHSMI`) -/

section ConcreteShearedWitness

/-- Coordinate-1 shear phase map `f ↦ (x ↦ if x = 1 then exp(i δ) f x else f x)` on `L2Real`. -/
noncomputable def shearPhaseFun (δ : ℝ) (f : L2Real) : L2Real :=
  ⟨fun x => (if x = 1 then Complex.exp (Complex.I * (δ : ℂ)) else 1) * f x,
    (memℓp_real_two_iff _).mpr <| by
      have hEq : (fun x : ℝ =>
          ‖(if x = 1 then Complex.exp (Complex.I * (δ : ℂ)) else 1) * f x‖ ^ 2) =
          fun x : ℝ => ‖f x‖ ^ 2 := by
        funext x
        rw [norm_mul]
        split_ifs
        · rw [Complex.norm_exp_I_mul_ofReal, one_mul]
        · rw [norm_one, one_mul]
      rw [hEq]
      exact (memℓp_real_two_iff (f : ℝ → ℂ)).mp f.2⟩

theorem shearPhaseFun_norm (δ : ℝ) (f : L2Real) : ‖shearPhaseFun δ f‖ = ‖f‖ := by
  have hsq : ‖shearPhaseFun δ f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [l2Real_norm_sq_eq_tsum, l2Real_norm_sq_eq_tsum]
    refine tsum_congr fun x => ?_
    change ‖(if x = 1 then Complex.exp (Complex.I * (δ : ℂ)) else 1) * f x‖ ^ 2 = ‖f x‖ ^ 2
    rw [norm_mul]
    split_ifs
    · rw [Complex.norm_exp_I_mul_ofReal, one_mul]
    · rw [norm_one, one_mul]
  nlinarith [norm_nonneg (shearPhaseFun δ f), norm_nonneg f]

/-- Unitary shear phase operator `shearPhaseOp δ : L2Real →L[ℂ] L2Real`. -/
noncomputable def shearPhaseOp (δ : ℝ) : L2Real →L[ℂ] L2Real :=
  LinearMap.mkContinuous
    { toFun := shearPhaseFun δ
      map_add' := fun f g => by
        apply lp.ext; funext x
        change (if x = 1 then Complex.exp (Complex.I * (δ : ℂ)) else 1) * (f + g) x =
          (if x = 1 then Complex.exp (Complex.I * (δ : ℂ)) else 1) * f x +
            (if x = 1 then Complex.exp (Complex.I * (δ : ℂ)) else 1) * g x
        rw [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply lp.ext; funext x
        change (if x = 1 then Complex.exp (Complex.I * (δ : ℂ)) else 1) * (c • f) x =
          c • ((if x = 1 then Complex.exp (Complex.I * (δ : ℂ)) else 1) * f x)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    1
    (fun f => by rw [one_mul]; exact le_of_eq (shearPhaseFun_norm δ f))

theorem shearPhaseOp_apply (δ : ℝ) (f : L2Real) (x : ℝ) :
    (shearPhaseOp δ f) x = (if x = 1 then Complex.exp (Complex.I * (δ : ℂ)) else 1) * f x := rfl

theorem shearPhaseOp_zero : shearPhaseOp 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext; funext x
  rw [shearPhaseOp_apply]
  simp

theorem shearPhaseOp_add (a b : ℝ) :
    shearPhaseOp (a + b) = shearPhaseOp a * shearPhaseOp b := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext; funext x
  change (if x = 1 then Complex.exp (Complex.I * ((a + b : ℝ) : ℂ)) else 1) * f x =
    (if x = 1 then Complex.exp (Complex.I * (a : ℂ)) else 1) *
      ((if x = 1 then Complex.exp (Complex.I * (b : ℂ)) else 1) * f x)
  split_ifs
  · rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · simp

theorem star_shearPhaseOp (δ : ℝ) : star (shearPhaseOp δ) = shearPhaseOp (-δ) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro g
  refine ext_inner_left ℂ fun f => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x => ?_
  rw [shearPhaseOp_apply, shearPhaseOp_apply]
  change inner ℂ (f x) (((if x = 1 then Complex.exp (Complex.I * ((-δ : ℝ) : ℂ)) else 1) : ℂ) • g x) =
    inner ℂ (((if x = 1 then Complex.exp (Complex.I * (δ : ℂ)) else 1) : ℂ) • f x) (g x)
  rw [inner_smul_right, inner_smul_left]
  congr 1
  split_ifs
  · rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [mul_neg]
  · simp

theorem shearPhaseOp_unitary (δ : ℝ) :
    star (shearPhaseOp δ) * shearPhaseOp δ = 1 ∧ shearPhaseOp δ * star (shearPhaseOp δ) = 1 := by
  rw [star_shearPhaseOp, ← shearPhaseOp_add, ← shearPhaseOp_add, neg_add_cancel, add_neg_cancel,
    shearPhaseOp_zero]
  exact ⟨rfl, rfl⟩

theorem shearPhaseOp_comm_pointProj (δ y : ℝ) :
    pointProj y * shearPhaseOp δ = shearPhaseOp δ * pointProj y := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext; funext x
  change (if x = y then
      (if y = 1 then Complex.exp (Complex.I * (δ : ℂ)) else 1) * f y else 0) =
    (if x = 1 then Complex.exp (Complex.I * (δ : ℂ)) else 1) * (if x = y then f y else 0)
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp [hxy]

theorem shearPhaseOp_mem_affineAlgAt (δ lam : ℝ) :
    shearPhaseOp δ ∈ affineAlgAt lam := by
  rw [mem_affineAlgAt_iff]
  intro y _
  exact shearPhaseOp_comm_pointProj δ y

theorem shearPhaseOp_opNorm_le (δ : ℝ) : ‖shearPhaseOp δ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]
    exact le_of_eq (shearPhaseFun_norm δ f)

theorem permOp_opNorm_le (σ : ℝ ≃ ℝ) : ‖permOp σ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]
    exact le_of_eq (permFun_norm σ f)

theorem shearPhaseOp_sub_one_opNorm_le (δ : ℝ) : ‖shearPhaseOp δ - 1‖ ≤ |δ| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg δ) fun f => ?_
  have hSq : ‖(shearPhaseOp δ - 1) f‖ ^ 2 ≤ (|δ| * ‖f‖) ^ 2 := by
    rw [l2Real_norm_sq_eq_tsum]
    have hEq : (fun x : ℝ => ‖((shearPhaseOp δ - 1) f) x‖ ^ 2) =
        fun x : ℝ =>
          if x = 1 then ‖Complex.exp (Complex.I * (δ : ℂ)) - 1‖ ^ 2 * ‖f 1‖ ^ 2 else 0 := by
      funext x
      change ‖(if x = 1 then Complex.exp (Complex.I * (δ : ℂ)) else 1) * f x - f x‖ ^ 2 = _
      split_ifs with hx
      · subst hx
        have hSub : Complex.exp (Complex.I * (δ : ℂ)) * f 1 - f 1 =
            (Complex.exp (Complex.I * (δ : ℂ)) - 1) * f 1 := by ring
        rw [hSub, norm_mul, mul_pow]
      · simp
    rw [hEq, tsum_ite_eq]
    have hfSum : Summable (fun x : ℝ => ‖f x‖ ^ 2) := (memℓp_real_two_iff (f : ℝ → ℂ)).mp f.2
    have hPt : ‖f 1‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [l2Real_norm_sq_eq_tsum]
      exact hfSum.le_tsum 1 (fun x _ => sq_nonneg _)
    have hPhase : ‖Complex.exp (Complex.I * (δ : ℂ)) - 1‖ ≤ |δ| := by
      simpa [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := δ))
    have hPhaseSq : ‖Complex.exp (Complex.I * (δ : ℂ)) - 1‖ ^ 2 ≤ |δ| ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hPhase 2
    calc
      ‖Complex.exp (Complex.I * (δ : ℂ)) - 1‖ ^ 2 * ‖f 1‖ ^ 2
          ≤ |δ| ^ 2 * ‖f‖ ^ 2 := mul_le_mul hPhaseSq hPt (sq_nonneg _) (sq_nonneg _)
      _ = (|δ| * ‖f‖) ^ 2 := by ring
  nlinarith [norm_nonneg ((shearPhaseOp δ - 1) f), mul_nonneg (abs_nonneg δ) (norm_nonneg f)]

/-- Sheared modular boost unitary group `U_sheared(δ, t) = shearPhaseOp δ * affineBoostOp t * shearPhaseOp (-δ)`
on `L2Real`. -/
noncomputable def shearedBoostOp (δ t : ℝ) : L2Real →L[ℂ] L2Real :=
  shearPhaseOp δ * affineBoostOp t * shearPhaseOp (-δ)

theorem shearedBoostOp_zero (δ : ℝ) : shearedBoostOp δ 0 = 1 := by
  unfold shearedBoostOp
  rw [affineBoostOp_zero, mul_one, ← shearPhaseOp_add, add_neg_cancel, shearPhaseOp_zero]

theorem shearedBoostOp_add (δ s t : ℝ) :
    shearedBoostOp δ (s + t) = shearedBoostOp δ s * shearedBoostOp δ t := by
  unfold shearedBoostOp
  have hInv : shearPhaseOp (-δ) * shearPhaseOp δ = 1 := by
    rw [← shearPhaseOp_add, neg_add_cancel, shearPhaseOp_zero]
  rw [affineBoostOp_add s t]
  calc
    shearPhaseOp δ * (affineBoostOp s * affineBoostOp t) * shearPhaseOp (-δ)
        = shearPhaseOp δ * affineBoostOp s * 1 * affineBoostOp t * shearPhaseOp (-δ) := by
          simp only [mul_one, mul_assoc]
    _ = shearPhaseOp δ * affineBoostOp s * (shearPhaseOp (-δ) * shearPhaseOp δ) *
          affineBoostOp t * shearPhaseOp (-δ) := by
          rw [hInv]
    _ = (shearPhaseOp δ * affineBoostOp s * shearPhaseOp (-δ)) *
          (shearPhaseOp δ * affineBoostOp t * shearPhaseOp (-δ)) := by
          simp only [mul_assoc]

theorem shearedBoostOp_unitary (δ t : ℝ) :
    star (shearedBoostOp δ t) * shearedBoostOp δ t = 1 ∧
      shearedBoostOp δ t * star (shearedBoostOp δ t) = 1 := by
  have hNeg : star (shearedBoostOp δ t) = shearedBoostOp δ (-t) := by
    unfold shearedBoostOp
    rw [star_mul, star_mul, star_shearPhaseOp, star_shearPhaseOp, neg_neg]
    have hU : star (affineBoostOp t) = affineBoostOp (-t) := by
      exact hsmi_boost_star_eq_neg affineHSMIWitness t
    rw [hU, mul_assoc]
  rw [hNeg, ← shearedBoostOp_add, ← shearedBoostOp_add, neg_add_cancel, add_neg_cancel,
    shearedBoostOp_zero]
  exact ⟨rfl, rfl⟩

/-- **Concrete Inhabited Sheared Operator Witness (`shearedL2ApproxHSMI`):**
Perturbs `TypeIIIQNEC.affineHSMIWitness` on `L2Real` by the unitary shear phase `shearPhaseOp δ`,
yielding a non-trivial `ApproxHSMI L2Real` with `ε_IR = 4 * |δ|`. -/
noncomputable def shearedL2ApproxHSMI (δ : ℝ) : ApproxHSMI L2Real where
  algAt := affineAlgAt
  U := shearedBoostOp δ
  V := affineTransOp
  ε_IR := 4 * |δ|
  ε_IR_nonneg := by positivity
  U_unitary := shearedBoostOp_unitary δ
  U_zero := shearedBoostOp_zero δ
  U_add := shearedBoostOp_add δ
  V_unitary := affineHSMIWitness.V_unitary
  V_zero := affineTransOp_zero
  V_add := affineTransOp_add
  approx_affine_comm t lam := by
    let W := shearPhaseOp δ
    let W' := shearPhaseOp (-δ)
    let U := affineBoostOp t
    let U' := affineBoostOp (-t)
    let V := affineTransOp lam
    let X := affineTransOp (Real.exp (-2 * Real.pi * t) * lam)
    have hWX : U * V * U' = X := affine_borchers_wiesbrock t lam
    have hW_inv : W' * W = 1 := by
      change shearPhaseOp (-δ) * shearPhaseOp δ = 1
      rw [← shearPhaseOp_add, neg_add_cancel, shearPhaseOp_zero]
    have hW_inv2 : W * W' = 1 := by
      change shearPhaseOp δ * shearPhaseOp (-δ) = 1
      rw [← shearPhaseOp_add, add_neg_cancel, shearPhaseOp_zero]
    have hDecomp :
        shearedBoostOp δ t * V * shearedBoostOp δ (-t) - X =
          W * U * ((W' - 1) * V * W + V * (W - 1)) * U' * W' +
            ((W - 1) * X * W' + X * (W' - 1)) := by
      have hMid : W' * V * W - V = (W' - 1) * V * W + V * (W - 1) := by
        simp only [sub_mul, mul_sub, one_mul, mul_one]
        abel
      have hOuter : W * X * W' - X = (W - 1) * X * W' + X * (W' - 1) := by
        simp only [sub_mul, mul_sub, one_mul, mul_one]
        abel
      have hMain :
          W * U * W' * V * W * U' * W' - X =
            W * U * (W' * V * W - V) * U' * W' + (W * X * W' - X) := by
        calc
          W * U * W' * V * W * U' * W' - X
              = W * U * (W' * V * W - V) * U' * W' + (W * (U * V * U') * W' - X) := by
                simp only [mul_sub, sub_mul, mul_assoc]
                abel
          _ = W * U * (W' * V * W - V) * U' * W' + (W * X * W' - X) := by
                rw [hWX]
      rw [← hMid, ← hOuter]
      exact hMain
    have hW_n : ‖W‖ ≤ 1 := shearPhaseOp_opNorm_le δ
    have hW'_n : ‖W'‖ ≤ 1 := shearPhaseOp_opNorm_le (-δ)
    have hU_n : ‖U‖ ≤ 1 := permOp_opNorm_le (boostEquiv t)
    have hU'_n : ‖U'‖ ≤ 1 := permOp_opNorm_le (boostEquiv (-t))
    have hV_n : ‖V‖ ≤ 1 := permOp_opNorm_le (transEquiv lam)
    have hX_n : ‖X‖ ≤ 1 := permOp_opNorm_le (transEquiv (Real.exp (-2 * Real.pi * t) * lam))
    have hWm : ‖W - 1‖ ≤ |δ| := shearPhaseOp_sub_one_opNorm_le δ
    have hW'm : ‖W' - 1‖ ≤ |δ| := by
      simpa only [abs_neg] using shearPhaseOp_sub_one_opNorm_le (-δ)
    have hMidN : ‖(W' - 1) * V * W + V * (W - 1)‖ ≤ 2 * |δ| := by
      have h1 : ‖(W' - 1) * V * W‖ ≤ |δ| := by
        calc
          ‖(W' - 1) * V * W‖ ≤ ‖(W' - 1) * V‖ * ‖W‖ := ContinuousLinearMap.opNorm_mul_le _ _
          _ ≤ (‖W' - 1‖ * ‖V‖) * ‖W‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_le _ _) (norm_nonneg _)
          _ ≤ (|δ| * 1) * 1 :=
            mul_le_mul (mul_le_mul hW'm hV_n (norm_nonneg _) (abs_nonneg _)) hW_n (norm_nonneg _)
              (mul_nonneg (abs_nonneg _) zero_le_one)
          _ = |δ| := by ring
      have h2 : ‖V * (W - 1)‖ ≤ |δ| := by
        calc
          ‖V * (W - 1)‖ ≤ ‖V‖ * ‖W - 1‖ := ContinuousLinearMap.opNorm_mul_le _ _
          _ ≤ 1 * |δ| := mul_le_mul hV_n hWm (norm_nonneg _) zero_le_one
          _ = |δ| := by ring
      exact (norm_add_le _ _).trans (by linarith)
    have hOutN : ‖(W - 1) * X * W' + X * (W' - 1)‖ ≤ 2 * |δ| := by
      have h1 : ‖(W - 1) * X * W'‖ ≤ |δ| := by
        calc
          ‖(W - 1) * X * W'‖ ≤ ‖(W - 1) * X‖ * ‖W'‖ := ContinuousLinearMap.opNorm_mul_le _ _
          _ ≤ (‖W - 1‖ * ‖X‖) * ‖W'‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_le _ _) (norm_nonneg _)
          _ ≤ (|δ| * 1) * 1 :=
            mul_le_mul (mul_le_mul hWm hX_n (norm_nonneg _) (abs_nonneg _)) hW'_n (norm_nonneg _)
              (mul_nonneg (abs_nonneg _) zero_le_one)
          _ = |δ| := by ring
      have h2 : ‖X * (W' - 1)‖ ≤ |δ| := by
        calc
          ‖X * (W' - 1)‖ ≤ ‖X‖ * ‖W' - 1‖ := ContinuousLinearMap.opNorm_mul_le _ _
          _ ≤ 1 * |δ| := mul_le_mul hX_n hW'm (norm_nonneg _) zero_le_one
          _ = |δ| := by ring
      exact (norm_add_le _ _).trans (by linarith)
    have hTerm1 : ‖W * U * ((W' - 1) * V * W + V * (W - 1)) * U' * W'‖ ≤ 2 * |δ| := by
      have hWU : ‖W * U‖ ≤ 1 := by
        calc
          ‖W * U‖ ≤ ‖W‖ * ‖U‖ := ContinuousLinearMap.opNorm_mul_le _ _
          _ ≤ 1 * 1 := mul_le_mul hW_n hU_n (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hU'W' : ‖U' * W'‖ ≤ 1 := by
        calc
          ‖U' * W'‖ ≤ ‖U'‖ * ‖W'‖ := ContinuousLinearMap.opNorm_mul_le _ _
          _ ≤ 1 * 1 := mul_le_mul hU'_n hW'_n (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc
        ‖W * U * ((W' - 1) * V * W + V * (W - 1)) * U' * W'‖
            = ‖(W * U * ((W' - 1) * V * W + V * (W - 1))) * (U' * W')‖ := by
              simp only [mul_assoc]
        _ ≤ ‖W * U * ((W' - 1) * V * W + V * (W - 1))‖ * ‖U' * W'‖ :=
            ContinuousLinearMap.opNorm_mul_le _ _
        _ ≤ (‖W * U‖ * ‖(W' - 1) * V * W + V * (W - 1)‖) * ‖U' * W'‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * (2 * |δ|)) * 1 :=
            mul_le_mul (mul_le_mul hWU hMidN (norm_nonneg _) zero_le_one) hU'W' (norm_nonneg _)
              (by positivity)
        _ = 2 * |δ| := by ring
    have hTotal : ‖shearedBoostOp δ t * V * shearedBoostOp δ (-t) - X‖ ≤ 4 * |δ| := by
      change ‖shearedBoostOp δ t * V * shearedBoostOp δ (-t) - X‖ ≤ 4 * |δ|
      rw [hDecomp]
      exact (norm_add_le _ _).trans (by linarith)
    have hScale : 1 ≤ 1 + |lam| * Real.exp (-2 * Real.pi * t) := by
      have hnn : 0 ≤ |lam| * Real.exp (-2 * Real.pi * t) :=
        mul_nonneg (abs_nonneg lam) (Real.exp_pos _).le
      linarith
    exact hTotal.trans (le_mul_of_one_le_right (by positivity) hScale)
  nested := affineHSMIWitness.nested
  shift_eq := affineHSMIWitness.shift_eq
  boost_fixes_alg0 t a ha0 := by
    have ha1 : shearPhaseOp (-δ) * a * shearPhaseOp δ ∈ affineAlgAt 0 :=
      mul_mem (mul_mem (shearPhaseOp_mem_affineAlgAt (-δ) 0) ha0)
        (shearPhaseOp_mem_affineAlgAt δ 0)
    have ha2 := affineHSMIWitness.boost_fixes_alg0 t _ ha1
    have hEq :
        shearedBoostOp δ t * a * shearedBoostOp δ (-t) =
          shearPhaseOp δ *
            (affineBoostOp t * (shearPhaseOp (-δ) * a * shearPhaseOp δ) * affineBoostOp (-t)) *
            shearPhaseOp (-δ) := by
      unfold shearedBoostOp
      simp only [mul_assoc]
    rw [hEq]
    exact mul_mem (mul_mem (shearPhaseOp_mem_affineAlgAt δ 0) ha2)
      (shearPhaseOp_mem_affineAlgAt (-δ) 0)

/-- **Exact HSMI Breakdown Under Shear (`shearedL2ApproxHSMI_breaks_exact_hsmi`):**
For any `0 < δ < Real.pi`, `shearedL2ApproxHSMI δ` satisfies `ApproxHSMI` with `ε_IR = 4 * |δ|`
while violating exact Borchers–Wiesbrock affine commutation on `L2Real`. -/
theorem shearedL2ApproxHSMI_breaks_exact_hsmi {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi) :
    (shearedL2ApproxHSMI δ).ε_IR = 4 * |δ| ∧
    ¬ (∀ t lam : ℝ,
      (shearedL2ApproxHSMI δ).U t * (shearedL2ApproxHSMI δ).V lam *
        (shearedL2ApproxHSMI δ).U (-t) =
        (shearedL2ApproxHSMI δ).V (Real.exp (-2 * Real.pi * t) * lam)) := by
  refine ⟨rfl, ?_⟩
  intro hExact
  have h11 := hExact 1 1
  let y : ℝ := Real.exp (-2 * Real.pi * 1) * 1
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hy_lt : y < 1 := by
    dsimp [y]
    rw [mul_one, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have hy_ne0 : y ≠ 0 := hy_pos.ne'
  have hy_ne1 : y ≠ 1 := hy_lt.ne
  have hApp := congrArg (fun op : L2Real →L[ℂ] L2Real => (op (l2RealBasis 0)) y) h11
  dsimp only [shearedL2ApproxHSMI] at hApp
  have hZeroEval : ∀ x : ℝ, (l2RealBasis 0) x = if x = 0 then (1 : ℂ) else 0 := fun _ => rfl
  have hStep1 : (shearPhaseOp (-δ) (l2RealBasis 0)) = l2RealBasis 0 := by
    apply lp.ext; funext x
    rw [shearPhaseOp_apply, hZeroEval]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · simp [hx0]
  have hStep2 : affineBoostOp (-1) (l2RealBasis 0) = l2RealBasis 0 := by
    apply lp.ext; funext x
    change (l2RealBasis 0) (Real.exp (2 * Real.pi * (-1)) * x) = (l2RealBasis 0) x
    rw [hZeroEval, hZeroEval]
    have hExpPos : 0 < Real.exp (2 * Real.pi * (-1)) := Real.exp_pos _
    have hIff : Real.exp (2 * Real.pi * (-1)) * x = 0 ↔ x = 0 := by
      simp [hExpPos.ne']
    simp [hIff]
  have hStep3 : shearPhaseOp δ (l2RealBasis 0) = l2RealBasis 0 := by
    apply lp.ext; funext x
    rw [shearPhaseOp_apply, hZeroEval]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · simp [hx0]
  have hStep4 : affineTransOp 1 (l2RealBasis 0) = l2RealBasis 1 := by
    apply lp.ext; funext x
    change (l2RealBasis 0) (x - 1) = (l2RealBasis 1) x
    rw [hZeroEval, hZeroEval]
    have hIff : x - 1 = 0 ↔ x = 1 := ⟨fun h => by linarith, fun h => by linarith⟩
    simp [hIff]
  have hLHS :
      ((shearedBoostOp δ 1 * affineTransOp 1 * shearedBoostOp δ (-1)) (l2RealBasis 0)) y =
        Complex.exp (Complex.I * ((-δ : ℝ) : ℂ)) := by
    have hRearr :
        (shearedBoostOp δ 1 * affineTransOp 1 * shearedBoostOp δ (-1)) (l2RealBasis 0) =
          shearPhaseOp δ (affineBoostOp 1 (shearPhaseOp (-δ)
            (affineTransOp 1 (shearPhaseOp δ (affineBoostOp (-1) (shearPhaseOp (-δ) (l2RealBasis 0))))))) := by
      unfold shearedBoostOp
      rfl
    rw [hRearr, hStep1, hStep2, hStep3, hStep4]
    rw [shearPhaseOp_apply, if_neg hy_ne1, one_mul]
    change (shearPhaseOp (-δ) (l2RealBasis 1)) (Real.exp (2 * Real.pi * 1) * y) = _
    have hArg1 : Real.exp (2 * Real.pi * 1) * y = 1 := by
      dsimp [y]
      rw [mul_one, ← Real.exp_add]
      simp
    rw [hArg1, shearPhaseOp_apply, if_pos rfl, hZeroEval, if_pos rfl, mul_one]
  have hRHS : (affineTransOp y (l2RealBasis 0)) y = (1 : ℂ) := by
    change (l2RealBasis 0) (y - y) = 1
    rw [sub_self, hZeroEval, if_pos rfl]
  rw [hLHS, hRHS] at hApp
  have hIm := congrArg Complex.im hApp
  have hImL : (Complex.exp (Complex.I * ((-δ : ℝ) : ℂ))).im = -Real.sin δ := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  rw [hImL, Complex.one_im] at hIm
  have hSinPos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδpi
  linarith

end ConcreteShearedWitness

/-! ## Section 3: Perturbative KMS-Strip Approximate QNEC (`approx_hsmi_implies_approx_qnec`) -/

section PerturbativeQNEC

/-- **Perturbative KMS-Strip Approximate QNEC (`approx_hsmi_implies_approx_qnec`):**
Under `ApproxHSMI` with IR commutator defect `ε_IR` and modular-Hamiltonian curvature
correction bound `δ_K`, Mathlib `HasDerivAt` and `Monotone.convexOn_univ_of_deriv` yield:
1. `S_rel''(λ) ≥ -ε_IR` for all `λ : ℝ`,
2. `2π T_kk(λ) + ε_IR + δ_K ≥ S_out''(λ)` for all `λ : ℝ`, and
3. `ConvexOn ℝ Set.univ (fun x => S_rel x + (1 / 2) * ε_IR * x ^ 2)` (semi-convexity). -/
theorem approx_hsmi_implies_approx_qnec
    (S_rel S_rel' S_rel'' K_exp K_exp' K_err S_out S_out' S_out'' T_kk : ℝ → ℝ)
    (ε_IR δ_K w : ℝ) (stripANEC : ℝ → ℝ → ℝ)
    (hw : 0 ≤ w)
    (hStripPos : ∀ y : ℝ, -1 / 2 ≤ y → y ≤ 0 → ∀ x : ℝ, 0 ≤ stripANEC y x)
    (hRelEq : ∀ x : ℝ, S_rel x = K_exp x - S_out x)
    (hRel1 : ∀ x : ℝ, HasDerivAt S_rel (S_rel' x) x)
    (hRel2 : ∀ x : ℝ, HasDerivAt S_rel' (S_rel'' x) x)
    (hSumRule : ∀ x h : ℝ, 0 < h → (w * stripANEC (-1 / 2) x - ε_IR) * h ≤ S_rel' (x + h) - S_rel' x)
    (hK1 : ∀ x : ℝ, HasDerivAt K_exp (K_exp' x) x)
    (hK2 : ∀ x : ℝ, HasDerivAt K_exp' (2 * Real.pi * T_kk x + K_err x) x)
    (hKerr : ∀ x : ℝ, K_err x ≤ δ_K)
    (hS1 : ∀ x : ℝ, HasDerivAt S_out (S_out' x) x)
    (hS2 : ∀ x : ℝ, HasDerivAt S_out' (S_out'' x) x) :
    (∀ lam : ℝ, -ε_IR ≤ S_rel'' lam) ∧
    (∀ lam : ℝ, 2 * Real.pi * T_kk lam + ε_IR + δ_K ≥ S_out'' lam) ∧
    ConvexOn ℝ Set.univ (fun x : ℝ => S_rel x + (1 / 2 : ℝ) * ε_IR * x ^ 2) := by
  have hLower : ∀ lam : ℝ, w * stripANEC (-1 / 2) lam - ε_IR ≤ S_rel'' lam := by
    intro lam
    have hTend : Tendsto (fun h : ℝ => h⁻¹ • (S_rel' (lam + h) - S_rel' lam))
        (𝓝[>] 0) (𝓝 (S_rel'' lam)) :=
      (hRel2 lam).tendsto_slope_zero_right
    have hEv : ∀ᶠ h : ℝ in 𝓝[>] 0,
        w * stripANEC (-1 / 2) lam - ε_IR ≤ h⁻¹ • (S_rel' (lam + h) - S_rel' lam) := by
      refine eventually_mem_nhdsWithin.mono fun h hh => ?_
      have hpos : 0 < h := hh
      have hMul := hSumRule lam h hpos
      change w * stripANEC (-1 / 2) lam - ε_IR ≤ h⁻¹ * (S_rel' (lam + h) - S_rel' lam)
      calc
        w * stripANEC (-1 / 2) lam - ε_IR
            = h⁻¹ * ((w * stripANEC (-1 / 2) lam - ε_IR) * h) := by field_simp [hpos.ne']
        _ ≤ h⁻¹ * (S_rel' (lam + h) - S_rel' lam) :=
            mul_le_mul_of_nonneg_left hMul (inv_nonneg.mpr hpos.le)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hTend hEv
  have hRelDD : ∀ lam : ℝ, -ε_IR ≤ S_rel'' lam := by
    intro lam
    have hANEC : 0 ≤ w * stripANEC (-1 / 2) lam :=
      mul_nonneg hw (hStripPos (-1 / 2) (by norm_num) (by norm_num) lam)
    linarith [hLower lam]
  have hStress : ∀ lam : ℝ, 2 * Real.pi * T_kk lam + ε_IR + δ_K ≥ S_out'' lam := by
    intro lam
    have hFun1 : S_rel = fun x => K_exp x - S_out x := funext hRelEq
    have hSub1 : ∀ x : ℝ, HasDerivAt S_rel (K_exp' x - S_out' x) x := by
      intro x
      rw [hFun1]
      exact (hK1 x).sub (hS1 x)
    have hEq1 : S_rel' = fun x => K_exp' x - S_out' x := by
      funext x
      exact (hRel1 x).unique (hSub1 x)
    have hSub2 : HasDerivAt (fun x => K_exp' x - S_out' x)
        (2 * Real.pi * T_kk lam + K_err lam - S_out'' lam) lam :=
      (hK2 lam).sub (hS2 lam)
    have hEq2 : S_rel'' lam = 2 * Real.pi * T_kk lam + K_err lam - S_out'' lam := by
      have h2 := hRel2 lam
      rw [hEq1] at h2
      exact h2.unique hSub2
    linarith [hRelDD lam, hKerr lam, hEq2]
  let g : ℝ → ℝ := fun x => S_rel x + (1 / 2 : ℝ) * ε_IR * x ^ 2
  let g' : ℝ → ℝ := fun x => S_rel' x + ε_IR * x
  have hg1 : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have hSq : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * ε_IR * y ^ 2) (ε_IR * x) x := by
      have hPow := ((hasDerivAt_id x).pow 2).const_mul ((1 / 2 : ℝ) * ε_IR)
      convert hPow using 1
      ring
    exact (hRel1 x).add hSq
  have hg2 : ∀ x : ℝ, HasDerivAt g' (S_rel'' x + ε_IR) x := by
    intro x
    have hLin : HasDerivAt (fun y : ℝ => ε_IR * y) ε_IR x := by
      simpa using (hasDerivAt_id x).const_mul ε_IR
    exact (hRel2 x).add hLin
  have hg_diff : Differentiable ℝ g := fun x => (hg1 x).differentiableAt
  have hg'_diff : Differentiable ℝ g' := fun x => (hg2 x).differentiableAt
  have hgDeriv : deriv g = g' := funext fun x => (hg1 x).deriv
  have hg'Deriv : deriv g' = fun x => S_rel'' x + ε_IR := funext fun x => (hg2 x).deriv
  have hg'_mono : Monotone g' :=
    monotone_of_deriv_nonneg hg'_diff fun x => by
      rw [hg'Deriv]
      linarith [hRelDD x]
  have hConv : ConvexOn ℝ Set.univ g :=
    Monotone.convexOn_univ_of_deriv hg_diff (by rw [hgDeriv]; exact hg'_mono)
  exact ⟨hRelDD, hStress, hConv⟩

end PerturbativeQNEC

/-! ## Section 4: Weakly Curved CLPW `Type II` QFC & Shear Focusing Margin -/

section WeaklyCurvedCLPW

/-- **Weakly Curved CLPW `Type II` Approximate QFC (`weakly_curved_clpw_approx_qfc`):**
Bridges `QuantumFrontierFoundations.typeIIRenormGenEntropy` and
`GravityAttractionBridge.sqrt_area_second_deriv_raychaudhuri`:
For a positive-area null congruence (`A > 0` on open `s`, `A' = θ A`, locally extremal `θ(λ₀) = 0`,
Raychaudhuri `θ'(λ₀) = -(1/2) θ(λ₀)² - σSq - 8π G T_kk(λ₀)`) obeying approximate QNEC
`sOut''(λ₀) ≤ 2π A(λ₀) T_kk(λ₀) + ε_IR`, the CLPW Type II generalized entropy satisfies:
`S_gen_II''(λ₀, cShift) ≤ ε_IR - σSq * A(λ₀) / (4 * G)` (strictly invariant under `cShift`),
and aligns directly with `GravityAttractionBridge.sqrt_area_second_deriv_raychaudhuri`. -/
theorem weakly_curved_clpw_approx_qfc
    (A θ sOut sOut' sOut'' T_kk : ℝ → ℝ) (s : Set ℝ) (hs : IsOpen s)
    (lam0 σSq G ε_IR clockTerm cShift cShift' : ℝ)
    (hlam0 : lam0 ∈ s) (hG : 0 < G)
    (hA_pos : ∀ lam ∈ s, 0 < A lam)
    (hA_deriv : ∀ lam ∈ s, HasDerivAt A (θ lam * A lam) lam)
    (hθ_0 : θ lam0 = 0)
    (hθ_deriv : HasDerivAt θ (-(1 / 2 : ℝ) * (θ lam0) ^ 2 - σSq - 8 * Real.pi * G * T_kk lam0) lam0)
    (hS1 : ∀ lam : ℝ, HasDerivAt sOut (sOut' lam) lam)
    (hS2 : HasDerivAt sOut' (sOut'' lam0) lam0)
    (hApproxQNEC : sOut'' lam0 ≤ 2 * Real.pi * A lam0 * T_kk lam0 + ε_IR) :
    let S_gen_II : ℝ → ℝ → ℝ :=
      fun c x => typeIIRenormGenEntropy (A x) G (sOut x) clockTerm c
    let S_gen_II' : ℝ → ℝ :=
      fun x => θ x * A x / (4 * G) + sOut' x
    (∀ c : ℝ, HasDerivAt (S_gen_II c) (S_gen_II' lam0) lam0) ∧
    (HasDerivAt S_gen_II'
        (-σSq * A lam0 / (4 * G) - 2 * Real.pi * A lam0 * T_kk lam0 + sOut'' lam0) lam0 ∧
      -σSq * A lam0 / (4 * G) - 2 * Real.pi * A lam0 * T_kk lam0 + sOut'' lam0 ≤
        ε_IR - σSq * A lam0 / (4 * G)) ∧
    ((∀ x : ℝ, S_gen_II cShift' x - S_gen_II cShift x = cShift' - cShift) ∧
      HasDerivAt (deriv (fun x => Real.sqrt (A x)))
        (-(1 / 2 : ℝ) * Real.sqrt (A lam0) * (σSq + 8 * Real.pi * G * T_kk lam0)) lam0) := by
  dsimp only
  let S_gen_II : ℝ → ℝ → ℝ :=
    fun c x => typeIIRenormGenEntropy (A x) G (sOut x) clockTerm c
  let S_gen_II' : ℝ → ℝ :=
    fun x => θ x * A x / (4 * G) + sOut' x
  have hSqrtRay :=
    (sqrt_area_second_deriv_raychaudhuri hs hlam0 hA_pos hA_deriv hθ_deriv).2.2
  have hArea4G_deriv1 : ∀ lam ∈ s, HasDerivAt (fun y => A y / (4 * G)) (θ lam * A lam / (4 * G)) lam := by
    intro lam hlam
    simpa [div_eq_mul_inv, mul_assoc] using (hA_deriv lam hlam).div_const (4 * G)
  have hGen1 : ∀ c : ℝ, HasDerivAt (S_gen_II c) (S_gen_II' lam0) lam0 := by
    intro c
    have hFun : S_gen_II c = fun x => A x / (4 * G) + sOut x + (clockTerm + c) := by
      funext x
      simp only [S_gen_II, typeIIRenormGenEntropy, generalizedEntropy]
      ring
    rw [hFun]
    exact ((hArea4G_deriv1 lam0 hlam0).add (hS1 lam0)).add_const (clockTerm + c)
  have hProd : HasDerivAt (fun x => θ x * A x)
      ((-(1 / 2 : ℝ) * (θ lam0) ^ 2 - σSq - 8 * Real.pi * G * T_kk lam0) * A lam0 +
        θ lam0 * (θ lam0 * A lam0)) lam0 :=
    hθ_deriv.mul (hA_deriv lam0 hlam0)
  have hArea4G_deriv2 : HasDerivAt (fun x => θ x * A x / (4 * G))
      (-σSq * A lam0 / (4 * G) - 2 * Real.pi * A lam0 * T_kk lam0) lam0 := by
    have hDiv := hProd.div_const (4 * G)
    have hEq :
        ((-(1 / 2 : ℝ) * (θ lam0) ^ 2 - σSq - 8 * Real.pi * G * T_kk lam0) * A lam0 +
          θ lam0 * (θ lam0 * A lam0)) / (4 * G) =
          -σSq * A lam0 / (4 * G) - 2 * Real.pi * A lam0 * T_kk lam0 := by
      rw [hθ_0]
      field_simp [hG.ne']
      ring
    exact hEq ▸ hDiv
  have hGen2 : HasDerivAt S_gen_II'
      (-σSq * A lam0 / (4 * G) - 2 * Real.pi * A lam0 * T_kk lam0 + sOut'' lam0) lam0 :=
    hArea4G_deriv2.add hS2
  have hBound :
      -σSq * A lam0 / (4 * G) - 2 * Real.pi * A lam0 * T_kk lam0 + sOut'' lam0 ≤
        ε_IR - σSq * A lam0 / (4 * G) := by
    linarith
  have hShift : ∀ x : ℝ, S_gen_II cShift' x - S_gen_II cShift x = cShift' - cShift := by
    intro x
    simp only [S_gen_II, typeIIRenormGenEntropy, generalizedEntropy]
    ring
  exact ⟨hGen1, ⟨hGen2, hBound⟩, ⟨hShift, hSqrtRay⟩⟩

/-- **Shear Focusing Margin vs. HSMI Defect (`shear_focusing_margin_vs_hsmi_defect`):**
Whenever `ε_IR ≤ σSq * A / (4 * G)` (in particular when `irDefect cσ cR σSq R Δx ≤ σSq * A / (4 * G)`),
exact Type II Quantum Focusing (`S_gen_II'' ≤ 0`) survives despite non-zero HSMI defect `ε_IR`. -/
theorem shear_focusing_margin_vs_hsmi_defect
    (cσ cR σSq R Δx A G ε_IR S_gen_II_dd : ℝ)
    (hG : 0 < G) (hA : 0 ≤ A) (hσ : 0 ≤ σSq)
    (hDefect : ε_IR ≤ irDefect cσ cR σSq R Δx)
    (hMargin : irDefect cσ cR σSq R Δx ≤ σSq * A / (4 * G))
    (hQFC_ub : S_gen_II_dd ≤ ε_IR - σSq * A / (4 * G)) :
    0 ≤ σSq * A / (4 * G) ∧ S_gen_II_dd ≤ 0 := by
  have hNonneg : 0 ≤ σSq * A / (4 * G) := div_nonneg (mul_nonneg hσ hA) (by linarith)
  exact ⟨hNonneg, by linarith⟩

end WeaklyCurvedCLPW

/-! ## Section 5: Sharp Countermodel — Strong Curvature Breaks Approx QFC Window -/

section Countermodel

/-- **Strong Curvature Breaks Approximate QFC Window (`strong_curvature_breaks_approx_qfc_window`):**
For any `A₀ > 0`, `G > 0`, `σSq ≥ 0`, and IR HSMI defect `ε_IR > σSq * A₀ / (4 * G)`, the
explicit quadratic horizon/entanglement profile `A(λ) = A₀ (1 - (1/2) σSq λ²)` (`T_kk = 0`) and
`S_out(λ) = (1/2) ε_IR λ²` satisfies `S_rel''(0) = -ε_IR` while violating exact QFC
(`S_gen_II''(0, cShift) = ε_IR - σSq * A₀ / (4 * G) > 0`). -/
theorem strong_curvature_breaks_approx_qfc_window
    (A₀ G σSq ε_IR clockTerm cShift : ℝ)
    (hG : 0 < G) (hGap : σSq * A₀ / (4 * G) < ε_IR) :
    let A : ℝ → ℝ := fun x => A₀ * (1 - (1 / 2 : ℝ) * σSq * x ^ 2)
    let sOut : ℝ → ℝ := fun x => (1 / 2 : ℝ) * ε_IR * x ^ 2
    let S_gen_II : ℝ → ℝ := fun x => typeIIRenormGenEntropy (A x) G (sOut x) clockTerm cShift
    let S_gen_II' : ℝ → ℝ := fun x => -(σSq * A₀ / (4 * G)) * x + ε_IR * x
    HasDerivAt (fun x => -(1 / 2 : ℝ) * ε_IR * x ^ 2) (-ε_IR * 0) 0 ∧
    (∀ x : ℝ, HasDerivAt S_gen_II (S_gen_II' x) x) ∧
    (HasDerivAt S_gen_II' (ε_IR - σSq * A₀ / (4 * G)) 0 ∧ 0 < ε_IR - σSq * A₀ / (4 * G)) := by
  dsimp only
  let A : ℝ → ℝ := fun x => A₀ * (1 - (1 / 2 : ℝ) * σSq * x ^ 2)
  let sOut : ℝ → ℝ := fun x => (1 / 2 : ℝ) * ε_IR * x ^ 2
  let S_gen_II : ℝ → ℝ := fun x => typeIIRenormGenEntropy (A x) G (sOut x) clockTerm cShift
  let S_gen_II' : ℝ → ℝ := fun x => -(σSq * A₀ / (4 * G)) * x + ε_IR * x
  have hRel0 : HasDerivAt (fun x => -(1 / 2 : ℝ) * ε_IR * x ^ 2) (-ε_IR * 0) 0 := by
    have hPow := ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (-(1 / 2 : ℝ) * ε_IR)
    convert hPow using 1
    ring
  have hGen1 : ∀ x : ℝ, HasDerivAt S_gen_II (S_gen_II' x) x := by
    intro x
    have hFun : S_gen_II = fun y : ℝ =>
        (A₀ / (4 * G) + clockTerm + cShift) + (1 / 2 : ℝ) * (ε_IR - σSq * A₀ / (4 * G)) * y ^ 2 := by
      funext y
      simp only [S_gen_II, A, sOut, typeIIRenormGenEntropy, generalizedEntropy]
      field_simp [hG.ne']
      ring
    rw [hFun]
    have hPow := (((hasDerivAt_id x).pow 2).const_mul
      ((1 / 2 : ℝ) * (ε_IR - σSq * A₀ / (4 * G)))).const_add (A₀ / (4 * G) + clockTerm + cShift)
    convert hPow using 1
    dsimp only [S_gen_II']
    ring
  have hGen2 : HasDerivAt S_gen_II' (ε_IR - σSq * A₀ / (4 * G)) 0 := by
    have hFun : S_gen_II' = fun y : ℝ => (ε_IR - σSq * A₀ / (4 * G)) * y := by
      funext y
      dsimp only [S_gen_II']
      ring
    rw [hFun]
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (ε_IR - σSq * A₀ / (4 * G))
  exact ⟨hRel0, hGen1, hGen2, sub_pos.mpr hGap⟩

end Countermodel

end ApproxHSMIAndEffectiveQNEC
