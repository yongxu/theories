import StatisticalLearningBounds.MaxMarginOptimizerGeometry
import StatisticalLearningBounds.ImplicitBias
import RealDynamics.FrobeniusResidual
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-!
# Homogeneous Network KKT Implicit Bias & Nonconvex Suboptimality Wall (`StatisticalLearningBounds.HomogeneousKKTImplicitBias`)

Formalizes the Lyu–Li (ICLR 2020) implicit-bias theory for positive `L`-homogeneous predictors
under exponential loss, together with its nonconvex KKT suboptimality wall:

## Main Results

1. **Euler Homogeneous Identity & Gradient Homogeneity (`lyuLi_euler_homogeneous_identity`, `lyuLi_grad_posHomogeneous`):**
   - For any positive `L`-homogeneous predictor `Φ (c • θ) x = c ^ L * Φ θ x` (`c > 0`) with
     Fréchet derivative `g` at `θ`, `g θ = L * Φ θ x`.
   - When `Φ (·) x` is differentiable everywhere with gradient `gradΦ`, `gradΦ` is positive
     `(L - 1)`-homogeneous (`gradΦ (c • θ) x = c ^ (L - 1) • gradΦ θ x`).

2. **Monotonicity of Normalized Margin Along Gradient Flow (`lyuLi_normalized_margin_deriv_nonneg`):**
   - Along exponential-loss gradient flow `θ'(t) = -∇L_exp(θ(t))` in the `L_exp < 1`, `θ ≠ 0`
     regime, the smoothed normalized margin `Q(t) = (-Real.log (L_exp (θ t))) / ‖θ t‖ ^ L` has
     nonnegative time derivative `Q'(t) ≥ 0` via Euler's identity, Gibbs/Jensen nonnegativity
     on `p_i = exp(-q_i) / L_exp`, and Cauchy–Schwarz.

3. **KKT Stationarity of Aligned Limit Directions (`lyuLi_aligned_direction_satisfies_kkt`):**
   - Any diverging sequence `‖θ_k‖ → +∞` with directional limit `θ_k / ‖θ_k‖ → u`, positive
     margin `q_min(u) > 0`, and gradient-flow alignment `cos(θ_k, -∇L_exp(θ_k)) → 1` rescales
     to `c • u` (`c = q_min(u) ^ (-1 / L) > 0`) satisfying all four KKT conditions (`lyuLi_KKTConditions`:
     primal feasibility, dual nonnegativity, complementary slackness, and stationarity) of the
     minimum-norm margin optimization problem.

4. **Nonconvex KKT Suboptimality Wall (`lyuLi_nonconvex_kkt_not_global_max_margin_wall`):**
   - Explicit 2-homogeneous two-neuron quadratic network witness where `![1, 0]` satisfies exact
     KKT conditions with norm `1`, strictly suboptimal relative to the feasible point `![0, 1 / 2]`
     of norm `1 / 2` (4× larger normalized margin).
-/

namespace StatisticalLearningBounds.HomogeneousKKTImplicitBias

open PassThrough StatisticalLearningBounds.ImplicitBias
  StatisticalLearningBounds.MaxMarginOptimizerGeometry
open scoped BigOperators Topology
open Classical

/-! ## 1. Positive Homogeneity & Euler's Homogeneous Function Theorem -/

/-- Positive `L`-homogeneity of a predictor `Φ` in parameters `θ`:
`Φ (c • θ) x = c ^ L * Φ θ x` for all `c > 0`. -/
def lyuLi_IsPosHomogeneous {X : Type*} {d : ℕ} (L : ℝ) (Φ : (Fin d → ℝ) → X → ℝ) : Prop :=
  ∀ (c : ℝ) (θ : Fin d → ℝ) (x : X), 0 < c → Φ (c • θ) x = c ^ L * Φ θ x

theorem lyuLi_eucDot_sum_left {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → Fin d → ℝ) (y : Fin d → ℝ) :
    eucDot (∑ i ∈ s, f i) y = ∑ i ∈ s, eucDot (f i) y := by
  unfold eucDot
  simp_rw [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- **Euler's Homogeneous Function Identity (`lyuLi_euler_homogeneous_identity`):**
If `Φ` is positive `L`-homogeneous and `w ↦ Φ w x` has Fréchet derivative `g` at `θ`, then
`g θ = L * Φ θ x`. -/
theorem lyuLi_euler_homogeneous_identity {X : Type*} {d : ℕ} {L : ℝ}
    {Φ : (Fin d → ℝ) → X → ℝ} (hHom : lyuLi_IsPosHomogeneous L Φ)
    (θ : Fin d → ℝ) (x : X) (g : (Fin d → ℝ) →L[ℝ] ℝ)
    (hDeriv : HasFDerivAt (fun w => Φ w x) g θ) :
    g θ = L * Φ θ x := by
  have hCurve : HasDerivAt (fun c : ℝ => c • θ) ((1 : ℝ) • θ) 1 :=
    (hasDerivAt_id (1 : ℝ)).smul_const θ
  have hDeriv1 : HasFDerivAt (fun w => Φ w x) g ((1 : ℝ) • θ) := by
    simpa [one_smul] using hDeriv
  have hLHS : HasDerivAt (fun c : ℝ => Φ (c • θ) x) (g θ) 1 := by
    have hComp := hDeriv1.comp_hasDerivAt (1 : ℝ) hCurve
    simpa [Function.comp_def, one_smul] using hComp
  have hPow : HasDerivAt (fun c : ℝ => c ^ L) (L * (1 : ℝ) ^ (L - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  have hRHS : HasDerivAt (fun c : ℝ => c ^ L * Φ θ x) (L * Φ θ x) 1 := by
    have hMul := hPow.mul_const (Φ θ x)
    simpa [Real.one_rpow] using hMul
  have hEv : (fun c : ℝ => Φ (c • θ) x) =ᶠ[𝓝 (1 : ℝ)] (fun c : ℝ => c ^ L * Φ θ x) :=
    Filter.Eventually.mono (Ioi_mem_nhds zero_lt_one) fun c hc => hHom c θ x hc
  exact hLHS.unique (hRHS.congr_of_eventuallyEq hEv)

/-- Gradient-dot specialization of Euler's identity: `eucDot (gradΦ θ x) θ = L * Φ θ x`. -/
theorem lyuLi_euler_grad_dot {X : Type*} {d : ℕ} {L : ℝ}
    {Φ : (Fin d → ℝ) → X → ℝ} {gradΦ : (Fin d → ℝ) → X → Fin d → ℝ}
    (hHom : lyuLi_IsPosHomogeneous L Φ) (θ : Fin d → ℝ) (x : X)
    (hDeriv : HasFDerivAt (fun w => Φ w x) (eucDotCLM (gradΦ θ x)) θ) :
    eucDot (gradΦ θ x) θ = L * Φ θ x := by
  simpa [eucDotCLM] using lyuLi_euler_homogeneous_identity hHom θ x (eucDotCLM (gradΦ θ x)) hDeriv

/-- **Positive `(L - 1)`-Homogeneity of Gradient (`lyuLi_grad_posHomogeneous`):**
When `Φ (·) x` is positive `L`-homogeneous and Fréchet differentiable everywhere with gradient
`gradΦ`, `gradΦ (c • θ) x = c ^ (L - 1) • gradΦ θ x` for every `c > 0`. -/
theorem lyuLi_grad_posHomogeneous {X : Type*} {d : ℕ} {L : ℝ}
    {Φ : (Fin d → ℝ) → X → ℝ} {gradΦ : (Fin d → ℝ) → X → Fin d → ℝ}
    (hHom : lyuLi_IsPosHomogeneous L Φ) (x : X)
    (hDeriv : ∀ w : Fin d → ℝ, HasFDerivAt (fun v => Φ v x) (eucDotCLM (gradΦ w x)) w)
    {c : ℝ} (hc : 0 < c) (θ : Fin d → ℝ) :
    gradΦ (c • θ) x = c ^ (L - 1) • gradΦ θ x := by
  have hScale : HasFDerivAt (fun w : Fin d → ℝ => c • w)
      (c • ContinuousLinearMap.id ℝ (Fin d → ℝ)) θ := by
    have hFun : (fun w : Fin d → ℝ => c • w) = ⇑(c • ContinuousLinearMap.id ℝ (Fin d → ℝ)) := rfl
    rw [hFun]
    exact (c • ContinuousLinearMap.id ℝ (Fin d → ℝ)).hasFDerivAt
  have hLHS : HasFDerivAt (fun w => Φ (c • w) x)
      ((eucDotCLM (gradΦ (c • θ) x)).comp (c • ContinuousLinearMap.id ℝ (Fin d → ℝ))) θ :=
    (hDeriv (c • θ)).comp θ hScale
  have hFunEq : (fun w => Φ (c • w) x) = fun w => c ^ L * Φ w x := by
    funext w
    exact hHom c w x hc
  have hRHS : HasFDerivAt (fun w => c ^ L * Φ w x) (c ^ L • eucDotCLM (gradΦ θ x)) θ :=
    (hDeriv θ).const_smul (c ^ L)
  rw [hFunEq] at hLHS
  have hEqCLM := hLHS.unique hRHS
  funext j
  have hSingle := congrArg (fun T : (Fin d → ℝ) →L[ℝ] ℝ => T (Pi.single j 1)) hEqCLM
  have hDotSingle : ∀ v : Fin d → ℝ, eucDot v (Pi.single j 1) = v j := by
    intro v
    unfold eucDot
    simp [Pi.single_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, eucDotCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk] at hSingle
  rw [eucDot_smul_right, hDotSingle, hDotSingle] at hSingle
  have hPow : c ^ L / c = c ^ (L - 1) := by
    rw [Real.rpow_sub hc, Real.rpow_one]
  have hVal : gradΦ (c • θ) x j = (c ^ L / c) * gradΦ θ x j := by
    field_simp [hc.ne']
    linarith
  rw [hVal, hPow, Pi.smul_apply, smul_eq_mul]

/-! ## 2. Exponential Loss & Normalized Margin Monotonicity Along Gradient Flow -/

/-- Empirical exponential loss `∑ i, exp (- y_i * Φ(θ, x_i))` for homogeneous predictor `Φ`. -/
noncomputable def lyuLi_expLoss {X : Type*} {m d : ℕ}
    (Φ : (Fin d → ℝ) → X → ℝ) (x : Fin m → X) (y : Fin m → ℝ) (θ : Fin d → ℝ) : ℝ :=
  ∑ i : Fin m, Real.exp (-(y i * Φ θ (x i)))

/-- Negative exponential-loss gradient `-∇L_exp(θ) = ∑ i, (exp (-y_i * Φ(θ, x_i)) * y_i) • ∇Φ(θ, x_i)`. -/
noncomputable def lyuLi_expLossNegGrad {X : Type*} {m d : ℕ}
    (Φ : (Fin d → ℝ) → X → ℝ) (gradΦ : (Fin d → ℝ) → X → Fin d → ℝ)
    (x : Fin m → X) (y : Fin m → ℝ) (θ : Fin d → ℝ) : Fin d → ℝ :=
  ∑ i : Fin m, (Real.exp (-(y i * Φ θ (x i))) * y i) • gradΦ θ (x i)

/-- Smoothed normalized margin `Q(θ) = (-Real.log (L_exp θ)) / ‖θ‖ ^ L`. -/
noncomputable def lyuLi_normalizedMargin {X : Type*} {m d : ℕ}
    (L : ℝ) (Φ : (Fin d → ℝ) → X → ℝ) (x : Fin m → X) (y : Fin m → ℝ)
    (θ : Fin d → ℝ) : ℝ :=
  (-Real.log (lyuLi_expLoss Φ x y θ)) / (eucNorm θ) ^ L

/-- For `1 ≤ m`, `lyuLi_expLoss` is strictly positive everywhere. -/
theorem lyuLi_expLoss_pos {X : Type*} {m d : ℕ} (hm : 1 ≤ m)
    (Φ : (Fin d → ℝ) → X → ℝ) (x : Fin m → X) (y : Fin m → ℝ) (θ : Fin d → ℝ) :
    0 < lyuLi_expLoss Φ x y θ := by
  unfold lyuLi_expLoss
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- Gibbs/Jensen entropy lower bound on `p_i = exp(-q_i) / ∑_j exp(-q_j)`:
if `L_exp = ∑_i exp(-q_i)`, then `-Real.log L_exp ≤ ∑_i p_i * q_i`. -/
theorem lyuLi_gibbs_neg_log_le_weighted_margin {m : ℕ} (hm : 1 ≤ m) (q : Fin m → ℝ) :
    -Real.log (∑ i : Fin m, Real.exp (-(q i))) ≤
      ∑ i : Fin m, (Real.exp (-(q i)) / (∑ j : Fin m, Real.exp (-(q j)))) * q i := by
  let Lexp : ℝ := ∑ i : Fin m, Real.exp (-(q i))
  have hLpos : 0 < Lexp :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let p : Fin m → ℝ := fun i => Real.exp (-(q i)) / Lexp
  have hpPos : ∀ i : Fin m, 0 < p i := fun i => div_pos (Real.exp_pos _) hLpos
  have hpSum : ∑ i : Fin m, p i = 1 := by
    simp only [p, ← Finset.sum_div]
    exact div_self hLpos.ne'
  have hpLeOne : ∀ i : Fin m, p i ≤ 1 := fun i => by
    calc p i ≤ ∑ j : Fin m, p j :=
          Finset.single_le_sum (fun j _ => (hpPos j).le) (Finset.mem_univ i)
      _ = 1 := hpSum
  have hEntNonneg : 0 ≤ ∑ i : Fin m, p i * (-Real.log (p i)) := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hLogNonpos : Real.log (p i) ≤ 0 := Real.log_nonpos (hpPos i).le (hpLeOne i)
    exact mul_nonneg (hpPos i).le (neg_nonneg.mpr hLogNonpos)
  have hIdentity : ∑ i : Fin m, p i * q i =
      (-Real.log Lexp) + ∑ i : Fin m, p i * (-Real.log (p i)) := by
    have hTerm : ∀ i : Fin m, p i * q i = p i * (-Real.log Lexp) + p i * (-Real.log (p i)) := by
      intro i
      have hLog : Real.log (p i) = -(q i) - Real.log Lexp := by
        dsimp only [p]
        rw [Real.log_div (Real.exp_pos _).ne' hLpos.ne', Real.log_exp]
      have hMulLog : p i * Real.log (p i) = -(p i * q i) - p i * Real.log Lexp := by
        rw [hLog]
        ring
      linarith
    simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.sum_mul, hpSum, one_mul]
  linarith

/-- **Normalized Margin Monotonicity Along Gradient Flow (`lyuLi_normalized_margin_deriv_nonneg`):**
Along a differentiable trajectory `θ : ℝ → Fin d → ℝ` solving gradient flow `θ'(t) = -∇L_exp(θ(t))`
at `t` with `L_exp (θ t) < 1` and `θ t ≠ 0`, the smoothed normalized margin
`Q(s) = (-Real.log (L_exp (θ s))) / ‖θ s‖ ^ L` has nonnegative derivative `0 ≤ Q'(t)`. -/
theorem lyuLi_normalized_margin_deriv_nonneg {X : Type*} {m d : ℕ} (hm : 1 ≤ m) {L : ℝ}
    {Φ : (Fin d → ℝ) → X → ℝ} {gradΦ : (Fin d → ℝ) → X → Fin d → ℝ}
    (hHom : lyuLi_IsPosHomogeneous L Φ)
    (x : Fin m → X) (y : Fin m → ℝ) (θ : ℝ → Fin d → ℝ) (t : ℝ)
    (hFDeriv : ∀ i : Fin m, HasFDerivAt (fun w => Φ w (x i)) (eucDotCLM (gradΦ (θ t) (x i))) (θ t))
    (hFlow : HasDerivAt θ (lyuLi_expLossNegGrad Φ gradΦ x y (θ t)) t)
    (hLossLtOne : lyuLi_expLoss Φ x y (θ t) < 1)
    (hThetaNe : θ t ≠ 0) :
    ∃ Q' : ℝ, HasDerivAt (fun s => lyuLi_normalizedMargin L Φ x y (θ s)) Q' t ∧ 0 ≤ Q' := by
  let v : Fin d → ℝ := lyuLi_expLossNegGrad Φ gradΦ x y (θ t)
  let Lexp : ℝ := lyuLi_expLoss Φ x y (θ t)
  have hLpos : 0 < Lexp := lyuLi_expLoss_pos hm Φ x y (θ t)
  have hSqPos : 0 < eucSqNorm (θ t) := by
    have hNonneg := eucSqNorm_nonneg (θ t)
    refine lt_of_le_of_ne hNonneg fun hEq => ?_
    exact hThetaNe ((eucSqNorm_eq_zero_iff (θ t)).mp hEq.symm)
  have hNormPos : 0 < eucNorm (θ t) := eucNorm_pos_of_ne_zero hThetaNe
  -- Step 1: Derivative of `L_exp (θ s)` and `A(s) = -log(L_exp (θ s))`
  have hTermDeriv : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt (fun s => Real.exp (-(y i * Φ (θ s) (x i))))
        (-(Real.exp (-(y i * Φ (θ t) (x i))) * y i * eucDot (gradΦ (θ t) (x i)) v)) t := by
    intro i _
    have hPhiS : HasDerivAt (fun s => Φ (θ s) (x i)) (eucDot (gradΦ (θ t) (x i)) v) t := by
      have hComp := (hFDeriv i).comp_hasDerivAt t hFlow
      simpa [Function.comp_def, eucDotCLM] using hComp
    have hNeg : HasDerivAt (fun s => -(y i * Φ (θ s) (x i)))
        (-(y i * eucDot (gradΦ (θ t) (x i)) v)) t :=
      (hPhiS.const_mul (y i)).neg
    convert hNeg.exp using 1
    ring
  have hLossDerivSum := HasDerivAt.fun_sum hTermDeriv
  have hLossDerivVal :
      (∑ i : Fin m, -(Real.exp (-(y i * Φ (θ t) (x i))) * y i * eucDot (gradΦ (θ t) (x i)) v)) =
        -eucSqNorm v := by
    rw [Finset.sum_neg_distrib]
    congr 1
    calc ∑ i : Fin m, Real.exp (-(y i * Φ (θ t) (x i))) * y i * eucDot (gradΦ (θ t) (x i)) v
        = ∑ i : Fin m, eucDot ((Real.exp (-(y i * Φ (θ t) (x i))) * y i) • gradΦ (θ t) (x i)) v := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [eucDot_smul_left, mul_assoc]
      _ = eucDot (∑ i : Fin m, (Real.exp (-(y i * Φ (θ t) (x i))) * y i) • gradΦ (θ t) (x i)) v :=
          (lyuLi_eucDot_sum_left Finset.univ _ v).symm
      _ = eucSqNorm v := rfl
  have hLossDeriv : HasDerivAt (fun s => lyuLi_expLoss Φ x y (θ s)) (-eucSqNorm v) t := by
    convert hLossDerivSum using 1
    exact hLossDerivVal.symm
  have hADeriv : HasDerivAt (fun s => -Real.log (lyuLi_expLoss Φ x y (θ s)))
      (eucSqNorm v / Lexp) t := by
    have hLog := (hLossDeriv.log hLpos.ne').neg
    convert hLog using 1
    dsimp only [Lexp]
    ring
  -- Step 2: Derivative of `eucSqNorm (θ s)` and `B(s) = (eucNorm (θ s)) ^ L = (eucSqNorm (θ s)) ^ (L / 2)`
  have hCoordDeriv : ∀ j : Fin d, HasDerivAt (fun s => θ s j) (v j) t := fun j => by
    simpa using (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).hasFDerivAt.comp_hasDerivAt
      t hFlow
  have hSqNormDeriv : HasDerivAt (fun s => eucSqNorm (θ s)) (2 * eucDot (θ t) v) t := by
    have hTerms : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        HasDerivAt (fun s => θ s j * θ s j) (2 * (θ t j * v j)) t := by
      intro j _
      convert (hCoordDeriv j).mul (hCoordDeriv j) using 1
      ring
    have hSum := HasDerivAt.fun_sum hTerms
    convert hSum using 1
    unfold eucDot
    rw [Finset.mul_sum]
  have hNormPowEq : ∀ s : ℝ, (eucNorm (θ s)) ^ L = (eucSqNorm (θ s)) ^ (L / 2) := by
    intro s
    unfold eucNorm
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (eucSqNorm_nonneg (θ s))]
    congr 1
    ring
  let Bval : ℝ := (eucNorm (θ t)) ^ L
  have hBvalPos : 0 < Bval := Real.rpow_pos_of_pos hNormPos L
  have hBvalEq : Bval = (eucSqNorm (θ t)) ^ (L / 2) := hNormPowEq t
  have hRpowDeriv : HasDerivAt (fun s => (eucSqNorm (θ s)) ^ (L / 2))
      ((L / 2) * (eucSqNorm (θ t)) ^ (L / 2 - 1) * (2 * eucDot (θ t) v)) t := by
    have hr := (Real.hasDerivAt_rpow_const (p := L / 2) (Or.inl hSqPos.ne')).comp t hSqNormDeriv
    simpa [Function.comp_def, mul_assoc] using hr
  have hBDeriv : HasDerivAt (fun s => (eucNorm (θ s)) ^ L)
      (Bval * (L * eucDot (θ t) v / eucSqNorm (θ t))) t := by
    have hFunEq : (fun s => (eucNorm (θ s)) ^ L) = fun s => (eucSqNorm (θ s)) ^ (L / 2) :=
      funext hNormPowEq
    rw [hFunEq]
    convert hRpowDeriv using 1
    rw [hBvalEq, Real.rpow_sub hSqPos, Real.rpow_one]
    field_simp [hSqPos.ne']
  -- Step 3: Quotient derivative `Q'(t)`
  have hQDeriv := hADeriv.div hBDeriv hBvalPos.ne'
  let A : ℝ := -Real.log Lexp
  let A' : ℝ := eucSqNorm v / Lexp
  let B' : ℝ := Bval * (L * eucDot (θ t) v / eucSqNorm (θ t))
  refine ⟨(A' * Bval - A * B') / Bval ^ 2, ?_, ?_⟩
  · simpa [lyuLi_normalizedMargin, A, A', Bval, B'] using hQDeriv
  · -- Step 4: Sign check `0 ≤ Q'(t)` via Euler + Gibbs/Jensen + Cauchy-Schwarz
    refine div_nonneg ?_ (sq_nonneg _)
    let q : Fin m → ℝ := fun i => y i * Φ (θ t) (x i)
    let p : Fin m → ℝ := fun i => Real.exp (-(q i)) / Lexp
    have hEulerDot : eucDot (θ t) v = L * Lexp * ∑ i : Fin m, p i * q i := by
      rw [eucDot_comm]
      dsimp only [v]
      unfold lyuLi_expLossNegGrad
      rw [lyuLi_eucDot_sum_left]
      have hTermEq : ∀ i : Fin m,
          eucDot ((Real.exp (-(y i * Φ (θ t) (x i))) * y i) • gradΦ (θ t) (x i)) (θ t) =
            L * Lexp * (p i * q i) := by
        intro i
        rw [eucDot_smul_left, lyuLi_euler_grad_dot hHom (θ t) (x i) (hFDeriv i)]
        dsimp only [p, q]
        field_simp [hLpos.ne']
      simp_rw [hTermEq, ← Finset.mul_sum]
    have hGibbs : A ≤ ∑ i : Fin m, p i * q i := by
      have hG := lyuLi_gibbs_neg_log_le_weighted_margin hm q
      simpa [Lexp, lyuLi_expLoss, q, p, A] using hG
    have hAPos : 0 < A := neg_pos.mpr (Real.log_neg hLpos hLossLtOne)
    have hSumNonneg : 0 ≤ ∑ i : Fin m, p i * q i := le_trans hAPos.le hGibbs
    have hCS : (eucDot (θ t) v) ^ 2 ≤ eucSqNorm (θ t) * eucSqNorm v :=
      eucDot_sq_le_mul_eucSqNorm (θ t) v
    have hLowerA' : L ^ 2 * Lexp * (∑ i : Fin m, p i * q i) ^ 2 / eucSqNorm (θ t) ≤ A' := by
      have hLHS : L ^ 2 * Lexp * (∑ i : Fin m, p i * q i) ^ 2 / eucSqNorm (θ t) =
          (eucDot (θ t) v) ^ 2 / (eucSqNorm (θ t) * Lexp) := by
        rw [hEulerDot]
        field_simp [hSqPos.ne', hLpos.ne']
      rw [hLHS]
      have hDenPos : 0 < eucSqNorm (θ t) * Lexp := mul_pos hSqPos hLpos
      rw [div_le_div_iff₀ hDenPos hLpos]
      calc (eucDot (θ t) v) ^ 2 * Lexp
          ≤ (eucSqNorm (θ t) * eucSqNorm v) * Lexp :=
            mul_le_mul_of_nonneg_right hCS hLpos.le
        _ = eucSqNorm v * (eucSqNorm (θ t) * Lexp) := by ring
    have hCmp : A * (L * eucDot (θ t) v / eucSqNorm (θ t)) ≤ A' := by
      have hMid : A * (L * eucDot (θ t) v / eucSqNorm (θ t)) =
          L ^ 2 * Lexp * (A * ∑ i : Fin m, p i * q i) / eucSqNorm (θ t) := by
        rw [hEulerDot]
        ring
      rw [hMid]
      have hProd : A * ∑ i : Fin m, p i * q i ≤ (∑ i : Fin m, p i * q i) ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hGibbs hSumNonneg
      have hFrac : L ^ 2 * Lexp * (A * ∑ i : Fin m, p i * q i) / eucSqNorm (θ t) ≤
          L ^ 2 * Lexp * (∑ i : Fin m, p i * q i) ^ 2 / eucSqNorm (θ t) := by
        refine div_le_div_of_nonneg_right ?_ hSqPos.le
        exact mul_le_mul_of_nonneg_left hProd (mul_nonneg (sq_nonneg L) hLpos.le)
      exact le_trans hFrac hLowerA'
    have hDiff : 0 ≤ A' - A * (L * eucDot (θ t) v / eucSqNorm (θ t)) := sub_nonneg.mpr hCmp
    have hFactor : A' * Bval - A * B' =
        Bval * (A' - A * (L * eucDot (θ t) v / eucSqNorm (θ t))) := by
      dsimp only [B']
      ring
    rw [hFactor]
    exact mul_nonneg hBvalPos.le hDiff

/-! ## 3. KKT Conditions of Min-Norm Margin Problem & Aligned Limit Direction -/

/-- Exact KKT conditions (`primalFeasible`, `dualNonneg`, `compSlack`, `stationarity`) for the
minimum-norm margin optimization problem `min (1/2) ‖θ‖²` subject to `y_i Φ(θ, x_i) ≥ 1`. -/
structure lyuLi_KKTConditions {X : Type*} {m d : ℕ}
    (Φ : (Fin d → ℝ) → X → ℝ) (gradΦ : (Fin d → ℝ) → X → Fin d → ℝ)
    (x : Fin m → X) (y : Fin m → ℝ) (θ : Fin d → ℝ) (lam : Fin m → ℝ) : Prop where
  primalFeasible : ∀ i : Fin m, 1 ≤ y i * Φ θ (x i)
  dualNonneg : ∀ i : Fin m, 0 ≤ lam i
  compSlack : ∀ i : Fin m, lam i * (y i * Φ θ (x i) - 1) = 0
  stationarity : θ = ∑ i : Fin m, (lam i * y i) • gradΦ θ (x i)

/-- **Aligned Limit Direction Satisfies KKT (`lyuLi_aligned_direction_satisfies_kkt`):**
Given a positive `L`-homogeneous (`L > 0`) `C¹` predictor `Φ` and a diverging parameter sequence
`θ k` (`‖θ k‖ → +∞`, `θ k / ‖θ k‖ → u` with `‖u‖ = 1` and `0 < min_i y_i Φ(u, x_i)`) along
which the normalized gradient-flow alignment `⟨θ_k / ‖θ_k‖, v_k / ‖v_k‖⟩ → 1`, the rescaled
limit direction `c • u` (`c = q_min ^ (-1 / L) > 0`) admits dual multipliers `lam : Fin m → ℝ`
satisfying `lyuLi_KKTConditions`. -/
theorem lyuLi_aligned_direction_satisfies_kkt {X : Type*} {m d : ℕ} (hm : 1 ≤ m)
    {L : ℝ} (hL : 0 < L)
    {Φ : (Fin d → ℝ) → X → ℝ} {gradΦ : (Fin d → ℝ) → X → Fin d → ℝ}
    (hHom : lyuLi_IsPosHomogeneous L Φ)
    (x : Fin m → X) (y : Fin m → ℝ)
    (hFDeriv : ∀ (w : Fin d → ℝ) (i : Fin m),
      HasFDerivAt (fun z => Φ z (x i)) (eucDotCLM (gradΦ w (x i))) w)
    (hContGrad : ∀ i : Fin m, Continuous (fun w => gradΦ w (x i)))
    (θ : ℕ → Fin d → ℝ) (u : Fin d → ℝ)
    (huNorm : eucNorm u = 1)
    (hNormTop : Filter.Tendsto (fun k => eucNorm (θ k)) Filter.atTop Filter.atTop)
    (hDir : Filter.Tendsto (fun k => (eucNorm (θ k))⁻¹ • θ k) Filter.atTop (𝓝 u))
    (hMarginPos : 0 < Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i => y i * Φ u (x i)))
    (hAlign : Filter.Tendsto
      (fun k =>
        let v := lyuLi_expLossNegGrad Φ gradΦ x y (θ k)
        eucDot ((eucNorm (θ k))⁻¹ • θ k) ((eucNorm v)⁻¹ • v))
      Filter.atTop (𝓝 1)) :
    ∃ c : ℝ, 0 < c ∧ ∃ lam : Fin m → ℝ, lyuLi_KKTConditions Φ gradΦ x y (c • u) lam := by
  let qU : Fin m → ℝ := fun i => y i * Φ u (x i)
  let qMin : ℝ := Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ qU
  have hqMinPos : 0 < qMin := hMarginPos
  have hqMinLe : ∀ i : Fin m, qMin ≤ qU i := fun i =>
    Finset.inf'_le qU (Finset.mem_univ i)
  obtain ⟨i0, _, hi0⟩ :=
    Finset.exists_mem_eq_inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ qU
  let w : ℕ → Fin d → ℝ := fun k => (eucNorm (θ k))⁻¹ • θ k
  let p : ℕ → Fin m → ℝ := fun k i =>
    Real.exp (-(y i * Φ (θ k) (x i))) / lyuLi_expLoss Φ x y (θ k)
  have hpMem : ∀ k : ℕ, p k ∈ Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) 1) := by
    intro k i _
    have hLpos : 0 < lyuLi_expLoss Φ x y (θ k) := lyuLi_expLoss_pos hm Φ x y (θ k)
    have hNonneg : 0 ≤ p k i := div_nonneg (Real.exp_pos _).le hLpos.le
    have hLeOne : p k i ≤ 1 := by
      dsimp only [p]
      rw [div_le_one hLpos]
      unfold lyuLi_expLoss
      exact Finset.single_le_sum (f := fun j : Fin m => Real.exp (-(y j * Φ (θ k) (x j))))
        (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
    exact ⟨hNonneg, hLeOne⟩
  have hCompact : IsCompact (Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨pStar, hpStarMem, φ, hφMono, hpTend⟩ := hCompact.tendsto_subseq hpMem
  have hpStarNonneg : ∀ i : Fin m, 0 ≤ pStar i := fun i => (hpStarMem i (Set.mem_univ i)).1
  have hpSum : ∀ k : ℕ, ∑ i : Fin m, p k i = 1 := by
    intro k
    have hLpos : 0 < lyuLi_expLoss Φ x y (θ k) := lyuLi_expLoss_pos hm Φ x y (θ k)
    dsimp only [p]
    rw [← Finset.sum_div]
    exact div_self hLpos.ne'
  have hpStarSum : ∑ i : Fin m, pStar i = 1 := by
    have hSumTend : Filter.Tendsto (fun k => ∑ i : Fin m, p (φ k) i) Filter.atTop
        (𝓝 (∑ i : Fin m, pStar i)) :=
      tendsto_finsetSum Finset.univ fun i _ => (continuous_apply i).continuousAt.tendsto.comp hpTend
    have hConst : (fun k => ∑ i : Fin m, p (φ k) i) = fun _ => (1 : ℝ) := funext fun k => hpSum (φ k)
    rw [hConst] at hSumTend
    exact tendsto_nhds_unique hSumTend tendsto_const_nhds
  -- Step 1: Complementary slackness on `pStar`: if `qU j > qMin`, then `pStar j = 0`
  have hPhiCont : ∀ i : Fin m, Continuous (fun z : Fin d → ℝ => Φ z (x i)) :=
    fun i => continuous_iff_continuousAt.mpr fun z => (hFDeriv z i).continuousAt
  have hDirSub : Filter.Tendsto (fun k => w (φ k)) Filter.atTop (𝓝 u) :=
    hDir.comp hφMono.tendsto_atTop
  have hNormSub : Filter.Tendsto (fun k => eucNorm (θ (φ k))) Filter.atTop Filter.atTop :=
    hNormTop.comp hφMono.tendsto_atTop
  have hCompSlackP : ∀ j : Fin m, qMin < qU j → pStar j = 0 := by
    intro j hj
    have hGapPos : 0 < (qU j - qMin) / 2 := by linarith
    have hDiffTend : Filter.Tendsto
        (fun k => y j * Φ (w (φ k)) (x j) - y i0 * Φ (w (φ k)) (x i0))
        Filter.atTop (𝓝 (qU j - qU i0)) := by
      have hjT := ((hPhiCont j).continuousAt.tendsto.comp hDirSub).const_mul (y j)
      have hiT := ((hPhiCont i0).continuousAt.tendsto.comp hDirSub).const_mul (y i0)
      exact hjT.sub hiT
    have hDiffEq : qU j - qU i0 = qU j - qMin := by rw [← hi0]
    rw [hDiffEq] at hDiffTend
    have hGapLt : (qU j - qMin) / 2 < qU j - qMin := by linarith
    have hEvGap : ∀ᶠ k in Filter.atTop,
        (qU j - qMin) / 2 ≤ y j * Φ (w (φ k)) (x j) - y i0 * Φ (w (φ k)) (x i0) :=
      (hDiffTend.eventually (lt_mem_nhds hGapLt)).mono fun _ h => h.le
    have hEvNorm : ∀ᶠ k in Filter.atTop, 0 < eucNorm (θ (φ k)) :=
      hNormSub.eventually (Filter.eventually_gt_atTop 0)
    have hPowTop : Filter.Tendsto (fun k => (eucNorm (θ (φ k))) ^ L) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hL).comp hNormSub
    have hUpperTend : Filter.Tendsto
        (fun k => Real.exp (-((eucNorm (θ (φ k))) ^ L * ((qU j - qMin) / 2))))
        Filter.atTop (𝓝 0) := by
      have hMulTop : Filter.Tendsto
          (fun k => (eucNorm (θ (φ k))) ^ L * ((qU j - qMin) / 2))
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_mul_const hGapPos hPowTop
      exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atBot_iff.mpr hMulTop)
    have hBoundEv : ∀ᶠ k in Filter.atTop,
        p (φ k) j ≤ Real.exp (-((eucNorm (θ (φ k))) ^ L * ((qU j - qMin) / 2))) := by
      filter_upwards [hEvGap, hEvNorm] with k hGap hNk
      have hLexpGe : Real.exp (-(y i0 * Φ (θ (φ k)) (x i0))) ≤ lyuLi_expLoss Φ x y (θ (φ k)) := by
        unfold lyuLi_expLoss
        exact Finset.single_le_sum (f := fun i : Fin m => Real.exp (-(y i * Φ (θ (φ k)) (x i))))
          (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i0)
      have hStep1 : p (φ k) j ≤
          Real.exp (-(y j * Φ (θ (φ k)) (x j))) / Real.exp (-(y i0 * Φ (θ (φ k)) (x i0))) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hLexpGe
      have hΘEq : θ (φ k) = eucNorm (θ (φ k)) • w (φ k) := by
        dsimp only [w]
        rw [smul_smul, mul_inv_cancel₀ hNk.ne', one_smul]
      have hPhiScale : ∀ i : Fin m,
          Φ (θ (φ k)) (x i) = (eucNorm (θ (φ k))) ^ L * Φ (w (φ k)) (x i) := fun i => by
        conv_lhs => rw [hΘEq]
        exact hHom (eucNorm (θ (φ k))) (w (φ k)) (x i) hNk
      have hDivExp :
          Real.exp (-(y j * Φ (θ (φ k)) (x j))) / Real.exp (-(y i0 * Φ (θ (φ k)) (x i0))) =
            Real.exp (-((eucNorm (θ (φ k))) ^ L *
              (y j * Φ (w (φ k)) (x j) - y i0 * Φ (w (φ k)) (x i0)))) := by
        rw [← Real.exp_sub, hPhiScale j, hPhiScale i0]
        congr 1
        ring
      have hArgLe :
          -((eucNorm (θ (φ k))) ^ L * (y j * Φ (w (φ k)) (x j) - y i0 * Φ (w (φ k)) (x i0))) ≤
            -((eucNorm (θ (φ k))) ^ L * ((qU j - qMin) / 2)) := by
        have hPowNonneg : 0 ≤ (eucNorm (θ (φ k))) ^ L := Real.rpow_nonneg hNk.le L
        nlinarith
      exact le_trans hStep1 (by rw [hDivExp]; exact Real.exp_le_exp.mpr hArgLe)
    have hpjTend : Filter.Tendsto (fun k => p (φ k) j) Filter.atTop (𝓝 (pStar j)) :=
      (continuous_apply j).continuousAt.tendsto.comp hpTend
    have hNonnegEv : ∀ᶠ k in Filter.atTop, (0 : ℝ) ≤ p (φ k) j :=
      Filter.Eventually.of_forall fun k => (hpMem (φ k) j (Set.mem_univ j)).1
    have hZero : Filter.Tendsto (fun k => p (φ k) j) Filter.atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperTend hNonnegEv hBoundEv
    exact tendsto_nhds_unique hpjTend hZero
  -- Step 2: Weighted normalized gradient `g_k → gStar` and alignment `gStar = (L * qMin) • u`
  let g : ℕ → Fin d → ℝ := fun k => ∑ i : Fin m, (p k i * y i) • gradΦ (w k) (x i)
  let gStar : Fin d → ℝ := ∑ i : Fin m, (pStar i * y i) • gradΦ u (x i)
  have hgTend : Filter.Tendsto (fun k => g (φ k)) Filter.atTop (𝓝 gStar) := by
    refine tendsto_finsetSum Finset.univ fun i _ => ?_
    have hpT : Filter.Tendsto (fun k => p (φ k) i * y i) Filter.atTop (𝓝 (pStar i * y i)) :=
      ((continuous_apply i).continuousAt.tendsto.comp hpTend).mul_const (y i)
    have hgradT : Filter.Tendsto (fun k => gradΦ (w (φ k)) (x i)) Filter.atTop (𝓝 (gradΦ u (x i))) :=
      (hContGrad i).continuousAt.tendsto.comp hDirSub
    exact hpT.smul hgradT
  have hgStarDotU : eucDot gStar u = L * qMin := by
    dsimp only [gStar]
    rw [lyuLi_eucDot_sum_left]
    have hTerm : ∀ i : Fin m,
        eucDot ((pStar i * y i) • gradΦ u (x i)) u = (L * qMin) * pStar i := by
      intro i
      rw [eucDot_smul_left, lyuLi_euler_grad_dot hHom u (x i) (hFDeriv u i)]
      by_cases hEq : qU i = qMin
      · have hPhiU : y i * Φ u (x i) = qMin := hEq
        calc (pStar i * y i) * (L * Φ u (x i))
            = L * pStar i * (y i * Φ u (x i)) := by ring
          _ = L * pStar i * qMin := by rw [hPhiU]
          _ = (L * qMin) * pStar i := by ring
      · have hLt : qMin < qU i := lt_of_le_of_ne (hqMinLe i) (Ne.symm hEq)
        rw [hCompSlackP i hLt]
        ring
    simp_rw [hTerm, ← Finset.mul_sum, hpStarSum, mul_one]
  have hgStarNe : gStar ≠ 0 := by
    intro hZero
    rw [hZero, eucDot_zero_left] at hgStarDotU
    have hPos : 0 < L * qMin := mul_pos hL hqMinPos
    linarith
  have hgStarNormPos : 0 < eucNorm gStar := eucNorm_pos_of_ne_zero hgStarNe
  have hgNormTend : Filter.Tendsto (fun k => eucNorm (g (φ k))) Filter.atTop (𝓝 (eucNorm gStar)) := by
    have hContNorm : Continuous (fun z : Fin d → ℝ => eucNorm z) := by
      unfold eucNorm eucSqNorm eucDot
      exact (continuous_finsetSum Finset.univ fun j _ =>
        (continuous_apply j).mul (continuous_apply j)).sqrt
    exact hContNorm.continuousAt.tendsto.comp hgTend
  have hgDirTend : Filter.Tendsto (fun k => (eucNorm (g (φ k)))⁻¹ • g (φ k)) Filter.atTop
      (𝓝 ((eucNorm gStar)⁻¹ • gStar)) :=
    (hgNormTend.inv₀ hgStarNormPos.ne').smul hgTend
  have hvEqG : ∀ᶠ k in Filter.atTop,
      (eucNorm (lyuLi_expLossNegGrad Φ gradΦ x y (θ (φ k))))⁻¹ •
          lyuLi_expLossNegGrad Φ gradΦ x y (θ (φ k)) =
        (eucNorm (g (φ k)))⁻¹ • g (φ k) := by
    have hEvNorm : ∀ᶠ k in Filter.atTop, 0 < eucNorm (θ (φ k)) :=
      hNormSub.eventually (Filter.eventually_gt_atTop 0)
    filter_upwards [hEvNorm] with k hNk
    let scale : ℝ := lyuLi_expLoss Φ x y (θ (φ k)) * (eucNorm (θ (φ k))) ^ (L - 1)
    have hScalePos : 0 < scale :=
      mul_pos (lyuLi_expLoss_pos hm Φ x y (θ (φ k))) (Real.rpow_pos_of_pos hNk (L - 1))
    have hvScaled : lyuLi_expLossNegGrad Φ gradΦ x y (θ (φ k)) = scale • g (φ k) := by
      have hΘEq : θ (φ k) = eucNorm (θ (φ k)) • w (φ k) := by
        dsimp only [w]
        rw [smul_smul, mul_inv_cancel₀ hNk.ne', one_smul]
      unfold lyuLi_expLossNegGrad
      dsimp only [g]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hΘEq, lyuLi_grad_posHomogeneous hHom (x i) (fun z => hFDeriv z i) hNk (w (φ k)), ← hΘEq]
      rw [smul_smul, smul_smul]
      congr 1
      have hLpos := lyuLi_expLoss_pos hm Φ x y (θ (φ k))
      dsimp only [scale, p]
      field_simp [hLpos.ne']
    rw [hvScaled, eucNorm_smul, abs_of_pos hScalePos, mul_inv, smul_smul]
    congr 1
    field_simp [hScalePos.ne']
  have hAlignSub : Filter.Tendsto
      (fun k =>
        let v := lyuLi_expLossNegGrad Φ gradΦ x y (θ (φ k))
        eucDot (w (φ k)) ((eucNorm v)⁻¹ • v))
      Filter.atTop (𝓝 1) :=
    hAlign.comp hφMono.tendsto_atTop
  have hDotLim : Filter.Tendsto
      (fun k => eucDot (w (φ k)) ((eucNorm (g (φ k)))⁻¹ • g (φ k)))
      Filter.atTop (𝓝 (eucDot u ((eucNorm gStar)⁻¹ • gStar))) := by
    have hContDot : Continuous (fun z : (Fin d → ℝ) × (Fin d → ℝ) => eucDot z.1 z.2) := by
      unfold eucDot
      exact continuous_finsetSum Finset.univ fun j _ =>
        ((continuous_apply j).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)
    exact hContDot.continuousAt.tendsto.comp (hDirSub.prodMk_nhds hgDirTend)
  have hDotLim1 : Filter.Tendsto
      (fun k => eucDot (w (φ k)) ((eucNorm (g (φ k)))⁻¹ • g (φ k)))
      Filter.atTop (𝓝 1) := by
    refine hAlignSub.congr' ?_
    filter_upwards [hvEqG] with k hk
    dsimp only
    rw [hk]
  have hUnitDotOne : eucDot u ((eucNorm gStar)⁻¹ • gStar) = 1 :=
    tendsto_nhds_unique hDotLim hDotLim1
  have hGDirNorm : eucNorm ((eucNorm gStar)⁻¹ • gStar) = 1 := by
    rw [eucNorm_smul, abs_of_pos (inv_pos.mpr hgStarNormPos), inv_mul_cancel₀ hgStarNormPos.ne']
  have hDiffSqZero : eucSqNorm (u - (eucNorm gStar)⁻¹ • gStar) = 0 := by
    rw [eucSqNorm_sub, ← eucNorm_sq u, ← eucNorm_sq ((eucNorm gStar)⁻¹ • gStar),
      huNorm, hGDirNorm, hUnitDotOne]
    ring
  have hUEqGDir : u = (eucNorm gStar)⁻¹ • gStar :=
    sub_eq_zero.mp ((eucSqNorm_eq_zero_iff _).mp hDiffSqZero)
  have hgStarEq : gStar = eucNorm gStar • u := by
    rw [hUEqGDir, smul_smul, mul_inv_cancel₀ hgStarNormPos.ne', one_smul]
  have hNormVal : eucNorm gStar = L * qMin := by
    have h1 := hgStarDotU
    rw [hgStarEq, eucDot_smul_left] at h1
    change eucNorm gStar * eucSqNorm u = L * qMin at h1
    rw [← eucNorm_sq u, huNorm] at h1
    linarith
  have hStationaryU : (L * qMin) • u = ∑ i : Fin m, (pStar i * y i) • gradΦ u (x i) := by
    rw [← hNormVal, ← hgStarEq]
  -- Step 3: Rescale `θStar = c • u` with `c = qMin ^ (-(1 / L))` and construct dual `lam`
  let c : ℝ := qMin ^ (-(1 / L))
  have hcPos : 0 < c := Real.rpow_pos_of_pos hqMinPos _
  have hcPow : c ^ L = qMin⁻¹ := by
    dsimp only [c]
    rw [← Real.rpow_mul hqMinPos.le, show -(1 / L) * L = (-1 : ℝ) by field_simp [hL.ne'],
      Real.rpow_neg_one]
  let lam : Fin m → ℝ := fun i => (c ^ (2 - L) / (L * qMin)) * pStar i
  refine ⟨c, hcPos, lam, ?_⟩
  refine
    { primalFeasible := fun i => ?_
      dualNonneg := fun i => ?_
      compSlack := fun i => ?_
      stationarity := ?_ }
  · rw [hHom c u (x i) hcPos]
    calc (1 : ℝ) = qMin⁻¹ * qMin := (inv_mul_cancel₀ hqMinPos.ne').symm
      _ ≤ qMin⁻¹ * qU i := mul_le_mul_of_nonneg_left (hqMinLe i) (inv_pos.mpr hqMinPos).le
      _ = y i * (c ^ L * Φ u (x i)) := by dsimp only [qU]; rw [hcPow]; ring
  · exact mul_nonneg (div_nonneg (Real.rpow_nonneg hcPos.le _) (mul_pos hL hqMinPos).le)
      (hpStarNonneg i)
  · by_cases hEq : qU i = qMin
    · have hFeasEq : y i * Φ (c • u) (x i) - 1 = 0 := by
        rw [hHom c u (x i) hcPos]
        have h1 : y i * (c ^ L * Φ u (x i)) = c ^ L * qU i := by dsimp only [qU]; ring
        rw [h1, hEq, hcPow, inv_mul_cancel₀ hqMinPos.ne', sub_self]
      rw [hFeasEq, mul_zero]
    · have hLt : qMin < qU i := lt_of_le_of_ne (hqMinLe i) (Ne.symm hEq)
      have hLamZero : lam i = 0 := by
        dsimp only [lam]
        rw [hCompSlackP i hLt, mul_zero]
      rw [hLamZero, zero_mul]
  · have hGradScale : ∀ i : Fin m, gradΦ (c • u) (x i) = c ^ (L - 1) • gradΦ u (x i) :=
      fun i => lyuLi_grad_posHomogeneous hHom (x i) (fun z => hFDeriv z i) hcPos u
    simp_rw [hGradScale]
    have hCoeff : c ^ (2 - L) / (L * qMin) * c ^ (L - 1) = c / (L * qMin) := by
      have hPowAdd : c ^ (2 - L) * c ^ (L - 1) = c := by
        rw [← Real.rpow_add hcPos, show (2 - L) + (L - 1) = (1 : ℝ) by ring, Real.rpow_one]
      calc c ^ (2 - L) / (L * qMin) * c ^ (L - 1)
          = (c ^ (2 - L) * c ^ (L - 1)) / (L * qMin) := by ring
        _ = c / (L * qMin) := by rw [hPowAdd]
    calc c • u
        = (c / (L * qMin)) • ((L * qMin) • u) := by
          rw [smul_smul]
          have hDen : L * qMin ≠ 0 := (mul_pos hL hqMinPos).ne'
          field_simp [hDen]
      _ = (c / (L * qMin)) • ∑ i : Fin m, (pStar i * y i) • gradΦ u (x i) := by
          rw [hStationaryU]
      _ = ∑ i : Fin m, (lam i * y i) • (c ^ (L - 1) • gradΦ u (x i)) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, smul_smul]
          congr 1
          dsimp only [lam]
          calc c / (L * qMin) * (pStar i * y i)
              = (c / (L * qMin)) * pStar i * y i := by ring
            _ = (c ^ (2 - L) / (L * qMin) * c ^ (L - 1)) * pStar i * y i := by rw [hCoeff]
            _ = c ^ (2 - L) / (L * qMin) * pStar i * y i * c ^ (L - 1) := by ring

/-! ## 4. Nonconvex KKT Suboptimality Wall -/

/-- Two-neuron 2-homogeneous quadratic network `Φ(θ, z) = (θ₀ z₀)² + (θ₁ z₁)²`. -/
def lyuLi_witnessPhi (θ z : Fin 2 → ℝ) : ℝ :=
  (θ 0 * z 0) ^ 2 + (θ 1 * z 1) ^ 2

/-- Exact gradient of `lyuLi_witnessPhi (·) z` at `θ`. -/
def lyuLi_witnessGradPhi (θ z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![2 * z 0 ^ 2 * θ 0, 2 * z 1 ^ 2 * θ 1]

/-- Single training input `![1, 2]` with label `+1`. -/
def lyuLi_witnessX : Fin 1 → Fin 2 → ℝ :=
  ![![1, 2]]

/-- Single positive label `![1]`. -/
def lyuLi_witnessY : Fin 1 → ℝ :=
  ![1]

/-- Saddle / non-global KKT parameter vector `![1, 0]`. -/
def lyuLi_witnessThetaKKT : Fin 2 → ℝ :=
  ![1, 0]

/-- Dual multiplier `![1 / 2]` witnessing KKT stationarity at `![1, 0]`. -/
noncomputable def lyuLi_witnessLamKKT : Fin 1 → ℝ :=
  ![1 / 2]

/-- Strictly smaller-norm feasible parameter vector `![0, 1 / 2]`. -/
noncomputable def lyuLi_witnessThetaGlobal : Fin 2 → ℝ :=
  ![0, 1 / 2]

/-- `lyuLi_witnessPhi` is positive `2`-homogeneous. -/
theorem lyuLi_witnessPhi_posHomogeneous : lyuLi_IsPosHomogeneous 2 lyuLi_witnessPhi := by
  intro c θ z _
  unfold lyuLi_witnessPhi
  simp only [Pi.smul_apply, smul_eq_mul, Real.rpow_two]
  ring

/-- `lyuLi_witnessGradPhi` is the exact Fréchet gradient of `lyuLi_witnessPhi`. -/
theorem lyuLi_witnessPhi_hasFDerivAt (θ z : Fin 2 → ℝ) :
    HasFDerivAt (fun w => lyuLi_witnessPhi w z) (eucDotCLM (lyuLi_witnessGradPhi θ z)) θ := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have h0 : HasFDerivAt (fun w : Fin 2 → ℝ => (w 0 * z 0) ^ 2)
      ((2 * z 0 ^ 2 * θ 0) • p0) θ := by
    have hLin : HasFDerivAt (fun w : Fin 2 → ℝ => w 0 * z 0) (z 0 • p0) θ := by
      have hFun : (fun w : Fin 2 → ℝ => w 0 * z 0) = ⇑(z 0 • p0) := by
        funext w
        simp [p0, smul_eq_mul, mul_comm]
      rw [hFun]
      exact (z 0 • p0).hasFDerivAt
    convert hLin.pow 2 using 1
    ext h
    simp [p0, smul_eq_mul]
    ring
  have h1 : HasFDerivAt (fun w : Fin 2 → ℝ => (w 1 * z 1) ^ 2)
      ((2 * z 1 ^ 2 * θ 1) • p1) θ := by
    have hLin : HasFDerivAt (fun w : Fin 2 → ℝ => w 1 * z 1) (z 1 • p1) θ := by
      have hFun : (fun w : Fin 2 → ℝ => w 1 * z 1) = ⇑(z 1 • p1) := by
        funext w
        simp [p1, smul_eq_mul, mul_comm]
      rw [hFun]
      exact (z 1 • p1).hasFDerivAt
    convert hLin.pow 2 using 1
    ext h
    simp [p1, smul_eq_mul]
    ring
  convert h0.add h1 using 1
  ext h
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, p0, p1, eucDotCLM,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  unfold eucDot lyuLi_witnessGradPhi
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **Nonconvex KKT Suboptimality Wall (`lyuLi_nonconvex_kkt_not_global_max_margin_wall`):**
In a `2`-homogeneous network, KKT stationarity does NOT guarantee global minimum norm (nor global
max normalized margin): `![1, 0]` satisfies all four KKT conditions (`lyuLi_KKTConditions`) yet has
strictly larger norm (`1 > 1 / 2`) than the feasible point `![0, 1 / 2]`. -/
theorem lyuLi_nonconvex_kkt_not_global_max_margin_wall :
    (lyuLi_IsPosHomogeneous 2 lyuLi_witnessPhi ∧
      ∀ θ i, HasFDerivAt (fun w => lyuLi_witnessPhi w (lyuLi_witnessX i))
        (eucDotCLM (lyuLi_witnessGradPhi θ (lyuLi_witnessX i))) θ) ∧
    lyuLi_KKTConditions lyuLi_witnessPhi lyuLi_witnessGradPhi
      lyuLi_witnessX lyuLi_witnessY lyuLi_witnessThetaKKT lyuLi_witnessLamKKT ∧
    ((∀ i : Fin 1, 1 ≤ lyuLi_witnessY i * lyuLi_witnessPhi lyuLi_witnessThetaGlobal (lyuLi_witnessX i)) ∧
      eucNorm lyuLi_witnessThetaGlobal < eucNorm lyuLi_witnessThetaKKT) := by
  refine ⟨⟨lyuLi_witnessPhi_posHomogeneous, fun θ i => lyuLi_witnessPhi_hasFDerivAt θ _⟩, ?_, ?_⟩
  · refine
      { primalFeasible := fun i => ?_
        dualNonneg := fun i => ?_
        compSlack := fun i => ?_
        stationarity := ?_ }
    · fin_cases i
      simp [lyuLi_witnessPhi, lyuLi_witnessThetaKKT, lyuLi_witnessX, lyuLi_witnessY]
    · fin_cases i
      norm_num [lyuLi_witnessLamKKT]
    · fin_cases i
      norm_num [lyuLi_witnessLamKKT, lyuLi_witnessY, lyuLi_witnessPhi,
        lyuLi_witnessThetaKKT, lyuLi_witnessX]
    · ext j
      fin_cases j
      · simp [lyuLi_witnessThetaKKT, lyuLi_witnessLamKKT, lyuLi_witnessY,
          lyuLi_witnessGradPhi, lyuLi_witnessX]
      · simp [lyuLi_witnessThetaKKT, lyuLi_witnessLamKKT, lyuLi_witnessY,
          lyuLi_witnessGradPhi, lyuLi_witnessX]
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      norm_num [lyuLi_witnessY, lyuLi_witnessPhi, lyuLi_witnessThetaGlobal, lyuLi_witnessX]
    · have hNormG : eucNorm lyuLi_witnessThetaGlobal = 1 / 2 := by
        unfold eucNorm eucSqNorm eucDot lyuLi_witnessThetaGlobal
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      have hNormK : eucNorm lyuLi_witnessThetaKKT = 1 := by
        unfold eucNorm eucSqNorm eucDot lyuLi_witnessThetaKKT
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      linarith

end StatisticalLearningBounds.HomogeneousKKTImplicitBias
