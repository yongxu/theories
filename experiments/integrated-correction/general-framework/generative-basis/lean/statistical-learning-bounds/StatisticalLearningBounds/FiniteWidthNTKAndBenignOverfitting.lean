import InfiniteDimOperational.HighDimProbAndSmoothing
import RealDynamics.FrobeniusResidual
import StatisticalLearningBounds.ImplicitBias
import StatisticalLearningBounds.VCRademacher
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Finite-Width Matrix Concentration, NTK Stability & Generalization, and Benign Overfitting (`StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting`)

SLB4 formalization connecting high-dimensional Hoeffding matrix concentration, Weyl stability,
finite-width Neural Tangent Kernel (NTK) gradient-descent convergence and nonasymptotic
generalization, and the Bartlett–Long–Lugosi–Tsigler (2020) benign-overfitting phase boundary.

## Main Results

1. **Symmetric Matrix Concentration (`matrixConc_frob_hoeffding_tail`, `matrixConc_sphere_net_operator_tail`):**
   - `matrixConc_frob_hoeffding_tail`: finite-width `n × n` random symmetric Gram concentration
     via entrywise `InfiniteDimOperational.hoeffding_sample_mean_two_sided_tail` and
     `‖M‖_op ≤ ‖M‖_F`, giving `O(B * n * √(log(n² / δ) / w))`.
   - `matrixConc_sphere_net_operator_tail`: `1/4`-net operator-norm inequality
     `‖M‖_op ≤ 2 * sup_{u ∈ N} |uᵀ M u|` via symmetric polarization + scalar Hoeffding union
     bound over `N`.

2. **Weyl Stability & Finite-Width NTK Initialization (`ntk_finite_width_gram_init_concentration`):**
   - `ntk_weyl_lambdaMin_stability`: `λ_min(K₀) ≥ λ_min(K_∞) - ‖K₀ - K_∞‖_op`.
   - `ntk_finite_width_gram_init_concentration`: explicit finite-width threshold
     `w ≥ 8 * n² * B² * log(2 * n² / δ) / lam0²` ensuring `λ_min(K₀) ≥ lam0 / 2` with probability
     at least `1 - δ`.

3. **Finite-Width NTK Trajectory Stability & Generalization (`ntk_finite_width_trajectory_stability_and_convergence`, `ntk_finite_width_nonasymptotic_generalization`):**
   - `ntk_finite_width_trajectory_stability_and_convergence`: under local Jacobian Lipschitz
     perturbation and an explicit finite-width threshold, finite-width GD converges exponentially
     `‖f(w_t) - y‖ ≤ (1 - η * lam0 / 4)^t * ‖f(w₀) - y‖` with `O(1 / √w)` coordinate weight drift.
   - `ntk_finite_width_nonasymptotic_generalization`: Arora–Du–Hu–Li–Wang (2019) style
     finite-width generalization bound `O(√(B_rkhs / n) + poly / √w + √(log(1 / δ) / n))`
     joining Ledoux–Talagrand contraction, `ℓ₂`-ball Rademacher complexity, compactness `ε`-nets,
     and McDiarmid concentration.

4. **Benign Overfitting & Small Effective Rank Wall (`benignOverfitting_minNorm_excess_risk_decomp`, `benignOverfitting_small_effective_rank_wall`):**
   - `benignOverfitting_minNorm_excess_risk_decomp`: exact bias-variance decomposition for
     minimum-norm interpolation on diagonal covariance `Σ = diag(λ_j)`, linked to
     `StatisticalLearningBounds.ImplicitBias.min_norm_interpolant_iff_in_span`.
   - `benignOverfitting_vanishing_variance_upper_bound`: upper bound showing vanishing variance
     `O(k / n + n / R_k(Σ))` when `k ≪ n` and `R_k(Σ) ≫ n`.
   - `benignOverfitting_small_effective_rank_wall`: non-vanishing `Ω(σ²)` variance lower bound
     when `R_k(Σ) = O(n)` together with an explicit constructive witness family.
-/

namespace StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting

open MeasureTheory ProbabilityTheory PassThrough InfiniteDimOperational
open StatisticalLearningBounds.ImplicitBias StatisticalLearningBounds.VCRademacher
open ProbabilisticLearning.Agnostic
open scoped BigOperators ENNReal NNReal
open Classical

/-! ## 1. Symmetric Matrix Operator Norm, Frobenius Concentration, & 1/4-Net Bound -/

/-- Symmetry predicate for an `n × n` real matrix `Fin n → Fin n → ℝ`. -/
def matrixConc_IsSymm {n : ℕ} (M : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, M i j = M j i

/-- Operator norm `‖M‖_op = sup_{‖u‖₂ ≤ 1} ‖M u‖₂` on `Fin n → Fin n → ℝ`. -/
noncomputable def matrixConc_opNorm {n : ℕ} (M : Fin n → Fin n → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ u : Fin n → ℝ, eucNorm u ≤ 1 ∧ r = eucNorm (matVec M u) }

/-- Addition of `matVec`. -/
theorem matrixConc_matVec_add {n : ℕ} (M : Fin n → Fin n → ℝ) (x y : Fin n → ℝ) :
    matVec M (x + y) = matVec M x + matVec M y := by
  funext i
  simp [matVec, eucDot_add_right]

/-- Scalar multiplication of `matVec`. -/
theorem matrixConc_matVec_smul {n : ℕ} (M : Fin n → Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) :
    matVec M (c • x) = c • matVec M x := by
  funext i
  simp [matVec, eucDot_smul_right]

/-- Linear combination of matrices under `matVec`: `(A - B) *ᵥ x = A *ᵥ x - B *ᵥ x`. -/
theorem matrixConc_matVec_sub_mat {n : ℕ} (A B : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    matVec (fun i j => A i j - B i j) x = matVec A x - matVec B x := by
  funext i
  unfold matVec matRow eucDot
  simp only [Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Bilinear symmetry of `eucDot u (matVec M v)` when `M` is symmetric. -/
theorem matrixConc_eucDot_matVec_symm {n : ℕ} {M : Fin n → Fin n → ℝ}
    (hSymm : matrixConc_IsSymm M) (u v : Fin n → ℝ) :
    eucDot u (matVec M v) = eucDot v (matVec M u) := by
  unfold eucDot matVec matRow
  calc ∑ i : Fin n, u i * ∑ j : Fin n, M i j * v j
      = ∑ i : Fin n, ∑ j : Fin n, u i * M i j * v j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin n, ∑ i : Fin n, u i * M i j * v j := Finset.sum_comm
    _ = ∑ j : Fin n, v j * ∑ i : Fin n, M j i * u i := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [hSymm i j]; ring

/-- Nonemptiness of the unit-ball image defining `matrixConc_opNorm`. -/
theorem matrixConc_opNorm_set_nonempty {n : ℕ} (M : Fin n → Fin n → ℝ) :
    { r : ℝ | ∃ u : Fin n → ℝ, eucNorm u ≤ 1 ∧ r = eucNorm (matVec M u) }.Nonempty := by
  refine ⟨0, 0, by simp [eucNorm_zero], ?_⟩
  have hz : matVec M 0 = 0 := by
    funext i
    simp [matVec, eucDot_zero_right]
  rw [hz, eucNorm_zero]

/-- Upper boundedness of the unit-ball image defining `matrixConc_opNorm` by `frobNorm M`. -/
theorem matrixConc_opNorm_bddAbove {n : ℕ} (M : Fin n → Fin n → ℝ) :
    BddAbove { r : ℝ | ∃ u : Fin n → ℝ, eucNorm u ≤ 1 ∧ r = eucNorm (matVec M u) } := by
  refine ⟨frobNorm M, ?_⟩
  rintro r ⟨u, hu, rfl⟩
  calc eucNorm (matVec M u) ≤ frobNorm M * eucNorm u := matVec_eucNorm_le_frobNorm_mul M u
    _ ≤ frobNorm M * 1 := mul_le_mul_of_nonneg_left hu (frobNorm_nonneg M)
    _ = frobNorm M := mul_one _

/-- Nonnegativity of `matrixConc_opNorm M`. -/
theorem matrixConc_opNorm_nonneg {n : ℕ} (M : Fin n → Fin n → ℝ) :
    0 ≤ matrixConc_opNorm M := by
  have hMem : (0 : ℝ) ∈ { r : ℝ | ∃ u : Fin n → ℝ, eucNorm u ≤ 1 ∧ r = eucNorm (matVec M u) } := by
    refine ⟨0, by simp [eucNorm_zero], ?_⟩
    have hz : matVec M 0 = 0 := by
      funext i
      simp [matVec, eucDot_zero_right]
    rw [hz, eucNorm_zero]
  exact le_csSup (matrixConc_opNorm_bddAbove M) hMem

/-- Fundamental operator-Frobenius bound `‖M‖_op ≤ ‖M‖_F`. -/
theorem matrixConc_opNorm_le_frobNorm {n : ℕ} (M : Fin n → Fin n → ℝ) :
    matrixConc_opNorm M ≤ frobNorm M := by
  refine csSup_le (matrixConc_opNorm_set_nonempty M) ?_
  rintro r ⟨u, hu, rfl⟩
  calc eucNorm (matVec M u) ≤ frobNorm M * eucNorm u := matVec_eucNorm_le_frobNorm_mul M u
    _ ≤ frobNorm M * 1 := mul_le_mul_of_nonneg_left hu (frobNorm_nonneg M)
    _ = frobNorm M := mul_one _

/-- Operator norm action bound `‖M u‖₂ ≤ ‖M‖_op * ‖u‖₂` for all `u : Fin n → ℝ`. -/
theorem matrixConc_eucNorm_matVec_le {n : ℕ} (M : Fin n → Fin n → ℝ) (u : Fin n → ℝ) :
    eucNorm (matVec M u) ≤ matrixConc_opNorm M * eucNorm u := by
  by_cases hu : u = 0
  · subst hu
    have hz : matVec M 0 = 0 := by
      funext i
      simp [matVec, eucDot_zero_right]
    rw [hz, eucNorm_zero, mul_zero]
  · have huPos : 0 < eucNorm u := eucNorm_pos_of_ne_zero hu
    let v : Fin n → ℝ := (eucNorm u)⁻¹ • u
    have hvNorm : eucNorm v = 1 := by
      dsimp only [v]
      rw [eucNorm_smul, abs_of_pos (inv_pos.mpr huPos), inv_mul_cancel₀ huPos.ne']
    have hvMem : eucNorm (matVec M v) ∈
        { r : ℝ | ∃ w : Fin n → ℝ, eucNorm w ≤ 1 ∧ r = eucNorm (matVec M w) } :=
      ⟨v, hvNorm.le, rfl⟩
    have hvLe : eucNorm (matVec M v) ≤ matrixConc_opNorm M :=
      le_csSup (matrixConc_opNorm_bddAbove M) hvMem
    have hEq : matVec M u = (eucNorm u) • matVec M v := by
      dsimp only [v]
      rw [matrixConc_matVec_smul, smul_smul, mul_inv_cancel₀ huPos.ne', one_smul]
    rw [hEq, eucNorm_smul, abs_of_pos huPos]
    have hMul := mul_le_mul_of_nonneg_left hvLe huPos.le
    linarith

/-- Quadratic form bound `|uᵀ M u| ≤ ‖M‖_op * ‖u‖₂²`. -/
theorem matrixConc_abs_quad_le_opNorm {n : ℕ} (M : Fin n → Fin n → ℝ) (u : Fin n → ℝ) :
    |eucDot u (matVec M u)| ≤ matrixConc_opNorm M * eucSqNorm u := by
  calc |eucDot u (matVec M u)|
      ≤ eucNorm u * eucNorm (matVec M u) := abs_eucDot_le_mul_eucNorm u (matVec M u)
    _ ≤ eucNorm u * (matrixConc_opNorm M * eucNorm u) :=
        mul_le_mul_of_nonneg_left (matrixConc_eucNorm_matVec_le M u) (eucNorm_nonneg u)
    _ = matrixConc_opNorm M * (eucNorm u) ^ 2 := by ring
    _ = matrixConc_opNorm M * eucSqNorm u := by rw [eucNorm_sq]

/-- Triangle inequality for `matrixConc_opNorm` under matrix subtraction. -/
theorem matrixConc_opNorm_sub_le {n : ℕ} (A B : Fin n → Fin n → ℝ) :
    matrixConc_opNorm (fun i j => A i j - B i j) ≤ matrixConc_opNorm A + matrixConc_opNorm B := by
  refine csSup_le (matrixConc_opNorm_set_nonempty _) ?_
  rintro r ⟨u, hu, rfl⟩
  rw [matrixConc_matVec_sub_mat]
  calc eucNorm (matVec A u - matVec B u)
      ≤ eucNorm (matVec A u) + eucNorm (matVec B u) := eucNorm_sub_le _ _
    _ ≤ matrixConc_opNorm A * eucNorm u + matrixConc_opNorm B * eucNorm u :=
        add_le_add (matrixConc_eucNorm_matVec_le A u) (matrixConc_eucNorm_matVec_le B u)
    _ = (matrixConc_opNorm A + matrixConc_opNorm B) * eucNorm u := by ring
    _ ≤ (matrixConc_opNorm A + matrixConc_opNorm B) * 1 :=
        mul_le_mul_of_nonneg_left hu
          (add_nonneg (matrixConc_opNorm_nonneg A) (matrixConc_opNorm_nonneg B))
    _ = matrixConc_opNorm A + matrixConc_opNorm B := mul_one _

/-- Sample-mean difference `((w : ℝ)⁻¹ * ∑ k, A k ω i j) - ((w : ℝ)⁻¹ * ∑ k, ∫ ω', A k ω' i j ∂μ)`. -/
noncomputable def matrixConc_sampleMeanDiff {w n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Fin w → Ω → Fin n → Fin n → ℝ) (ω : Ω) (i j : Fin n) : ℝ :=
  (w : ℝ)⁻¹ * ∑ k : Fin w, (A k ω i j - μ[fun ω' => A k ω' i j])

/-- Exponential tail for finite-width `n × n` matrix sample mean in operator norm via
entrywise `hoeffding_sample_mean_two_sided_tail` and `‖M‖_op ≤ ‖M‖_F`. -/
theorem matrixConc_frob_hoeffding_exp_tail {w n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (A : Fin w → Ω → Fin n → Fin n → ℝ) (hIndep : iIndepFun A μ)
    {B : ℝ} (hBPos : 0 < B)
    (hMeas : ∀ k, AEMeasurable (A k) μ)
    (hBound : ∀ (k : Fin w) (i j : Fin n), ∀ᵐ ω ∂μ, A k ω i j ∈ Set.Icc (-B) B)
    {ε : ℝ} (hεPos : 0 < ε) :
    μ {ω | ε ≤ matrixConc_opNorm (matrixConc_sampleMeanDiff μ A ω)} ≤
      ENNReal.ofReal (2 * (n : ℝ) ^ 2 *
        Real.exp (- (w : ℝ) * ε ^ 2 / (2 * (n : ℝ) ^ 2 * B ^ 2))) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSub : {ω | ε ≤ matrixConc_opNorm (matrixConc_sampleMeanDiff μ A ω)} ⊆
      ⋃ p : Fin n × Fin n, {ω | ε / (n : ℝ) ≤ |matrixConc_sampleMeanDiff μ A ω p.1 p.2|} := by
    intro ω hω
    by_contra hNot
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_le] at hNot
    have hFrobSq : frobSqNorm (matrixConc_sampleMeanDiff μ A ω) < ε ^ 2 := by
      unfold frobSqNorm eucSqNorm eucDot matRow
      have hTermLt : ∀ i j : Fin n,
          (matrixConc_sampleMeanDiff μ A ω i j) ^ 2 < (ε / (n : ℝ)) ^ 2 := by
        intro i j
        have hAbs := hNot (i, j)
        have hSq : (matrixConc_sampleMeanDiff μ A ω i j) ^ 2 =
            |matrixConc_sampleMeanDiff μ A ω i j| ^ 2 := (sq_abs _).symm
        rw [hSq]
        exact sq_lt_sq' (by linarith [abs_nonneg (matrixConc_sampleMeanDiff μ A ω i j)]) hAbs
      have hSumLt : ∑ p : Fin n × Fin n,
          matrixConc_sampleMeanDiff μ A ω p.1 p.2 * matrixConc_sampleMeanDiff μ A ω p.1 p.2 <
          ∑ _p : Fin n × Fin n, (ε / (n : ℝ)) ^ 2 := by
        refine Finset.sum_lt_sum (fun p _ => ?_) ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _, ?_⟩
        · have h1 := hTermLt p.1 p.2
          rw [sq] at h1
          exact h1.le
        · have h1 := hTermLt ⟨0, hn⟩ ⟨0, hn⟩
          rwa [sq] at h1
      have hProd :
          (∑ i : Fin n, ∑ j : Fin n,
            matrixConc_sampleMeanDiff μ A ω i j * matrixConc_sampleMeanDiff μ A ω i j) =
          ∑ p : Fin n × Fin n,
            matrixConc_sampleMeanDiff μ A ω p.1 p.2 * matrixConc_sampleMeanDiff μ A ω p.1 p.2 :=
        (Fintype.sum_prod_type (fun p : Fin n × Fin n =>
          matrixConc_sampleMeanDiff μ A ω p.1 p.2 * matrixConc_sampleMeanDiff μ A ω p.1 p.2)).symm
      rw [hProd]
      refine lt_of_lt_of_eq hSumLt ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp [hnPos.ne']
    have hFrobLt : frobNorm (matrixConc_sampleMeanDiff μ A ω) < ε := by
      unfold frobNorm
      rw [← Real.sqrt_sq hεPos.le]
      exact Real.sqrt_lt_sqrt (frobSqNorm_nonneg _) hFrobSq
    have hOpLe := matrixConc_opNorm_le_frobNorm (matrixConc_sampleMeanDiff μ A ω)
    change ε ≤ matrixConc_opNorm (matrixConc_sampleMeanDiff μ A ω) at hω
    linarith
  have hEntryTail : ∀ p : Fin n × Fin n,
      μ {ω | ε / (n : ℝ) ≤ |matrixConc_sampleMeanDiff μ A ω p.1 p.2|} ≤
        2 * ENNReal.ofReal (Real.exp (- (w : ℝ) * ε ^ 2 / (2 * (n : ℝ) ^ 2 * B ^ 2))) := by
    intro p
    let evalP : (Fin n → Fin n → ℝ) → ℝ := fun M => M p.1 p.2
    have hEvalMeas : Measurable evalP := (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    have hIndepP : iIndepFun (fun k ω => A k ω p.1 p.2) μ :=
      hIndep.comp (fun _ => evalP) (fun _ => hEvalMeas)
    have hMeasP : ∀ k : Fin w, AEMeasurable (fun ω => A k ω p.1 p.2) μ := fun k =>
      hEvalMeas.comp_aemeasurable (hMeas k)
    have hBoundP : ∀ k : Fin w, ∀ᵐ ω ∂μ, A k ω p.1 p.2 ∈ Set.Icc (-B) B := fun k =>
      hBound k p.1 p.2
    have hTail := hoeffding_sample_mean_two_sided_tail hw hIndepP (by linarith : -B < B)
      hMeasP hBoundP (div_nonneg hεPos.le hnPos.le)
    have hExpEq :
        -2 * (w : ℝ) * (ε / (n : ℝ)) ^ 2 / (B - -B) ^ 2 =
          - (w : ℝ) * ε ^ 2 / (2 * (n : ℝ) ^ 2 * B ^ 2) := by
      field_simp [hnPos.ne', hBPos.ne']
      ring
    simpa only [matrixConc_sampleMeanDiff, hExpEq] using hTail
  have hUnion :
      μ (⋃ p : Fin n × Fin n, {ω | ε / (n : ℝ) ≤ |matrixConc_sampleMeanDiff μ A ω p.1 p.2|}) ≤
        ∑ p : Fin n × Fin n,
          2 * ENNReal.ofReal (Real.exp (- (w : ℝ) * ε ^ 2 / (2 * (n : ℝ) ^ 2 * B ^ 2))) := by
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    exact Finset.sum_le_sum fun p _ => hEntryTail p
  have hSumEq :
      (∑ _p : Fin n × Fin n,
        2 * ENNReal.ofReal (Real.exp (- (w : ℝ) * ε ^ 2 / (2 * (n : ℝ) ^ 2 * B ^ 2)))) =
      ENNReal.ofReal (2 * (n : ℝ) ^ 2 *
        Real.exp (- (w : ℝ) * ε ^ 2 / (2 * (n : ℝ) ^ 2 * B ^ 2))) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    have hExpNN : 0 ≤ Real.exp (- (w : ℝ) * ε ^ 2 / (2 * (n : ℝ) ^ 2 * B ^ 2)) :=
      (Real.exp_pos _).le
    rw [← mul_assoc, ← ENNReal.ofReal_natCast (n * n), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    ring
  exact (measure_mono hSub).trans (hUnion.trans (le_of_eq hSumEq))

/-- **Finite-Width Matrix Concentration (`matrixConc_frob_hoeffding_tail`):**
For `n ≥ 1`, `w ≥ 1`, independent entrywise `[-B, B]`-bounded matrices `A_k`, and `δ ∈ (0, 1]`,
the sample-mean operator-norm deviation exceeds `B * n * √(2 * log(2 * n² / δ) / w)` with
probability at most `δ`. -/
theorem matrixConc_frob_hoeffding_tail {w n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (A : Fin w → Ω → Fin n → Fin n → ℝ) (hIndep : iIndepFun A μ)
    {B δ : ℝ} (hBPos : 0 < B) (hδPos : 0 < δ) (hδLe : δ ≤ 1)
    (hMeas : ∀ k, AEMeasurable (A k) μ)
    (hBound : ∀ (k : Fin w) (i j : Fin n), ∀ᵐ ω ∂μ, A k ω i j ∈ Set.Icc (-B) B) :
    μ {ω | B * (n : ℝ) * Real.sqrt (2 * Real.log (2 * (n : ℝ) ^ 2 / δ) / (w : ℝ)) ≤
        matrixConc_opNorm (matrixConc_sampleMeanDiff μ A ω)} ≤ ENNReal.ofReal δ := by
  have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  haveI : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hwPos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hArgGt1 : 1 < 2 * (n : ℝ) ^ 2 / δ := by
    have hNum : 2 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    rw [one_lt_div hδPos]
    linarith
  have hLogPos : 0 < Real.log (2 * (n : ℝ) ^ 2 / δ) := Real.log_pos hArgGt1
  let ε : ℝ := B * (n : ℝ) * Real.sqrt (2 * Real.log (2 * (n : ℝ) ^ 2 / δ) / (w : ℝ))
  have hεPos : 0 < ε := by
    dsimp only [ε]
    exact mul_pos (mul_pos hBPos (by linarith)) (Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) hLogPos) hwPos))
  have hTail := matrixConc_frob_hoeffding_exp_tail hn hw A hIndep hBPos hMeas hBound hεPos
  refine hTail.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have hSq : ε ^ 2 = B ^ 2 * (n : ℝ) ^ 2 * (2 * Real.log (2 * (n : ℝ) ^ 2 / δ) / (w : ℝ)) := by
    dsimp only [ε]
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hLogPos.le) hwPos.le)]
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hExpArg :
      - (w : ℝ) * ε ^ 2 / (2 * (n : ℝ) ^ 2 * B ^ 2) = - Real.log (2 * (n : ℝ) ^ 2 / δ) := by
    rw [hSq]
    field_simp [hwPos.ne', hnPos.ne', hBPos.ne']
  rw [hExpArg, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp [hnPos.ne', hδPos.ne']

/-- Explicit `1/4`-net on the Euclidean unit sphere `S^{n-1} ⊆ Fin n → ℝ`. -/
structure matrixConc_QuarterNet (n : ℕ) where
  pts : Finset (Fin n → ℝ)
  nonempty : pts.Nonempty
  norm_le_one : ∀ u ∈ pts, eucNorm u ≤ 1
  covers : ∀ v : Fin n → ℝ, eucNorm v = 1 → ∃ u ∈ pts, eucNorm (v - u) ≤ 1 / 4

/-- Polarization identity for symmetric matrices `4 * yᵀ M x = (x + y)ᵀ M (x + y) - (x - y)ᵀ M (x - y)`. -/
theorem matrixConc_polarization {n : ℕ} {M : Fin n → Fin n → ℝ}
    (hSymm : matrixConc_IsSymm M) (x y : Fin n → ℝ) :
    4 * eucDot y (matVec M x) =
      eucDot (x + y) (matVec M (x + y)) - eucDot (x - y) (matVec M (x - y)) := by
  rw [matrixConc_matVec_add, ← matVec_sub,
    eucDot_add_left, eucDot_add_right, eucDot_add_right,
    eucDot_sub_left, eucDot_sub_right, eucDot_sub_right,
    matrixConc_eucDot_matVec_symm hSymm x y]
  ring

/-- Deterministic `1/4`-net operator-norm inequality `‖M‖_op ≤ 2 * sup_{u ∈ N} |uᵀ M u|`
for any symmetric matrix `M` (proved via polarization without spectral theorem). -/
theorem matrixConc_opNorm_le_two_mul_quarterNet {n : ℕ} {M : Fin n → Fin n → ℝ}
    (hSymm : matrixConc_IsSymm M) (N : matrixConc_QuarterNet n) :
    matrixConc_opNorm M ≤ 2 * N.pts.sup' N.nonempty (fun u => |eucDot u (matVec M u)|) := by
  let supN : ℝ := N.pts.sup' N.nonempty (fun u => |eucDot u (matVec M u)|)
  have hSupN_nonneg : 0 ≤ supN := by
    obtain ⟨u₀, hu₀⟩ := N.nonempty
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun u => |eucDot u (matVec M u)|) hu₀)
  by_cases hn : n = 0
  · subst hn
    have hOp0 : matrixConc_opNorm M = 0 := by
      refine le_antisymm ?_ (matrixConc_opNorm_nonneg M)
      refine csSup_le (matrixConc_opNorm_set_nonempty M) ?_
      rintro r ⟨u, _, rfl⟩
      have hu0 : u = 0 := Subsingleton.elim u 0
      subst hu0
      have hz : matVec M 0 = 0 := by
        funext i
        exact Fin.elim0 i
      rw [hz, eucNorm_zero]
    rw [hOp0]
    linarith
  · have hnPos : 1 ≤ n := Nat.pos_of_ne_zero hn
    let e₀ : Fin n → ℝ := fun i => if i.val = 0 then 1 else 0
    have he₀Norm : eucNorm e₀ = 1 := by
      have hSq : eucSqNorm e₀ = 1 := by
        unfold eucSqNorm eucDot e₀
        rw [Finset.sum_eq_single ⟨0, hnPos⟩]
        · simp
        · intro b _ hb
          have hVal : b.val ≠ 0 := fun h0 => hb (Fin.ext h0)
          simp [hVal]
        · intro hMem
          exact absurd (Finset.mem_univ _) hMem
      unfold eucNorm
      rw [hSq, Real.sqrt_one]
    let QSet : Set ℝ := { r : ℝ | ∃ v : Fin n → ℝ, eucNorm v = 1 ∧ r = |eucDot v (matVec M v)| }
    have hQNonempty : QSet.Nonempty := ⟨|eucDot e₀ (matVec M e₀)|, e₀, he₀Norm, rfl⟩
    have hQBdd : BddAbove QSet := by
      refine ⟨frobNorm M, ?_⟩
      rintro r ⟨v, hv, rfl⟩
      calc |eucDot v (matVec M v)|
          ≤ eucNorm v * eucNorm (matVec M v) := abs_eucDot_le_mul_eucNorm v (matVec M v)
        _ ≤ eucNorm v * (frobNorm M * eucNorm v) :=
            mul_le_mul_of_nonneg_left (matVec_eucNorm_le_frobNorm_mul M v) (eucNorm_nonneg v)
        _ = frobNorm M := by rw [hv]; ring
    let Q : ℝ := sSup QSet
    have hQNonneg : 0 ≤ Q := le_trans (abs_nonneg _) (le_csSup hQBdd ⟨e₀, he₀Norm, rfl⟩)
    have hQuadScale : ∀ z : Fin n → ℝ, |eucDot z (matVec M z)| ≤ Q * eucSqNorm z := by
      intro z
      by_cases hz : z = 0
      · subst hz
        simp [eucDot_zero_left, eucSqNorm_zero]
      · have hzPos : 0 < eucNorm z := eucNorm_pos_of_ne_zero hz
        let w : Fin n → ℝ := (eucNorm z)⁻¹ • z
        have hwNorm : eucNorm w = 1 := by
          dsimp only [w]
          rw [eucNorm_smul, abs_of_pos (inv_pos.mpr hzPos), inv_mul_cancel₀ hzPos.ne']
        have hwLe : |eucDot w (matVec M w)| ≤ Q := le_csSup hQBdd ⟨w, hwNorm, rfl⟩
        have hzEq : z = (eucNorm z) • w := by
          dsimp only [w]
          rw [smul_smul, mul_inv_cancel₀ hzPos.ne', one_smul]
        rw [hzEq, matrixConc_matVec_smul, eucDot_smul_left, eucDot_smul_right,
          abs_mul, abs_mul, abs_of_pos hzPos, eucSqNorm_smul,
          show eucSqNorm w = 1 by rw [← eucNorm_sq, hwNorm, one_pow]]
        nlinarith [sq_nonneg (eucNorm z)]
    have hOpLeQ : matrixConc_opNorm M ≤ Q := by
      refine csSup_le (matrixConc_opNorm_set_nonempty M) ?_
      rintro r ⟨u, huLe, rfl⟩
      by_cases hu0 : u = 0
      · subst hu0
        have hz : matVec M 0 = 0 := by
          funext i
          simp [matVec, eucDot_zero_right]
        rw [hz, eucNorm_zero]
        exact hQNonneg
      · have huPos : 0 < eucNorm u := eucNorm_pos_of_ne_zero hu0
        let x : Fin n → ℝ := (eucNorm u)⁻¹ • u
        have hxNorm : eucNorm x = 1 := by
          dsimp only [x]
          rw [eucNorm_smul, abs_of_pos (inv_pos.mpr huPos), inv_mul_cancel₀ huPos.ne']
        by_cases hMx : matVec M x = 0
        · have hMu : matVec M u = 0 := by
            have hEq : u = (eucNorm u) • x := by
              dsimp only [x]
              rw [smul_smul, mul_inv_cancel₀ huPos.ne', one_smul]
            rw [hEq, matrixConc_matVec_smul, hMx, smul_zero]
          rw [hMu, eucNorm_zero]
          exact hQNonneg
        · have hMxPos : 0 < eucNorm (matVec M x) := eucNorm_pos_of_ne_zero hMx
          let y : Fin n → ℝ := (eucNorm (matVec M x))⁻¹ • matVec M x
          have hyNorm : eucNorm y = 1 := by
            dsimp only [y]
            rw [eucNorm_smul, abs_of_pos (inv_pos.mpr hMxPos), inv_mul_cancel₀ hMxPos.ne']
          have hPol := matrixConc_polarization hSymm x y
          have hDotEq : eucDot y (matVec M x) = eucNorm (matVec M x) := by
            dsimp only [y]
            rw [eucDot_smul_left, show eucDot (matVec M x) (matVec M x) = eucSqNorm (matVec M x) from rfl,
              ← eucNorm_sq]
            field_simp [hMxPos.ne']
          have hPolLe : 4 * eucNorm (matVec M x) ≤ Q * (eucSqNorm (x + y) + eucSqNorm (x - y)) := by
            rw [← hDotEq]
            have hAbs1 : |eucDot (x + y) (matVec M (x + y)) - eucDot (x - y) (matVec M (x - y))| ≤
                |eucDot (x + y) (matVec M (x + y))| + |eucDot (x - y) (matVec M (x - y))| :=
              abs_sub _ _
            have hFourEq : 4 * eucDot y (matVec M x) ≤
                |eucDot (x + y) (matVec M (x + y))| + |eucDot (x - y) (matVec M (x - y))| := by
              have h1 : 4 * eucDot y (matVec M x) ≤ |4 * eucDot y (matVec M x)| := le_abs_self _
              conv_rhs at h1 => rw [hPol]
              exact h1.trans hAbs1
            have hQ1 := hQuadScale (x + y)
            have hQ2 := hQuadScale (x - y)
            linarith
          have hParallelogram : eucSqNorm (x + y) + eucSqNorm (x - y) = 4 := by
            rw [eucSqNorm_add, eucSqNorm_sub, ← eucNorm_sq x, ← eucNorm_sq y, hxNorm, hyNorm]
            ring
          rw [hParallelogram] at hPolLe
          have hMxLeQ : eucNorm (matVec M x) ≤ Q := by linarith
          have hEq : matVec M u = (eucNorm u) • matVec M x := by
            dsimp only [x]
            rw [matrixConc_matVec_smul, smul_smul, mul_inv_cancel₀ huPos.ne', one_smul]
          rw [hEq, eucNorm_smul, abs_of_pos huPos]
          calc eucNorm u * eucNorm (matVec M x)
              ≤ 1 * Q := mul_le_mul huLe hMxLeQ (eucNorm_nonneg _) zero_le_one
            _ = Q := one_mul _
    have hQLeNet : Q ≤ supN + (1 / 2 : ℝ) * matrixConc_opNorm M := by
      refine csSup_le hQNonempty ?_
      rintro r ⟨v, hv, rfl⟩
      obtain ⟨u, huMem, hvu⟩ := N.covers v hv
      have huLe1 : eucNorm u ≤ 1 := N.norm_le_one u huMem
      have hDecomp : eucDot v (matVec M v) - eucDot u (matVec M u) =
          eucDot (v - u) (matVec M v) + eucDot u (matVec M (v - u)) := by
        rw [eucDot_sub_left, ← matVec_sub, eucDot_sub_right,
          matrixConc_eucDot_matVec_symm hSymm u v]
        ring
      have hTerm1 : |eucDot (v - u) (matVec M v)| ≤ (1 / 4 : ℝ) * matrixConc_opNorm M := by
        calc |eucDot (v - u) (matVec M v)|
            ≤ eucNorm (v - u) * eucNorm (matVec M v) := abs_eucDot_le_mul_eucNorm _ _
          _ ≤ (1 / 4 : ℝ) * (matrixConc_opNorm M * eucNorm v) :=
              mul_le_mul hvu (matrixConc_eucNorm_matVec_le M v) (eucNorm_nonneg _) (by norm_num)
          _ = (1 / 4 : ℝ) * matrixConc_opNorm M := by rw [hv, mul_one]
      have hTerm2 : |eucDot u (matVec M (v - u))| ≤ (1 / 4 : ℝ) * matrixConc_opNorm M := by
        calc |eucDot u (matVec M (v - u))|
            ≤ eucNorm u * eucNorm (matVec M (v - u)) := abs_eucDot_le_mul_eucNorm _ _
          _ ≤ 1 * (matrixConc_opNorm M * eucNorm (v - u)) :=
              mul_le_mul huLe1 (matrixConc_eucNorm_matVec_le M (v - u)) (eucNorm_nonneg _) zero_le_one
          _ ≤ 1 * (matrixConc_opNorm M * (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hvu (matrixConc_opNorm_nonneg M)) zero_le_one
          _ = (1 / 4 : ℝ) * matrixConc_opNorm M := by ring
      have huSup : |eucDot u (matVec M u)| ≤ supN :=
        Finset.le_sup' (fun w => |eucDot w (matVec M w)|) huMem
      have hDiffAbs : |eucDot v (matVec M v)| - |eucDot u (matVec M u)| ≤
          |eucDot v (matVec M v) - eucDot u (matVec M u)| := abs_sub_abs_le_abs_sub _ _
      have hDiffBound : |eucDot v (matVec M v) - eucDot u (matVec M u)| ≤
          (1 / 2 : ℝ) * matrixConc_opNorm M := by
        rw [hDecomp]
        exact (abs_add_le _ _).trans (by linarith)
      linarith
    linarith

/-- Standard basis vector `e_i : Fin n → ℝ`. -/
def matrixConc_basisVec {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  fun r => if r = i then 1 else 0

theorem matrixConc_eucSqNorm_basisVec {n : ℕ} (i : Fin n) :
    eucSqNorm (matrixConc_basisVec i) = 1 := by
  unfold eucSqNorm eucDot matrixConc_basisVec
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hMem
    exact absurd (Finset.mem_univ i) hMem

theorem matrixConc_eucDot_basisVec_matVec {n : ℕ} (M : Fin n → Fin n → ℝ) (i j : Fin n) :
    eucDot (matrixConc_basisVec i) (matVec M (matrixConc_basisVec j)) = M i j := by
  unfold matVec matRow matrixConc_basisVec
  unfold eucDot
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, one_mul]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one]
    · intro b _ hb
      simp [hb]
    · intro hMem
      exact absurd (Finset.mem_univ j) hMem
  · intro b _ hb
    simp [hb]
  · intro hMem
    exact absurd (Finset.mem_univ i) hMem

/-- Entrywise `[-B, B]` bound deduced from symmetric unit-ball quadratic-form bound. -/
theorem matrixConc_symm_entry_le_of_quad {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (M : Ω → Fin n → Fin n → ℝ)
    (hSymm : ∀ ω, matrixConc_IsSymm (M ω))
    {B : ℝ}
    (hQuadBound : ∀ u : Fin n → ℝ, eucNorm u ≤ 1 → ∀ᵐ ω ∂μ, eucDot u (matVec (M ω) u) ∈ Set.Icc (-B) B)
    (i j : Fin n) :
    ∀ᵐ ω ∂μ, M ω i j ∈ Set.Icc (-B) B := by
  by_cases hij : i = j
  · subst hij
    have hNorm : eucNorm (matrixConc_basisVec i) ≤ 1 := by
      unfold eucNorm
      rw [matrixConc_eucSqNorm_basisVec, Real.sqrt_one]
    filter_upwards [hQuadBound (matrixConc_basisVec i) hNorm] with ω hω
    simpa [matrixConc_eucDot_basisVec_matVec] using hω
  · let c : ℝ := (Real.sqrt 2)⁻¹
    let uPlus : Fin n → ℝ := c • (matrixConc_basisVec i + matrixConc_basisVec j)
    let uMinus : Fin n → ℝ := c • (matrixConc_basisVec i - matrixConc_basisVec j)
    have hOrth : eucDot (matrixConc_basisVec i) (matrixConc_basisVec j) = 0 := by
      unfold eucDot matrixConc_basisVec
      rw [Finset.sum_eq_single i]
      · simp [hij]
      · intro b _ hb
        simp [hb]
      · intro hMem
        exact absurd (Finset.mem_univ i) hMem
    have hSqPlus : eucSqNorm uPlus = 1 := by
      dsimp only [uPlus, c]
      rw [eucSqNorm_smul, eucSqNorm_add, matrixConc_eucSqNorm_basisVec,
        matrixConc_eucSqNorm_basisVec, hOrth]
      have hSq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [inv_pow, hSq2]
      norm_num
    have hSqMinus : eucSqNorm uMinus = 1 := by
      dsimp only [uMinus, c]
      rw [eucSqNorm_smul, eucSqNorm_sub, matrixConc_eucSqNorm_basisVec,
        matrixConc_eucSqNorm_basisVec, hOrth]
      have hSq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [inv_pow, hSq2]
      norm_num
    have hNormPlus : eucNorm uPlus ≤ 1 := by
      unfold eucNorm; rw [hSqPlus, Real.sqrt_one]
    have hNormMinus : eucNorm uMinus ≤ 1 := by
      unfold eucNorm; rw [hSqMinus, Real.sqrt_one]
    filter_upwards [hQuadBound uPlus hNormPlus, hQuadBound uMinus hNormMinus] with ω hP hM
    have hPol : eucDot uPlus (matVec (M ω) uPlus) - eucDot uMinus (matVec (M ω) uMinus) =
        2 * M ω i j := by
      dsimp only [uPlus, uMinus, c]
      rw [matrixConc_matVec_smul, matrixConc_matVec_smul, eucDot_smul_left, eucDot_smul_right,
        eucDot_smul_left, eucDot_smul_right]
      have hcSq : (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * 1) = (1 / 2 : ℝ) := by
        have h1 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
        linarith
      have hPVal : eucDot (matrixConc_basisVec i + matrixConc_basisVec j)
          (matVec (M ω) (matrixConc_basisVec i + matrixConc_basisVec j)) =
          M ω i i + 2 * M ω i j + M ω j j := by
        rw [matrixConc_matVec_add, eucDot_add_left, eucDot_add_right, eucDot_add_right,
          matrixConc_eucDot_basisVec_matVec, matrixConc_eucDot_basisVec_matVec,
          matrixConc_eucDot_basisVec_matVec, matrixConc_eucDot_basisVec_matVec, hSymm ω j i]
        ring
      have hMVal : eucDot (matrixConc_basisVec i - matrixConc_basisVec j)
          (matVec (M ω) (matrixConc_basisVec i - matrixConc_basisVec j)) =
          M ω i i - 2 * M ω i j + M ω j j := by
        rw [← matVec_sub, eucDot_sub_left, eucDot_sub_right, eucDot_sub_right,
          matrixConc_eucDot_basisVec_matVec, matrixConc_eucDot_basisVec_matVec,
          matrixConc_eucDot_basisVec_matVec, matrixConc_eucDot_basisVec_matVec, hSymm ω j i]
        ring
      rw [hPVal, hMVal]
      have hc2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
        norm_num
      calc (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (M ω i i + 2 * M ω i j + M ω j j)) -
            (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (M ω i i - 2 * M ω i j + M ω j j))
          = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (4 * M ω i j) := by ring
        _ = (1 / 2 : ℝ) * (4 * M ω i j) := by rw [hc2]
        _ = 2 * M ω i j := by ring
    constructor <;> linarith [hP.1, hP.2, hM.1, hM.2]

/-- **1/4-Net Operator-Norm Concentration (`matrixConc_sphere_net_operator_tail`):**
For `w ≥ 1`, independent symmetric random matrices `A_k` whose quadratic forms on the unit ball
are bounded in `[-B, B]` a.e., and any `1/4`-net `N` on `S^{n-1}`, the operator-norm tail at
`ε = B * √(8 * log(2 * |N| / δ) / w)` is at most `δ` (together with the general exponential tail). -/
theorem matrixConc_sphere_net_operator_tail {w n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (hw : 1 ≤ w)
    (A : Fin w → Ω → Fin n → Fin n → ℝ) (hIndep : iIndepFun A μ)
    (hSymm : ∀ (k : Fin w) (ω : Ω), matrixConc_IsSymm (A k ω))
    {B : ℝ} (hBPos : 0 < B)
    (hMeas : ∀ k, AEMeasurable (A k) μ)
    (hQuadBound : ∀ (k : Fin w) (u : Fin n → ℝ), eucNorm u ≤ 1 →
      ∀ᵐ ω ∂μ, eucDot u (matVec (A k ω) u) ∈ Set.Icc (-B) B)
    (N : matrixConc_QuarterNet n) :
    (∀ {ε : ℝ}, 0 ≤ ε →
      μ {ω | ε ≤ matrixConc_opNorm (matrixConc_sampleMeanDiff μ A ω)} ≤
        ENNReal.ofReal (2 * (N.pts.card : ℝ) *
          Real.exp (- (w : ℝ) * ε ^ 2 / (8 * B ^ 2)))) ∧
    (∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      μ {ω | B * Real.sqrt (8 * Real.log (2 * (N.pts.card : ℝ) / δ) / (w : ℝ)) ≤
          matrixConc_opNorm (matrixConc_sampleMeanDiff μ A ω)} ≤ ENNReal.ofReal δ) := by
  haveI : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hwPos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDiffSymm : ∀ ω : Ω, matrixConc_IsSymm (matrixConc_sampleMeanDiff μ A ω) := by
    intro ω i j
    unfold matrixConc_sampleMeanDiff
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hK : A k ω i j = A k ω j i := hSymm k ω i j
    have hInt : (fun ω' => A k ω' i j) = (fun ω' => A k ω' j i) := by
      funext ω'
      exact hSymm k ω' i j
    rw [hK, hInt]
  have hEntryInt : ∀ (k : Fin w) (i j : Fin n), Integrable (fun ω => A k ω i j) μ := by
    intro k i j
    have hEvalMeas : Measurable (fun M : Fin n → Fin n → ℝ => M i j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply i : Measurable (fun M : Fin n → Fin n → ℝ => M i))
    have hAEMeas : AEMeasurable (fun ω => A k ω i j) μ :=
      hEvalMeas.comp_aemeasurable (hMeas k)
    have hBoundIJ := matrixConc_symm_entry_le_of_quad (A k) (hSymm k) (hQuadBound k) i j
    exact Integrable.of_mem_Icc (-B) B hAEMeas hBoundIJ
  have hQuadDiff : ∀ (ω : Ω) (u : Fin n → ℝ),
      eucDot u (matVec (matrixConc_sampleMeanDiff μ A ω) u) =
        (w : ℝ)⁻¹ * ∑ k : Fin w,
          (eucDot u (matVec (A k ω) u) - μ[fun ω' => eucDot u (matVec (A k ω') u)]) := by
    intro ω u
    have hQuadMean : ∀ k : Fin w,
        μ[fun ω' => eucDot u (matVec (A k ω') u)] =
          ∑ i : Fin n, u i * ∑ j : Fin n, μ[fun ω' => A k ω' i j] * u j := by
      intro k
      have hFunEq : (fun ω' => eucDot u (matVec (A k ω') u)) =
          fun ω' => ∑ p : Fin n × Fin n, (u p.1 * u p.2) * A k ω' p.1 p.2 := by
        funext ω'
        unfold matVec matRow
        unfold eucDot
        rw [Fintype.sum_prod_type (fun p : Fin n × Fin n => (u p.1 * u p.2) * A k ω' p.1 p.2)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hFunEq, integral_finsetSum Finset.univ (fun p _ => (hEntryInt k p.1 p.2).const_mul _)]
      rw [Fintype.sum_prod_type (fun p : Fin n × Fin n => ∫ ω', (u p.1 * u p.2) * A k ω' p.1 p.2 ∂μ)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]
      ring
    conv_rhs =>
      arg 2; arg 2; ext k
      rw [hQuadMean k]
    unfold matrixConc_sampleMeanDiff matVec matRow
    unfold eucDot
    calc ∑ i : Fin n, u i * ∑ j : Fin n,
          ((w : ℝ)⁻¹ * ∑ k : Fin w, (A k ω i j - ∫ ω', A k ω' i j ∂μ)) * u j
        = (w : ℝ)⁻¹ * ∑ k : Fin w, ∑ i : Fin n, u i *
            ∑ j : Fin n, (A k ω i j - ∫ ω', A k ω' i j ∂μ) * u j := by
          rw [Finset.mul_sum]
          have hSwap1 : ∑ i : Fin n, u i * ∑ j : Fin n,
                ((w : ℝ)⁻¹ * ∑ k : Fin w, (A k ω i j - ∫ ω', A k ω' i j ∂μ)) * u j =
              ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin w,
                (w : ℝ)⁻¹ * (u i * (A k ω i j - ∫ ω', A k ω' i j ∂μ) * u j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            calc u i * (((w : ℝ)⁻¹ * ∑ k : Fin w, (A k ω i j - ∫ ω', A k ω' i j ∂μ)) * u j)
                = (u i * u j * (w : ℝ)⁻¹) * ∑ k : Fin w, (A k ω i j - ∫ ω', A k ω' i j ∂μ) := by ring
              _ = ∑ k : Fin w, (w : ℝ)⁻¹ * (u i * (A k ω i j - ∫ ω', A k ω' i j ∂μ) * u j) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ => by ring
          rw [hSwap1]
          have hSwap2 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin w,
                (w : ℝ)⁻¹ * (u i * (A k ω i j - ∫ ω', A k ω' i j ∂μ) * u j) =
              ∑ k : Fin w, (w : ℝ)⁻¹ * ∑ i : Fin n, u i * ∑ j : Fin n,
                (A k ω i j - ∫ ω', A k ω' i j ∂μ) * u j := by
            calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin w,
                  (w : ℝ)⁻¹ * (u i * (A k ω i j - ∫ ω', A k ω' i j ∂μ) * u j)
                = ∑ i : Fin n, ∑ k : Fin w, ∑ j : Fin n,
                    (w : ℝ)⁻¹ * (u i * (A k ω i j - ∫ ω', A k ω' i j ∂μ) * u j) :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ k : Fin w, ∑ i : Fin n, ∑ j : Fin n,
                    (w : ℝ)⁻¹ * (u i * (A k ω i j - ∫ ω', A k ω' i j ∂μ) * u j) :=
                  Finset.sum_comm
              _ = ∑ k : Fin w, (w : ℝ)⁻¹ * ∑ i : Fin n, u i * ∑ j : Fin n,
                    (A k ω i j - ∫ ω', A k ω' i j ∂μ) * u j := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
          rw [hSwap2]
      _ = (w : ℝ)⁻¹ * ∑ k : Fin w,
            ((∑ i : Fin n, u i * ∑ j : Fin n, A k ω i j * u j) -
             (∑ i : Fin n, u i * ∑ j : Fin n, (∫ ω', A k ω' i j ∂μ) * u j)) := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by ring
  have hExpTail : ∀ {ε : ℝ}, 0 ≤ ε →
      μ {ω | ε ≤ matrixConc_opNorm (matrixConc_sampleMeanDiff μ A ω)} ≤
        ENNReal.ofReal (2 * (N.pts.card : ℝ) *
          Real.exp (- (w : ℝ) * ε ^ 2 / (8 * B ^ 2))) := by
    intro ε hε
    have hSub : {ω | ε ≤ matrixConc_opNorm (matrixConc_sampleMeanDiff μ A ω)} ⊆
        ⋃ u ∈ N.pts, {ω | ε / 2 ≤ |eucDot u (matVec (matrixConc_sampleMeanDiff μ A ω) u)|} := by
      intro ω hω
      by_contra hNot
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop, not_exists, not_and, not_le] at hNot
      have hSupLt : N.pts.sup' N.nonempty
          (fun u => |eucDot u (matVec (matrixConc_sampleMeanDiff μ A ω) u)|) < ε / 2 :=
        (Finset.sup'_lt_iff N.nonempty).mpr fun u hu => hNot u hu
      have hOpLe := matrixConc_opNorm_le_two_mul_quarterNet (hDiffSymm ω) N
      change ε ≤ matrixConc_opNorm (matrixConc_sampleMeanDiff μ A ω) at hω
      linarith
    have hNetTail : ∀ u ∈ N.pts,
        μ {ω | ε / 2 ≤ |eucDot u (matVec (matrixConc_sampleMeanDiff μ A ω) u)|} ≤
          2 * ENNReal.ofReal (Real.exp (- (w : ℝ) * ε ^ 2 / (8 * B ^ 2))) := by
      intro u hu
      let evalQuad : (Fin n → Fin n → ℝ) → ℝ := fun M => eucDot u (matVec M u)
      have hEvalMeas : Measurable evalQuad := by
        unfold evalQuad eucDot matVec matRow
        refine Finset.measurable_fun_sum Finset.univ fun i _ => ?_
        refine measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun j _ => ?_)
        exact ((measurable_pi_apply j).comp (measurable_pi_apply i)).mul measurable_const
      have hIndepU : iIndepFun (fun k ω => evalQuad (A k ω)) μ :=
        hIndep.comp (fun _ => evalQuad) (fun _ => hEvalMeas)
      have hMeasU : ∀ k : Fin w, AEMeasurable (fun ω => evalQuad (A k ω)) μ := fun k =>
        hEvalMeas.comp_aemeasurable (hMeas k)
      have hBoundU : ∀ k : Fin w, ∀ᵐ ω ∂μ, evalQuad (A k ω) ∈ Set.Icc (-B) B := fun k =>
        hQuadBound k u (N.norm_le_one u hu)
      have hTail := hoeffding_sample_mean_two_sided_tail (ε := ε / 2) hw hIndepU
        (by linarith : -B < B) hMeasU hBoundU (div_nonneg hε (by norm_num))
      have hExpEq : -2 * (w : ℝ) * (ε / 2) ^ 2 / (B - -B) ^ 2 =
          - (w : ℝ) * ε ^ 2 / (8 * B ^ 2) := by
        field_simp [hBPos.ne']
        ring
      have hSetEq :
          {ω | ε / 2 ≤ |eucDot u (matVec (matrixConc_sampleMeanDiff μ A ω) u)|} =
          {ω | ε / 2 ≤ |(w : ℝ)⁻¹ * ∑ k : Fin w, (evalQuad (A k ω) - μ[fun ω' => evalQuad (A k ω')])|} := by
        ext ω
        simp only [Set.mem_setOf_eq, evalQuad, hQuadDiff ω u]
      rw [hExpEq] at hTail
      rw [hSetEq]
      exact hTail
    have hUnion :
        μ (⋃ u ∈ N.pts, {ω | ε / 2 ≤ |eucDot u (matVec (matrixConc_sampleMeanDiff μ A ω) u)|}) ≤
          ∑ u ∈ N.pts, 2 * ENNReal.ofReal (Real.exp (- (w : ℝ) * ε ^ 2 / (8 * B ^ 2))) :=
      (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun u hu => hNetTail u hu)
    have hSumEq :
        (∑ _u ∈ N.pts, 2 * ENNReal.ofReal (Real.exp (- (w : ℝ) * ε ^ 2 / (8 * B ^ 2)))) =
          ENNReal.ofReal (2 * (N.pts.card : ℝ) *
            Real.exp (- (w : ℝ) * ε ^ 2 / (8 * B ^ 2))) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast N.pts.card,
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    exact (measure_mono hSub).trans (hUnion.trans (le_of_eq hSumEq))
  refine ⟨fun hε => hExpTail hε, fun {δ} hδPos hδLe => ?_⟩
  have hCardGe1 : (1 : ℝ) ≤ (N.pts.card : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr N.nonempty)
  have hArgGt1 : 1 < 2 * (N.pts.card : ℝ) / δ := by
    rw [one_lt_div hδPos]
    linarith
  have hLogPos : 0 < Real.log (2 * (N.pts.card : ℝ) / δ) := Real.log_pos hArgGt1
  let ε : ℝ := B * Real.sqrt (8 * Real.log (2 * (N.pts.card : ℝ) / δ) / (w : ℝ))
  have hεNN : 0 ≤ ε := by positivity
  refine (hExpTail hεNN).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have hSq : ε ^ 2 = B ^ 2 * (8 * Real.log (2 * (N.pts.card : ℝ) / δ) / (w : ℝ)) := by
    dsimp only [ε]
    rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hLogPos.le) hwPos.le)]
  have hCardPos : (0 : ℝ) < (N.pts.card : ℝ) := by linarith
  have hExpArg :
      - (w : ℝ) * ε ^ 2 / (8 * B ^ 2) = - Real.log (2 * (N.pts.card : ℝ) / δ) := by
    rw [hSq]
    field_simp [hwPos.ne', hBPos.ne']
  rw [hExpArg, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp [hCardPos.ne', hδPos.ne']

/-! ## 2. Weyl Stability & Finite-Width NTK Gram Initialization -/

/-- Minimum Rayleigh quotient `λ_min(K) = inf_{‖v‖₂ = 1} vᵀ K v`. -/
noncomputable def ntk_lambdaMin {n : ℕ} (K : Fin n → Fin n → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ v : Fin n → ℝ, eucNorm v = 1 ∧ r = eucDot v (matVec K v) }

/-- Nonemptiness of the unit-sphere Rayleigh quotient set when `1 ≤ n`. -/
theorem ntk_rayleigh_nonempty {n : ℕ} (hn : 1 ≤ n) (K : Fin n → Fin n → ℝ) :
    { r : ℝ | ∃ v : Fin n → ℝ, eucNorm v = 1 ∧ r = eucDot v (matVec K v) }.Nonempty := by
  let e₀ := matrixConc_basisVec (⟨0, hn⟩ : Fin n)
  have he₀ : eucNorm e₀ = 1 := by
    unfold eucNorm; rw [matrixConc_eucSqNorm_basisVec, Real.sqrt_one]
  exact ⟨eucDot e₀ (matVec K e₀), e₀, he₀, rfl⟩

/-- Lower boundedness of the unit-sphere Rayleigh quotient set by `-‖K‖_op`. -/
theorem ntk_rayleigh_bddBelow {n : ℕ} (K : Fin n → Fin n → ℝ) :
    BddBelow { r : ℝ | ∃ v : Fin n → ℝ, eucNorm v = 1 ∧ r = eucDot v (matVec K v) } := by
  refine ⟨-matrixConc_opNorm K, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  have hAbs := matrixConc_abs_quad_le_opNorm K v
  rw [← eucNorm_sq v, hv, one_pow, mul_one] at hAbs
  exact (abs_le.mp hAbs).1

/-- Minimum eigenvalue quadratic-form lower bound `λ_min(K) * ‖v‖₂² ≤ vᵀ K v` for all `v`. -/
theorem ntk_lambdaMin_mul_eucSqNorm_le {n : ℕ}
    (K : Fin n → Fin n → ℝ) (v : Fin n → ℝ) :
    ntk_lambdaMin K * eucSqNorm v ≤ eucDot v (matVec K v) := by
  by_cases hv : v = 0
  · subst hv
    simp [eucSqNorm_zero, eucDot_zero_left]
  · have hvPos : 0 < eucNorm v := eucNorm_pos_of_ne_zero hv
    let u : Fin n → ℝ := (eucNorm v)⁻¹ • v
    have huNorm : eucNorm u = 1 := by
      dsimp only [u]
      rw [eucNorm_smul, abs_of_pos (inv_pos.mpr hvPos), inv_mul_cancel₀ hvPos.ne']
    have hLe : ntk_lambdaMin K ≤ eucDot u (matVec K u) :=
      csInf_le (ntk_rayleigh_bddBelow K) ⟨u, huNorm, rfl⟩
    have hvEq : v = (eucNorm v) • u := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ hvPos.ne', one_smul]
    have hQuad : eucDot v (matVec K v) = eucSqNorm v * eucDot u (matVec K u) := by
      conv_lhs => rw [hvEq]
      rw [matrixConc_matVec_smul, eucDot_smul_left, eucDot_smul_right, ← eucNorm_sq v]
      ring
    rw [hQuad]
    have hMul := mul_le_mul_of_nonneg_left hLe (eucSqNorm_nonneg v)
    linarith

/-- **Weyl Minimum-Eigenvalue Stability (`ntk_weyl_lambdaMin_stability`):**
`λ_min(K_∞) - ‖K₀ - K_∞‖_op ≤ λ_min(K₀)`. -/
theorem ntk_weyl_lambdaMin_stability {n : ℕ} (hn : 1 ≤ n)
    (K₀ K_inf : Fin n → Fin n → ℝ) :
    ntk_lambdaMin K_inf - matrixConc_opNorm (fun i j => K₀ i j - K_inf i j) ≤
      ntk_lambdaMin K₀ := by
  refine le_csInf (ntk_rayleigh_nonempty hn K₀) ?_
  rintro r ⟨v, hv, rfl⟩
  have hInf := ntk_lambdaMin_mul_eucSqNorm_le K_inf v
  have hSq1 : eucSqNorm v = 1 := by rw [← eucNorm_sq v, hv, one_pow]
  rw [hSq1, mul_one] at hInf
  have hDiff := matrixConc_abs_quad_le_opNorm (fun i j => K₀ i j - K_inf i j) v
  rw [hSq1, mul_one] at hDiff
  have hEq : eucDot v (matVec K₀ v) =
      eucDot v (matVec K_inf v) + eucDot v (matVec (fun i j => K₀ i j - K_inf i j) v) := by
    rw [matrixConc_matVec_sub_mat, eucDot_sub_right]
    ring
  linarith [(abs_le.mp hDiff).1]

/-- Finite-width empirical NTK Gram matrix `K₀ ω i j = (w : ℝ)⁻¹ * ∑ k, G k ω i j`. -/
noncomputable def ntk_empiricalGram {w n : ℕ} (G : Fin w → Fin n → Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  (w : ℝ)⁻¹ * ∑ k : Fin w, G k i j

/-- **Finite-Width NTK Gram Initialization Concentration (`ntk_finite_width_gram_init_concentration`):**
Under `1 ≤ n`, `1 ≤ w`, independent `[-B, B]`-bounded neuron Gram contributions `G_k`,
`lam0 ≤ λ_min(K_∞)` (`0 < lam0`), and explicit width threshold
`w ≥ 8 * n² * B² * log(2 * n² / δ) / lam0²`, we obtain `λ_min(K₀) ≥ lam0 / 2` with probability
at least `1 - δ`. -/
theorem ntk_finite_width_gram_init_concentration {w n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (G : Fin w → Ω → Fin n → Fin n → ℝ) (hIndep : iIndepFun G μ)
    {B lam0 δ : ℝ} (hBPos : 0 < B) (hLam0Pos : 0 < lam0) (hδPos : 0 < δ) (hδLe : δ ≤ 1)
    (hMeas : ∀ k, AEMeasurable (G k) μ)
    (hBound : ∀ (k : Fin w) (i j : Fin n), ∀ᵐ ω ∂μ, G k ω i j ∈ Set.Icc (-B) B)
    (hInfEig : lam0 ≤ ntk_lambdaMin (fun i j => (w : ℝ)⁻¹ * ∑ k : Fin w, μ[fun ω => G k ω i j]))
    (hWidth : 8 * (n : ℝ) ^ 2 * B ^ 2 * Real.log (2 * (n : ℝ) ^ 2 / δ) / lam0 ^ 2 ≤ (w : ℝ)) :
    μ {ω | ntk_lambdaMin (ntk_empiricalGram (fun k => G k ω)) < (1 / 2 : ℝ) * lam0} ≤
        ENNReal.ofReal δ ∧
      1 - ENNReal.ofReal δ ≤
        μ {ω | (1 / 2 : ℝ) * lam0 ≤ ntk_lambdaMin (ntk_empiricalGram (fun k => G k ω))} := by
  have hProb : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  haveI : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hwPos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  let K_inf : Fin n → Fin n → ℝ :=
    fun i j => (w : ℝ)⁻¹ * ∑ k : Fin w, μ[fun ω => G k ω i j]
  have hDiffEq : ∀ ω : Ω,
      (fun i j => ntk_empiricalGram (fun k => G k ω) i j - K_inf i j) =
        matrixConc_sampleMeanDiff μ G ω := by
    intro ω
    funext i j
    unfold ntk_empiricalGram K_inf matrixConc_sampleMeanDiff
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  let ε : ℝ := B * (n : ℝ) * Real.sqrt (2 * Real.log (2 * (n : ℝ) ^ 2 / δ) / (w : ℝ))
  have hnGe1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hArgGt1 : 1 < 2 * (n : ℝ) ^ 2 / δ := by
    rw [one_lt_div hδPos]
    nlinarith
  have hLogNN : 0 ≤ Real.log (2 * (n : ℝ) ^ 2 / δ) := (Real.log_pos hArgGt1).le
  have hεLe : ε ≤ lam0 / 2 := by
    dsimp only [ε]
    have hSqrtLe :
        Real.sqrt (2 * Real.log (2 * (n : ℝ) ^ 2 / δ) / (w : ℝ)) ≤
          lam0 / (2 * B * (n : ℝ)) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hMul : 8 * (n : ℝ) ^ 2 * B ^ 2 * Real.log (2 * (n : ℝ) ^ 2 / δ) ≤
          (w : ℝ) * lam0 ^ 2 := by
        rwa [div_le_iff₀ (sq_pos_of_pos hLam0Pos)] at hWidth
      rw [div_pow, mul_pow, mul_pow]
      rw [div_le_div_iff₀ hwPos (by positivity)]
      nlinarith
    have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
    have hMul := mul_le_mul_of_nonneg_left hSqrtLe (by positivity : 0 ≤ B * (n : ℝ))
    refine hMul.trans (le_of_eq ?_)
    field_simp [hBPos.ne', hnPos.ne']
  have hSub :
      {ω | ntk_lambdaMin (ntk_empiricalGram (fun k => G k ω)) < (1 / 2 : ℝ) * lam0} ⊆
      {ω | ε ≤ matrixConc_opNorm (matrixConc_sampleMeanDiff μ G ω)} := by
    intro ω hω
    change ntk_lambdaMin (ntk_empiricalGram (fun k => G k ω)) < (1 / 2 : ℝ) * lam0 at hω
    have hWeyl := ntk_weyl_lambdaMin_stability hn (ntk_empiricalGram (fun k => G k ω)) K_inf
    rw [hDiffEq ω] at hWeyl
    have hInfEig' : lam0 ≤ ntk_lambdaMin K_inf := hInfEig
    have h1 : ntk_lambdaMin K_inf - matrixConc_opNorm (matrixConc_sampleMeanDiff μ G ω) <
        (1 / 2 : ℝ) * lam0 := lt_of_le_of_lt hWeyl hω
    have h2 : (1 / 2 : ℝ) * lam0 < matrixConc_opNorm (matrixConc_sampleMeanDiff μ G ω) := by
      linarith [hInfEig', h1]
    have hEqHalf : lam0 / 2 = (1 / 2 : ℝ) * lam0 := by ring
    exact hεLe.trans (hEqHalf ▸ h2.le)
  have hFailLe :
      μ {ω | ntk_lambdaMin (ntk_empiricalGram (fun k => G k ω)) < (1 / 2 : ℝ) * lam0} ≤
        ENNReal.ofReal δ :=
    (measure_mono hSub).trans (matrixConc_frob_hoeffding_tail hn hw G hIndep hBPos hδPos hδLe hMeas hBound)
  have hCompl :
      1 - ENNReal.ofReal δ ≤
        μ {ω | (1 / 2 : ℝ) * lam0 ≤ ntk_lambdaMin (ntk_empiricalGram (fun k => G k ω))} := by
    let S := {ω | (1 / 2 : ℝ) * lam0 ≤ ntk_lambdaMin (ntk_empiricalGram (fun k => G k ω))}
    let T := {ω | ntk_lambdaMin (ntk_empiricalGram (fun k => G k ω)) < (1 / 2 : ℝ) * lam0}
    have hCov : (Set.univ : Set Ω) ⊆ S ∪ T := by
      intro ω _
      rcases le_or_gt ((1 / 2 : ℝ) * lam0) (ntk_lambdaMin (ntk_empiricalGram (fun k => G k ω))) with h | h
      · exact Or.inl h
      · exact Or.inr h
    have h1 : (1 : ℝ≥0∞) ≤ μ S + μ T := by
      calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
        _ ≤ μ (S ∪ T) := measure_mono hCov
        _ ≤ μ S + μ T := measure_union_le S T
    have h2 : (1 : ℝ≥0∞) ≤ μ S + ENNReal.ofReal δ := h1.trans (add_le_add le_rfl hFailLe)
    exact tsub_le_iff_right.mpr h2
  exact ⟨hFailLe, hCompl⟩

/-! ## 3. Finite-Width NTK GD Trajectory Stability & Exponential Convergence -/

/-- Jacobian multiplication `J *ᵥ u : Fin n → ℝ` for an `n × p` Jacobian `J : Fin n → Fin p → ℝ`. -/
def ntk_jacMul {n p : ℕ} (J : Fin n → Fin p → ℝ) (u : Fin p → ℝ) : Fin n → ℝ :=
  fun i => eucDot (J i) u

/-- Transpose Jacobian multiplication `Jᵀ *ᵥ r : Fin p → ℝ`. -/
def ntk_jacTransposeMul {n p : ℕ} (J : Fin n → Fin p → ℝ) (r : Fin n → ℝ) : Fin p → ℝ :=
  fun j => ∑ i : Fin n, J i j * r i

/-- Empirical NTK Gram matrix `K(w) = J(w) J(w)ᵀ : Fin n → Fin n → ℝ`. -/
def ntk_gramFromJacobian {n p : ℕ} (J : (Fin p → ℝ) → Fin n → Fin p → ℝ)
    (w : Fin p → ℝ) (i j : Fin n) : ℝ :=
  eucDot (J w i) (J w j)

theorem ntk_gramFromJacobian_symm {n p : ℕ} (J : (Fin p → ℝ) → Fin n → Fin p → ℝ)
    (w : Fin p → ℝ) : matrixConc_IsSymm (ntk_gramFromJacobian J w) := by
  intro i j
  exact eucDot_comm (J w i) (J w j)

theorem ntk_jacMul_jacTransposeMul_eq {n p : ℕ} (J : (Fin p → ℝ) → Fin n → Fin p → ℝ)
    (w : Fin p → ℝ) (r : Fin n → ℝ) :
    ntk_jacMul (J w) (ntk_jacTransposeMul (J w) r) =
      matVec (ntk_gramFromJacobian J w) r := by
  funext i
  unfold ntk_jacMul ntk_jacTransposeMul matVec matRow ntk_gramFromJacobian eucDot
  calc ∑ j : Fin p, J w i j * ∑ i' : Fin n, J w i' j * r i'
      = ∑ j : Fin p, ∑ i' : Fin n, J w i j * J w i' j * r i' := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ => by ring
    _ = ∑ i' : Fin n, ∑ j : Fin p, J w i j * J w i' j * r i' := Finset.sum_comm
    _ = ∑ i' : Fin n, (∑ j : Fin p, J w i j * J w i' j) * r i' := by
        refine Finset.sum_congr rfl fun i' _ => (Finset.sum_mul _ _ _).symm

theorem ntk_eucDot_jacMul_eq_jacTransposeMul {n p : ℕ} (J : Fin n → Fin p → ℝ)
    (z : Fin n → ℝ) (ξ : Fin p → ℝ) :
    eucDot z (ntk_jacMul J ξ) = eucDot (ntk_jacTransposeMul J z) ξ := by
  unfold eucDot ntk_jacMul ntk_jacTransposeMul
  calc ∑ i : Fin n, z i * ∑ j : Fin p, J i j * ξ j
      = ∑ i : Fin n, ∑ j : Fin p, z i * J i j * ξ j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin p, ∑ i : Fin n, z i * J i j * ξ j := Finset.sum_comm
    _ = ∑ j : Fin p, (∑ i : Fin n, J i j * z i) * ξ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring

theorem ntk_eucSqNorm_jacTransposeMul_eq {n p : ℕ} (J : (Fin p → ℝ) → Fin n → Fin p → ℝ)
    (w : Fin p → ℝ) (r : Fin n → ℝ) :
    eucSqNorm (ntk_jacTransposeMul (J w) r) =
      eucDot r (matVec (ntk_gramFromJacobian J w) r) := by
  rw [← ntk_jacMul_jacTransposeMul_eq]
  exact (ntk_eucDot_jacMul_eq_jacTransposeMul (J w) r (ntk_jacTransposeMul (J w) r)).symm

/-- Data for a finite-width NTK gradient-descent dynamical system. -/
structure ntk_FiniteWidthGDSystem (n p w : ℕ) where
  f : (Fin p → ℝ) → Fin n → ℝ
  J : (Fin p → ℝ) → Fin n → Fin p → ℝ
  y : Fin n → ℝ
  w₀ : Fin p → ℝ
  lam0 : ℝ
  M_J : ℝ
  B_J : ℝ
  L_K : ℝ
  L_f : ℝ
  η : ℝ

/-- Drift-ball radius `4 * M_J * ‖f(w₀) - y‖₂ / lam0`. -/
noncomputable def ntk_driftRadius {n p w : ℕ} (S : ntk_FiniteWidthGDSystem n p w) : ℝ :=
  4 * S.M_J * eucNorm (S.f S.w₀ - S.y) / S.lam0

/-- Explicit finite-width threshold ensuring trajectory stability along GD. -/
noncomputable def ntk_widthThreshold {n p w : ℕ} (S : ntk_FiniteWidthGDSystem n p w) : ℝ :=
  max ((8 * S.L_K * ntk_driftRadius S / S.lam0) ^ 2)
    ((8 * S.L_f * S.η * S.M_J ^ 2 * eucNorm (S.f S.w₀ - S.y) / S.lam0) ^ 2)

/-- One step of full-batch squared-loss gradient descent on `S`. -/
def ntk_gdStep {n p w : ℕ} (S : ntk_FiniteWidthGDSystem n p w) (u : Fin p → ℝ) : Fin p → ℝ :=
  u - S.η • ntk_jacTransposeMul (S.J u) (S.f u - S.y)

/-- Iterated finite-width GD trajectory `w_t`. -/
def ntk_gdIter {n p w : ℕ} (S : ntk_FiniteWidthGDSystem n p w) : ℕ → Fin p → ℝ
  | 0 => S.w₀
  | t + 1 => ntk_gdStep S (ntk_gdIter S t)

/-- Packaged local Lipschitz, initialization conditioning, and finite-width hypotheses. -/
structure ntk_TrajectoryAssumptions {n p w : ℕ} (S : ntk_FiniteWidthGDSystem n p w) : Prop where
  hn : 1 ≤ n
  hw : 1 ≤ w
  hLam0 : 0 < S.lam0
  hMJ : 0 < S.M_J
  hBJ : 0 ≤ S.B_J
  hLK : 0 ≤ S.L_K
  hLf : 0 ≤ S.L_f
  hη_pos : 0 < S.η
  init_gram_min : (1 / 2 : ℝ) * S.lam0 ≤ ntk_lambdaMin (ntk_gramFromJacobian S.J S.w₀)
  step_bound : S.η * S.M_J ^ 4 ≤ S.lam0 / 8
  jac_op_bound : ∀ u : Fin p → ℝ, eucNorm (u - S.w₀) ≤ ntk_driftRadius S →
    ∀ v : Fin n → ℝ, eucNorm (ntk_jacTransposeMul (S.J u) v) ≤ S.M_J * eucNorm v
  jac_coord_bound : ∀ u : Fin p → ℝ, eucNorm (u - S.w₀) ≤ ntk_driftRadius S →
    ∀ (i : Fin n) (j : Fin p), |S.J u i j| ≤ S.B_J / Real.sqrt (w : ℝ)
  gram_lip : ∀ u : Fin p → ℝ, eucNorm (u - S.w₀) ≤ ntk_driftRadius S →
    matrixConc_opNorm (fun i j => ntk_gramFromJacobian S.J u i j - ntk_gramFromJacobian S.J S.w₀ i j) ≤
      (S.L_K / Real.sqrt (w : ℝ)) * eucNorm (u - S.w₀)
  taylor_rem : ∀ u v : Fin p → ℝ,
    eucNorm (u - S.w₀) ≤ ntk_driftRadius S →
    eucNorm (v - S.w₀) ≤ ntk_driftRadius S →
    eucNorm (S.f v - S.f u - ntk_jacMul (S.J u) (v - u)) ≤
      (S.L_f / (2 * Real.sqrt (w : ℝ))) * eucSqNorm (v - u)
  width_ge_threshold : ntk_widthThreshold S ≤ (w : ℝ)

/-- Packaged trajectory stability and exponential convergence conclusions. -/
structure ntk_TrajectoryConclusions {n p w : ℕ} (S : ntk_FiniteWidthGDSystem n p w) : Prop where
  residual_exp_decay : ∀ t : ℕ,
    eucNorm (S.f (ntk_gdIter S t) - S.y) ≤
      (1 - S.η * S.lam0 / 4) ^ t * eucNorm (S.f S.w₀ - S.y)
  total_weight_ball : ∀ t : ℕ,
    eucNorm (ntk_gdIter S t - S.w₀) ≤ ntk_driftRadius S
  coord_drift_inv_sqrt_w : ∀ (t : ℕ) (j : Fin p),
    |ntk_gdIter S t j - S.w₀ j| ≤
      (4 * S.B_J * Real.sqrt (n : ℝ) * eucNorm (S.f S.w₀ - S.y) / S.lam0) / Real.sqrt (w : ℝ)

/-- **Finite-Width NTK Trajectory Stability & Convergence (`ntk_finite_width_trajectory_stability_and_convergence`):**
Under `ntk_TrajectoryAssumptions S` (local Jacobian Lipschitz perturbation + `w ≥ ntk_widthThreshold S`),
finite-width GD remains inside `ntk_driftRadius S`, decays exponentially as
`‖f(w_t) - y‖₂ ≤ (1 - η * lam0 / 4)^t * ‖f(w₀) - y‖₂`, and exhibits `O(1 / √w)` coordinatewise weight drift. -/
theorem ntk_gramFromJacobian_opNorm_le {n p : ℕ} (J : (Fin p → ℝ) → Fin n → Fin p → ℝ)
    (u : Fin p → ℝ) {M_J : ℝ} (hMJ : 0 ≤ M_J)
    (hJT : ∀ r : Fin n → ℝ, eucNorm (ntk_jacTransposeMul (J u) r) ≤ M_J * eucNorm r) :
    matrixConc_opNorm (ntk_gramFromJacobian J u) ≤ M_J ^ 2 := by
  refine csSup_le (matrixConc_opNorm_set_nonempty _) ?_
  rintro rVal ⟨v, hv, rfl⟩
  have hJM : ∀ ξ : Fin p → ℝ, eucNorm (ntk_jacMul (J u) ξ) ≤ M_J * eucNorm ξ := by
    intro ξ
    by_cases hZ : ntk_jacMul (J u) ξ = 0
    · rw [hZ, eucNorm_zero]; exact mul_nonneg hMJ (eucNorm_nonneg ξ)
    · have hSq : eucSqNorm (ntk_jacMul (J u) ξ) ≤
          (M_J * eucNorm ξ) * eucNorm (ntk_jacMul (J u) ξ) := by
        change eucDot (ntk_jacMul (J u) ξ) (ntk_jacMul (J u) ξ) ≤ _
        rw [ntk_eucDot_jacMul_eq_jacTransposeMul]
        calc eucDot (ntk_jacTransposeMul (J u) (ntk_jacMul (J u) ξ)) ξ
            ≤ eucNorm (ntk_jacTransposeMul (J u) (ntk_jacMul (J u) ξ)) * eucNorm ξ :=
              eucDot_le_mul_eucNorm _ _
          _ ≤ (M_J * eucNorm (ntk_jacMul (J u) ξ)) * eucNorm ξ :=
              mul_le_mul_of_nonneg_right (hJT _) (eucNorm_nonneg ξ)
          _ = (M_J * eucNorm ξ) * eucNorm (ntk_jacMul (J u) ξ) := by ring
      rw [← eucNorm_sq] at hSq
      have hPos : 0 < eucNorm (ntk_jacMul (J u) ξ) := eucNorm_pos_of_ne_zero hZ
      nlinarith
  rw [← ntk_jacMul_jacTransposeMul_eq]
  calc eucNorm (ntk_jacMul (J u) (ntk_jacTransposeMul (J u) v))
      ≤ M_J * eucNorm (ntk_jacTransposeMul (J u) v) := hJM _
    _ ≤ M_J * (M_J * eucNorm v) := mul_le_mul_of_nonneg_left (hJT v) hMJ
    _ ≤ M_J * (M_J * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hMJ) hMJ
    _ = M_J ^ 2 := by ring

theorem ntk_trajectory_step_invariant {n p w : ℕ}
    (S : ntk_FiniteWidthGDSystem n p w) (hA : ntk_TrajectoryAssumptions S)
    (hEtaLamLe : S.η * S.lam0 ≤ 2)
    (hGramThresh : (S.L_K / Real.sqrt (w : ℝ)) * ntk_driftRadius S ≤ S.lam0 / 8)
    (hTaylorThresh :
      (S.L_f / (2 * Real.sqrt (w : ℝ))) * S.η * S.M_J ^ 2 * eucNorm (S.f S.w₀ - S.y) ≤ S.lam0 / 16)
    (t : ℕ) (u : Fin p → ℝ)
    (ihRes : eucNorm (S.f u - S.y) ≤ (1 - S.η * S.lam0 / 4) ^ t * eucNorm (S.f S.w₀ - S.y))
    (ihBall : eucNorm (u - S.w₀) ≤ (1 - (1 - S.η * S.lam0 / 4) ^ t) * ntk_driftRadius S)
    (ihCoord : ∀ j : Fin p, |u j - S.w₀ j| ≤
      (1 - (1 - S.η * S.lam0 / 4) ^ t) *
        ((4 * S.B_J * Real.sqrt (n : ℝ) * eucNorm (S.f S.w₀ - S.y) / S.lam0) / Real.sqrt (w : ℝ))) :
    eucNorm (S.f (ntk_gdStep S u) - S.y) ≤
        (1 - S.η * S.lam0 / 4) ^ (t + 1) * eucNorm (S.f S.w₀ - S.y) ∧
      eucNorm (ntk_gdStep S u - S.w₀) ≤
        (1 - (1 - S.η * S.lam0 / 4) ^ (t + 1)) * ntk_driftRadius S ∧
      (∀ j : Fin p, |ntk_gdStep S u j - S.w₀ j| ≤
        (1 - (1 - S.η * S.lam0 / 4) ^ (t + 1)) *
          ((4 * S.B_J * Real.sqrt (n : ℝ) * eucNorm (S.f S.w₀ - S.y) / S.lam0) / Real.sqrt (w : ℝ))) := by
  have hLam0 := hA.hLam0
  have hMJ := hA.hMJ
  have hBJ := hA.hBJ
  have hLK := hA.hLK
  have hLf := hA.hLf
  have hη := hA.hη_pos
  have hwPos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hA.hw)
  have hSqrtWPos : 0 < Real.sqrt (w : ℝ) := Real.sqrt_pos.mpr hwPos
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hA.hn
  let r₀ : Fin n → ℝ := S.f S.w₀ - S.y
  let R : ℝ := ntk_driftRadius S
  have hR_nn : 0 ≤ R := by
    dsimp only [R, ntk_driftRadius]
    exact div_nonneg (mul_nonneg (by positivity) (eucNorm_nonneg r₀)) hLam0.le
  let q : ℝ := 1 - S.η * S.lam0 / 4
  have hq_nn : 0 ≤ q := by dsimp only [q]; linarith
  have hq_lt1 : q < 1 := by dsimp only [q]; nlinarith
  let C_coord : ℝ := 4 * S.B_J * Real.sqrt (n : ℝ) * eucNorm r₀ / S.lam0
  let r := S.f u - S.y
  let uNext := ntk_gdStep S u
  have huInBall : eucNorm (u - S.w₀) ≤ R := by
    refine ihBall.trans ?_
    calc (1 - q ^ t) * R ≤ 1 * R := mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hq_nn t]) hR_nn
      _ = R := one_mul R
  have hStepVec : uNext - u = (-S.η) • ntk_jacTransposeMul (S.J u) r := by
    change ntk_gdStep S u - u = _
    unfold ntk_gdStep
    funext j
    simp [r]
  have hStepNorm : eucNorm (uNext - u) ≤ S.η * S.M_J * eucNorm r := by
    rw [hStepVec, eucNorm_smul, abs_neg, abs_of_pos hη]
    have hJT := hA.jac_op_bound u huInBall r
    linarith [mul_le_mul_of_nonneg_left hJT hη.le]
  have hNextBall : eucNorm (uNext - S.w₀) ≤ (1 - q ^ (t + 1)) * R := by
    have hTri : eucNorm (uNext - S.w₀) ≤ eucNorm (u - S.w₀) + eucNorm (uNext - u) := by
      have hEq : uNext - S.w₀ = (u - S.w₀) + (uNext - u) := by abel
      rw [hEq]
      exact eucNorm_add_le _ _
    have hStepBound : eucNorm (uNext - u) ≤ (1 - q) * q ^ t * R := by
      calc eucNorm (uNext - u)
          ≤ S.η * S.M_J * eucNorm r := hStepNorm
        _ ≤ S.η * S.M_J * (q ^ t * eucNorm r₀) :=
            mul_le_mul_of_nonneg_left ihRes (mul_nonneg hη.le hMJ.le)
        _ = (1 - q) * q ^ t * R := by
            dsimp only [q, R, ntk_driftRadius]
            field_simp [hLam0.ne']
            ring
    calc eucNorm (uNext - S.w₀)
        ≤ eucNorm (u - S.w₀) + eucNorm (uNext - u) := hTri
      _ ≤ (1 - q ^ t) * R + (1 - q) * q ^ t * R := add_le_add ihBall hStepBound
      _ = (1 - q ^ (t + 1)) * R := by rw [pow_succ]; ring
  have huNextInBall : eucNorm (uNext - S.w₀) ≤ R := by
    refine hNextBall.trans ?_
    calc (1 - q ^ (t + 1)) * R ≤ 1 * R :=
          mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hq_nn (t + 1)]) hR_nn
      _ = R := one_mul R
  have hNextCoord : ∀ j : Fin p,
      |uNext j - S.w₀ j| ≤ (1 - q ^ (t + 1)) * (C_coord / Real.sqrt (w : ℝ)) := by
    intro j
    have hTri : |uNext j - S.w₀ j| ≤ |u j - S.w₀ j| + |uNext j - u j| := by
      have hEq : uNext j - S.w₀ j = (u j - S.w₀ j) + (uNext j - u j) := by ring
      rw [hEq]
      exact abs_add_le _ _
    have hStepJ : |uNext j - u j| ≤ S.η * (S.B_J * Real.sqrt (n : ℝ) / Real.sqrt (w : ℝ)) * eucNorm r := by
      have hEqJ : uNext j - u j = -S.η * eucDot (fun i => S.J u i j) r := by
        have h1 := congrFun hStepVec j
        simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ntk_jacTransposeMul, eucDot] using h1
      rw [hEqJ, abs_mul, abs_neg, abs_of_pos hη]
      have hColNorm : eucNorm (fun i => S.J u i j) ≤ S.B_J * Real.sqrt (n : ℝ) / Real.sqrt (w : ℝ) := by
        have hSq : eucSqNorm (fun i => S.J u i j) ≤
            (S.B_J * Real.sqrt (n : ℝ) / Real.sqrt (w : ℝ)) ^ 2 := by
          unfold eucSqNorm eucDot
          calc ∑ i : Fin n, S.J u i j * S.J u i j
              ≤ ∑ _i : Fin n, (S.B_J / Real.sqrt (w : ℝ)) ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hAbs := hA.jac_coord_bound u huInBall i j
                rw [← sq, ← sq_abs]
                exact sq_le_sq' (by linarith [abs_nonneg (S.J u i j)]) hAbs
            _ = (n : ℝ) * (S.B_J / Real.sqrt (w : ℝ)) ^ 2 := by simp
            _ = (Real.sqrt (n : ℝ)) ^ 2 * (S.B_J / Real.sqrt (w : ℝ)) ^ 2 := by
                rw [Real.sq_sqrt hnPos.le]
            _ = (S.B_J * Real.sqrt (n : ℝ) / Real.sqrt (w : ℝ)) ^ 2 := by ring
        unfold eucNorm
        rw [← Real.sqrt_sq (by positivity : 0 ≤ S.B_J * Real.sqrt (n : ℝ) / Real.sqrt (w : ℝ))]
        exact Real.sqrt_le_sqrt hSq
      have hCS := abs_eucDot_le_mul_eucNorm (fun i => S.J u i j) r
      have hMul := mul_le_mul_of_nonneg_right hColNorm (eucNorm_nonneg r)
      exact (mul_le_mul_of_nonneg_left (hCS.trans hMul) hη.le).trans_eq (by ring)
    have hStepC : |uNext j - u j| ≤ (1 - q) * q ^ t * (C_coord / Real.sqrt (w : ℝ)) := by
      calc |uNext j - u j|
          ≤ S.η * (S.B_J * Real.sqrt (n : ℝ) / Real.sqrt (w : ℝ)) * (q ^ t * eucNorm r₀) :=
            hStepJ.trans (mul_le_mul_of_nonneg_left ihRes (by positivity))
        _ = (1 - q) * q ^ t * (C_coord / Real.sqrt (w : ℝ)) := by
            dsimp only [q, C_coord]
            field_simp [hLam0.ne', hSqrtWPos.ne']
            ring
    calc |uNext j - S.w₀ j|
        ≤ |u j - S.w₀ j| + |uNext j - u j| := hTri
      _ ≤ (1 - q ^ t) * (C_coord / Real.sqrt (w : ℝ)) +
            (1 - q) * q ^ t * (C_coord / Real.sqrt (w : ℝ)) := add_le_add (ihCoord j) hStepC
      _ = (1 - q ^ (t + 1)) * (C_coord / Real.sqrt (w : ℝ)) := by rw [pow_succ]; ring
  have hK_eig : (3 / 8 : ℝ) * S.lam0 ≤ ntk_lambdaMin (ntk_gramFromJacobian S.J u) := by
    have hWeyl := ntk_weyl_lambdaMin_stability hA.hn
      (ntk_gramFromJacobian S.J u) (ntk_gramFromJacobian S.J S.w₀)
    have hOpDiff : matrixConc_opNorm
        (fun i j => ntk_gramFromJacobian S.J u i j - ntk_gramFromJacobian S.J S.w₀ i j) ≤
        S.lam0 / 8 := by
      refine (hA.gram_lip u huInBall).trans ?_
      exact (mul_le_mul_of_nonneg_left huInBall (div_nonneg hLK hSqrtWPos.le)).trans hGramThresh
    linarith [hA.init_gram_min, hWeyl, hOpDiff]
  have hK_op : matrixConc_opNorm (ntk_gramFromJacobian S.J u) ≤ S.M_J ^ 2 :=
    ntk_gramFromJacobian_opNorm_le S.J u hMJ.le (hA.jac_op_bound u huInBall)
  have hLinPart : eucNorm (r - S.η • matVec (ntk_gramFromJacobian S.J u) r) ≤
      (1 - (5 / 16 : ℝ) * S.η * S.lam0) * eucNorm r := by
    have hSqBound : eucSqNorm (r - S.η • matVec (ntk_gramFromJacobian S.J u) r) ≤
        ((1 - (5 / 16 : ℝ) * S.η * S.lam0) * eucNorm r) ^ 2 := by
      rw [eucSqNorm_sub, eucDot_smul_right, eucSqNorm_smul]
      have hDotLower : (3 / 8 : ℝ) * S.lam0 * eucSqNorm r ≤
          eucDot r (matVec (ntk_gramFromJacobian S.J u) r) :=
        le_trans (mul_le_mul_of_nonneg_right hK_eig (eucSqNorm_nonneg r))
          (ntk_lambdaMin_mul_eucSqNorm_le (ntk_gramFromJacobian S.J u) r)
      have hMatSqUpper : eucSqNorm (matVec (ntk_gramFromJacobian S.J u) r) ≤
          S.M_J ^ 4 * eucSqNorm r := by
        rw [← eucNorm_sq]
        have h1 := matrixConc_eucNorm_matVec_le (ntk_gramFromJacobian S.J u) r
        have h2 : eucNorm (matVec (ntk_gramFromJacobian S.J u) r) ≤ S.M_J ^ 2 * eucNorm r :=
          h1.trans (mul_le_mul_of_nonneg_right hK_op (eucNorm_nonneg r))
        calc (eucNorm (matVec (ntk_gramFromJacobian S.J u) r)) ^ 2
            ≤ (S.M_J ^ 2 * eucNorm r) ^ 2 := pow_le_pow_left₀ (eucNorm_nonneg _) h2 2
          _ = S.M_J ^ 4 * eucSqNorm r := by rw [mul_pow, eucNorm_sq]; ring
      have hQuad1 : eucSqNorm r - 2 * (S.η * eucDot r (matVec (ntk_gramFromJacobian S.J u) r)) +
          S.η ^ 2 * eucSqNorm (matVec (ntk_gramFromJacobian S.J u) r) ≤
          (1 - (5 / 8 : ℝ) * S.η * S.lam0) * eucSqNorm r := by
        have hStep2 : S.η ^ 2 * S.M_J ^ 4 ≤ (1 / 8 : ℝ) * S.η * S.lam0 := by
          nlinarith [hA.step_bound, hη]
        nlinarith [eucSqNorm_nonneg r, hDotLower, hMatSqUpper, hη]
      have hQuad2 : (1 - (5 / 8 : ℝ) * S.η * S.lam0) * eucSqNorm r ≤
          ((1 - (5 / 16 : ℝ) * S.η * S.lam0) * eucNorm r) ^ 2 := by
        rw [mul_pow, eucNorm_sq]
        nlinarith [sq_nonneg (S.η * S.lam0), eucSqNorm_nonneg r]
      exact hQuad1.trans hQuad2
    have hRateNN : 0 ≤ 1 - (5 / 16 : ℝ) * S.η * S.lam0 := by linarith [hEtaLamLe]
    change Real.sqrt (eucSqNorm (r - S.η • matVec (ntk_gramFromJacobian S.J u) r)) ≤
        (1 - (5 / 16 : ℝ) * S.η * S.lam0) * eucNorm r
    rw [← Real.sqrt_sq (mul_nonneg hRateNN (eucNorm_nonneg r))]
    exact Real.sqrt_le_sqrt hSqBound
  have hTaylorErr :
      eucNorm (S.f uNext - S.f u - ntk_jacMul (S.J u) (uNext - u)) ≤
        ((1 / 16 : ℝ) * S.η * S.lam0) * eucNorm r := by
    have hT1 := hA.taylor_rem u uNext huInBall huNextInBall
    have hSqStep : eucSqNorm (uNext - u) ≤ (S.η * S.M_J * eucNorm r) ^ 2 := by
      rw [← eucNorm_sq]
      exact pow_le_pow_left₀ (eucNorm_nonneg _) hStepNorm 2
    have hT2 : (S.L_f / (2 * Real.sqrt (w : ℝ))) * eucSqNorm (uNext - u) ≤
        (S.L_f / (2 * Real.sqrt (w : ℝ))) * (S.η * S.M_J * eucNorm r) ^ 2 :=
      mul_le_mul_of_nonneg_left hSqStep (by positivity)
    have hrLeR0 : eucNorm r ≤ eucNorm r₀ := by
      refine ihRes.trans ?_
      calc q ^ t * eucNorm r₀ ≤ 1 * eucNorm r₀ :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ hq_nn hq_lt1.le) (eucNorm_nonneg r₀)
        _ = eucNorm r₀ := one_mul _
    have hT3 : (S.L_f / (2 * Real.sqrt (w : ℝ))) * (S.η * S.M_J * eucNorm r) ^ 2 ≤
        ((S.L_f / (2 * Real.sqrt (w : ℝ))) * S.η * S.M_J ^ 2 * eucNorm r₀) * (S.η * eucNorm r) := by
      have hEq : (S.L_f / (2 * Real.sqrt (w : ℝ))) * (S.η * S.M_J * eucNorm r) ^ 2 =
          ((S.L_f / (2 * Real.sqrt (w : ℝ))) * S.η * S.M_J ^ 2 * eucNorm r) * (S.η * eucNorm r) := by
        ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrLeR0 (by positivity))
        (mul_nonneg hη.le (eucNorm_nonneg r))
    have hT4 : ((S.L_f / (2 * Real.sqrt (w : ℝ))) * S.η * S.M_J ^ 2 * eucNorm r₀) * (S.η * eucNorm r) ≤
        (S.lam0 / 16) * (S.η * eucNorm r) :=
      mul_le_mul_of_nonneg_right hTaylorThresh (mul_nonneg hη.le (eucNorm_nonneg r))
    refine hT1.trans (hT2.trans (hT3.trans (hT4.trans (le_of_eq ?_))))
    ring
  have hDecomp : S.f uNext - S.y =
      (r - S.η • matVec (ntk_gramFromJacobian S.J u) r) +
      (S.f uNext - S.f u - ntk_jacMul (S.J u) (uNext - u)) := by
    have hJM : ntk_jacMul (S.J u) (uNext - u) =
        (-S.η) • matVec (ntk_gramFromJacobian S.J u) r := by
      rw [hStepVec]
      have h1 : ntk_jacMul (S.J u) ((-S.η) • ntk_jacTransposeMul (S.J u) r) =
          (-S.η) • ntk_jacMul (S.J u) (ntk_jacTransposeMul (S.J u) r) := by
        funext k
        unfold ntk_jacMul
        rw [eucDot_smul_right]
        rfl
      rw [h1, ntk_jacMul_jacTransposeMul_eq]
    rw [hJM]
    funext i
    simp only [r, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hNextRes : eucNorm (S.f uNext - S.y) ≤ q ^ (t + 1) * eucNorm r₀ := by
    calc eucNorm (S.f uNext - S.y)
        ≤ eucNorm (r - S.η • matVec (ntk_gramFromJacobian S.J u) r) +
            eucNorm (S.f uNext - S.f u - ntk_jacMul (S.J u) (uNext - u)) := by
          rw [hDecomp]; exact eucNorm_add_le _ _
      _ ≤ (1 - (5 / 16 : ℝ) * S.η * S.lam0) * eucNorm r +
            ((1 / 16 : ℝ) * S.η * S.lam0) * eucNorm r := add_le_add hLinPart hTaylorErr
      _ = q * eucNorm r := by dsimp only [q]; ring
      _ ≤ q * (q ^ t * eucNorm r₀) := mul_le_mul_of_nonneg_left ihRes hq_nn
      _ = q ^ (t + 1) * eucNorm r₀ := by rw [pow_succ]; ring
  exact ⟨hNextRes, hNextBall, hNextCoord⟩

theorem ntk_finite_width_trajectory_stability_and_convergence {n p w : ℕ}
    (S : ntk_FiniteWidthGDSystem n p w) (hA : ntk_TrajectoryAssumptions S) :
    ntk_TrajectoryConclusions S := by
  have hLam0 := hA.hLam0
  have hMJ := hA.hMJ
  have hBJ := hA.hBJ
  have hLK := hA.hLK
  have hLf := hA.hLf
  have hη := hA.hη_pos
  have hwPos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hA.hw)
  have hSqrtWPos : 0 < Real.sqrt (w : ℝ) := Real.sqrt_pos.mpr hwPos
  let r₀ : Fin n → ℝ := S.f S.w₀ - S.y
  let R : ℝ := ntk_driftRadius S
  have hR_nn : 0 ≤ R := by
    dsimp only [R, ntk_driftRadius]
    exact div_nonneg (mul_nonneg (by positivity) (eucNorm_nonneg r₀)) hLam0.le
  let q : ℝ := 1 - S.η * S.lam0 / 4
  have hInitOpLe : matrixConc_opNorm (ntk_gramFromJacobian S.J S.w₀) ≤ S.M_J ^ 2 :=
    ntk_gramFromJacobian_opNorm_le S.J S.w₀ hMJ.le
      (hA.jac_op_bound S.w₀ (by simp [eucNorm_zero]; exact hR_nn))
  have hLamLeMJ2 : (1 / 2 : ℝ) * S.lam0 ≤ S.M_J ^ 2 := by
    let e₀ := matrixConc_basisVec (⟨0, hA.hn⟩ : Fin n)
    have h1 := ntk_lambdaMin_mul_eucSqNorm_le (ntk_gramFromJacobian S.J S.w₀) e₀
    rw [matrixConc_eucSqNorm_basisVec, mul_one] at h1
    have h2 := matrixConc_abs_quad_le_opNorm (ntk_gramFromJacobian S.J S.w₀) e₀
    rw [matrixConc_eucSqNorm_basisVec, mul_one] at h2
    linarith [hA.init_gram_min, (abs_le.mp h2).2, hInitOpLe]
  have hEtaLamLe : S.η * S.lam0 ≤ 2 := by
    have hSq : ((1 / 2 : ℝ) * S.lam0) ^ 2 ≤ (S.M_J ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hLamLeMJ2 2
    have hStep : S.η * ((1 / 2 : ℝ) * S.lam0) ^ 2 ≤ S.η * S.M_J ^ 4 := by
      nlinarith [hη, hSq]
    have hBound := hStep.trans hA.step_bound
    nlinarith [hLam0]
  have hq_nn : 0 ≤ q := by dsimp only [q]; linarith
  have hGramThresh : (S.L_K / Real.sqrt (w : ℝ)) * R ≤ S.lam0 / 8 := by
    have hW1 : (8 * S.L_K * R / S.lam0) ^ 2 ≤ (w : ℝ) :=
      (le_max_left _ _).trans hA.width_ge_threshold
    have hSqrt : 8 * S.L_K * R / S.lam0 ≤ Real.sqrt (w : ℝ) := by
      rw [← Real.sqrt_sq (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hLK) hR_nn) hLam0.le)]
      exact Real.sqrt_le_sqrt hW1
    rw [div_le_iff₀ hLam0] at hSqrt
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hSqrtWPos (by norm_num : (0 : ℝ) < 8)]
    linarith
  have hTaylorThresh :
      (S.L_f / (2 * Real.sqrt (w : ℝ))) * S.η * S.M_J ^ 2 * eucNorm r₀ ≤ S.lam0 / 16 := by
    have hW2 : (8 * S.L_f * S.η * S.M_J ^ 2 * eucNorm r₀ / S.lam0) ^ 2 ≤ (w : ℝ) :=
      (le_max_right _ _).trans hA.width_ge_threshold
    have hSqrt : 8 * S.L_f * S.η * S.M_J ^ 2 * eucNorm r₀ / S.lam0 ≤ Real.sqrt (w : ℝ) := by
      have hNumNN : 0 ≤ 8 * S.L_f * S.η * S.M_J ^ 2 * eucNorm r₀ / S.lam0 :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hLf) hη.le)
          (sq_nonneg _)) (eucNorm_nonneg r₀)) hLam0.le
      rw [← Real.sqrt_sq hNumNN]
      exact Real.sqrt_le_sqrt hW2
    rw [div_le_iff₀ hLam0] at hSqrt
    have hLhsEq : (S.L_f / (2 * Real.sqrt (w : ℝ))) * S.η * S.M_J ^ 2 * eucNorm r₀ =
        (S.L_f * S.η * S.M_J ^ 2 * eucNorm r₀) / (2 * Real.sqrt (w : ℝ)) := by ring
    rw [hLhsEq, div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt (w : ℝ))
      (by norm_num : (0 : ℝ) < 16)]
    linarith
  let C_coord : ℝ := 4 * S.B_J * Real.sqrt (n : ℝ) * eucNorm r₀ / S.lam0
  have hC_nn : 0 ≤ C_coord := by
    dsimp only [C_coord]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hBJ) (Real.sqrt_nonneg _))
      (eucNorm_nonneg _)) hLam0.le
  have hInd : ∀ t : ℕ,
      eucNorm (S.f (ntk_gdIter S t) - S.y) ≤ q ^ t * eucNorm r₀ ∧
      eucNorm (ntk_gdIter S t - S.w₀) ≤ (1 - q ^ t) * R ∧
      (∀ j : Fin p, |ntk_gdIter S t j - S.w₀ j| ≤ (1 - q ^ t) * (C_coord / Real.sqrt (w : ℝ))) := by
    intro t
    induction t with
    | zero =>
      refine ⟨by simp [ntk_gdIter, r₀], by simp [ntk_gdIter, eucNorm_zero], fun j => by simp [ntk_gdIter]⟩
    | succ t ih =>
      exact ntk_trajectory_step_invariant S hA hEtaLamLe hGramThresh hTaylorThresh t
        (ntk_gdIter S t) ih.1 ih.2.1 ih.2.2
  refine ⟨fun t => (hInd t).1, fun t => ?_, fun t j => ?_⟩
  · exact (hInd t).2.1.trans (by
      calc (1 - q ^ t) * R ≤ 1 * R :=
            mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hq_nn t]) hR_nn
        _ = R := one_mul R)
  · exact ((hInd t).2.2 j).trans (by
      calc (1 - q ^ t) * (C_coord / Real.sqrt (w : ℝ)) ≤ 1 * (C_coord / Real.sqrt (w : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hq_nn t]) (div_nonneg hC_nn hSqrtWPos.le)
        _ = C_coord / Real.sqrt (w : ℝ) := one_mul _)

/-! ## 4. Finite-Width Nonasymptotic Generalization (Arora–Du–Hu–Li–Wang 2019) -/

/-- Flip Rademacher sign at coordinate `k : Fin m` (involution on `Fin m → Bool`). -/
def ntk_flipAt {m : ℕ} (k : Fin m) (σ : Fin m → Bool) : Fin m → Bool :=
  fun j => if j = k then !(σ k) else σ j

theorem ntk_flipAt_invol {m : ℕ} (k : Fin m) : Function.Involutive (ntk_flipAt k) := by
  intro σ
  funext j
  dsimp only [ntk_flipAt]
  by_cases hj : j = k
  · subst hj; simp
  · simp [hj]

/-- Equivalence on `Fin m → Bool` flipping coordinate `k`. -/
def ntk_flipEquiv {m : ℕ} (k : Fin m) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun := ntk_flipAt k
  invFun := ntk_flipAt k
  left_inv := ntk_flipAt_invol k
  right_inv := ntk_flipAt_invol k

theorem ntk_sum_bool_pair {m : ℕ} (k : Fin m) (g : (Fin m → Bool) → ℝ) :
    2 * ∑ σ : Fin m → Bool, g σ =
      ∑ σ : Fin m → Bool, (g (Function.update σ k true) + g (Function.update σ k false)) := by
  have hInv : ∑ σ : Fin m → Bool, g σ = ∑ σ : Fin m → Bool, g (ntk_flipAt k σ) :=
    ((ntk_flipEquiv k).sum_comp g).symm
  have hDouble : 2 * ∑ σ : Fin m → Bool, g σ =
      ∑ σ : Fin m → Bool, (g σ + g (ntk_flipAt k σ)) := by
    rw [two_mul, Finset.sum_add_distrib]
    conv_lhs => rhs; rw [hInv]
  rw [hDouble]
  refine Finset.sum_congr rfl fun σ _ => ?_
  cases hσ : σ k
  · have hF : σ = Function.update σ k false := by
      funext j
      by_cases hj : j = k
      · subst hj; simp [hσ]
      · simp [Function.update, hj]
    have hT : ntk_flipAt k σ = Function.update σ k true := by
      funext j
      by_cases hj : j = k
      · subst hj; simp [ntk_flipAt, hσ]
      · simp [ntk_flipAt, Function.update, hj]
    rw [← hF, ← hT, add_comm]
  · have hT : σ = Function.update σ k true := by
      funext j
      by_cases hj : j = k
      · subst hj; simp [hσ]
      · simp [Function.update, hj]
    have hF : ntk_flipAt k σ = Function.update σ k false := by
      funext j
      by_cases hj : j = k
      · subst hj; simp [ntk_flipAt, hσ]
      · simp [ntk_flipAt, Function.update, hj]
    rw [← hT, ← hF]

/-- One-coordinate Ledoux–Talagrand contraction step over a nonempty finite set `A`. -/
theorem ntk_one_coord_contraction {α : Type*} (A : Finset α) (hA : A.Nonempty)
    (c : α → ℝ) (φ : ℝ → ℝ) (g : α → ℝ) {L : ℝ}
    (hLip : ∀ x y : ℝ, |φ x - φ y| ≤ L * |x - y|) :
    A.sup' hA (fun a => c a + φ (g a)) + A.sup' hA (fun a => c a - φ (g a)) ≤
      A.sup' hA (fun a => c a + L * g a) + A.sup' hA (fun a => c a - L * g a) := by
  obtain ⟨a₁, ha₁, hMax1⟩ := Finset.exists_mem_eq_sup' hA (fun a => c a + φ (g a))
  obtain ⟨a₂, ha₂, hMax2⟩ := Finset.exists_mem_eq_sup' hA (fun a => c a - φ (g a))
  rw [hMax1, hMax2]
  have hPhi : φ (g a₁) - φ (g a₂) ≤ L * |g a₁ - g a₂| := (abs_le.mp (hLip (g a₁) (g a₂))).2
  rcases le_total (g a₂) (g a₁) with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hPhi
    have h1 := Finset.le_sup' (fun a => c a + L * g a) ha₁
    have h2 := Finset.le_sup' (fun a => c a - L * g a) ha₂
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hPhi
    have hPhi2 : φ (g a₁) - φ (g a₂) ≤ L * (g a₂ - g a₁) := by linarith
    have h1 := Finset.le_sup' (fun a => c a + L * g a) ha₂
    have h2 := Finset.le_sup' (fun a => c a - L * g a) ha₁
    linarith

/-- **Finite-Sample Ledoux–Talagrand Contraction (`ntk_ledoux_talagrand_contraction`):**
For any family of `L`-Lipschitz scalar contractions `φ : Fin n → ℝ → ℝ` (`0 ≤ L`),
`empRademacher n (A.image (fun a i => φ i (a i))) ≤ L * empRademacher n A`. -/
theorem ntk_ledoux_talagrand_contraction {n : ℕ} (hn : 1 ≤ n)
    (A : Finset (Fin n → ℝ)) (hA : A.Nonempty)
    (φ : Fin n → ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ (i : Fin n) (x y : ℝ), |φ i x - φ i y| ≤ L * |x - y|) :
    empRademacher n (A.image (fun a i => φ i (a i))) (hA.image _) ≤
      L * empRademacher n A hA := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let ψ : Finset (Fin n) → (Fin n → ℝ) → (Fin n → ℝ) :=
    fun S a i => if i ∈ S then φ i (a i) else L * a i
  have hStep : ∀ S : Finset (Fin n),
      empRademacher n (A.image (ψ S)) (hA.image _) ≤ L * empRademacher n A hA := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      unfold empRademacher
      have hImg : ∀ σ : Fin n → Bool,
          (A.image (ψ ∅)).sup' (hA.image _) (fun a => (∑ i : Fin n, rademacherSign (σ i) * a i) / (n : ℝ)) =
            L * A.sup' hA (fun a => (∑ i : Fin n, rademacherSign (σ i) * a i) / (n : ℝ)) := by
        intro σ
        rw [Finset.sup'_image]
        change A.sup' hA (fun a => (∑ i : Fin n, rademacherSign (σ i) * ψ ∅ a i) / (n : ℝ)) = _
        have hFun : (fun a : Fin n → ℝ => (∑ i : Fin n, rademacherSign (σ i) * ψ ∅ a i) / (n : ℝ)) =
            fun a => L * ((∑ i : Fin n, rademacherSign (σ i) * a i) / (n : ℝ)) := by
          funext a
          simp only [ψ, Finset.notMem_empty, ↓reduceIte]
          calc (∑ i : Fin n, rademacherSign (σ i) * (L * a i)) / (n : ℝ)
              = (L * ∑ i : Fin n, rademacherSign (σ i) * a i) / (n : ℝ) := by
                rw [Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun i _ => by ring
            _ = L * ((∑ i : Fin n, rademacherSign (σ i) * a i) / (n : ℝ)) := by ring
        rw [hFun]
        obtain ⟨a₀, ha₀, hMax⟩ := Finset.exists_mem_eq_sup' hA
          (fun a => (∑ i : Fin n, rademacherSign (σ i) * a i) / (n : ℝ))
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le hA _ fun a ha => ?_
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun b => (∑ i : Fin n, rademacherSign (σ i) * b i) / (n : ℝ)) ha) hL
        · rw [hMax]
          exact Finset.le_sup' (fun b => L * ((∑ i : Fin n, rademacherSign (σ i) * b i) / (n : ℝ))) ha₀
      rw [Finset.sum_congr rfl fun σ _ => hImg σ, ← Finset.mul_sum]
      linarith
    | insert k S hkS ih =>
      refine le_trans ?_ ih
      unfold empRademacher
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h2 : (2 : ℝ) * ∑ σ : Fin n → Bool,
          (A.image (ψ (insert k S))).sup' (hA.image _)
            (fun a => (∑ i : Fin n, rademacherSign (σ i) * a i) / (n : ℝ)) ≤
          2 * ∑ σ : Fin n → Bool,
          (A.image (ψ S)).sup' (hA.image _)
            (fun a => (∑ i : Fin n, rademacherSign (σ i) * a i) / (n : ℝ)) := by
        rw [ntk_sum_bool_pair k, ntk_sum_bool_pair k]
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [Finset.sup'_image, Finset.sup'_image, Finset.sup'_image, Finset.sup'_image]
        let c : (Fin n → ℝ) → ℝ :=
          fun a => ∑ j ∈ Finset.univ.erase k, rademacherSign (σ j) * ψ S a j
        have hDecomp : ∀ (T : Finset (Fin n)) (b : Bool) (a : Fin n → ℝ),
            (∑ i : Fin n, rademacherSign (Function.update σ k b i) * ψ T a i) / (n : ℝ) =
              (∑ i ∈ Finset.univ.erase k, rademacherSign (σ i) * ψ T a i) / (n : ℝ) +
                rademacherSign b * (ψ T a k / (n : ℝ)) := by
          intro T b a
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
          have hRest : ∑ i ∈ Finset.univ.erase k, rademacherSign (Function.update σ k b i) * ψ T a i =
              ∑ i ∈ Finset.univ.erase k, rademacherSign (σ i) * ψ T a i := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [hRest, add_div, add_comm]
          congr 1
          ring
        have hCEq : ∀ a : Fin n → ℝ,
            (∑ i ∈ Finset.univ.erase k, rademacherSign (σ i) * ψ (insert k S) a i) / (n : ℝ) =
              c a / (n : ℝ) := by
          intro a
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          have hik : i ≠ k := Finset.ne_of_mem_erase hi
          simp [ψ, Finset.mem_insert, hik]
        have hNewT :
            (fun a => (∑ i : Fin n, rademacherSign (Function.update σ k true i) * ψ (insert k S) a i) / (n : ℝ)) =
              fun a => c a / (n : ℝ) + φ k (a k) / (n : ℝ) := by
          funext a
          rw [hDecomp (insert k S) true a, hCEq a]
          simp [ψ, rademacherSign]
        have hNewF :
            (fun a => (∑ i : Fin n, rademacherSign (Function.update σ k false i) * ψ (insert k S) a i) / (n : ℝ)) =
              fun a => c a / (n : ℝ) - φ k (a k) / (n : ℝ) := by
          funext a
          rw [hDecomp (insert k S) false a, hCEq a]
          simp [ψ, rademacherSign]
          ring
        have hOldT :
            (fun a => (∑ i : Fin n, rademacherSign (Function.update σ k true i) * ψ S a i) / (n : ℝ)) =
              fun a => c a / (n : ℝ) + (L / (n : ℝ)) * a k := by
          funext a
          rw [hDecomp S true a]
          simp [ψ, hkS, rademacherSign, c]
          ring
        have hOldF :
            (fun a => (∑ i : Fin n, rademacherSign (Function.update σ k false i) * ψ S a i) / (n : ℝ)) =
              fun a => c a / (n : ℝ) - (L / (n : ℝ)) * a k := by
          funext a
          rw [hDecomp S false a]
          simp [ψ, hkS, rademacherSign, c]
          ring
        change A.sup' hA (fun a => (∑ i : Fin n, rademacherSign (Function.update σ k true i) * ψ (insert k S) a i) / (n : ℝ)) +
            A.sup' hA (fun a => (∑ i : Fin n, rademacherSign (Function.update σ k false i) * ψ (insert k S) a i) / (n : ℝ)) ≤
          A.sup' hA (fun a => (∑ i : Fin n, rademacherSign (Function.update σ k true i) * ψ S a i) / (n : ℝ)) +
            A.sup' hA (fun a => (∑ i : Fin n, rademacherSign (Function.update σ k false i) * ψ S a i) / (n : ℝ))
        rw [hNewT, hNewF, hOldT, hOldF]
        refine ntk_one_coord_contraction A hA (fun a => c a / (n : ℝ))
          (fun u => φ k u / (n : ℝ)) (fun a => a k) ?_
        intro x y
        rw [← sub_div, abs_div, abs_of_pos hnPos, div_le_iff₀ hnPos]
        calc |φ k x - φ k y|
            ≤ L * |x - y| := hLip k x y
          _ = (L / (n : ℝ)) * |x - y| * (n : ℝ) := by field_simp [hnPos.ne']
      linarith
  have hFin : (A.image (fun a i => φ i (a i))) = A.image (ψ Finset.univ) := by
    ext v
    simp [ψ]
  have hEqRad : empRademacher n (A.image (fun a i => φ i (a i))) (hA.image _) =
      empRademacher n (A.image (ψ Finset.univ)) (hA.image _) := by
    congr 1
  rw [hEqRad]
  exact hStep Finset.univ

/-- **Empirical Rademacher Complexity of an `ℓ₂`-Ball (`ntk_l2_ball_empRademacher_le`):**
For `n ≥ 1`, `∀ i, ‖φ i‖₂ ≤ M_x`, and ANY finite set `F ⊆ {v | ‖v‖₂ ≤ B_w}`,
`empRademacher n (F.image (fun v i => eucDot v (φ i))) ≤ B_w * M_x / √n` (independent of `|F|` and `p`). -/
theorem ntk_l2_ball_empRademacher_le {n p : ℕ} (hn : 1 ≤ n)
    (φ : Fin n → Fin p → ℝ) {B_w M_x : ℝ} (hBw : 0 ≤ B_w) (hMx : 0 ≤ M_x)
    (hPhi : ∀ i : Fin n, eucNorm (φ i) ≤ M_x)
    (F : Finset (Fin p → ℝ)) (hF : F.Nonempty) (hFBall : ∀ v ∈ F, eucNorm v ≤ B_w) :
    empRademacher n (F.image (fun v i => eucDot v (φ i))) (hF.image _) ≤
      B_w * M_x / Real.sqrt (n : ℝ) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let Z : (Fin n → Bool) → ℝ :=
    fun σ => eucNorm (∑ i : Fin n, rademacherSign (σ i) • φ i)
  have hSupBound : ∀ σ : Fin n → Bool,
      (F.image (fun v i => eucDot v (φ i))).sup' (hF.image _)
        (fun a => (∑ i : Fin n, rademacherSign (σ i) * a i) / (n : ℝ)) ≤
        (B_w / (n : ℝ)) * Z σ := by
    intro σ
    rw [Finset.sup'_image]
    refine Finset.sup'_le hF _ fun v hv => ?_
    have hDotSum : ∑ i : Fin n, rademacherSign (σ i) * eucDot v (φ i) =
        eucDot v (∑ i : Fin n, rademacherSign (σ i) • φ i) := by
      unfold eucDot
      calc ∑ i : Fin n, rademacherSign (σ i) * ∑ j : Fin p, v j * φ i j
          = ∑ i : Fin n, ∑ j : Fin p, v j * (rademacherSign (σ i) * φ i j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin p, v j * ∑ i : Fin n, rademacherSign (σ i) * φ i j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ j : Fin p, v j * (∑ i : Fin n, rademacherSign (σ i) • φ i) j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_apply]
            simp only [Pi.smul_apply, smul_eq_mul]
    change (∑ i : Fin n, rademacherSign (σ i) * eucDot v (φ i)) / (n : ℝ) ≤ (B_w / (n : ℝ)) * Z σ
    rw [hDotSum]
    have hCS := eucDot_le_mul_eucNorm v (∑ i : Fin n, rademacherSign (σ i) • φ i)
    have hMul := mul_le_mul_of_nonneg_right (hFBall v hv)
      (eucNorm_nonneg (∑ i : Fin n, rademacherSign (σ i) • φ i))
    calc eucDot v (∑ i : Fin n, rademacherSign (σ i) • φ i) / (n : ℝ)
        ≤ (B_w * Z σ) / (n : ℝ) := div_le_div_of_nonneg_right (hCS.trans hMul) hnPos.le
      _ = (B_w / (n : ℝ)) * Z σ := by ring
  have hAvg : empRademacher n (F.image (fun v i => eucDot v (φ i))) (hF.image _) ≤
      (B_w / (n : ℝ)) * ((1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool, Z σ) := by
    unfold empRademacher
    have hSum := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => hSupBound σ
    rw [← Finset.mul_sum] at hSum
    have hMul := mul_le_mul_of_nonneg_left hSum (by positivity : (0 : ℝ) ≤ 1 / (2 ^ n : ℝ))
    linarith
  have hRadOrtho : ∀ i j : Fin n,
      ∑ σ : Fin n → Bool, rademacherSign (σ i) * rademacherSign (σ j) =
        if i = j then (2 ^ n : ℝ) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hSq1 : ∀ σ : Fin n → Bool, rademacherSign (σ i) * rademacherSign (σ i) = 1 := by
        intro σ
        cases hσ : σ i <;> norm_num [rademacherSign, hσ]
      simp [hSq1]
    · rw [if_neg hij]
      have hFlip : ∑ σ : Fin n → Bool, rademacherSign (σ i) * rademacherSign (σ j) =
          ∑ σ : Fin n → Bool,
            rademacherSign (ntk_flipAt i σ i) * rademacherSign (ntk_flipAt i σ j) :=
        ((ntk_flipEquiv i).sum_comp fun σ => rademacherSign (σ i) * rademacherSign (σ j)).symm
      have hNeg : ∑ σ : Fin n → Bool,
            rademacherSign (ntk_flipAt i σ i) * rademacherSign (ntk_flipAt i σ j) =
          -∑ σ : Fin n → Bool, rademacherSign (σ i) * rademacherSign (σ j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [ntk_flipAt, ↓reduceIte, if_neg (Ne.symm hij), rademacherSign_not]
        ring
      linarith
  have hSqSum : ∑ σ : Fin n → Bool, (Z σ) ^ 2 ≤ (2 ^ n : ℝ) * ((n : ℝ) * M_x ^ 2) := by
    have hExpand : ∀ σ : Fin n → Bool,
        (Z σ) ^ 2 = ∑ i : Fin n, ∑ j : Fin n,
          (rademacherSign (σ i) * rademacherSign (σ j)) * eucDot (φ i) (φ j) := by
      intro σ
      dsimp only [Z]
      rw [eucNorm_sq]
      unfold eucSqNorm eucDot
      have hCoord : ∀ pIdx : Fin p,
          (∑ i : Fin n, rademacherSign (σ i) • φ i) pIdx *
            (∑ j : Fin n, rademacherSign (σ j) • φ j) pIdx =
          ∑ i : Fin n, ∑ j : Fin n,
            (rademacherSign (σ i) * rademacherSign (σ j)) * (φ i pIdx * φ j pIdx) := by
        intro pIdx
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hCoord]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hExpand]
    rw [Finset.sum_comm]
    have hInner :
        ∑ i : Fin n, ∑ σ : Fin n → Bool, ∑ j : Fin n,
          (rademacherSign (σ i) * rademacherSign (σ j)) * eucDot (φ i) (φ j) =
        (2 ^ n : ℝ) * ∑ i : Fin n, eucSqNorm (φ i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      have hTerm : ∑ j : Fin n, ∑ σ : Fin n → Bool,
            (rademacherSign (σ i) * rademacherSign (σ j)) * eucDot (φ i) (φ j) =
          (2 ^ n : ℝ) * eucSqNorm (φ i) := by
        have hFactor : ∀ j : Fin n,
            ∑ σ : Fin n → Bool,
              (rademacherSign (σ i) * rademacherSign (σ j)) * eucDot (φ i) (φ j) =
            (if i = j then (2 ^ n : ℝ) else 0) * eucDot (φ i) (φ j) := by
          intro j
          rw [← Finset.sum_mul, hRadOrtho i j]
        simp_rw [hFactor]
        rw [Finset.sum_eq_single i]
        · simp [eucSqNorm]
        · intro b _ hb
          simp [Ne.symm hb]
        · intro hMem
          exact absurd (Finset.mem_univ i) hMem
      exact hTerm
    rw [hInner]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ i : Fin n, eucSqNorm (φ i)
        ≤ ∑ _i : Fin n, M_x ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← eucNorm_sq]
          exact pow_le_pow_left₀ (eucNorm_nonneg _) (hPhi i) 2
      _ = (n : ℝ) * M_x ^ 2 := by simp
  have hCauchy : ((1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool, Z σ) ^ 2 ≤ (n : ℝ) * M_x ^ 2 := by
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
      (fun _ => (1 : ℝ)) Z
    have hOnes : ∑ _σ : Fin n → Bool, (1 : ℝ) ^ 2 = (2 ^ n : ℝ) := by simp
    simp only [one_mul] at hCS
    rw [hOnes] at hCS
    have hBound2 : (∑ σ : Fin n → Bool, Z σ) ^ 2 ≤ (2 ^ n : ℝ) ^ 2 * ((n : ℝ) * M_x ^ 2) := by
      calc (∑ σ : Fin n → Bool, Z σ) ^ 2
          ≤ (2 ^ n : ℝ) * ∑ σ : Fin n → Bool, (Z σ) ^ 2 := hCS
        _ ≤ (2 ^ n : ℝ) * ((2 ^ n : ℝ) * ((n : ℝ) * M_x ^ 2)) :=
            mul_le_mul_of_nonneg_left hSqSum (by positivity)
        _ = (2 ^ n : ℝ) ^ 2 * ((n : ℝ) * M_x ^ 2) := by ring
    rw [mul_pow, one_div, inv_pow]
    have h2Pos : (0 : ℝ) < (2 ^ n : ℝ) ^ 2 := by positivity
    rw [inv_mul_le_iff₀ h2Pos]
    exact hBound2
  have hJensen : (1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool, Z σ ≤ Real.sqrt (n : ℝ) * M_x := by
    have hSqrt := Real.sqrt_le_sqrt hCauchy
    have hMeanNN : 0 ≤ (1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool, Z σ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ => eucNorm_nonneg _)
    rw [Real.sqrt_sq hMeanNN, Real.sqrt_mul hnPos.le, Real.sqrt_sq hMx] at hSqrt
    exact hSqrt
  have hStep : (B_w / (n : ℝ)) * ((1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool, Z σ) ≤
      B_w * M_x / Real.sqrt (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hJensen (div_nonneg hBw hnPos.le)
    refine h1.trans (le_of_eq ?_)
    have hSqrtPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnPos
    have hSq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnPos.le
    calc (B_w / (n : ℝ)) * (Real.sqrt (n : ℝ) * M_x)
        = (B_w * M_x * Real.sqrt (n : ℝ)) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [hSq]; ring
      _ = B_w * M_x / Real.sqrt (n : ℝ) := by
          field_simp [hSqrtPos.ne']
  exact hAvg.trans hStep

/-- **Finite-Width Gram Quadratic-Form Perturbation (`ntk_gram_inv_quad_perturbation`):**
If `K₀` and `K_∞` are symmetric, `K_∞ ≽ lam0 I` (`lam0 > 0`), `‖K₀ - K_∞‖_op ≤ t * lam0` with
`0 ≤ t ≤ 1 / 2`, and `K₀ *ᵥ α₀ = y`, `K_∞ *ᵥ α_∞ = y`, then
`√(yᵀ α₀) ≤ √(yᵀ α_∞) + t * √(yᵀ α_∞)` (zero `w^{-1/4}` loss). -/
theorem ntk_gram_inv_quad_perturbation {n : ℕ}
    {K₀ K_inf : Fin n → Fin n → ℝ}
    (hSymmInf : matrixConc_IsSymm K_inf)
    {lam0 t : ℝ} (hLam0 : 0 < lam0) (ht0 : 0 ≤ t) (htHalf : t ≤ 1 / 2)
    (hEigInf : lam0 ≤ ntk_lambdaMin K_inf)
    (hOpDiff : matrixConc_opNorm (fun i j => K₀ i j - K_inf i j) ≤ t * lam0)
    {y α₀ α_inf : Fin n → ℝ}
    (hSol0 : matVec K₀ α₀ = y) (hSolInf : matVec K_inf α_inf = y) :
    Real.sqrt (eucDot y α₀) ≤ Real.sqrt (eucDot y α_inf) + t * Real.sqrt (eucDot y α_inf) := by
  have hLoew : ∀ v : Fin n → ℝ, (1 - t) * eucDot v (matVec K_inf v) ≤ eucDot v (matVec K₀ v) := by
    intro v
    have hInf := le_trans (mul_le_mul_of_nonneg_right hEigInf (eucSqNorm_nonneg v))
      (ntk_lambdaMin_mul_eucSqNorm_le K_inf v)
    have hDiff := matrixConc_abs_quad_le_opNorm (fun i j => K₀ i j - K_inf i j) v
    have hEq : eucDot v (matVec K₀ v) =
        eucDot v (matVec K_inf v) + eucDot v (matVec (fun i j => K₀ i j - K_inf i j) v) := by
      rw [matrixConc_matVec_sub_mat, eucDot_sub_right]
      ring
    have hSub : - (t * lam0 * eucSqNorm v) ≤ eucDot v (matVec (fun i j => K₀ i j - K_inf i j) v) := by
      have h1 := (abs_le.mp hDiff).1
      nlinarith [mul_le_mul_of_nonneg_right hOpDiff (eucSqNorm_nonneg v)]
    nlinarith [ht0]
  have hPsdInf : ∀ v : Fin n → ℝ, 0 ≤ eucDot v (matVec K_inf v) := fun v =>
    le_trans (mul_nonneg hLam0.le (eucSqNorm_nonneg v))
      (le_trans (mul_le_mul_of_nonneg_right hEigInf (eucSqNorm_nonneg v))
        (ntk_lambdaMin_mul_eucSqNorm_le K_inf v))
  have hBilinCS : ∀ u v : Fin n → ℝ,
      (eucDot u (matVec K_inf v)) ^ 2 ≤ eucDot u (matVec K_inf u) * eucDot v (matVec K_inf v) := by
    intro u v
    have hCS := psd_bilinear_cauchy_schwarz ⊤ (fun x => matVec K_inf x)
      (fun x _ z _ => matrixConc_matVec_add K_inf x z)
      (fun c x _ => matrixConc_matVec_smul K_inf c x)
      (fun x _ z _ => by rw [eucDot_comm, matrixConc_eucDot_matVec_symm hSymmInf, eucDot_comm])
      (fun x _ => by rw [eucDot_comm]; exact hPsdInf x)
      (u := u) (v := v) (Submodule.mem_top) (Submodule.mem_top)
    dsimp only at hCS
    rw [eucDot_comm (matVec K_inf u) v, eucDot_comm (matVec K_inf u) u,
      eucDot_comm (matVec K_inf v) v] at hCS
    calc (eucDot u (matVec K_inf v)) ^ 2
        = (eucDot v (matVec K_inf u)) ^ 2 := by rw [matrixConc_eucDot_matVec_symm hSymmInf]
      _ ≤ eucDot u (matVec K_inf u) * eucDot v (matVec K_inf v) := hCS
  have hY0_nn : 0 ≤ eucDot y α₀ := by
    rw [← hSol0, eucDot_comm]
    have h0 := hLoew α₀
    have hInf := hPsdInf α₀
    nlinarith
  have hYInf_nn : 0 ≤ eucDot y α_inf := by
    rw [← hSolInf, eucDot_comm]
    exact hPsdInf α_inf
  have hQuadRatio : eucDot y α₀ ≤ (1 - t)⁻¹ * eucDot y α_inf := by
    have h1 : eucDot y α₀ = eucDot α₀ (matVec K_inf α_inf) := by rw [hSolInf, eucDot_comm]
    have h2 : (1 - t) * eucDot α₀ (matVec K_inf α₀) ≤ eucDot y α₀ := by
      conv_rhs => rw [← hSol0, eucDot_comm]
      exact hLoew α₀
    have hCS := hBilinCS α₀ α_inf
    rw [← h1] at hCS
    have hInfVal : eucDot α_inf (matVec K_inf α_inf) = eucDot y α_inf := by
      rw [hSolInf, eucDot_comm]
    rw [hInfVal] at hCS
    have h1mt : 0 < 1 - t := by linarith
    rcases eq_or_lt_of_le hY0_nn with h0 | hPos
    · rw [← h0]
      exact mul_nonneg (inv_nonneg.mpr h1mt.le) hYInf_nn
    · have hMul1 : (1 - t) * (eucDot y α₀) ^ 2 ≤
          ((1 - t) * eucDot α₀ (matVec K_inf α₀)) * eucDot y α_inf := by
        calc (1 - t) * (eucDot y α₀) ^ 2
            ≤ (1 - t) * (eucDot α₀ (matVec K_inf α₀) * eucDot y α_inf) :=
              mul_le_mul_of_nonneg_left hCS h1mt.le
          _ = ((1 - t) * eucDot α₀ (matVec K_inf α₀)) * eucDot y α_inf := by ring
      have hMul2 : ((1 - t) * eucDot α₀ (matVec K_inf α₀)) * eucDot y α_inf ≤
          eucDot y α₀ * eucDot y α_inf :=
        mul_le_mul_of_nonneg_right h2 hYInf_nn
      have h3 : (1 - t) * eucDot y α₀ ≤ eucDot y α_inf := by nlinarith [hPos]
      exact (le_inv_mul_iff₀ h1mt).mpr h3
  have hInvLe : (1 - t)⁻¹ ≤ (1 + t) ^ 2 := by
    have h1mt : 0 < 1 - t := by linarith
    rw [inv_le_iff_one_le_mul₀' h1mt]
    have hPoly : (1 - t) * (1 + t) ^ 2 - 1 = t * (1 - t - t ^ 2) := by ring
    have hFactor : 0 ≤ t * (1 - t - t ^ 2) := by nlinarith [ht0, htHalf]
    linarith
  have hSqLe : eucDot y α₀ ≤ ((1 + t) * Real.sqrt (eucDot y α_inf)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hYInf_nn]
    exact hQuadRatio.trans (mul_le_mul_of_nonneg_right hInvLe hYInf_nn)
  have hSqrt := Real.sqrt_le_sqrt hSqLe
  rw [Real.sqrt_sq (mul_nonneg (by linarith) (Real.sqrt_nonneg _))] at hSqrt
  linarith

/-- Uniform high-probability generalization bound on any compact `ℓ₂`-ball `{v | ‖v‖₂ ≤ B_w}`
for `[0, 1]`-bounded `L_ℓ`-Lipschitz losses over linearized NTK predictors. -/
theorem ntk_rademacher_ball_generalization {X Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] {n p w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (xOf : Z → X) (φ : X → Fin p → ℝ) (f₀ : X → ℝ)
    (ℓ : ℝ → Z → ℝ) {L_ℓ M_x B_w δ : ℝ}
    (hLℓ : 0 < L_ℓ) (hMx : 0 < M_x) (hBw : 0 ≤ B_w) (hδPos : 0 < δ) (hδLe : δ ≤ 1)
    (hPhi : ∀ x : X, eucNorm (φ x) ≤ M_x)
    (hLossMeas : ∀ v : Fin p → ℝ, Measurable (fun z => ℓ (f₀ (xOf z) + eucDot v (φ (xOf z))) z))
    (hLossBound : ∀ (u : ℝ) (z : Z), ℓ u z ∈ Set.Icc (0 : ℝ) 1)
    (hLossLip : ∀ (u₁ u₂ : ℝ) (z : Z), |ℓ u₁ z - ℓ u₂ z| ≤ L_ℓ * |u₁ - u₂|) :
    ∃ E : Set (Fin n → Z), (draws D n) E ≤ ENNReal.ofReal δ ∧
      ∀ s ∉ E, ∀ v : Fin p → ℝ, eucNorm v ≤ B_w →
        risk D (fun z => ℓ (f₀ (xOf z) + eucDot v (φ (xOf z))) z) ≤
          empRisk s (fun z => ℓ (f₀ (xOf z) + eucDot v (φ (xOf z))) z) +
            2 * L_ℓ * M_x * B_w / Real.sqrt (n : ℝ) + 1 / Real.sqrt (w : ℝ) +
            Real.sqrt (Real.log (1 / δ) / (2 * (n : ℝ))) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hwPos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSqrtWPos : 0 < Real.sqrt (w : ℝ) := Real.sqrt_pos.mpr hwPos
  let ε₀ : ℝ := 1 / (2 * L_ℓ * M_x * Real.sqrt (w : ℝ))
  have hε₀Pos : 0 < ε₀ := by positivity
  -- Extract a deterministic finite `ε₀`-cover `F` of the compact `B_w`-ball in `Fin p → ℝ`.
  haveI : ProperSpace (EuclideanSpace ℝ (Fin p)) := FiniteDimensional.proper ℝ _
  have hComp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) B_w) :=
    isCompact_closedBall 0 B_w
  have hCov : Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) B_w ⊆
      ⋃ y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) B_w, Metric.ball y.1 ε₀ := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self hε₀Pos⟩
  obtain ⟨t, ht⟩ := hComp.elim_finite_subcover
    (fun y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) B_w => Metric.ball y.1 ε₀)
    (fun _ => Metric.isOpen_ball) hCov
  let F : Finset (Fin p → ℝ) := t.image (fun y => WithLp.ofLp y.1)
  have h0Mem : (0 : EuclideanSpace ℝ (Fin p)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) B_w := by
    simp [Metric.mem_closedBall, dist_self, hBw]
  have h0Cov := ht h0Mem
  simp only [Set.mem_iUnion, exists_prop] at h0Cov
  obtain ⟨y₀, hy₀t, _⟩ := h0Cov
  have hF : F.Nonempty := ⟨WithLp.ofLp y₀.1, Finset.mem_image.mpr ⟨y₀, hy₀t, rfl⟩⟩
  have hFBall : ∀ v ∈ F, eucNorm v ≤ B_w := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨y, _, rfl⟩
    have hyBall := y.2
    rw [Metric.mem_closedBall, dist_zero_right, eucSpace_norm_eq_eucNorm] at hyBall
    exact hyBall
  have hFCover : ∀ v : Fin p → ℝ, eucNorm v ≤ B_w → ∃ u ∈ F, eucNorm (v - u) ≤ ε₀ := by
    intro v hv
    have hvBall : (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin p)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) B_w := by
      rw [Metric.mem_closedBall, dist_zero_right, eucSpace_norm_eq_eucNorm]
      exact hv
    have hV := ht hvBall
    simp only [Set.mem_iUnion, exists_prop] at hV
    obtain ⟨y, hyt, hyDist⟩ := hV
    refine ⟨WithLp.ofLp y.1, Finset.mem_image.mpr ⟨y, hyt, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hyDist
    rw [← eucSpace_norm_eq_eucNorm]
    have hEq : (WithLp.toLp 2 (v - WithLp.ofLp y.1) : EuclideanSpace ℝ (Fin p)) =
        WithLp.toLp 2 v - y.1 := rfl
    rw [hEq]
    exact hyDist.le
  -- Now prove the expected supremum bound on `F` via symmetrization + Ledoux–Talagrand + `ℓ₂`-ball Rademacher.
  let ℓ_lin : (Fin p → ℝ) → Z → ℝ := fun v z => ℓ (f₀ (xOf z) + eucDot v (φ (xOf z))) z
  let P : Measure (Fin n → Z) := draws D n
  let P2 : Measure ((Fin n → Z) × (Fin n → Z)) := P.prod P
  let gLHS : (Fin n → Z) → ℝ :=
    fun s => F.sup' hF (fun v => risk D (ℓ_lin v) - empRisk s (ℓ_lin v))
  let gPair : ((Fin n → Z) × (Fin n → Z)) → ℝ :=
    fun p => F.sup' hF (fun v => empRisk p.2 (ℓ_lin v) - empRisk p.1 (ℓ_lin v))
  have hEmpRange : ∀ (v : Fin p → ℝ) (s : Fin n → Z), empRisk s (ℓ_lin v) ∈ Set.Icc (0 : ℝ) 1 := by
    intro v s
    unfold empRisk
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun i _ => (hLossBound _ _).1) hnPos.le
    · rw [div_le_one hnPos]
      calc ∑ i : Fin n, ℓ_lin v (s i) ≤ ∑ _i : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => (hLossBound _ _).2
        _ = (n : ℝ) := by simp
  have hRiskRange : ∀ v : Fin p → ℝ, risk D (ℓ_lin v) ∈ Set.Icc (0 : ℝ) 1 := by
    intro v
    have hInt : Integrable (ℓ_lin v) D :=
      Integrable.of_mem_Icc 0 1 (hLossMeas v).aemeasurable (ae_of_all _ fun z => hLossBound _ z)
    constructor
    · exact integral_nonneg fun z => (hLossBound _ z).1
    · calc risk D (ℓ_lin v) = ∫ z, ℓ_lin v z ∂D := rfl
        _ ≤ ∫ _z, (1 : ℝ) ∂D := integral_mono hInt (integrable_const 1) fun z => (hLossBound _ z).2
        _ = 1 := by simp [integral_const]
  have hgLHS_meas : Measurable gLHS :=
    measurable_finset_sup' F hF _ fun v _ => measurable_const.sub (measurable_empRisk (hLossMeas v))
  have hgLHS_bound : ∀ s, |gLHS s| ≤ 1 := by
    intro s
    rw [abs_le]
    constructor
    · obtain ⟨v₀, hv₀⟩ := hF
      have hle := Finset.le_sup' (fun v => risk D (ℓ_lin v) - empRisk s (ℓ_lin v)) hv₀
      linarith [(hRiskRange v₀).1, (hEmpRange v₀ s).2]
    · refine Finset.sup'_le hF _ fun v _ => ?_
      linarith [(hRiskRange v).2, (hEmpRange v s).1]
  have hgLHS_int : Integrable gLHS P :=
    Integrable.of_mem_Icc (-1) 1 hgLHS_meas.aemeasurable
      (ae_of_all _ fun s => abs_le.mp (hgLHS_bound s))
  have hgPair_meas : Measurable gPair :=
    measurable_finset_sup' F hF _ fun v _ =>
      ((measurable_empRisk (hLossMeas v)).comp measurable_snd).sub
        ((measurable_empRisk (hLossMeas v)).comp measurable_fst)
  have hgPair_int : Integrable gPair P2 := by
    refine Integrable.of_mem_Icc (-1) 1 hgPair_meas.aemeasurable (ae_of_all _ fun p => ?_)
    constructor
    · obtain ⟨v₀, hv₀⟩ := hF
      have hle := Finset.le_sup' (fun v => empRisk p.2 (ℓ_lin v) - empRisk p.1 (ℓ_lin v)) hv₀
      linarith [(hEmpRange v₀ p.2).1, (hEmpRange v₀ p.1).2]
    · refine Finset.sup'_le hF _ fun v _ => ?_
      linarith [(hEmpRange v p.2).2, (hEmpRange v p.1).1]
  have hStep1 : ∫ s, gLHS s ∂P ≤ ∫ p, gPair p ∂P2 := by
    rw [MeasureTheory.integral_prod gPair hgPair_int]
    refine integral_mono hgLHS_int hgPair_int.integral_prod_left fun s => ?_
    refine Finset.sup'_le hF _ fun v hv => ?_
    have hExp : risk D (ℓ_lin v) - empRisk s (ℓ_lin v) =
        ∫ s', (empRisk s' (ℓ_lin v) - empRisk s (ℓ_lin v)) ∂P := by
      have hIntS' : Integrable (fun s' => empRisk s' (ℓ_lin v)) P :=
        Integrable.of_mem_Icc 0 1 (measurable_empRisk (hLossMeas v)).aemeasurable
          (ae_of_all _ fun s' => hEmpRange v s')
      rw [integral_sub hIntS' (integrable_const _),
        integral_empRisk_eq_risk D hn (hLossMeas v) (fun z => hLossBound _ z),
        integral_const, probReal_univ, one_smul]
    rw [hExp]
    have hIntDiff : Integrable (fun s' => empRisk s' (ℓ_lin v) - empRisk s (ℓ_lin v)) P :=
      (Integrable.of_mem_Icc 0 1 (measurable_empRisk (hLossMeas v)).aemeasurable
        (ae_of_all _ fun s' => hEmpRange v s')).sub (integrable_const _)
    have hIntSlice : Integrable (fun s' => gPair (s, s')) P := by
      refine Integrable.of_mem_Icc (-1) 1
        (hgPair_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
        (ae_of_all _ fun s' => ?_)
      constructor
      · obtain ⟨v₀, hv₀⟩ := hF
        have hle := Finset.le_sup' (fun v' => empRisk s' (ℓ_lin v') - empRisk s (ℓ_lin v')) hv₀
        linarith [(hEmpRange v₀ s').1, (hEmpRange v₀ s).2]
      · refine Finset.sup'_le hF _ fun v' _ => ?_
        linarith [(hEmpRange v' s').2, (hEmpRange v' s).1]
    exact integral_mono hIntDiff hIntSlice fun s' =>
      Finset.le_sup' (fun v' => empRisk s' (ℓ_lin v') - empRisk s (ℓ_lin v')) hv
  have hSwapEq : ∀ σ : Fin n → Bool, ∫ p, gPair p ∂P2 = ∫ p, gPair (swapByEquiv σ p) ∂P2 :=
    fun σ => ((measurePreserving_swapByEquiv D σ).integral_comp' gPair).symm
  have hSwapInt : ∀ σ : Fin n → Bool, Integrable (fun p => gPair (swapByEquiv σ p)) P2 :=
    fun σ => ((measurePreserving_swapByEquiv D σ).integrable_comp_emb
      (swapByEquiv σ).measurableEmbedding).mpr hgPair_int
  let symIntegrand : ((Fin n → Z) × (Fin n → Z)) → ℝ :=
    fun p => (1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool, gPair (swapByEquiv σ p)
  have hStep2 : ∫ p, gPair p ∂P2 = ∫ p, symIntegrand p ∂P2 := by
    have hCard : (Fintype.card (Fin n → Bool) : ℝ) = (2 ^ n : ℝ) := by
      simp [Fintype.card_bool, Fintype.card_fin]
    have h2nPos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    dsimp only [symIntegrand]
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun σ _ => hSwapInt σ)]
    rw [Finset.sum_congr rfl fun σ _ => (hSwapEq σ).symm, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hCard]
    field_simp [h2nPos.ne']
  let radBound : ℝ := 2 * L_ℓ * M_x * B_w / Real.sqrt (n : ℝ)
  have hPointwise : ∀ p : (Fin n → Z) × (Fin n → Z), symIntegrand p ≤ radBound := by
    rintro ⟨s, s'⟩
    have hTerm : ∀ σ : Fin n → Bool,
        gPair (swapByEquiv σ (s, s')) ≤
          F.sup' hF (fun v => (∑ i : Fin n, rademacherSign (σ i) * ℓ_lin v (s' i)) / (n : ℝ)) +
          F.sup' hF (fun v => (∑ i : Fin n, rademacherSign (!(σ i)) * ℓ_lin v (s i)) / (n : ℝ)) := by
      intro σ
      rw [swapByEquiv_apply]
      refine Finset.sup'_le hF _ fun v hv => ?_
      have hSplitDiff :
          empRisk (fun i => if σ i then s' i else s i) (ℓ_lin v) -
            empRisk (fun i => if σ i then s i else s' i) (ℓ_lin v) =
          (∑ i : Fin n, rademacherSign (σ i) * ℓ_lin v (s' i)) / (n : ℝ) +
            (∑ i : Fin n, rademacherSign (!(σ i)) * ℓ_lin v (s i)) / (n : ℝ) := by
        unfold empRisk
        rw [← sub_div, ← add_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        cases hσ : σ i <;> simp [rademacherSign, hσ] <;> ring
      rw [hSplitDiff]
      exact add_le_add
        (Finset.le_sup' (fun v' => (∑ i : Fin n, rademacherSign (σ i) * ℓ_lin v' (s' i)) / (n : ℝ)) hv)
        (Finset.le_sup' (fun v' => (∑ i : Fin n, rademacherSign (!(σ i)) * ℓ_lin v' (s i)) / (n : ℝ)) hv)
    let lossImg : (Fin n → Z) → Finset (Fin n → ℝ) := fun u => F.image (fun v i => ℓ_lin v (u i))
    let linImg : (Fin n → Z) → Finset (Fin n → ℝ) :=
      fun u => F.image (fun v i => eucDot v (φ (xOf (u i))))
    have hAvgLe : symIntegrand (s, s') ≤
        empRademacher n (lossImg s') (hF.image _) + empRademacher n (lossImg s) (hF.image _) := by
      dsimp only [symIntegrand]
      have hSumLe :
          ∑ σ : Fin n → Bool, gPair (swapByEquiv σ (s, s')) ≤
            (∑ σ : Fin n → Bool,
              F.sup' hF (fun v => (∑ i : Fin n, rademacherSign (σ i) * ℓ_lin v (s' i)) / (n : ℝ))) +
            (∑ σ : Fin n → Bool,
              F.sup' hF (fun v => (∑ i : Fin n, rademacherSign (!(σ i)) * ℓ_lin v (s i)) / (n : ℝ))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun σ _ => hTerm σ
      have hFlip :
          ∑ σ : Fin n → Bool,
            F.sup' hF (fun v => (∑ i : Fin n, rademacherSign (!(σ i)) * ℓ_lin v (s i)) / (n : ℝ)) =
          ∑ σ : Fin n → Bool,
            F.sup' hF (fun v => (∑ i : Fin n, rademacherSign (σ i) * ℓ_lin v (s i)) / (n : ℝ)) :=
        (negSignEquiv n).sum_comp
          (fun σ => F.sup' hF (fun v => (∑ i : Fin n, rademacherSign (σ i) * ℓ_lin v (s i)) / (n : ℝ)))
      rw [hFlip] at hSumLe
      have hImg : ∀ (u : Fin n → Z) (σ : Fin n → Bool),
          F.sup' hF (fun v => (∑ i : Fin n, rademacherSign (σ i) * ℓ_lin v (u i)) / (n : ℝ)) =
          (lossImg u).sup' (hF.image _)
            (fun a => (∑ i : Fin n, rademacherSign (σ i) * a i) / (n : ℝ)) := by
        intro u σ
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le hF _ fun v hv => ?_
          exact Finset.le_sup'
            (fun (a : Fin n → ℝ) => (∑ i : Fin n, rademacherSign (σ i) * a i) / (n : ℝ))
            (Finset.mem_image_of_mem (fun v i => ℓ_lin v (u i)) hv)
        · refine Finset.sup'_le (hF.image _) _ fun a ha => ?_
          rcases Finset.mem_image.mp ha with ⟨v, hv, rfl⟩
          exact Finset.le_sup'
            (fun v' => (∑ i : Fin n, rademacherSign (σ i) * ℓ_lin v' (u i)) / (n : ℝ)) hv
      have hMul := mul_le_mul_of_nonneg_left hSumLe (by positivity : (0 : ℝ) ≤ 1 / (2 ^ n : ℝ))
      rw [mul_add] at hMul
      refine hMul.trans (le_of_eq ?_)
      unfold empRademacher
      congr 1
      · congr 1; exact Finset.sum_congr rfl fun σ _ => hImg s' σ
      · congr 1; exact Finset.sum_congr rfl fun σ _ => hImg s σ
    have hEach : ∀ u : Fin n → Z,
        empRademacher n (lossImg u) (hF.image _) ≤ L_ℓ * M_x * B_w / Real.sqrt (n : ℝ) := by
      intro u
      let ψ : Fin n → ℝ → ℝ := fun i r => ℓ (f₀ (xOf (u i)) + r) (u i)
      have hLossEq : lossImg u = (linImg u).image (fun a i => ψ i (a i)) := by
        ext a
        simp only [Finset.mem_image, lossImg, linImg]
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact ⟨fun i => eucDot v (φ (xOf (u i))), ⟨v, hv, rfl⟩, rfl⟩
        · rintro ⟨b, ⟨v, hv, rfl⟩, rfl⟩
          exact ⟨v, hv, rfl⟩
      have hContr : empRademacher n (lossImg u) (hF.image _) ≤
          L_ℓ * empRademacher n (linImg u) (hF.image _) := by
        have hEqRad : empRademacher n (lossImg u) (hF.image _) =
            empRademacher n ((linImg u).image (fun a i => ψ i (a i))) ((hF.image _).image _) := by
          congr 1
        rw [hEqRad]
        exact ntk_ledoux_talagrand_contraction hn (linImg u) (hF.image _) ψ hLℓ.le fun i x y => by
          dsimp only [ψ]
          have h1 := hLossLip (f₀ (xOf (u i)) + x) (f₀ (xOf (u i)) + y) (u i)
          simpa using h1
      have hL2 : empRademacher n (linImg u) (hF.image _) ≤ B_w * M_x / Real.sqrt (n : ℝ) :=
        ntk_l2_ball_empRademacher_le hn (fun i => φ (xOf (u i))) hBw hMx.le
          (fun i => hPhi (xOf (u i))) F hF hFBall
      calc empRademacher n (lossImg u) (hF.image _)
          ≤ L_ℓ * (B_w * M_x / Real.sqrt (n : ℝ)) :=
            hContr.trans (mul_le_mul_of_nonneg_left hL2 hLℓ.le)
        _ = L_ℓ * M_x * B_w / Real.sqrt (n : ℝ) := by ring
    have h1 := hEach s'
    have h2 := hEach s
    calc symIntegrand (s, s')
        ≤ empRademacher n (lossImg s') (hF.image _) + empRademacher n (lossImg s) (hF.image _) := hAvgLe
      _ ≤ L_ℓ * M_x * B_w / Real.sqrt (n : ℝ) + L_ℓ * M_x * B_w / Real.sqrt (n : ℝ) := add_le_add h1 h2
      _ = radBound := by dsimp only [radBound]; ring
  have hSymInt : Integrable symIntegrand P2 :=
    (integrable_finsetSum Finset.univ (fun σ _ => hSwapInt σ)).const_mul _
  have hExpSup : ∫ s, gLHS s ∂P ≤ radBound := by
    calc ∫ s, gLHS s ∂P ≤ ∫ p, gPair p ∂P2 := hStep1
      _ = ∫ p, symIntegrand p ∂P2 := hStep2
      _ ≤ ∫ _p, radBound ∂P2 := integral_mono hSymInt (integrable_const radBound) hPointwise
      _ = radBound := by simp [integral_const]
  -- Apply heterogeneous McDiarmid tail bound on `gLHS` with bounded differences `1 / n`.
  let ε_mcd : ℝ := Real.sqrt (Real.log (1 / δ) / (2 * (n : ℝ)))
  have hLogNN : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδPos).mpr hδLe)
  have hε_nn : 0 ≤ ε_mcd := Real.sqrt_nonneg _
  have hDiff : HasCoordBoundedDiff gLHS (fun _ : Fin n => (1 / (n : ℝ))) := by
    intro s i z'
    have hPoint : ∀ (s₁ s₂ : Fin n → Z) (wVal : Z), s₂ = Function.update s₁ i wVal →
        gLHS s₁ - gLHS s₂ ≤ 1 / (n : ℝ) := by
      intro s₁ s₂ wVal hs₂
      rw [hs₂]
      dsimp only [gLHS]
      rw [sub_le_iff_le_add]
      refine Finset.sup'_le hF _ fun v hv => ?_
      have hSup := Finset.le_sup' (fun v' => risk D (ℓ_lin v') - empRisk (Function.update s₁ i wVal) (ℓ_lin v')) hv
      have hEmpDiff : empRisk (Function.update s₁ i wVal) (ℓ_lin v) - empRisk s₁ (ℓ_lin v) ≤ 1 / (n : ℝ) := by
        unfold empRisk
        rw [← sub_div, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hRest : ∑ j ∈ Finset.univ.erase i, (ℓ_lin v (Function.update s₁ i wVal j) - ℓ_lin v (s₁ j)) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), sub_self]
        rw [hRest, add_zero, Function.update_self]
        have hb1 := hLossBound (f₀ (xOf wVal) + eucDot v (φ (xOf wVal))) wVal
        have hb2 := hLossBound (f₀ (xOf (s₁ i)) + eucDot v (φ (xOf (s₁ i)))) (s₁ i)
        exact div_le_div_of_nonneg_right (by linarith [hb1.2, hb2.1]) hnPos.le
      linarith
    rw [abs_le]
    refine ⟨?_, hPoint s (Function.update s i z') z' rfl⟩
    have hRev : s = Function.update (Function.update s i z') i (s i) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update, hj]
    have hOther := hPoint (Function.update s i z') s (s i) hRev
    linarith
  have hSumSqPos : 0 < ∑ _i : Fin n, (1 / (n : ℝ)) ^ 2 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    positivity
  have hTail := mcdiarmid_heterogeneous_tail_le (fun _ : Fin n => D) gLHS (fun _ => 1 / (n : ℝ))
    (fun _ => by positivity) hSumSqPos hε_nn hgLHS_meas ⟨1, hgLHS_bound⟩ hDiff
  have hTailLeDelta :
      P {s | ε_mcd ≤ gLHS s - ∫ u, gLHS u ∂P} ≤ ENNReal.ofReal δ := by
    refine hTail.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have hSumEq : ∑ _i : Fin n, (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hnPos.ne']
    have hSq : ε_mcd ^ 2 = Real.log (1 / δ) / (2 * (n : ℝ)) :=
      Real.sq_sqrt (div_nonneg hLogNN (by positivity))
    rw [hSumEq]
    have hExpArg : -2 * ε_mcd ^ 2 / (1 / (n : ℝ)) = - Real.log (1 / δ) := by
      rw [hSq]
      field_simp [hnPos.ne']
    rw [hExpArg, Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  refine ⟨{s | ε_mcd ≤ gLHS s - ∫ u, gLHS u ∂P}, hTailLeDelta, fun s hs v hv => ?_⟩
  have hsLt : gLHS s - ∫ u, gLHS u ∂P < ε_mcd := by
    by_contra hGe
    exact hs (not_lt.mp hGe)
  have hgSLt : gLHS s < radBound + ε_mcd := by linarith
  obtain ⟨u, huF, hvu⟩ := hFCover v hv
  have hRiskDiff : risk D (ℓ_lin v) - risk D (ℓ_lin u) ≤ L_ℓ * M_x * ε₀ := by
    have hIntV : Integrable (ℓ_lin v) D :=
      Integrable.of_mem_Icc 0 1 (hLossMeas v).aemeasurable (ae_of_all _ fun z => hLossBound _ z)
    have hIntU : Integrable (ℓ_lin u) D :=
      Integrable.of_mem_Icc 0 1 (hLossMeas u).aemeasurable (ae_of_all _ fun z => hLossBound _ z)
    change ∫ z, ℓ_lin v z ∂D - ∫ z, ℓ_lin u z ∂D ≤ _
    rw [← integral_sub hIntV hIntU]
    calc ∫ z, (ℓ_lin v z - ℓ_lin u z) ∂D
        ≤ ∫ _z, L_ℓ * M_x * ε₀ ∂D := by
          refine integral_mono (hIntV.sub hIntU) (integrable_const _) fun z => ?_
          have h1 := (abs_le.mp (hLossLip (f₀ (xOf z) + eucDot v (φ (xOf z)))
            (f₀ (xOf z) + eucDot u (φ (xOf z))) z)).2
          have hDiffEq : (f₀ (xOf z) + eucDot v (φ (xOf z))) - (f₀ (xOf z) + eucDot u (φ (xOf z))) =
              eucDot (v - u) (φ (xOf z)) := by rw [eucDot_sub_left]; ring
          rw [hDiffEq] at h1
          have hCS := abs_eucDot_le_mul_eucNorm (v - u) (φ (xOf z))
          have hProd : eucNorm (v - u) * eucNorm (φ (xOf z)) ≤ ε₀ * M_x :=
            mul_le_mul hvu (hPhi (xOf z)) (eucNorm_nonneg _) hε₀Pos.le
          have hMul := mul_le_mul_of_nonneg_left (hCS.trans hProd) hLℓ.le
          linarith
      _ = L_ℓ * M_x * ε₀ := by simp [integral_const]
  have hEmpDiff : empRisk s (ℓ_lin u) - empRisk s (ℓ_lin v) ≤ L_ℓ * M_x * ε₀ := by
    unfold empRisk
    rw [← sub_div, ← Finset.sum_sub_distrib, div_le_iff₀ hnPos]
    calc ∑ i : Fin n, (ℓ_lin u (s i) - ℓ_lin v (s i))
        ≤ ∑ _i : Fin n, L_ℓ * M_x * ε₀ := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := (abs_le.mp (hLossLip (f₀ (xOf (s i)) + eucDot u (φ (xOf (s i))))
            (f₀ (xOf (s i)) + eucDot v (φ (xOf (s i)))) (s i))).2
          have hDiffEq : (f₀ (xOf (s i)) + eucDot u (φ (xOf (s i)))) -
              (f₀ (xOf (s i)) + eucDot v (φ (xOf (s i)))) =
              eucDot (u - v) (φ (xOf (s i))) := by rw [eucDot_sub_left]; ring
          rw [hDiffEq] at h1
          have hCS := abs_eucDot_le_mul_eucNorm (u - v) (φ (xOf (s i)))
          rw [eucNorm_sub_comm] at hCS
          have hProd : eucNorm (v - u) * eucNorm (φ (xOf (s i))) ≤ ε₀ * M_x :=
            mul_le_mul hvu (hPhi (xOf (s i))) (eucNorm_nonneg _) hε₀Pos.le
          have hMul := mul_le_mul_of_nonneg_left (hCS.trans hProd) hLℓ.le
          linarith
      _ = L_ℓ * M_x * ε₀ * (n : ℝ) := by simp [mul_comm]
  have hEpsEq : 2 * (L_ℓ * M_x * ε₀) = 1 / Real.sqrt (w : ℝ) := by
    dsimp only [ε₀]
    field_simp [hLℓ.ne', hMx.ne', hSqrtWPos.ne']
  have hUGap : risk D (ℓ_lin u) - empRisk s (ℓ_lin u) ≤ gLHS s :=
    Finset.le_sup' (fun v' => risk D (ℓ_lin v') - empRisk s (ℓ_lin v')) huF
  linarith

/-- **Arora–Du–Hu–Li–Wang (2019) Finite-Width Nonasymptotic Generalization Bound (`ntk_finite_width_nonasymptotic_generalization`):**
Combining the `ℓ₂`-ball Rademacher generalization bound (`ntk_rademacher_ball_generalization`)
with finite-width Gram perturbation (`ntk_gram_inv_quad_perturbation`) and finite-width
linearization approximation `|f(w_T; x) - (f₀(x) + ⟨φ(x), w_T - w₀⟩)| ≤ C_lin / √w`,
with probability `≥ 1 - δ` over `s ~ D^n`, any trained weights `w_T(s)` inside the perturbed
NTK ball satisfy
`risk D (ℓ_net w_T) ≤ empRisk s (ℓ_net w_T) + 2 * L_ℓ * M_x * √(B_rkhs / n) + C_poly / √w + √(log(1/δ) / (2n))`. -/
theorem ntk_finite_width_nonasymptotic_generalization {X Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] {n p w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w)
    (xOf : Z → X) (f : (Fin p → ℝ) → X → ℝ) (w₀ : Fin p → ℝ) (φ : X → Fin p → ℝ)
    (ℓ : ℝ → Z → ℝ) {L_ℓ M_x B_rkhs C_traj C_lin δ : ℝ}
    (hLℓ : 0 < L_ℓ) (hMx : 0 < M_x) (hBrkhs : 0 ≤ B_rkhs)
    (hCtraj : 0 ≤ C_traj) (hδPos : 0 < δ) (hδLe : δ ≤ 1)
    (hPhi : ∀ x : X, eucNorm (φ x) ≤ M_x)
    (hLinMeas : ∀ v : Fin p → ℝ, Measurable (fun z => ℓ (f w₀ (xOf z) + eucDot v (φ (xOf z))) z))
    (hNetMeas : ∀ wT : Fin p → ℝ, Measurable (fun z => ℓ (f wT (xOf z)) z))
    (hLossBound : ∀ (u : ℝ) (z : Z), ℓ u z ∈ Set.Icc (0 : ℝ) 1)
    (hLossLip : ∀ (u₁ u₂ : ℝ) (z : Z), |ℓ u₁ z - ℓ u₂ z| ≤ L_ℓ * |u₁ - u₂|) :
    ∃ E : Set (Fin n → Z), (draws D n) E ≤ ENNReal.ofReal δ ∧
      ∀ (s : Fin n → Z), s ∉ E →
        ∀ (wT : Fin p → ℝ),
          (∀ x : X, |f wT x - (f w₀ x + eucDot (wT - w₀) (φ x))| ≤ C_lin / Real.sqrt (w : ℝ)) →
          (∀ (K₀ K_inf : Fin n → Fin n → ℝ) (lam0 t : ℝ) (y_s α₀ α_inf : Fin n → ℝ),
            matrixConc_IsSymm K_inf → 0 < lam0 → 0 ≤ t → t ≤ 1 / 2 →
            lam0 ≤ ntk_lambdaMin K_inf →
            matrixConc_opNorm (fun i j => K₀ i j - K_inf i j) ≤ t * lam0 →
            matVec K₀ α₀ = y_s → matVec K_inf α_inf = y_s →
            eucDot y_s α_inf ≤ B_rkhs →
            eucNorm (wT - w₀) ≤ Real.sqrt (eucDot y_s α₀) + C_traj / Real.sqrt (w : ℝ) →
            t ≤ C_traj / Real.sqrt (w : ℝ) →
            risk D (fun z => ℓ (f wT (xOf z)) z) ≤
              empRisk s (fun z => ℓ (f wT (xOf z)) z) +
                2 * L_ℓ * M_x * Real.sqrt (B_rkhs / (n : ℝ)) +
                (2 * L_ℓ * M_x * (C_traj * Real.sqrt B_rkhs + C_traj) / Real.sqrt (n : ℝ) +
                  2 * L_ℓ * C_lin + 1) / Real.sqrt (w : ℝ) +
                Real.sqrt (Real.log (1 / δ) / (2 * (n : ℝ)))) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hwPos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSqrtWPos : 0 < Real.sqrt (w : ℝ) := Real.sqrt_pos.mpr hwPos
  have hSqrtNPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnPos
  let B_w : ℝ := Real.sqrt B_rkhs + (C_traj * Real.sqrt B_rkhs + C_traj) / Real.sqrt (w : ℝ)
  have hBw : 0 ≤ B_w := by positivity
  obtain ⟨E, hE, hGen⟩ := ntk_rademacher_ball_generalization D hn hw xOf φ (f w₀) ℓ
    hLℓ hMx hBw hδPos hδLe hPhi hLinMeas hLossBound hLossLip
  refine ⟨E, hE, fun s hs wT hLinErr K₀ K_inf lam0 t y_s α₀ α_inf
      hSymmInf hLam0 ht0 htHalf hEigInf hOpDiff hSol0 hSolInf hRkhs hDisp htBound => ?_⟩
  have hQuad := ntk_gram_inv_quad_perturbation hSymmInf hLam0 ht0 htHalf hEigInf hOpDiff hSol0 hSolInf
  have hYInf_le : Real.sqrt (eucDot y_s α_inf) ≤ Real.sqrt B_rkhs := Real.sqrt_le_sqrt hRkhs
  have hInBall : eucNorm (wT - w₀) ≤ B_w := by
    have htMul : t * Real.sqrt (eucDot y_s α_inf) ≤ (C_traj / Real.sqrt (w : ℝ)) * Real.sqrt B_rkhs :=
      mul_le_mul htBound hYInf_le (Real.sqrt_nonneg _) (div_nonneg hCtraj hSqrtWPos.le)
    calc eucNorm (wT - w₀)
        ≤ Real.sqrt (eucDot y_s α₀) + C_traj / Real.sqrt (w : ℝ) := hDisp
      _ ≤ (Real.sqrt (eucDot y_s α_inf) + t * Real.sqrt (eucDot y_s α_inf)) +
            C_traj / Real.sqrt (w : ℝ) := add_le_add hQuad le_rfl
      _ ≤ (Real.sqrt B_rkhs + (C_traj / Real.sqrt (w : ℝ)) * Real.sqrt B_rkhs) +
            C_traj / Real.sqrt (w : ℝ) := by linarith
      _ = B_w := by dsimp only [B_w]; ring
  have hLinGen := hGen s hs (wT - w₀) hInBall
  let ℓ_net : Z → ℝ := fun z => ℓ (f wT (xOf z)) z
  let ℓ_lin : Z → ℝ := fun z => ℓ (f w₀ (xOf z) + eucDot (wT - w₀) (φ (xOf z))) z
  have hIntNet : Integrable ℓ_net D :=
    Integrable.of_mem_Icc 0 1 (hNetMeas wT).aemeasurable (ae_of_all _ fun z => hLossBound _ z)
  have hIntLin : Integrable ℓ_lin D :=
    Integrable.of_mem_Icc 0 1 (hLinMeas (wT - w₀)).aemeasurable
      (ae_of_all _ fun z => hLossBound _ z)
  have hRiskDiff : risk D ℓ_net - risk D ℓ_lin ≤ L_ℓ * C_lin / Real.sqrt (w : ℝ) := by
    change ∫ z, ℓ_net z ∂D - ∫ z, ℓ_lin z ∂D ≤ _
    rw [← integral_sub hIntNet hIntLin]
    calc ∫ z, (ℓ_net z - ℓ_lin z) ∂D
        ≤ ∫ _z, L_ℓ * C_lin / Real.sqrt (w : ℝ) ∂D := by
          refine integral_mono (hIntNet.sub hIntLin) (integrable_const _) fun z => ?_
          have h1 := (abs_le.mp (hLossLip (f wT (xOf z))
            (f w₀ (xOf z) + eucDot (wT - w₀) (φ (xOf z))) z)).2
          have h2 := mul_le_mul_of_nonneg_left (hLinErr (xOf z)) hLℓ.le
          have h3 : L_ℓ * (C_lin / Real.sqrt (w : ℝ)) = L_ℓ * C_lin / Real.sqrt (w : ℝ) := by ring
          linarith
      _ = L_ℓ * C_lin / Real.sqrt (w : ℝ) := by simp [integral_const]
  have hEmpDiff : empRisk s ℓ_lin - empRisk s ℓ_net ≤ L_ℓ * C_lin / Real.sqrt (w : ℝ) := by
    unfold empRisk
    rw [← sub_div, ← Finset.sum_sub_distrib, div_le_iff₀ hnPos]
    calc ∑ i : Fin n, (ℓ_lin (s i) - ℓ_net (s i))
        ≤ ∑ _i : Fin n, L_ℓ * C_lin / Real.sqrt (w : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := (abs_le.mp (hLossLip (f w₀ (xOf (s i)) + eucDot (wT - w₀) (φ (xOf (s i))))
            (f wT (xOf (s i))) (s i))).2
          rw [abs_sub_comm] at h1
          have h2 := mul_le_mul_of_nonneg_left (hLinErr (xOf (s i))) hLℓ.le
          have h3 : L_ℓ * (C_lin / Real.sqrt (w : ℝ)) = L_ℓ * C_lin / Real.sqrt (w : ℝ) := by ring
          linarith
      _ = (L_ℓ * C_lin / Real.sqrt (w : ℝ)) * (n : ℝ) := by simp [mul_comm]
  have hRadSplit :
      2 * L_ℓ * M_x * B_w / Real.sqrt (n : ℝ) + 1 / Real.sqrt (w : ℝ) =
        2 * L_ℓ * M_x * Real.sqrt (B_rkhs / (n : ℝ)) +
          (2 * L_ℓ * M_x * (C_traj * Real.sqrt B_rkhs + C_traj) / Real.sqrt (n : ℝ) + 1) /
            Real.sqrt (w : ℝ) := by
    dsimp only [B_w]
    rw [Real.sqrt_div hBrkhs]
    field_simp [hSqrtNPos.ne', hSqrtWPos.ne']
    ring
  have hNetRisk : risk D ℓ_net ≤ empRisk s ℓ_net +
      (2 * L_ℓ * M_x * B_w / Real.sqrt (n : ℝ) + 1 / Real.sqrt (w : ℝ) +
        2 * (L_ℓ * C_lin / Real.sqrt (w : ℝ)) +
        Real.sqrt (Real.log (1 / δ) / (2 * (n : ℝ)))) := by
    linarith [hLinGen, hRiskDiff, hEmpDiff]
  refine hNetRisk.trans (le_of_eq ?_)
  rw [hRadSplit]
  ring

/-! ## 5. Benign Overfitting & Small Effective Rank Wall (Bartlett–Long–Lugosi–Tsigler 2020) -/

/-- Tail coordinate indices `{j : Fin d | k ≤ j.val}`. -/
def benignOverfitting_tailIndices (d k : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun j : Fin d => k ≤ j.val

/-- Head coordinate indices `{j : Fin d | j.val < k}`. -/
def benignOverfitting_headIndices (d k : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun j : Fin d => j.val < k

/-- Tail trace `∑_{j ≥ k} λ_j`. -/
def benignOverfitting_tailTrace {d : ℕ} (lam : Fin d → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ benignOverfitting_tailIndices d k, lam j

/-- Tail squared trace `∑_{j ≥ k} λ_j²`. -/
def benignOverfitting_tailSqTrace {d : ℕ} (lam : Fin d → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ benignOverfitting_tailIndices d k, (lam j) ^ 2

/-- First effective rank `r_k(Σ) = (∑_{j ≥ k} λ_j) / λ_k`. -/
noncomputable def benignOverfitting_effRank_r {d : ℕ} (lam : Fin d → ℝ) (k : ℕ) (hk : k < d) : ℝ :=
  benignOverfitting_tailTrace lam k / lam ⟨k, hk⟩

/-- Second effective rank `R_k(Σ) = (∑_{j ≥ k} λ_j)² / (∑_{j ≥ k} λ_j²)`. -/
noncomputable def benignOverfitting_effRank_R {d : ℕ} (lam : Fin d → ℝ) (k : ℕ) : ℝ :=
  (benignOverfitting_tailTrace lam k) ^ 2 / benignOverfitting_tailSqTrace lam k

/-- Standard effective-rank comparison `r_k(Σ) ≤ R_k(Σ)` for nonincreasing nonnegative spectra. -/
theorem benignOverfitting_r_le_R {d : ℕ} (lam : Fin d → ℝ) (k : ℕ) (hk : k < d)
    (hNonneg : ∀ j : Fin d, 0 ≤ lam j)
    (hMono : ∀ i j : Fin d, i ≤ j → lam j ≤ lam i)
    (hLamK : 0 < lam ⟨k, hk⟩)
    (hSqPos : 0 < benignOverfitting_tailSqTrace lam k) :
    benignOverfitting_effRank_r lam k hk ≤ benignOverfitting_effRank_R lam k := by
  unfold benignOverfitting_effRank_r benignOverfitting_effRank_R
  have hSqLe : benignOverfitting_tailSqTrace lam k ≤
      lam ⟨k, hk⟩ * benignOverfitting_tailTrace lam k := by
    unfold benignOverfitting_tailSqTrace benignOverfitting_tailTrace
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjGe : (⟨k, hk⟩ : Fin d) ≤ j := (Finset.mem_filter.mp hj).2
    have hLe := hMono ⟨k, hk⟩ j hjGe
    rw [sq]
    exact mul_le_mul_of_nonneg_right hLe (hNonneg j)
  have hTrNN : 0 ≤ benignOverfitting_tailTrace lam k :=
    Finset.sum_nonneg fun j _ => hNonneg j
  rw [div_le_div_iff₀ hLamK hSqPos]
  nlinarith [hSqLe, hTrNN]

/-- Sample Gram matrix `K = X Xᵀ : Fin n → Fin n → ℝ`. -/
def benignOverfitting_sampleGram {n d : ℕ} (X : Fin n → Fin d → ℝ) (i i' : Fin n) : ℝ :=
  eucDot (X i) (X i')

/-- Minimum-norm interpolator `θ̂ = Xᵀ K⁻¹ y : Fin d → ℝ`. -/
def benignOverfitting_minNormEstimator {n d : ℕ}
    (X : Fin n → Fin d → ℝ) (K_inv : Fin n → Fin n → ℝ) (y : Fin n → ℝ) : Fin d → ℝ :=
  fun j => ∑ i : Fin n, X i j * matVec K_inv y i

/-- `θ̂ = Xᵀ K⁻¹ y` interpolates `(X, y)` and minimizes Euclidean norm among all interpolants
(via `StatisticalLearningBounds.ImplicitBias.min_norm_interpolant_iff_in_span`). -/
theorem benignOverfitting_minNormEstimator_is_min_norm {n d : ℕ}
    (X : Fin n → Fin d → ℝ) (K_inv : Fin n → Fin n → ℝ) (y : Fin n → ℝ)
    (hInv : ∀ u : Fin n → ℝ, matVec (benignOverfitting_sampleGram X) (matVec K_inv u) = u) :
    Interpolates X y (benignOverfitting_minNormEstimator X K_inv y) ∧
    (∀ w : Fin d → ℝ, Interpolates X y w →
      eucNorm (benignOverfitting_minNormEstimator X K_inv y) ≤ eucNorm w) := by
  have hInterp : Interpolates X y (benignOverfitting_minNormEstimator X K_inv y) := by
    intro i
    have hEq : eucDot (X i) (benignOverfitting_minNormEstimator X K_inv y) =
        matVec (benignOverfitting_sampleGram X) (matVec K_inv y) i := by
      unfold eucDot benignOverfitting_minNormEstimator matVec matRow benignOverfitting_sampleGram
      calc ∑ j : Fin d, X i j * ∑ r : Fin n, X r j * matVec K_inv y r
          = ∑ j : Fin d, ∑ r : Fin n, (X i j * X r j) * matVec K_inv y r := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ r : Fin n, (∑ j : Fin d, X i j * X r j) * matVec K_inv y r := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => (Finset.sum_mul _ _ _).symm
    rw [hEq, hInv y]
  have hSpan : benignOverfitting_minNormEstimator X K_inv y ∈ Submodule.span ℝ (Set.range X) := by
    rw [Submodule.mem_span_range_iff_exists_fun ℝ]
    refine ⟨matVec K_inv y, ?_⟩
    funext j
    simp [Finset.sum_apply, benignOverfitting_minNormEstimator, mul_comm]
  exact ⟨hInterp, (min_norm_interpolant_iff_in_span X y _ hInterp).mpr hSpan⟩

/-- Diagonal-covariance excess risk `‖Σ^{1/2} (θ - θ^*)‖₂² = ∑ j, λ_j (θ_j - θ^*_j)²`. -/
def benignOverfitting_excessRisk {d : ℕ} (lam : Fin d → ℝ) (θ θStar : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, lam j * (θ j - θStar j) ^ 2

/-- Deterministic bias term `∑ j, λ_j ((Xᵀ K⁻¹ X θ^*)_j - θ^*_j)²`. -/
def benignOverfitting_bias {n d : ℕ} (lam : Fin d → ℝ)
    (X : Fin n → Fin d → ℝ) (K_inv : Fin n → Fin n → ℝ) (θStar : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, lam j *
    (benignOverfitting_minNormEstimator X K_inv (fun i => eucDot (X i) θStar) j - θStar j) ^ 2

/-- Variance matrix entry `(Xᵀ K⁻¹)_{j i} = ∑ r, X r j * K⁻¹ r i`. -/
def benignOverfitting_projCoeff {n d : ℕ} (X : Fin n → Fin d → ℝ)
    (K_inv : Fin n → Fin n → ℝ) (j : Fin d) (i : Fin n) : ℝ :=
  ∑ r : Fin n, X r j * K_inv r i

/-- Exact variance term `σ² * ∑ j, λ_j * ∑ i, ((Xᵀ K⁻¹)_{j i})²`. -/
def benignOverfitting_variance {n d : ℕ} (σ : ℝ) (lam : Fin d → ℝ)
    (X : Fin n → Fin d → ℝ) (K_inv : Fin n → Fin n → ℝ) : ℝ :=
  σ ^ 2 * ∑ j : Fin d, lam j * ∑ i : Fin n, (benignOverfitting_projCoeff X K_inv j i) ^ 2

/-- **Exact Bias–Variance Decomposition (`benignOverfitting_minNorm_excess_risk_decomp`):**
Under zero-mean isotropic label noise `𝔼[ε] = 0`, `𝔼[ε_i ε_{i'}] = σ² δ_{i,i'}`, the expected
excess risk of `θ̂ = Xᵀ K⁻¹ (X θ^* + ε)` decomposes identically into
`benignOverfitting_bias + benignOverfitting_variance`, and in standardized coordinates
`X i j = √(λ_j) * Z j i` equals `σ² * ∑ j, λ_j² * ‖K⁻¹ z_j‖₂²`. -/
theorem benignOverfitting_minNorm_excess_risk_decomp {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (lam : Fin d → ℝ) (X : Fin n → Fin d → ℝ) (K_inv : Fin n → Fin n → ℝ)
    (θStar : Fin d → ℝ) (ε : Ω → Fin n → ℝ) {σ : ℝ}
    (hInt1 : ∀ i : Fin n, Integrable (fun ω => ε ω i) μ)
    (hInt2 : ∀ i i' : Fin n, Integrable (fun ω => ε ω i * ε ω i') μ)
    (hMean0 : ∀ i : Fin n, ∫ ω, ε ω i ∂μ = 0)
    (hCov : ∀ i i' : Fin n, ∫ ω, ε ω i * ε ω i' ∂μ = if i = i' then σ ^ 2 else 0) :
    ∫ ω, benignOverfitting_excessRisk lam
        (benignOverfitting_minNormEstimator X K_inv (fun i => eucDot (X i) θStar + ε ω i))
        θStar ∂μ =
      benignOverfitting_bias lam X K_inv θStar + benignOverfitting_variance σ lam X K_inv := by
  let b : Fin d → ℝ := fun j =>
    benignOverfitting_minNormEstimator X K_inv (fun i => eucDot (X i) θStar) j - θStar j
  have hDecomp : ∀ (ω : Ω) (j : Fin d),
      benignOverfitting_minNormEstimator X K_inv (fun i => eucDot (X i) θStar + ε ω i) j - θStar j =
        b j + ∑ i : Fin n, benignOverfitting_projCoeff X K_inv j i * ε ω i := by
    intro ω j
    dsimp only [b, benignOverfitting_minNormEstimator, benignOverfitting_projCoeff]
    have hMatAdd : ∀ r : Fin n,
        matVec K_inv (fun i => eucDot (X i) θStar + ε ω i) r =
          matVec K_inv (fun i => eucDot (X i) θStar) r + matVec K_inv (ε ω) r := by
      intro r
      exact congrFun (matrixConc_matVec_add K_inv (fun i => eucDot (X i) θStar) (ε ω)) r
    simp_rw [hMatAdd, mul_add, Finset.sum_add_distrib]
    have hNoiseSwap : ∑ r : Fin n, X r j * matVec K_inv (ε ω) r =
        ∑ i : Fin n, (∑ r : Fin n, X r j * K_inv r i) * ε ω i := by
      unfold matVec matRow eucDot
      calc ∑ r : Fin n, X r j * ∑ i : Fin n, K_inv r i * ε ω i
          = ∑ r : Fin n, ∑ i : Fin n, (X r j * K_inv r i) * ε ω i := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin n, ∑ r : Fin n, (X r j * K_inv r i) * ε ω i := Finset.sum_comm
        _ = ∑ i : Fin n, (∑ r : Fin n, X r j * K_inv r i) * ε ω i := by
            refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    rw [hNoiseSwap]
    ring
  have hNoiseInt : ∀ j : Fin d,
      Integrable (fun ω => ∑ i : Fin n, benignOverfitting_projCoeff X K_inv j i * ε ω i) μ :=
    fun j => integrable_finsetSum Finset.univ fun i _ => (hInt1 i).const_mul _
  have hNoiseSqInt : ∀ j : Fin d,
      Integrable (fun ω => (∑ i : Fin n, benignOverfitting_projCoeff X K_inv j i * ε ω i) ^ 2) μ := by
    intro j
    have hEq : (fun ω => (∑ i : Fin n, benignOverfitting_projCoeff X K_inv j i * ε ω i) ^ 2) =
        fun ω => ∑ p : Fin n × Fin n,
          (benignOverfitting_projCoeff X K_inv j p.1 * benignOverfitting_projCoeff X K_inv j p.2) *
            (ε ω p.1 * ε ω p.2) := by
      funext ω
      rw [sq, Finset.sum_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ => by ring
    rw [hEq]
    exact integrable_finsetSum Finset.univ fun p _ => (hInt2 p.1 p.2).const_mul _
  have hTermInt : ∀ j : Fin d,
      Integrable (fun ω => lam j * (b j + ∑ i : Fin n, benignOverfitting_projCoeff X K_inv j i * ε ω i) ^ 2) μ := by
    intro j
    have hEq : (fun ω => lam j * (b j + ∑ i : Fin n, benignOverfitting_projCoeff X K_inv j i * ε ω i) ^ 2) =
        fun ω => (lam j * (b j) ^ 2) + (2 * lam j * b j) * (∑ i : Fin n, benignOverfitting_projCoeff X K_inv j i * ε ω i) +
          lam j * (∑ i : Fin n, benignOverfitting_projCoeff X K_inv j i * ε ω i) ^ 2 := by
      funext ω; ring
    rw [hEq]
    exact ((integrable_const _).add ((hNoiseInt j).const_mul _)).add ((hNoiseSqInt j).const_mul _)
  have hCoordExp : ∀ j : Fin d,
      ∫ ω, lam j * (b j + ∑ i : Fin n, benignOverfitting_projCoeff X K_inv j i * ε ω i) ^ 2 ∂μ =
        lam j * (b j) ^ 2 +
          lam j * (σ ^ 2 * ∑ i : Fin n, (benignOverfitting_projCoeff X K_inv j i) ^ 2) := by
    intro j
    have hEq : (fun ω => lam j * (b j + ∑ i : Fin n, benignOverfitting_projCoeff X K_inv j i * ε ω i) ^ 2) =
        fun ω => (lam j * (b j) ^ 2 + (2 * lam j * b j) * (∑ i : Fin n, benignOverfitting_projCoeff X K_inv j i * ε ω i)) +
          lam j * (∑ i : Fin n, benignOverfitting_projCoeff X K_inv j i * ε ω i) ^ 2 := by
      funext ω; ring
    have hI1 : Integrable (fun ω => lam j * (b j) ^ 2 +
        (2 * lam j * b j) * ∑ i : Fin n, benignOverfitting_projCoeff X K_inv j i * ε ω i) μ :=
      (integrable_const _).add ((hNoiseInt j).const_mul _)
    have hI2 : Integrable (fun ω =>
        lam j * (∑ i : Fin n, benignOverfitting_projCoeff X K_inv j i * ε ω i) ^ 2) μ :=
      (hNoiseSqInt j).const_mul _
    rw [hEq, integral_add hI1 hI2, integral_add (integrable_const _) ((hNoiseInt j).const_mul _)]
    have hCross0 : ∫ ω, (2 * lam j * b j) * (∑ i : Fin n, benignOverfitting_projCoeff X K_inv j i * ε ω i) ∂μ = 0 := by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => (hInt1 i).const_mul _]
      have hZ : ∑ i : Fin n, ∫ ω, benignOverfitting_projCoeff X K_inv j i * ε ω i ∂μ = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [integral_const_mul, hMean0 i, mul_zero]
      rw [hZ, mul_zero]
    have hSqVal : ∫ ω, (∑ i : Fin n, benignOverfitting_projCoeff X K_inv j i * ε ω i) ^ 2 ∂μ =
        σ ^ 2 * ∑ i : Fin n, (benignOverfitting_projCoeff X K_inv j i) ^ 2 := by
      have hFun : (fun ω => (∑ i : Fin n, benignOverfitting_projCoeff X K_inv j i * ε ω i) ^ 2) =
          fun ω => ∑ p : Fin n × Fin n,
            (benignOverfitting_projCoeff X K_inv j p.1 * benignOverfitting_projCoeff X K_inv j p.2) *
              (ε ω p.1 * ε ω p.2) := by
        funext ω
        rw [sq, Finset.sum_mul, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ => by ring
      rw [hFun, integral_finsetSum Finset.univ fun p _ => (hInt2 p.1 p.2).const_mul _]
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hTerm : ∀ i' : Fin n,
          ∫ ω, (benignOverfitting_projCoeff X K_inv j i * benignOverfitting_projCoeff X K_inv j i') *
            (ε ω i * ε ω i') ∂μ =
          if i = i' then σ ^ 2 * (benignOverfitting_projCoeff X K_inv j i) ^ 2 else 0 := by
        intro i'
        rw [integral_const_mul, hCov i i']
        by_cases hii : i = i'
        · subst hii; simp only [↓reduceIte]; ring
        · simp [hii]
      simp_rw [hTerm]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b' _ hb'
        simp [Ne.symm hb']
      · intro hMem
        exact absurd (Finset.mem_univ i) hMem
    rw [hCross0, add_zero]
    conv_lhs => arg 2; rw [integral_const_mul, hSqVal]
    simp [integral_const]
  have hFunEq :
      (fun ω => benignOverfitting_excessRisk lam
        (benignOverfitting_minNormEstimator X K_inv (fun i => eucDot (X i) θStar + ε ω i)) θStar) =
      fun ω => ∑ j : Fin d, lam j * (b j + ∑ i : Fin n, benignOverfitting_projCoeff X K_inv j i * ε ω i) ^ 2 := by
    funext ω
    unfold benignOverfitting_excessRisk
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hDecomp ω j]
  rw [hFunEq, integral_finsetSum Finset.univ fun j _ => hTermInt j]
  simp_rw [hCoordExp, Finset.sum_add_distrib]
  congr 1
  unfold benignOverfitting_variance
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Exact standardized-feature identity for `benignOverfitting_variance`:
when `X i j = √(λ_j) * Z j i` with symmetric `K_inv`,
`benignOverfitting_variance σ lam X K_inv = σ² * ∑ j, λ_j² * ‖K⁻¹ z_j‖₂²`. -/
theorem benignOverfitting_variance_eq_std {n d : ℕ} (σ : ℝ) (lam : Fin d → ℝ)
    (hNonneg : ∀ j : Fin d, 0 ≤ lam j)
    (X : Fin n → Fin d → ℝ) (Z : Fin d → Fin n → ℝ)
    (hXZ : ∀ i j, X i j = Real.sqrt (lam j) * Z j i)
    (K_inv : Fin n → Fin n → ℝ) (hSymmInv : matrixConc_IsSymm K_inv) :
    benignOverfitting_variance σ lam X K_inv =
      σ ^ 2 * ∑ j : Fin d, (lam j) ^ 2 * eucSqNorm (matVec K_inv (Z j)) := by
  unfold benignOverfitting_variance
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hCoeff : ∀ i : Fin n,
      benignOverfitting_projCoeff X K_inv j i = Real.sqrt (lam j) * matVec K_inv (Z j) i := by
    intro i
    unfold benignOverfitting_projCoeff matVec matRow eucDot
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hXZ r j, hSymmInv r i]
    ring
  simp_rw [hCoeff, mul_pow, Real.sq_sqrt (hNonneg j), ← Finset.mul_sum]
  have hSq : ∑ i : Fin n, (matVec K_inv (Z j) i) ^ 2 = eucSqNorm (matVec K_inv (Z j)) := by
    unfold eucSqNorm eucDot
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hSq]
  ring

/-- Helper: Cauchy–Schwarz lower bound on `uᵀ A⁻¹ u` for symmetric PD matrix `A ≼ μ_max I`. -/
theorem benignOverfitting_inv_quad_ge_of_opNorm {n : ℕ}
    (A A_inv : Fin n → Fin n → ℝ) (hSymm : matrixConc_IsSymm A)
    (hInv : ∀ v : Fin n → ℝ, matVec A (matVec A_inv v) = v)
    {μ_max : ℝ} (hμPos : 0 < μ_max)
    (hUpper : ∀ v : Fin n → ℝ, eucDot v (matVec A v) ≤ μ_max * eucSqNorm v)
    (hPsd : ∀ v : Fin n → ℝ, 0 ≤ eucDot v (matVec A v))
    (u : Fin n → ℝ) :
    eucSqNorm u ≤ μ_max * eucDot u (matVec A_inv u) := by
  let w := matVec A_inv u
  have hAw : matVec A w = u := hInv u
  have hCS := psd_bilinear_cauchy_schwarz ⊤ (fun x => matVec A x)
    (fun x _ z _ => matrixConc_matVec_add A x z)
    (fun c x _ => matrixConc_matVec_smul A c x)
    (fun x _ z _ => by rw [eucDot_comm, matrixConc_eucDot_matVec_symm hSymm, eucDot_comm])
    (fun x _ => by rw [eucDot_comm]; exact hPsd x)
    (Submodule.mem_top) (Submodule.mem_top) (u := w) (v := u)
  have hLHS : eucDot (matVec A w) u = eucSqNorm u := by rw [hAw]; rfl
  have hW : eucDot (matVec A w) w = eucDot u w := by rw [hAw, eucDot_comm]
  have hU : eucDot (matVec A u) u ≤ μ_max * eucSqNorm u := by rw [eucDot_comm]; exact hUpper u
  rw [hLHS, hW] at hCS
  rcases eq_or_lt_of_le (eucSqNorm_nonneg u) with h0 | hPos
  · rw [← h0]
    have hWnn : 0 ≤ eucDot u w := by rw [← hW, eucDot_comm]; exact hPsd w
    exact mul_nonneg hμPos.le hWnn
  · have h1 : (eucSqNorm u) ^ 2 ≤ eucDot u w * (μ_max * eucSqNorm u) :=
      hCS.trans (mul_le_mul_of_nonneg_left hU (by rw [← hW, eucDot_comm]; exact hPsd w))
    nlinarith [hPos]

/-- Helper: upper bound `‖A⁻¹ u‖₂² ≤ μ_min⁻² ‖u‖₂²` when `μ_min I ≼ A`. -/
theorem benignOverfitting_inv_sqNorm_le_of_minEig {n : ℕ}
    (A A_inv : Fin n → Fin n → ℝ)
    (hInv : ∀ v : Fin n → ℝ, matVec A (matVec A_inv v) = v)
    {μ_min : ℝ} (hμPos : 0 < μ_min)
    (hLower : ∀ v : Fin n → ℝ, μ_min * eucSqNorm v ≤ eucDot v (matVec A v))
    (u : Fin n → ℝ) :
    μ_min ^ 2 * eucSqNorm (matVec A_inv u) ≤ eucSqNorm u := by
  let w := matVec A_inv u
  have hAw : matVec A w = u := hInv u
  have hL := hLower w
  rw [hAw] at hL
  have hCS := eucDot_sq_le_mul_eucSqNorm w u
  have hSq1 : (μ_min * eucSqNorm w) ^ 2 ≤ (eucDot w u) ^ 2 := by
    have hNN : 0 ≤ μ_min * eucSqNorm w := mul_nonneg hμPos.le (eucSqNorm_nonneg w)
    exact pow_le_pow_left₀ hNN hL 2
  have hComb : μ_min ^ 2 * (eucSqNorm w) ^ 2 ≤ eucSqNorm w * eucSqNorm u := by
    linarith [hSq1, hCS]
  rcases eq_or_lt_of_le (eucSqNorm_nonneg w) with h0 | hPos
  · rw [← h0, mul_zero]
    exact eucSqNorm_nonneg u
  · nlinarith [hPos]

/-- **Bartlett–Long–Lugosi–Tsigler (2020) Benign Overfitting Upper Bound (`benignOverfitting_vanishing_variance_upper_bound`):**
Under `k`-head/tail split `K = Z_head Λ_head Z_headᵀ + K_tail`, well-conditioned tail
`c₁ ∑_{j ≥ k} λ_j ≤ μ_min ≤ μ_max` (`κ = μ_max / μ_min`), and well-conditioned head sample
covariance `Z_headᵀ Z_head ≽ c_Z n I_k`,
`Variance ≤ σ² * (κ² * k / (c_Z * n) + (c₂ / c₁²) * (n / R_k(Σ)))`, vanishing whenever
`k / n → 0` and `R_k(Σ) / n → ∞`. -/
theorem benignOverfitting_vanishing_variance_upper_bound {n d k : ℕ} (hn : 1 ≤ n)
    (lam : Fin d → ℝ) (hNonneg : ∀ j : Fin d, 0 ≤ lam j)
    (X : Fin n → Fin d → ℝ) (Z : Fin d → Fin n → ℝ)
    (hXZ : ∀ i j, X i j = Real.sqrt (lam j) * Z j i)
    (K_inv K_tail K_tail_inv : Fin n → Fin n → ℝ)
    (hSymmKinv : matrixConc_IsSymm K_inv) (hSymmTail : matrixConc_IsSymm K_tail)
    (hKinv : ∀ u, matVec (benignOverfitting_sampleGram X) (matVec K_inv u) = u)
    (hTailInv : ∀ u, matVec K_tail (matVec K_tail_inv u) = u)
    (hTailDef : ∀ i i' : Fin n,
      K_tail i i' = ∑ j ∈ benignOverfitting_tailIndices d k, lam j * Z j i * Z j i')
    (M_head_inv : Fin d → Fin d → ℝ)
    (hMHeadInv : ∀ j ∈ benignOverfitting_headIndices d k,
      let q := fun j' => if j' ∈ benignOverfitting_headIndices d k then M_head_inv j' j else 0
      ∀ l ∈ benignOverfitting_headIndices d k,
        (lam l)⁻¹ * q l + eucDot (Z l) (matVec K_tail_inv (∑ l' ∈ benignOverfitting_headIndices d k, q l' • Z l')) =
          if l = j then 1 else 0)
    (hHeadPos : ∀ j ∈ benignOverfitting_headIndices d k, 0 < lam j)
    {μ_min μ_max c₁ c₂ c_Z σ : ℝ}
    (hμMin : 0 < μ_min) (hμMax : μ_min ≤ μ_max) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hcZ : 0 < c_Z)
    (hTailLower : ∀ v : Fin n → ℝ, μ_min * eucSqNorm v ≤ eucDot v (matVec K_tail v))
    (hTailUpper : ∀ v : Fin n → ℝ, eucDot v (matVec K_tail v) ≤ μ_max * eucSqNorm v)
    (hTailCond : c₁ * benignOverfitting_tailTrace lam k ≤ μ_min)
    (hTailColNorm : ∀ j ∈ benignOverfitting_tailIndices d k, eucSqNorm (Z j) ≤ c₂ * (n : ℝ))
    (hHeadCov : ∀ c : Fin d → ℝ,
      c_Z * (n : ℝ) * (∑ j ∈ benignOverfitting_headIndices d k, (c j) ^ 2) ≤
        eucSqNorm (∑ j ∈ benignOverfitting_headIndices d k, c j • Z j))
    (hTailSqPos : 0 < benignOverfitting_tailSqTrace lam k) :
    benignOverfitting_variance σ lam X K_inv ≤
      σ ^ 2 * ((μ_max / μ_min) ^ 2 * ((benignOverfitting_headIndices d k).card : ℝ) / (c_Z * (n : ℝ)) +
        (c₂ / c₁ ^ 2) * ((n : ℝ) / benignOverfitting_effRank_R lam k)) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hμMaxPos : 0 < μ_max := lt_of_lt_of_le hμMin hμMax
  have hSampleGramSplit : ∀ v : Fin n → ℝ,
      matVec (benignOverfitting_sampleGram X) v =
        matVec K_tail v + ∑ j ∈ benignOverfitting_headIndices d k, (lam j * eucDot (Z j) v) • Z j := by
    intro v
    funext i
    unfold matVec matRow benignOverfitting_sampleGram
    unfold eucDot
    have hKeq : ∀ i' : Fin n, (∑ j : Fin d, X i j * X i' j) =
        K_tail i i' + ∑ j ∈ benignOverfitting_headIndices d k, lam j * Z j i * Z j i' := by
      intro i'
      have hPart : (∑ j : Fin d, X i j * X i' j) =
          (∑ j ∈ benignOverfitting_tailIndices d k, X i j * X i' j) +
          (∑ j ∈ benignOverfitting_headIndices d k, X i j * X i' j) := by
        have hDisj : Disjoint (benignOverfitting_tailIndices d k) (benignOverfitting_headIndices d k) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          have h1 : k ≤ j.val := (Finset.mem_filter.mp hj1).2
          have h2 : j.val < k := (Finset.mem_filter.mp hj2).2
          omega
        have hUnion : benignOverfitting_tailIndices d k ∪ benignOverfitting_headIndices d k = Finset.univ := by
          ext j
          simp only [benignOverfitting_tailIndices, benignOverfitting_headIndices, Finset.mem_union,
            Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          omega
        rw [← Finset.sum_union hDisj, hUnion]
      have hXZProd : ∀ j : Fin d, X i j * X i' j = lam j * Z j i * Z j i' := by
        intro j
        rw [hXZ i j, hXZ i' j]
        calc (Real.sqrt (lam j) * Z j i) * (Real.sqrt (lam j) * Z j i')
            = (Real.sqrt (lam j) * Real.sqrt (lam j)) * Z j i * Z j i' := by ring
          _ = lam j * Z j i * Z j i' := by rw [Real.mul_self_sqrt (hNonneg j)]
      rw [hPart]
      simp_rw [hXZProd]
      rw [← hTailDef i i']
    simp_rw [hKeq, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ => by ring
  have hKLower : ∀ v : Fin n → ℝ, μ_min * eucSqNorm v ≤ eucDot v (matVec (benignOverfitting_sampleGram X) v) := by
    intro v
    rw [hSampleGramSplit v, eucDot_add_right]
    have hHeadNN : 0 ≤ eucDot v (∑ j ∈ benignOverfitting_headIndices d k, (lam j * eucDot (Z j) v) • Z j) := by
      have hEq : eucDot v (∑ j ∈ benignOverfitting_headIndices d k, (lam j * eucDot (Z j) v) • Z j) =
          ∑ j ∈ benignOverfitting_headIndices d k, lam j * (eucDot (Z j) v) ^ 2 := by
        unfold eucDot
        calc ∑ i : Fin n, v i * (∑ j ∈ benignOverfitting_headIndices d k, (lam j * ∑ i' : Fin n, Z j i' * v i') • Z j) i
            = ∑ i : Fin n, ∑ j ∈ benignOverfitting_headIndices d k,
                lam j * (∑ i' : Fin n, Z j i' * v i') * (Z j i * v i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Pi.smul_apply, smul_eq_mul]
              ring
          _ = ∑ j ∈ benignOverfitting_headIndices d k, lam j * (∑ i' : Fin n, Z j i' * v i') ^ 2 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              calc ∑ i : Fin n, lam j * (∑ i' : Fin n, Z j i' * v i') * (Z j i * v i)
                  = (lam j * ∑ i' : Fin n, Z j i' * v i') * ∑ i : Fin n, Z j i * v i :=
                    (Finset.mul_sum _ _ _).symm
                _ = lam j * (∑ i' : Fin n, Z j i' * v i') ^ 2 := by rw [sq]; ring
      rw [hEq]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hNonneg j) (sq_nonneg _)
    linarith [hTailLower v]
  -- Bound the tail sum.
  have hTailBound :
      ∑ j ∈ benignOverfitting_tailIndices d k, (lam j) ^ 2 * eucSqNorm (matVec K_inv (Z j)) ≤
        (c₂ / c₁ ^ 2) * ((n : ℝ) / benignOverfitting_effRank_R lam k) := by
    have hEach : ∀ j ∈ benignOverfitting_tailIndices d k,
        (lam j) ^ 2 * eucSqNorm (matVec K_inv (Z j)) ≤
          (c₂ * (n : ℝ) / μ_min ^ 2) * (lam j) ^ 2 := by
      intro j hj
      have hInv := benignOverfitting_inv_sqNorm_le_of_minEig
        (benignOverfitting_sampleGram X) K_inv hKinv hμMin hKLower (Z j)
      have hSqLe : eucSqNorm (matVec K_inv (Z j)) ≤ c₂ * (n : ℝ) / μ_min ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hμMin)]
        have h1 := (hTailColNorm j hj)
        linarith
      calc (lam j) ^ 2 * eucSqNorm (matVec K_inv (Z j))
          ≤ (lam j) ^ 2 * (c₂ * (n : ℝ) / μ_min ^ 2) :=
            mul_le_mul_of_nonneg_left hSqLe (sq_nonneg _)
        _ = (c₂ * (n : ℝ) / μ_min ^ 2) * (lam j) ^ 2 := by ring
    have hSum1 : ∑ j ∈ benignOverfitting_tailIndices d k, (lam j) ^ 2 * eucSqNorm (matVec K_inv (Z j)) ≤
        (c₂ * (n : ℝ) / μ_min ^ 2) * benignOverfitting_tailSqTrace lam k := by
      rw [benignOverfitting_tailSqTrace, Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => hEach j hj
    have hTrPos : 0 < benignOverfitting_tailTrace lam k := by
      by_contra hLe0
      have hTr0 : benignOverfitting_tailTrace lam k = 0 :=
        le_antisymm (not_lt.mp hLe0) (Finset.sum_nonneg fun j _ => hNonneg j)
      have hEach0 : ∀ j ∈ benignOverfitting_tailIndices d k, lam j = 0 :=
        fun j hj => (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hNonneg l).mp hTr0 j hj
      have hSq0 : benignOverfitting_tailSqTrace lam k = 0 := by
        unfold benignOverfitting_tailSqTrace
        exact Finset.sum_eq_zero fun j hj => by rw [hEach0 j hj]; norm_num
      linarith
    have hDenLe : c₁ ^ 2 * (benignOverfitting_tailTrace lam k) ^ 2 ≤ μ_min ^ 2 := by
      have h1 : 0 ≤ c₁ * benignOverfitting_tailTrace lam k := mul_nonneg hc₁.le hTrPos.le
      calc c₁ ^ 2 * (benignOverfitting_tailTrace lam k) ^ 2
          = (c₁ * benignOverfitting_tailTrace lam k) ^ 2 := by ring
        _ ≤ μ_min ^ 2 := pow_le_pow_left₀ h1 hTailCond 2
    have hInvMu : (μ_min ^ 2)⁻¹ ≤ (c₁ ^ 2 * (benignOverfitting_tailTrace lam k) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hDenLe
    refine hSum1.trans ?_
    unfold benignOverfitting_effRank_R
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_div]
    calc (c₂ * (n : ℝ) * (μ_min ^ 2)⁻¹) * benignOverfitting_tailSqTrace lam k
        ≤ (c₂ * (n : ℝ) * (c₁ ^ 2 * (benignOverfitting_tailTrace lam k) ^ 2)⁻¹) *
            benignOverfitting_tailSqTrace lam k := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hInvMu (mul_nonneg hc₂ hnPos.le)) hTailSqPos.le
      _ = c₂ * (c₁ ^ 2)⁻¹ * ((n : ℝ) * (benignOverfitting_tailSqTrace lam k *
            ((benignOverfitting_tailTrace lam k) ^ 2)⁻¹)) := by
          field_simp [hc₁.ne', hTrPos.ne']
  -- Bound the head sum via Woodbury identity `K⁻¹ (λ_j z_j) = K_tail⁻¹ (Z_head q_j)`.
  have hHeadBound :
      ∑ j ∈ benignOverfitting_headIndices d k, (lam j) ^ 2 * eucSqNorm (matVec K_inv (Z j)) ≤
        (μ_max / μ_min) ^ 2 * ((benignOverfitting_headIndices d k).card : ℝ) / (c_Z * (n : ℝ)) := by
    have hTailPsd : ∀ v : Fin n → ℝ, 0 ≤ eucDot v (matVec K_tail v) := fun v =>
      le_trans (mul_nonneg hμMin.le (eucSqNorm_nonneg v)) (hTailLower v)
    have hEachHead : ∀ j ∈ benignOverfitting_headIndices d k,
        (lam j) ^ 2 * eucSqNorm (matVec K_inv (Z j)) ≤
          (μ_max / μ_min) ^ 2 / (c_Z * (n : ℝ)) := by
      intro j hj
      let q : Fin d → ℝ := fun l => if l ∈ benignOverfitting_headIndices d k then M_head_inv l j else 0
      let zq : Fin n → ℝ := ∑ l ∈ benignOverfitting_headIndices d k, q l • Z l
      let vWood : Fin n → ℝ := matVec K_tail_inv zq
      have hK_vWood : matVec (benignOverfitting_sampleGram X) vWood = lam j • Z j := by
        rw [hSampleGramSplit vWood]
        have h1 : matVec K_tail vWood = zq := hTailInv zq
        rw [h1]
        have hSum : zq + ∑ l ∈ benignOverfitting_headIndices d k, (lam l * eucDot (Z l) vWood) • Z l =
            lam j • Z j := by
          have hCoe : ∀ l ∈ benignOverfitting_headIndices d k,
              q l + lam l * eucDot (Z l) vWood = if l = j then lam j else 0 := by
            intro l hl
            have hM := hMHeadInv j hj l hl
            change (lam l)⁻¹ * q l + eucDot (Z l) vWood = if l = j then 1 else 0 at hM
            have hLamL := hHeadPos l hl
            have hMul := congrArg (fun t => lam l * t) hM
            simp only [mul_add] at hMul
            rw [← mul_assoc, mul_inv_cancel₀ hLamL.ne', one_mul] at hMul
            by_cases hlj : l = j
            · subst hlj; simpa using hMul
            · simpa [hlj] using hMul
          dsimp only [zq]
          rw [← Finset.sum_add_distrib]
          have hComb : ∑ l ∈ benignOverfitting_headIndices d k,
                (q l • Z l + (lam l * eucDot (Z l) vWood) • Z l) =
              ∑ l ∈ benignOverfitting_headIndices d k, (if l = j then lam j else 0) • Z l := by
            refine Finset.sum_congr rfl fun l hl => ?_
            rw [← add_smul, hCoe l hl]
          rw [hComb, Finset.sum_eq_single j]
          · simp
          · intro l _ hlj; simp [hlj]
          · intro hNot; exact absurd hj hNot
        exact hSum
      have hUnique : matVec K_inv (lam j • Z j) = vWood := by
        have hInvK : ∀ x : Fin n → ℝ, matVec K_inv (matVec (benignOverfitting_sampleGram X) x) = x := by
          intro x
          have hSymmK : matrixConc_IsSymm (benignOverfitting_sampleGram X) := by
            intro a b; exact eucDot_comm (X a) (X b)
          funext i
          have h1 : matVec K_inv (matVec (benignOverfitting_sampleGram X) x) i =
              eucDot (matrixConc_basisVec i) (matVec K_inv (matVec (benignOverfitting_sampleGram X) x)) := by
            unfold eucDot matrixConc_basisVec
            rw [Finset.sum_eq_single i]
            · simp
            · intro b _ hb; simp [hb]
            · intro hMem; exact absurd (Finset.mem_univ i) hMem
          rw [h1, matrixConc_eucDot_matVec_symm hSymmKinv, eucDot_comm,
            matrixConc_eucDot_matVec_symm hSymmK, hKinv, eucDot_comm]
          unfold eucDot matrixConc_basisVec
          rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hb; simp [hb]
          · intro hMem; exact absurd (Finset.mem_univ i) hMem
        rw [← hK_vWood, hInvK vWood]
      have hEqSq : (lam j) ^ 2 * eucSqNorm (matVec K_inv (Z j)) = eucSqNorm vWood := by
        rw [← hUnique, matrixConc_matVec_smul, eucSqNorm_smul]
      rw [hEqSq]
      have h1 : μ_min ^ 2 * eucSqNorm vWood ≤ eucSqNorm zq :=
        benignOverfitting_inv_sqNorm_le_of_minEig K_tail K_tail_inv hTailInv hμMin hTailLower zq
      have h2 : eucSqNorm zq ≤ μ_max * eucDot zq vWood :=
        benignOverfitting_inv_quad_ge_of_opNorm K_tail K_tail_inv hSymmTail hTailInv
          hμMaxPos hTailUpper hTailPsd zq
      have h3 : eucDot zq vWood ≤
          ∑ l ∈ benignOverfitting_headIndices d k, q l * (if l = j then 1 else 0) := by
        have hQuadEq : eucDot zq vWood =
            ∑ l ∈ benignOverfitting_headIndices d k, q l * eucDot (Z l) vWood := by
          dsimp only [zq]
          unfold eucDot
          calc ∑ i : Fin n, (∑ l ∈ benignOverfitting_headIndices d k, q l • Z l) i * vWood i
              = ∑ i : Fin n, ∑ l ∈ benignOverfitting_headIndices d k, q l * (Z l i * vWood i) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_apply, Finset.sum_mul]
                refine Finset.sum_congr rfl fun l _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
            _ = ∑ l ∈ benignOverfitting_headIndices d k, q l * ∑ i : Fin n, Z l i * vWood i := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
        rw [hQuadEq]
        refine Finset.sum_le_sum fun l hl => ?_
        have hM := hMHeadInv j hj l hl
        change (lam l)⁻¹ * q l + eucDot (Z l) vWood = if l = j then 1 else 0 at hM
        have hLamL := hHeadPos l hl
        calc q l * eucDot (Z l) vWood
            = q l * (if l = j then 1 else 0) - (lam l)⁻¹ * (q l) ^ 2 := by
              have hSub : eucDot (Z l) vWood = (if l = j then 1 else 0) - (lam l)⁻¹ * q l := by linarith
              rw [hSub]
              ring
          _ ≤ q l * (if l = j then 1 else 0) := by
              linarith [mul_nonneg (inv_nonneg.mpr hLamL.le) (sq_nonneg (q l))]
      have h3Simp : (∑ l ∈ benignOverfitting_headIndices d k, q l * (if l = j then (1 : ℝ) else 0)) = q j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hlj; simp [hlj]
        · intro hNot; exact absurd hj hNot
      rw [h3Simp] at h3
      have h4 : c_Z * (n : ℝ) * (q j) ^ 2 ≤ eucSqNorm zq := by
        have hQ : (q j) ^ 2 ≤ ∑ l ∈ benignOverfitting_headIndices d k, (q l) ^ 2 :=
          Finset.single_le_sum (fun l _ => sq_nonneg (q l)) hj
        have hCov := hHeadCov q
        calc c_Z * (n : ℝ) * (q j) ^ 2
            ≤ c_Z * (n : ℝ) * ∑ l ∈ benignOverfitting_headIndices d k, (q l) ^ 2 :=
              mul_le_mul_of_nonneg_left hQ (mul_nonneg hcZ.le hnPos.le)
          _ ≤ eucSqNorm zq := hCov
      have h5 : c_Z * (n : ℝ) * (q j) ^ 2 ≤ μ_max * q j :=
        h4.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hμMaxPos.le))
      have hQNonneg : 0 ≤ q j := by
        have hPos : 0 ≤ μ_max * q j := le_trans (mul_nonneg (mul_nonneg hcZ.le hnPos.le) (sq_nonneg _)) h5
        exact nonneg_of_mul_nonneg_right hPos hμMaxPos
      have hQLe : q j ≤ μ_max / (c_Z * (n : ℝ)) := by
        rcases eq_or_lt_of_le hQNonneg with hq0 | hqPos
        · rw [← hq0]; positivity
        · rw [le_div_iff₀ (mul_pos hcZ hnPos)]
          nlinarith [hqPos]
      have hFinal : μ_min ^ 2 * eucSqNorm vWood ≤ μ_max ^ 2 / (c_Z * (n : ℝ)) := by
        calc μ_min ^ 2 * eucSqNorm vWood
            ≤ eucSqNorm zq := h1
          _ ≤ μ_max * q j := h2.trans (mul_le_mul_of_nonneg_left h3 hμMaxPos.le)
          _ ≤ μ_max * (μ_max / (c_Z * (n : ℝ))) := mul_le_mul_of_nonneg_left hQLe hμMaxPos.le
          _ = μ_max ^ 2 / (c_Z * (n : ℝ)) := by ring
      rw [← le_div_iff₀' (sq_pos_of_pos hμMin)] at hFinal
      refine hFinal.trans (le_of_eq ?_)
      field_simp [hμMin.ne', hcZ.ne', hnPos.ne']
    calc ∑ j ∈ benignOverfitting_headIndices d k, (lam j) ^ 2 * eucSqNorm (matVec K_inv (Z j))
        ≤ ∑ _j ∈ benignOverfitting_headIndices d k, (μ_max / μ_min) ^ 2 / (c_Z * (n : ℝ)) :=
          Finset.sum_le_sum fun j hj => hEachHead j hj
      _ = ((benignOverfitting_headIndices d k).card : ℝ) * ((μ_max / μ_min) ^ 2 / (c_Z * (n : ℝ))) := by
          simp
      _ = (μ_max / μ_min) ^ 2 * ((benignOverfitting_headIndices d k).card : ℝ) / (c_Z * (n : ℝ)) := by
          ring
  rw [benignOverfitting_variance_eq_std σ lam hNonneg X Z hXZ K_inv hSymmKinv]
  have hDisj : Disjoint (benignOverfitting_headIndices d k) (benignOverfitting_tailIndices d k) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 : j.val < k := (Finset.mem_filter.mp hj1).2
    have h2 : k ≤ j.val := (Finset.mem_filter.mp hj2).2
    omega
  have hUnion : benignOverfitting_headIndices d k ∪ benignOverfitting_tailIndices d k = Finset.univ := by
    ext j
    simp only [benignOverfitting_headIndices, benignOverfitting_tailIndices, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hSumSplit :
      ∑ j : Fin d, (lam j) ^ 2 * eucSqNorm (matVec K_inv (Z j)) =
        (∑ j ∈ benignOverfitting_headIndices d k, (lam j) ^ 2 * eucSqNorm (matVec K_inv (Z j))) +
        (∑ j ∈ benignOverfitting_tailIndices d k, (lam j) ^ 2 * eucSqNorm (matVec K_inv (Z j))) := by
    rw [← hUnion, Finset.sum_union hDisj]
  rw [hSumSplit]
  exact mul_le_mul_of_nonneg_left (add_le_add hHeadBound hTailBound) (sq_nonneg σ)

/-- Explicit block-orthogonal design matrix for `d = c * n` witnessing the `R_0(Σ) = O(n)` wall. -/
noncomputable def benignOverfitting_wallDesign (c n : ℕ) (i : Fin n) (j : Fin (c * n)) : ℝ :=
  if j.val / c = i.val then Real.sqrt (n : ℝ) else 0

/-- Diagonal inverse of `X Xᵀ = (c * n) * I_n` on `benignOverfitting_wallDesign`. -/
noncomputable def benignOverfitting_wallKInv (c n : ℕ) (i i' : Fin n) : ℝ :=
  if i = i' then ((c : ℝ) * (n : ℝ))⁻¹ else 0

/-- Packaged witness properties for the `R_0(Σ) = O(n)` small-effective-rank wall. -/
structure benignOverfitting_WallWitness (c n : ℕ) (σ : ℝ) : Prop where
  is_inv : ∀ u, matVec (benignOverfitting_sampleGram (benignOverfitting_wallDesign c n))
    (matVec (benignOverfitting_wallKInv c n) u) = u
  eff_rank_eq : benignOverfitting_effRank_R (fun _ : Fin (c * n) => (1 : ℝ)) 0 = (c : ℝ) * (n : ℝ)
  variance_eq : benignOverfitting_variance σ (fun _ : Fin (c * n) => (1 : ℝ))
    (benignOverfitting_wallDesign c n) (benignOverfitting_wallKInv c n) = σ ^ 2 / (c : ℝ)
  variance_pos : 0 < benignOverfitting_variance σ (fun _ : Fin (c * n) => (1 : ℝ))
    (benignOverfitting_wallDesign c n) (benignOverfitting_wallKInv c n)

/-- **Small Effective Rank Wall (`benignOverfitting_small_effective_rank_wall`):**
1. *(General Lower Bound):* Whenever `‖K‖_op ≤ c₃ * ∑_{j ≥ k} λ_j` and tail columns satisfy
   `c₀ * n ≤ ‖z_j‖₂²`, the variance satisfies
   `σ² * (c₀ / c₃²) * (n / R_k(Σ)) ≤ Variance`, so `R_k(Σ) ≤ C_rank * n` forces a strictly
   positive constant variance wall `σ² * c₀ / (c₃² * C_rank) ≤ Variance` independent of `n, d`.
2. *(Constructive Witness Family):* For all `n ≥ 1`, `c ≥ 1`, `σ > 0`, taking `d = c * n`,
   `Σ = I_d`, and `X = benignOverfitting_wallDesign c n` gives `R_0(Σ) = c * n` (`O(n)`) and
   exact constant non-vanishing variance `benignOverfitting_variance = σ² / c > 0` for all `n`. -/
theorem benignOverfitting_small_effective_rank_wall :
    (∀ {n d k : ℕ} (lam : Fin d → ℝ), (∀ j : Fin d, 0 ≤ lam j) →
      ∀ (X : Fin n → Fin d → ℝ) (Z : Fin d → Fin n → ℝ),
      (∀ i j, X i j = Real.sqrt (lam j) * Z j i) →
      ∀ (K_inv : Fin n → Fin n → ℝ), matrixConc_IsSymm K_inv →
      (∀ u, matVec (benignOverfitting_sampleGram X) (matVec K_inv u) = u) →
      ∀ {c₀ c₃ C_rank σ : ℝ}, 0 ≤ c₀ → 0 < c₃ → 0 < C_rank →
      0 < benignOverfitting_tailTrace lam k →
      0 < benignOverfitting_tailSqTrace lam k →
      matrixConc_opNorm (benignOverfitting_sampleGram X) ≤ c₃ * benignOverfitting_tailTrace lam k →
      (∀ j ∈ benignOverfitting_tailIndices d k, c₀ * (n : ℝ) ≤ eucSqNorm (Z j)) →
      benignOverfitting_effRank_R lam k ≤ C_rank * (n : ℝ) →
      σ ^ 2 * (c₀ / c₃ ^ 2) * ((n : ℝ) / benignOverfitting_effRank_R lam k) ≤
        benignOverfitting_variance σ lam X K_inv ∧
      σ ^ 2 * c₀ / (c₃ ^ 2 * C_rank) ≤ benignOverfitting_variance σ lam X K_inv) ∧
    (∀ {n c : ℕ}, 1 ≤ n → 1 ≤ c → ∀ {σ : ℝ}, 0 < σ →
      benignOverfitting_WallWitness c n σ) := by
  constructor
  · intro n d k lam hNonneg X Z hXZ K_inv hSymmInv hKinv c₀ c₃ C_rank σ
      hc₀ hc₃ hCRank hTailTrPos hTailSqPos hOp hZNorm hSmallRank
    have hKUpper : ∀ v : Fin n → ℝ,
        eucDot v (matVec (benignOverfitting_sampleGram X) v) ≤
          (c₃ * benignOverfitting_tailTrace lam k) * eucSqNorm v := by
      intro v
      have hAbs := matrixConc_abs_quad_le_opNorm (benignOverfitting_sampleGram X) v
      have h1 := (abs_le.mp hAbs).2
      have h2 := mul_le_mul_of_nonneg_right hOp (eucSqNorm_nonneg v)
      exact h1.trans h2
    have hKLower : ∀ v : Fin n → ℝ,
        (c₃ * benignOverfitting_tailTrace lam k)⁻¹ * eucSqNorm v ≤
          eucDot v (matVec K_inv v) := by
      intro v
      have hM : 0 < c₃ * benignOverfitting_tailTrace lam k := mul_pos hc₃ hTailTrPos
      have hSymmK : matrixConc_IsSymm (benignOverfitting_sampleGram X) := by
        intro a b; exact eucDot_comm (X a) (X b)
      have hPsdK : ∀ u : Fin n → ℝ, 0 ≤ eucDot u (matVec (benignOverfitting_sampleGram X) u) := by
        intro u
        have hEq : eucDot u (matVec (benignOverfitting_sampleGram X) u) =
            ∑ j : Fin d, eucDot (fun i => X i j) u ^ 2 := by
          unfold eucDot matVec matRow benignOverfitting_sampleGram
          calc ∑ i : Fin n, u i * ∑ i' : Fin n, (∑ j : Fin d, X i j * X i' j) * u i'
              = ∑ i : Fin n, ∑ i' : Fin n, ∑ j : Fin d, (X i j * u i) * (X i' j * u i') := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i' _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ j : Fin d, (∑ i : Fin n, X i j * u i) ^ 2 := by
                rw [Finset.sum_comm]
                have h2 : ∑ i' : Fin n, ∑ i : Fin n, ∑ j : Fin d, (X i j * u i) * (X i' j * u i') =
                    ∑ j : Fin d, ∑ i' : Fin n, ∑ i : Fin n, (X i j * u i) * (X i' j * u i') := by
                  calc ∑ i' : Fin n, ∑ i : Fin n, ∑ j : Fin d, (X i j * u i) * (X i' j * u i')
                      = ∑ i' : Fin n, ∑ j : Fin d, ∑ i : Fin n, (X i j * u i) * (X i' j * u i') :=
                        Finset.sum_congr rfl fun i' _ => Finset.sum_comm
                    _ = ∑ j : Fin d, ∑ i' : Fin n, ∑ i : Fin n, (X i j * u i) * (X i' j * u i') :=
                        Finset.sum_comm
                rw [h2]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [sq, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i' _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
        rw [hEq]
        exact Finset.sum_nonneg fun j _ => sq_nonneg _
      have hQuad := benignOverfitting_inv_quad_ge_of_opNorm (benignOverfitting_sampleGram X) K_inv
        hSymmK hKinv hM hKUpper hPsdK v
      exact (inv_mul_le_iff₀ hM).mpr hQuad
    have hSqInvLower : ∀ u : Fin n → ℝ,
        (c₃ * benignOverfitting_tailTrace lam k)⁻¹ ^ 2 * eucSqNorm u ≤
          eucSqNorm (matVec K_inv u) := by
      intro u
      have hM : 0 < c₃ * benignOverfitting_tailTrace lam k := mul_pos hc₃ hTailTrPos
      have h1 := hKLower u
      have hCS := eucDot_sq_le_mul_eucSqNorm u (matVec K_inv u)
      have hNN : 0 ≤ (c₃ * benignOverfitting_tailTrace lam k)⁻¹ * eucSqNorm u :=
        mul_nonneg (inv_nonneg.mpr hM.le) (eucSqNorm_nonneg u)
      have hSq := pow_le_pow_left₀ hNN h1 2
      rcases eq_or_lt_of_le (eucSqNorm_nonneg u) with h0 | hPos
      · rw [← h0, mul_zero]; exact eucSqNorm_nonneg _
      · have hComb : ((c₃ * benignOverfitting_tailTrace lam k)⁻¹ * eucSqNorm u) ^ 2 ≤
            eucSqNorm u * eucSqNorm (matVec K_inv u) := hSq.trans hCS
        nlinarith [hPos]
    have hTailLower :
        (c₀ / c₃ ^ 2) * ((n : ℝ) / benignOverfitting_effRank_R lam k) ≤
          ∑ j ∈ benignOverfitting_tailIndices d k, (lam j) ^ 2 * eucSqNorm (matVec K_inv (Z j)) := by
      have hEach : ∀ j ∈ benignOverfitting_tailIndices d k,
          (c₀ * (n : ℝ) / (c₃ * benignOverfitting_tailTrace lam k) ^ 2) * (lam j) ^ 2 ≤
            (lam j) ^ 2 * eucSqNorm (matVec K_inv (Z j)) := by
        intro j hj
        have hInv := hSqInvLower (Z j)
        have hZ := hZNorm j hj
        have hM : 0 < c₃ * benignOverfitting_tailTrace lam k := mul_pos hc₃ hTailTrPos
        have hTerm : c₀ * (n : ℝ) / (c₃ * benignOverfitting_tailTrace lam k) ^ 2 ≤
            eucSqNorm (matVec K_inv (Z j)) := by
          rw [div_le_iff₀ (sq_pos_of_pos hM)]
          have h1 : (c₃ * benignOverfitting_tailTrace lam k) ^ 2 *
              ((c₃ * benignOverfitting_tailTrace lam k)⁻¹ ^ 2 * eucSqNorm (Z j)) =
              eucSqNorm (Z j) := by
            field_simp [hM.ne']
          linarith [mul_le_mul_of_nonneg_left hInv (sq_nonneg (c₃ * benignOverfitting_tailTrace lam k))]
        calc (c₀ * (n : ℝ) / (c₃ * benignOverfitting_tailTrace lam k) ^ 2) * (lam j) ^ 2
            = (lam j) ^ 2 * (c₀ * (n : ℝ) / (c₃ * benignOverfitting_tailTrace lam k) ^ 2) := by ring
          _ ≤ (lam j) ^ 2 * eucSqNorm (matVec K_inv (Z j)) :=
              mul_le_mul_of_nonneg_left hTerm (sq_nonneg _)
      have hSum := Finset.sum_le_sum fun j hj => hEach j hj
      rw [← Finset.mul_sum, ← benignOverfitting_tailSqTrace] at hSum
      refine le_trans (le_of_eq ?_) hSum
      unfold benignOverfitting_effRank_R
      field_simp [hc₃.ne', hTailTrPos.ne', hTailSqPos.ne']
    have hAllNonneg :
        ∑ j ∈ benignOverfitting_tailIndices d k, (lam j) ^ 2 * eucSqNorm (matVec K_inv (Z j)) ≤
          ∑ j : Fin d, (lam j) ^ 2 * eucSqNorm (matVec K_inv (Z j)) :=
      Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (sq_nonneg _) (eucSqNorm_nonneg _)
    have hVarLower :
        σ ^ 2 * (c₀ / c₃ ^ 2) * ((n : ℝ) / benignOverfitting_effRank_R lam k) ≤
          benignOverfitting_variance σ lam X K_inv := by
      rw [benignOverfitting_variance_eq_std σ lam hNonneg X Z hXZ K_inv hSymmInv]
      calc σ ^ 2 * (c₀ / c₃ ^ 2) * ((n : ℝ) / benignOverfitting_effRank_R lam k)
          = σ ^ 2 * ((c₀ / c₃ ^ 2) * ((n : ℝ) / benignOverfitting_effRank_R lam k)) := by ring
        _ ≤ σ ^ 2 * ∑ j : Fin d, (lam j) ^ 2 * eucSqNorm (matVec K_inv (Z j)) :=
            mul_le_mul_of_nonneg_left (hTailLower.trans hAllNonneg) (sq_nonneg σ)
    have hRankPos : 0 < benignOverfitting_effRank_R lam k := by
      unfold benignOverfitting_effRank_R
      exact div_pos (sq_pos_of_pos hTailTrPos) hTailSqPos
    have hWallLower :
        σ ^ 2 * c₀ / (c₃ ^ 2 * C_rank) ≤
          σ ^ 2 * (c₀ / c₃ ^ 2) * ((n : ℝ) / benignOverfitting_effRank_R lam k) := by
      have hInvR : (C_rank * (n : ℝ))⁻¹ ≤ (benignOverfitting_effRank_R lam k)⁻¹ :=
        inv_anti₀ hRankPos hSmallRank
      have hMul : (n : ℝ) * (C_rank * (n : ℝ))⁻¹ ≤ (n : ℝ) * (benignOverfitting_effRank_R lam k)⁻¹ :=
        mul_le_mul_of_nonneg_left hInvR (Nat.cast_nonneg n)
      have hN1 : (n : ℝ) / benignOverfitting_effRank_R lam k ≥ 1 / C_rank := by
        rcases eq_or_lt_of_le (Nat.cast_nonneg n : (0 : ℝ) ≤ n) with hn0 | hnPos
        · rw [← hn0] at hSmallRank
          rw [mul_zero] at hSmallRank
          linarith
        · calc 1 / C_rank = (n : ℝ) * (C_rank * (n : ℝ))⁻¹ := by
                field_simp [hCRank.ne', hnPos.ne']
            _ ≤ (n : ℝ) * (benignOverfitting_effRank_R lam k)⁻¹ := hMul
            _ = (n : ℝ) / benignOverfitting_effRank_R lam k := by rw [div_eq_mul_inv]
      have h2 : σ ^ 2 * (c₀ / c₃ ^ 2) * (1 / C_rank) ≤
          σ ^ 2 * (c₀ / c₃ ^ 2) * ((n : ℝ) / benignOverfitting_effRank_R lam k) :=
        mul_le_mul_of_nonneg_left hN1 (mul_nonneg (sq_nonneg σ) (div_nonneg hc₀ (sq_nonneg c₃)))
      refine le_trans (le_of_eq ?_) h2
      ring
    exact ⟨hVarLower, hWallLower.trans hVarLower⟩
  · intro n c hn hc σ hσ
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcPos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
    have hGramEq : ∀ i i' : Fin n,
        benignOverfitting_sampleGram (benignOverfitting_wallDesign c n) i i' =
          if i = i' then (c : ℝ) * (n : ℝ) else 0 := by
      intro i i'
      unfold benignOverfitting_sampleGram eucDot benignOverfitting_wallDesign
      by_cases hii : i = i'
      · subst hii
        let block : Finset (Fin (c * n)) := Finset.univ.filter fun j : Fin (c * n) => j.val / c = i.val
        have hCard : block.card = c := by
          have hBij : block = Finset.image
              (fun r : Fin c => (⟨i.val * c + r.val, by
                have hr := r.isLt
                have hi := i.isLt
                nlinarith⟩ : Fin (c * n))) Finset.univ := by
            ext j
            simp only [block, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hj
              refine ⟨⟨j.val % c, Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
              have hEq := Nat.div_add_mod j.val c
              rw [hj] at hEq
              nlinarith
            · rintro ⟨r, _, rfl⟩
              change (i.val * c + r.val) / c = i.val
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt r.isLt, zero_add]
          rw [hBij, Finset.card_image_of_injective]
          · simp
          · intro r₁ r₂ hEq
            have hVal := congrArg Fin.val hEq
            dsimp only at hVal
            exact Fin.ext (by omega)
        have hSum : ∑ j : Fin (c * n),
              (if j.val / c = i.val then Real.sqrt (n : ℝ) else 0) *
                (if j.val / c = i.val then Real.sqrt (n : ℝ) else 0) =
            ∑ _j ∈ block, (n : ℝ) := by
          dsimp only [block]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j.val / c = i.val
          · simp [hj, Real.mul_self_sqrt hnPos.le]
          · simp [hj]
        rw [hSum, Finset.sum_const, hCard, nsmul_eq_mul, if_pos rfl]
      · rw [if_neg hii]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j.val / c = i.val
        · have hj' : j.val / c ≠ i'.val := fun h => hii (Fin.ext (hj.symm.trans h))
          rw [if_pos hj, if_neg hj']
          norm_num
        · simp [hj]
    have hInv : ∀ u : Fin n → ℝ,
        matVec (benignOverfitting_sampleGram (benignOverfitting_wallDesign c n))
          (matVec (benignOverfitting_wallKInv c n) u) = u := by
      intro u
      funext i
      unfold matVec matRow eucDot
      simp_rw [hGramEq]
      have hKInvU : ∀ r : Fin n,
          (∑ j : Fin n, benignOverfitting_wallKInv c n r j * u j) = ((c : ℝ) * (n : ℝ))⁻¹ * u r := by
        intro r
        unfold benignOverfitting_wallKInv
        rw [Finset.sum_eq_single r]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro hMem; exact absurd (Finset.mem_univ r) hMem
      simp_rw [hKInvU]
      rw [Finset.sum_eq_single i]
      · simp only [ite_true]
        field_simp [hcPos.ne', hnPos.ne']
      · intro b _ hb; simp [Ne.symm hb]
      · intro hMem; exact absurd (Finset.mem_univ i) hMem
    have hTail0 : benignOverfitting_tailIndices (c * n) 0 = Finset.univ := by
      ext j
      simp [benignOverfitting_tailIndices]
    have hRank : benignOverfitting_effRank_R (fun _ : Fin (c * n) => (1 : ℝ)) 0 = (c : ℝ) * (n : ℝ) := by
      unfold benignOverfitting_effRank_R benignOverfitting_tailTrace benignOverfitting_tailSqTrace
      rw [hTail0]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_pow]
      push_cast
      have hProdPos : (0 : ℝ) < (c : ℝ) * (n : ℝ) := mul_pos hcPos hnPos
      field_simp [hProdPos.ne']
    have hVar : benignOverfitting_variance σ (fun _ : Fin (c * n) => (1 : ℝ))
        (benignOverfitting_wallDesign c n) (benignOverfitting_wallKInv c n) = σ ^ 2 / (c : ℝ) := by
      unfold benignOverfitting_variance benignOverfitting_projCoeff
      have hProj : ∀ (j : Fin (c * n)) (i : Fin n),
          (∑ r : Fin n, benignOverfitting_wallDesign c n r j * benignOverfitting_wallKInv c n r i) =
            if j.val / c = i.val then Real.sqrt (n : ℝ) * ((c : ℝ) * (n : ℝ))⁻¹ else 0 := by
        intro j i
        unfold benignOverfitting_wallKInv benignOverfitting_wallDesign
        rw [Finset.sum_eq_single i]
        · by_cases hj : j.val / c = i.val <;> simp [hj]
        · intro r _ hri; simp [hri]
        · intro hMem; exact absurd (Finset.mem_univ i) hMem
      simp_rw [hProj]
      have hInner : ∀ j : Fin (c * n),
          (∑ i : Fin n,
            (if j.val / c = i.val then Real.sqrt (n : ℝ) * ((c : ℝ) * (n : ℝ))⁻¹ else 0) ^ 2) =
            ((c : ℝ) ^ 2 * (n : ℝ))⁻¹ := by
        intro j
        have hjLt : j.val / c < n := by
          have hj := j.isLt
          exact Nat.div_lt_of_lt_mul (by linarith)
        rw [Finset.sum_eq_single (⟨j.val / c, hjLt⟩ : Fin n)]
        · simp only [ite_true, mul_pow, inv_pow, Real.sq_sqrt hnPos.le]
          field_simp [hcPos.ne', hnPos.ne']
        · intro i _ hi
          have hNe : j.val / c ≠ i.val := fun hEq => hi (Fin.ext hEq.symm)
          simp [hNe]
        · intro hMem; exact absurd (Finset.mem_univ _) hMem
      simp_rw [hInner, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp [hcPos.ne', hnPos.ne']
    exact ⟨hInv, hRank, hVar, by rw [hVar]; positivity⟩

end StatisticalLearningBounds.FiniteWidthNTKAndBenignOverfitting
