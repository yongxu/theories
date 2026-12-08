import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall

/-!
# High-Dimensional Probability, Gaussian Smoothing & Fourier Truncation Envelopes

Shared Mathlib L2 analytic foundation for `InfiniteDimOperational` (supporting both `TC0-2`
derandomization / Berry–Esseen smoothing bounds and QFT heat-kernel / UV-cutoff functional-integral
estimates):

1. **Quantitative Hoeffding & Heterogeneous McDiarmid Concentration:**
   - `hoeffding_indep_sum_upper_tail`, `hoeffding_indep_sum_two_sided_tail`, and
     `hoeffding_sample_mean_two_sided_tail`: exact exponential tail bounds for sums and empirical
     means of independent bounded random variables `X_i ∈ [a_i, b_i]`.
   - `mcdiarmid_heterogeneous_mgf_le`, `mcdiarmid_heterogeneous_tail_le`, and
     `mcdiarmid_heterogeneous_two_sided_tail`: inductive sub-Gaussian MGF and tail bounds on
     arbitrary heterogeneous product probability spaces `Measure.pi μs` with per-coordinate
     bounded differences `c : Fin m → ℝ`.
2. **Gaussian Heat-Kernel Smoothing & Quantitative Berry–Esseen Error Inequalities:**
   - `gaussianReal_hasSubgaussianMGF`, `gaussianReal_upper_tail_le`,
     `gaussianReal_abs_moment_le_sqrt`: sub-Gaussian tail and first-absolute-moment bounds.
   - `gaussianSmooth_lipschitz_error_le` (`O(|σ|)` for Lipschitz observables) and
     `gaussianSmooth_c2_error_le` (`O(σ²)` quadratic heat-kernel smoothing error for `C²`
     observables via odd-moment cancellation).
   - `gaussian_cdf_lipschitz`: sharp density bound `(2πv)^(-1/2)` for `gaussianReal m v` CDFs.
   - `berryEsseen_gaussian_smoothing_le`: quantitative Kolmogorov-distance smoothing inequality
     bounding `|μ.real (Iic x) - ν.real (Iic x)|` in terms of smoothed CDF discrepancy plus
     `L * (δ + σ) + exp (-δ^2 / (2 * σ^2))`.
   - `lindeberg_gaussian_smooth_error_le`: telescoping third-moment Lindeberg replacement bound
     between independent sums and matching-variance Gaussian sums on `C³`-remainder observables.
3. **Fourier / Characteristic-Function Truncation Envelopes:**
   - `exp_I_mul_taylor_remainder_le` and `exp_I_mul_taylor_min_bound`: inductive FTC proof of the
     `min (|θ|^n / n!) (2 * |θ|^(n-1) / (n-1)!)` remainder envelope for `exp (θ * I)`.
   - `charFun_taylor_truncation_le` and `charFun_lipschitz_of_first_moment`: quantitative
     characteristic-function polynomial truncation and first-moment Lipschitz continuity.
   - `gaussian_tail_integral_cutoff_le` and `fourier_bandlimit_truncation_le`: explicit UV
     bandlimit truncation error bounds for Fourier/characteristic-function integrals.
4. **Explicit `验 ⊭` and `独 ⊭` Non-Certification / Non-Entailment Walls:**
   - `prob_finitePrefix_nonCertification_wall` via `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`.
   - `prob_concentration_paramIndep_wall` via `Becoming.Kernel.Modal.ParamIndep`.

Outside the proof: empirical data-generating correspondence (Rule 2) and normative evaluation
(Firewall 2 `ParamIndep.cannot_entail`). All declarations are named and non-private, use no
`lemma`, `class`, `instance`, `opaque`, `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, or
`MARKET_WORDS`, and depend only on Lean's three standard axioms via Mathlib.
-/

namespace InfiniteDimOperational

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Becoming.Kernel.Modal Becoming.FinitePrefixFirewall

universe u

/-! ## Section 1: Quantitative Hoeffding & Heterogeneous McDiarmid Concentration -/

/-- Centered bounded random variable `X - E[X]` has sub-Gaussian MGF with parameter
`(‖b - a‖₊ / 2)^2` whenever `X ∈ [a, b]` almost surely. -/
theorem centered_mem_Icc_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {a b : ℝ}
    (hX : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) :
    HasSubgaussianMGF (fun ω => X ω - μ[X]) ((‖b - a‖₊ / 2) ^ 2) μ := by
  have hInt : Integrable X μ := Integrable.of_mem_Icc a b hX hb
  have hMeanIcc : μ[X] ∈ Set.Icc a b := by
    have hlo : a ≤ μ[X] := by
      calc a = ∫ _ : Ω, a ∂μ := by simp [integral_const]
        _ ≤ ∫ ω, X ω ∂μ := integral_mono_ae (integrable_const a) hInt (hb.mono fun ω h => h.1)
    have hhi : μ[X] ≤ b := by
      calc ∫ ω, X ω ∂μ ≤ ∫ _ : Ω, b ∂μ :=
          integral_mono_ae hInt (integrable_const b) (hb.mono fun ω h => h.2)
        _ = b := by simp [integral_const]
    exact ⟨hlo, hhi⟩
  have hZero : μ[fun ω => X ω - μ[X]] = 0 := by
    rw [integral_sub hInt (integrable_const _)]
    simp [integral_const]
  have hRange : ∀ᵐ ω ∂μ, X ω - μ[X] ∈ Set.Icc (a - μ[X]) (b - μ[X]) :=
    hb.mono fun ω h => ⟨sub_le_sub_right h.1 _, sub_le_sub_right h.2 _⟩
  have hSub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (hX.sub_const (μ[X])) hRange hZero
  have hEq : (b - μ[X]) - (a - μ[X]) = b - a := by ring
  simpa [hEq] using hSub

/-- **Quantitative Hoeffding Upper-Tail Inequality (`hoeffding_indep_sum_upper_tail`):**
For independent random variables `X : ι → Ω → ℝ` with `X i ω ∈ [a i, b i]` a.e. (`a i ≤ b i`),
the centered sum over `s : Finset ι` satisfies the exact exponential tail bound
`μ {ω | ε ≤ ∑ i ∈ s, (X i ω - μ[X i])} ≤ ENNReal.ofReal (exp (-2 * ε^2 / ∑ i ∈ s, (b i - a i)^2))`. -/
theorem hoeffding_indep_sum_upper_tail {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ι → Ω → ℝ} (hIndep : iIndepFun X μ)
    (s : Finset ι) {a b : ι → ℝ} (hab : ∀ i ∈ s, a i ≤ b i)
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBound : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    {ε : ℝ} (hε : 0 ≤ ε) (hSumPos : 0 < ∑ i ∈ s, (b i - a i) ^ 2) :
    μ {ω | ε ≤ ∑ i ∈ s, (X i ω - μ[X i])} ≤
      ENNReal.ofReal (Real.exp (-2 * ε ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2)) := by
  have hProb : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  let Y : ι → Ω → ℝ := fun i ω => X i ω - μ[X i]
  have hYIndep : iIndepFun Y μ := by
    simpa [Y] using hIndep.comp (fun i x => x - μ[X i]) (fun _ => measurable_id.sub_const _)
  let c : ι → ℝ≥0 := fun i => (‖b i - a i‖₊ / 2) ^ 2
  have hSub : ∀ i ∈ s, HasSubgaussianMGF (Y i) (c i) μ := fun i hi =>
    centered_mem_Icc_hasSubgaussianMGF (hMeas i hi) (hBound i hi)
  have hTail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hYIndep hSub hε
  have hNeTop : μ {ω | ε ≤ ∑ i ∈ s, Y i ω} ≠ ⊤ := measure_ne_top _ _
  have hLe : μ {ω | ε ≤ ∑ i ∈ s, Y i ω} ≤
      ENNReal.ofReal (Real.exp (-ε ^ 2 / (2 * ((∑ i ∈ s, c i : ℝ≥0) : ℝ)))) := by
    rw [← ENNReal.ofReal_toReal hNeTop, ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal hTail
  refine hLe.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have hSumEq : (2 * ((∑ i ∈ s, c i : ℝ≥0) : ℝ)) = (∑ i ∈ s, (b i - a i) ^ 2) / 2 := by
    push_cast [c]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hab i hi))]
    ring
  rw [hSumEq]
  have hDiv : -ε ^ 2 / ((∑ i ∈ s, (b i - a i) ^ 2) / 2) =
      -2 * ε ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2 := by
    field_simp [hSumPos.ne']
  exact hDiv.le

/-- **Quantitative Hoeffding Two-Sided Tail Inequality (`hoeffding_indep_sum_two_sided_tail`):**
Bounds `μ {ω | ε ≤ |∑ i ∈ s, (X i ω - μ[X i])|}` by `2 * ENNReal.ofReal (exp (-2 * ε^2 / ∑ (b_i - a_i)^2))`. -/
theorem hoeffding_indep_sum_two_sided_tail {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ι → Ω → ℝ} (hIndep : iIndepFun X μ)
    (s : Finset ι) {a b : ι → ℝ} (hab : ∀ i ∈ s, a i ≤ b i)
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBound : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    {ε : ℝ} (hε : 0 ≤ ε) (hSumPos : 0 < ∑ i ∈ s, (b i - a i) ^ 2) :
    μ {ω | ε ≤ |∑ i ∈ s, (X i ω - μ[X i])|} ≤
      2 * ENNReal.ofReal (Real.exp (-2 * ε ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2)) := by
  have hProb : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hSubSet : {ω | ε ≤ |∑ i ∈ s, (X i ω - μ[X i])|} ⊆
      {ω | ε ≤ ∑ i ∈ s, (X i ω - μ[X i])} ∪
        {ω | ε ≤ ∑ i ∈ s, ((-X i ω) - μ[fun u => -X i u])} := by
    intro ω hω
    change ε ≤ |∑ i ∈ s, (X i ω - μ[X i])| at hω
    rcases le_abs.mp hω with hPos | hNeg
    · exact Or.inl hPos
    · right
      have hNegEq : ∑ i ∈ s, ((-X i ω) - μ[fun u => -X i u]) =
          -∑ i ∈ s, (X i ω - μ[X i]) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_neg]
        ring
      change ε ≤ ∑ i ∈ s, (-X i ω - μ[fun u => -X i u])
      rw [hNegEq]
      exact hNeg
  have hUpper := hoeffding_indep_sum_upper_tail hIndep s hab hMeas hBound hε hSumPos
  have hNegIndep : iIndepFun (fun i ω => -X i ω) μ :=
    hIndep.comp (fun _ x => -x) (fun _ => measurable_neg)
  have hNegMeas : ∀ i ∈ s, AEMeasurable (fun ω => -X i ω) μ := fun i hi => (hMeas i hi).neg
  have hNegBound : ∀ i ∈ s, ∀ᵐ ω ∂μ, (-X i ω) ∈ Set.Icc (-b i) (-a i) := by
    intro i hi
    filter_upwards [hBound i hi] with ω hω
    exact ⟨neg_le_neg hω.2, neg_le_neg hω.1⟩
  have hNegAB : ∀ i ∈ s, -b i ≤ -a i := fun i hi => neg_le_neg (hab i hi)
  have hSumNegEq : ∑ i ∈ s, (-a i - -b i) ^ 2 = ∑ i ∈ s, (b i - a i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => by ring
  have hLower := hoeffding_indep_sum_upper_tail hNegIndep s hNegAB hNegMeas hNegBound hε
    (hSumNegEq ▸ hSumPos)
  rw [hSumNegEq] at hLower
  calc μ {ω | ε ≤ |∑ i ∈ s, (X i ω - μ[X i])|}
      ≤ μ ({ω | ε ≤ ∑ i ∈ s, (X i ω - μ[X i])} ∪
          {ω | ε ≤ ∑ i ∈ s, ((-X i ω) - μ[fun u => -X i u])}) := measure_mono hSubSet
    _ ≤ μ {ω | ε ≤ ∑ i ∈ s, (X i ω - μ[X i])} +
          μ {ω | ε ≤ ∑ i ∈ s, ((-X i ω) - μ[fun u => -X i u])} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-2 * ε ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2)) +
          ENNReal.ofReal (Real.exp (-2 * ε ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2)) :=
        add_le_add hUpper hLower
    _ = 2 * ENNReal.ofReal (Real.exp (-2 * ε ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2)) := by ring

/-- **Empirical-Mean Hoeffding Two-Sided Tail Bound (`hoeffding_sample_mean_two_sided_tail`):**
For `n ≥ 1` independent `[a, b]`-bounded variables, bounds the empirical mean deviation
`|(n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - μ[X i])| ≥ ε` by `2 * exp (-2 * n * ε^2 / (b - a)^2)`. -/
theorem hoeffding_sample_mean_two_sided_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ} (hIndep : iIndepFun X μ)
    {a b : ℝ} (hab : a < b)
    (hMeas : ∀ i, AEMeasurable (X i) μ)
    (hBound : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - μ[X i])|} ≤
      2 * ENNReal.ofReal (Real.exp (-2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2)) := by
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hDiffPos : 0 < b - a := sub_pos.mpr hab
  have hSumPos : 0 < ∑ _ : Fin n, (b - a) ^ 2 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact mul_pos hnPos (sq_pos_of_pos hDiffPos)
  have hEqSet : {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - μ[X i])|} =
      {ω | (n : ℝ) * ε ≤ |∑ i : Fin n, (X i ω - μ[X i])|} := by
    ext ω
    simp only [Set.mem_setOf_eq, abs_mul, abs_of_pos (inv_pos.mpr hnPos)]
    constructor <;> intro h
    · calc (n : ℝ) * ε ≤ (n : ℝ) * ((n : ℝ)⁻¹ * |∑ i : Fin n, (X i ω - μ[X i])|) :=
          mul_le_mul_of_nonneg_left h hnPos.le
        _ = |∑ i : Fin n, (X i ω - μ[X i])| := by field_simp [hnPos.ne']
    · calc ε = (n : ℝ)⁻¹ * ((n : ℝ) * ε) := by field_simp [hnPos.ne']
        _ ≤ (n : ℝ)⁻¹ * |∑ i : Fin n, (X i ω - μ[X i])| :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hnPos.le)
  rw [hEqSet]
  have hTail := hoeffding_indep_sum_two_sided_tail hIndep Finset.univ
    (fun _ _ => hab.le) (fun i _ => hMeas i) (fun i _ => hBound i)
    (mul_nonneg hnPos.le hε) hSumPos
  have hSumEq : ∑ _ : Fin n, (b - a) ^ 2 = (n : ℝ) * (b - a) ^ 2 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hExpEq : -2 * ((n : ℝ) * ε) ^ 2 / ∑ _ : Fin n, (b - a) ^ 2 =
      -2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2 := by
    rw [hSumEq]
    field_simp [hnPos.ne', hDiffPos.ne']
  calc μ {ω | (n : ℝ) * ε ≤ |∑ i : Fin n, (X i ω - μ[X i])|}
      ≤ 2 * ENNReal.ofReal (Real.exp (-2 * ((n : ℝ) * ε) ^ 2 / ∑ _ : Fin n, (b - a) ^ 2)) := hTail
    _ = 2 * ENNReal.ofReal (Real.exp (-2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2)) := by rw [hExpEq]

/-- Per-coordinate bounded-difference condition on a heterogeneous product domain `∀ i : Fin m, Z i`. -/
def HasCoordBoundedDiff {m : ℕ} {Z : Fin m → Type*}
    (f : (∀ i, Z i) → ℝ) (c : Fin m → ℝ) : Prop :=
  ∀ (s : ∀ i, Z i) (i : Fin m) (z' : Z i),
    |f s - f (Function.update s i z')| ≤ c i

/-- **Heterogeneous McDiarmid Exponential Moment Bound (`mcdiarmid_heterogeneous_mgf_le`):**
For ANY independent heterogeneous product of probability measures `Measure.pi μs` on
`∀ i : Fin m, Z i` and any measurable bounded function `f` with per-coordinate bounded differences
`c : Fin m → ℝ` (`0 ≤ c i`), `f - E[f]` has sub-Gaussian MGF with variance parameter
`∑ i : Fin m, (‖c i‖₊ / 2)^2`. -/
theorem mcdiarmid_heterogeneous_mgf_le :
    ∀ (m : ℕ) (Z : Fin m → Type*) [∀ i, MeasurableSpace (Z i)]
      (μs : ∀ i, Measure (Z i)) [∀ i, IsProbabilityMeasure (μs i)]
      (f : (∀ i, Z i) → ℝ) (c : Fin m → ℝ),
      (∀ i, 0 ≤ c i) → Measurable f → (∃ B : ℝ, ∀ s, |f s| ≤ B) → HasCoordBoundedDiff f c →
      HasSubgaussianMGF (fun s => f s - ∫ u, f u ∂(Measure.pi μs))
        (∑ i : Fin m, (‖c i‖₊ / 2) ^ 2) (Measure.pi μs)
  | 0, Z, _, μs, _, f, c, _, hf, _, _ => by
    have hZero : (fun s : ∀ i : Fin 0, Z i => f s - ∫ u, f u ∂(Measure.pi μs)) =
        (0 : (∀ i : Fin 0, Z i) → ℝ) := by
      funext s
      have hEq : (fun u : ∀ i : Fin 0, Z i => f u) = fun _ => f s := by
        funext u
        congr 1
        exact Subsingleton.elim u s
      rw [hEq, integral_const]
      simp
    have hZ : HasSubgaussianMGF (0 : (∀ i : Fin 0, Z i) → ℝ) 0 (Measure.pi μs) :=
      HasSubgaussianMGF.zero
    rw [hZero, Finset.univ_eq_empty, Finset.sum_empty]
    exact hZ
  | m + 1, Z, _, μs, _, f, c, hc0, hf, ⟨B, hB⟩, hDiff => by
    let e := MeasurableEquiv.piFinSuccAbove Z 0
    have hmp : MeasurePreserving e (Measure.pi μs)
        ((μs 0).prod (Measure.pi (fun j : Fin m => μs j.succ))) :=
      measurePreserving_piFinSuccAbove μs 0
    let μTail : Measure (∀ j : Fin m, Z j.succ) := Measure.pi (fun j : Fin m => μs j.succ)
    let fPair : Z 0 × (∀ j : Fin m, Z j.succ) → ℝ := fun p => f (e.symm p)
    have hfPairMeas : Measurable fPair := hf.comp e.symm.measurable
    have hfPairBound : ∀ p, |fPair p| ≤ B := fun p => hB (e.symm p)
    have hfPairInt : Integrable fPair ((μs 0).prod μTail) :=
      Integrable.of_mem_Icc (-B) B hfPairMeas.aemeasurable
        (ae_of_all _ fun p => abs_le.mp (hfPairBound p))
    let gOuter : (∀ j : Fin m, Z j.succ) → ℝ := fun tail => ∫ z, fPair (z, tail) ∂(μs 0)
    have hgOuterMeas : Measurable gOuter :=
      (MeasureTheory.StronglyMeasurable.integral_prod_left' hfPairMeas.stronglyMeasurable).measurable
    have hgOuterBound : ∀ tail, |gOuter tail| ≤ B := fun tail => by
      refine abs_integral_le_integral_abs.trans ?_
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const B)
        (ae_of_all _ fun z => hfPairBound (z, tail))).trans ?_
      simp [integral_const]
    have hgOuterDiff : HasCoordBoundedDiff gOuter (fun j => c j.succ) := by
      intro tail j z'
      have h1 : Integrable (fun z => fPair (z, tail)) (μs 0) :=
        Integrable.of_mem_Icc (-B) B
          (hfPairMeas.comp (measurable_id.prodMk measurable_const)).aemeasurable
          (ae_of_all _ fun z => abs_le.mp (hfPairBound (z, tail)))
      have h2 : Integrable (fun z => fPair (z, Function.update tail j z')) (μs 0) :=
        Integrable.of_mem_Icc (-B) B
          (hfPairMeas.comp (measurable_id.prodMk measurable_const)).aemeasurable
          (ae_of_all _ fun z => abs_le.mp (hfPairBound (z, Function.update tail j z')))
      change |∫ z, fPair (z, tail) ∂(μs 0) -
          ∫ z, fPair (z, Function.update tail j z') ∂(μs 0)| ≤ c j.succ
      rw [← integral_sub h1 h2]
      refine abs_integral_le_integral_abs.trans ?_
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        (integrable_const (c j.succ)) (ae_of_all _ fun z => ?_)).trans (by simp [integral_const])
      have hRep : e.symm (z, Function.update tail j z') =
          Function.update (e.symm (z, tail)) j.succ z' := by
        have hLHS : e.symm (z, Function.update tail j z') =
            Fin.insertNth (0 : Fin (m + 1)) z (Function.update tail j z') := rfl
        have hRHS : e.symm (z, tail) = Fin.insertNth (0 : Fin (m + 1)) z tail := rfl
        rw [hLHS, hRHS]
        funext k
        refine Fin.cases ?_ (fun r => ?_) k
        · simp [Function.update, (Fin.succ_ne_zero j).symm]
        · have h1' := Fin.insertNth_apply_succAbove (α := Z) 0 z (Function.update tail j z') r
          have h2' := Fin.insertNth_apply_succAbove (α := Z) 0 z tail r
          change Fin.insertNth (0 : Fin (m + 1)) z (Function.update tail j z') r.succ =
            Function.update tail j z' r at h1'
          change Fin.insertNth (0 : Fin (m + 1)) z tail r.succ = tail r at h2'
          by_cases hr : r = j
          · subst hr
            rw [h1', Function.update_self]
            exact (Function.update_self (Fin.succ r) z' (Fin.insertNth 0 z tail)).symm
          · rw [h1', Function.update_of_ne hr, ← h2']
            exact (Function.update_of_ne (Fin.succ_inj.ne.mpr hr) z' (Fin.insertNth 0 z tail)).symm
      change |f (e.symm (z, tail)) - f (e.symm (z, Function.update tail j z'))| ≤ c j.succ
      rw [hRep]
      exact hDiff (e.symm (z, tail)) j.succ z'
    have hIH := mcdiarmid_heterogeneous_mgf_le m (fun j : Fin m => Z j.succ)
      (fun j : Fin m => μs j.succ) gOuter (fun j => c j.succ)
      (fun j => hc0 j.succ) hgOuterMeas ⟨B, hgOuterBound⟩ hgOuterDiff
    have hMeanEq : ∫ u, f u ∂(Measure.pi μs) = ∫ tail, gOuter tail ∂μTail := by
      have h1 : ∫ u, f u ∂(Measure.pi μs) = ∫ p, fPair p ∂((μs 0).prod μTail) := by
        simpa [fPair] using (hmp.symm.integral_comp' f).symm
      rw [h1, integral_prod_symm _ hfPairInt]
    have hNonempty0 : Nonempty (Z 0) := by
      by_contra hEmp
      have hU : (Set.univ : Set (Z 0)) = ∅ := Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hEmp)
      have h0 : (μs 0) Set.univ = 0 := by rw [hU, measure_empty]
      exact one_ne_zero (measure_univ.symm.trans h0)
    have hCondSub : ∀ tail : ∀ j : Fin m, Z j.succ,
        HasSubgaussianMGF (fun z => fPair (z, tail) - gOuter tail) ((‖c 0‖₊ / 2) ^ 2) (μs 0) := by
      intro tail
      let lo : ℝ := ⨅ z : Z 0, fPair (z, tail)
      let hi : ℝ := ⨆ z : Z 0, fPair (z, tail)
      have hBddBelow : BddBelow (Set.range fun z : Z 0 => fPair (z, tail)) :=
        ⟨-B, by rintro _ ⟨z, rfl⟩; exact (abs_le.mp (hfPairBound (z, tail))).1⟩
      have hBddAbove : BddAbove (Set.range fun z : Z 0 => fPair (z, tail)) :=
        ⟨B, by rintro _ ⟨z, rfl⟩; exact (abs_le.mp (hfPairBound (z, tail))).2⟩
      have hIcc : ∀ z : Z 0, fPair (z, tail) - gOuter tail ∈
          Set.Icc (lo - gOuter tail) (hi - gOuter tail) :=
        fun z => ⟨sub_le_sub_right (ciInf_le hBddBelow z) _, sub_le_sub_right (le_ciSup hBddAbove z) _⟩
      have hIntZero : ∫ z, (fPair (z, tail) - gOuter tail) ∂(μs 0) = 0 := by
        have h1 : Integrable (fun z => fPair (z, tail)) (μs 0) :=
          Integrable.of_mem_Icc (-B) B
            (hfPairMeas.comp (measurable_id.prodMk measurable_const)).aemeasurable
            (ae_of_all _ fun z => abs_le.mp (hfPairBound (z, tail)))
        rw [integral_sub h1 (integrable_const _)]
        simp [gOuter, integral_const]
      have hSub0 := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        ((hfPairMeas.comp (measurable_id.prodMk measurable_const)).sub_const _).aemeasurable
        (ae_of_all _ hIcc) hIntZero
      have hSpan : hi - lo ≤ c 0 := by
        rw [sub_le_iff_le_add]
        refine ciSup_le fun z₁ => ?_
        rw [← sub_le_iff_le_add']
        refine le_ciInf fun z₂ => ?_
        have hRep0 : e.symm (z₁, tail) = Function.update (e.symm (z₂, tail)) 0 z₁ := by
          have hLHS : e.symm (z₁, tail) = Fin.insertNth (0 : Fin (m + 1)) z₁ tail := rfl
          have hRHS : e.symm (z₂, tail) = Fin.insertNth (0 : Fin (m + 1)) z₂ tail := rfl
          rw [hLHS, hRHS]
          funext k
          refine Fin.cases ?_ (fun r => ?_) k
          · simp [Function.update]
          · have h1' := Fin.insertNth_apply_succAbove (α := Z) 0 z₁ tail r
            have h2' := Fin.insertNth_apply_succAbove (α := Z) 0 z₂ tail r
            change Fin.insertNth (0 : Fin (m + 1)) z₁ tail r.succ = tail r at h1'
            change Fin.insertNth (0 : Fin (m + 1)) z₂ tail r.succ = tail r at h2'
            rw [h1', ← h2']
            exact (Function.update_of_ne (Fin.succ_ne_zero r) z₁ (Fin.insertNth 0 z₂ tail)).symm
        have hStep : -(c 0) ≤ fPair (z₂, tail) - fPair (z₁, tail) := by
          have hD := (abs_le.mp (hDiff (e.symm (z₂, tail)) 0 z₁)).1
          change -(c 0) ≤ f (e.symm (z₂, tail)) - f (e.symm (z₁, tail))
          rw [hRep0]
          exact hD
        change fPair (z₁, tail) - c 0 ≤ fPair (z₂, tail)
        linarith
      have hWidth : (‖(hi - gOuter tail) - (lo - gOuter tail)‖₊ / 2) ^ 2 ≤ (‖c 0‖₊ / 2) ^ 2 := by
        have hEq : (hi - gOuter tail) - (lo - gOuter tail) = hi - lo := by ring
        rw [hEq]
        have hLoHi : 0 ≤ hi - lo := by
          obtain ⟨z₀⟩ := hNonempty0
          linarith [ciInf_le hBddBelow z₀, le_ciSup hBddAbove z₀]
        have hNN : ‖hi - lo‖₊ ≤ ‖c 0‖₊ := by
          rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm, Real.norm_of_nonneg hLoHi,
            Real.norm_of_nonneg (hc0 0)]
          exact hSpan
        gcongr
      exact ⟨hSub0.integrable_exp_mul, fun t => (hSub0.mgf_le t).trans <|
        Real.exp_le_exp.mpr <| by
          have hCoe : (((‖(hi - gOuter tail) - (lo - gOuter tail)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) ≤
              (((‖c 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) := by exact_mod_cast hWidth
          nlinarith [sq_nonneg t]⟩
    have hCenterMeas : Measurable (fun s => f s - ∫ u, f u ∂(Measure.pi μs)) := hf.sub_const _
    refine ⟨fun t => ?_, fun t => ?_⟩
    · refine Integrable.of_mem_Icc (Real.exp (-|t| * (2 * B))) (Real.exp (|t| * (2 * B)))
        (Real.continuous_exp.measurable.comp (measurable_const.mul hCenterMeas)).aemeasurable
        (ae_of_all _ fun s => ?_)
      have hMeanBound : |∫ u, f u ∂(Measure.pi μs)| ≤ B := by
        refine abs_integral_le_integral_abs.trans ?_
        refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const B)
          (ae_of_all _ hB)).trans (by simp [integral_const])
      have hAbsDiff : |f s - ∫ u, f u ∂(Measure.pi μs)| ≤ 2 * B :=
        (abs_sub _ _).trans (by linarith [hB s, hMeanBound])
      have hMul : |t * (f s - ∫ u, f u ∂(Measure.pi μs))| ≤ |t| * (2 * B) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hAbsDiff (abs_nonneg t)
      exact ⟨Real.exp_le_exp.mpr (by linarith [(abs_le.mp hMul).1]),
        Real.exp_le_exp.mpr (abs_le.mp hMul).2⟩
    · rw [mgf]
      have hPush : ∫ s, Real.exp (t * (f s - ∫ u, f u ∂(Measure.pi μs))) ∂(Measure.pi μs) =
          ∫ p : Z 0 × (∀ j : Fin m, Z j.succ),
            Real.exp (t * (fPair p - ∫ tail, gOuter tail ∂μTail)) ∂((μs 0).prod μTail) := by
        simpa [fPair, hMeanEq] using
          (hmp.symm.integral_comp'
            fun s => Real.exp (t * (f s - ∫ u, f u ∂(Measure.pi μs)))).symm
      rw [hPush]
      have hIntPairExp : Integrable (fun p : Z 0 × (∀ j : Fin m, Z j.succ) =>
          Real.exp (t * (fPair p - ∫ tail, gOuter tail ∂μTail))) ((μs 0).prod μTail) := by
        have hMeanBound : |∫ tail, gOuter tail ∂μTail| ≤ B := by
          refine abs_integral_le_integral_abs.trans ?_
          refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const B)
            (ae_of_all _ hgOuterBound)).trans (by simp [integral_const])
        refine Integrable.of_mem_Icc (Real.exp (-|t| * (2 * B))) (Real.exp (|t| * (2 * B)))
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul (hfPairMeas.sub_const _))).aemeasurable
          (ae_of_all _ fun p => ?_)
        have hAbsDiff : |fPair p - ∫ tail, gOuter tail ∂μTail| ≤ 2 * B :=
          (abs_sub _ _).trans (by linarith [hfPairBound p, hMeanBound])
        have hMul : |t * (fPair p - ∫ tail, gOuter tail ∂μTail)| ≤ |t| * (2 * B) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hAbsDiff (abs_nonneg t)
        exact ⟨Real.exp_le_exp.mpr (by linarith [(abs_le.mp hMul).1]),
          Real.exp_le_exp.mpr (abs_le.mp hMul).2⟩
      rw [integral_prod_symm _ hIntPairExp]
      have hInnerStep : ∀ tail : ∀ j : Fin m, Z j.succ,
          (∫ z, Real.exp (t * (fPair (z, tail) - ∫ u, gOuter u ∂μTail)) ∂(μs 0)) ≤
            Real.exp (((‖c 0‖₊ / 2) ^ 2 : ℝ) * t ^ 2 / 2) *
              Real.exp (t * (gOuter tail - ∫ u, gOuter u ∂μTail)) := by
        intro tail
        have hFac : (fun z => Real.exp (t * (fPair (z, tail) - ∫ u, gOuter u ∂μTail))) =
            fun z => Real.exp (t * (fPair (z, tail) - gOuter tail)) *
              Real.exp (t * (gOuter tail - ∫ u, gOuter u ∂μTail)) := by
          funext z
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hFac, integral_mul_const]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        simpa [mgf, mul_comm] using (hCondSub tail).mgf_le t
      have hOuterInt : Integrable
          (fun tail => Real.exp (((‖c 0‖₊ / 2) ^ 2 : ℝ) * t ^ 2 / 2) *
            Real.exp (t * (gOuter tail - ∫ u, gOuter u ∂μTail))) μTail :=
        (hIH.integrable_exp_mul t).const_mul _
      calc
        ∫ tail, (∫ z, Real.exp (t * (fPair (z, tail) - ∫ u, gOuter u ∂μTail)) ∂(μs 0)) ∂μTail
          ≤ ∫ tail, Real.exp (((‖c 0‖₊ / 2) ^ 2 : ℝ) * t ^ 2 / 2) *
              Real.exp (t * (gOuter tail - ∫ u, gOuter u ∂μTail)) ∂μTail :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ => (Real.exp_pos _).le)
              hOuterInt (ae_of_all _ hInnerStep)
        _ = Real.exp (((‖c 0‖₊ / 2) ^ 2 : ℝ) * t ^ 2 / 2) *
              mgf (fun tail => gOuter tail - ∫ u, gOuter u ∂μTail) μTail t := by
            rw [integral_const_mul, mgf]
        _ ≤ Real.exp (((‖c 0‖₊ / 2) ^ 2 : ℝ) * t ^ 2 / 2) *
              Real.exp (((∑ j : Fin m, (‖c j.succ‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (hIH.mgf_le t) (Real.exp_pos _).le
        _ = Real.exp (((∑ i : Fin (m + 1), (‖c i‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
            rw [← Real.exp_add, Fin.sum_univ_succ]
            congr 1
            push_cast
            ring

/-- **Heterogeneous McDiarmid Upper-Tail Inequality (`mcdiarmid_heterogeneous_tail_le`):**
Under `HasCoordBoundedDiff f c` on `Measure.pi μs` with `0 < ∑ i, c i ^ 2`, bounds the upper tail
by `ENNReal.ofReal (exp (-2 * ε^2 / ∑ i, c i ^ 2))`. -/
theorem mcdiarmid_heterogeneous_tail_le {m : ℕ} {Z : Fin m → Type*}
    [∀ i, MeasurableSpace (Z i)] (μs : ∀ i, Measure (Z i)) [∀ i, IsProbabilityMeasure (μs i)]
    (f : (∀ i, Z i) → ℝ) (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hSumPos : 0 < ∑ i : Fin m, c i ^ 2) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : Measurable f) (hb : ∃ B : ℝ, ∀ s, |f s| ≤ B) (hDiff : HasCoordBoundedDiff f c) :
    (Measure.pi μs) {s | ε ≤ f s - ∫ u, f u ∂(Measure.pi μs)} ≤
      ENNReal.ofReal (Real.exp (-2 * ε ^ 2 / ∑ i : Fin m, c i ^ 2)) := by
  have hSub := mcdiarmid_heterogeneous_mgf_le m Z μs f c hc hf hb hDiff
  have hReal := hSub.measure_ge_le hε
  have hNeTop : (Measure.pi μs) {s | ε ≤ f s - ∫ u, f u ∂(Measure.pi μs)} ≠ ⊤ :=
    measure_ne_top _ _
  have hLe : (Measure.pi μs) {s | ε ≤ f s - ∫ u, f u ∂(Measure.pi μs)} ≤
      ENNReal.ofReal (Real.exp (-ε ^ 2 / (2 * ((∑ i : Fin m, (‖c i‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)))) := by
    rw [← ENNReal.ofReal_toReal hNeTop, ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal hReal
  refine hLe.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have hSumEq : (2 * ((∑ i : Fin m, (‖c i‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) =
      (∑ i : Fin m, c i ^ 2) / 2 := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_of_nonneg (hc i)]
    ring
  rw [hSumEq]
  have hDiv : -ε ^ 2 / ((∑ i : Fin m, c i ^ 2) / 2) = -2 * ε ^ 2 / ∑ i : Fin m, c i ^ 2 := by
    field_simp [hSumPos.ne']
  exact hDiv.le

/-- **Heterogeneous McDiarmid Two-Sided Tail Inequality (`mcdiarmid_heterogeneous_two_sided_tail`):**
Bounds `(Measure.pi μs) {s | ε ≤ |f s - ∫ u, f u ∂(Measure.pi μs)|}` by
`2 * ENNReal.ofReal (exp (-2 * ε^2 / ∑ i, c i ^ 2))`. -/
theorem mcdiarmid_heterogeneous_two_sided_tail {m : ℕ} {Z : Fin m → Type*}
    [∀ i, MeasurableSpace (Z i)] (μs : ∀ i, Measure (Z i)) [∀ i, IsProbabilityMeasure (μs i)]
    (f : (∀ i, Z i) → ℝ) (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hSumPos : 0 < ∑ i : Fin m, c i ^ 2) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : Measurable f) (hb : ∃ B : ℝ, ∀ s, |f s| ≤ B) (hDiff : HasCoordBoundedDiff f c) :
    (Measure.pi μs) {s | ε ≤ |f s - ∫ u, f u ∂(Measure.pi μs)|} ≤
      2 * ENNReal.ofReal (Real.exp (-2 * ε ^ 2 / ∑ i : Fin m, c i ^ 2)) := by
  obtain ⟨B, hB⟩ := hb
  have hInt : Integrable f (Measure.pi μs) :=
    Integrable.of_mem_Icc (-B) B hf.aemeasurable (ae_of_all _ fun s => abs_le.mp (hB s))
  have hSubSet : {s | ε ≤ |f s - ∫ u, f u ∂(Measure.pi μs)|} ⊆
      {s | ε ≤ f s - ∫ u, f u ∂(Measure.pi μs)} ∪
        {s | ε ≤ (-f s) - ∫ u, (-f u) ∂(Measure.pi μs)} := by
    intro s hs
    change ε ≤ |f s - ∫ u, f u ∂(Measure.pi μs)| at hs
    rcases le_abs.mp hs with hPos | hNeg
    · exact Or.inl hPos
    · right
      have hNegEq : (-f s) - ∫ u, (-f u) ∂(Measure.pi μs) = -(f s - ∫ u, f u ∂(Measure.pi μs)) := by
        rw [integral_neg]
        ring
      change ε ≤ (-f s) - ∫ u, (-f u) ∂(Measure.pi μs)
      rw [hNegEq]
      exact hNeg
  have hUpper := mcdiarmid_heterogeneous_tail_le μs f c hc hSumPos hε hf ⟨B, hB⟩ hDiff
  have hNegDiff : HasCoordBoundedDiff (fun s => -f s) c := by
    intro s i z'
    have hD := hDiff s i z'
    have hEq : |-f s - -f (Function.update s i z')| = |f s - f (Function.update s i z')| := by
      rw [← abs_neg (-f s - -f (Function.update s i z'))]
      congr 1; ring
    exact hEq ▸ hD
  have hNegBound : ∃ B' : ℝ, ∀ s, |-f s| ≤ B' := ⟨B, fun s => by simpa [abs_neg] using hB s⟩
  have hLower := mcdiarmid_heterogeneous_tail_le μs (fun s => -f s) c hc hSumPos hε
    hf.neg hNegBound hNegDiff
  calc (Measure.pi μs) {s | ε ≤ |f s - ∫ u, f u ∂(Measure.pi μs)|}
      ≤ (Measure.pi μs) ({s | ε ≤ f s - ∫ u, f u ∂(Measure.pi μs)} ∪
          {s | ε ≤ (-f s) - ∫ u, (-f u) ∂(Measure.pi μs)}) := measure_mono hSubSet
    _ ≤ (Measure.pi μs) {s | ε ≤ f s - ∫ u, f u ∂(Measure.pi μs)} +
          (Measure.pi μs) {s | ε ≤ (-f s) - ∫ u, (-f u) ∂(Measure.pi μs)} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-2 * ε ^ 2 / ∑ i : Fin m, c i ^ 2)) +
          ENNReal.ofReal (Real.exp (-2 * ε ^ 2 / ∑ i : Fin m, c i ^ 2)) :=
        add_le_add hUpper hLower
    _ = 2 * ENNReal.ofReal (Real.exp (-2 * ε ^ 2 / ∑ i : Fin m, c i ^ 2)) := by ring

/-! ## Section 2: Gaussian Heat-Kernel Smoothing & Berry–Esseen Error Inequalities -/

/-- Centered real Gaussian `gaussianReal 0 v` has sub-Gaussian MGF with exact variance `v`. -/
theorem gaussianReal_hasSubgaussianMGF (v : ℝ≥0) :
    HasSubgaussianMGF id v (gaussianReal 0 v) where
  integrable_exp_mul t := integrable_exp_mul_gaussianReal t
  mgf_le t := by
    rw [mgf_id_gaussianReal]
    simp

/-- Upper tail bound for centered Gaussian `gaussianReal 0 v`:
`(gaussianReal 0 v) {z | δ ≤ z} ≤ ENNReal.ofReal (exp (-δ^2 / (2 * v)))` for `0 < v`, `0 ≤ δ`. -/
theorem gaussianReal_upper_tail_le (v : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) :
    (gaussianReal 0 v) {z | δ ≤ z} ≤ ENNReal.ofReal (Real.exp (-δ ^ 2 / (2 * (v : ℝ)))) := by
  have hSub := gaussianReal_hasSubgaussianMGF v
  have hReal := hSub.measure_ge_le hδ
  have hNeTop : (gaussianReal 0 v) {z | δ ≤ z} ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hNeTop, ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal (by simpa using hReal)

/-- Lower tail bound for centered Gaussian `gaussianReal 0 v` via reflection symmetry. -/
theorem gaussianReal_lower_tail_le (v : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) :
    (gaussianReal 0 v) {z | z ≤ -δ} ≤ ENNReal.ofReal (Real.exp (-δ ^ 2 / (2 * (v : ℝ)))) := by
  have hMap : (gaussianReal 0 v).map (fun x => -x) = gaussianReal 0 v := by
    simpa [neg_zero] using gaussianReal_map_neg (μ := 0) (v := v)
  have hPre : (fun x : ℝ => -x) ⁻¹' Set.Ici δ = {z | z ≤ -δ} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_setOf_eq]
    exact le_neg
  have hEq : (gaussianReal 0 v) {z | z ≤ -δ} = (gaussianReal 0 v) {z | δ ≤ z} := by
    conv_rhs =>
      change (gaussianReal 0 v) (Set.Ici δ)
      rw [← hMap, Measure.map_apply measurable_neg measurableSet_Ici, hPre]
  rw [hEq]
  exact gaussianReal_upper_tail_le v hδ

/-- First absolute moment of `gaussianReal 0 v` is bounded by `√v` via `0 ≤ ∫ (|z| - E[|Z|])^2`. -/
theorem gaussianReal_abs_moment_le_sqrt (v : ℝ≥0) :
    ∫ z : ℝ, |z| ∂(gaussianReal 0 v) ≤ Real.sqrt v := by
  have hMem2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have hInt1 : Integrable (fun z : ℝ => |z|) (gaussianReal 0 v) := (hMem2.integrable (by norm_num)).abs
  have hInt2 : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 v) := by
    simpa [Pi.pow_apply] using hMem2.integrable_sq
  have hSqLe : (∫ z : ℝ, |z| ∂(gaussianReal 0 v)) ^ 2 ≤ (v : ℝ) := by
    have hVar : ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
      have hv := variance_fun_id_gaussianReal (μ := 0) (v := v)
      rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
      simpa using hv
    let m : ℝ := ∫ z : ℝ, |z| ∂(gaussianReal 0 v)
    have hDiffSqNonneg : 0 ≤ ∫ z : ℝ, (|z| - m) ^ 2 ∂(gaussianReal 0 v) :=
      integral_nonneg fun _ => sq_nonneg _
    have hExpand : ∀ z : ℝ, (|z| - m) ^ 2 = z ^ 2 - 2 * m * |z| + m ^ 2 := fun z => by
      rw [sub_sq, sq_abs]; ring
    have hIntExp : ∫ z : ℝ, (|z| - m) ^ 2 ∂(gaussianReal 0 v) =
        (∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 v)) - 2 * m * m + m ^ 2 := by
      simp_rw [hExpand]
      have hSub : Integrable (fun z : ℝ => z ^ 2 - 2 * m * |z|) (gaussianReal 0 v) :=
        hInt2.sub (hInt1.const_mul (2 * m))
      change ∫ z : ℝ, ((fun z : ℝ => z ^ 2 - 2 * m * |z|) z + (fun _ : ℝ => m ^ 2) z)
          ∂(gaussianReal 0 v) =
        (∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 v)) - 2 * m * m + m ^ 2
      rw [integral_add hSub (integrable_const (m ^ 2))]
      have hSubEq : ∫ z : ℝ, (z ^ 2 - 2 * m * |z|) ∂(gaussianReal 0 v) =
          (∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 v)) - 2 * m * m := by
        change ∫ z : ℝ, ((fun z : ℝ => z ^ 2) z - (fun z : ℝ => 2 * m * |z|) z)
            ∂(gaussianReal 0 v) =
          (∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 v)) - 2 * m * m
        rw [integral_sub hInt2 (hInt1.const_mul (2 * m)), integral_const_mul]
      rw [hSubEq, integral_const]
      simp [m]
    rw [hIntExp, hVar] at hDiffSqNonneg
    change m ^ 2 ≤ (v : ℝ)
    linarith
  exact Real.le_sqrt_of_sq_le hSqLe

/-- Gaussian heat-kernel smoothing operator `(gaussianSmooth σ f) x = ∫ z, f (x + σ * z) dN(0,1)`. -/
noncomputable def gaussianSmooth (σ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z : ℝ, f (x + σ * z) ∂(gaussianReal 0 1)

/-- **Lipschitz Gaussian Smoothing Error (`gaussianSmooth_lipschitz_error_le`):**
For any `L`-Lipschitz observable `f` (`0 ≤ L`) and smoothing scale `σ`,
`|(gaussianSmooth σ f) x - f x| ≤ L * |σ|`. -/
theorem gaussianSmooth_lipschitz_error_le {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hfLip : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|) (hfMeas : Measurable f)
    (σ x : ℝ) :
    |gaussianSmooth σ f x - f x| ≤ L * |σ| := by
  have hMem1 : MemLp (id : ℝ → ℝ) 1 (gaussianReal 0 1) := memLp_id_gaussianReal 1
  have hIntZ : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) :=
    (memLp_one_iff_integrable.mp hMem1).abs
  have hMeasComp : Measurable (fun z : ℝ => f (x + σ * z)) :=
    hfMeas.comp (measurable_const.add (measurable_const.mul measurable_id))
  have hIntComp : Integrable (fun z : ℝ => f (x + σ * z)) (gaussianReal 0 1) := by
    refine Integrable.mono' ((integrable_const |f x|).add (hIntZ.const_mul (L * |σ|)))
      hMeasComp.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have hDiff := hfLip (x + σ * z) x
    have hSub : (x + σ * z) - x = σ * z := by ring
    rw [hSub, abs_mul] at hDiff
    have hTri : |f (x + σ * z)| ≤ |f x| + |f (x + σ * z) - f x| := by
      calc |f (x + σ * z)| = |f x + (f (x + σ * z) - f x)| := by ring_nf
        _ ≤ |f x| + |f (x + σ * z) - f x| := abs_add_le _ _
    simpa [Real.norm_eq_abs, mul_assoc] using hTri.trans (add_le_add_right hDiff |f x|)
  have hConst : f x = ∫ _ : ℝ, f x ∂(gaussianReal 0 1) := by simp [integral_const]
  rw [gaussianSmooth]
  conv_lhs => rw [← sub_zero |∫ z : ℝ, f (x + σ * z) ∂(gaussianReal 0 1) - f x|, sub_zero];
  rw [hConst, ← integral_sub hIntComp (integrable_const (f x))]
  refine abs_integral_le_integral_abs.trans ?_
  have hPoint : ∀ z : ℝ, |f (x + σ * z) - f x| ≤ (L * |σ|) * |z| := fun z => by
    have h := hfLip (x + σ * z) x
    have hSub : (x + σ * z) - x = σ * z := by ring
    rw [hSub, abs_mul] at h
    simpa [mul_assoc] using h
  calc ∫ z : ℝ, |f (x + σ * z) - f x| ∂(gaussianReal 0 1)
      ≤ ∫ z : ℝ, (L * |σ|) * |z| ∂(gaussianReal 0 1) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (hIntZ.const_mul (L * |σ|)) (ae_of_all _ hPoint)
    _ = (L * |σ|) * ∫ z : ℝ, |z| ∂(gaussianReal 0 1) := integral_const_mul _ _
    _ ≤ (L * |σ|) * Real.sqrt (1 : ℝ≥0) :=
        mul_le_mul_of_nonneg_left (gaussianReal_abs_moment_le_sqrt 1)
          (mul_nonneg hL (abs_nonneg σ))
    _ = L * |σ| := by simp

/-- **Quadratic $C^2$ Gaussian Heat-Kernel Smoothing Error (`gaussianSmooth_c2_error_le`):**
If `f` satisfies the quadratic Taylor bound `|f (x + h) - f x - slope * h| ≤ (M₂ / 2) * h^2`
for all `h : ℝ` (as holds whenever `‖f''‖_∞ ≤ M₂`), then the odd linear term cancels against
`∫ z dN(0,1) = 0` and `|gaussianSmooth σ f x - f x| ≤ (M₂ / 2) * σ^2`. -/
theorem gaussianSmooth_c2_error_le {M₂ : ℝ} {f : ℝ → ℝ}
    (hfMeas : Measurable f) (σ x slope : ℝ)
    (hTaylor : ∀ h : ℝ, |f (x + h) - f x - slope * h| ≤ (M₂ / 2) * h ^ 2) :
    |gaussianSmooth σ f x - f x| ≤ (M₂ / 2) * σ ^ 2 := by
  have hMem2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hIntZ : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hIntZ2 : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) := by
    simpa [Pi.pow_apply] using hMem2.integrable_sq
  have hMeasComp : Measurable (fun z : ℝ => f (x + σ * z)) :=
    hfMeas.comp (measurable_const.add (measurable_const.mul measurable_id))
  have hIntComp : Integrable (fun z : ℝ => f (x + σ * z)) (gaussianReal 0 1) := by
    refine Integrable.mono'
      (((integrable_const |f x|).add (hIntZ.abs.const_mul |slope * σ|)).add
        (hIntZ2.const_mul ((M₂ / 2) * σ ^ 2)))
      hMeasComp.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have ht := hTaylor (σ * z)
    have hTri : |f (x + σ * z)| ≤ |f x| + |slope * (σ * z)| + (M₂ / 2) * (σ * z) ^ 2 := by
      have hId : f (x + σ * z) = f x + slope * (σ * z) + (f (x + σ * z) - f x - slope * (σ * z)) := by
        ring
      calc |f (x + σ * z)|
          ≤ |f x + slope * (σ * z)| + |f (x + σ * z) - f x - slope * (σ * z)| := by
            conv_lhs => rw [hId]
            exact abs_add_le _ _
        _ ≤ |f x| + |slope * (σ * z)| + (M₂ / 2) * (σ * z) ^ 2 :=
            add_le_add (abs_add_le _ _) ht
    have hProd : |slope * (σ * z)| = |slope * σ| * |z| := by
      rw [← mul_assoc, abs_mul]
    have hSq : (M₂ / 2) * (σ * z) ^ 2 = ((M₂ / 2) * σ ^ 2) * z ^ 2 := by ring
    simpa [Real.norm_eq_abs, hProd, hSq] using hTri
  have hIntRem : Integrable (fun z : ℝ => f (x + σ * z) - f x - slope * (σ * z)) (gaussianReal 0 1) :=
    (hIntComp.sub (integrable_const (f x))).sub (hIntZ.const_mul (slope * σ) |>.congr
      (ae_of_all _ fun z => by ring))
  have hOddZero : ∫ z : ℝ, slope * (σ * z) ∂(gaussianReal 0 1) = 0 := by
    have hEq : (fun z : ℝ => slope * (σ * z)) = fun z => (slope * σ) * z := by
      funext z; ring
    rw [hEq, integral_const_mul, integral_id_gaussianReal, mul_zero]
  have hDiffEq : gaussianSmooth σ f x - f x =
      ∫ z : ℝ, (f (x + σ * z) - f x - slope * (σ * z)) ∂(gaussianReal 0 1) := by
    rw [gaussianSmooth]
    have h1 : Integrable (fun z : ℝ => f (x + σ * z) - f x) (gaussianReal 0 1) :=
      hIntComp.sub (integrable_const (f x))
    have h2 : Integrable (fun z : ℝ => slope * (σ * z)) (gaussianReal 0 1) :=
      (hIntZ.const_mul (slope * σ)).congr (ae_of_all _ fun z => by ring)
    rw [integral_sub h1 h2, hOddZero, sub_zero, integral_sub hIntComp (integrable_const (f x))]
    simp [integral_const]
  rw [hDiffEq]
  refine abs_integral_le_integral_abs.trans ?_
  have hVar : ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simpa using hv
  calc ∫ z : ℝ, |f (x + σ * z) - f x - slope * (σ * z)| ∂(gaussianReal 0 1)
      ≤ ∫ z : ℝ, ((M₂ / 2) * σ ^ 2) * z ^ 2 ∂(gaussianReal 0 1) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (hIntZ2.const_mul ((M₂ / 2) * σ ^ 2))
          (ae_of_all _ fun z => by simpa [mul_pow, mul_assoc] using hTaylor (σ * z))
    _ = ((M₂ / 2) * σ ^ 2) * ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1) := integral_const_mul _ _
    _ = (M₂ / 2) * σ ^ 2 := by rw [hVar, mul_one]

/-- **Gaussian CDF Lipschitz Bound (`gaussian_cdf_lipschitz`):**
For any real Gaussian `gaussianReal m v` with `v > 0`, its CDF is `(√(2πv))⁻¹`-Lipschitz. -/
theorem gaussian_cdf_lipschitz (m : ℝ) {v : ℝ≥0} (hv : 0 < v) (x y : ℝ) :
    |(gaussianReal m v).real (Set.Iic y) - (gaussianReal m v).real (Set.Iic x)| ≤
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * |y - x| := by
  have hvNe : v ≠ 0 := hv.ne'
  have hPdfLe : ∀ z : ℝ, gaussianPDFReal m v z ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
    intro z
    rw [gaussianPDFReal_def]
    have hSqrtPos : 0 < Real.sqrt (2 * Real.pi * (v : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)
    have hExpLe : Real.exp (-(z - m) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (mul_nonneg (by norm_num) (NNReal.coe_nonneg v))
    calc (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(z - m) ^ 2 / (2 * (v : ℝ)))
        ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hExpLe (inv_nonneg.mpr hSqrtPos.le)
      _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := mul_one _
  have hMonoBound : ∀ a b : ℝ, a ≤ b →
      (gaussianReal m v).real (Set.Iic b) - (gaussianReal m v).real (Set.Iic a) ≤
        (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (b - a) := by
    intro a b hab
    have hDiffSet : (gaussianReal m v).real (Set.Iic b) - (gaussianReal m v).real (Set.Iic a) =
        (gaussianReal m v).real (Set.Ioc a b) := by
      have hSub : Set.Iic a ⊆ Set.Iic b := Set.Iic_subset_Iic.mpr hab
      have hDiff : Set.Iic b \ Set.Iic a = Set.Ioc a b := by
        ext z; simp
      rw [← hDiff, measureReal_def, measureReal_def, measureReal_def,
        measure_diff hSub measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _),
        ENNReal.toReal_sub_of_le (measure_mono hSub) (measure_ne_top _ _)]
    rw [hDiffSet, measureReal_def, gaussianReal_apply_eq_integral m hvNe (Set.Ioc a b)]
    have hIntPos : 0 ≤ ∫ z in Set.Ioc a b, gaussianPDFReal m v z :=
      setIntegral_nonneg measurableSet_Ioc fun z _ => gaussianPDFReal_nonneg m v z
    rw [ENNReal.toReal_ofReal hIntPos]
    have hIntPdf : IntegrableOn (gaussianPDFReal m v) (Set.Ioc a b) volume :=
      (integrable_gaussianPDFReal m v).integrableOn
    calc ∫ z in Set.Ioc a b, gaussianPDFReal m v z
        ≤ ∫ _ in Set.Ioc a b, (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
          refine setIntegral_mono_on hIntPdf (integrableOn_const (by simp [Real.volume_Ioc]))
            measurableSet_Ioc fun z _ => hPdfLe z
      _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (b - a) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab, mul_comm]
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono (Set.Iic_subset_Iic.mpr hxy))),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hMonoBound x y hxy
  · rw [abs_sub_comm, abs_sub_comm y x,
      abs_of_nonneg (sub_nonneg.mpr (measureReal_mono (Set.Iic_subset_Iic.mpr hyx))),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hMonoBound y x hyx

/-- **Quantitative Berry–Esseen Gaussian-Smoothing CDF Inequality (`berryEsseen_gaussian_smoothing_le`):**
For ANY probability measure `μ` on `ℝ`, ANY Lipschitz-CDF target probability measure `ν`
(`|ν.real (Iic y) - ν.real (Iic x)| ≤ L * |y - x|`), and any Gaussian smoothing scale `σ > 0`,
`δ > 0`, if the smoothed CDFs `(μ.conv γ_σ).real (Iic y)` and `(ν.conv γ_σ).real (Iic y)` differ
by at most `Δ`, then `|μ.real (Iic x) - ν.real (Iic x)| ≤ Δ + L * (δ + σ) + exp (-δ^2 / (2 * σ^2))`. -/
theorem berryEsseen_gaussian_smoothing_le (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L σ δ Δ : ℝ} (hL : 0 ≤ L) (hσ : 0 < σ) (hδ : 0 < δ)
    (hNuLip : ∀ x y : ℝ, |ν.real (Set.Iic y) - ν.real (Set.Iic x)| ≤ L * |y - x|)
    (hSmoothDiff : ∀ y : ℝ,
      |(μ.conv (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)).real (Set.Iic y) -
       (ν.conv (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)).real (Set.Iic y)| ≤ Δ)
    (x : ℝ) :
    |μ.real (Set.Iic x) - ν.real (Set.Iic x)| ≤
      Δ + L * (δ + σ) + Real.exp (-δ ^ 2 / (2 * σ ^ 2)) := by
  let vσ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let γ : Measure ℝ := gaussianReal 0 vσ
  have hvσPos : 0 < vσ := by
    change 0 < σ ^ 2
    positivity
  have hTailPos : γ.real {z | δ < z} ≤ Real.exp (-δ ^ 2 / (2 * σ ^ 2)) := by
    have hSub : {z : ℝ | δ < z} ⊆ {z : ℝ | δ ≤ z} := fun _ (hz : δ < _) => le_of_lt hz
    have hM := (measure_mono hSub).trans (gaussianReal_upper_tail_le vσ hδ.le)
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hM).trans_eq
      (ENNReal.toReal_ofReal (Real.exp_pos _).le)
  have hTailNeg : γ.real {z | z < -δ} ≤ Real.exp (-δ ^ 2 / (2 * σ ^ 2)) := by
    have hSub : {z : ℝ | z < -δ} ⊆ {z : ℝ | z ≤ -δ} := fun _ (hz : _ < -δ) => le_of_lt hz
    have hM := (measure_mono hSub).trans (gaussianReal_lower_tail_le vσ hδ.le)
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hM).trans_eq
      (ENNReal.toReal_ofReal (Real.exp_pos _).le)
  have hConvFubini : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (y : ℝ),
      (ρ.conv γ).real (Set.Iic y) = ∫ p : ℝ × ℝ, Set.indicator (Set.Iic y) (fun _ => (1 : ℝ)) (p.1 + p.2) ∂(ρ.prod γ) := by
    intro ρ _ y
    rw [measureReal_def, Measure.conv, Measure.map_apply measurable_add measurableSet_Iic,
      ← measureReal_def, ← integral_indicator_one (measurableSet_Iic.preimage measurable_add)]
    rfl
  have hConvMonotoneUpper : μ.real (Set.Iic x) * (1 - γ.real {z | δ < z}) ≤
      (μ.conv γ).real (Set.Iic (x + δ)) := by
    have hInd : ∀ p : ℝ × ℝ,
        (Set.Iic x).indicator (fun _ => (1 : ℝ)) p.1 *
          (Set.Iic δ).indicator (fun _ => (1 : ℝ)) p.2 ≤
        (Set.Iic (x + δ)).indicator (fun _ => (1 : ℝ)) (p.1 + p.2) := by
      intro ⟨y, z⟩
      by_cases hy : y ≤ x <;> by_cases hz : z ≤ δ <;>
        simp only [Set.indicator_apply, Set.mem_Iic, hy, hz, ↓reduceIte, mul_one, mul_zero]
      · split_ifs with hsum
        · exact le_rfl
        · exact False.elim (hsum (add_le_add hy hz))
      all_goals
        by_cases hsum : y + z ≤ x + δ
        · simp [hsum]
        · simp [hsum]
    have hIntProd1 : Integrable (fun p : ℝ × ℝ =>
        (Set.Iic x).indicator (fun _ => (1 : ℝ)) p.1 *
          (Set.Iic δ).indicator (fun _ => (1 : ℝ)) p.2) (μ.prod γ) := by
      refine Integrable.of_mem_Icc 0 1 ?_ (ae_of_all _ fun ⟨y, z⟩ => ?_)
      · exact ((measurable_const.indicator measurableSet_Iic).comp measurable_fst).mul
          ((measurable_const.indicator measurableSet_Iic).comp measurable_snd) |>.aemeasurable
      · by_cases hy : y ≤ x <;> by_cases hz : z ≤ δ <;> simp [Set.indicator, hy, hz]
    have hIntProd2 : Integrable (fun p : ℝ × ℝ =>
        (Set.Iic (x + δ)).indicator (fun _ => (1 : ℝ)) (p.1 + p.2)) (μ.prod γ) := by
      refine Integrable.of_mem_Icc 0 1 ?_ (ae_of_all _ fun ⟨y, z⟩ => ?_)
      · exact ((measurable_const.indicator measurableSet_Iic).comp measurable_add).aemeasurable
      · by_cases h : y + z ≤ x + δ <;> simp [Set.indicator, h]
    have hProdSplit : ∫ p : ℝ × ℝ, (Set.Iic x).indicator (fun _ => (1 : ℝ)) p.1 *
          (Set.Iic δ).indicator (fun _ => (1 : ℝ)) p.2 ∂(μ.prod γ) =
        μ.real (Set.Iic x) * γ.real (Set.Iic δ) := by
      rw [integral_prod _ hIntProd1]
      have hIn : ∀ y : ℝ,
          ∫ z : ℝ, (Set.Iic x).indicator (fun _ => (1 : ℝ)) y *
              (Set.Iic δ).indicator (fun _ => (1 : ℝ)) z ∂γ =
            (Set.Iic x).indicator (fun _ => (1 : ℝ)) y * γ.real (Set.Iic δ) := fun y => by
        rw [integral_const_mul, show (fun _ : ℝ => (1 : ℝ)) = (1 : ℝ → ℝ) from rfl,
          integral_indicator_one measurableSet_Iic]
      simp_rw [hIn, integral_mul_const]
      rw [show (fun _ : ℝ => (1 : ℝ)) = (1 : ℝ → ℝ) from rfl,
        integral_indicator_one measurableSet_Iic]
    have hCompl : γ.real (Set.Iic δ) = 1 - γ.real {z | δ < z} := by
      have hU : (Set.Iic δ)ᶜ = {z : ℝ | δ < z} := by ext z; simp
      rw [← hU, measureReal_compl measurableSet_Iic]
      simp
    rw [← hCompl, ← hProdSplit, hConvFubini μ (x + δ)]
    exact integral_mono hIntProd1 hIntProd2 hInd
  have hConvMonotoneLower : (μ.conv γ).real (Set.Iic (x - δ)) ≤
      μ.real (Set.Iic x) + γ.real {z | z < -δ} := by
    have hInd : ∀ p : ℝ × ℝ,
        (Set.Iic (x - δ)).indicator (fun _ => (1 : ℝ)) (p.1 + p.2) ≤
        (Set.Iic x).indicator (fun _ => (1 : ℝ)) p.1 +
          {z : ℝ | z < -δ}.indicator (fun _ => (1 : ℝ)) p.2 := by
      intro ⟨y, z⟩
      by_cases hy : y ≤ x <;> by_cases hz : z < -δ <;>
        by_cases hsum : y + z ≤ x - δ
      · simp [Set.indicator, hy, hz, hsum]
      · simp [Set.indicator, hy, hz, hsum]
      all_goals
        simp [Set.indicator, hy, hz, hsum]
        try linarith
    have hIntProd1 : Integrable (fun p : ℝ × ℝ =>
        (Set.Iic (x - δ)).indicator (fun _ => (1 : ℝ)) (p.1 + p.2)) (μ.prod γ) := by
      refine Integrable.of_mem_Icc 0 1
        ((measurable_const.indicator measurableSet_Iic).comp measurable_add).aemeasurable
        (ae_of_all _ fun ⟨y, z⟩ => by by_cases h : y + z ≤ x - δ <;> simp [Set.indicator, h])
    have hIntA : Integrable (fun p : ℝ × ℝ =>
        (Set.Iic x).indicator (fun _ => (1 : ℝ)) p.1) (μ.prod γ) :=
      Integrable.of_mem_Icc 0 1
        ((measurable_const.indicator measurableSet_Iic).comp measurable_fst).aemeasurable
        (ae_of_all _ fun ⟨y, _⟩ => by by_cases h : y ≤ x <;> simp [Set.indicator, h])
    have hIntB : Integrable (fun p : ℝ × ℝ =>
        ({z : ℝ | z < -δ}).indicator (fun _ => (1 : ℝ)) p.2) (μ.prod γ) :=
      Integrable.of_mem_Icc 0 1
        ((measurable_const.indicator measurableSet_Iio).comp measurable_snd).aemeasurable
        (ae_of_all _ fun ⟨_, z⟩ => by by_cases h : z < -δ <;> simp [Set.indicator, h])
    have hSplitSum : ∫ p : ℝ × ℝ,
          ((Set.Iic x).indicator (fun _ => (1 : ℝ)) p.1 +
           {z : ℝ | z < -δ}.indicator (fun _ => (1 : ℝ)) p.2) ∂(μ.prod γ) =
        μ.real (Set.Iic x) + γ.real {z | z < -δ} := by
      rw [integral_add hIntA hIntB, integral_prod _ hIntA, integral_prod _ hIntB]
      have hA : ∫ y : ℝ, ∫ _ : ℝ, (Set.Iic x).indicator (fun _ => (1 : ℝ)) y ∂γ ∂μ =
          μ.real (Set.Iic x) := by
        have hInA : ∀ y : ℝ, ∫ _ : ℝ, (Set.Iic x).indicator (fun _ => (1 : ℝ)) y ∂γ =
            (Set.Iic x).indicator (fun _ => (1 : ℝ)) y := fun y => by
          rw [integral_const, probReal_univ, one_smul]
        simp_rw [hInA]
        exact integral_indicator_one measurableSet_Iic
      have hB : ∫ _ : ℝ, ∫ z : ℝ, ({z : ℝ | z < -δ}).indicator (fun _ => (1 : ℝ)) z ∂γ ∂μ =
          γ.real {z | z < -δ} := by
        have hIn : ∫ z : ℝ, ({z : ℝ | z < -δ}).indicator (fun _ => (1 : ℝ)) z ∂γ =
            γ.real {z | z < -δ} := integral_indicator_one measurableSet_Iio
        simp_rw [hIn]
        rw [integral_const, probReal_univ, one_smul]
      rw [hA, hB]
    rw [hConvFubini μ (x - δ), ← hSplitSum]
    exact integral_mono hIntProd1 (hIntA.add hIntB) hInd
  have hNuSmooth : ∀ shift : ℝ,
      |(ν.conv γ).real (Set.Iic (x + shift)) - ν.real (Set.Iic x)| ≤ L * (|shift| + σ) := by
    intro shift
    have hIntN : Integrable (fun z : ℝ => ν.real (Set.Iic (x + shift - z)) - ν.real (Set.Iic x)) γ := by
      refine Integrable.of_mem_Icc (-1) 1 ?_ (ae_of_all _ fun z => ?_)
      · have hMeasCdf : Measurable (fun u : ℝ => ν.real (Set.Iic u)) :=
          Monotone.measurable fun _ _ hab => measureReal_mono (Set.Iic_subset_Iic.mpr hab)
        exact ((hMeasCdf.comp (measurable_const.sub measurable_id)).sub_const _).aemeasurable
      · have h1 : 0 ≤ ν.real (Set.Iic (x + shift - z)) := measureReal_nonneg
        have h2 : ν.real (Set.Iic (x + shift - z)) ≤ 1 := measureReal_le_one
        have h3 : 0 ≤ ν.real (Set.Iic x) := measureReal_nonneg
        have h4 : ν.real (Set.Iic x) ≤ 1 := measureReal_le_one
        exact ⟨by linarith, by linarith⟩
    have hConvFormula : (ν.conv γ).real (Set.Iic (x + shift)) =
        ∫ z : ℝ, ν.real (Set.Iic (x + shift - z)) ∂γ := by
      rw [hConvFubini ν (x + shift)]
      have hIntInd : Integrable (fun p : ℝ × ℝ =>
          (Set.Iic (x + shift)).indicator (fun _ => (1 : ℝ)) (p.1 + p.2)) (ν.prod γ) :=
        Integrable.of_mem_Icc 0 1
          ((measurable_const.indicator measurableSet_Iic).comp measurable_add).aemeasurable
          (ae_of_all _ fun ⟨y, z⟩ => by by_cases h : y + z ≤ x + shift <;> simp [Set.indicator, h])
      rw [integral_prod_symm _ hIntInd]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      have hEqInd : (fun y : ℝ => (Set.Iic (x + shift)).indicator (fun _ => (1 : ℝ)) (y + z)) =
          fun y : ℝ => (Set.Iic (x + shift - z)).indicator (fun _ => (1 : ℝ)) y := by
        funext y
        simp only [Set.indicator_apply, Set.mem_Iic, le_sub_iff_add_le]
      rw [hEqInd, show (fun _ : ℝ => (1 : ℝ)) = (1 : ℝ → ℝ) from rfl,
        integral_indicator_one measurableSet_Iic]
    have hInt1 : Integrable (fun z : ℝ => ν.real (Set.Iic (x + shift - z))) γ := by
      refine (hIntN.add (integrable_const (ν.real (Set.Iic x)))).congr (ae_of_all _ fun z => ?_)
      change (ν.real (Set.Iic (x + shift - z)) - ν.real (Set.Iic x)) + ν.real (Set.Iic x) =
        ν.real (Set.Iic (x + shift - z))
      ring
    rw [hConvFormula]
    have hSubInt : ∫ z : ℝ, ν.real (Set.Iic (x + shift - z)) ∂γ - ν.real (Set.Iic x) =
        ∫ z : ℝ, (ν.real (Set.Iic (x + shift - z)) - ν.real (Set.Iic x)) ∂γ := by
      rw [integral_sub hInt1 (integrable_const _)]
      simp [integral_const]
    rw [hSubInt]
    refine abs_integral_le_integral_abs.trans ?_
    have hAbsZ : Integrable (fun z : ℝ => |z|) γ :=
      (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)).abs
    have hPoint : ∀ z : ℝ, |ν.real (Set.Iic (x + shift - z)) - ν.real (Set.Iic x)| ≤
        L * |shift| + L * |z| := fun z => by
      have hLip := hNuLip x (x + shift - z)
      have hSub : x + shift - z - x = shift - z := by ring
      rw [hSub] at hLip
      calc |ν.real (Set.Iic (x + shift - z)) - ν.real (Set.Iic x)|
          ≤ L * |shift - z| := hLip
        _ ≤ L * (|shift| + |z|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hL
        _ = L * |shift| + L * |z| := by ring
    calc ∫ z : ℝ, |ν.real (Set.Iic (x + shift - z)) - ν.real (Set.Iic x)| ∂γ
        ≤ ∫ z : ℝ, (L * |shift| + L * |z|) ∂γ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            ((integrable_const _).add (hAbsZ.const_mul L)) (ae_of_all _ hPoint)
      _ = L * |shift| + L * ∫ z : ℝ, |z| ∂γ := by
          rw [integral_add (integrable_const _) (hAbsZ.const_mul L), integral_const,
            integral_const_mul]
          simp
      _ ≤ L * |shift| + L * Real.sqrt (vσ : ℝ) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (gaussianReal_abs_moment_le_sqrt vσ) hL)
      _ = L * (|shift| + σ) := by
          have hSq : Real.sqrt (vσ : ℝ) = σ := by
            change Real.sqrt (σ ^ 2) = σ
            exact Real.sqrt_sq hσ.le
          rw [hSq]
          ring
  have hUpperDiff : μ.real (Set.Iic x) - ν.real (Set.Iic x) ≤
      Δ + L * (δ + σ) + Real.exp (-δ ^ 2 / (2 * σ ^ 2)) := by
    have hMuLe1 : μ.real (Set.Iic x) ≤ 1 := measureReal_le_one
    have hMuNonneg : 0 ≤ μ.real (Set.Iic x) := measureReal_nonneg
    have hTailNonneg : 0 ≤ γ.real {z | δ < z} := measureReal_nonneg
    have hStep1 : μ.real (Set.Iic x) ≤
        μ.real (Set.Iic x) * (1 - γ.real {z | δ < z}) + γ.real {z | δ < z} := by
      nlinarith
    have hS1 := hSmoothDiff (x + δ)
    have hS2 := hNuSmooth δ
    rw [abs_of_nonneg hδ.le] at hS2
    linarith [(abs_le.mp hS1).2, (abs_le.mp hS2).2]
  have hLowerDiff : ν.real (Set.Iic x) - μ.real (Set.Iic x) ≤
      Δ + L * (δ + σ) + Real.exp (-δ ^ 2 / (2 * σ ^ 2)) := by
    have hS1 := hSmoothDiff (x - δ)
    have hS2 := hNuSmooth (-δ)
    rw [abs_neg, abs_of_nonneg hδ.le] at hS2
    have hSubEq : x + (-δ) = x - δ := by ring
    rw [hSubEq] at hS2
    linarith [(abs_le.mp hS1).1, (abs_le.mp hS2).1]
  exact abs_le.mpr ⟨by linarith, hUpperDiff⟩

/-- **Lindeberg Third-Moment Gaussian-Smoothing Telescoping Bound (`lindeberg_gaussian_smooth_error_le`):**
Given `n` independent pairs `(X_i, Z_i)` with matching means and variances (`E[X_i] = E[Z_i]` and
`E[X_i^2] = E[Z_i^2]`) and a smooth observable `f : ℝ → ℝ` with uniform cubic Taylor bound
`|f(w + h) - f(w) - f'(w)h - f''(w)h^2/2| ≤ (M₃ / 6) |h|^3`, the expectation discrepancy
`|∫ f(∑ X_i) - ∫ f(∑ Z_i)|` is bounded by `(M₃ / 6) * ∑ i, (∫ |X_i|^3 + ∫ |Z_i|^3)`. -/
theorem lindeberg_gaussian_smooth_error_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (n : ℕ) (X Z : Fin n → Ω → ℝ)
    (hIndepXZ : ∀ k : Fin n,
      IndepFun (fun ω => (∑ i ∈ Finset.univ.filter (· < k), X i ω) +
          (∑ i ∈ Finset.univ.filter (k < ·), Z i ω)) (X k) μ ∧
      IndepFun (fun ω => (∑ i ∈ Finset.univ.filter (· < k), X i ω) +
          (∑ i ∈ Finset.univ.filter (k < ·), Z i ω)) (Z k) μ)
    (hMean : ∀ k : Fin n, μ[X k] = μ[Z k])
    (hSec : ∀ k : Fin n, μ[fun ω => (X k ω) ^ 2] = μ[fun ω => (Z k ω) ^ 2])
    (hXMeas : ∀ k : Fin n, Measurable (X k)) (hZMeas : ∀ k : Fin n, Measurable (Z k))
    (hXMem3 : ∀ k : Fin n, MemLp (X k) 3 μ)
    (hZMem3 : ∀ k : Fin n, MemLp (Z k) 3 μ)
    {M₃ : ℝ} (f f' f'' : ℝ → ℝ)
    (hfMeas : Measurable f) (hf'Meas : Measurable f') (hf''Meas : Measurable f'')
    (hfBound : ∃ B : ℝ, ∀ y, |f y| ≤ B)
    (hf'Bound : ∃ B₁ : ℝ, ∀ y, |f' y| ≤ B₁)
    (hf''Bound : ∃ B₂ : ℝ, ∀ y, |f'' y| ≤ B₂)
    (hTaylor3 : ∀ w h : ℝ, |f (w + h) - f w - f' w * h - (f'' w / 2) * h ^ 2| ≤ (M₃ / 6) * |h| ^ 3) :
    |∫ ω, f (∑ i : Fin n, X i ω) ∂μ - ∫ ω, f (∑ i : Fin n, Z i ω) ∂μ| ≤
      (M₃ / 6) * ∑ k : Fin n, (∫ ω, |X k ω| ^ 3 ∂μ + ∫ ω, |Z k ω| ^ 3 ∂μ) := by
  let S : Fin (n + 1) → Ω → ℝ := fun r ω =>
    (∑ i : Fin n, if (i : ℕ) < (r : ℕ) then X i ω else 0) +
    (∑ i : Fin n, if (r : ℕ) ≤ (i : ℕ) then Z i ω else 0)
  have hS0 : S 0 = fun ω => ∑ i : Fin n, Z i ω := by
    funext ω; simp [S]
  have hSn : S ⟨n, Nat.lt_succ_self n⟩ = fun ω => ∑ i : Fin n, X i ω := by
    funext ω
    have hL : (∑ i : Fin n, if (i : ℕ) < n then X i ω else 0) = ∑ i : Fin n, X i ω :=
      Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    have hR : (∑ i : Fin n, if n ≤ (i : ℕ) then Z i ω else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [not_le.mpr i.isLt]
    change (∑ i : Fin n, if (i : ℕ) < n then X i ω else 0) +
      (∑ i : Fin n, if n ≤ (i : ℕ) then Z i ω else 0) = ∑ i : Fin n, X i ω
    rw [hL, hR, add_zero]
  have hMeasS : ∀ r : Fin (n + 1), Measurable (S r) := fun r => by
    refine Measurable.add ?_ ?_
    · exact Finset.measurable_sum _ fun i _ => by
        by_cases h : (i : ℕ) < (r : ℕ)
        · simp [h, hXMeas i]
        · simp [h]
    · exact Finset.measurable_sum _ fun i _ => by
        by_cases h : (r : ℕ) ≤ (i : ℕ)
        · simp [h, hZMeas i]
        · simp [h]
  obtain ⟨B, hB⟩ := hfBound
  obtain ⟨B₁, hB₁⟩ := hf'Bound
  obtain ⟨B₂, hB₂⟩ := hf''Bound
  have hIntS : ∀ r : Fin (n + 1), Integrable (fun ω => f (S r ω)) μ := fun r =>
    Integrable.of_mem_Icc (-B) B (hfMeas.comp (hMeasS r)).aemeasurable
      (ae_of_all _ fun ω => abs_le.mp (hB (S r ω)))
  have hTeleFn : ∀ (m : ℕ) (a : Fin (m + 1) → ℝ),
      a (Fin.last m) - a 0 = ∑ k : Fin m, (a k.succ - a k.castSucc) := by
    intro m a
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have ih' := ih (fun r => a r.castSucc)
      have hLast : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
      have h0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := Fin.castSucc_zero
      change a (Fin.last (m + 1)) - a 0 =
        (∑ k : Fin m, (a k.castSucc.succ - a k.castSucc.castSucc)) +
          (a (Fin.last m).succ - a (Fin.last m).castSucc)
      have hStep : ∀ k : Fin m, k.castSucc.succ = k.succ.castSucc := fun k => (Fin.succ_castSucc k).symm
      simp_rw [hStep]
      rw [← ih', h0, hLast]
      ring
  have hTele : ∫ ω, f (∑ i : Fin n, X i ω) ∂μ - ∫ ω, f (∑ i : Fin n, Z i ω) ∂μ =
      ∑ k : Fin n, (∫ ω, f (S k.succ ω) ∂μ - ∫ ω, f (S k.castSucc ω) ∂μ) := by
    have hSum := hTeleFn n (fun r : Fin (n + 1) => ∫ ω, f (S r ω) ∂μ)
    have hLastEq : S (Fin.last n) = S ⟨n, Nat.lt_succ_self n⟩ := rfl
    rw [hLastEq, hSn, hS0] at hSum
    exact hSum
  rw [hTele]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  let W : Ω → ℝ := fun ω =>
    (∑ i ∈ Finset.univ.filter (· < k), X i ω) + (∑ i ∈ Finset.univ.filter (k < ·), Z i ω)
  have hWMeas : Measurable W := by
    refine Measurable.add ?_ ?_
    · exact Finset.measurable_sum _ fun i _ => hXMeas i
    · exact Finset.measurable_sum _ fun i _ => hZMeas i
  have hSuccEq : ∀ ω, S k.succ ω = W ω + X k ω := by
    intro ω
    have hL : (∑ i : Fin n, if (i : ℕ) < (k : ℕ) + 1 then X i ω else 0) =
        (∑ i ∈ Finset.univ.filter (· < k), X i ω) + X k ω := by
      rw [← Finset.sum_filter]
      have hFilt : Finset.univ.filter (fun i : Fin n => (i : ℕ) < (k : ℕ) + 1) =
          insert k (Finset.univ.filter (· < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hLt | hEq
          · exact Or.inr hLt
          · exact Or.inl (Fin.ext hEq)
        · rintro (rfl | hi)
          · exact Nat.lt_succ_self _
          · exact Nat.lt_trans hi (Nat.lt_succ_self _)
      rw [hFilt, Finset.sum_insert (by simp)]
      ring
    have hR : (∑ i : Fin n, if (k : ℕ) + 1 ≤ (i : ℕ) then Z i ω else 0) =
        ∑ i ∈ Finset.univ.filter (k < ·), Z i ω := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.succ_le_iff]; exact Fin.lt_def.symm) fun _ _ => rfl
    change (∑ i : Fin n, if (i : ℕ) < (k : ℕ) + 1 then X i ω else 0) +
      (∑ i : Fin n, if (k : ℕ) + 1 ≤ (i : ℕ) then Z i ω else 0) = W ω + X k ω
    rw [hL, hR]
    dsimp [W]
    ring
  have hCastEq : ∀ ω, S k.castSucc ω = W ω + Z k ω := by
    intro ω
    have hL : (∑ i : Fin n, if (i : ℕ) < (k : ℕ) then X i ω else 0) =
        ∑ i ∈ Finset.univ.filter (· < k), X i ω := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Fin.lt_def.symm) fun _ _ => rfl
    have hR : (∑ i : Fin n, if (k : ℕ) ≤ (i : ℕ) then Z i ω else 0) =
        Z k ω + ∑ i ∈ Finset.univ.filter (k < ·), Z i ω := by
      rw [← Finset.sum_filter]
      have hFilt : Finset.univ.filter (fun i : Fin n => (k : ℕ) ≤ (i : ℕ)) =
          insert k (Finset.univ.filter (k < ·)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi
          rcases eq_or_lt_of_le hi with hEq | hLt
          · exact Or.inl (Fin.ext hEq.symm)
          · exact Or.inr hLt
        · rintro (rfl | hi)
          · exact le_rfl
          · exact le_of_lt hi
      rw [hFilt, Finset.sum_insert (by simp)]
    change (∑ i : Fin n, if (i : ℕ) < (k : ℕ) then X i ω else 0) +
      (∑ i : Fin n, if (k : ℕ) ≤ (i : ℕ) then Z i ω else 0) = W ω + Z k ω
    rw [hL, hR]
    dsimp [W]
    ring
  have hX1 : Integrable (X k) μ := (hXMem3 k).integrable (by norm_num)
  have hZ1 : Integrable (Z k) μ := (hZMem3 k).integrable (by norm_num)
  have hX2 : Integrable (fun ω => (X k ω) ^ 2) μ := by
    simpa [Pi.pow_apply] using ((hXMem3 k).mono_exponent (by norm_num)).integrable_sq
  have hZ2 : Integrable (fun ω => (Z k ω) ^ 2) μ := by
    simpa [Pi.pow_apply] using ((hZMem3 k).mono_exponent (by norm_num)).integrable_sq
  have hX3 : Integrable (fun ω => |X k ω| ^ 3) μ := by
    simpa using (hXMem3 k).integrable_norm_pow (by norm_num)
  have hZ3 : Integrable (fun ω => |Z k ω| ^ 3) μ := by
    simpa using (hZMem3 k).integrable_norm_pow (by norm_num)
  let Q : (Ω → ℝ) → ℝ := fun U =>
    ∫ ω, f (W ω) ∂μ + (∫ ω, f' (W ω) ∂μ) * μ[U] +
      (∫ ω, f'' (W ω) / 2 ∂μ) * μ[fun ω => U ω ^ 2]
  have hQEq : Q (X k) = Q (Z k) := by
    simp only [Q, hMean k, hSec k]
  have hStepBound : ∀ (U : Ω → ℝ), IndepFun W U μ →
      Integrable U μ → Integrable (fun ω => U ω ^ 2) μ → Integrable (fun ω => |U ω| ^ 3) μ →
      Integrable (fun ω => f (W ω + U ω)) μ →
      |∫ ω, f (W ω + U ω) ∂μ - Q U| ≤ (M₃ / 6) * ∫ ω, |U ω| ^ 3 ∂μ := by
    intro U hIndepU hU1 hU2 hU3 hFU
    have hfW : Integrable (fun ω => f (W ω)) μ :=
      Integrable.of_mem_Icc (-B) B (hfMeas.comp hWMeas).aemeasurable
        (ae_of_all _ fun ω => abs_le.mp (hB (W ω)))
    have hf'W : Integrable (fun ω => f' (W ω)) μ :=
      Integrable.of_mem_Icc (-B₁) B₁ (hf'Meas.comp hWMeas).aemeasurable
        (ae_of_all _ fun ω => abs_le.mp (hB₁ (W ω)))
    have hf''W : Integrable (fun ω => f'' (W ω) / 2) μ :=
      Integrable.of_mem_Icc (-B₂ / 2) (B₂ / 2) ((hf''Meas.comp hWMeas).div_const 2).aemeasurable
        (ae_of_all _ fun ω => by
          have h := abs_le.mp (hB₂ (W ω))
          exact ⟨by linarith, by linarith⟩)
    have hProd1 : Integrable (fun ω => f' (W ω) * U ω) μ := by
      have hInd : IndepFun (fun ω => f' (W ω)) U μ :=
        hIndepU.comp hf'Meas measurable_id
      exact hInd.integrable_mul hf'W hU1
    have hProd2 : Integrable (fun ω => (f'' (W ω) / 2) * U ω ^ 2) μ := by
      have hInd : IndepFun (fun ω => f'' (W ω) / 2) (fun ω => U ω ^ 2) μ :=
        hIndepU.comp (hf''Meas.div_const 2) (measurable_id.pow_const 2)
      exact hInd.integrable_mul hf''W hU2
    have hIntProd1 : ∫ ω, f' (W ω) * U ω ∂μ = (∫ ω, f' (W ω) ∂μ) * μ[U] :=
      (hIndepU.comp hf'Meas measurable_id).integral_mul_eq_mul_integral
        hf'W.aestronglyMeasurable hU1.aestronglyMeasurable
    have hIntProd2 : ∫ ω, (f'' (W ω) / 2) * U ω ^ 2 ∂μ =
        (∫ ω, f'' (W ω) / 2 ∂μ) * μ[fun ω => U ω ^ 2] :=
      (hIndepU.comp (hf''Meas.div_const 2) (measurable_id.pow_const 2)).integral_mul_eq_mul_integral
        hf''W.aestronglyMeasurable hU2.aestronglyMeasurable
    have hDiffInt : ∫ ω, f (W ω + U ω) ∂μ - Q U =
        ∫ ω, (f (W ω + U ω) - f (W ω) - f' (W ω) * U ω - (f'' (W ω) / 2) * U ω ^ 2) ∂μ := by
      have hAdd1 : ∫ ω, (f (W ω) + f' (W ω) * U ω) ∂μ =
          (∫ ω, f (W ω) ∂μ) + (∫ ω, f' (W ω) * U ω ∂μ) :=
        integral_add (f := fun ω => f (W ω)) (g := fun ω => f' (W ω) * U ω) hfW hProd1
      have hAdd2 : ∫ ω, (f (W ω) + f' (W ω) * U ω + (f'' (W ω) / 2) * U ω ^ 2) ∂μ =
          (∫ ω, (f (W ω) + f' (W ω) * U ω) ∂μ) + (∫ ω, (f'' (W ω) / 2) * U ω ^ 2 ∂μ) :=
        integral_add (f := fun ω => f (W ω) + f' (W ω) * U ω)
          (g := fun ω => (f'' (W ω) / 2) * U ω ^ 2) (hfW.add hProd1) hProd2
      have hQExpand : Q U =
          ∫ ω, (f (W ω) + f' (W ω) * U ω + (f'' (W ω) / 2) * U ω ^ 2) ∂μ := by
        dsimp [Q]
        rw [← hIntProd1, ← hIntProd2, ← hAdd1, ← hAdd2]
      have hSubEq : (∫ ω, f (W ω + U ω) ∂μ) -
            (∫ ω, (f (W ω) + f' (W ω) * U ω + (f'' (W ω) / 2) * U ω ^ 2) ∂μ) =
          ∫ ω, (f (W ω + U ω) - (f (W ω) + f' (W ω) * U ω + (f'' (W ω) / 2) * U ω ^ 2)) ∂μ :=
        (integral_sub (f := fun ω => f (W ω + U ω))
          (g := fun ω => f (W ω) + f' (W ω) * U ω + (f'' (W ω) / 2) * U ω ^ 2)
          hFU ((hfW.add hProd1).add hProd2)).symm
      rw [hQExpand, hSubEq]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      ring
    rw [hDiffInt]
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ ω, |f (W ω + U ω) - f (W ω) - f' (W ω) * U ω - (f'' (W ω) / 2) * U ω ^ 2| ∂μ
        ≤ ∫ ω, (M₃ / 6) * |U ω| ^ 3 ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            (hU3.const_mul (M₃ / 6)) (ae_of_all _ fun ω => hTaylor3 (W ω) (U ω))
      _ = (M₃ / 6) * ∫ ω, |U ω| ^ 3 ∂μ := integral_const_mul _ _
  have hFU_X : Integrable (fun ω => f (W ω + X k ω)) μ := by
    simpa [hSuccEq] using hIntS k.succ
  have hFU_Z : Integrable (fun ω => f (W ω + Z k ω)) μ := by
    simpa [hCastEq] using hIntS k.castSucc
  have hBX := hStepBound (X k) (hIndepXZ k).1 hX1 hX2 hX3 hFU_X
  have hBZ := hStepBound (Z k) (hIndepXZ k).2 hZ1 hZ2 hZ3 hFU_Z
  have hEq1 : ∫ ω, f (S k.succ ω) ∂μ = ∫ ω, f (W ω + X k ω) ∂μ := by
    congr 1; funext ω; rw [hSuccEq]
  have hEq2 : ∫ ω, f (S k.castSucc ω) ∂μ = ∫ ω, f (W ω + Z k ω) ∂μ := by
    congr 1; funext ω; rw [hCastEq]
  rw [hEq1, hEq2]
  have hTri : |∫ ω, f (W ω + X k ω) ∂μ - ∫ ω, f (W ω + Z k ω) ∂μ| ≤
      |∫ ω, f (W ω + X k ω) ∂μ - Q (X k)| + |∫ ω, f (W ω + Z k ω) ∂μ - Q (Z k)| := by
    have hId : ∫ ω, f (W ω + X k ω) ∂μ - ∫ ω, f (W ω + Z k ω) ∂μ =
        (∫ ω, f (W ω + X k ω) ∂μ - Q (X k)) - (∫ ω, f (W ω + Z k ω) ∂μ - Q (Z k)) := by
      rw [hQEq]; ring
    rw [hId]
    exact abs_sub _ _
  calc |∫ ω, f (W ω + X k ω) ∂μ - ∫ ω, f (W ω + Z k ω) ∂μ|
      ≤ (M₃ / 6) * ∫ ω, |X k ω| ^ 3 ∂μ + (M₃ / 6) * ∫ ω, |Z k ω| ^ 3 ∂μ :=
        hTri.trans (add_le_add hBX hBZ)
    _ = (M₃ / 6) * (∫ ω, |X k ω| ^ 3 ∂μ + ∫ ω, |Z k ω| ^ 3 ∂μ) := by ring

/-! ## Section 3: Fourier & Characteristic-Function Truncation Envelopes -/

/-- Exact complex Taylor remainder of `exp (θ * I)` of order `n`:
`exp (θ * I) - ∑ k < n, (θ * I)^k / k!`. -/
noncomputable def expIMulRemainder (n : ℕ) (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I) -
    ∑ k ∈ Finset.range n, ((θ : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)

/-- **Inductive FTC Exponential-Phase Taylor Bound (`exp_I_mul_taylor_remainder_le`):**
For every `n : ℕ` and `θ : ℝ`, `‖exp (θ * I) - ∑ k < n, (θ * I)^k / k!‖ ≤ |θ|^n / n!`. -/
theorem exp_I_mul_taylor_remainder_le :
    ∀ (n : ℕ) (θ : ℝ), ‖expIMulRemainder n θ‖ ≤ |θ| ^ n / (Nat.factorial n : ℝ)
  | 0, θ => by
    simp [expIMulRemainder, Complex.norm_exp_ofReal_mul_I]
  | n + 1, θ => by
    have hDeriv : ∀ t : ℝ, HasDerivAt (expIMulRemainder (n + 1)) (Complex.I * expIMulRemainder n t) t := by
      intro t
      have hExp : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
          (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
        have hLin : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
        simpa [mul_comm] using hLin.cexp
      have hSum : HasDerivAt
          (fun x : ℝ => ∑ k ∈ Finset.range (n + 1), ((x : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ))
          (Complex.I * ∑ k ∈ Finset.range n, ((t : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) t := by
        have hTerm : ∀ k ∈ Finset.range (n + 1),
            HasDerivAt (fun x : ℝ => ((x : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ))
              (if k = 0 then 0 else
                Complex.I * (((t : ℂ) * Complex.I) ^ (k - 1) / (Nat.factorial (k - 1) : ℂ))) t := by
          intro k _
          cases k with
          | zero =>
            simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
            exact hasDerivAt_const t (1 : ℂ)
          | succ k =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            have hLin : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I t := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
            have hPow := (hLin.pow (k + 1)).div_const (Nat.factorial (k + 1) : ℂ)
            refine hPow.congr_deriv ?_
            have hFact : (Nat.factorial (k + 1) : ℂ) = ((k + 1 : ℕ) : ℂ) * (Nat.factorial k : ℂ) := by
              exact_mod_cast Nat.factorial_succ k
            have hkNe : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
            simp only [Nat.add_sub_cancel]
            rw [hFact]
            field_simp [hkNe]
        have hSumDeriv := HasDerivAt.fun_sum hTerm
        refine hSumDeriv.congr_deriv ?_
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel, Finset.mul_sum]
      simpa [expIMulRemainder, mul_sub] using hExp.sub hSum
    have hCont : Continuous (fun t : ℝ => Complex.I * expIMulRemainder n t) := by
      refine continuous_const.mul (Continuous.sub ?_ ?_)
      · exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
      · exact continuous_finsetSum _ fun k _ =>
          ((Complex.continuous_ofReal.mul continuous_const).pow k).div_const _
    have hFTC : expIMulRemainder (n + 1) θ =
        ∫ t in (0 : ℝ)..θ, Complex.I * expIMulRemainder n t := by
      have h0 : expIMulRemainder (n + 1) 0 = 0 := by
        simp [expIMulRemainder, Finset.sum_range_succ']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDeriv t)
        (hCont.intervalIntegrable 0 θ), h0, sub_zero]
    rw [hFTC]
    have hBound : ∀ t : ℝ, ‖Complex.I * expIMulRemainder n t‖ ≤ |t| ^ n / (Nat.factorial n : ℝ) := by
      intro t
      rw [norm_mul, Complex.norm_I, one_mul]
      exact exp_I_mul_taylor_remainder_le n t
    rcases le_total 0 θ with hθ | hθ
    · have hNorm : ‖∫ t in (0 : ℝ)..θ, Complex.I * expIMulRemainder n t‖ ≤
          ∫ t in (0 : ℝ)..θ, t ^ n / (Nat.factorial n : ℝ) := by
        refine (intervalIntegral.norm_integral_le_of_norm_le hθ ?_ ?_)
        · filter_upwards with t ht
          have hB := hBound t
          rwa [abs_of_nonneg ht.1.le] at hB
        · exact ((continuous_id.pow n).div_const _).intervalIntegrable 0 θ
      have hEval : ∫ t in (0 : ℝ)..θ, t ^ n / (Nat.factorial n : ℝ) =
          θ ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
        rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
        have hFact : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
          exact_mod_cast Nat.factorial_succ n
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        rw [hFact]
        field_simp [hn1]
        push_cast
        ring
      rw [abs_of_nonneg hθ]
      exact hNorm.trans_eq hEval
    · have hNorm : ‖∫ t in (0 : ℝ)..θ, Complex.I * expIMulRemainder n t‖ ≤
          ∫ t in θ..(0 : ℝ), (-t) ^ n / (Nat.factorial n : ℝ) := by
        rw [intervalIntegral.integral_symm θ 0, norm_neg]
        refine intervalIntegral.norm_integral_le_of_norm_le hθ ?_ ?_
        · filter_upwards with t ht
          have hB := hBound t
          rwa [abs_of_nonpos ht.2] at hB
        · exact ((continuous_neg.pow n).div_const _).intervalIntegrable θ 0
      have hEval : ∫ t in θ..(0 : ℝ), (-t) ^ n / (Nat.factorial n : ℝ) =
          (-θ) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
        have hDer : ∀ t : ℝ, HasDerivAt (fun x : ℝ => -((-x) ^ (n + 1)) / (Nat.factorial (n + 1) : ℝ))
            ((-t) ^ n / (Nat.factorial n : ℝ)) t := by
          intro t
          have hNeg : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id' t).neg
          have hPow := hNeg.pow (n + 1)
          have hNegPow := hPow.neg.div_const (Nat.factorial (n + 1) : ℝ)
          refine hNegPow.congr_deriv ?_
          have hFact : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
            exact_mod_cast Nat.factorial_succ n
          simp only [Nat.add_sub_cancel]
          rw [hFact]
          have hnNe : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          field_simp [hnNe]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDer t)
          (((continuous_neg.pow n).div_const _).intervalIntegrable θ 0)]
        simp [zero_pow (Nat.succ_ne_zero n)]
        ring
      rw [abs_of_nonpos hθ]
      exact hNorm.trans_eq hEval

/-- **Min-Envelope Characteristic-Phase Taylor Bound (`exp_I_mul_taylor_min_bound`):**
For `n ≥ 1`, `‖exp (θ * I) - ∑ k < n, (θ * I)^k / k!‖ ≤ min (|θ|^n / n!) (2 * |θ|^(n-1) / (n-1)!)`. -/
theorem exp_I_mul_taylor_min_bound {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    ‖expIMulRemainder n θ‖ ≤
      min (|θ| ^ n / (Nat.factorial n : ℝ)) (2 * |θ| ^ (n - 1) / (Nat.factorial (n - 1) : ℝ)) := by
  refine le_min (exp_I_mul_taylor_remainder_le n θ) ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hSplit : expIMulRemainder (m + 1) θ =
      expIMulRemainder m θ - ((θ : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ) := by
    simp only [expIMulRemainder, Finset.sum_range_succ]
    ring
  rw [hSplit]
  have hTermNorm : ‖((θ : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)‖ =
      |θ| ^ m / (Nat.factorial m : ℝ) := by
    rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      mul_one, Complex.norm_natCast]
  calc ‖expIMulRemainder m θ - ((θ : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)‖
      ≤ ‖expIMulRemainder m θ‖ + ‖((θ : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)‖ := norm_sub_le _ _
    _ ≤ |θ| ^ m / (Nat.factorial m : ℝ) + |θ| ^ m / (Nat.factorial m : ℝ) :=
        add_le_add (exp_I_mul_taylor_remainder_le m θ) hTermNorm.le
    _ = 2 * |θ| ^ ((m + 1) - 1) / (Nat.factorial ((m + 1) - 1) : ℝ) := by
        simp only [Nat.add_one_sub_one]
        ring

/-- **Characteristic-Function Polynomial Truncation Envelope (`charFun_taylor_truncation_le`):**
For any finite measure `μ` on `ℝ` with finite `n`-th absolute moment (`Integrable (fun x => |x|^n) μ`),
`‖charFun μ t - ∑ k < n, ((t : ℂ) * I)^k / k! * ∫ x, x^k dμ‖ ≤ |t|^n / n! * ∫ x, |x|^n dμ`. -/
theorem charFun_taylor_truncation_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    (n : ℕ) (hMom : Integrable (fun x : ℝ => |x| ^ n) μ) (t : ℝ) :
    ‖charFun μ t -
        ∑ k ∈ Finset.range n, (((t : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) *
          ∫ x : ℝ, (x : ℂ) ^ k ∂μ‖ ≤
      (|t| ^ n / (Nat.factorial n : ℝ)) * ∫ x : ℝ, |x| ^ n ∂μ := by
  have hMomK : ∀ k ∈ Finset.range n, Integrable (fun x : ℝ => (x : ℂ) ^ k) μ := by
    intro k hk
    have hkLe : k ≤ n := (Finset.mem_range.mp hk).le
    have hMeas : Measurable (fun x : ℝ => (x : ℂ) ^ k) := Complex.continuous_ofReal.measurable.pow_const k
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hMom) hMeas.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    by_cases hx : |x| ≤ 1
    · exact (pow_le_one₀ (abs_nonneg x) hx).trans (le_add_of_nonneg_right (pow_nonneg (abs_nonneg x) n))
    · have hx1 : 1 ≤ |x| := le_of_not_ge hx
      exact (pow_le_pow_right₀ hx1 hkLe).trans (le_add_of_nonneg_left zero_le_one)
  have hExpInt : Integrable (fun x : ℝ => Complex.exp ((t * x : ℝ) * Complex.I)) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_id)).mul
          measurable_const)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hSumInt : Integrable (fun x : ℝ =>
      ∑ k ∈ Finset.range n, (((t : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) * (x : ℂ) ^ k) μ :=
    integrable_finsetSum _ fun k hk => (hMomK k hk).const_mul _
  have hCharEq : charFun μ t = ∫ x : ℝ, Complex.exp ((t * x : ℝ) * Complex.I) ∂μ := by
    rw [charFun_eq_integral_innerProbChar]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [BoundedContinuousFunction.innerProbChar_apply, mul_comm]
  have hSumEq : ∑ k ∈ Finset.range n,
        (((t : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) * ∫ x : ℝ, (x : ℂ) ^ k ∂μ =
      ∫ x : ℝ, ∑ k ∈ Finset.range n, (((t : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) * (x : ℂ) ^ k ∂μ := by
    rw [integral_finsetSum _ fun k hk => (hMomK k hk).const_mul _]
    refine Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm
  rw [hCharEq, hSumEq, ← integral_sub hExpInt hSumInt]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hPoint : ∀ x : ℝ,
      ‖Complex.exp ((t * x : ℝ) * Complex.I) -
        ∑ k ∈ Finset.range n, (((t : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) * (x : ℂ) ^ k‖ ≤
      (|t| ^ n / (Nat.factorial n : ℝ)) * |x| ^ n := by
    intro x
    have hId : ∑ k ∈ Finset.range n, (((t : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) * (x : ℂ) ^ k =
        ∑ k ∈ Finset.range n, (((t * x : ℝ) : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [hId]
    have hRem := exp_I_mul_taylor_remainder_le n (t * x)
    simpa [expIMulRemainder, abs_mul, mul_pow, mul_div_right_comm, mul_assoc] using hRem
  calc ∫ x : ℝ, ‖Complex.exp ((t * x : ℝ) * Complex.I) -
          ∑ k ∈ Finset.range n, (((t : ℂ) * Complex.I) ^ k / (Nat.factorial k : ℂ)) * (x : ℂ) ^ k‖ ∂μ
      ≤ ∫ x : ℝ, (|t| ^ n / (Nat.factorial n : ℝ)) * |x| ^ n ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (hMom.const_mul _) (ae_of_all _ hPoint)
    _ = (|t| ^ n / (Nat.factorial n : ℝ)) * ∫ x : ℝ, |x| ^ n ∂μ := integral_const_mul _ _

/-- **First-Moment Lipschitz Continuity of `charFun` (`charFun_lipschitz_of_first_moment`):**
`‖charFun μ t - charFun μ s‖ ≤ |t - s| * ∫ x, |x| dμ`. -/
theorem charFun_lipschitz_of_first_moment {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hMom1 : Integrable (fun x : ℝ => |x|) μ) (t s : ℝ) :
    ‖charFun μ t - charFun μ s‖ ≤ |t - s| * ∫ x : ℝ, |x| ∂μ := by
  have hChar : ∀ u : ℝ, charFun μ u = ∫ x : ℝ, Complex.exp ((u * x : ℝ) * Complex.I) ∂μ := fun u => by
    rw [charFun_eq_integral_innerProbChar]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [BoundedContinuousFunction.innerProbChar_apply, mul_comm]
  have hIntU : ∀ u : ℝ, Integrable (fun x : ℝ => Complex.exp ((u * x : ℝ) * Complex.I)) μ := fun u =>
    Integrable.mono' (integrable_const (1 : ℝ))
      (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_id)).mul
          measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Complex.norm_exp_ofReal_mul_I])
  rw [hChar t, hChar s, ← integral_sub (hIntU t) (hIntU s)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hPoint : ∀ x : ℝ,
      ‖Complex.exp ((t * x : ℝ) * Complex.I) - Complex.exp ((s * x : ℝ) * Complex.I)‖ ≤
      |t - s| * |x| := fun x => by
    have hFac : Complex.exp ((t * x : ℝ) * Complex.I) - Complex.exp ((s * x : ℝ) * Complex.I) =
        Complex.exp ((s * x : ℝ) * Complex.I) *
          (Complex.exp (((t - s) * x : ℝ) * Complex.I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hFac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hRem1 := exp_I_mul_taylor_remainder_le 1 ((t - s) * x)
    simpa [expIMulRemainder, abs_mul] using hRem1
  calc ∫ x : ℝ, ‖Complex.exp ((t * x : ℝ) * Complex.I) - Complex.exp ((s * x : ℝ) * Complex.I)‖ ∂μ
      ≤ ∫ x : ℝ, |t - s| * |x| ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (hMom1.const_mul _) (ae_of_all _ hPoint)
    _ = |t - s| * ∫ x : ℝ, |x| ∂μ := integral_const_mul _ _

/-- **Gaussian UV-Cutoff Tail Integral Bound (`gaussian_tail_integral_cutoff_le`):**
For `a > 0` and momentum cutoff `Λ > 0`, `∫ ξ in Ici Λ, exp (-a * ξ^2) dξ ≤ (2 * a * Λ)⁻¹ * exp (-a * Λ^2)`. -/
theorem gaussian_tail_integral_cutoff_le {a Λ : ℝ} (ha : 0 < a) (hΛ : 0 < Λ) :
    ∫ ξ in Set.Ici Λ, Real.exp (-a * ξ ^ 2) ≤ (2 * a * Λ)⁻¹ * Real.exp (-a * Λ ^ 2) := by
  have hvPos : (0 : ℝ) < (2 * a)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) ha)
  let v : ℝ≥0 := ⟨(2 * a)⁻¹, hvPos.le⟩
  have hPdf := integrable_gaussianPDFReal 0 v
  have hSqrtPos : 0 < Real.sqrt (2 * Real.pi * (v : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hvPos)
  have hEqPdf : ∀ ξ : ℝ, Real.exp (-a * ξ ^ 2) =
      Real.sqrt (2 * Real.pi * (v : ℝ)) * gaussianPDFReal 0 v ξ := fun ξ => by
    rw [gaussianPDFReal_def]
    have hArg : -(ξ - 0) ^ 2 / (2 * (v : ℝ)) = -a * ξ ^ 2 := by
      have hvCoe : (v : ℝ) = (2 * a)⁻¹ := rfl
      rw [sub_zero, hvCoe]
      field_simp [ha.ne']
    dsimp only
    rw [hArg]
    field_simp [hSqrtPos.ne']
  have hIntAll : Integrable (fun ξ : ℝ => Real.exp (-a * ξ ^ 2)) volume :=
    (hPdf.const_mul (Real.sqrt (2 * Real.pi * (v : ℝ)))).congr (ae_of_all _ fun ξ => (hEqPdf ξ).symm)
  have hIntIoi : IntegrableOn (fun ξ : ℝ => Real.exp (-a * ξ ^ 2)) (Set.Ioi Λ) volume :=
    hIntAll.integrableOn
  have hAntideriv : ∀ ξ : ℝ,
      HasDerivAt (fun x : ℝ => -(2 * a * Λ)⁻¹ * Real.exp (-a * x ^ 2))
        ((ξ / Λ) * Real.exp (-a * ξ ^ 2)) ξ := by
    intro ξ
    have hInner : HasDerivAt (fun x : ℝ => -a * x ^ 2) (-2 * a * ξ) ξ := by
      have hSq := (hasDerivAt_id' ξ).pow 2
      refine (hSq.const_mul (-a)).congr_deriv ?_
      ring
    have hExp := hInner.exp.const_mul (-(2 * a * Λ)⁻¹)
    refine hExp.congr_deriv ?_
    field_simp [ha.ne', hΛ.ne']
  have hIntervalLe : ∀ b : ℝ, Λ ≤ b →
      ∫ ξ in Λ..b, Real.exp (-a * ξ ^ 2) ≤ (2 * a * Λ)⁻¹ * Real.exp (-a * Λ ^ 2) := by
    intro b hb
    have hCont1 : Continuous (fun ξ : ℝ => Real.exp (-a * ξ ^ 2)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))
    have hCont2 : Continuous (fun ξ : ℝ => (ξ / Λ) * Real.exp (-a * ξ ^ 2)) :=
      (continuous_id.div_const Λ).mul hCont1
    have hMono := intervalIntegral.integral_mono_on (μ := volume) hb
      (hCont1.intervalIntegrable Λ b) (hCont2.intervalIntegrable Λ b) fun ξ hξ => by
        have h1 : 1 ≤ ξ / Λ := (one_le_div hΛ).mpr hξ.1
        calc Real.exp (-a * ξ ^ 2) = 1 * Real.exp (-a * ξ ^ 2) := (one_mul _).symm
          _ ≤ (ξ / Λ) * Real.exp (-a * ξ ^ 2) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hEval : ∫ ξ in Λ..b, (ξ / Λ) * Real.exp (-a * ξ ^ 2) =
        (2 * a * Λ)⁻¹ * Real.exp (-a * Λ ^ 2) - (2 * a * Λ)⁻¹ * Real.exp (-a * b ^ 2) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ => hAntideriv ξ)
        (hCont2.intervalIntegrable Λ b)]
      ring
    have hTailNonneg : 0 ≤ (2 * a * Λ)⁻¹ * Real.exp (-a * b ^ 2) :=
      mul_nonneg (inv_pos.mpr (mul_pos (mul_pos (by norm_num) ha) hΛ)).le (Real.exp_pos _).le
    linarith
  rw [integral_Ici_eq_integral_Ioi]
  have hTendsto := intervalIntegral_tendsto_integral_Ioi Λ hIntIoi Filter.tendsto_id
  exact le_of_tendsto hTendsto
    (Filter.eventually_atTop.mpr ⟨Λ, fun b hb => hIntervalLe b hb⟩)

/-- **Fourier Bandlimit Truncation Envelope (`fourier_bandlimit_truncation_le`):**
For any probability measure `μ` on `ℝ` and any integrable spectral weight `w : ℝ → ℂ`,
truncating `∫ ξ, w ξ * charFun μ ξ dξ` to the bandlimit `[-Λ, Λ]` incurs error at most
`∫ ξ in (Set.Icc (-Λ) Λ)ᶜ, ‖w ξ‖ dξ`, and under Gaussian damping `‖w ξ‖ ≤ C * exp (-a * ξ^2)`
this decays as `(C / (a * Λ)) * exp (-a * Λ^2)`. -/
theorem fourier_bandlimit_truncation_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {w : ℝ → ℂ} (hw : Integrable w volume) {Λ C a : ℝ} (hΛ : 0 < Λ) (hC : 0 ≤ C) (ha : 0 < a)
    (hDecay : ∀ ξ : ℝ, Λ ≤ |ξ| → ‖w ξ‖ ≤ C * Real.exp (-a * ξ ^ 2)) :
    ‖(∫ ξ : ℝ, w ξ * charFun μ ξ) -
        ∫ ξ in Set.Icc (-Λ) Λ, w ξ * charFun μ ξ‖ ≤
      (C / (a * Λ)) * Real.exp (-a * Λ ^ 2) := by
  have hCharNorm : ∀ ξ : ℝ, ‖charFun μ ξ‖ ≤ 1 := fun ξ => by
    rw [charFun_eq_integral_innerProbChar]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hOne : ∀ x : ℝ, ‖BoundedContinuousFunction.innerProbChar ξ x‖ = 1 := fun x => by
      simp only [BoundedContinuousFunction.innerProbChar_apply]
      exact Complex.norm_exp_ofReal_mul_I (inner ℝ x ξ)
    simp_rw [hOne, integral_const, probReal_univ, smul_eq_mul, mul_one, le_refl]
  have hCharMeas : Measurable (charFun μ) := continuous_charFun.measurable
  have hProdInt : Integrable (fun ξ : ℝ => w ξ * charFun μ ξ) volume := by
    refine hw.norm.mono' (hw.aestronglyMeasurable.mul hCharMeas.aestronglyMeasurable)
      (ae_of_all _ fun ξ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hCharNorm ξ)
  have hSplit := integral_add_compl (measurableSet_Icc : MeasurableSet (Set.Icc (-Λ) Λ)) hProdInt
  have hSubEq : (∫ ξ : ℝ, w ξ * charFun μ ξ) - ∫ ξ in Set.Icc (-Λ) Λ, w ξ * charFun μ ξ =
      ∫ ξ in (Set.Icc (-Λ) Λ)ᶜ, w ξ * charFun μ ξ := by
    rw [← hSplit, add_sub_cancel_left]
  rw [hSubEq]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hComplSub : (Set.Icc (-Λ) Λ)ᶜ = Set.Iio (-Λ) ∪ Set.Ioi Λ := by
    ext ξ
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h
      by_contra hNot
      simp only [not_or, not_lt] at hNot
      exact h hNot
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  have hIntDom : IntegrableOn (fun ξ : ℝ => C * Real.exp (-a * ξ ^ 2)) (Set.Icc (-Λ) Λ)ᶜ volume := by
    have hvPos : (2 * a)⁻¹ > 0 := inv_pos.mpr (mul_pos (by norm_num) ha)
    let v : ℝ≥0 := ⟨(2 * a)⁻¹, hvPos.le⟩
    have hvCoe : (v : ℝ) = (2 * a)⁻¹ := rfl
    have hPdf := integrable_gaussianPDFReal 0 v
    have hSqrtPos : 0 < Real.sqrt (2 * Real.pi * (2 * a)⁻¹) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hvPos)
    have hEqPdf : ∀ ξ : ℝ, C * Real.exp (-a * ξ ^ 2) =
        (C * Real.sqrt (2 * Real.pi * (2 * a)⁻¹)) * gaussianPDFReal 0 v ξ := by
      intro ξ
      rw [gaussianPDFReal_def]
      dsimp only
      rw [sub_zero, hvCoe]
      have hArg : -ξ ^ 2 / (2 * (2 * a)⁻¹) = -a * ξ ^ 2 := by field_simp [ha.ne']
      rw [hArg]
      field_simp [hSqrtPos.ne']
    exact ((hPdf.const_mul _).congr (ae_of_all _ fun ξ => (hEqPdf ξ).symm)).integrableOn
  have hBoundCompl : ∫ ξ in (Set.Icc (-Λ) Λ)ᶜ, ‖w ξ * charFun μ ξ‖ ≤
      ∫ ξ in (Set.Icc (-Λ) Λ)ᶜ, C * Real.exp (-a * ξ ^ 2) := by
    refine setIntegral_mono_on (hProdInt.norm.integrableOn) hIntDom measurableSet_Icc.compl
      fun ξ hξ => ?_
    have hAbsGe : Λ ≤ |ξ| := by
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le] at hξ
      by_cases h1 : -Λ ≤ ξ
      · exact (hξ h1).le.trans (le_abs_self ξ)
      · have h2 : Λ < -ξ := by linarith
        exact h2.le.trans (neg_le_abs ξ)
    calc ‖w ξ * charFun μ ξ‖ = ‖w ξ‖ * ‖charFun μ ξ‖ := norm_mul _ _
      _ ≤ ‖w ξ‖ * 1 := mul_le_mul_of_nonneg_left (hCharNorm ξ) (norm_nonneg _)
      _ = ‖w ξ‖ := mul_one _
      _ ≤ C * Real.exp (-a * ξ ^ 2) := hDecay ξ hAbsGe
  have hTwoTails : ∫ ξ in (Set.Icc (-Λ) Λ)ᶜ, C * Real.exp (-a * ξ ^ 2) ≤
      2 * (C * ((2 * a * Λ)⁻¹ * Real.exp (-a * Λ ^ 2))) := by
    have hDisj : Disjoint (Set.Iio (-Λ)) (Set.Ioi Λ) :=
      Set.disjoint_iff.mpr fun ξ ⟨(h1 : ξ < -Λ), (h2 : Λ < ξ)⟩ => by linarith
    rw [hComplSub, setIntegral_union hDisj
      measurableSet_Ioi (hIntDom.mono_set (by intro ξ h; rw [hComplSub]; exact Or.inl h))
      (hIntDom.mono_set (by intro ξ h; rw [hComplSub]; exact Or.inr h))]
    have hIoi : ∫ ξ in Set.Ioi Λ, C * Real.exp (-a * ξ ^ 2) ≤
        C * ((2 * a * Λ)⁻¹ * Real.exp (-a * Λ ^ 2)) := by
      rw [← integral_Ici_eq_integral_Ioi]
      calc ∫ ξ in Set.Ici Λ, C * Real.exp (-a * ξ ^ 2)
          = C * ∫ ξ in Set.Ici Λ, Real.exp (-a * ξ ^ 2) := integral_const_mul _ _
        _ ≤ C * ((2 * a * Λ)⁻¹ * Real.exp (-a * Λ ^ 2)) :=
            mul_le_mul_of_nonneg_left (gaussian_tail_integral_cutoff_le ha hΛ) hC
    have hIio : ∫ ξ in Set.Iio (-Λ), C * Real.exp (-a * ξ ^ 2) =
        ∫ ξ in Set.Ioi Λ, C * Real.exp (-a * ξ ^ 2) := by
      have hME : MeasurableEmbedding (fun x : ℝ => -x) :=
        (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
      have hPre : (fun x : ℝ => -x) ⁻¹' Set.Iio (-Λ) = Set.Ioi Λ := by
        ext x; simp
      have hM := hME.setIntegral_map (μ := volume)
        (fun ξ => C * Real.exp (-a * ξ ^ 2)) (Set.Iio (-Λ))
      rw [Measure.map_neg_eq_self (volume : Measure ℝ), hPre] at hM
      rw [hM]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [neg_sq]
    linarith [hIio, hIoi]
  have hArith : 2 * (C * ((2 * a * Λ)⁻¹ * Real.exp (-a * Λ ^ 2))) =
      (C / (a * Λ)) * Real.exp (-a * Λ ^ 2) := by
    field_simp [ha.ne', hΛ.ne']
  exact hBoundCompl.trans (hTwoTails.trans_eq hArith)

/-! ## Section 4: Explicit `验 ⊭` (`FinitePrefixFirewall`) & `独 ⊭` (`ParamIndep`) Walls -/

/-- Trajectory configuration for finite-prefix empirical concentration: a sequence of sub-Gaussian
empirical means matching on a finite sample horizon `T` while diverging in the tail. -/
structure EmpiricalConcentrationTrace where
  prefixVal : ℕ → ℝ
  tailConverges : Prop

/-- **`验 ⊭` Non-Certification Wall (`prob_finitePrefix_nonCertification_wall`):**
Finite-horizon empirical concentration logs (agreeing on all steps `t < T`) can never both
soundly and completely certify asymptotic concentration (`tailConverges`), directly via
`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`. -/
theorem prob_finitePrefix_nonCertification_wall (T : ℕ) :
    ∃ (u₁ u₂ : EmpiricalConcentrationTrace),
      (∀ t < T, u₁.prefixVal t = u₂.prefixVal t) ∧
      u₁.tailConverges ∧ ¬ u₂.tailConverges ∧
      ∀ (cert : EmpiricalConcentrationTrace → Prop),
        Closed (fun a b => ∀ t < T, a.prefixVal t = b.prefixVal t) cert →
        ((∀ u, cert u → u.tailConverges) → ¬ cert u₁) ∧
        ((∀ u, u.tailConverges → cert u) → cert u₂) ∧
        ¬ ((∀ u, u.tailConverges → cert u) ∧ (∀ u, cert u → u.tailConverges)) := by
  let u₁ : EmpiricalConcentrationTrace := ⟨fun _ => 0, True⟩
  let u₂ : EmpiricalConcentrationTrace := ⟨fun t => if t < T then 0 else 1, False⟩
  have hAgree : ∀ t < T, u₁.prefixVal t = u₂.prefixVal t := fun t ht => by simp [u₁, u₂, ht]
  refine ⟨u₁, u₂, hAgree, trivial, id, fun cert hClosed => ?_⟩
  exact agree_refutes_exact_classifier hAgree trivial id cert hClosed

/-- Concentration law predicate lifted alongside an evaluative / normative orientation `v : V`. -/
def ConcentrationBoundLaw (D V : Type u) (boundPred : D → Prop) : D → V → Prop :=
  fun d _ => boundPred d

/-- **`独 ⊭` Evaluative Non-Entailment Wall (`prob_concentration_paramIndep_wall`):**
Quantitative Hoeffding, McDiarmid, Berry–Esseen, and Fourier truncation laws (`boundPred d`) are
strictly `Becoming.Kernel.Modal.ParamIndep` with respect to any evaluative parameter `v : V`, and
therefore can never entail any evaluative target `Target` that splits across `(d, v)` vs `(d, v₀)`. -/
theorem prob_concentration_paramIndep_wall {D V : Type u} (boundPred : D → Prop)
    (Target : D → V → Prop) {d : D} {v v₀ : V}
    (hBound : boundPred d) (hSplit : ¬ Target d v₀) :
    ParamIndep (ConcentrationBoundLaw D V boundPred) ∧
    ¬ (∀ x y, ConcentrationBoundLaw D V boundPred x y → Target x y) := by
  have hInd : ParamIndep (ConcentrationBoundLaw D V boundPred) := fun _ _ _ h => h
  exact ⟨hInd, hInd.cannot_entail_dep (v := v) hBound hSplit⟩

end InfiniteDimOperational
