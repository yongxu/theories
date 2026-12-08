import InfiniteDimOperational.MeasureDonskerVaradhan
import InfiniteDimOperational.HighDimProbAndSmoothing
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import StatisticalLearningBounds.PACBayes
import StatisticalLearningBounds.FlatnessStability
import Mathlib.Tactic

/-!
# Continuous PAC-Bayes, Spectral Margin & Compression Generalization (`StatisticalLearningBounds.ContinuousPACBayesAndCompression`)

Lifts PAC-Bayes generalization bounds from finite full-support priors (`StatisticalLearningBounds.PACBayes`)
to arbitrary measurable parameter spaces `[MeasurableSpace W]` via `InfiniteDimOperational.measure_dv_gap_eq_kl`
and applies them to finite-width deep neural networks, discrete compression codes, and flat-vs-sharp
generalization separation.

## Main Results

1. **Continuous Catoni PAC-Bayes Bound (`contPacBayes_catoni_high_prob`):**
   - For `1 ≤ m`, arbitrary `[MeasurableSpace W]`, sample-independent probability prior `π : Measure W`,
     jointly measurable `[0, 1]`-valued loss `ℓ : W → Z → ℝ`, `0 < lam`, `0 < δ`:
     with probability at least `1 - δ` under `draws D m`, simultaneously for every probability posterior
     `q` with `q ≪ π` and `klDiv q π ≠ ⊤`:
     `∫ w, risk D (ℓ w) ∂q ≤ ∫ w, empRisk s (ℓ w) ∂q + ((klDiv q π).toReal + Real.log (1 / δ)) / lam + lam / (8 * m)`.

2. **Exact Closed-Form Gaussian KL (`contPacBayes_gaussian_kl_closed_form`, `contPacBayes_klDiv_gaussianReal`):**
   - Tensorizes `klDiv` over `Measure.pi` via `measurePreserving_piFinSuccAbove` and `klDiv_compProd_eq_add`.
   - Computes exact 1D and `d`-dimensional Gaussian KL divergence:
     `KL(N(w, σ² I_d) ‖ N(w_0, σ² I_d)) = (1 / (2 * σ²)) * ∑ i, (w i - w_0 i)^2`.

3. **Deep Feedforward Layer Perturbation Bound (`contPacBayes_deep_layer_perturbation_bound`):**
   - For an `L`-layer feedforward network with `1`-Lipschitz zero-preserving activations and operator-norm
     bounds `‖W l‖ ≤ s l`, `‖U l‖ ≤ u l`, proves the exact telescoping product-difference bound and the
     Neyshabur–Bhojanapalli–Srebro `Real.exp 1 * ‖x‖ * (∏ l, s l) * ∑ l, u l / s l` perturbation envelope.

4. **Finite-Width Spectral-Norm Margin Bound (`contPacBayes_spectral_margin_generalization`):**
   - Joins `contPacBayes_catoni_high_prob`, `contPacBayes_gaussian_kl_closed_form`,
     `contPacBayes_deep_layer_perturbation_bound`, and `gaussianReal` tail bounds to establish the
     finite-width `L`-layer Neyshabur–Bhojanapalli–Srebro (2018) PAC-Bayes margin generalization bound.

5. **Compression Generalization Bound (`contPacBayes_compression_generalization`):**
   - Arora–Ge–Neyshabur–Zhang (2018) finite-width compression generalization bound via discrete uniform
     prior over `r`-parameter compressed codes (`≤ K^r`), yielding `O(sqrt((r * log K + log(1/δ)) / m))`.

6. **Flatness vs. Sharpness Non-Vacuous Bound Witness (`contPacBayes_flatness_nonvacuous_wall`):**
   - Explicit witness where a flat minimum achieves a non-vacuous (`< 1 / 4`) continuous PAC-Bayes bound
     while a zero-empirical-risk sharp interpolant incurs a vacuous (`> 80`) bound across all Gaussian
     posteriors centered at it.
-/

namespace StatisticalLearningBounds.ContinuousPACBayesAndCompression

open MeasureTheory ProbabilityTheory InformationTheory InfiniteDimOperational
open ProbabilisticLearning.Agnostic
open scoped BigOperators ENNReal NNReal Topology

/-! ## 1. Continuous Catoni PAC-Bayes on Arbitrary `[MeasurableSpace W]` -/

theorem contPacBayes_risk_mem_Icc {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] (f : Z → ℝ)
    (hf : Measurable f) (hb : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    risk D f ∈ Set.Icc (0 : ℝ) 1 := by
  have hInt : Integrable f D :=
    Integrable.of_mem_Icc 0 1 hf.aemeasurable (ae_of_all D hb)
  refine ⟨integral_nonneg fun z => (hb z).1, ?_⟩
  calc risk D f = ∫ z, f z ∂D := rfl
    _ ≤ ∫ _z, (1 : ℝ) ∂D :=
        integral_mono hInt (integrable_const (1 : ℝ)) fun z => (hb z).2
    _ = 1 := by simp [integral_const]

theorem contPacBayes_empRisk_mem_Icc {Z : Type*} {m : ℕ} (hm : 1 ≤ m)
    (s : Fin m → Z) (f : Z → ℝ) (hb : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    empRisk s f ∈ Set.Icc (0 : ℝ) 1 := by
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  unfold empRisk
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hb (s i)).1) hmPos.le, ?_⟩
  rw [div_le_one hmPos]
  calc ∑ i : Fin m, f (s i)
      ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hb (s i)).2
    _ = (m : ℝ) := by simp

/-- **Continuous Catoni PAC-Bayes High-Probability Bound (`contPacBayes_catoni_high_prob`):**
For `1 ≤ m`, arbitrary `[MeasurableSpace W]`, sample-independent probability prior `π : Measure W`,
jointly measurable `[0, 1]`-valued loss `ℓ : W → Z → ℝ`, `0 < lam`, and `0 < δ`:
with probability at least `1 - δ` under `draws D m`, simultaneously for EVERY probability posterior
`q : Measure W` with `q ≪ π` and `klDiv q π ≠ ⊤`:
`∫ w, risk D (ℓ w) ∂q ≤ ∫ w, empRisk s (ℓ w) ∂q + ((klDiv q π).toReal + Real.log (1 / δ)) / lam + lam / (8 * m)`. -/
theorem contPacBayes_catoni_high_prob {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] {m : ℕ} (hm : 1 ≤ m)
    (π : Measure W) [IsProbabilityMeasure π]
    (ℓ : W → Z → ℝ) (hMeas : Measurable (Function.uncurry ℓ))
    (hBound : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) :
    1 - δ ≤ (draws D m).real
      {s : Fin m → Z | ∀ (q : Measure W) [IsProbabilityMeasure q],
        q ≪ π → klDiv q π ≠ ⊤ →
        ∫ w, risk D (ℓ w) ∂q ≤
          ∫ w, empRisk s (ℓ w) ∂q +
            ((klDiv q π).toReal + Real.log (1 / δ)) / lam + lam / (8 * (m : ℝ))} := by
  let Δ : (Fin m → Z) → W → ℝ := fun s w => risk D (ℓ w) - empRisk s (ℓ w)
  let Zfn : (Fin m → Z) → ℝ := fun s => ∫ w, Real.exp (lam * Δ s w) ∂π
  let thresh : ℝ := (1 / δ) * Real.exp (lam ^ 2 / (8 * (m : ℝ)))
  have hThreshPos : 0 < thresh := by positivity
  have hRiskMeas : Measurable (fun w : W => risk D (ℓ w)) :=
    (hMeas.stronglyMeasurable.integral_prod_right').measurable
  have hEmpJointMeas : Measurable (fun p : W × (Fin m → Z) => empRisk p.2 (ℓ p.1)) := by
    unfold empRisk
    refine (Finset.measurable_fun_sum Finset.univ fun i _ =>
      hMeas.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).div_const
      (m : ℝ)
  have hGMeas : Measurable (fun p : W × (Fin m → Z) => Real.exp (lam * Δ p.2 p.1)) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul ((hRiskMeas.comp measurable_fst).sub hEmpJointMeas))
  have hΔMeas : ∀ s : Fin m → Z, Measurable (Δ s) := fun s =>
    hRiskMeas.sub (hEmpJointMeas.comp (measurable_id.prodMk measurable_const))
  have hΔBdd : ∀ s : Fin m → Z, ∀ w : W, |Δ s w| ≤ 1 := fun s w => by
    have hR := contPacBayes_risk_mem_Icc D (ℓ w)
      (hMeas.comp (measurable_const.prodMk measurable_id)) (hBound w)
    have hE := contPacBayes_empRisk_mem_Icc hm s (ℓ w) (hBound w)
    exact abs_le.mpr ⟨by linarith [hR.1, hE.2], by linarith [hR.2, hE.1]⟩
  have hGBdd : ∀ p : W × (Fin m → Z), |Real.exp (lam * Δ p.2 p.1)| ≤ Real.exp lam := fun p => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_right hlam.le ((le_abs_self _).trans (hΔBdd p.2 p.1)))
  have hGInt : Integrable (fun p : W × (Fin m → Z) => Real.exp (lam * Δ p.2 p.1))
      (π.prod (draws D m)) :=
    integrable_of_measurable_bounded hGMeas hGBdd
  let goodSet : Set (Fin m → Z) :=
    {s : Fin m → Z | ∀ (q : Measure W) [IsProbabilityMeasure q],
      q ≪ π → klDiv q π ≠ ⊤ →
      ∫ w, risk D (ℓ w) ∂q ≤
        ∫ w, empRisk s (ℓ w) ∂q +
          ((klDiv q π).toReal + Real.log (1 / δ)) / lam + lam / (8 * (m : ℝ))}
  have hGoodEq : goodSet = {s : Fin m → Z | Zfn s ≤ thresh} := by
    ext s
    simp only [goodSet, Set.mem_setOf_eq]
    have hExpπ : Integrable (fun w => Real.exp (lam * Δ s w)) π :=
      integrable_exp_of_measurable_bounded ((hΔMeas s).const_mul lam) (C := lam) fun w => by
        rw [abs_mul, abs_of_pos hlam]
        exact mul_le_of_le_one_right hlam.le (hΔBdd s w)
    have hZPos : 0 < Zfn s := integral_exp_pos hExpπ
    have hLogThresh : Real.log thresh = Real.log (1 / δ) + lam ^ 2 / (8 * (m : ℝ)) := by
      dsimp only [thresh]
      rw [Real.log_mul (one_div_pos.mpr hδ0).ne' (Real.exp_pos _).ne', Real.log_exp]
    have hRhsEq : lam⁻¹ * Real.log thresh =
        Real.log (1 / δ) / lam + lam / (8 * (m : ℝ)) := by
      rw [hLogThresh]
      field_simp [hlam.ne']
    constructor
    · intro hAll
      obtain ⟨hProbQ, hACQ, hKLQ, hAttQ, _⟩ :=
        measure_dv_gibbs_attained π (Δ s) hlam (hΔMeas s) (hΔBdd s)
      let qStar : Measure W := π.tilted (fun w => lam * Δ s w)
      have hIne := hAll qStar hACQ hKLQ
      have hIntRisk : Integrable (fun w => risk D (ℓ w)) qStar :=
        integrable_of_measurable_bounded hRiskMeas fun w => by
          have hR := contPacBayes_risk_mem_Icc D (ℓ w)
            (hMeas.comp (measurable_const.prodMk measurable_id)) (hBound w)
          exact abs_le.mpr ⟨by linarith [hR.1], hR.2⟩
      have hIntEmp : Integrable (fun w => empRisk s (ℓ w)) qStar :=
        integrable_of_measurable_bounded
          (hEmpJointMeas.comp (measurable_id.prodMk measurable_const)) fun w => by
          have hE := contPacBayes_empRisk_mem_Icc hm s (ℓ w) (hBound w)
          exact abs_le.mpr ⟨by linarith [hE.1], hE.2⟩
      have hIntSplit : ∫ w, Δ s w ∂qStar =
          (∫ w, risk D (ℓ w) ∂qStar) - ∫ w, empRisk s (ℓ w) ∂qStar :=
        integral_sub hIntRisk hIntEmp
      have hDvLe : measureDVObjective π (Δ s) lam qStar ≤
          Real.log (1 / δ) / lam + lam / (8 * (m : ℝ)) := by
        unfold measureDVObjective
        rw [hIntSplit]
        have hDivAdd : ((klDiv qStar π).toReal + Real.log (1 / δ)) / lam =
            lam⁻¹ * (klDiv qStar π).toReal + Real.log (1 / δ) / lam := by
          field_simp [hlam.ne']
        linarith
      change measureDVObjective π (Δ s) lam qStar = measureRiskSensitive π (Δ s) lam at hAttQ
      rw [hAttQ] at hDvLe
      unfold measureRiskSensitive at hDvLe
      rw [← hRhsEq] at hDvLe
      have hLogLe : Real.log (Zfn s) ≤ Real.log thresh := by
        have hMul := mul_le_mul_of_nonneg_left hDvLe hlam.le
        field_simp [hlam.ne'] at hMul
        exact hMul
      exact (Real.log_le_log_iff hZPos hThreshPos).mp hLogLe
    · intro hZLe q _ h_ac h_kl
      have hIntRisk : Integrable (fun w => risk D (ℓ w)) q :=
        integrable_of_measurable_bounded hRiskMeas fun w => by
          have hR := contPacBayes_risk_mem_Icc D (ℓ w)
            (hMeas.comp (measurable_const.prodMk measurable_id)) (hBound w)
          exact abs_le.mpr ⟨by linarith [hR.1], hR.2⟩
      have hIntEmp : Integrable (fun w => empRisk s (ℓ w)) q :=
        integrable_of_measurable_bounded
          (hEmpJointMeas.comp (measurable_id.prodMk measurable_const)) fun w => by
          have hE := contPacBayes_empRisk_mem_Icc hm s (ℓ w) (hBound w)
          exact abs_le.mpr ⟨by linarith [hE.1], hE.2⟩
      have hIntΔ : Integrable (Δ s) q := hIntRisk.sub hIntEmp
      have hDv := measure_dvObjective_le_riskSensitive q π (Δ s) hlam h_ac h_kl hIntΔ hExpπ
      have hLogLe : Real.log (Zfn s) ≤ Real.log thresh := Real.log_le_log hZPos hZLe
      have hRsvLe : measureRiskSensitive π (Δ s) lam ≤
          Real.log (1 / δ) / lam + lam / (8 * (m : ℝ)) := by
        unfold measureRiskSensitive
        rw [← hRhsEq]
        exact mul_le_mul_of_nonneg_left hLogLe (inv_nonneg.mpr hlam.le)
      have hIntSplit : ∫ w, Δ s w ∂q =
          (∫ w, risk D (ℓ w) ∂q) - ∫ w, empRisk s (ℓ w) ∂q :=
        integral_sub hIntRisk hIntEmp
      unfold measureDVObjective at hDv
      rw [hIntSplit] at hDv
      have hDivAdd : ((klDiv q π).toReal + Real.log (1 / δ)) / lam =
          lam⁻¹ * (klDiv q π).toReal + Real.log (1 / δ) / lam := by
        field_simp [hlam.ne']
      linarith
  have hZfnMeas : Measurable Zfn :=
    (hGMeas.stronglyMeasurable.integral_prod_left').measurable
  have hGoodMeas : MeasurableSet goodSet := by
    rw [hGoodEq]
    exact measurableSet_le hZfnMeas measurable_const
  have hZfnInt : Integrable Zfn (draws D m) := hGInt.integral_prod_right
  have hExpZfn : ∫ s, Zfn s ∂(draws D m) ≤ Real.exp (lam ^ 2 / (8 * (m : ℝ))) := by
    calc ∫ s, Zfn s ∂(draws D m)
        = ∫ p, Real.exp (lam * Δ p.2 p.1) ∂(π.prod (draws D m)) :=
          (integral_prod_symm _ hGInt).symm
      _ = ∫ w, (∫ s, Real.exp (lam * Δ s w) ∂(draws D m)) ∂π :=
          integral_prod _ hGInt
      _ ≤ ∫ _w, Real.exp (lam ^ 2 / (8 * (m : ℝ))) ∂π := by
          refine integral_mono hGInt.integral_prod_left (integrable_const _) fun w => ?_
          exact (StatisticalLearningBounds.PACBayes.empRisk_neg_centered_mgf_le D hm (ℓ w)
            (hMeas.comp (measurable_const.prodMk measurable_id)) (hBound w) lam).2
      _ = Real.exp (lam ^ 2 / (8 * (m : ℝ))) := by simp [integral_const]
  have hMarkov : thresh * (draws D m).real {s | thresh ≤ Zfn s} ≤
      Real.exp (lam ^ 2 / (8 * (m : ℝ))) :=
    le_trans
      (mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun s => integral_nonneg fun _ => (Real.exp_pos _).le) hZfnInt thresh)
      hExpZfn
  have hBadLe : (draws D m).real {s | thresh ≤ Zfn s} ≤ δ := by
    have hDiv := (le_div_iff₀' hThreshPos).mpr hMarkov
    refine le_trans hDiv (le_of_eq ?_)
    dsimp only [thresh]
    have hexpNe : Real.exp (lam ^ 2 / (8 * (m : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hδ0.ne', hexpNe]
  have hComplSub : goodSetᶜ ⊆ {s : Fin m → Z | thresh ≤ Zfn s} := by
    intro s hs
    rw [Set.mem_compl_iff, hGoodEq, Set.mem_setOf_eq, not_le] at hs
    exact hs.le
  have hComplLe : (draws D m).real goodSetᶜ ≤ δ :=
    le_trans (measureReal_mono hComplSub (measure_ne_top _ _)) hBadLe
  have hComplEq : (draws D m).real goodSetᶜ = 1 - (draws D m).real goodSet :=
    probReal_compl_eq_one_sub hGoodMeas
  linarith

/-! ## 2. KL Tensorization & Closed-Form Gaussian KL Divergence -/

/-- KL divergence is invariant under measurable equivalences `α ≃ᵐ β`. -/
theorem contPacBayes_klDiv_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  haveI : IsProbabilityMeasure (μ.map e) :=
    Measure.isProbabilityMeasure_map e.measurable.aemeasurable
  haveI : IsProbabilityMeasure (ν.map e) :=
    Measure.isProbabilityMeasure_map e.measurable.aemeasurable
  have hMapEq : ∀ (ρ : Measure α),
      Kernel.deterministic (e : α → β) e.measurable ∘ₘ ρ = ρ.map e := fun ρ =>
    Measure.deterministic_comp_eq_map (μ := ρ) e.measurable
  have hSymmEq : ∀ (ρ : Measure α),
      Kernel.deterministic (e.symm : β → α) e.symm.measurable ∘ₘ (ρ.map e) = ρ := fun ρ => by
    rw [Measure.deterministic_comp_eq_map (μ := ρ.map e) e.symm.measurable,
      Measure.map_map e.symm.measurable e.measurable]
    simp
  apply le_antisymm
  · rw [← hMapEq μ, ← hMapEq ν]
    exact measure_klDiv_markovKernel_dpi (Kernel.deterministic (e : α → β) e.measurable) μ ν
  · have hBack := measure_klDiv_markovKernel_dpi
      (Kernel.deterministic (e.symm : β → α) e.symm.measurable) (μ.map e) (ν.map e)
    rwa [hSymmEq μ, hSymmEq ν] at hBack

/-- Product-measure KL tensorization for arbitrary probability measures:
`klDiv (μ.prod μ') (ν.prod ν') = klDiv μ ν + klDiv μ' ν'`. -/
theorem contPacBayes_klDiv_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) (μ' ν' : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] :
    klDiv (μ.prod μ') (ν.prod ν') = klDiv μ ν + klDiv μ' ν' := by
  rw [← Measure.compProd_const (μ := μ) (ν := μ'), ← Measure.compProd_const (μ := ν) (ν := ν'),
    klDiv_compProd_eq_add, Measure.compProd_const, Measure.compProd_const]
  congr 1
  rw [← contPacBayes_klDiv_map_equiv (MeasurableEquiv.prodComm) (μ.prod μ') (μ.prod ν')]
  change klDiv ((μ.prod μ').map Prod.swap) ((μ.prod ν').map Prod.swap) = klDiv μ' ν'
  rw [Measure.prod_swap, Measure.prod_swap,
    ← Measure.compProd_const (μ := μ') (ν := μ), ← Measure.compProd_const (μ := ν') (ν := μ),
    klDiv_compProd_left]

/-- Finite product `Measure.pi` KL tensorization across `Fin d`:
`klDiv (Measure.pi μs) (Measure.pi νs) = ∑ i : Fin d, klDiv (μs i) (νs i)`. -/
theorem contPacBayes_klDiv_pi :
    ∀ (d : ℕ) (X : Fin d → Type*) [∀ i, MeasurableSpace (X i)]
      (μs νs : ∀ i, Measure (X i))
      [∀ i, IsProbabilityMeasure (μs i)] [∀ i, IsProbabilityMeasure (νs i)],
      klDiv (Measure.pi μs) (Measure.pi νs) = ∑ i : Fin d, klDiv (μs i) (νs i)
  | 0, X, _, μs, νs, _, _ => by
    have hEq : Measure.pi μs = Measure.pi νs := by
      ext s _
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have hUniv : s = Set.univ := by
          ext y
          simp only [Set.mem_univ, iff_true]
          have hy : y = x := Subsingleton.elim y x
          rwa [hy]
        rw [hUniv, measure_univ, measure_univ]
    rw [hEq, klDiv_self, Finset.univ_eq_empty, Finset.sum_empty]
  | d + 1, X, _, μs, νs, _, _ => by
    let e := MeasurableEquiv.piFinSuccAbove X 0
    have hmp1 := measurePreserving_piFinSuccAbove μs 0
    have hmp2 := measurePreserving_piFinSuccAbove νs 0
    rw [← contPacBayes_klDiv_map_equiv e (Measure.pi μs) (Measure.pi νs)]
    change klDiv ((Measure.pi μs).map e) ((Measure.pi νs).map e) =
      ∑ i : Fin (d + 1), klDiv (μs i) (νs i)
    rw [hmp1.map_eq, hmp2.map_eq, contPacBayes_klDiv_prod]
    have hIH := contPacBayes_klDiv_pi d (fun j : Fin d => X (Fin.succAbove 0 j))
      (fun j => μs (Fin.succAbove 0 j)) (fun j => νs (Fin.succAbove 0 j))
    rw [hIH]
    simp only [Fin.succAbove_zero]
    exact (Fin.sum_univ_succ fun i => klDiv (μs i) (νs i)).symm

/-- Exact 1D Gaussian KL divergence between `gaussianReal m₁ v₁` and `gaussianReal m₂ v₂`
for positive variances `v₁ ≠ 0`, `v₂ ≠ 0`. -/
theorem contPacBayes_klDiv_gaussianReal (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    klDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) ≠ ⊤ ∧
    (klDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂)).toReal =
      (1 / 2 : ℝ) *
        (Real.log ((v₂ : ℝ) / (v₁ : ℝ)) + (v₁ : ℝ) / (v₂ : ℝ) - 1 +
          (m₁ - m₂) ^ 2 / (v₂ : ℝ)) := by
  have hv₁Pos : (0 : ℝ) < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂Pos : (0 : ℝ) < (v₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have h1 : gaussianReal m₁ v₁ ≪ volume := gaussianReal_absolutelyContinuous m₁ hv₁
  have h2 : gaussianReal m₂ v₂ ≪ volume := gaussianReal_absolutelyContinuous m₂ hv₂
  have h2' : volume ≪ gaussianReal m₂ v₂ := gaussianReal_absolutelyContinuous' m₂ hv₂
  have h12 : gaussianReal m₁ v₁ ≪ gaussianReal m₂ v₂ := h1.trans h2'
  have hrnDiv :
      (gaussianReal m₁ v₁).rnDeriv (gaussianReal m₂ v₂) =ᵐ[gaussianReal m₂ v₂]
        fun x => (gaussianReal m₁ v₁).rnDeriv volume x / (gaussianReal m₂ v₂).rnDeriv volume x :=
    Measure.rnDeriv_eq_div h1 h2
  have hllrAe :
      llr (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =ᵐ[gaussianReal m₁ v₁]
        fun x =>
          (1 / 2 : ℝ) * Real.log ((v₂ : ℝ) / (v₁ : ℝ)) -
            (x - m₁) ^ 2 / (2 * (v₁ : ℝ)) + (x - m₂) ^ 2 / (2 * (v₂ : ℝ)) := by
    filter_upwards [h12 hrnDiv, h1 (rnDeriv_gaussianReal m₁ v₁), h1 (rnDeriv_gaussianReal m₂ v₂)]
      with x hdiv hpdf1 hpdf2
    rw [llr, hdiv, hpdf1, hpdf2]
    have hToReal :
        (gaussianPDF m₁ v₁ x / gaussianPDF m₂ v₂ x).toReal =
          gaussianPDFReal m₁ v₁ x / gaussianPDFReal m₂ v₂ x := by
      rw [ENNReal.toReal_div, toReal_gaussianPDF, toReal_gaussianPDF]
    rw [hToReal]
    have hRatio :
        gaussianPDFReal m₁ v₁ x / gaussianPDFReal m₂ v₂ x =
          Real.sqrt ((v₂ : ℝ) / (v₁ : ℝ)) *
            Real.exp (-(x - m₁) ^ 2 / (2 * (v₁ : ℝ)) + (x - m₂) ^ 2 / (2 * (v₂ : ℝ))) := by
      rw [gaussianPDFReal_def, gaussianPDFReal_def]
      have hSqrtRatio :
          (Real.sqrt (2 * Real.pi * (v₁ : ℝ)))⁻¹ / (Real.sqrt (2 * Real.pi * (v₂ : ℝ)))⁻¹ =
            Real.sqrt ((v₂ : ℝ) / (v₁ : ℝ)) := by
        rw [inv_div_inv, ← Real.sqrt_div (by positivity)]
        congr 1
        have hPi : 2 * Real.pi ≠ 0 := by positivity
        field_simp [hPi, hv₁Pos.ne']
      rw [mul_div_mul_comm, hSqrtRatio, ← Real.exp_sub]
      congr 2
      ring
    rw [hRatio, Real.log_mul (Real.sqrt_pos.mpr (div_pos hv₂Pos hv₁Pos)).ne' (Real.exp_pos _).ne',
      Real.log_sqrt (div_pos hv₂Pos hv₁Pos).le, Real.log_exp]
    ring
  have hMem2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal m₁ v₁) := memLp_id_gaussianReal 2
  have hInt1 : Integrable (fun x : ℝ => x) (gaussianReal m₁ v₁) :=
    hMem2.integrable (by norm_num)
  have hInt2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal m₁ v₁) := by
    simpa [Pi.pow_apply] using hMem2.integrable_sq
  have hIntXm1 : Integrable (fun x : ℝ => x - m₁) (gaussianReal m₁ v₁) :=
    hInt1.sub (integrable_const m₁)
  have hIntSq1 : Integrable (fun x : ℝ => (x - m₁) ^ 2) (gaussianReal m₁ v₁) := by
    have hEq : (fun x : ℝ => (x - m₁) ^ 2) = fun x => x ^ 2 - (2 * m₁) * x + m₁ ^ 2 := by
      funext x; ring
    rw [hEq]
    exact (hInt2.sub (hInt1.const_mul (2 * m₁))).add (integrable_const _)
  have hIntSq2 : Integrable (fun x : ℝ => (x - m₂) ^ 2) (gaussianReal m₁ v₁) := by
    have hEq : (fun x : ℝ => (x - m₂) ^ 2) = fun x => x ^ 2 - (2 * m₂) * x + m₂ ^ 2 := by
      funext x; ring
    rw [hEq]
    exact (hInt2.sub (hInt1.const_mul (2 * m₂))).add (integrable_const _)
  have hIntRhs :
      Integrable (fun x =>
        (1 / 2 : ℝ) * Real.log ((v₂ : ℝ) / (v₁ : ℝ)) -
          (x - m₁) ^ 2 / (2 * (v₁ : ℝ)) + (x - m₂) ^ 2 / (2 * (v₂ : ℝ))) (gaussianReal m₁ v₁) :=
    ((integrable_const _).sub (hIntSq1.div_const (2 * (v₁ : ℝ)))).add
      (hIntSq2.div_const (2 * (v₂ : ℝ)))
  have hIntLLR : Integrable (llr (gaussianReal m₁ v₁) (gaussianReal m₂ v₂)) (gaussianReal m₁ v₁) :=
    hIntRhs.congr hllrAe.symm
  have hKLNeTop : klDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) ≠ ⊤ :=
    klDiv_ne_top h12 hIntLLR
  have hMeanXm1 : ∫ x : ℝ, (x - m₁) ∂(gaussianReal m₁ v₁) = 0 := by
    rw [integral_sub hInt1 (integrable_const m₁), integral_id_gaussianReal, integral_const]
    simp
  have hVar : ∫ x : ℝ, (x - m₁) ^ 2 ∂(gaussianReal m₁ v₁) = (v₁ : ℝ) := by
    have hv := variance_fun_id_gaussianReal (μ := m₁) (v := v₁)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simpa using hv
  have hSq2Int :
      ∫ x : ℝ, (x - m₂) ^ 2 ∂(gaussianReal m₁ v₁) = (v₁ : ℝ) + (m₁ - m₂) ^ 2 := by
    have hIntEq :
        ∫ x : ℝ, (x - m₂) ^ 2 ∂(gaussianReal m₁ v₁) =
          ∫ x : ℝ, (((x - m₁) ^ 2 + (2 * (m₁ - m₂)) * (x - m₁)) + (m₁ - m₂) ^ 2)
            ∂(gaussianReal m₁ v₁) := by
      congr 1
      funext x
      ring
    have hA1 := integral_add (hIntSq1.add (hIntXm1.const_mul (2 * (m₁ - m₂))))
      (integrable_const ((m₁ - m₂) ^ 2))
    have hA2 := integral_add hIntSq1 (hIntXm1.const_mul (2 * (m₁ - m₂)))
    have hSum :
        ∫ x : ℝ, (((x - m₁) ^ 2 + (2 * (m₁ - m₂)) * (x - m₁)) + (m₁ - m₂) ^ 2)
          ∂(gaussianReal m₁ v₁) =
        ((∫ x : ℝ, (x - m₁) ^ 2 ∂(gaussianReal m₁ v₁)) +
          ∫ x : ℝ, (2 * (m₁ - m₂)) * (x - m₁) ∂(gaussianReal m₁ v₁)) +
          ∫ _x : ℝ, (m₁ - m₂) ^ 2 ∂(gaussianReal m₁ v₁) :=
      hA1.trans (congrArg (· + ∫ _x : ℝ, (m₁ - m₂) ^ 2 ∂(gaussianReal m₁ v₁)) hA2)
    rw [hIntEq, hSum, integral_const_mul, hMeanXm1, hVar, integral_const]
    simp
  refine ⟨hKLNeTop, ?_⟩
  rw [toReal_klDiv_of_measure_eq h12 (by simp), integral_congr_ae hllrAe]
  have hSplit1 := integral_add
    ((integrable_const ((1 / 2 : ℝ) * Real.log ((v₂ : ℝ) / (v₁ : ℝ)))).sub
      (hIntSq1.div_const (2 * (v₁ : ℝ))))
    (hIntSq2.div_const (2 * (v₂ : ℝ)))
  have hSplit2 := integral_sub
    (integrable_const ((1 / 2 : ℝ) * Real.log ((v₂ : ℝ) / (v₁ : ℝ))))
    (hIntSq1.div_const (2 * (v₁ : ℝ)))
  have hSplit :
      ∫ x : ℝ,
        ((1 / 2 : ℝ) * Real.log ((v₂ : ℝ) / (v₁ : ℝ)) -
          (x - m₁) ^ 2 / (2 * (v₁ : ℝ)) + (x - m₂) ^ 2 / (2 * (v₂ : ℝ))) ∂(gaussianReal m₁ v₁) =
        (∫ _x : ℝ, (1 / 2 : ℝ) * Real.log ((v₂ : ℝ) / (v₁ : ℝ)) ∂(gaussianReal m₁ v₁)) -
          (∫ x : ℝ, (x - m₁) ^ 2 / (2 * (v₁ : ℝ)) ∂(gaussianReal m₁ v₁)) +
          ∫ x : ℝ, (x - m₂) ^ 2 / (2 * (v₂ : ℝ)) ∂(gaussianReal m₁ v₁) :=
    hSplit1.trans (congrArg (· + ∫ x : ℝ, (x - m₂) ^ 2 / (2 * (v₂ : ℝ)) ∂(gaussianReal m₁ v₁))
      hSplit2)
  rw [hSplit, integral_const, integral_div, integral_div, hVar, hSq2Int]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  field_simp [hv₁Pos.ne', hv₂Pos.ne']
  ring

/-- **Closed-Form Multidimensional Gaussian KL Divergence (`contPacBayes_gaussian_kl_closed_form`):**
For `w, w₀ : Fin d → ℝ` and `0 < σ`, letting `v := ⟨σ ^ 2, sq_nonneg σ⟩`:
`klDiv (Measure.pi fun i => gaussianReal (w i) v) (Measure.pi fun i => gaussianReal (w₀ i) v) ≠ ⊤`
and its real value equals `(1 / (2 * σ ^ 2)) * ∑ i : Fin d, (w i - w₀ i) ^ 2`. -/
theorem contPacBayes_gaussian_kl_closed_form {d : ℕ} (w w₀ : Fin d → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let q := Measure.pi fun i : Fin d => gaussianReal (w i) v
    let p := Measure.pi fun i : Fin d => gaussianReal (w₀ i) v
    klDiv q p ≠ ⊤ ∧
    klDiv q p = ENNReal.ofReal ((1 / (2 * σ ^ 2)) * ∑ i : Fin d, (w i - w₀ i) ^ 2) ∧
    (klDiv q p).toReal = (1 / (2 * σ ^ 2)) * ∑ i : Fin d, (w i - w₀ i) ^ 2 := by
  intro v q p
  have hvNe : v ≠ 0 := by
    intro h0
    have hVal : σ ^ 2 = 0 := by
      have hv0 : (v : ℝ) = (0 : ℝ) := by simp [h0]
      exact hv0
    exact (sq_pos_of_pos hσ).ne' hVal
  have h1D : ∀ i : Fin d,
      klDiv (gaussianReal (w i) v) (gaussianReal (w₀ i) v) =
        ENNReal.ofReal ((1 / (2 * σ ^ 2)) * (w i - w₀ i) ^ 2) := by
    intro i
    obtain ⟨hNeTop, hReal⟩ := contPacBayes_klDiv_gaussianReal (w i) (w₀ i) hvNe hvNe
    have hvEq : (v : ℝ) = σ ^ 2 := rfl
    rw [hvEq, div_self (sq_pos_of_pos hσ).ne', Real.log_one] at hReal
    have hEqReal : (klDiv (gaussianReal (w i) v) (gaussianReal (w₀ i) v)).toReal =
        (1 / (2 * σ ^ 2)) * (w i - w₀ i) ^ 2 := by
      rw [hReal]
      ring
    rw [← ENNReal.ofReal_toReal hNeTop, hEqReal]
  have hSum :
      klDiv q p = ENNReal.ofReal ((1 / (2 * σ ^ 2)) * ∑ i : Fin d, (w i - w₀ i) ^ 2) := by
    change klDiv (Measure.pi fun i => gaussianReal (w i) v)
      (Measure.pi fun i => gaussianReal (w₀ i) v) = _
    rw [contPacBayes_klDiv_pi d (fun _ => ℝ) (fun i => gaussianReal (w i) v)
      (fun i => gaussianReal (w₀ i) v)]
    simp_rw [h1D]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), ← Finset.mul_sum]
  refine ⟨?_, hSum, ?_⟩
  · rw [hSum]
    exact ENNReal.ofReal_ne_top
  · rw [hSum, ENNReal.toReal_ofReal (by positivity)]

/-! ## 3. Deep Feedforward Network Perturbation Bound -/

/-- `k`-layer feedforward network evaluation with layer operators `W l` and activations `φ l`. -/
noncomputable def contPacBayes_feedforward {E : ℕ → Type*}
    [∀ l, NormedAddCommGroup (E l)] [∀ l, NormedSpace ℝ (E l)]
    (φ : (l : ℕ) → E (l + 1) → E (l + 1))
    (W : (l : ℕ) → (E l →L[ℝ] E (l + 1))) :
    (k : ℕ) → E 0 → E k
  | 0, x => x
  | k + 1, x => φ k (W k (contPacBayes_feedforward φ W k x))

/-- Norm propagation bound through `k` `1`-Lipschitz zero-preserving layers:
`‖f_W^k(x)‖ ≤ (∏ l ∈ Finset.range k, s l) * ‖x‖`. -/
theorem contPacBayes_feedforward_norm_le {E : ℕ → Type*}
    [∀ l, NormedAddCommGroup (E l)] [∀ l, NormedSpace ℝ (E l)]
    (φ : (l : ℕ) → E (l + 1) → E (l + 1))
    (hLip : ∀ l y₁ y₂, ‖φ l y₁ - φ l y₂‖ ≤ ‖y₁ - y₂‖)
    (hZero : ∀ l, φ l 0 = 0)
    (W : (l : ℕ) → (E l →L[ℝ] E (l + 1)))
    (s : ℕ → ℝ) (hs0 : ∀ l, 0 ≤ s l) :
    ∀ (k : ℕ), (∀ l < k, ‖W l‖ ≤ s l) → ∀ (x : E 0),
      ‖contPacBayes_feedforward φ W k x‖ ≤ (∏ l ∈ Finset.range k, s l) * ‖x‖
  | 0, _, x => by simp [contPacBayes_feedforward]
  | k + 1, hW, x => by
    have hWk : ‖W k‖ ≤ s k := hW k (Nat.lt_succ_self k)
    have hIH := contPacBayes_feedforward_norm_le φ hLip hZero W s hs0 k
      (fun l hl => hW l (Nat.lt_succ_of_lt hl)) x
    change ‖φ k (W k (contPacBayes_feedforward φ W k x))‖ ≤ _
    have hAct : ‖φ k (W k (contPacBayes_feedforward φ W k x))‖ ≤
        ‖W k (contPacBayes_feedforward φ W k x)‖ := by
      simpa [hZero k] using hLip k (W k (contPacBayes_feedforward φ W k x)) 0
    have hOp : ‖W k (contPacBayes_feedforward φ W k x)‖ ≤
        s k * ‖contPacBayes_feedforward φ W k x‖ :=
      (W k).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right hWk (norm_nonneg _))
    calc ‖φ k (W k (contPacBayes_feedforward φ W k x))‖
        ≤ s k * ‖contPacBayes_feedforward φ W k x‖ := hAct.trans hOp
      _ ≤ s k * ((∏ l ∈ Finset.range k, s l) * ‖x‖) :=
          mul_le_mul_of_nonneg_left hIH (hs0 k)
      _ = (∏ l ∈ Finset.range (k + 1), s l) * ‖x‖ := by
          rw [Finset.prod_range_succ]
          ring

/-- Exact telescoping product-difference bound for `k`-layer feedforward network perturbations. -/
theorem contPacBayes_feedforward_diff_le_prod {E : ℕ → Type*}
    [∀ l, NormedAddCommGroup (E l)] [∀ l, NormedSpace ℝ (E l)]
    (φ : (l : ℕ) → E (l + 1) → E (l + 1))
    (hLip : ∀ l y₁ y₂, ‖φ l y₁ - φ l y₂‖ ≤ ‖y₁ - y₂‖)
    (hZero : ∀ l, φ l 0 = 0)
    (W U : (l : ℕ) → (E l →L[ℝ] E (l + 1)))
    (s u : ℕ → ℝ) (hs0 : ∀ l, 0 ≤ s l) (hu0 : ∀ l, 0 ≤ u l) :
    ∀ (k : ℕ), (∀ l < k, ‖W l‖ ≤ s l) → (∀ l < k, ‖U l‖ ≤ u l) → ∀ (x : E 0),
      ‖contPacBayes_feedforward φ (fun l => W l + U l) k x -
          contPacBayes_feedforward φ W k x‖ ≤
        ((∏ l ∈ Finset.range k, (s l + u l)) - ∏ l ∈ Finset.range k, s l) * ‖x‖
  | 0, _, _, x => by simp [contPacBayes_feedforward]
  | k + 1, hW, hU, x => by
    have hWk : ‖W k‖ ≤ s k := hW k (Nat.lt_succ_self k)
    have hUk : ‖U k‖ ≤ u k := hU k (Nat.lt_succ_self k)
    have hIH := contPacBayes_feedforward_diff_le_prod φ hLip hZero W U s u hs0 hu0 k
      (fun l hl => hW l (Nat.lt_succ_of_lt hl)) (fun l hl => hU l (Nat.lt_succ_of_lt hl)) x
    have hNormW := contPacBayes_feedforward_norm_le φ hLip hZero W s hs0 k
      (fun l hl => hW l (Nat.lt_succ_of_lt hl)) x
    let yPert := contPacBayes_feedforward φ (fun l => W l + U l) k x
    let yBase := contPacBayes_feedforward φ W k x
    change ‖φ k ((W k + U k) yPert) - φ k (W k yBase)‖ ≤ _
    have hSplit : (W k + U k) yPert - W k yBase = (W k + U k) (yPert - yBase) + U k yBase := by
      simp only [ContinuousLinearMap.add_apply, map_sub]
      abel
    have hStep1 : ‖φ k ((W k + U k) yPert) - φ k (W k yBase)‖ ≤
        ‖(W k + U k) (yPert - yBase)‖ + ‖U k yBase‖ := by
      refine (hLip k _ _).trans ?_
      rw [hSplit]
      exact norm_add_le _ _
    have hWUNorm : ‖W k + U k‖ ≤ s k + u k :=
      (norm_add_le (W k) (U k)).trans (add_le_add hWk hUk)
    have hTerm1 : ‖(W k + U k) (yPert - yBase)‖ ≤ (s k + u k) * ‖yPert - yBase‖ :=
      (W k + U k).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right hWUNorm (norm_nonneg _))
    have hTerm2 : ‖U k yBase‖ ≤ u k * ‖yBase‖ :=
      (U k).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right hUk (norm_nonneg _))
    have hSumProd :
        (s k + u k) * (((∏ l ∈ Finset.range k, (s l + u l)) - ∏ l ∈ Finset.range k, s l) * ‖x‖) +
            u k * ((∏ l ∈ Finset.range k, s l) * ‖x‖) =
          ((∏ l ∈ Finset.range (k + 1), (s l + u l)) - ∏ l ∈ Finset.range (k + 1), s l) * ‖x‖ := by
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      ring
    calc ‖φ k ((W k + U k) yPert) - φ k (W k yBase)‖
        ≤ (s k + u k) * ‖yPert - yBase‖ + u k * ‖yBase‖ := hStep1.trans (add_le_add hTerm1 hTerm2)
      _ ≤ (s k + u k) * (((∏ l ∈ Finset.range k, (s l + u l)) -
              ∏ l ∈ Finset.range k, s l) * ‖x‖) +
            u k * ((∏ l ∈ Finset.range k, s l) * ‖x‖) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hIH (add_nonneg (hs0 k) (hu0 k)))
            (mul_le_mul_of_nonneg_left hNormW (hu0 k))
      _ = ((∏ l ∈ Finset.range (k + 1), (s l + u l)) - ∏ l ∈ Finset.range (k + 1), s l) * ‖x‖ :=
          hSumProd

/-- **Deep Feedforward Layer Perturbation Bound (`contPacBayes_deep_layer_perturbation_bound`):**
For `L` layers with `1`-Lipschitz zero-preserving activations, positive spectral bounds `0 < s l`,
perturbation bounds `0 ≤ u l`, and total relative perturbation `∑ l ∈ Finset.range L, u l / s l ≤ 1`:
`‖f_{W+U}(x) - f_W(x)‖ ≤ Real.exp 1 * ‖x‖ * (∏ l ∈ Finset.range L, s l) * ∑ l ∈ Finset.range L, u l / s l`. -/
theorem contPacBayes_deep_layer_perturbation_bound {E : ℕ → Type*}
    [∀ l, NormedAddCommGroup (E l)] [∀ l, NormedSpace ℝ (E l)]
    (φ : (l : ℕ) → E (l + 1) → E (l + 1))
    (hLip : ∀ l y₁ y₂, ‖φ l y₁ - φ l y₂‖ ≤ ‖y₁ - y₂‖)
    (hZero : ∀ l, φ l 0 = 0)
    (W U : (l : ℕ) → (E l →L[ℝ] E (l + 1)))
    (L : ℕ) (s u : ℕ → ℝ) (hsPos : ∀ l, 0 < s l) (hu0 : ∀ l, 0 ≤ u l)
    (hW : ∀ l < L, ‖W l‖ ≤ s l) (hU : ∀ l < L, ‖U l‖ ≤ u l)
    (hRelSum : ∑ l ∈ Finset.range L, u l / s l ≤ 1) (x : E 0) :
    ‖contPacBayes_feedforward φ (fun l => W l + U l) L x -
        contPacBayes_feedforward φ W L x‖ ≤
      Real.exp 1 * ‖x‖ * (∏ l ∈ Finset.range L, s l) *
        ∑ l ∈ Finset.range L, u l / s l := by
  have hExact := contPacBayes_feedforward_diff_le_prod φ hLip hZero W U s u
    (fun l => (hsPos l).le) hu0 L hW hU x
  have hProdPos : 0 < ∏ l ∈ Finset.range L, s l :=
    Finset.prod_pos fun l _ => hsPos l
  have hProdFact :
      (∏ l ∈ Finset.range L, (s l + u l)) - ∏ l ∈ Finset.range L, s l =
        (∏ l ∈ Finset.range L, s l) * ((∏ l ∈ Finset.range L, (1 + u l / s l)) - 1) := by
    have hMul : ∏ l ∈ Finset.range L, (s l + u l) =
        (∏ l ∈ Finset.range L, s l) * ∏ l ∈ Finset.range L, (1 + u l / s l) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      have hsNe := (hsPos l).ne'
      field_simp [hsNe]
    rw [hMul]
    ring
  have hProdExp :
      ∏ l ∈ Finset.range L, (1 + u l / s l) ≤ Real.exp (∑ l ∈ Finset.range L, u l / s l) := by
    calc ∏ l ∈ Finset.range L, (1 + u l / s l)
        ≤ ∏ l ∈ Finset.range L, Real.exp (u l / s l) := by
          refine Finset.prod_le_prod (fun l _ => add_nonneg zero_le_one
            (div_nonneg (hu0 l) (hsPos l).le)) fun l _ => ?_
          linarith [Real.add_one_le_exp (u l / s l)]
      _ = Real.exp (∑ l ∈ Finset.range L, u l / s l) := (Real.exp_sum _ _).symm
  let t : ℝ := ∑ l ∈ Finset.range L, u l / s l
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun l _ => div_nonneg (hu0 l) (hsPos l).le
  have hExpConv : Real.exp t ≤ (1 - t) * Real.exp 0 + t * Real.exp 1 := by
    have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (sub_nonneg.mpr hRelSum) ht0 (by ring)
    simpa [smul_eq_mul] using hc
  have hExpLin : Real.exp t - 1 ≤ Real.exp 1 * t := by
    rw [Real.exp_zero] at hExpConv
    nlinarith [ht0]
  have hDiffBound :
      (∏ l ∈ Finset.range L, (s l + u l)) - ∏ l ∈ Finset.range L, s l ≤
        (∏ l ∈ Finset.range L, s l) * (Real.exp 1 * t) := by
    rw [hProdFact]
    refine mul_le_mul_of_nonneg_left ?_ hProdPos.le
    linarith [hProdExp, hExpLin]
  calc ‖contPacBayes_feedforward φ (fun l => W l + U l) L x -
          contPacBayes_feedforward φ W L x‖
      ≤ ((∏ l ∈ Finset.range L, (s l + u l)) - ∏ l ∈ Finset.range L, s l) * ‖x‖ := hExact
    _ ≤ ((∏ l ∈ Finset.range L, s l) * (Real.exp 1 * t)) * ‖x‖ :=
        mul_le_mul_of_nonneg_right hDiffBound (norm_nonneg x)
    _ = Real.exp 1 * ‖x‖ * (∏ l ∈ Finset.range L, s l) * t := by ring

/-! ## 4. Finite-Width Spectral-Norm Margin Generalization (NBS 2018) -/

/-- Continuous linear map on `EuclideanSpace ℝ` induced by an `n × k` real matrix. -/
noncomputable def contPacBayes_matCLM {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i => ∑ j : Fin k, M i j * v j)
      map_add' := fun u v => by
        apply WithLp.ofLp_injective 2
        ext i
        simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun c u => by
        apply WithLp.ofLp_injective 2
        ext i
        simp [Finset.mul_sum, mul_left_comm] }

theorem contPacBayes_matCLM_apply {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ)
    (v : EuclideanSpace ℝ (Fin k)) (i : Fin n) :
    (contPacBayes_matCLM M v) i = ∑ j : Fin k, M i j * v j :=
  rfl

theorem contPacBayes_matCLM_add {n k : ℕ} (M N : Matrix (Fin n) (Fin k) ℝ) :
    contPacBayes_matCLM (M + N) = contPacBayes_matCLM M + contPacBayes_matCLM N := by
  ext v i
  simp [contPacBayes_matCLM_apply, Finset.sum_add_distrib, add_mul]

/-- Operator norm of `contPacBayes_matCLM M` is bounded by the Frobenius norm `√(∑ i, ∑ j, (M i j)^2)`. -/
theorem contPacBayes_matCLM_opNorm_le_frob {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) :
    ‖contPacBayes_matCLM M‖ ≤ Real.sqrt (∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  have hSq : ‖contPacBayes_matCLM M v‖ ^ 2 ≤
      (∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 2) * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin n, ((contPacBayes_matCLM M v) i) ^ 2
        = ∑ i : Fin n, (∑ j : Fin k, M i j * v j) ^ 2 := rfl
      _ ≤ ∑ i : Fin n, (∑ j : Fin k, (M i j) ^ 2) * (∑ j : Fin k, (v j) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) (fun j => v j)
      _ = (∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 2) * ∑ j : Fin k, (v j) ^ 2 :=
          (Finset.sum_mul _ _ _).symm
  have hProdSq :
      (Real.sqrt (∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 2) * ‖v‖) ^ 2 =
        (∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 2) * ‖v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)]
  have hNonneg : 0 ≤ Real.sqrt (∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 2) * ‖v‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) hNonneg).mp (hSq.trans_eq hProdSq.symm)

/-- Layer operator extracted from flat weight vector `w : Fin D → ℝ` using coordinate map `coord`. -/
noncomputable def contPacBayes_layerOp {D : ℕ} (dims : ℕ → ℕ)
    (coord : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → Fin D)
    (w : Fin D → ℝ) (l : ℕ) :
    EuclideanSpace ℝ (Fin (dims l)) →L[ℝ] EuclideanSpace ℝ (Fin (dims (l + 1))) :=
  contPacBayes_matCLM (Matrix.of fun i j => w (coord l i j))

theorem contPacBayes_layerOp_add {D : ℕ} (dims : ℕ → ℕ)
    (coord : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → Fin D)
    (w u : Fin D → ℝ) (l : ℕ) :
    contPacBayes_layerOp dims coord (fun k => w k + u k) l =
      contPacBayes_layerOp dims coord w l + contPacBayes_layerOp dims coord u l := by
  unfold contPacBayes_layerOp
  rw [← contPacBayes_matCLM_add]
  rfl

/-- Joint continuity of `(w, x) ↦ contPacBayes_feedforward φ (contPacBayes_layerOp dims coord w) k x`
when every activation `φ l` is `1`-Lipschitz. -/
theorem contPacBayes_feedforward_continuous {D : ℕ} (dims : ℕ → ℕ)
    (coord : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → Fin D)
    (φ : (l : ℕ) → EuclideanSpace ℝ (Fin (dims (l + 1))) → EuclideanSpace ℝ (Fin (dims (l + 1))))
    (hLip : ∀ l y₁ y₂, ‖φ l y₁ - φ l y₂‖ ≤ ‖y₁ - y₂‖) :
    ∀ k : ℕ, Continuous (fun p : (Fin D → ℝ) × EuclideanSpace ℝ (Fin (dims 0)) =>
      contPacBayes_feedforward φ (contPacBayes_layerOp dims coord p.1) k p.2)
  | 0 => continuous_snd
  | k + 1 => by
    have hIH := contPacBayes_feedforward_continuous dims coord φ hLip k
    have hPhiCont : Continuous (φ k) := by
      refine Metric.continuous_iff.mpr fun y ε hε => ⟨ε, hε, fun y' hy' => ?_⟩
      rw [dist_eq_norm] at hy' ⊢
      exact (hLip k y' y).trans_lt hy'
    have hMatCont : Continuous (fun p : (Fin D → ℝ) × EuclideanSpace ℝ (Fin (dims 0)) =>
        contPacBayes_layerOp dims coord p.1 k
          (contPacBayes_feedforward φ (contPacBayes_layerOp dims coord p.1) k p.2)) := by
      change Continuous (fun p : (Fin D → ℝ) × EuclideanSpace ℝ (Fin (dims 0)) =>
        WithLp.toLp 2 (fun i : Fin (dims (k + 1)) =>
          ∑ j : Fin (dims k),
            p.1 (coord k i j) *
              (contPacBayes_feedforward φ (contPacBayes_layerOp dims coord p.1) k p.2) j))
      refine (PiLp.continuous_toLp 2 (fun _ : Fin (dims (k + 1)) => ℝ)).comp ?_
      refine continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ => ?_
      exact ((continuous_apply (coord k i j)).comp continuous_fst).mul
        ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin (dims k) => ℝ)).comp hIH))
    exact hPhiCont.comp hMatCont

/-- Zero-one classification loss induced by a margin function `marginOf`. -/
noncomputable def contPacBayes_zeroOneLoss {D : ℕ} {Y : Type*} (dims : ℕ → ℕ)
    (coord : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → Fin D)
    (φ : (l : ℕ) → EuclideanSpace ℝ (Fin (dims (l + 1))) → EuclideanSpace ℝ (Fin (dims (l + 1))))
    (L : ℕ) (marginOf : EuclideanSpace ℝ (Fin (dims L)) → Y → ℝ)
    (w : Fin D → ℝ) (z : EuclideanSpace ℝ (Fin (dims 0)) × Y) : ℝ :=
  if marginOf (contPacBayes_feedforward φ (contPacBayes_layerOp dims coord w) L z.1) z.2 ≤ 0
  then 1 else 0

/-- `γ`-margin classification loss induced by `marginOf`. -/
noncomputable def contPacBayes_marginLoss {D : ℕ} {Y : Type*} (dims : ℕ → ℕ)
    (coord : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → Fin D)
    (φ : (l : ℕ) → EuclideanSpace ℝ (Fin (dims (l + 1))) → EuclideanSpace ℝ (Fin (dims (l + 1))))
    (L : ℕ) (marginOf : EuclideanSpace ℝ (Fin (dims L)) → Y → ℝ)
    (γ : ℝ) (w : Fin D → ℝ) (z : EuclideanSpace ℝ (Fin (dims 0)) × Y) : ℝ :=
  if marginOf (contPacBayes_feedforward φ (contPacBayes_layerOp dims coord w) L z.1) z.2 ≤ γ
  then 1 else 0

theorem contPacBayes_gaussian_cube_coord_tail {D : ℕ} (v : ℝ≥0) {t : ℝ} (ht : 0 ≤ t)
    (k : Fin D) :
    (Measure.pi fun _ : Fin D => gaussianReal 0 v).real
        ({u : Fin D → ℝ | t ≤ u k} ∪ {u : Fin D → ℝ | u k ≤ -t}) ≤
      2 * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
  let Q0 : Measure (Fin D → ℝ) := Measure.pi fun _ : Fin D => gaussianReal 0 v
  have he := measurePreserving_eval (fun _ : Fin D => gaussianReal 0 v) k
  have hUp : Q0 {u : Fin D → ℝ | t ≤ u k} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * (v : ℝ)))) := by
    have hMap : Q0.map (Function.eval k) = gaussianReal 0 v := he.map_eq
    have hPre : {u : Fin D → ℝ | t ≤ u k} = Function.eval k ⁻¹' Set.Ici t := rfl
    rw [hPre, ← Measure.map_apply he.measurable measurableSet_Ici, hMap]
    exact gaussianReal_upper_tail_le v ht
  have hLo : Q0 {u : Fin D → ℝ | u k ≤ -t} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * (v : ℝ)))) := by
    have hMap : Q0.map (Function.eval k) = gaussianReal 0 v := he.map_eq
    have hPre : {u : Fin D → ℝ | u k ≤ -t} = Function.eval k ⁻¹' Set.Iic (-t) := rfl
    rw [hPre, ← Measure.map_apply he.measurable measurableSet_Iic, hMap]
    exact gaussianReal_lower_tail_le v ht
  have hUpR : Q0.real {u : Fin D → ℝ | t ≤ u k} ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hUp
  have hLoR : Q0.real {u : Fin D → ℝ | u k ≤ -t} ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hLo
  calc Q0.real ({u : Fin D → ℝ | t ≤ u k} ∪ {u : Fin D → ℝ | u k ≤ -t})
      ≤ Q0.real {u : Fin D → ℝ | t ≤ u k} + Q0.real {u : Fin D → ℝ | u k ≤ -t} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) + Real.exp (-t ^ 2 / (2 * (v : ℝ))) :=
        add_le_add hUpR hLoR
    _ = 2 * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := (two_mul _).symm

theorem contPacBayes_gaussian_cube_tail_of_nnreal {D : ℕ} (v : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin D => gaussianReal 0 v).real
        {u : Fin D → ℝ | ∀ k : Fin D, |u k| ≤ t}ᶜ ≤
      2 * (D : ℝ) * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
  let Q0 : Measure (Fin D → ℝ) := Measure.pi fun _ : Fin D => gaussianReal 0 v
  let E : Set (Fin D → ℝ) := {u : Fin D → ℝ | ∀ k : Fin D, |u k| ≤ t}
  have hSub : Eᶜ ⊆ ⋃ k : Fin D, ({u : Fin D → ℝ | t ≤ u k} ∪ {u : Fin D → ℝ | u k ≤ -t}) := by
    intro u hu
    obtain ⟨k, hk⟩ := not_forall.mp hu
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    rcases le_abs.mp (lt_of_not_ge hk).le with hPos | hNeg
    · exact Or.inl hPos
    · exact Or.inr (le_neg.mp hNeg)
  calc Q0.real Eᶜ
      ≤ Q0.real (⋃ k : Fin D, ({u : Fin D → ℝ | t ≤ u k} ∪ {u : Fin D → ℝ | u k ≤ -t})) :=
        measureReal_mono hSub (measure_ne_top Q0 _)
    _ ≤ ∑ k : Fin D,
          Q0.real ({u : Fin D → ℝ | t ≤ u k} ∪ {u : Fin D → ℝ | u k ≤ -t}) :=
        measureReal_iUnion_fintype_le
          (fun k : Fin D => {u : Fin D → ℝ | t ≤ u k} ∪ {u : Fin D → ℝ | u k ≤ -t})
    _ ≤ ∑ _k : Fin D, 2 * Real.exp (-t ^ 2 / (2 * (v : ℝ))) :=
        Finset.sum_le_sum fun k _ => contPacBayes_gaussian_cube_coord_tail v ht k
    _ = 2 * (D : ℝ) * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem contPacBayes_gaussian_cube_tail {D : ℕ} {σ t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin D => gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real
        {u : Fin D → ℝ | ∀ k : Fin D, |u k| ≤ t}ᶜ ≤
      2 * (D : ℝ) * Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
  contPacBayes_gaussian_cube_tail_of_nnreal ⟨σ ^ 2, sq_nonneg σ⟩ ht

theorem contPacBayes_spectral_pert_margin_le {D L : ℕ} {Y : Type*}
    (dims : ℕ → ℕ) (coord : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → Fin D)
    (φ : (l : ℕ) → EuclideanSpace ℝ (Fin (dims (l + 1))) → EuclideanSpace ℝ (Fin (dims (l + 1))))
    (hLip : ∀ l y₁ y₂, ‖φ l y₁ - φ l y₂‖ ≤ ‖y₁ - y₂‖)
    (hZero : ∀ l, φ l 0 = 0)
    (marginOf : EuclideanSpace ℝ (Fin (dims L)) → Y → ℝ)
    (hMarginLip : ∀ y₁ y₂ lab, |marginOf y₁ lab - marginOf y₂ lab| ≤ ‖y₁ - y₂‖)
    {B_X : ℝ} (hDataBdd : ∀ z : EuclideanSpace ℝ (Fin (dims 0)) × Y, ‖z.1‖ ≤ B_X)
    (s : ℕ → ℝ) (hsPos : ∀ l, 0 < s l) {t γ : ℝ} (ht : 0 ≤ t)
    (hRelSum : ∑ l ∈ Finset.range L, Real.sqrt ((dims (l + 1) : ℝ) * dims l) * t / s l ≤ 1)
    (hPertMargin : Real.exp 1 * B_X * (∏ l ∈ Finset.range L, s l) *
        (∑ l ∈ Finset.range L, Real.sqrt ((dims (l + 1) : ℝ) * dims l) * t / s l) ≤ γ / 2)
    {w u : Fin D → ℝ} (hWSpec : ∀ l < L, ‖contPacBayes_layerOp dims coord w l‖ ≤ s l)
    (hu : ∀ i : Fin D, |u i| ≤ t) (z : EuclideanSpace ℝ (Fin (dims 0)) × Y) :
    |marginOf (contPacBayes_feedforward φ (contPacBayes_layerOp dims coord (fun k => w k + u k)) L z.1)
        z.2 -
      marginOf (contPacBayes_feedforward φ (contPacBayes_layerOp dims coord w) L z.1) z.2| ≤
      γ / 2 := by
  have hUOp : ∀ l < L, ‖contPacBayes_layerOp dims coord u l‖ ≤
      Real.sqrt ((dims (l + 1) : ℝ) * dims l) * t := by
    intro l _
    have hFrob := contPacBayes_matCLM_opNorm_le_frob (Matrix.of fun i j => u (coord l i j))
    refine hFrob.trans ?_
    have hSumSq : ∑ i : Fin (dims (l + 1)), ∑ j : Fin (dims l), (u (coord l i j)) ^ 2 ≤
        ((dims (l + 1) : ℝ) * dims l) * t ^ 2 := by
      calc ∑ i : Fin (dims (l + 1)), ∑ j : Fin (dims l), (u (coord l i j)) ^ 2
          ≤ ∑ _i : Fin (dims (l + 1)), ∑ _j : Fin (dims l), t ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have hAbs : |u (coord l i j)| ≤ t := hu (coord l i j)
            simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (u (coord l i j))]) hAbs
        _ = ((dims (l + 1) : ℝ) * dims l) * t ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    calc Real.sqrt (∑ i : Fin (dims (l + 1)), ∑ j : Fin (dims l), (u (coord l i j)) ^ 2)
        ≤ Real.sqrt (((dims (l + 1) : ℝ) * dims l) * t ^ 2) := Real.sqrt_le_sqrt hSumSq
      _ = Real.sqrt ((dims (l + 1) : ℝ) * dims l) * t := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ht]
  have hLayerEq : (fun l => contPacBayes_layerOp dims coord w l + contPacBayes_layerOp dims coord u l) =
      contPacBayes_layerOp dims coord (fun k => w k + u k) := by
    funext l
    exact (contPacBayes_layerOp_add dims coord w u l).symm
  have hNetPert := contPacBayes_deep_layer_perturbation_bound φ hLip hZero
    (contPacBayes_layerOp dims coord w) (contPacBayes_layerOp dims coord u) L s
    (fun l => Real.sqrt ((dims (l + 1) : ℝ) * dims l) * t) hsPos
    (fun l => mul_nonneg (Real.sqrt_nonneg _) ht) hWSpec hUOp hRelSum z.1
  rw [hLayerEq] at hNetPert
  have hLipM := hMarginLip
    (contPacBayes_feedforward φ (contPacBayes_layerOp dims coord (fun k => w k + u k)) L z.1)
    (contPacBayes_feedforward φ (contPacBayes_layerOp dims coord w) L z.1) z.2
  have hProdNN : 0 ≤ ∏ l ∈ Finset.range L, s l :=
    Finset.prod_nonneg fun l _ => (hsPos l).le
  have hSumNN : 0 ≤ ∑ l ∈ Finset.range L, Real.sqrt ((dims (l + 1) : ℝ) * dims l) * t / s l :=
    Finset.sum_nonneg fun l _ => div_nonneg (mul_nonneg (Real.sqrt_nonneg _) ht) (hsPos l).le
  have hStep : Real.exp 1 * ‖z.1‖ ≤ Real.exp 1 * B_X :=
    mul_le_mul_of_nonneg_left (hDataBdd z) (Real.exp_pos 1).le
  have hBXMul : Real.exp 1 * ‖z.1‖ * (∏ l ∈ Finset.range L, s l) *
      (∑ l ∈ Finset.range L, Real.sqrt ((dims (l + 1) : ℝ) * dims l) * t / s l) ≤ γ / 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hStep hProdNN) hSumNN).trans
      hPertMargin
  exact hLipM.trans (hNetPert.trans hBXMul)

theorem contPacBayes_spectral_risk_pointwise {D L : ℕ} {Y : Type*} [MeasurableSpace Y]
    (dims : ℕ → ℕ) (coord : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → Fin D)
    (φ : (l : ℕ) → EuclideanSpace ℝ (Fin (dims (l + 1))) → EuclideanSpace ℝ (Fin (dims (l + 1))))
    (marginOf : EuclideanSpace ℝ (Fin (dims L)) → Y → ℝ)
    (D_data : Measure (EuclideanSpace ℝ (Fin (dims 0)) × Y)) [IsProbabilityMeasure D_data]
    {t γ : ℝ} {w u : Fin D → ℝ}
    (hZeroMeas : Measurable (contPacBayes_zeroOneLoss dims coord φ L marginOf w))
    (hPertMeas : Measurable (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) (fun k => w k + u k)))
    (hZeroBound : ∀ z, contPacBayes_zeroOneLoss dims coord φ L marginOf w z ∈ Set.Icc (0 : ℝ) 1)
    (hPertBound : ∀ z, contPacBayes_marginLoss dims coord φ L marginOf (γ / 2)
        (fun k => w k + u k) z ∈ Set.Icc (0 : ℝ) 1)
    (hPert : (∀ i : Fin D, |u i| ≤ t) → ∀ z : EuclideanSpace ℝ (Fin (dims 0)) × Y,
        |marginOf (contPacBayes_feedforward φ (contPacBayes_layerOp dims coord (fun k => w k + u k)) L z.1)
            z.2 -
          marginOf (contPacBayes_feedforward φ (contPacBayes_layerOp dims coord w) L z.1) z.2| ≤
          γ / 2) :
    risk D_data (contPacBayes_zeroOneLoss dims coord φ L marginOf w) ≤
      risk D_data (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) (fun k => w k + u k)) +
        {v : Fin D → ℝ | ∀ i : Fin D, |v i| ≤ t}ᶜ.indicator (fun _ => (1 : ℝ)) u := by
  let goodPert : Set (Fin D → ℝ) := {v : Fin D → ℝ | ∀ i : Fin D, |v i| ≤ t}
  by_cases hu : u ∈ goodPert
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hu), add_zero]
    have hLe : ∀ z : EuclideanSpace ℝ (Fin (dims 0)) × Y,
        contPacBayes_zeroOneLoss dims coord φ L marginOf w z ≤
          contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) (fun k => w k + u k) z := by
      intro z
      dsimp only [contPacBayes_zeroOneLoss, contPacBayes_marginLoss]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso
        have hDiff := (abs_le.mp (hPert hu z)).2
        exact absurd (le_trans (sub_le_iff_le_add.mp hDiff) (add_le_of_nonpos_right h1)) h2
      · exact zero_le_one
      · exact le_rfl
    have hInt1 : Integrable (contPacBayes_zeroOneLoss dims coord φ L marginOf w) D_data :=
      integrable_of_measurable_bounded hZeroMeas
        fun z => abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans (hZeroBound z).1, (hZeroBound z).2⟩
    have hInt2 : Integrable
        (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) (fun k => w k + u k)) D_data :=
      integrable_of_measurable_bounded hPertMeas
        fun z => abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans (hPertBound z).1, (hPertBound z).2⟩
    exact integral_mono hInt1 hInt2 hLe
  · rw [Set.indicator_of_mem hu]
    have hR1 := contPacBayes_risk_mem_Icc D_data _ hZeroMeas hZeroBound
    have hR2 := contPacBayes_risk_mem_Icc D_data _ hPertMeas hPertBound
    exact hR1.2.trans (le_add_of_nonneg_left hR2.1)

theorem contPacBayes_spectral_empRisk_pointwise {D L m : ℕ} {Y : Type*}
    (hm : 1 ≤ m) (dims : ℕ → ℕ) (coord : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → Fin D)
    (φ : (l : ℕ) → EuclideanSpace ℝ (Fin (dims (l + 1))) → EuclideanSpace ℝ (Fin (dims (l + 1))))
    (marginOf : EuclideanSpace ℝ (Fin (dims L)) → Y → ℝ)
    (S : Fin m → EuclideanSpace ℝ (Fin (dims 0)) × Y)
    {t γ : ℝ} {w u : Fin D → ℝ}
    (hPertBound : ∀ z, contPacBayes_marginLoss dims coord φ L marginOf (γ / 2)
        (fun k => w k + u k) z ∈ Set.Icc (0 : ℝ) 1)
    (hNomBound : ∀ z, contPacBayes_marginLoss dims coord φ L marginOf γ w z ∈ Set.Icc (0 : ℝ) 1)
    (hPert : (∀ i : Fin D, |u i| ≤ t) → ∀ z : EuclideanSpace ℝ (Fin (dims 0)) × Y,
        |marginOf (contPacBayes_feedforward φ (contPacBayes_layerOp dims coord (fun k => w k + u k)) L z.1)
            z.2 -
          marginOf (contPacBayes_feedforward φ (contPacBayes_layerOp dims coord w) L z.1) z.2| ≤
          γ / 2) :
    empRisk S (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) (fun k => w k + u k)) ≤
      empRisk S (contPacBayes_marginLoss dims coord φ L marginOf γ w) +
        {v : Fin D → ℝ | ∀ i : Fin D, |v i| ≤ t}ᶜ.indicator (fun _ => (1 : ℝ)) u := by
  let goodPert : Set (Fin D → ℝ) := {v : Fin D → ℝ | ∀ i : Fin D, |v i| ≤ t}
  by_cases hu : u ∈ goodPert
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hu), add_zero]
    have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    unfold empRisk
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) hmPos.le
    dsimp only [contPacBayes_marginLoss]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso
      have hDiff := (abs_le.mp (hPert hu (S i))).1
      have hLeG : marginOf (contPacBayes_feedforward φ (contPacBayes_layerOp dims coord w) L (S i).1)
          (S i).2 ≤ γ := by linarith
      exact h2 hLeG
    · exact zero_le_one
    · exact le_rfl
  · rw [Set.indicator_of_mem hu]
    have hE1 := contPacBayes_empRisk_mem_Icc hm S _ hPertBound
    have hE2 := contPacBayes_empRisk_mem_Icc hm S _ hNomBound
    exact hE1.2.trans (le_add_of_nonneg_left hE2.1)

theorem contPacBayes_gaussian_addLeft_mp {D : ℕ} (w : Fin D → ℝ) (v : ℝ≥0) :
    MeasurePreserving (fun (u : Fin D → ℝ) (i : Fin D) => w i + u i)
      (Measure.pi fun _ : Fin D => gaussianReal 0 v)
      (Measure.pi fun i : Fin D => gaussianReal (w i) v) := by
  refine measurePreserving_pi _ _ fun i => ?_
  refine ⟨measurable_const.add measurable_id, ?_⟩
  simpa [zero_add] using gaussianReal_map_const_add (μ := (0 : ℝ)) (v := v) (w i)

theorem contPacBayes_spectral_risk_lift {D L : ℕ} {Y : Type*} [MeasurableSpace Y]
    (dims : ℕ → ℕ) (coord : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → Fin D)
    (φ : (l : ℕ) → EuclideanSpace ℝ (Fin (dims (l + 1))) → EuclideanSpace ℝ (Fin (dims (l + 1))))
    (marginOf : EuclideanSpace ℝ (Fin (dims L)) → Y → ℝ)
    (D_data : Measure (EuclideanSpace ℝ (Fin (dims 0)) × Y)) [IsProbabilityMeasure D_data]
    (w : Fin D → ℝ) (v : ℝ≥0) {t γ : ℝ}
    (hZeroMeas : Measurable (contPacBayes_zeroOneLoss dims coord φ L marginOf w))
    (hℓMeas : Measurable (Function.uncurry
      (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2))))
    (hZeroOneBound : ∀ z, contPacBayes_zeroOneLoss dims coord φ L marginOf w z ∈ Set.Icc (0 : ℝ) 1)
    (hℓBound : ∀ w' z, contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) w' z ∈ Set.Icc (0 : ℝ) 1)
    (hGoodMeas : MeasurableSet {u : Fin D → ℝ | ∀ i : Fin D, |u i| ≤ t})
    (hPertOut : ∀ u : Fin D → ℝ, (∀ i : Fin D, |u i| ≤ t) →
      ∀ z : EuclideanSpace ℝ (Fin (dims 0)) × Y,
        |marginOf (contPacBayes_feedforward φ (contPacBayes_layerOp dims coord (fun k => w k + u k)) L z.1)
            z.2 -
          marginOf (contPacBayes_feedforward φ (contPacBayes_layerOp dims coord w) L z.1) z.2| ≤
          γ / 2) :
    risk D_data (contPacBayes_zeroOneLoss dims coord φ L marginOf w) ≤
      (∫ w', risk D_data (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) w')
          ∂(Measure.pi fun i : Fin D => gaussianReal (w i) v)) +
        (Measure.pi fun _ : Fin D => gaussianReal 0 v).real
          {u : Fin D → ℝ | ∀ i : Fin D, |u i| ≤ t}ᶜ := by
  let Qw : Measure (Fin D → ℝ) := Measure.pi fun i : Fin D => gaussianReal (w i) v
  let Q0 : Measure (Fin D → ℝ) := Measure.pi fun _ : Fin D => gaussianReal 0 v
  let goodPert : Set (Fin D → ℝ) := {u : Fin D → ℝ | ∀ i : Fin D, |u i| ≤ t}
  let shift : (Fin D → ℝ) → (Fin D → ℝ) := fun u k => w k + u k
  have hShiftMP := contPacBayes_gaussian_addLeft_mp w v
  have hRiskMeasFn : Measurable (fun w' : Fin D → ℝ =>
      risk D_data (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) w')) :=
    (hℓMeas.stronglyMeasurable.integral_prod_right').measurable
  have hSingleMeas : ∀ w' : Fin D → ℝ,
      Measurable (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) w') := fun w' =>
    hℓMeas.comp (measurable_const.prodMk measurable_id)
  have hRiskBdd : ∀ w' : Fin D → ℝ,
      |risk D_data (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) w')| ≤ 1 := fun w' => by
    have hR := contPacBayes_risk_mem_Icc D_data
      (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) w') (hSingleMeas w') (hℓBound w')
    exact abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans hR.1, hR.2⟩
  have hIntRiskQ0 : Integrable (fun u : Fin D → ℝ =>
      risk D_data (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) (shift u))) Q0 :=
    integrable_of_measurable_bounded (hRiskMeasFn.comp hShiftMP.measurable) fun u =>
      hRiskBdd (shift u)
  have hIntIndQ0 : Integrable (goodPertᶜ.indicator (fun _ => (1 : ℝ))) Q0 :=
    (integrable_const (1 : ℝ)).indicator hGoodMeas.compl
  have hIndEq : ∫ u, goodPertᶜ.indicator (fun _ => (1 : ℝ)) u ∂Q0 = Q0.real goodPertᶜ := by
    rw [integral_indicator_const (1 : ℝ) hGoodMeas.compl, smul_eq_mul, mul_one]
  have hRiskPt : ∀ u : Fin D → ℝ,
      risk D_data (contPacBayes_zeroOneLoss dims coord φ L marginOf w) ≤
        risk D_data (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) (shift u)) +
          goodPertᶜ.indicator (fun _ => (1 : ℝ)) u :=
    fun u => contPacBayes_spectral_risk_pointwise dims coord φ marginOf D_data
      hZeroMeas (hSingleMeas (shift u))
      hZeroOneBound (hℓBound (shift u)) (fun hu => hPertOut u hu)
  have hIntShift : ∫ u, risk D_data
        (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) (shift u)) ∂Q0 =
      ∫ w', risk D_data (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) w') ∂Qw := by
    have hMap := integral_map (μ := Q0) hShiftMP.measurable.aemeasurable
      hRiskMeasFn.stronglyMeasurable.aestronglyMeasurable
    dsimp only [Q0] at hMap
    rw [hShiftMP.map_eq] at hMap
    exact hMap.symm
  calc risk D_data (contPacBayes_zeroOneLoss dims coord φ L marginOf w)
      = ∫ _u, risk D_data (contPacBayes_zeroOneLoss dims coord φ L marginOf w) ∂Q0 := by
        rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    _ ≤ ∫ u, (risk D_data (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) (shift u)) +
            goodPertᶜ.indicator (fun _ => (1 : ℝ)) u) ∂Q0 :=
        integral_mono (integrable_const _) (hIntRiskQ0.add hIntIndQ0) fun u => hRiskPt u
    _ = (∫ u, risk D_data (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) (shift u)) ∂Q0) +
          ∫ u, goodPertᶜ.indicator (fun _ => (1 : ℝ)) u ∂Q0 :=
        integral_add hIntRiskQ0 hIntIndQ0
    _ = (∫ w', risk D_data (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) w') ∂Qw) +
          Q0.real goodPertᶜ := by
        rw [hIntShift, hIndEq]

theorem contPacBayes_spectral_emp_lift {D L m : ℕ} {Y : Type*} [MeasurableSpace Y]
    (hm : 1 ≤ m) (dims : ℕ → ℕ) (coord : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → Fin D)
    (φ : (l : ℕ) → EuclideanSpace ℝ (Fin (dims (l + 1))) → EuclideanSpace ℝ (Fin (dims (l + 1))))
    (marginOf : EuclideanSpace ℝ (Fin (dims L)) → Y → ℝ)
    (S : Fin m → EuclideanSpace ℝ (Fin (dims 0)) × Y)
    (w : Fin D → ℝ) (v : ℝ≥0) {t γ : ℝ}
    (hℓMeas : Measurable (Function.uncurry
      (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2))))
    (hℓBound : ∀ w' z, contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) w' z ∈ Set.Icc (0 : ℝ) 1)
    (hNomBound : ∀ z, contPacBayes_marginLoss dims coord φ L marginOf γ w z ∈ Set.Icc (0 : ℝ) 1)
    (hGoodMeas : MeasurableSet {u : Fin D → ℝ | ∀ i : Fin D, |u i| ≤ t})
    (hPertOut : ∀ u : Fin D → ℝ, (∀ i : Fin D, |u i| ≤ t) →
      ∀ z : EuclideanSpace ℝ (Fin (dims 0)) × Y,
        |marginOf (contPacBayes_feedforward φ (contPacBayes_layerOp dims coord (fun k => w k + u k)) L z.1)
            z.2 -
          marginOf (contPacBayes_feedforward φ (contPacBayes_layerOp dims coord w) L z.1) z.2| ≤
          γ / 2) :
    (∫ w', empRisk S (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) w')
        ∂(Measure.pi fun i : Fin D => gaussianReal (w i) v)) ≤
      empRisk S (contPacBayes_marginLoss dims coord φ L marginOf γ w) +
        (Measure.pi fun _ : Fin D => gaussianReal 0 v).real
          {u : Fin D → ℝ | ∀ i : Fin D, |u i| ≤ t}ᶜ := by
  let Qw : Measure (Fin D → ℝ) := Measure.pi fun i : Fin D => gaussianReal (w i) v
  let Q0 : Measure (Fin D → ℝ) := Measure.pi fun _ : Fin D => gaussianReal 0 v
  let goodPert : Set (Fin D → ℝ) := {u : Fin D → ℝ | ∀ i : Fin D, |u i| ≤ t}
  let shift : (Fin D → ℝ) → (Fin D → ℝ) := fun u k => w k + u k
  have hShiftMP := contPacBayes_gaussian_addLeft_mp w v
  have hEmpMeasFn : Measurable (fun w' : Fin D → ℝ =>
      empRisk S (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) w')) := by
    unfold empRisk
    refine (Finset.measurable_fun_sum Finset.univ fun i _ =>
      hℓMeas.comp (measurable_id.prodMk measurable_const)).div_const (m : ℝ)
  have hIntEmpQ0 : Integrable (fun u : Fin D → ℝ =>
      empRisk S (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) (shift u))) Q0 :=
    integrable_of_measurable_bounded (hEmpMeasFn.comp hShiftMP.measurable) fun u => by
      have hE := contPacBayes_empRisk_mem_Icc hm S
        (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) (shift u)) (hℓBound (shift u))
      exact abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans hE.1, hE.2⟩
  have hIntIndQ0 : Integrable (goodPertᶜ.indicator (fun _ => (1 : ℝ))) Q0 :=
    (integrable_const (1 : ℝ)).indicator hGoodMeas.compl
  have hIndEq : ∫ u, goodPertᶜ.indicator (fun _ => (1 : ℝ)) u ∂Q0 = Q0.real goodPertᶜ := by
    rw [integral_indicator_const (1 : ℝ) hGoodMeas.compl, smul_eq_mul, mul_one]
  have hEmpPt : ∀ u : Fin D → ℝ,
      empRisk S (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) (shift u)) ≤
        empRisk S (contPacBayes_marginLoss dims coord φ L marginOf γ w) +
          goodPertᶜ.indicator (fun _ => (1 : ℝ)) u :=
    fun u => contPacBayes_spectral_empRisk_pointwise hm dims coord φ marginOf S
      (hℓBound (shift u)) hNomBound (fun hu => hPertOut u hu)
  have hIntShift : ∫ u, empRisk S
        (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) (shift u)) ∂Q0 =
      ∫ w', empRisk S (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) w') ∂Qw := by
    have hMap := integral_map (μ := Q0) hShiftMP.measurable.aemeasurable
      hEmpMeasFn.stronglyMeasurable.aestronglyMeasurable
    dsimp only [Q0] at hMap
    rw [hShiftMP.map_eq] at hMap
    exact hMap.symm
  calc ∫ w', empRisk S (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) w') ∂Qw
      = ∫ u, empRisk S (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) (shift u)) ∂Q0 :=
        hIntShift.symm
    _ ≤ ∫ u, (empRisk S (contPacBayes_marginLoss dims coord φ L marginOf γ w) +
            goodPertᶜ.indicator (fun _ => (1 : ℝ)) u) ∂Q0 :=
        integral_mono hIntEmpQ0 ((integrable_const _).add hIntIndQ0) fun u => hEmpPt u
    _ = (∫ _u, empRisk S (contPacBayes_marginLoss dims coord φ L marginOf γ w) ∂Q0) +
          ∫ u, goodPertᶜ.indicator (fun _ => (1 : ℝ)) u ∂Q0 :=
        integral_add (integrable_const _) hIntIndQ0
    _ = empRisk S (contPacBayes_marginLoss dims coord φ L marginOf γ w) + Q0.real goodPertᶜ := by
        rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, hIndEq]

theorem contPacBayes_spectral_per_weight_bound {D L m : ℕ} {Y : Type*} [MeasurableSpace Y]
    (hm : 1 ≤ m) (dims : ℕ → ℕ) (coord : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → Fin D)
    (φ : (l : ℕ) → EuclideanSpace ℝ (Fin (dims (l + 1))) → EuclideanSpace ℝ (Fin (dims (l + 1))))
    (hLip : ∀ l y₁ y₂, ‖φ l y₁ - φ l y₂‖ ≤ ‖y₁ - y₂‖)
    (hZero : ∀ l, φ l 0 = 0)
    (marginOf : EuclideanSpace ℝ (Fin (dims L)) → Y → ℝ)
    (hMarginLip : ∀ y₁ y₂ lab, |marginOf y₁ lab - marginOf y₂ lab| ≤ ‖y₁ - y₂‖)
    (D_data : Measure (EuclideanSpace ℝ (Fin (dims 0)) × Y)) [IsProbabilityMeasure D_data]
    {B_X : ℝ} (hDataBdd : ∀ z : EuclideanSpace ℝ (Fin (dims 0)) × Y, ‖z.1‖ ≤ B_X)
    (w₀ w : Fin D → ℝ) (s : ℕ → ℝ) (hsPos : ∀ l, 0 < s l)
    {σ t γ lam δ : ℝ} (ht : 0 ≤ t)
    (hRelSum : ∑ l ∈ Finset.range L, Real.sqrt ((dims (l + 1) : ℝ) * dims l) * t / s l ≤ 1)
    (hPertMargin : Real.exp 1 * B_X * (∏ l ∈ Finset.range L, s l) *
        (∑ l ∈ Finset.range L, Real.sqrt ((dims (l + 1) : ℝ) * dims l) * t / s l) ≤ γ / 2)
    (S : Fin m → EuclideanSpace ℝ (Fin (dims 0)) × Y)
    (hWSpec : ∀ l < L, ‖contPacBayes_layerOp dims coord w l‖ ≤ s l)
    (hOutJointMeas :
      Measurable (fun p : (Fin D → ℝ) × (EuclideanSpace ℝ (Fin (dims 0)) × Y) =>
        marginOf (contPacBayes_feedforward φ (contPacBayes_layerOp dims coord p.1) L p.2.1) p.2.2))
    (hℓMeas : Measurable (Function.uncurry
      (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2))))
    (hCatW :
      ∫ w', risk D_data (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) w')
          ∂(Measure.pi fun i : Fin D => gaussianReal (w i) ⟨σ ^ 2, sq_nonneg σ⟩) ≤
        (∫ w', empRisk S (contPacBayes_marginLoss dims coord φ L marginOf (γ / 2) w')
            ∂(Measure.pi fun i : Fin D => gaussianReal (w i) ⟨σ ^ 2, sq_nonneg σ⟩)) +
          ((1 / (2 * σ ^ 2)) * ∑ i : Fin D, (w i - w₀ i) ^ 2 + Real.log (1 / δ)) / lam +
          lam / (8 * (m : ℝ))) :
    risk D_data (contPacBayes_zeroOneLoss dims coord φ L marginOf w) ≤
      empRisk S (contPacBayes_marginLoss dims coord φ L marginOf γ w) +
        4 * (D : ℝ) * Real.exp (-t ^ 2 / (2 * σ ^ 2)) +
        ((1 / (2 * σ ^ 2)) * ∑ i : Fin D, (w i - w₀ i) ^ 2 + Real.log (1 / δ)) / lam +
        lam / (8 * (m : ℝ)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let Q0 : Measure (Fin D → ℝ) := Measure.pi fun _ : Fin D => gaussianReal 0 v
  let goodPert : Set (Fin D → ℝ) := {u : Fin D → ℝ | ∀ i : Fin D, |u i| ≤ t}
  have hGoodMeas : MeasurableSet goodPert := by
    have hEq : goodPert = ⋂ i : Fin D, {u : Fin D → ℝ | |u i| ≤ t} := by
      ext u
      simp [goodPert]
    rw [hEq]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const
  have hℓBound : ∀ (g : ℝ) (w' : Fin D → ℝ) (z : EuclideanSpace ℝ (Fin (dims 0)) × Y),
      contPacBayes_marginLoss dims coord φ L marginOf g w' z ∈ Set.Icc (0 : ℝ) 1 := fun g w' z => by
    dsimp [contPacBayes_marginLoss]
    split_ifs <;> norm_num
  have hZeroOneBound : ∀ (z : EuclideanSpace ℝ (Fin (dims 0)) × Y),
      contPacBayes_zeroOneLoss dims coord φ L marginOf w z ∈ Set.Icc (0 : ℝ) 1 := fun z => by
    dsimp [contPacBayes_zeroOneLoss]
    split_ifs <;> norm_num
  have hZeroMeas : Measurable (contPacBayes_zeroOneLoss dims coord φ L marginOf w) :=
    measurable_const.ite (measurableSet_le (hOutJointMeas.comp (measurable_const.prodMk measurable_id))
      measurable_const) measurable_const
  have hPertOut : ∀ u : Fin D → ℝ, (∀ i : Fin D, |u i| ≤ t) →
      ∀ z : EuclideanSpace ℝ (Fin (dims 0)) × Y,
        |marginOf (contPacBayes_feedforward φ (contPacBayes_layerOp dims coord (fun k => w k + u k)) L z.1)
            z.2 -
          marginOf (contPacBayes_feedforward φ (contPacBayes_layerOp dims coord w) L z.1) z.2| ≤
          γ / 2 := fun u hu z =>
    contPacBayes_spectral_pert_margin_le dims coord φ hLip hZero marginOf hMarginLip
      hDataBdd s hsPos ht hRelSum hPertMargin hWSpec hu z
  have hRiskLift := contPacBayes_spectral_risk_lift dims coord φ marginOf D_data w v
    hZeroMeas hℓMeas hZeroOneBound (hℓBound (γ / 2)) hGoodMeas hPertOut
  have hEmpLift := contPacBayes_spectral_emp_lift hm dims coord φ marginOf S w v
    hℓMeas (hℓBound (γ / 2)) (hℓBound γ w) hGoodMeas hPertOut
  have hTail : Q0.real goodPertᶜ ≤ 2 * (D : ℝ) * Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
    contPacBayes_gaussian_cube_tail ht
  have hTwoTail : 2 * Q0.real goodPertᶜ ≤ 4 * (D : ℝ) * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
    linarith [hTail]
  linarith [hCatW, hRiskLift, hEmpLift, hTwoTail]

/-- **Finite-Width Spectral-Norm Margin Generalization Bound (`contPacBayes_spectral_margin_generalization`):**
Neyshabur–Bhojanapalli–Srebro (2018) finite-width `L`-layer PAC-Bayes spectral-norm margin
generalization theorem (no infinite-width limit). With probability at least `1 - δ` over
`S ~ draws D_data m`, simultaneously for every weight vector `w : Fin D → ℝ` whose layer operators
have spectral norms bounded by `s l` (`l < L`),
`risk D_data (zeroOneLoss w) ≤ empRisk S (marginLoss γ w) + 4 * D * exp(-t^2/(2σ^2)) + ((1/(2σ^2)) * ∑ (w i - w₀ i)^2 + log(1/δ)) / lam + lam / (8m)`. -/
theorem contPacBayes_spectral_margin_generalization {D L : ℕ} {Y : Type*} [MeasurableSpace Y]
    (dims : ℕ → ℕ) (coord : (l : ℕ) → Fin (dims (l + 1)) → Fin (dims l) → Fin D)
    (φ : (l : ℕ) → EuclideanSpace ℝ (Fin (dims (l + 1))) → EuclideanSpace ℝ (Fin (dims (l + 1))))
    (hLip : ∀ l y₁ y₂, ‖φ l y₁ - φ l y₂‖ ≤ ‖y₁ - y₂‖)
    (hZero : ∀ l, φ l 0 = 0)
    (marginOf : EuclideanSpace ℝ (Fin (dims L)) → Y → ℝ)
    (hMarginMeas : Measurable (Function.uncurry marginOf))
    (hMarginLip : ∀ y₁ y₂ lab, |marginOf y₁ lab - marginOf y₂ lab| ≤ ‖y₁ - y₂‖)
    (D_data : Measure (EuclideanSpace ℝ (Fin (dims 0)) × Y)) [IsProbabilityMeasure D_data]
    {B_X : ℝ} (hDataBdd : ∀ z : EuclideanSpace ℝ (Fin (dims 0)) × Y, ‖z.1‖ ≤ B_X)
    {m : ℕ} (hm : 1 ≤ m) (w₀ : Fin D → ℝ) (s : ℕ → ℝ) (hsPos : ∀ l, 0 < s l)
    {σ t γ lam δ : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t) (hlam : 0 < lam) (hδ0 : 0 < δ)
    (hRelSum : ∑ l ∈ Finset.range L, Real.sqrt ((dims (l + 1) : ℝ) * dims l) * t / s l ≤ 1)
    (hPertMargin : Real.exp 1 * B_X * (∏ l ∈ Finset.range L, s l) *
        (∑ l ∈ Finset.range L, Real.sqrt ((dims (l + 1) : ℝ) * dims l) * t / s l) ≤ γ / 2) :
    let zeroOne := contPacBayes_zeroOneLoss dims coord φ L marginOf
    let marginL := contPacBayes_marginLoss dims coord φ L marginOf
    1 - δ ≤ (draws D_data m).real
      {S : Fin m → EuclideanSpace ℝ (Fin (dims 0)) × Y | ∀ w : Fin D → ℝ,
        (∀ l < L, ‖contPacBayes_layerOp dims coord w l‖ ≤ s l) →
        risk D_data (zeroOne w) ≤
          empRisk S (marginL γ w) +
            4 * (D : ℝ) * Real.exp (-t ^ 2 / (2 * σ ^ 2)) +
            ((1 / (2 * σ ^ 2)) * ∑ i : Fin D, (w i - w₀ i) ^ 2 + Real.log (1 / δ)) / lam +
            lam / (8 * (m : ℝ))} := by
  intro zeroOne marginL
  let π : Measure (Fin D → ℝ) :=
    Measure.pi fun i : Fin D => gaussianReal (w₀ i) ⟨σ ^ 2, sq_nonneg σ⟩
  let ℓHalf : (Fin D → ℝ) → EuclideanSpace ℝ (Fin (dims 0)) × Y → ℝ := marginL (γ / 2)
  have hNetCont := contPacBayes_feedforward_continuous dims coord φ hLip L
  have hOutJointMeas :
      Measurable (fun p : (Fin D → ℝ) × (EuclideanSpace ℝ (Fin (dims 0)) × Y) =>
        marginOf (contPacBayes_feedforward φ (contPacBayes_layerOp dims coord p.1) L p.2.1) p.2.2) :=
    hMarginMeas.comp ((hNetCont.measurable.comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))
  have hℓMeas : Measurable (Function.uncurry ℓHalf) := by
    have hEq : Function.uncurry ℓHalf = fun p =>
        if marginOf (contPacBayes_feedforward φ (contPacBayes_layerOp dims coord p.1) L p.2.1)
            p.2.2 ≤ γ / 2
        then (1 : ℝ) else 0 := rfl
    rw [hEq]
    exact measurable_const.ite (measurableSet_le hOutJointMeas measurable_const) measurable_const
  have hℓBound : ∀ (w : Fin D → ℝ) (z : EuclideanSpace ℝ (Fin (dims 0)) × Y),
      ℓHalf w z ∈ Set.Icc (0 : ℝ) 1 := fun w z => by
    dsimp [ℓHalf, marginL, contPacBayes_marginLoss]
    split_ifs <;> norm_num
  have hCatoni := contPacBayes_catoni_high_prob D_data hm π ℓHalf hℓMeas hℓBound hlam hδ0
  refine hCatoni.trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro S hS w hWSpec
  obtain ⟨hKLNeTop, _, hKLReal⟩ := contPacBayes_gaussian_kl_closed_form w w₀ hσ
  have hCatW := hS (Measure.pi fun i : Fin D => gaussianReal (w i) ⟨σ ^ 2, sq_nonneg σ⟩)
    (klDiv_ne_top_iff.mp hKLNeTop).1 hKLNeTop
  rw [hKLReal] at hCatW
  exact contPacBayes_spectral_per_weight_bound hm dims coord φ hLip hZero marginOf hMarginLip
    D_data hDataBdd w₀ w s hsPos ht hRelSum hPertMargin S hWSpec hOutJointMeas hℓMeas hCatW

/-! ## 5. Arora–Ge–Neyshabur–Zhang (2018) Compression Generalization Bound -/

/-- **Compression Generalization Bound (`contPacBayes_compression_generalization`):**
For any finite codebook `S_codes : Finset Code` of size `1 ≤ S_codes.card ≤ K ^ r` (`1 ≤ K`)
and `[0, 1]`-valued losses `ℓ_code`, `ℓ_full`: with probability at least `1 - δ` under `draws D m`,
simultaneously for every model `w : W` that is `(ε_pop, ε_emp)`-compressible to some `c ∈ S_codes`,
`risk D (ℓ_full w) ≤ empRisk s (ℓ_full w) + ε_pop + ε_emp + ((r : ℝ) * Real.log K + Real.log (1 / δ)) / lam + lam / (8 * m)`. -/
theorem contPacBayes_compression_generalization {Code W Z : Type*} [DecidableEq Code]
    [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D] {m : ℕ} (hm : 1 ≤ m)
    (S_codes : Finset Code) (hCardPos : 1 ≤ S_codes.card) {K r : ℕ} (hCardLe : S_codes.card ≤ K ^ r)
    (hK : 1 ≤ K)
    (ℓ_code : Code → Z → ℝ) (hMeas : ∀ c ∈ S_codes, Measurable (ℓ_code c))
    (hBound : ∀ c ∈ S_codes, ∀ z, ℓ_code c z ∈ Set.Icc (0 : ℝ) 1)
    (ℓ_full : W → Z → ℝ) {lam δ : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) :
    1 - δ ≤ (draws D m).real
      {s : Fin m → Z | ∀ (w : W) (ε_pop ε_emp : ℝ),
        (∃ c ∈ S_codes,
          risk D (ℓ_full w) ≤ risk D (ℓ_code c) + ε_pop ∧
          empRisk s (ℓ_code c) ≤ empRisk s (ℓ_full w) + ε_emp) →
        risk D (ℓ_full w) ≤
          empRisk s (ℓ_full w) + ε_pop + ε_emp +
            ((r : ℝ) * Real.log (K : ℝ) + Real.log (1 / δ)) / lam + lam / (8 * (m : ℝ))} := by
  let π : Code → ℝ := fun _ => (S_codes.card : ℝ)⁻¹
  have hCardRealPos : (0 : ℝ) < (S_codes.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hπ : ProbabilityCore.DonskerVaradhan.IsFullSupportPrior S_codes π := by
    refine ⟨fun _ _ => inv_pos.mpr hCardRealPos, ?_⟩
    simp [π, hCardRealPos.ne']
  have hPac := StatisticalLearningBounds.PACBayes.pac_bayes_catoni_high_prob
    D hm S_codes π hπ ℓ_code hMeas hBound hlam hδ0
  refine hPac.trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro s hs w ε_pop ε_emp ⟨c, hcMem, hPop, hEmp⟩
  let q : Code → ℝ := fun c' => if c' = c then 1 else 0
  have hq : ProbabilityCore.DonskerVaradhan.IsSimplexDist S_codes q := by
    refine ⟨fun c' _ => by dsimp [q]; split_ifs <;> norm_num, ?_⟩
    simp [q, hcMem]
  have hCodeIneq := hs q hq
  have hSumRisk : ∑ c' ∈ S_codes, q c' * risk D (ℓ_code c') = risk D (ℓ_code c) := by
    rw [Finset.sum_eq_single c]
    · simp [q]
    · intro c' _ hne; simp [q, hne]
    · intro hnot; exact absurd hcMem hnot
  have hSumEmp : ∑ c' ∈ S_codes, q c' * empRisk s (ℓ_code c') = empRisk s (ℓ_code c) := by
    rw [Finset.sum_eq_single c]
    · simp [q]
    · intro c' _ hne; simp [q, hne]
    · intro hnot; exact absurd hcMem hnot
  have hKL : ProbabilityCore.klDiv S_codes q π = Real.log (S_codes.card : ℝ) := by
    have hInv := StatisticalLearningBounds.PACBayes.kl_dirac_eq_log_inv S_codes hcMem π rfl
    simpa [q, π] using hInv
  have hKPos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCardLog : Real.log (S_codes.card : ℝ) ≤ (r : ℝ) * Real.log (K : ℝ) := by
    have hCast : (S_codes.card : ℝ) ≤ (K : ℝ) ^ r := by exact_mod_cast hCardLe
    calc Real.log (S_codes.card : ℝ)
        ≤ Real.log ((K : ℝ) ^ r) := Real.log_le_log hCardRealPos hCast
      _ = (r : ℝ) * Real.log (K : ℝ) := Real.log_pow (K : ℝ) r
  rw [hSumRisk, hSumEmp, hKL] at hCodeIneq
  have hDivMono : (Real.log (S_codes.card : ℝ) + Real.log (1 / δ)) / lam ≤
      ((r : ℝ) * Real.log (K : ℝ) + Real.log (1 / δ)) / lam :=
    div_le_div_of_nonneg_right (add_le_add hCardLog le_rfl) hlam.le
  linarith

/-- Square-root sample-complexity form of `contPacBayes_compression_generalization` obtained by
balancing `lam = √(8 * m * (r * log K + log (1 / δ)))`. -/
theorem contPacBayes_compression_sqrt_bound {Code W Z : Type*} [DecidableEq Code]
    [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D] {m : ℕ} (hm : 1 ≤ m)
    (S_codes : Finset Code) (hCardPos : 1 ≤ S_codes.card) {K r : ℕ} (hCardLe : S_codes.card ≤ K ^ r)
    (hK : 1 ≤ K)
    (ℓ_code : Code → Z → ℝ) (hMeas : ∀ c ∈ S_codes, Measurable (ℓ_code c))
    (hBound : ∀ c ∈ S_codes, ∀ z, ℓ_code c z ∈ Set.Icc (0 : ℝ) 1)
    (ℓ_full : W → Z → ℝ) {δ : ℝ} (hδ0 : 0 < δ)
    (hCompPos : 0 < (r : ℝ) * Real.log (K : ℝ) + Real.log (1 / δ)) :
    1 - δ ≤ (draws D m).real
      {s : Fin m → Z | ∀ (w : W) (ε_pop ε_emp : ℝ),
        (∃ c ∈ S_codes,
          risk D (ℓ_full w) ≤ risk D (ℓ_code c) + ε_pop ∧
          empRisk s (ℓ_code c) ≤ empRisk s (ℓ_full w) + ε_emp) →
        risk D (ℓ_full w) ≤
          empRisk s (ℓ_full w) + ε_pop + ε_emp +
            Real.sqrt (((r : ℝ) * Real.log (K : ℝ) + Real.log (1 / δ)) / (2 * (m : ℝ)))} := by
  let A : ℝ := (r : ℝ) * Real.log (K : ℝ) + Real.log (1 / δ)
  let lam : ℝ := Real.sqrt (8 * (m : ℝ) * A)
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlamPos : 0 < lam := Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) hmPos) hCompPos)
  have hBoundLam := contPacBayes_compression_generalization D hm S_codes hCardPos hCardLe hK
    ℓ_code hMeas hBound ℓ_full hlamPos hδ0
  refine hBoundLam.trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro s hs w ε_pop ε_emp hComp
  have hIneq := hs w ε_pop ε_emp hComp
  have hOpt : A / lam + lam / (8 * (m : ℝ)) = Real.sqrt (A / (2 * (m : ℝ))) := by
    have hSqrtNe : Real.sqrt (8 * (m : ℝ) * A) ≠ 0 := hlamPos.ne'
    have hProd : (A / lam + lam / (8 * (m : ℝ))) ^ 2 = A / (2 * (m : ℝ)) := by
      have hSq : lam ^ 2 = 8 * (m : ℝ) * A := Real.sq_sqrt (by positivity)
      have h1 : (A / lam) ^ 2 = A / (8 * (m : ℝ)) := by
        rw [div_pow, hSq]
        field_simp [hmPos.ne', hCompPos.ne']
      have h2 : 2 * (A / lam) * (lam / (8 * (m : ℝ))) = A / (4 * (m : ℝ)) := by
        field_simp [hmPos.ne', hSqrtNe]
        ring
      have h3 : (lam / (8 * (m : ℝ))) ^ 2 = A / (8 * (m : ℝ)) := by
        rw [div_pow, hSq]
        field_simp [hmPos.ne']
      rw [add_sq, h1, h2, h3]
      ring
    have hNN : 0 ≤ A / lam + lam / (8 * (m : ℝ)) := by positivity
    rw [← hProd, Real.sqrt_sq hNN]
  change risk D (ℓ_full w) ≤
      empRisk s (ℓ_full w) + ε_pop + ε_emp + A / lam + lam / (8 * (m : ℝ)) at hIneq
  linarith

/-! ## 6. Flatness vs. Sharpness Non-Vacuous Continuous PAC-Bayes Witness -/

/-- Witness packaging the flat vs. sharp continuous PAC-Bayes separation. -/
structure contPacBayes_FlatnessWitness : Prop where
  flat_zero_emp_risk :
    let m : ℕ := 100
    let ℓ : (Fin 1 → ℝ) → Unit → ℝ := fun w _ =>
      if |w 0| ≤ 1 then 0 else if |w 0 - 10| ≤ (1 / 100 : ℝ) then 0 else 1
    let wFlat : Fin 1 → ℝ := fun _ => 0
    let s : Fin m → Unit := fun _ => ()
    empRisk s (ℓ wFlat) = 0
  sharp_zero_emp_risk :
    let m : ℕ := 100
    let ℓ : (Fin 1 → ℝ) → Unit → ℝ := fun w _ =>
      if |w 0| ≤ 1 then 0 else if |w 0 - 10| ≤ (1 / 100 : ℝ) then 0 else 1
    let wSharp : Fin 1 → ℝ := fun _ => 10
    let s : Fin m → Unit := fun _ => ()
    empRisk s (ℓ wSharp) = 0
  flat_nonvacuous_bound :
    let m : ℕ := 100
    let lam : ℝ := 10
    let δ : ℝ := 1 / 4
    let vPrior : ℝ≥0 := ⟨(1 / 16 : ℝ), by norm_num⟩
    let π : Measure (Fin 1 → ℝ) := Measure.pi fun _ => gaussianReal 0 vPrior
    let ℓ : (Fin 1 → ℝ) → Unit → ℝ := fun w _ =>
      if |w 0| ≤ 1 then 0 else if |w 0 - 10| ≤ (1 / 100 : ℝ) then 0 else 1
    let s : Fin m → Unit := fun _ => ()
    (∫ w, empRisk s (ℓ w) ∂π) +
      ((klDiv π π).toReal + Real.log (1 / δ)) / lam + lam / (8 * (m : ℝ)) < 1 / 4
  sharp_all_gaussian_vacuous :
    let m : ℕ := 100
    let lam : ℝ := 10
    let δ : ℝ := 1 / 4
    let vPrior : ℝ≥0 := ⟨(1 / 16 : ℝ), by norm_num⟩
    let π : Measure (Fin 1 → ℝ) := Measure.pi fun _ => gaussianReal 0 vPrior
    let ℓ : (Fin 1 → ℝ) → Unit → ℝ := fun w _ =>
      if |w 0| ≤ 1 then 0 else if |w 0 - 10| ≤ (1 / 100 : ℝ) then 0 else 1
    let s : Fin m → Unit := fun _ => ()
    ∀ (v : ℝ≥0), v ≠ 0 →
      let qSharp := Measure.pi fun _ : Fin 1 => gaussianReal 10 v
      klDiv qSharp π ≠ ⊤ ∧
      (80 : ℝ) < (∫ w, empRisk s (ℓ w) ∂qSharp) +
        ((klDiv qSharp π).toReal + Real.log (1 / δ)) / lam + lam / (8 * (m : ℝ))

/-- **Flatness Non-Vacuous Continuous PAC-Bayes Wall (`contPacBayes_flatness_nonvacuous_wall`):**
Explicit witness on `W := Fin 1 → ℝ` (`m = 100`, prior `N(0, 1/16)`):
- A flat minimum `w_flat = 0` (`empRisk = 0`, flat basin `|w 0| ≤ 1`) admits a Gaussian posterior
  whose continuous Catoni PAC-Bayes bound is strictly non-vacuous (`< 1 / 4`).
- A sharp interpolant `w_sharp = 10` ALSO achieves `empRisk = 0` on a narrow `1 / 100` spike, yet
  EVERY Gaussian posterior `N(10, v)` (`v > 0`) centered at `w_sharp` incurs `KL ≥ 800` and a
  vacuous continuous Catoni PAC-Bayes bound (`> 80`), strictly worse than `w_flat`. -/
theorem contPacBayes_flatness_nonvacuous_wall : contPacBayes_FlatnessWitness := by
  let m : ℕ := 100
  let lam : ℝ := 10
  let δ : ℝ := 1 / 4
  let vPrior : ℝ≥0 := ⟨(1 / 16 : ℝ), by norm_num⟩
  let π : Measure (Fin 1 → ℝ) := Measure.pi fun _ => gaussianReal 0 vPrior
  let ℓ : (Fin 1 → ℝ) → Unit → ℝ := fun w _ =>
    if |w 0| ≤ 1 then 0 else if |w 0 - 10| ≤ (1 / 100 : ℝ) then 0 else 1
  let wFlat : Fin 1 → ℝ := fun _ => 0
  let wSharp : Fin 1 → ℝ := fun _ => 10
  let s : Fin m → Unit := fun _ => ()
  have hFlatZero : empRisk s (ℓ wFlat) = 0 := by
    simp [empRisk, ℓ, wFlat]
  have hSharpZero : empRisk s (ℓ wSharp) = 0 := by
    simp [empRisk, ℓ, wSharp]
  have hFlatBound :
      (∫ w, empRisk s (ℓ w) ∂π) +
        ((klDiv π π).toReal + Real.log (1 / δ)) / lam + lam / (8 * (m : ℝ)) < 1 / 4 := by
    let bad : Set (Fin 1 → ℝ) := {w : Fin 1 → ℝ | ∀ k : Fin 1, |w k| ≤ 1}ᶜ
    have hBadMeas : MeasurableSet bad := by
      have hBadEq : bad = (⋂ k : Fin 1, {w : Fin 1 → ℝ | |w k| ≤ 1})ᶜ := by
        ext w
        simp [bad]
      rw [hBadEq]
      exact (MeasurableSet.iInter fun k =>
        measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply k)) measurable_const).compl
    have hPtLe : ∀ w : Fin 1 → ℝ, empRisk s (ℓ w) ≤ bad.indicator (fun _ => (1 : ℝ)) w := by
      intro w
      by_cases hw : |w 0| ≤ 1
      · have hEmp0 : empRisk s (ℓ w) = 0 := by
          simp [empRisk, ℓ, hw]
        rw [hEmp0]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) w
      · have hMem : w ∈ bad := by
          change ¬ ∀ k : Fin 1, |w k| ≤ 1
          exact fun hAll => hw (hAll 0)
        rw [Set.indicator_of_mem hMem]
        refine (contPacBayes_empRisk_mem_Icc (by omega) s (ℓ w) fun _ => ?_).2
        dsimp [ℓ]
        split_ifs <;> norm_num
    have hEmpMeas : Measurable (fun w : Fin 1 → ℝ => empRisk s (ℓ w)) := by
      have hℓMeas : Measurable (fun w : Fin 1 → ℝ => ℓ w ()) := by
        dsimp only [ℓ]
        refine measurable_const.ite (measurableSet_le
          (continuous_abs.measurable.comp (measurable_pi_apply 0)) measurable_const) ?_
        exact measurable_const.ite (measurableSet_le
          (continuous_abs.measurable.comp ((measurable_pi_apply 0).sub measurable_const))
          measurable_const) measurable_const
      unfold empRisk
      exact (Finset.measurable_fun_sum Finset.univ fun _ _ => hℓMeas).div_const (m : ℝ)
    have hIntEmp : Integrable (fun w : Fin 1 → ℝ => empRisk s (ℓ w)) π :=
      integrable_of_measurable_bounded hEmpMeas fun w => by
        have hE := contPacBayes_empRisk_mem_Icc (by omega) s (ℓ w) fun _ => by
          dsimp [ℓ]; split_ifs <;> norm_num
        exact abs_le.mpr ⟨by linarith [hE.1], hE.2⟩
    have hIntInd : Integrable (bad.indicator (fun _ => (1 : ℝ))) π :=
      (integrable_const (1 : ℝ)).indicator hBadMeas
    have hIntEmpLe : ∫ w, empRisk s (ℓ w) ∂π ≤ π.real bad := by
      calc ∫ w, empRisk s (ℓ w) ∂π
          ≤ ∫ w, bad.indicator (fun _ => (1 : ℝ)) w ∂π :=
            integral_mono hIntEmp hIntInd hPtLe
        _ = π.real bad := by
            rw [integral_indicator_const (1 : ℝ) hBadMeas, smul_eq_mul, mul_one]
    have hTail : π.real bad ≤ 2 * (1 : ℝ) * Real.exp (-1 ^ 2 / (2 * (1 / 4 : ℝ) ^ 2)) := by
      have hvEq : (⟨(1 / 4 : ℝ) ^ 2, sq_nonneg (1 / 4 : ℝ)⟩ : ℝ≥0) = vPrior := by
        ext
        norm_num [vPrior]
      have hQEq :
          (Measure.pi fun _ : Fin 1 =>
              gaussianReal 0 ⟨(1 / 4 : ℝ) ^ 2, sq_nonneg (1 / 4 : ℝ)⟩) = π := by
        dsimp only [π]
        simp only [hvEq]
      have hTail0 := contPacBayes_gaussian_cube_tail (D := 1) (σ := (1 / 4 : ℝ)) (t := 1) (by norm_num)
      rw [hQEq] at hTail0
      simpa [bad] using hTail0
    have hExp8 : 2 ^ 8 ≤ Real.exp 8 := by
      have hTwo : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
      calc (2 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) hTwo 8
        _ = Real.exp ((8 : ℕ) * 1) := (Real.exp_nat_mul 1 8).symm
        _ = Real.exp 8 := by norm_num
    have hTailNum : π.real bad ≤ 1 / 128 := by
      have hExpNeg : Real.exp (-1 ^ 2 / (2 * (1 / 4 : ℝ) ^ 2)) = (Real.exp 8)⁻¹ := by
        rw [← Real.exp_neg]
        congr 1
        norm_num
      have hInv : (Real.exp 8)⁻¹ ≤ (2 ^ 8 : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) hExp8
      rw [hExpNeg] at hTail
      linarith
    have hLog4 : Real.log (1 / δ) < 2 := by
      have hFour : (1 / δ : ℝ) < Real.exp 2 := by
        have hTwo : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
        have hEq : (1 / δ : ℝ) = 2 ^ 2 := by norm_num [δ]
        calc (1 / δ : ℝ) = 2 ^ 2 := hEq
          _ < (Real.exp 1) ^ 2 := pow_lt_pow_left₀ hTwo (by norm_num) (by norm_num)
          _ = Real.exp ((2 : ℕ) * 1) := (Real.exp_nat_mul 1 2).symm
          _ = Real.exp 2 := by norm_num
      exact (Real.log_lt_iff_lt_exp (by norm_num [δ])).mpr hFour
    rw [klDiv_self, ENNReal.toReal_zero, zero_add]
    have hDivLog : Real.log (1 / δ) / lam < 1 / 5 := by
      dsimp only [lam]
      linarith
    have hLamM : lam / (8 * (m : ℝ)) = 1 / 80 := by
      norm_num [lam, m]
    linarith
  refine ⟨hFlatZero, hSharpZero, hFlatBound, fun v hv => ?_⟩
  intro qSharp
  have hvPriorNe : vPrior ≠ 0 := by
    intro h0
    have hVal : (1 / 16 : ℝ) = 0 := by
      have hv0 : (vPrior : ℝ) = (0 : ℝ) := by simp [h0]
      exact hv0
    norm_num at hVal
  have h1D := contPacBayes_klDiv_gaussianReal 10 0 hv hvPriorNe
  have hPiEq : klDiv qSharp π = klDiv (gaussianReal 10 v) (gaussianReal 0 vPrior) := by
    dsimp only [qSharp, π]
    rw [contPacBayes_klDiv_pi 1 (fun _ => ℝ) (fun _ => gaussianReal 10 v)
      (fun _ => gaussianReal 0 vPrior)]
    simp
  have hvPos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hGibbsIneq : 0 ≤ Real.log ((vPrior : ℝ) / (v : ℝ)) + (v : ℝ) / (vPrior : ℝ) - 1 := by
    have hRatioPos : (0 : ℝ) < (v : ℝ) / (vPrior : ℝ) := by
      have hvP : (0 : ℝ) < (vPrior : ℝ) := by
        change (0 : ℝ) < 1 / 16
        norm_num
      exact div_pos hvPos hvP
    have hLog := Real.log_le_sub_one_of_pos hRatioPos
    have hInv : Real.log ((vPrior : ℝ) / (v : ℝ)) = -Real.log ((v : ℝ) / (vPrior : ℝ)) := by
      rw [← inv_div (v : ℝ) (vPrior : ℝ), Real.log_inv]
    linarith
  have hKLGe : (800 : ℝ) ≤ (klDiv qSharp π).toReal := by
    rw [hPiEq, h1D.2]
    have hvP : (vPrior : ℝ) = 1 / 16 := rfl
    rw [hvP] at hGibbsIneq ⊢
    nlinarith [hGibbsIneq]
  have hEmpNN : 0 ≤ ∫ w, empRisk s (ℓ w) ∂qSharp := by
    refine integral_nonneg fun w => ?_
    exact (contPacBayes_empRisk_mem_Icc (by omega) s (ℓ w) fun _ => by
      dsimp [ℓ]; split_ifs <;> norm_num).1
  have hLogNN : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by norm_num [δ])
  refine ⟨by rw [hPiEq]; exact h1D.1, ?_⟩
  have hTerm : (80 : ℝ) ≤ (klDiv qSharp π).toReal / lam := by
    dsimp only [lam]
    linarith
  have hLamPos : (0 : ℝ) < lam / (8 * (m : ℝ)) := by norm_num [lam, m]
  have hLogDivNN : 0 ≤ Real.log (1 / δ) / lam := div_nonneg hLogNN (by norm_num [lam])
  linarith

end StatisticalLearningBounds.ContinuousPACBayesAndCompression
