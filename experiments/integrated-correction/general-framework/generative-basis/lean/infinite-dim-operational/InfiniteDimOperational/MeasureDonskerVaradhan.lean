import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
import ProbabilityCore.DonskerVaradhan

/-!
# General Measure-Theoretic Donsker–Varadhan Duality & Zero-StandardBorel Markov-Kernel KL-DPI

Pillar B of `InfiniteDimOperational` (Row `WF0` / Frontier H1). Lifts
`ProbabilityCore.DonskerVaradhan` from finite full-support priors to arbitrary measurable spaces
`[MeasurableSpace α]` with ZERO `[StandardBorelSpace]` hypothesis:

1. **Exact Real Donsker–Varadhan Gap (`measure_dv_gap_eq_kl`):**
   Under full integrability hypotheses (`μ ≪ ν`, `klDiv μ ν ≠ ⊤`, `Integrable f μ`,
   `Integrable (fun x => Real.exp (θ * f x)) ν`, `0 < θ`), proves
   `measureRiskSensitive ν f θ - measureDVObjective ν f θ μ = θ⁻¹ * (klDiv μ (ν.tilted (θ * f))).toReal ≥ 0`.
2. **Tilted Gibbs Attainment & Uniqueness (`measure_dv_gibbs_attained`):**
   For bounded measurable `f` (and more generally integrable tilted first moment), `ν.tilted (θ * f)`
   is a probability measure with finite KL divergence to `ν` that uniquely maximizes
   `measureDVObjective ν f θ`.
3. **Monotonicity in Risk Sensitivity (`measure_riskSensitive_mono_theta`):**
   For `0 < θ₁ ≤ θ₂` and `Integrable (fun x => Real.exp (θ₂ * f x)) ν`, proves
   `measureRiskSensitive ν f θ₁ ≤ measureRiskSensitive ν f θ₂` via `convexOn_rpow` Jensen.
4. **Extended `ℝ≥0∞` Variational Formula (`measure_klDiv_eq_iSup_bounded`):**
   On ANY `[MeasurableSpace α]` (zero `StandardBorelSpace`), expresses `klDiv μ ν` as the `ℝ≥0∞`
   supremum over bounded measurable test functions `g : α → ℝ` by truncating the Radon–Nikodym
   density `r = (rnDeriv μ ν).toReal` BEFORE applying `Real.log` and taking a monotone `lintegral_iSup`.
5. **General Markov-Kernel KL-DPI (`measure_klDiv_markovKernel_dpi`):**
   For ANY Markov kernel `κ : Kernel α β` on arbitrary measurable spaces, proves
   `klDiv (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ klDiv μ ν` by pulling back bounded measurable test functions via
   `x ↦ ∫ y, g y ∂(κ x)` and applying pointwise exponential Jensen.
6. **Finite Simplex Recovery (`measure_dv_recovers_finite`):**
   On `[Fintype α] [DiscreteMeasurableSpace α]` with full-support prior `π`, recovers
   `ProbabilityCore.DonskerVaradhan.{riskSensitiveValue, dvObjective}` and `ProbabilityCore.klDiv`.

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, `native_decide`, or unnamed `instance`, and depend only on Lean's three
standard axioms via Mathlib.
-/

namespace InfiniteDimOperational

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

universe u v

/-! ## Section 1: Core Definitions & Bounded Integrability Helpers -/

/-- Measure-theoretic risk-sensitive certainty equivalent
`Λ_θ(f) = θ⁻¹ * log ∫ exp(θ * f) dν`. -/
noncomputable def measureRiskSensitive {α : Type u} [MeasurableSpace α]
    (ν : Measure α) (f : α → ℝ) (θ : ℝ) : ℝ :=
  θ⁻¹ * Real.log (∫ x, Real.exp (θ * f x) ∂ν)

/-- Measure-theoretic Donsker–Varadhan variational objective
`∫ f dμ - θ⁻¹ * (klDiv μ ν).toReal`. -/
noncomputable def measureDVObjective {α : Type u} [MeasurableSpace α]
    (ν : Measure α) (f : α → ℝ) (θ : ℝ) (μ : Measure α) : ℝ :=
  (∫ x, f x ∂μ) - θ⁻¹ * (klDiv μ ν).toReal

/-- Any bounded measurable real function on a finite measure space is integrable. -/
theorem integrable_of_measurable_bounded {α : Type u} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Integrable g μ :=
  (integrable_const C).mono' hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC x)

/-- If `g` is measurable and bounded by `C`, then `exp ∘ g` is integrable on any finite measure space. -/
theorem integrable_exp_of_measurable_bounded {α : Type u} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Integrable (fun x => Real.exp (g x)) μ :=
  integrable_of_measurable_bounded (Real.continuous_exp.measurable.comp hg)
    (C := Real.exp C) fun x => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self (g x)).trans (hC x))

/-! ## Section 2: Exact Real Donsker–Varadhan Gap & Gibbs Attainment -/

/-- **Exact Measure-Theoretic Donsker–Varadhan Gap Identity (`measure_dv_gap_eq_kl`):**
For probability measures `μ, ν`, `0 < θ`, `μ ≪ ν`, `klDiv μ ν ≠ ⊤`, `Integrable f μ`, and
`Integrable (fun x => Real.exp (θ * f x)) ν`, the variational gap equals
`θ⁻¹ * (klDiv μ (ν.tilted (fun x => θ * f x))).toReal`, with finite KL divergence to the tilted
law and nonnegative gap. -/
theorem measure_dv_gap_eq_kl {α : Type u} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℝ) {θ : ℝ} (hθ : 0 < θ)
    (h_ac : μ ≪ ν) (h_kl : klDiv μ ν ≠ ⊤)
    (hfμ : Integrable f μ) (hexp : Integrable (fun x => Real.exp (θ * f x)) ν) :
    measureRiskSensitive ν f θ - measureDVObjective ν f θ μ =
      θ⁻¹ * (klDiv μ (ν.tilted (fun x => θ * f x))).toReal ∧
    klDiv μ (ν.tilted (fun x => θ * f x)) ≠ ⊤ ∧
    0 ≤ θ⁻¹ * (klDiv μ (ν.tilted (fun x => θ * f x))).toReal := by
  let g : α → ℝ := fun x => θ * f x
  have h_int_llr : Integrable (llr μ ν) μ := (klDiv_ne_top_iff.mp h_kl).2
  have h_prob_tilt : IsProbabilityMeasure (ν.tilted g) := isProbabilityMeasure_tilted hexp
  have h_ac_tilt : μ ≪ ν.tilted g := h_ac.trans (absolutelyContinuous_tilted hexp)
  have hgμ : Integrable g μ := hfμ.const_mul θ
  have h_int_llr_tilt : Integrable (llr μ (ν.tilted g)) μ :=
    integrable_llr_tilted_right h_ac hgμ h_int_llr hexp
  have h_kl_tilt_ne_top : klDiv μ (ν.tilted g) ≠ ⊤ :=
    klDiv_ne_top h_ac_tilt h_int_llr_tilt
  have h_toReal_ν : (klDiv μ ν).toReal = ∫ x, llr μ ν x ∂μ :=
    toReal_klDiv_of_measure_eq h_ac (by simp only [measure_univ])
  have h_toReal_tilt : (klDiv μ (ν.tilted g)).toReal = ∫ x, llr μ (ν.tilted g) x ∂μ :=
    toReal_klDiv_of_measure_eq h_ac_tilt (by simp only [measure_univ])
  have h_int_eq :
      ∫ x, llr μ (ν.tilted g) x ∂μ =
        ∫ x, llr μ ν x ∂μ - ∫ x, g x ∂μ + Real.log (∫ x, Real.exp (g x) ∂ν) :=
    integral_llr_tilted_right h_ac hgμ hexp h_int_llr
  have hg_int : ∫ x, g x ∂μ = θ * ∫ x, f x ∂μ := integral_const_mul θ f
  have hθ0 : θ ≠ 0 := hθ.ne'
  refine ⟨?_, h_kl_tilt_ne_top, mul_nonneg (inv_nonneg.mpr hθ.le) ENNReal.toReal_nonneg⟩
  unfold measureRiskSensitive measureDVObjective
  rw [h_toReal_ν, h_toReal_tilt, h_int_eq, hg_int]
  field_simp [hθ0]
  ring

/-- Upper bound corollary: under the hypotheses of `measure_dv_gap_eq_kl`,
`measureDVObjective ν f θ μ ≤ measureRiskSensitive ν f θ`. -/
theorem measure_dvObjective_le_riskSensitive {α : Type u} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℝ) {θ : ℝ} (hθ : 0 < θ)
    (h_ac : μ ≪ ν) (h_kl : klDiv μ ν ≠ ⊤)
    (hfμ : Integrable f μ) (hexp : Integrable (fun x => Real.exp (θ * f x)) ν) :
    measureDVObjective ν f θ μ ≤ measureRiskSensitive ν f θ := by
  obtain ⟨hGap, _, hNonneg⟩ := measure_dv_gap_eq_kl μ ν f hθ h_ac h_kl hfμ hexp
  linarith

/-- **Tilted Gibbs Attainment under Integrable Tilted Moment (`measure_dv_gibbs_attained_of_integrable`):**
When `exp (θ * f)` and `f * exp (θ * f)` are `ν`-integrable, the exponentially tilted measure
`ν_θ := ν.tilted (fun x => θ * f x)` is a probability measure with `klDiv ν_θ ν ≠ ⊤` attaining
`measureRiskSensitive ν f θ`, uniquely among all probability measures with finite KL to `ν`
integrating `f`. -/
theorem measure_dv_gibbs_attained_of_integrable {α : Type u} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν]
    (f : α → ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hf_meas : AEMeasurable f ν)
    (hexp : Integrable (fun x => Real.exp (θ * f x)) ν)
    (hfexp : Integrable (fun x => f x * Real.exp (θ * f x)) ν) :
    let νθ := ν.tilted (fun x => θ * f x)
    IsProbabilityMeasure νθ ∧
    νθ ≪ ν ∧
    klDiv νθ ν ≠ ⊤ ∧
    measureDVObjective ν f θ νθ = measureRiskSensitive ν f θ ∧
    (∀ (μ : Measure α) [IsProbabilityMeasure μ],
      μ ≪ ν → klDiv μ ν ≠ ⊤ → Integrable f μ →
      (measureDVObjective ν f θ μ = measureRiskSensitive ν f θ ↔ μ = νθ)) := by
  intro νθ
  let g : α → ℝ := fun x => θ * f x
  have hProb : IsProbabilityMeasure νθ := isProbabilityMeasure_tilted hexp
  have hAC : νθ ≪ ν := tilted_absolutelyContinuous ν g
  have hf_int_tilt : Integrable f νθ := by
    rw [integrable_tilted_iff hexp]
    refine hfexp.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, mul_comm]
  have hg_aemeas : AEMeasurable g ν := hf_meas.const_mul θ
  have hllr_eq_ν : llr νθ ν =ᵐ[ν] fun x => g x - Real.log (∫ z, Real.exp (g z) ∂ν) := by
    filter_upwards [llr_tilted_left (μ := ν) (ν := ν) Measure.AbsolutelyContinuous.rfl hexp hg_aemeas,
      llr_self ν] with x hx h0
    rw [hx, h0, Pi.zero_apply, add_zero]
  have hllr_eq_tilt : llr νθ ν =ᵐ[νθ] fun x => g x - Real.log (∫ z, Real.exp (g z) ∂ν) :=
    hAC.ae_eq hllr_eq_ν
  have hIntLLR : Integrable (llr νθ ν) νθ := by
    rw [integrable_congr hllr_eq_tilt]
    exact (hf_int_tilt.const_mul θ).sub (integrable_const _)
  have hKLNeTop : klDiv νθ ν ≠ ⊤ := klDiv_ne_top hAC hIntLLR
  have hAtt : measureDVObjective ν f θ νθ = measureRiskSensitive ν f θ := by
    obtain ⟨hGap, _, _⟩ := measure_dv_gap_eq_kl νθ ν f hθ hAC hKLNeTop hf_int_tilt hexp
    rw [klDiv_self νθ, ENNReal.toReal_zero, mul_zero] at hGap
    linarith
  refine ⟨hProb, hAC, hKLNeTop, hAtt, ?_⟩
  intro μ _ hμ_ac hμ_kl hfμ
  obtain ⟨hGap, hTiltNeTop, _⟩ := measure_dv_gap_eq_kl μ ν f hθ hμ_ac hμ_kl hfμ hexp
  have hInvNe : θ⁻¹ ≠ 0 := inv_ne_zero hθ.ne'
  constructor
  · intro hEq
    have hZero : θ⁻¹ * (klDiv μ νθ).toReal = 0 := by linarith
    have hToReal0 : (klDiv μ νθ).toReal = 0 := (mul_eq_zero.mp hZero).resolve_left hInvNe
    have hKl0 : klDiv μ νθ = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff (klDiv μ νθ)).mp hToReal0 with h0 | htop
      · exact h0
      · exact absurd htop hTiltNeTop
    exact klDiv_eq_zero_iff.mp hKl0
  · intro hEq
    subst hEq
    exact hAtt

/-- **Tilted Gibbs Attainment for Bounded Measurable Observables (`measure_dv_gibbs_attained`):**
For any bounded measurable `f : α → ℝ` and `0 < θ`, all integrability hypotheses are satisfied
automatically and `ν.tilted (fun x => θ * f x)` is the unique maximizer of `measureDVObjective`. -/
theorem measure_dv_gibbs_attained {α : Type u} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν]
    (f : α → ℝ) {θ C : ℝ} (hθ : 0 < θ)
    (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ C) :
    let νθ := ν.tilted (fun x => θ * f x)
    IsProbabilityMeasure νθ ∧
    νθ ≪ ν ∧
    klDiv νθ ν ≠ ⊤ ∧
    measureDVObjective ν f θ νθ = measureRiskSensitive ν f θ ∧
    (∀ (μ : Measure α) [IsProbabilityMeasure μ],
      μ ≪ ν → klDiv μ ν ≠ ⊤ →
      (measureDVObjective ν f θ μ = measureRiskSensitive ν f θ ↔ μ = νθ)) := by
  have hg_meas : Measurable (fun x => θ * f x) := measurable_const.mul hf_meas
  have hC0 : 0 ≤ C := by
    by_cases hα : Nonempty α
    · obtain ⟨x₀⟩ := hα
      exact (abs_nonneg (f x₀)).trans (hf_bdd x₀)
    · exfalso
      have h0 : ν Set.univ = 0 := by
        have huniv : (Set.univ : Set α) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x _ => hα ⟨x⟩
        rw [huniv, measure_empty]
      have h1 : ν Set.univ = 1 := measure_univ
      rw [h0] at h1
      exact zero_ne_one h1
  have hg_bdd : ∀ x, |θ * f x| ≤ θ * C := fun x => by
    rw [abs_mul, abs_of_pos hθ]
    exact mul_le_mul_of_nonneg_left (hf_bdd x) hθ.le
  have hexp : Integrable (fun x => Real.exp (θ * f x)) ν :=
    integrable_exp_of_measurable_bounded hg_meas hg_bdd
  have hfexp : Integrable (fun x => f x * Real.exp (θ * f x)) ν :=
    integrable_of_measurable_bounded (hf_meas.mul (Real.continuous_exp.measurable.comp hg_meas))
      (C := C * Real.exp (θ * C)) fun x => by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (hf_bdd x)
          (Real.exp_le_exp.mpr ((le_abs_self _).trans (hg_bdd x)))
          (Real.exp_pos _).le hC0
  obtain ⟨hProb, hAC, hKL, hAtt, hUniq⟩ :=
    measure_dv_gibbs_attained_of_integrable ν f hθ hf_meas.aemeasurable hexp hfexp
  refine ⟨hProb, hAC, hKL, hAtt, ?_⟩
  intro μ _ hμ_ac hμ_kl
  exact hUniq μ hμ_ac hμ_kl (integrable_of_measurable_bounded hf_meas hf_bdd)

/-! ## Section 3: Monotonicity in Risk-Sensitivity Parameter `θ` -/

/-- **Monotonicity of Risk-Sensitive Value in `θ` (`measure_riskSensitive_mono_theta`):**
For any measurable `f : α → ℝ` and `0 < θ₁ ≤ θ₂` with `Integrable (fun x => Real.exp (θ₂ * f x)) ν`,
`measureRiskSensitive ν f θ₁ ≤ measureRiskSensitive ν f θ₂`, proved via `convexOn_rpow` Jensen
(requiring no boundedness of `f`). -/
theorem measure_riskSensitive_mono_theta {α : Type u} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν]
    (f : α → ℝ) {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hle : θ₁ ≤ θ₂)
    (hf_meas : Measurable f)
    (hexp₂ : Integrable (fun x => Real.exp (θ₂ * f x)) ν) :
    measureRiskSensitive ν f θ₁ ≤ measureRiskSensitive ν f θ₂ := by
  have hθ₂ : 0 < θ₂ := lt_of_lt_of_le hθ₁ hle
  set p : ℝ := θ₂ / θ₁
  have hp1 : 1 ≤ p := (one_le_div hθ₁).mpr hle
  have hp0 : 0 ≤ p := le_trans zero_le_one hp1
  have hexp₁ : Integrable (fun x => Real.exp (θ₁ * f x)) ν := by
    refine ((integrable_const (1 : ℝ)).add hexp₂).mono'
      (Real.continuous_exp.measurable.comp (measurable_const.mul hf_meas)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    dsimp only [Pi.add_apply]
    rcases le_total (f x) 0 with hfx | hfx
    · have h1 : Real.exp (θ₁ * f x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ₁.le hfx)
      linarith [Real.exp_pos (θ₂ * f x)]
    · have h2 : Real.exp (θ₁ * f x) ≤ Real.exp (θ₂ * f x) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle hfx)
      linarith
  have hcomp_eq : (fun x => (Real.exp (θ₁ * f x)) ^ p) = fun x => Real.exp (θ₂ * f x) := by
    funext x
    rw [← Real.exp_mul]
    congr 1
    dsimp only [p]
    field_simp [hθ₁.ne']
  have hJensen :
      (∫ x, Real.exp (θ₁ * f x) ∂ν) ^ p ≤ ∫ x, (Real.exp (θ₁ * f x)) ^ p ∂ν :=
    (convexOn_rpow hp1).map_integral_le
      (Real.continuous_rpow_const hp0).continuousOn
      isClosed_Ici
      (Filter.Eventually.of_forall fun x => (Real.exp_pos (θ₁ * f x)).le)
      hexp₁
      (by simpa only [Function.comp_def, hcomp_eq] using hexp₂)
  rw [hcomp_eq] at hJensen
  have hZ₁_pos : 0 < ∫ x, Real.exp (θ₁ * f x) ∂ν := integral_exp_pos hexp₁
  have hLogLe :
      Real.log ((∫ x, Real.exp (θ₁ * f x) ∂ν) ^ p) ≤ Real.log (∫ x, Real.exp (θ₂ * f x) ∂ν) :=
    Real.log_le_log (Real.rpow_pos_of_pos hZ₁_pos p) hJensen
  rw [Real.log_rpow hZ₁_pos] at hLogLe
  unfold measureRiskSensitive
  have hDiv := mul_le_mul_of_nonneg_left hLogLe (inv_nonneg.mpr hθ₂.le)
  have hLhs : θ₂⁻¹ * (p * Real.log (∫ x, Real.exp (θ₁ * f x) ∂ν)) =
      θ₁⁻¹ * Real.log (∫ x, Real.exp (θ₁ * f x) ∂ν) := by
    dsimp only [p]
    field_simp [hθ₁.ne', hθ₂.ne']
  rwa [hLhs] at hDiv

/-! ## Section 4: Extended `ℝ≥0∞` Variational Formula (Zero `StandardBorelSpace`) -/

/-- Truncated log-density test function `g_n(x) = log (max (exp (-n)) (min (r x) (exp n)))`
truncating the Radon–Nikodym density `r` BEFORE taking `Real.log`. -/
noncomputable def truncLogDensity (r : α → ℝ) (n : ℕ) (x : α) : ℝ :=
  Real.log (max (Real.exp (-(n : ℝ))) (min (r x) (Real.exp (n : ℝ))))

theorem truncLogDensity_measurable {α : Type u} [MeasurableSpace α]
    {r : α → ℝ} (hr : Measurable r) (n : ℕ) :
    Measurable (truncLogDensity r n) :=
  Real.measurable_log.comp (measurable_const.max (hr.min measurable_const))

theorem truncLogDensity_abs_le {α : Type u} (r : α → ℝ) (n : ℕ) (x : α) :
    |truncLogDensity r n x| ≤ (n : ℝ) := by
  unfold truncLogDensity
  have hlo_pos : 0 < Real.exp (-(n : ℝ)) := Real.exp_pos _
  have hlo : Real.exp (-(n : ℝ)) ≤ max (Real.exp (-(n : ℝ))) (min (r x) (Real.exp (n : ℝ))) :=
    le_max_left _ _
  have hhi : max (Real.exp (-(n : ℝ))) (min (r x) (Real.exp (n : ℝ))) ≤ Real.exp (n : ℝ) :=
    max_le (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])) (min_le_right _ _)
  have hLogLo : -(n : ℝ) ≤ Real.log (max (Real.exp (-(n : ℝ))) (min (r x) (Real.exp (n : ℝ)))) := by
    have h := Real.log_le_log hlo_pos hlo
    rwa [Real.log_exp] at h
  have hLogHi : Real.log (max (Real.exp (-(n : ℝ))) (min (r x) (Real.exp (n : ℝ)))) ≤ (n : ℝ) := by
    have h := Real.log_le_log (lt_of_lt_of_le hlo_pos hlo) hhi
    rwa [Real.log_exp] at h
  exact abs_le.mpr ⟨hLogLo, hLogHi⟩

theorem exp_truncLogDensity_le {α : Type u} {r : α → ℝ} (hr0 : ∀ x, 0 ≤ r x) (n : ℕ) (x : α) :
    Real.exp (truncLogDensity r n x) ≤ Real.exp (-(n : ℝ)) + r x := by
  unfold truncLogDensity
  have hpos : 0 < max (Real.exp (-(n : ℝ))) (min (r x) (Real.exp (n : ℝ))) :=
    lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  rw [Real.exp_log hpos]
  refine max_le (by linarith [hr0 x]) ?_
  have hmin : min (r x) (Real.exp (n : ℝ)) ≤ r x := min_le_left _ _
  have hexp : 0 < Real.exp (-(n : ℝ)) := Real.exp_pos _
  linarith

theorem truncLogDensity_klFun_le_of_le_exp {r : ℝ} (hr0 : 0 ≤ r) {n : ℕ}
    (hr_le : r ≤ Real.exp (n : ℝ)) :
    klFun r ≤ r * Real.log (max (Real.exp (-(n : ℝ))) (min r (Real.exp (n : ℝ)))) + 1 - r := by
  rw [min_eq_left hr_le, klFun_apply]
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp
  · have hlog_le : Real.log r ≤ Real.log (max (Real.exp (-(n : ℝ))) r) :=
      Real.log_le_log hr_pos (le_max_right _ _)
    have hmul : r * Real.log r ≤ r * Real.log (max (Real.exp (-(n : ℝ))) r) :=
      mul_le_mul_of_nonneg_left hlog_le hr0
    linarith

theorem truncLogDensity_integrand_nonneg {r : ℝ} (hr0 : 0 ≤ r) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ r * Real.log (max (Real.exp (-(n : ℝ))) (min r (Real.exp (n : ℝ)))) + 1 - r := by
  rcases le_total r (Real.exp (n : ℝ)) with hr_le | hr_ge
  · exact (klFun_nonneg hr0).trans (truncLogDensity_klFun_le_of_le_exp hr0 hr_le)
  · rw [min_eq_right hr_ge,
      max_eq_right (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])),
      Real.log_exp]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith

/-- **Extended `ℝ≥0∞` Donsker–Varadhan Variational Formula (`measure_klDiv_eq_iSup_bounded`):**
For ANY measurable space `[MeasurableSpace α]` (NO `StandardBorelSpace` hypothesis!) and ANY
probability measures `μ, ν`, `klDiv μ ν` equals the `ℝ≥0∞` supremum over all bounded measurable
functions `g : α → ℝ` of `ENNReal.ofReal (∫ g dμ - log ∫ exp(g) dν)`. -/
theorem measure_klDiv_eq_iSup_bounded {α : Type u} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv μ ν =
      ⨆ (g : α → ℝ) (_ : Measurable g) (_ : ∃ C : ℝ, ∀ x, |g x| ≤ C),
        ENNReal.ofReal ((∫ x, g x ∂μ) - Real.log (∫ x, Real.exp (g x) ∂ν)) := by
  set S : ℝ≥0∞ :=
    ⨆ (g : α → ℝ) (_ : Measurable g) (_ : ∃ C : ℝ, ∀ x, |g x| ≤ C),
      ENNReal.ofReal ((∫ x, g x ∂μ) - Real.log (∫ x, Real.exp (g x) ∂ν))
  apply le_antisymm
  · -- Direction (≤): `klDiv μ ν ≤ S`
    by_cases h_ac : μ ≪ ν
    · -- Case `μ ≪ ν`: truncate `r = (rnDeriv μ ν).toReal` before `Real.log` + MCT
      rw [klDiv_eq_lintegral_klFun_of_ac h_ac]
      let r : α → ℝ := fun x => (μ.rnDeriv ν x).toReal
      have hr_meas : Measurable r := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
      have hr0 : ∀ x, 0 ≤ r x := fun _ => ENNReal.toReal_nonneg
      have hr_int : Integrable r ν := Measure.integrable_toReal_rnDeriv
      have hr_integral : ∫ x, r x ∂ν = 1 := by
        rw [Measure.integral_toReal_rnDeriv h_ac, probReal_univ]
      let k : ℕ → α → ℝ≥0∞ := fun m x =>
        if r x ≤ Real.exp (m : ℝ) then ENNReal.ofReal (klFun (r x)) else 0
      have hk_meas : ∀ m, Measurable (k m) := fun m =>
        Measurable.ite (measurableSet_le hr_meas measurable_const)
          (ENNReal.measurable_ofReal.comp (measurable_klFun.comp hr_meas))
          measurable_const
      have hk_mono : Monotone k := by
        intro m₁ m₂ hm x
        dsimp only [k]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exfalso
          exact h2 (h1.trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr hm)))
        · exact zero_le
        · exact le_rfl
      have hk_iSup : (fun x => ENNReal.ofReal (klFun (r x))) = fun x => ⨆ m : ℕ, k m x := by
        funext x
        apply le_antisymm
        · obtain ⟨m, hm⟩ := exists_nat_ge (r x)
          have hrx : r x ≤ Real.exp (m : ℝ) := hm.trans (by linarith [Real.add_one_le_exp (m : ℝ)])
          calc ENNReal.ofReal (klFun (r x)) = k m x := by simp only [k, if_pos hrx]
            _ ≤ ⨆ n : ℕ, k n x := le_iSup (fun n => k n x) m
        · refine iSup_le fun m => ?_
          dsimp only [k]
          split_ifs
          · exact le_rfl
          · exact zero_le
      rw [show (fun x => ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal)) = fun x => ⨆ m : ℕ, k m x from hk_iSup,
        lintegral_iSup hk_meas hk_mono]
      refine iSup_le fun m₀ => ?_
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ((ε : ℝ)⁻¹)
      let m : ℕ := max (max m₀ 1) N
      have hm₀ : m₀ ≤ m := le_trans (le_max_left m₀ 1) (le_max_left _ _)
      have hm1 : 1 ≤ m := le_trans (le_max_right m₀ 1) (le_max_left _ _)
      have hmN : N ≤ m := le_max_right _ _
      have hexp_le_ε : Real.exp (-(m : ℝ)) ≤ (ε : ℝ) := by
        have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
        have hm_gt : (ε : ℝ)⁻¹ < (m : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hmN)
        have h1 : (ε : ℝ)⁻¹ < Real.exp (m : ℝ) :=
          lt_of_lt_of_le hm_gt (by linarith [Real.add_one_le_exp (m : ℝ)])
        rw [Real.exp_neg]
        have h2 : (Real.exp (m : ℝ))⁻¹ ≤ ((ε : ℝ)⁻¹)⁻¹ :=
          inv_anti₀ (inv_pos.mpr hε_pos) h1.le
        rwa [inv_inv] at h2
      let gm : α → ℝ := truncLogDensity r m
      have hgm_meas : Measurable gm := truncLogDensity_measurable hr_meas m
      have hgm_bdd : ∀ x, |gm x| ≤ (m : ℝ) := truncLogDensity_abs_le r m
      let hm_fn : α → ℝ := fun x => r x * gm x + 1 - r x
      have hrm_int : Integrable (fun x => r x * gm x) ν := by
        refine (hr_int.const_mul (m : ℝ)).mono'
          (hr_meas.mul hgm_meas).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr0 x)]
        calc r x * |gm x| ≤ r x * (m : ℝ) := mul_le_mul_of_nonneg_left (hgm_bdd x) (hr0 x)
          _ = (m : ℝ) * r x := mul_comm _ _
      have hhm_int : Integrable hm_fn ν :=
        (hrm_int.add (integrable_const (1 : ℝ))).sub hr_int
      have hhm_nonneg : ∀ x, 0 ≤ hm_fn x := fun x =>
        truncLogDensity_integrand_nonneg (hr0 x) hm1
      have hhm_integral : ∫ x, hm_fn x ∂ν = ∫ x, gm x ∂μ := by
        change ∫ x, (r x * gm x + 1 - r x) ∂ν = ∫ x, gm x ∂μ
        have h1 : Integrable (fun x => r x * gm x + 1) ν := hrm_int.add (integrable_const (1 : ℝ))
        rw [integral_sub h1 hr_int,
          integral_add hrm_int (integrable_const (1 : ℝ)),
          integral_const, probReal_univ, smul_eq_mul, one_mul, hr_integral,
          add_sub_cancel_right]
        simp_rw [← smul_eq_mul]
        exact integral_rnDeriv_smul h_ac
      have hExpInt : Integrable (fun x => Real.exp (gm x)) ν :=
        integrable_exp_of_measurable_bounded hgm_meas hgm_bdd
      have hExpIntLe : ∫ x, Real.exp (gm x) ∂ν ≤ Real.exp (-(m : ℝ)) + 1 := by
        calc ∫ x, Real.exp (gm x) ∂ν
            ≤ ∫ x, (Real.exp (-(m : ℝ)) + r x) ∂ν :=
              integral_mono hExpInt ((integrable_const _).add hr_int)
                (exp_truncLogDensity_le hr0 m)
          _ = Real.exp (-(m : ℝ)) + 1 := by
              rw [integral_add (integrable_const _) hr_int, integral_const, probReal_univ,
                smul_eq_mul, one_mul, hr_integral]
      have hLogLe : Real.log (∫ x, Real.exp (gm x) ∂ν) ≤ Real.exp (-(m : ℝ)) := by
        have hZpos : 0 < ∫ x, Real.exp (gm x) ∂ν := integral_exp_pos hExpInt
        calc Real.log (∫ x, Real.exp (gm x) ∂ν)
            ≤ Real.log (Real.exp (-(m : ℝ)) + 1) := Real.log_le_log hZpos hExpIntLe
          _ ≤ (Real.exp (-(m : ℝ)) + 1) - 1 :=
              Real.log_le_sub_one_of_pos (by positivity)
          _ = Real.exp (-(m : ℝ)) := by ring
      have hkm_le_hm : ∀ x, k m x ≤ ENNReal.ofReal (hm_fn x) := fun x => by
        dsimp only [k, hm_fn, gm, truncLogDensity]
        split_ifs with hx
        · exact ENNReal.ofReal_le_ofReal (truncLogDensity_klFun_le_of_le_exp (hr0 x) hx)
        · exact zero_le
      have hObjLeS :
          ENNReal.ofReal ((∫ x, gm x ∂μ) - Real.log (∫ x, Real.exp (gm x) ∂ν)) ≤ S :=
        le_iSup_of_le gm (le_iSup_of_le hgm_meas (le_iSup_of_le ⟨(m : ℝ), hgm_bdd⟩ le_rfl))
      calc ∫⁻ x, k m₀ x ∂ν
          ≤ ∫⁻ x, k m x ∂ν := lintegral_mono (hk_mono hm₀)
        _ ≤ ∫⁻ x, ENNReal.ofReal (hm_fn x) ∂ν := lintegral_mono hkm_le_hm
        _ = ENNReal.ofReal (∫ x, hm_fn x ∂ν) :=
            (ofReal_integral_eq_lintegral_ofReal hhm_int (Filter.Eventually.of_forall hhm_nonneg)).symm
        _ = ENNReal.ofReal (∫ x, gm x ∂μ) := by rw [hhm_integral]
        _ = ENNReal.ofReal (((∫ x, gm x ∂μ) - Real.log (∫ x, Real.exp (gm x) ∂ν)) +
              Real.log (∫ x, Real.exp (gm x) ∂ν)) := by ring_nf
        _ ≤ ENNReal.ofReal ((∫ x, gm x ∂μ) - Real.log (∫ x, Real.exp (gm x) ∂ν)) +
              ENNReal.ofReal (Real.log (∫ x, Real.exp (gm x) ∂ν)) :=
            ENNReal.ofReal_add_le
        _ ≤ S + ENNReal.ofReal (Real.exp (-(m : ℝ))) :=
            add_le_add hObjLeS (ENNReal.ofReal_le_ofReal hLogLe)
        _ ≤ S + (ε : ℝ≥0∞) := by
            refine add_le_add le_rfl ?_
            rw [← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal hexp_le_ε
    · -- Case `¬ μ ≪ ν`: `klDiv μ ν = ⊤` and indicator test functions make `S = ⊤`
      rw [klDiv_of_not_ac h_ac]
      have hS_top : S = ⊤ := by
        refine ENNReal.eq_top_of_forall_nnreal_le fun M => ?_
        have hEx : ∃ A : Set α, ν A = 0 ∧ μ A ≠ 0 := by
          by_contra hAll
          push Not at hAll
          exact h_ac (fun A hνA => hAll A hνA)
        obtain ⟨A, hνA, hμA⟩ := hEx
        obtain ⟨B, hAB, hB_meas, hνB⟩ := exists_measurable_superset_of_null hνA
        have hμB_ne : μ B ≠ 0 := fun h0 => hμA (measure_mono_null hAB h0)
        have hμB_pos : 0 < μ.real B := by
          rw [measureReal_def]
          exact ENNReal.toReal_pos hμB_ne (measure_ne_top μ B)
        let c : ℝ := (M : ℝ) / μ.real B
        have hc0 : 0 ≤ c := div_nonneg M.2 hμB_pos.le
        let g : α → ℝ := B.indicator (fun _ => c)
        have hg_meas : Measurable g := measurable_const.indicator hB_meas
        have hg_bdd : ∀ x, |g x| ≤ c := fun x => by
          dsimp only [g]
          by_cases hx : x ∈ B
          · rw [Set.indicator_of_mem hx, abs_of_nonneg hc0]
          · rw [Set.indicator_of_notMem hx, abs_zero]
            exact hc0
        have hIntμ : ∫ x, g x ∂μ = (M : ℝ) := by
          dsimp only [g]
          rw [integral_indicator_const c hB_meas, smul_eq_mul, mul_comm]
          exact div_mul_cancel₀ (M : ℝ) hμB_pos.ne'
        have hExpAe : (fun x => Real.exp (g x)) =ᵐ[ν] fun _ => (1 : ℝ) := by
          have hNotMem : ∀ᵐ x ∂ν, x ∉ B := by
            rw [ae_iff]
            simpa only [not_not] using hνB
          filter_upwards [hNotMem] with x hx
          simp only [g, Set.indicator_of_notMem hx, Real.exp_zero]
        have hIntν : ∫ x, Real.exp (g x) ∂ν = 1 := by
          rw [integral_congr_ae hExpAe, integral_const, probReal_univ, smul_eq_mul, one_mul]
        have hObj : ENNReal.ofReal ((∫ x, g x ∂μ) - Real.log (∫ x, Real.exp (g x) ∂ν)) = (M : ℝ≥0∞) := by
          rw [hIntμ, hIntν, Real.log_one, sub_zero, ENNReal.ofReal_coe_nnreal]
        rw [← hObj]
        exact le_iSup_of_le g (le_iSup_of_le hg_meas (le_iSup_of_le ⟨c, hg_bdd⟩ le_rfl))
      rw [hS_top]
  · -- Direction (≥): `S ≤ klDiv μ ν`
    refine iSup_le fun g => iSup_le fun hg => iSup_le fun ⟨C, hC⟩ => ?_
    by_cases h_kl : klDiv μ ν = ⊤
    · rw [h_kl]
      exact le_top
    · have h_ac : μ ≪ ν := (klDiv_ne_top_iff.mp h_kl).1
      have hgμ : Integrable g μ := integrable_of_measurable_bounded hg hC
      have hexp : Integrable (fun x => Real.exp (1 * g x)) ν := by
        simpa only [one_mul] using integrable_exp_of_measurable_bounded hg hC
      have hle := measure_dvObjective_le_riskSensitive μ ν g zero_lt_one h_ac h_kl hgμ hexp
      unfold measureDVObjective measureRiskSensitive at hle
      simp only [inv_one, one_mul] at hle
      have hsub : (∫ x, g x ∂μ) - Real.log (∫ x, Real.exp (g x) ∂ν) ≤ (klDiv μ ν).toReal := by
        linarith
      calc ENNReal.ofReal ((∫ x, g x ∂μ) - Real.log (∫ x, Real.exp (g x) ∂ν))
          ≤ ENNReal.ofReal (klDiv μ ν).toReal := ENNReal.ofReal_le_ofReal hsub
        _ = klDiv μ ν := ENNReal.ofReal_toReal h_kl

/-! ## Section 5: General Markov-Kernel KL-DPI (Zero `StandardBorelSpace`) -/

/-- Helper relating Bochner integration against `κ ∘ₘ μ` to iterated kernel integration. -/
theorem integral_measure_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] (μ : Measure α) [IsProbabilityMeasure μ]
    {g : β → ℝ} (hg : Integrable g (κ ∘ₘ μ)) :
    ∫ y, g y ∂(κ ∘ₘ μ) = ∫ x, ∫ y, g y ∂(κ x) ∂μ := by
  have h1 : Integrable g ((κ ∘ₖ Kernel.const Unit μ) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply]
  have h2 := ProbabilityTheory.Kernel.integral_comp h1
  simpa only [Measure.comp_eq_comp_const_apply, Kernel.const_apply] using h2

/-- **General Markov-Kernel KL Data Processing Inequality (`measure_klDiv_markovKernel_dpi`):**
For ANY Markov kernel `κ : Kernel α β` on arbitrary measurable spaces (zero `StandardBorelSpace`)
and ANY probability measures `μ, ν` on `α`, `klDiv (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ klDiv μ ν`. -/
theorem measure_klDiv_markovKernel_dpi {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ klDiv μ ν := by
  rw [measure_klDiv_eq_iSup_bounded (κ ∘ₘ μ) (κ ∘ₘ ν), measure_klDiv_eq_iSup_bounded μ ν]
  refine iSup_le fun g => iSup_le fun hg => iSup_le fun ⟨C, hC⟩ => ?_
  let Kg : α → ℝ := fun x => ∫ y, g y ∂(κ x)
  have hKg_meas : Measurable Kg := (hg.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hC0 : 0 ≤ C := by
    by_cases hβ : Nonempty β
    · obtain ⟨y₀⟩ := hβ
      exact (abs_nonneg (g y₀)).trans (hC y₀)
    · exfalso
      have h0 : (κ ∘ₘ μ) Set.univ = 0 := by
        have huniv : (Set.univ : Set β) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y _ => hβ ⟨y⟩
        rw [huniv, measure_empty]
      have h1 : (κ ∘ₘ μ) Set.univ = 1 := measure_univ
      rw [h0] at h1
      exact zero_ne_one h1
  have hKg_bdd : ∀ x, |Kg x| ≤ C := fun x => by
    dsimp only [Kg]
    calc |∫ y, g y ∂(κ x)|
        ≤ ∫ y, |g y| ∂(κ x) := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g
      _ ≤ ∫ _y, C ∂(κ x) :=
          integral_mono (integrable_of_measurable_bounded hg hC).abs (integrable_const C) hC
      _ = C := by simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hIntμ : ∫ y, g y ∂(κ ∘ₘ μ) = ∫ x, Kg x ∂μ :=
    integral_measure_comp κ μ (integrable_of_measurable_bounded hg hC)
  have hExpPointwise : ∀ x, Real.exp (Kg x) ≤ ∫ y, Real.exp (g y) ∂(κ x) := fun x => by
    have hgi : Integrable g (κ x) := integrable_of_measurable_bounded hg hC
    have hexpi : Integrable (Real.exp ∘ g) (κ x) :=
      integrable_exp_of_measurable_bounded hg hC
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hgi hexpi
  have hExpKgInt : Integrable (fun x => Real.exp (Kg x)) ν :=
    integrable_exp_of_measurable_bounded hKg_meas hKg_bdd
  have hKExpMeas : Measurable (fun x => ∫ y, Real.exp (g y) ∂(κ x)) :=
    ((Real.continuous_exp.measurable.comp hg).stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hKExpInt : Integrable (fun x => ∫ y, Real.exp (g y) ∂(κ x)) ν :=
    integrable_of_measurable_bounded hKExpMeas (C := Real.exp C) fun x => by
      have hnn : 0 ≤ ∫ y, Real.exp (g y) ∂(κ x) := integral_nonneg fun _ => (Real.exp_pos _).le
      rw [abs_of_nonneg hnn]
      calc ∫ y, Real.exp (g y) ∂(κ x)
          ≤ ∫ _y, Real.exp C ∂(κ x) :=
            integral_mono (integrable_exp_of_measurable_bounded hg hC) (integrable_const _)
              fun y => Real.exp_le_exp.mpr ((le_abs_self _).trans (hC y))
        _ = Real.exp C := by simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hExpIntLe : ∫ x, Real.exp (Kg x) ∂ν ≤ ∫ y, Real.exp (g y) ∂(κ ∘ₘ ν) := by
    rw [integral_measure_comp κ ν (integrable_exp_of_measurable_bounded hg hC)]
    exact integral_mono hExpKgInt hKExpInt hExpPointwise
  have hLogLe : Real.log (∫ x, Real.exp (Kg x) ∂ν) ≤ Real.log (∫ y, Real.exp (g y) ∂(κ ∘ₘ ν)) :=
    Real.log_le_log (integral_exp_pos hExpKgInt) hExpIntLe
  have hDiffLe :
      (∫ y, g y ∂(κ ∘ₘ μ)) - Real.log (∫ y, Real.exp (g y) ∂(κ ∘ₘ ν)) ≤
        (∫ x, Kg x ∂μ) - Real.log (∫ x, Real.exp (Kg x) ∂ν) := by
    rw [hIntμ]
    linarith
  calc ENNReal.ofReal ((∫ y, g y ∂(κ ∘ₘ μ)) - Real.log (∫ y, Real.exp (g y) ∂(κ ∘ₘ ν)))
      ≤ ENNReal.ofReal ((∫ x, Kg x ∂μ) - Real.log (∫ x, Real.exp (Kg x) ∂ν)) :=
        ENNReal.ofReal_le_ofReal hDiffLe
    _ ≤ ⨆ (h : α → ℝ) (_ : Measurable h) (_ : ∃ D : ℝ, ∀ x, |h x| ≤ D),
          ENNReal.ofReal ((∫ x, h x ∂μ) - Real.log (∫ x, Real.exp (h x) ∂ν)) :=
        le_iSup_of_le Kg (le_iSup_of_le hKg_meas (le_iSup_of_le ⟨C, hKg_bdd⟩ le_rfl))

/-! ## Section 6: Finite Discrete Recovery of `ProbabilityCore.DonskerVaradhan` -/

/-- Discrete measure associated to a nonnegative weight function `w : α → ℝ` on a finite
discrete measurable space. -/
noncomputable def discreteProbMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    (w : α → ℝ) : Measure α :=
  Measure.sum fun a : α => ENNReal.ofReal (w a) • Measure.dirac a

theorem discreteProbMeasure_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (w : α → ℝ) (a : α) :
    discreteProbMeasure w {a} = ENNReal.ofReal (w a) := by
  classical
  unfold discreteProbMeasure
  rw [Measure.sum_apply _ MeasurableSet.of_discrete, tsum_fintype]
  rw [Finset.sum_eq_single a]
  · simp [Measure.dirac_apply' a MeasurableSet.of_discrete]
  · intro b _ hba
    simp [Measure.dirac_apply' b MeasurableSet.of_discrete, hba]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

theorem discreteProbMeasure_isProbabilityMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {w : α → ℝ}
    (hw : ProbabilityCore.DonskerVaradhan.IsSimplexDist Finset.univ w) :
    IsProbabilityMeasure (discreteProbMeasure w) where
  measure_univ := by
    unfold discreteProbMeasure
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hw.1 a (Finset.mem_univ a)), hw.2,
      ENNReal.ofReal_one]

theorem integral_discreteProbMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {w : α → ℝ}
    (hw : ProbabilityCore.DonskerVaradhan.IsSimplexDist Finset.univ w) (g : α → ℝ) :
    ∫ a, g a ∂(discreteProbMeasure w) = ∑ a : α, w a * g a := by
  have hProb : IsProbabilityMeasure (discreteProbMeasure w) :=
    discreteProbMeasure_isProbabilityMeasure hw
  have hInt : Integrable g (discreteProbMeasure w) := Integrable.of_finite
  rw [integral_fintype hInt]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [measureReal_def, discreteProbMeasure_singleton, ENNReal.toReal_ofReal (hw.1 a (Finset.mem_univ a)),
    smul_eq_mul]

/-- **Finite Recovery of `ProbabilityCore.DonskerVaradhan` (`measure_dv_recovers_finite`):**
On `[Fintype α] [DiscreteMeasurableSpace α]` with a full-support prior `π` and any simplex
distribution `q`, `measureRiskSensitive`, `klDiv`, and `measureDVObjective` recover the exact
finite-simplex quantities of `ProbabilityCore.DonskerVaradhan`. -/
theorem measure_dv_recovers_finite {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α]
    (π q f : α → ℝ) (θ : ℝ)
    (hπ : ProbabilityCore.DonskerVaradhan.IsFullSupportPrior Finset.univ π)
    (hq : ProbabilityCore.DonskerVaradhan.IsSimplexDist Finset.univ q) :
    measureRiskSensitive (discreteProbMeasure π) f θ =
      ProbabilityCore.DonskerVaradhan.riskSensitiveValue Finset.univ π f θ ∧
    (klDiv (discreteProbMeasure q) (discreteProbMeasure π)).toReal =
      ProbabilityCore.klDiv Finset.univ q π ∧
    measureDVObjective (discreteProbMeasure π) f θ (discreteProbMeasure q) =
      ProbabilityCore.DonskerVaradhan.dvObjective Finset.univ π f θ q := by
  have hπSimp : ProbabilityCore.DonskerVaradhan.IsSimplexDist Finset.univ π :=
    ProbabilityCore.DonskerVaradhan.isSimplexDist_of_isFullSupportPrior hπ
  have hProbπ : IsProbabilityMeasure (discreteProbMeasure π) :=
    discreteProbMeasure_isProbabilityMeasure hπSimp
  have hProbq : IsProbabilityMeasure (discreteProbMeasure q) :=
    discreteProbMeasure_isProbabilityMeasure hq
  have hRisk : measureRiskSensitive (discreteProbMeasure π) f θ =
      ProbabilityCore.DonskerVaradhan.riskSensitiveValue Finset.univ π f θ := by
    unfold measureRiskSensitive ProbabilityCore.DonskerVaradhan.riskSensitiveValue
      ProbabilityCore.DonskerVaradhan.partitionFn
    rw [integral_discreteProbMeasure hπSimp, one_div]
  have hAC : discreteProbMeasure q ≪ discreteProbMeasure π := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hπs => ?_
    have hsum0 : ∑ a : α, ENNReal.ofReal (π a) * Measure.dirac a s = 0 := by
      unfold discreteProbMeasure at hπs
      rwa [Measure.sum_apply _ MeasurableSet.of_discrete, tsum_fintype] at hπs
    have hEmpty : ∀ a : α, a ∉ s := fun a has => by
      have ha0 : ENNReal.ofReal (π a) * Measure.dirac a s = 0 :=
        (Finset.sum_eq_zero_iff.mp hsum0) a (Finset.mem_univ a)
      rw [Measure.dirac_apply' a MeasurableSet.of_discrete, Set.indicator_of_mem has,
        Pi.one_apply, mul_one] at ha0
      have hpos : 0 < π a := hπ.1 a (Finset.mem_univ a)
      exact (ENNReal.ofReal_pos.mpr hpos).ne' ha0
    have hsEmpty : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr hEmpty
    rw [hsEmpty, measure_empty]
  have hrn : ∀ a : α,
      ((discreteProbMeasure q).rnDeriv (discreteProbMeasure π) a).toReal = q a / π a := by
    intro a
    have hwd := Measure.withDensity_rnDeriv_eq (discreteProbMeasure q) (discreteProbMeasure π) hAC
    have hEq := congrArg (fun m : Measure α => m {a}) hwd
    dsimp only at hEq
    rw [withDensity_apply _ MeasurableSet.of_discrete, lintegral_singleton,
      discreteProbMeasure_singleton, discreteProbMeasure_singleton] at hEq
    have hπpos : 0 < π a := hπ.1 a (Finset.mem_univ a)
    have hqnn : 0 ≤ q a := hq.1 a (Finset.mem_univ a)
    have htoReal := congrArg ENNReal.toReal hEq
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hπpos.le, ENNReal.toReal_ofReal hqnn] at htoReal
    exact (eq_div_iff hπpos.ne').mpr htoReal
  have hKL : (klDiv (discreteProbMeasure q) (discreteProbMeasure π)).toReal =
      ProbabilityCore.klDiv Finset.univ q π := by
    rw [toReal_klDiv_of_measure_eq hAC (by simp only [measure_univ]),
      integral_discreteProbMeasure hq]
    unfold ProbabilityCore.klDiv
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [llr, hrn a]
    rcases eq_or_lt_of_le (hq.1 a (Finset.mem_univ a)) with hq0 | hqpos
    · simp [← hq0]
    · rw [Real.log_div hqpos.ne' (hπ.1 a (Finset.mem_univ a)).ne']
  have hDV : measureDVObjective (discreteProbMeasure π) f θ (discreteProbMeasure q) =
      ProbabilityCore.DonskerVaradhan.dvObjective Finset.univ π f θ q := by
    unfold measureDVObjective ProbabilityCore.DonskerVaradhan.dvObjective
    rw [integral_discreteProbMeasure hq, hKL, one_div]
  exact ⟨hRisk, hKL, hDV⟩

end InfiniteDimOperational
