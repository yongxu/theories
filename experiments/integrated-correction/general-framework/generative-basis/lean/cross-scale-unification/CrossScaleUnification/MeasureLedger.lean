import InfiniteDimOperational.MeasureDonskerVaradhan
import CrossScaleUnification.ConditioningLedger

/-!
# General Measure-Theoretic Conditioning Ledger (`CrossScaleUnification.MeasureLedger`)

Rule-9 upward generalization of `ConditioningLedger` to arbitrary measurable spaces
`[MeasurableSpace α]` with ZERO `[StandardBorelSpace]` hypothesis, built directly on
`InfiniteDimOperational.MeasureDonskerVaradhan` (`WH1`, #115):

1. **`condMeasure`, `condMeasure_univ_eq_one`:** normalized conditioning `(ν E)⁻¹ • ν.restrict E`
   on any measurable event `E` with `0 < ν E` and `ν E ≠ ⊤`.
2. **`measure_kl_supported_chain_rule`:** exact measure-theoretic conditioning chain rule
   `(klDiv μ ν).toReal = (klDiv μ (condMeasure ν E)).toReal + Real.log (1 / (ν E).toReal)` for
   any probability measure `μ` supported in `E` (`μ Eᶜ = 0`) with `klDiv μ ν ≠ ⊤`.
3. **`measure_log_inv_mass_le_kl`:** general lower bound `Real.log (1 / (ν E).toReal) ≤ (klDiv μ ν).toReal`.
4. **`measure_dv_conditioning_gap_eq`:** exact `θ > 0` Donsker–Varadhan gap for `condMeasure ν E`
   via `InfiniteDimOperational.measure_dv_gap_eq_kl`.
5. **`measure_markovKernel_dpi_blindness`:** Markov-kernel data-processing blindness via
   `InfiniteDimOperational.measure_klDiv_markovKernel_dpi`: any downstream kernel `τ` reading
   through `κ` has zero KL divergence whenever `klDiv (κ ∘ₘ μ) (κ ∘ₘ ν) = 0`.
6. **`finite_conditioning_from_measure`:** exact recovery of `ConditioningLedger`'s finite
   `Finset.univ` conditioning chain rule and DV gap via `measure_dv_recovers_finite`.
-/

namespace CrossScaleUnification

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory
open InfiniteDimOperational

universe u v w

/-! ## 1. Normalized conditioning measure on arbitrary `[MeasurableSpace α]` -/

/-- Conditioning of measure `ν` onto `E`: `(ν E)⁻¹ • ν.restrict E`. -/
noncomputable def condMeasure {α : Type u} [MeasurableSpace α]
    (ν : Measure α) (E : Set α) : Measure α :=
  (ν E)⁻¹ • ν.restrict E

/-- When `0 < ν E` and `ν E ≠ ⊤`, `condMeasure ν E` has total mass `1`. -/
theorem condMeasure_univ_eq_one {α : Type u} [MeasurableSpace α]
    (ν : Measure α) (E : Set α) (hPos : 0 < ν E) (hTop : ν E ≠ ⊤) :
    condMeasure ν E Set.univ = 1 := by
  unfold condMeasure
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hPos.ne' hTop

/-- `condMeasure ν E` is absolutely continuous with respect to `ν`. -/
theorem condMeasure_ac {α : Type u} [MeasurableSpace α]
    (ν : Measure α) (E : Set α) :
    condMeasure ν E ≪ ν := by
  unfold condMeasure
  have h1 : ν.restrict E ≪ ν := Measure.restrict_le_self.absolutelyContinuous
  exact h1.smul_left ((ν E)⁻¹)

/-- A probability measure `μ` with `μ Eᶜ = 0` and `μ ≪ ν` is absolutely continuous with respect
to `ν.restrict E`. -/
theorem ac_restrict_of_compl_zero {α : Type u} [MeasurableSpace α]
    {μ ν : Measure α} {E : Set α}
    (h_ac : μ ≪ ν) (hμEc : μ Eᶜ = 0) :
    μ ≪ ν.restrict E := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hνA => ?_
  rw [Measure.restrict_apply hA] at hνA
  have hAE : μ (A ∩ E) = 0 := h_ac hνA
  have hAEc : μ (A ∩ Eᶜ) = 0 := measure_mono_null Set.inter_subset_right hμEc
  have hSub : A ⊆ (A ∩ E) ∪ (A ∩ Eᶜ) := fun x hx => by
    by_cases hxE : x ∈ E
    · exact Or.inl ⟨hx, hxE⟩
    · exact Or.inr ⟨hx, hxE⟩
  exact measure_mono_null hSub (measure_union_null hAE hAEc)

/-! ## 2. Measure-theoretic conditioning chain rule & support bound -/

/-- **General Measure-Theoretic Conditioning Chain Rule (`measure_kl_supported_chain_rule`):**
For probability measures `μ, ν` on any `[MeasurableSpace α]` (zero `StandardBorelSpace`), a
measurable set `E` with `μ Eᶜ = 0`, `0 < ν E`, `ν E ≠ ⊤`, and `klDiv μ ν ≠ ⊤`:
`klDiv μ (condMeasure ν E) ≠ ⊤` and
`(klDiv μ ν).toReal = (klDiv μ (condMeasure ν E)).toReal + Real.log (1 / (ν E).toReal)`. -/
theorem measure_kl_supported_chain_rule {α : Type u} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (E : Set α) (hE : MeasurableSet E)
    (h_kl : klDiv μ ν ≠ ⊤) (hμEc : μ Eᶜ = 0)
    (hνE_pos : 0 < ν E) :
    klDiv μ (condMeasure ν E) ≠ ⊤ ∧
      (klDiv μ ν).toReal =
        (klDiv μ (condMeasure ν E)).toReal + Real.log (1 / (ν E).toReal) := by
  have h_ac : μ ≪ ν := (klDiv_ne_top_iff.mp h_kl).1
  have h_int_llr : Integrable (llr μ ν) μ := (klDiv_ne_top_iff.mp h_kl).2
  have hνE_top : ν E ≠ ⊤ := measure_ne_top ν E
  have hProbCond : IsProbabilityMeasure (condMeasure ν E) :=
    ⟨condMeasure_univ_eq_one ν E hνE_pos hνE_top⟩
  have h_ac_res : μ ≪ ν.restrict E := ac_restrict_of_compl_zero h_ac hμEc
  have h_ae_mem : ∀ᵐ x ∂μ, x ∈ E := by
    rw [ae_iff]
    exact hμEc
  have hμ_res : μ.restrict E = μ := Measure.restrict_eq_self_of_ae_mem h_ae_mem
  have h_wd : μ = 0 + (ν.restrict E).withDensity (μ.rnDeriv ν) := by
    rw [zero_add, ← Measure.restrict_withDensity hE, Measure.withDensity_rnDeriv_eq μ ν h_ac, hμ_res]
  have h_rn_eq : μ.rnDeriv ν =ᵐ[ν.restrict E] μ.rnDeriv (ν.restrict E) :=
    Measure.eq_rnDeriv (Measure.measurable_rnDeriv μ ν) MutuallySingular.zero_left h_wd
  have h_llr_res : llr μ (ν.restrict E) =ᵐ[μ] llr μ ν := by
    filter_upwards [h_ac_res.ae_le h_rn_eq] with x hx
    simp only [llr, hx]
  let c : ℝ≥0∞ := (ν E)⁻¹
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr hνE_top
  have hc_top : c ≠ ⊤ := ENNReal.inv_ne_top.mpr hνE_pos.ne'
  have h_llr_smul :
      llr μ (condMeasure ν E) =ᵐ[μ] fun x => llr μ (ν.restrict E) x - Real.log c.toReal :=
    llr_smul_right h_ac_res c hc0 hc_top
  have h_llr_cond :
      llr μ (condMeasure ν E) =ᵐ[μ] fun x => llr μ ν x - Real.log (1 / (ν E).toReal) := by
    filter_upwards [h_llr_smul, h_llr_res] with x hx1 hx2
    rw [hx1, hx2]
    congr 2
    simp only [c, ENNReal.toReal_inv, one_div]
  have h_int_cond : Integrable (llr μ (condMeasure ν E)) μ := by
    rw [integrable_congr h_llr_cond]
    exact h_int_llr.sub (integrable_const _)
  have h_ac_cond : μ ≪ condMeasure ν E :=
    h_ac_res.trans (Measure.absolutelyContinuous_smul hc0)
  have h_kl_cond_ne_top : klDiv μ (condMeasure ν E) ≠ ⊤ :=
    klDiv_ne_top h_ac_cond h_int_cond
  have h_toReal_ν : (klDiv μ ν).toReal = ∫ x, llr μ ν x ∂μ :=
    toReal_klDiv_of_measure_eq h_ac (by simp only [measure_univ])
  have h_toReal_cond : (klDiv μ (condMeasure ν E)).toReal = ∫ x, llr μ (condMeasure ν E) x ∂μ :=
    toReal_klDiv_of_measure_eq h_ac_cond (by simp only [measure_univ])
  have h_int_eq :
      ∫ x, llr μ (condMeasure ν E) x ∂μ =
        (∫ x, llr μ ν x ∂μ) - Real.log (1 / (ν E).toReal) := by
    rw [integral_congr_ae h_llr_cond, integral_sub h_int_llr (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine ⟨h_kl_cond_ne_top, ?_⟩
  rw [h_toReal_ν, h_toReal_cond, h_int_eq]
  ring

/-- **Measure-Theoretic Support Bound (`measure_log_inv_mass_le_kl`):**
Every probability measure supported inside `E` has divergence at least `log (1 / (ν E).toReal)`. -/
theorem measure_log_inv_mass_le_kl {α : Type u} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (E : Set α) (hE : MeasurableSet E)
    (h_kl : klDiv μ ν ≠ ⊤) (hμEc : μ Eᶜ = 0)
    (hνE_pos : 0 < ν E) :
    Real.log (1 / (ν E).toReal) ≤ (klDiv μ ν).toReal := by
  have hChain := (measure_kl_supported_chain_rule μ ν E hE h_kl hμEc hνE_pos).2
  have hNonneg : 0 ≤ (klDiv μ (condMeasure ν E)).toReal := ENNReal.toReal_nonneg
  linarith

/-! ## 3. Measure-theoretic DV conditioning gap & Markov-kernel blindness -/

/-- **General Measure-Theoretic DV Conditioning Gap (`measure_dv_conditioning_gap_eq`):**
Joins `InfiniteDimOperational.measure_dv_gap_eq_kl` to `condMeasure ν E` on any measurable space. -/
theorem measure_dv_conditioning_gap_eq {α : Type u} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν]
    (E : Set α) (hνE_pos : 0 < ν E)
    (f : α → ℝ) {θ : ℝ} (hθ : 0 < θ)
    (h_kl_cond : klDiv (condMeasure ν E) ν ≠ ⊤)
    (hf_cond : Integrable f (condMeasure ν E))
    (hexp : Integrable (fun x => Real.exp (θ * f x)) ν) :
    let νE := condMeasure ν E
    measureRiskSensitive ν f θ -
        ((∫ x, f x ∂νE) - θ⁻¹ * (klDiv νE ν).toReal) =
      θ⁻¹ * (klDiv νE (ν.tilted (fun x => θ * f x))).toReal := by
  intro νE
  have hνE_top : ν E ≠ ⊤ := measure_ne_top ν E
  have hProbCond : IsProbabilityMeasure νE := ⟨condMeasure_univ_eq_one ν E hνE_pos hνE_top⟩
  have h_ac_cond : νE ≪ ν := condMeasure_ac ν E
  exact (measure_dv_gap_eq_kl νE ν f hθ h_ac_cond h_kl_cond hf_cond hexp).1

/-- **Markov-Kernel DPI Blindness (`measure_markovKernel_dpi_blindness`):**
If `μ` and `ν` are indistinguishable after passing through Markov kernel `κ` (`klDiv (κ ∘ₘ μ) (κ ∘ₘ ν) = 0`),
then any downstream Markov kernel `τ` factoring through `κ` also sees zero divergence
(`klDiv (τ ∘ₘ (κ ∘ₘ μ)) (τ ∘ₘ (κ ∘ₘ ν)) = 0`). -/
theorem measure_markovKernel_dpi_blindness {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (κ : Kernel α β) [IsMarkovKernel κ]
    (τ : Kernel β γ) [IsMarkovKernel τ]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hZero : klDiv (κ ∘ₘ μ) (κ ∘ₘ ν) = 0) :
    klDiv (τ ∘ₘ (κ ∘ₘ μ)) (τ ∘ₘ (κ ∘ₘ ν)) = 0 := by
  have hDPI := measure_klDiv_markovKernel_dpi τ (κ ∘ₘ μ) (κ ∘ₘ ν)
  rw [hZero] at hDPI
  exact le_antisymm hDPI (zero_le _)

/-! ## 4. Recovery of finite `ConditioningLedger` from the measure layer -/

/-- **Finite Recovery (`finite_conditioning_from_measure`):**
On `[Fintype α] [DiscreteMeasurableSpace α]`, `measureRiskSensitive`, `klDiv`, and
`measureDVObjective` recover `ConditioningLedger`'s finite conditioning chain rule and DV gap. -/
theorem finite_conditioning_from_measure {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (E : Finset α) (π q ℓ : α → ℝ) {θ : ℝ}
    (hπ : ProbabilityCore.DonskerVaradhan.IsFullSupportPrior Finset.univ π)
    (hq : ProbabilityCore.DonskerVaradhan.IsSimplexDist Finset.univ q)
    (hE : E.Nonempty) (hsupp : ∀ u ∈ (Finset.univ : Finset α), u ∉ E → q u = 0)
    (hθ : 0 < θ) :
    (klDiv (discreteProbMeasure q) (discreteProbMeasure π)).toReal =
      ProbabilityCore.klDiv E q (fun u => π u / ∑ v ∈ E, π v) +
        Real.log (1 / ∑ v ∈ E, π v) ∧
    measureRiskSensitive (discreteProbMeasure π) ℓ θ -
        ((∑ u ∈ Finset.univ, condLaw E π u * ℓ u) -
          (1 / θ) * Real.log (1 / ∑ v ∈ E, π v)) =
      (1 / θ) * ProbabilityCore.klDiv Finset.univ (condLaw E π)
        (ProbabilityCore.DonskerVaradhan.tiltedLaw Finset.univ π ℓ θ) := by
  have hRec := measure_dv_recovers_finite π q ℓ θ hπ hq
  have hChain := kl_supported_chain_rule Finset.univ E π q
    (fun u _ => hπ.1 u (Finset.mem_univ u)) hq (Finset.subset_univ E) hsupp
  have hDV := dv_conditioning_gap_eq Finset.univ E π ℓ hπ (Finset.subset_univ E) hE hθ
  exact ⟨hRec.2.1.trans hChain, by rw [hRec.1]; exact hDV⟩

end CrossScaleUnification
