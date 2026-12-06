import QuantumDeepFoundations.MeasurePBR
import CausalSpaceProjection.SituationalDiscrimination
import OperationalSpace.Base
import Mathlib.Tactic

/-!
# Relaxed, FGM-Correlated & Retrocausal PBR Loopholes (`QuantumFrontierFoundations.RelaxedPBR`)

Path 1 of Row `CFP8` (`QuantumFrontierFoundations`). Formalizes the three canonical relaxations of
the Pusey–Barrett–Rudolph (PBR) hypotheses over `QuantumDeepFoundations.MeasurePBR`,
`CausalSpaceProjection.SituationalDiscrimination`, and `OperationalSpace.Base`:

1. **Continuous `n = 2` FGM Copula & Extremal Fréchet–Hoeffding Countermodels:**
   - `fgmJointMeasure`: continuous 2-copy Farlie–Gumbel–Morgenstern (FGM) joint measure on
     `ℝ × ℝ` built over `epistemicMu0` and `epistemicMu1` (`3/2` density on `[0, 2/3]` and
     `[1/3, 1]`). Proves exact single-copy marginal preservation (`fgmJointMeasure_map_fst`,
     `fgmJointMeasure_map_snd`), while at `fgmExtremalTheta x := if x 0 = x 1 then -1 else 1`, the
     4-way Radon–Nikodym overlap wrt `unitSquareMeasure` drops strictly below the independent
     product `1 / 4` to at most `7 / 64` (`fgm_marginals_preserved_overlap_below_quarter`).
   - `frechetJointMeasure`: explicit piecewise `3 × 3` Fréchet–Hoeffding cell measure on
     `[0, 1] × [0, 1]` whose 4-way Radon–Nikodym overlap vanishes (`0`, since `(0, 0)` and `(1, 1)`
     are mutually singular) while preserving exact single-copy marginals `epistemicMu0`,
     `epistemicMu1` with single-copy overlap `1 / 2` (`extremal_nonproduct_zero_fourway_overlap_single_half`).
2. **Quantitative `δ`-Relaxed Preparation-Independence Bound:**
   - `JointPreparationModel Λ n κ` replaces `Measure.pi` with general joint probability measures
     `μJoint : (Fin n → Fin 2) → Measure (Fin n → Λ)`.
   - `measureTVDist`: total variation distance `sup_A |P.real A - Q.real A|` inducing an
     `OperationalSpace.Distinguishability` instance on probability measures.
   - `relaxed_pbr_overlap_le_of_tv_bound`: if `M` reproduces an antidistinguishable Born table and
     `measureTVDist (M.μJoint x) (M.prodRef x) ≤ δ` for all `x`, then
     `M.singleCopyOverlap ^ n ≤ (Fintype.card κ : ℝ) * δ`.
   - `relaxed_pbr_recovers_zero_at_delta_zero`: at `δ = 0` (`n > 0`), recovers `M.μ₀ ⟂ₘ M.μ₁` and
     zero Radon–Nikodym overlap (`measure_rnDeriv_sum_overlap_zero_of_mutuallySingular`).
   - `relaxed_pbr_converse_witness`: explicit `Fin 3`, `n = 2` witness with TV deviation `≤ 1 / 4`
     reproducing the exact 2-copy PBR Born table of `|0⟩, |+⟩` (`pbrTwoCopyProj`) while retaining
     single-copy overlap `1 / 2 > 0`.
3. **Retrocausal / Measurement-Dependent Loophole:**
   - `MeasurementDependentOnticModel Λ n κ` lets `μ x M` depend on the measurement context `M : κ`.
   - `measurement_dependent_epistemic_reproduces_born`: explicit single-bit (`M : Bool`)
     retrocausal epistemic witness reproducing both `Z^{⊗ 2}` and `pbrTwoCopyProj` on `|0⟩, |+⟩`
     (plus general `n`-copy `t ∈ (0, 1]` `pbrGeneralProj`) with positive single-copy overlap
     (`1 / 2` on `M = false` and `¬ (avgMu0 ⟂ₘ avgMu1)` across contexts).
   - `pbr_retrocausal_vs_independent_situational_split`: instantiates
     `CausalSpaceProjection.OperationalSituationSplit` to show Born tables alone form a
     `ProjectionAudit.Situational` fiber split between measurement-dependent epistemic models and
     measurement-independent `ψ`-ontic models.

## What Is Not Proved / Empirical Recognition Wall (Rule 2)

- Finite-copy empirical logs cannot certify exact preparation independence (`δ = 0`) or exact
  measurement independence (`I(Λ : M) = 0`): any observed agreement with quantum Born tables up to
  finite precision remains compatible with small `δ > 0` or `1`-bit measurement dependence (`验 ⊭`).
- What is proved is conditional on exact Born reproduction and exact TV / context hypotheses;
  applying these bounds to an experimental preparation source requires empirical premise
  recognition outside this formalization.
-/

namespace QuantumFrontierFoundations

open scoped BigOperators ENNReal NNReal Matrix Kronecker
open MeasureTheory QuantumOperatorLayer QuantumOnticFoundations QuantumDeepFoundations
open CausalSpaceProjection OperationalSpace ProjectionAudit

/-! ## Section 1: Continuous `n = 2` FGM Copula & Extremal Fréchet–Hoeffding Countermodels -/

/-- Select single-copy continuous epistemic preparation measure (`0 ↦ epistemicMu0`, `1 ↦ epistemicMu1`). -/
noncomputable def epistemicPrep (b : Fin 2) : Measure ℝ :=
  if b = 0 then epistemicMu0 else epistemicMu1

theorem epistemicPrep_zero : epistemicPrep 0 = epistemicMu0 := rfl

theorem epistemicPrep_one : epistemicPrep 1 = epistemicMu1 := by
  simp [epistemicPrep]

theorem epistemicPrep_isProbability (b : Fin 2) : IsProbabilityMeasure (epistemicPrep b) := by
  fin_cases b
  · exact epistemicMu0_isProbability
  · exact epistemicMu1_isProbability

/-- Cumulative distribution function of `epistemicPrep b` on `ℝ`. -/
noncomputable def epistemicCdf (b : Fin 2) (r : ℝ) : ℝ :=
  if b = 0 then
    (if r ≤ 0 then 0 else if 2 / 3 ≤ r then 1 else (3 / 2) * r)
  else
    (if r ≤ 1 / 3 then 0 else if 1 ≤ r then 1 else (3 / 2) * (r - 1 / 3))

theorem epistemicCdf_measurable (b : Fin 2) : Measurable (epistemicCdf b) := by
  by_cases hb : b = 0
  · subst hb
    have hEq : epistemicCdf 0 = fun r : ℝ =>
        if r ≤ 0 then 0 else if 2 / 3 ≤ r then 1 else (3 / 2) * r := by
      ext r; simp [epistemicCdf]
    rw [hEq]
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
        (measurable_const.mul measurable_id))
  · have hb1 : b = 1 :=
      Fin.ext (by have hlt := b.isLt; have hne : b.val ≠ 0 := fun h => hb (Fin.ext h); omega)
    subst hb1
    have hEq : epistemicCdf 1 = fun r : ℝ =>
        if r ≤ 1 / 3 then 0 else if 1 ≤ r then 1 else (3 / 2) * (r - 1 / 3) := by
      ext r; simp [epistemicCdf]
    rw [hEq]
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
        (measurable_const.mul (measurable_id.sub measurable_const)))

theorem epistemicCdf_mem_Icc (b : Fin 2) (r : ℝ) : epistemicCdf b r ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases b <;> dsimp [epistemicCdf] <;> split_ifs <;> constructor <;> linarith

/-- Centered uniform copula coordinate `1 - 2 * F_b(r) ∈ [-1, 1]`. -/
noncomputable def epistemicCenter (b : Fin 2) (r : ℝ) : ℝ :=
  1 - 2 * epistemicCdf b r

theorem epistemicCenter_measurable (b : Fin 2) : Measurable (epistemicCenter b) :=
  measurable_const.sub (measurable_const.mul (epistemicCdf_measurable b))

theorem epistemicCenter_mem_Icc (b : Fin 2) (r : ℝ) :
    epistemicCenter b r ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := epistemicCdf_mem_Icc b r
  dsimp [epistemicCenter]
  constructor <;> linarith [h.1, h.2]

theorem epistemicCenter_abs_le_one (b : Fin 2) (r : ℝ) : |epistemicCenter b r| ≤ 1 :=
  abs_le.mpr (epistemicCenter_mem_Icc b r)

/-- Centered coordinate `1 - 2 * F_b` has zero expectation under `epistemicPrep b`. -/
theorem integral_epistemicCenter (b : Fin 2) :
    ∫ r, epistemicCenter b r ∂(epistemicPrep b) = 0 := by
  fin_cases b
  · change ∫ r, epistemicCenter 0 r ∂(epistemicPrep 0) = 0
    rw [epistemicPrep_zero]
    unfold epistemicMu0
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    have hOn : Set.EqOn (epistemicCenter 0) (fun r : ℝ => 1 - 3 * r) (Set.Icc (0 : ℝ) (2 / 3)) := by
      intro r hr
      dsimp [epistemicCenter, epistemicCdf]
      rcases eq_or_lt_of_le hr.1 with rfl | hr0
      · norm_num
      · rcases eq_or_lt_of_le hr.2 with rfl | hr23
        · norm_num
        · have hnot0 : ¬ r ≤ 0 := not_le.mpr hr0
          have hnot23 : ¬ 2 / 3 ≤ r := not_le.mpr hr23
          simp only [hnot0, hnot23, ↓reduceIte]
          ring
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hcongr : ∫ r in Set.Ioc (0 : ℝ) (2 / 3), epistemicCenter 0 r =
        ∫ r in Set.Ioc (0 : ℝ) (2 / 3), (1 - 3 * r) :=
      setIntegral_congr_fun measurableSet_Ioc fun r hr => hOn ⟨hr.1.le, hr.2⟩
    rw [hcongr, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 / 3),
        HasDerivAt (fun t : ℝ => t - (3 / 2 : ℝ) * t ^ 2) (1 - 3 * x) x := by
      intro x _
      have hd := (hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).const_mul (3 / 2 : ℝ))
      convert hd using 1
      ring
    have hint : IntervalIntegrable (fun r : ℝ => 1 - 3 * r) volume 0 (2 / 3) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 (2 / 3)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num
  · change ∫ r, epistemicCenter 1 r ∂(epistemicPrep 1) = 0
    rw [epistemicPrep_one]
    unfold epistemicMu1
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    have hOn : Set.EqOn (epistemicCenter 1) (fun r : ℝ => 2 - 3 * r) (Set.Icc (1 / 3 : ℝ) 1) := by
      intro r hr
      dsimp [epistemicCenter, epistemicCdf]
      rcases eq_or_lt_of_le hr.1 with rfl | hr13
      · norm_num
      · rcases eq_or_lt_of_le hr.2 with rfl | hr1
        · norm_num
        · have hnot13 : ¬ r ≤ 1 / 3 := not_le.mpr hr13
          have hnot1 : ¬ 1 ≤ r := not_le.mpr hr1
          simp only [↓reduceIte, hnot13, hnot1]
          ring
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hcongr : ∫ r in Set.Ioc (1 / 3 : ℝ) 1, epistemicCenter 1 r =
        ∫ r in Set.Ioc (1 / 3 : ℝ) 1, (2 - 3 * r) :=
      setIntegral_congr_fun measurableSet_Ioc fun r hr => hOn ⟨hr.1.le, hr.2⟩
    rw [hcongr, ← intervalIntegral.integral_of_le (by norm_num : (1 / 3 : ℝ) ≤ 1)]
    have hderiv : ∀ x ∈ Set.uIcc (1 / 3 : ℝ) 1,
        HasDerivAt (fun t : ℝ => 2 * t - (3 / 2 : ℝ) * t ^ 2) (2 - 3 * x) x := by
      intro x _
      have hd := ((hasDerivAt_id x).const_mul (2 : ℝ)).sub
        ((hasDerivAt_pow 2 x).const_mul (3 / 2 : ℝ))
      convert hd using 1
      ring
    have hint : IntervalIntegrable (fun r : ℝ => 2 - 3 * r) volume (1 / 3) 1 :=
      (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable (1 / 3) 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num

/-- FGM copula multiplicative weight `1 + θ (1 - 2 F₀(r)) (1 - 2 F₁(s))` on `ℝ × ℝ`. -/
noncomputable def fgmWeight (θ : ℝ) (b₀ b₁ : Fin 2) (p : ℝ × ℝ) : ℝ :=
  1 + θ * epistemicCenter b₀ p.1 * epistemicCenter b₁ p.2

theorem fgmWeight_measurable (θ : ℝ) (b₀ b₁ : Fin 2) : Measurable (fgmWeight θ b₀ b₁) :=
  measurable_const.add
    ((measurable_const.mul ((epistemicCenter_measurable b₀).comp measurable_fst)).mul
      ((epistemicCenter_measurable b₁).comp measurable_snd))

theorem fgmWeight_mem_Icc {θ : ℝ} (hθ : |θ| ≤ 1) (b₀ b₁ : Fin 2) (p : ℝ × ℝ) :
    fgmWeight θ b₀ b₁ p ∈ Set.Icc (0 : ℝ) 2 := by
  have h1 : |θ * epistemicCenter b₀ p.1 * epistemicCenter b₁ p.2| ≤ 1 := by
    rw [abs_mul, abs_mul]
    have hm1 : |θ| * |epistemicCenter b₀ p.1| ≤ 1 :=
      mul_le_one₀ hθ (abs_nonneg _) (epistemicCenter_abs_le_one b₀ p.1)
    exact mul_le_one₀ hm1 (abs_nonneg _) (epistemicCenter_abs_le_one b₁ p.2)
  have h2 := abs_le.mp h1
  dsimp [fgmWeight]
  constructor <;> linarith [h2.1, h2.2]

/-- Continuous 2-copy Farlie–Gumbel–Morgenstern (FGM) joint preparation measure on `ℝ × ℝ`
built over `epistemicPrep (x 0)` and `epistemicPrep (x 1)`. -/
noncomputable def fgmJointMeasure (θ : ℝ) (_ : |θ| ≤ 1) (x : Fin 2 → Fin 2) : Measure (ℝ × ℝ) :=
  ((epistemicPrep (x 0)).prod (epistemicPrep (x 1))).withDensity
    fun p => ENNReal.ofReal (fgmWeight θ (x 0) (x 1) p)

theorem fgmJointMeasure_set_eq_ofReal_integral {θ : ℝ} (hθ : |θ| ≤ 1) (x : Fin 2 → Fin 2)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    fgmJointMeasure θ hθ x S =
      ENNReal.ofReal (∫ p, S.indicator (fgmWeight θ (x 0) (x 1)) p
        ∂((epistemicPrep (x 0)).prod (epistemicPrep (x 1)))) := by
  haveI : IsProbabilityMeasure (epistemicPrep (x 0)) := epistemicPrep_isProbability (x 0)
  haveI : IsProbabilityMeasure (epistemicPrep (x 1)) := epistemicPrep_isProbability (x 1)
  let P : Measure (ℝ × ℝ) := (epistemicPrep (x 0)).prod (epistemicPrep (x 1))
  have hw_int : Integrable (fgmWeight θ (x 0) (x 1)) P :=
    Integrable.of_mem_Icc 0 2 (fgmWeight_measurable θ (x 0) (x 1)).aemeasurable
      (ae_of_all _ fun p => fgmWeight_mem_Icc hθ (x 0) (x 1) p)
  unfold fgmJointMeasure
  rw [withDensity_apply _ hS]
  change ∫⁻ p, ENNReal.ofReal (fgmWeight θ (x 0) (x 1) p) ∂(P.restrict S) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hw_int.restrict
    (Filter.Eventually.of_forall fun p => (fgmWeight_mem_Icc hθ (x 0) (x 1) p).1),
    MeasureTheory.integral_indicator hS]

/-- Exact first-marginal invariance: `(fgmJointMeasure θ hθ x).map Prod.fst = epistemicPrep (x 0)`
for every `|θ| ≤ 1` and `x : Fin 2 → Fin 2`. -/
theorem fgmJointMeasure_map_fst {θ : ℝ} (hθ : |θ| ≤ 1) (x : Fin 2 → Fin 2) :
    (fgmJointMeasure θ hθ x).map Prod.fst = epistemicPrep (x 0) := by
  haveI : IsProbabilityMeasure (epistemicPrep (x 0)) := epistemicPrep_isProbability (x 0)
  haveI : IsProbabilityMeasure (epistemicPrep (x 1)) := epistemicPrep_isProbability (x 1)
  let μ := epistemicPrep (x 0)
  let ν := epistemicPrep (x 1)
  ext A hA
  rw [Measure.map_apply measurable_fst hA, fgmJointMeasure_set_eq_ofReal_integral hθ x (measurable_fst hA)]
  have hInd_int : Integrable ((Prod.fst ⁻¹' A).indicator (fgmWeight θ (x 0) (x 1))) (μ.prod ν) := by
    refine Integrable.of_mem_Icc 0 2
      (((fgmWeight_measurable θ (x 0) (x 1)).indicator (measurable_fst hA)).aemeasurable)
      (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ Prod.fst ⁻¹' A
    · rw [Set.indicator_of_mem hp]
      exact fgmWeight_mem_Icc hθ (x 0) (x 1) p
    · rw [Set.indicator_of_notMem hp]
      norm_num
  have hEval :
      ∫ p, (Prod.fst ⁻¹' A).indicator (fgmWeight θ (x 0) (x 1)) p ∂(μ.prod ν) = μ.real A := by
    rw [MeasureTheory.integral_prod _ hInd_int]
    have hSlice : ∀ r : ℝ,
        (∫ s : ℝ, (Prod.fst ⁻¹' A).indicator (fgmWeight θ (x 0) (x 1)) (r, s) ∂ν) =
          A.indicator (fun _ => (1 : ℝ)) r := by
      intro r
      by_cases hr : r ∈ A
      · have hfn : (fun s : ℝ =>
            (Prod.fst ⁻¹' A).indicator (fgmWeight θ (x 0) (x 1)) (r, s)) =
            fun s : ℝ => (1 : ℝ) + (θ * epistemicCenter (x 0) r) * epistemicCenter (x 1) s := by
          funext s
          have hmem : (r, s) ∈ Prod.fst ⁻¹' A := hr
          rw [Set.indicator_of_mem hmem]
          dsimp [fgmWeight]
        have hC_int : Integrable (fun s => (θ * epistemicCenter (x 0) r) * epistemicCenter (x 1) s) ν :=
          (Integrable.of_mem_Icc (-1) 1 (epistemicCenter_measurable (x 1)).aemeasurable
            (ae_of_all _ fun s => epistemicCenter_mem_Icc (x 1) s)).const_mul _
        rw [hfn, integral_add (integrable_const (1 : ℝ)) hC_int, integral_const, probReal_univ,
          one_smul, integral_const_mul, integral_epistemicCenter (x 1), mul_zero, add_zero,
          Set.indicator_of_mem hr]
      · have hfn : (fun s : ℝ =>
            (Prod.fst ⁻¹' A).indicator (fgmWeight θ (x 0) (x 1)) (r, s)) = fun _ => (0 : ℝ) := by
          funext s
          have hnot : (r, s) ∉ Prod.fst ⁻¹' A := hr
          rw [Set.indicator_of_notMem hnot]
        rw [hfn, integral_zero, Set.indicator_of_notMem hr]
    simp_rw [hSlice, integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one]
  rw [hEval, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ A)]

/-- Exact second-marginal invariance: `(fgmJointMeasure θ hθ x).map Prod.snd = epistemicPrep (x 1)`
for every `|θ| ≤ 1` and `x : Fin 2 → Fin 2`. -/
theorem fgmJointMeasure_map_snd {θ : ℝ} (hθ : |θ| ≤ 1) (x : Fin 2 → Fin 2) :
    (fgmJointMeasure θ hθ x).map Prod.snd = epistemicPrep (x 1) := by
  haveI : IsProbabilityMeasure (epistemicPrep (x 0)) := epistemicPrep_isProbability (x 0)
  haveI : IsProbabilityMeasure (epistemicPrep (x 1)) := epistemicPrep_isProbability (x 1)
  let μ := epistemicPrep (x 0)
  let ν := epistemicPrep (x 1)
  ext B hB
  rw [Measure.map_apply measurable_snd hB, fgmJointMeasure_set_eq_ofReal_integral hθ x (measurable_snd hB)]
  have hInd_int : Integrable ((Prod.snd ⁻¹' B).indicator (fgmWeight θ (x 0) (x 1))) (μ.prod ν) := by
    refine Integrable.of_mem_Icc 0 2
      (((fgmWeight_measurable θ (x 0) (x 1)).indicator (measurable_snd hB)).aemeasurable)
      (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ Prod.snd ⁻¹' B
    · rw [Set.indicator_of_mem hp]
      exact fgmWeight_mem_Icc hθ (x 0) (x 1) p
    · rw [Set.indicator_of_notMem hp]
      norm_num
  have hV_int : Integrable (fun s : ℝ => B.indicator (epistemicCenter (x 1)) s) ν :=
    (Integrable.of_mem_Icc (-1) 1 (epistemicCenter_measurable (x 1)).aemeasurable
      (ae_of_all _ fun s => epistemicCenter_mem_Icc (x 1) s)).indicator hB
  let cB : ℝ := ∫ s : ℝ, B.indicator (epistemicCenter (x 1)) s ∂ν
  have hEval :
      ∫ p, (Prod.snd ⁻¹' B).indicator (fgmWeight θ (x 0) (x 1)) p ∂(μ.prod ν) = ν.real B := by
    rw [MeasureTheory.integral_prod _ hInd_int]
    have hSlice : ∀ r : ℝ,
        (∫ s : ℝ, (Prod.snd ⁻¹' B).indicator (fgmWeight θ (x 0) (x 1)) (r, s) ∂ν) =
          ν.real B + (θ * cB) * epistemicCenter (x 0) r := by
      intro r
      have hfn : (fun s : ℝ =>
          (Prod.snd ⁻¹' B).indicator (fgmWeight θ (x 0) (x 1)) (r, s)) =
          fun s : ℝ => B.indicator (fun _ => (1 : ℝ)) s +
            (θ * epistemicCenter (x 0) r) * B.indicator (epistemicCenter (x 1)) s := by
        funext s
        by_cases hs : s ∈ B
        · have hmem : (r, s) ∈ Prod.snd ⁻¹' B := hs
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hs, Set.indicator_of_mem hs]
          dsimp [fgmWeight]
        · have hnot : (r, s) ∉ Prod.snd ⁻¹' B := hs
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hs, Set.indicator_of_notMem hs]
          ring
      have h1_int : Integrable (fun s : ℝ => B.indicator (fun _ => (1 : ℝ)) s) ν :=
        (integrable_const (1 : ℝ)).indicator hB
      rw [hfn, integral_add h1_int (hV_int.const_mul _), integral_indicator_const (1 : ℝ) hB,
        smul_eq_mul, mul_one, integral_const_mul]
      dsimp [cB]
      ring
    have hU_int : Integrable (fun r => (θ * cB) * epistemicCenter (x 0) r) μ :=
      (Integrable.of_mem_Icc (-1) 1 (epistemicCenter_measurable (x 0)).aemeasurable
        (ae_of_all _ fun r => epistemicCenter_mem_Icc (x 0) r)).const_mul _
    simp_rw [hSlice]
    rw [integral_add (integrable_const _) hU_int, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_epistemicCenter (x 0), mul_zero, add_zero]
  rw [hEval, Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν B)]

theorem fgmJointMeasure_isProbability {θ : ℝ} (hθ : |θ| ≤ 1) (x : Fin 2 → Fin 2) :
    IsProbabilityMeasure (fgmJointMeasure θ hθ x) where
  measure_univ := by
    have hfst := congrArg (fun m : Measure ℝ => m Set.univ) (fgmJointMeasure_map_fst hθ x)
    dsimp only at hfst
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at hfst
    haveI : IsProbabilityMeasure (epistemicPrep (x 0)) := epistemicPrep_isProbability (x 0)
    rw [measure_univ (μ := epistemicPrep (x 0))] at hfst
    exact hfst

/-- Canonical `n = 2` FGM copula parameter assignment matching `measure_pbr_lab.py`:
`θ(0,0) = -1, θ(0,1) = 1, θ(1,0) = 1, θ(1,1) = -1`. -/
def fgmExtremalTheta (x : Fin 2 → Fin 2) : ℝ :=
  if x 0 = x 1 then -1 else 1

theorem fgmExtremalTheta_abs_le_one (x : Fin 2 → Fin 2) : |fgmExtremalTheta x| ≤ 1 := by
  dsimp [fgmExtremalTheta]
  split_ifs <;> norm_num

/-- Reference product Lebesgue probability measure on `[0, 1] × [0, 1]`. -/
noncomputable def unitSquareMeasure : Measure (ℝ × ℝ) :=
  unitIntervalMeasure.prod unitIntervalMeasure

theorem unitSquareMeasure_isProbability : IsProbabilityMeasure unitSquareMeasure := by
  haveI : IsProbabilityMeasure unitIntervalMeasure := unitIntervalMeasure_isProbability
  unfold unitSquareMeasure
  infer_instance

/-- 4-way Radon–Nikodym continuous overlap integral of four joint measures on `ℝ × ℝ`
with respect to a dominating measure `ν`. -/
noncomputable def fourWayRnOverlap (μ : (Fin 2 → Fin 2) → Measure (ℝ × ℝ)) (ν : Measure (ℝ × ℝ)) : ℝ≥0∞ :=
  ∫⁻ p,
    min ((μ (fun i => if i = 0 then 0 else 0)).rnDeriv ν p)
      (min ((μ (fun i => if i = 0 then 0 else 1)).rnDeriv ν p)
        (min ((μ (fun i => if i = 0 then 1 else 0)).rnDeriv ν p)
          ((μ (fun i => if i = 0 then 1 else 1)).rnDeriv ν p))) ∂ν

def pairIdx (a b : Fin 2) : Fin 2 → Fin 2 :=
  fun i => if i = 0 then a else b

theorem epistemicPrep_ac_unitInterval (b : Fin 2) :
    epistemicPrep b ≪ unitIntervalMeasure := by
  fin_cases b
  · exact epistemicMu0_ac_unitInterval
  · exact epistemicMu1_ac_unitInterval

theorem fgmExtremal_ac_unitSquare (x : Fin 2 → Fin 2) :
    fgmJointMeasure (fgmExtremalTheta x) (fgmExtremalTheta_abs_le_one x) x ≪ unitSquareMeasure := by
  haveI : IsProbabilityMeasure (epistemicPrep (x 0)) := epistemicPrep_isProbability (x 0)
  haveI : IsProbabilityMeasure (epistemicPrep (x 1)) := epistemicPrep_isProbability (x 1)
  haveI : IsProbabilityMeasure unitIntervalMeasure := unitIntervalMeasure_isProbability
  refine Measure.AbsolutelyContinuous.mk fun S hS hU => ?_
  rw [fgmJointMeasure_set_eq_ofReal_integral (fgmExtremalTheta_abs_le_one x) x hS]
  have hProdNull : ((epistemicPrep (x 0)).prod (epistemicPrep (x 1))) S = 0 :=
    ((epistemicPrep_ac_unitInterval (x 0)).prod (epistemicPrep_ac_unitInterval (x 1))) hU
  have hInt0 :
      ∫ p, S.indicator (fgmWeight (fgmExtremalTheta x) (x 0) (x 1)) p
        ∂((epistemicPrep (x 0)).prod (epistemicPrep (x 1))) = 0 := by
    rw [MeasureTheory.integral_indicator hS]
    exact setIntegral_measure_zero (fgmWeight (fgmExtremalTheta x) (x 0) (x 1)) hProdNull
  rw [hInt0, ENNReal.ofReal_zero]

theorem fgmJointMeasure_rect_eq {θ : ℝ} (hθ : |θ| ≤ 1) (x : Fin 2 → Fin 2)
    (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (hSubA : Set.Icc a b ⊆ Set.Icc (1 / 3 : ℝ) (2 / 3))
    (hSubB : Set.Icc c d ⊆ Set.Icc (1 / 3 : ℝ) (2 / 3))
    (f g : ℝ → ℝ)
    (hf : Set.EqOn (epistemicCenter (x 0)) f (Set.Icc a b))
    (hg : Set.EqOn (epistemicCenter (x 1)) g (Set.Icc c d))
    (hfInt : IntervalIntegrable f volume a b) (hgInt : IntervalIntegrable g volume c d) :
    fgmJointMeasure θ hθ x (Set.Icc a b ×ˢ Set.Icc c d) =
      ENNReal.ofReal ((9 / 4 : ℝ) *
        ((b - a) * (d - c) + θ * (∫ r in a..b, f r) * (∫ s in c..d, g s))) := by
  haveI : IsProbabilityMeasure (epistemicPrep (x 0)) := epistemicPrep_isProbability (x 0)
  haveI : IsProbabilityMeasure (epistemicPrep (x 1)) := epistemicPrep_isProbability (x 1)
  let μ := epistemicPrep (x 0)
  let ν := epistemicPrep (x 1)
  have hS : MeasurableSet (Set.Icc a b ×ˢ Set.Icc c d) := measurableSet_Icc.prod measurableSet_Icc
  rw [fgmJointMeasure_set_eq_ofReal_integral hθ x hS]
  have hInd_int : Integrable ((Set.Icc a b ×ˢ Set.Icc c d).indicator
      (fgmWeight θ (x 0) (x 1))) (μ.prod ν) := by
    refine Integrable.of_mem_Icc 0 2
      (((fgmWeight_measurable θ (x 0) (x 1)).indicator hS).aemeasurable)
      (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ Set.Icc a b ×ˢ Set.Icc c d
    · rw [Set.indicator_of_mem hp]; exact fgmWeight_mem_Icc hθ (x 0) (x 1) p
    · rw [Set.indicator_of_notMem hp]; norm_num
  have hInner : ∀ r ∈ Set.Icc a b,
      (∫ s : ℝ, (Set.Icc a b ×ˢ Set.Icc c d).indicator (fgmWeight θ (x 0) (x 1)) (r, s) ∂ν) =
        (3 / 2 : ℝ) * ((d - c) + θ * epistemicCenter (x 0) r * (∫ s in c..d, g s)) := by
    intro r hr
    have hfn : (fun s : ℝ =>
        (Set.Icc a b ×ˢ Set.Icc c d).indicator (fgmWeight θ (x 0) (x 1)) (r, s)) =
        fun s : ℝ => if s ∈ Set.Icc c d then 1 + θ * epistemicCenter (x 0) r * g s else 0 := by
      funext s
      by_cases hs : s ∈ Set.Icc c d
      · have hmem : (r, s) ∈ Set.Icc a b ×ˢ Set.Icc c d := ⟨hr, hs⟩
        rw [Set.indicator_of_mem hmem, if_pos hs]
        dsimp [fgmWeight]
        rw [hg hs]
      · have hnot : (r, s) ∉ Set.Icc a b ×ˢ Set.Icc c d := fun h => hs h.2
        rw [Set.indicator_of_notMem hnot, if_neg hs]
    rw [hfn]
    have hν_eq : ∀ (hfn2 : ℝ → ℝ),
        (∫ s, (if s ∈ Set.Icc c d then hfn2 s else 0) ∂ν) =
          (3 / 2 : ℝ) * ∫ s in Set.Icc c d, hfn2 s ∂volume := by
      intro hfn2
      have hSubI : ∀ {I : Set ℝ}, Set.Icc c d ⊆ I →
          (∫ s, (if s ∈ Set.Icc c d then hfn2 s else 0) ∂(ENNReal.ofReal (3 / 2) • Measure.restrict volume I)) =
            (3 / 2 : ℝ) * ∫ s in Set.Icc c d, hfn2 s ∂volume := by
        intro I hSub
        rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
        congr 1
        have hInd : (fun s => if s ∈ Set.Icc c d then hfn2 s else 0) =
            (Set.Icc c d).indicator hfn2 := by
          funext s; simp [Set.indicator_apply]
        rw [hInd, MeasureTheory.integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
          Set.inter_eq_left.mpr hSub]
      have hSub01 : Set.Icc c d ⊆ Set.Icc (0 : ℝ) (2 / 3) :=
        fun y hy => ⟨by linarith [(hSubB hy).1], (hSubB hy).2⟩
      have hSub11 : Set.Icc c d ⊆ Set.Icc (1 / 3 : ℝ) 1 :=
        fun y hy => ⟨(hSubB hy).1, by linarith [(hSubB hy).2]⟩
      by_cases hx1 : x 1 = 0
      · have hν : ν = epistemicMu0 := by simp [ν, hx1, epistemicPrep_zero]
        rw [hν]
        exact hSubI hSub01
      · have hx1' : x 1 = 1 :=
          Fin.ext (by have hlt := (x 1).isLt; have hne : (x 1).val ≠ 0 := fun h => hx1 (Fin.ext h); omega)
        have hν : ν = epistemicMu1 := by simp [ν, hx1', epistemicPrep_one]
        rw [hν]
        exact hSubI hSub11
    rw [hν_eq, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd,
      intervalIntegral.integral_add (intervalIntegrable_const) (hgInt.const_mul _),
      intervalIntegral.integral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const_mul]
  have hOuter :
      ∫ p, (Set.Icc a b ×ˢ Set.Icc c d).indicator (fgmWeight θ (x 0) (x 1)) p ∂(μ.prod ν) =
        (9 / 4 : ℝ) * ((b - a) * (d - c) + θ * (∫ r in a..b, f r) * (∫ s in c..d, g s)) := by
    rw [MeasureTheory.integral_prod _ hInd_int]
    have hOuterFn : (fun r => ∫ s : ℝ, (Set.Icc a b ×ˢ Set.Icc c d).indicator
        (fgmWeight θ (x 0) (x 1)) (r, s) ∂ν) =
        fun r => if r ∈ Set.Icc a b then
          (3 / 2 : ℝ) * ((d - c) + θ * f r * (∫ s in c..d, g s)) else 0 := by
      funext r
      by_cases hr : r ∈ Set.Icc a b
      · rw [if_pos hr, hInner r hr, hf hr]
      · have hzero : (fun s => (Set.Icc a b ×ˢ Set.Icc c d).indicator
            (fgmWeight θ (x 0) (x 1)) (r, s)) = fun _ => 0 := by
          funext s
          have hnot : (r, s) ∉ Set.Icc a b ×ˢ Set.Icc c d := fun h => hr h.1
          rw [Set.indicator_of_notMem hnot]
        rw [if_neg hr, hzero, integral_zero]
    rw [hOuterFn]
    have hμ_eq : ∀ (hfn1 : ℝ → ℝ),
        (∫ r, (if r ∈ Set.Icc a b then hfn1 r else 0) ∂μ) =
          (3 / 2 : ℝ) * ∫ r in Set.Icc a b, hfn1 r ∂volume := by
      intro hfn1
      have hSubI : ∀ {I : Set ℝ}, Set.Icc a b ⊆ I →
          (∫ r, (if r ∈ Set.Icc a b then hfn1 r else 0) ∂(ENNReal.ofReal (3 / 2) • Measure.restrict volume I)) =
            (3 / 2 : ℝ) * ∫ r in Set.Icc a b, hfn1 r ∂volume := by
        intro I hSub
        rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
        congr 1
        have hInd : (fun r => if r ∈ Set.Icc a b then hfn1 r else 0) =
            (Set.Icc a b).indicator hfn1 := by
          funext r; simp [Set.indicator_apply]
        rw [hInd, MeasureTheory.integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
          Set.inter_eq_left.mpr hSub]
      have hSub01 : Set.Icc a b ⊆ Set.Icc (0 : ℝ) (2 / 3) :=
        fun y hy => ⟨by linarith [(hSubA hy).1], (hSubA hy).2⟩
      have hSub11 : Set.Icc a b ⊆ Set.Icc (1 / 3 : ℝ) 1 :=
        fun y hy => ⟨(hSubA hy).1, by linarith [(hSubA hy).2]⟩
      by_cases hx0 : x 0 = 0
      · have hμ : μ = epistemicMu0 := by simp [μ, hx0, epistemicPrep_zero]
        rw [hμ]
        exact hSubI hSub01
      · have hx0' : x 0 = 1 :=
          Fin.ext (by have hlt := (x 0).isLt; have hne : (x 0).val ≠ 0 := fun h => hx0 (Fin.ext h); omega)
        have hμ : μ = epistemicMu1 := by simp [μ, hx0', epistemicPrep_one]
        rw [hμ]
        exact hSubI hSub11
    rw [hμ_eq, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (intervalIntegrable_const)
        ((hfInt.const_mul θ).mul_const _),
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    ring
  rw [hOuter]

theorem fgm_off_overlap_null (x : Fin 2 → Fin 2) :
    (x 0 = 0 → fgmJointMeasure (fgmExtremalTheta x) (fgmExtremalTheta_abs_le_one x) x
      {p : ℝ × ℝ | 2 / 3 < p.1} = 0) ∧
    (x 0 = 1 → fgmJointMeasure (fgmExtremalTheta x) (fgmExtremalTheta_abs_le_one x) x
      {p : ℝ × ℝ | p.1 < 1 / 3} = 0) ∧
    (x 1 = 0 → fgmJointMeasure (fgmExtremalTheta x) (fgmExtremalTheta_abs_le_one x) x
      {p : ℝ × ℝ | 2 / 3 < p.2} = 0) ∧
    (x 1 = 1 → fgmJointMeasure (fgmExtremalTheta x) (fgmExtremalTheta_abs_le_one x) x
      {p : ℝ × ℝ | p.2 < 1 / 3} = 0) := by
  have hθ := fgmExtremalTheta_abs_le_one x
  have hProb := fgmJointMeasure_isProbability hθ x
  have hFst := fgmJointMeasure_map_fst hθ x
  have hSnd := fgmJointMeasure_map_snd hθ x
  refine ⟨fun hx0 => ?_, fun hx0 => ?_, fun hx1 => ?_, fun hx1 => ?_⟩
  · have hEq : fgmJointMeasure (fgmExtremalTheta x) hθ x {p : ℝ × ℝ | 2 / 3 < p.1} =
        ((fgmJointMeasure (fgmExtremalTheta x) hθ x).map Prod.fst) (Set.Ioi (2 / 3 : ℝ)) := by
      rw [Measure.map_apply measurable_fst measurableSet_Ioi]; rfl
    rw [hEq, hFst, hx0, epistemicPrep_zero]
    unfold epistemicMu0
    have hEmpty : Set.Ioi (2 / 3 : ℝ) ∩ Set.Icc (0 : ℝ) (2 / 3) = ∅ := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]; intro h _ h2; linarith
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioi, hEmpty,
      measure_empty, mul_zero]
  · have hEq : fgmJointMeasure (fgmExtremalTheta x) hθ x {p : ℝ × ℝ | p.1 < 1 / 3} =
        ((fgmJointMeasure (fgmExtremalTheta x) hθ x).map Prod.fst) (Set.Iio (1 / 3 : ℝ)) := by
      rw [Measure.map_apply measurable_fst measurableSet_Iio]; rfl
    rw [hEq, hFst, hx0, epistemicPrep_one]
    unfold epistemicMu1
    have hEmpty : Set.Iio (1 / 3 : ℝ) ∩ Set.Icc (1 / 3 : ℝ) 1 = ∅ := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]; intro h1 h2 _; linarith
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iio, hEmpty,
      measure_empty, mul_zero]
  · have hEq : fgmJointMeasure (fgmExtremalTheta x) hθ x {p : ℝ × ℝ | 2 / 3 < p.2} =
        ((fgmJointMeasure (fgmExtremalTheta x) hθ x).map Prod.snd) (Set.Ioi (2 / 3 : ℝ)) := by
      rw [Measure.map_apply measurable_snd measurableSet_Ioi]; rfl
    rw [hEq, hSnd, hx1, epistemicPrep_zero]
    unfold epistemicMu0
    have hEmpty : Set.Ioi (2 / 3 : ℝ) ∩ Set.Icc (0 : ℝ) (2 / 3) = ∅ := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]; intro h _ h2; linarith
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioi, hEmpty,
      measure_empty, mul_zero]
  · have hEq : fgmJointMeasure (fgmExtremalTheta x) hθ x {p : ℝ × ℝ | p.2 < 1 / 3} =
        ((fgmJointMeasure (fgmExtremalTheta x) hθ x).map Prod.snd) (Set.Iio (1 / 3 : ℝ)) := by
      rw [Measure.map_apply measurable_snd measurableSet_Iio]; rfl
    rw [hEq, hSnd, hx1, epistemicPrep_one]
    unfold epistemicMu1
    have hEmpty : Set.Iio (1 / 3 : ℝ) ∩ Set.Icc (1 / 3 : ℝ) 1 = ∅ := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]; intro h1 h2 _; linarith
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iio, hEmpty,
      measure_empty, mul_zero]

theorem fgmExtremal_quadrant_measures :
    fgmJointMeasure (fgmExtremalTheta (pairIdx 1 1)) (fgmExtremalTheta_abs_le_one (pairIdx 1 1))
      (pairIdx 1 1) (Set.Icc (1 / 3 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 3 : ℝ) (1 / 2)) =
      ENNReal.ofReal (7 / 256) ∧
    fgmJointMeasure (fgmExtremalTheta (pairIdx 1 0)) (fgmExtremalTheta_abs_le_one (pairIdx 1 0))
      (pairIdx 1 0) (Set.Icc (1 / 3 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 2 : ℝ) (2 / 3)) =
      ENNReal.ofReal (7 / 256) ∧
    fgmJointMeasure (fgmExtremalTheta (pairIdx 0 1)) (fgmExtremalTheta_abs_le_one (pairIdx 0 1))
      (pairIdx 0 1) (Set.Icc (1 / 2 : ℝ) (2 / 3) ×ˢ Set.Icc (1 / 3 : ℝ) (1 / 2)) =
      ENNReal.ofReal (7 / 256) ∧
    fgmJointMeasure (fgmExtremalTheta (pairIdx 0 0)) (fgmExtremalTheta_abs_le_one (pairIdx 0 0))
      (pairIdx 0 0) (Set.Icc (1 / 2 : ℝ) (2 / 3) ×ˢ Set.Icc (1 / 2 : ℝ) (2 / 3)) =
      ENNReal.ofReal (7 / 256) := by
  have hEc0 : ∀ r ∈ Set.Icc (1 / 3 : ℝ) (2 / 3), epistemicCenter 0 r = 1 - 3 * r := by
    intro r hr
    dsimp [epistemicCenter, epistemicCdf]
    have hnot0 : ¬ r ≤ 0 := not_le.mpr (by linarith [hr.1])
    rcases eq_or_lt_of_le hr.2 with rfl | hr23
    · norm_num
    · simp only [hnot0, not_le.mpr hr23, ↓reduceIte]; ring
  have hEc1 : ∀ r ∈ Set.Icc (1 / 3 : ℝ) (2 / 3), epistemicCenter 1 r = 2 - 3 * r := by
    intro r hr
    dsimp [epistemicCenter, epistemicCdf]
    have hnot1 : ¬ 1 ≤ r := not_le.mpr (by linarith [hr.2])
    rcases eq_or_lt_of_le hr.1 with rfl | hr13
    · norm_num
    · simp only [↓reduceIte, not_le.mpr hr13, hnot1]; ring
  have int_1m3r_hi : ∫ r in (1 / 2 : ℝ)..(2 / 3), (1 - 3 * r) = -1 / 8 := by
    have hd : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) (2 / 3),
        HasDerivAt (fun t : ℝ => t - (3 / 2 : ℝ) * t ^ 2) (1 - 3 * x) x := fun x _ => by
      convert (hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).const_mul (3 / 2 : ℝ)) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    norm_num
  have int_2m3r_lo : ∫ r in (1 / 3 : ℝ)..(1 / 2), (2 - 3 * r) = 1 / 8 := by
    have hd : ∀ x ∈ Set.uIcc (1 / 3 : ℝ) (1 / 2),
        HasDerivAt (fun t : ℝ => 2 * t - (3 / 2 : ℝ) * t ^ 2) (2 - 3 * x) x := fun x _ => by
      convert ((hasDerivAt_id x).const_mul (2 : ℝ)).sub
        ((hasDerivAt_pow 2 x).const_mul (3 / 2 : ℝ)) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    norm_num
  let x00 := pairIdx 0 0
  let x01 := pairIdx 0 1
  let x10 := pairIdx 1 0
  let x11 := pairIdx 1 1
  let I_lo : Set ℝ := Set.Icc (1 / 3 : ℝ) (1 / 2)
  let I_hi : Set ℝ := Set.Icc (1 / 2 : ℝ) (2 / 3)
  have hSubLo : I_lo ⊆ Set.Icc (1 / 3 : ℝ) (2 / 3) := fun r hr => ⟨hr.1, by linarith [hr.2]⟩
  have hSubHi : I_hi ⊆ Set.Icc (1 / 3 : ℝ) (2 / 3) := fun r hr => ⟨by linarith [hr.1], hr.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hRect := fgmJointMeasure_rect_eq (fgmExtremalTheta_abs_le_one x11) x11
      (1 / 3) (1 / 2) (1 / 3) (1 / 2) (by norm_num) (by norm_num) hSubLo hSubLo
      (fun r => 2 - 3 * r) (fun s => 2 - 3 * s)
      (fun r hr => hEc1 r (hSubLo hr)) (fun s hs => hEc1 s (hSubLo hs))
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    change fgmJointMeasure (fgmExtremalTheta x11) (fgmExtremalTheta_abs_le_one x11) x11 (I_lo ×ˢ I_lo) = _
    rw [hRect, int_2m3r_lo]
    have hth : fgmExtremalTheta x11 = -1 := by simp [fgmExtremalTheta, x11, pairIdx]
    rw [hth]
    norm_num
  · have hRect := fgmJointMeasure_rect_eq (fgmExtremalTheta_abs_le_one x10) x10
      (1 / 3) (1 / 2) (1 / 2) (2 / 3) (by norm_num) (by norm_num) hSubLo hSubHi
      (fun r => 2 - 3 * r) (fun s => 1 - 3 * s)
      (fun r hr => hEc1 r (hSubLo hr)) (fun s hs => hEc0 s (hSubHi hs))
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    change fgmJointMeasure (fgmExtremalTheta x10) (fgmExtremalTheta_abs_le_one x10) x10 (I_lo ×ˢ I_hi) = _
    rw [hRect, int_2m3r_lo, int_1m3r_hi]
    have hth : fgmExtremalTheta x10 = 1 := by simp [fgmExtremalTheta, x10, pairIdx]
    rw [hth]
    norm_num
  · have hRect := fgmJointMeasure_rect_eq (fgmExtremalTheta_abs_le_one x01) x01
      (1 / 2) (2 / 3) (1 / 3) (1 / 2) (by norm_num) (by norm_num) hSubHi hSubLo
      (fun r => 1 - 3 * r) (fun s => 2 - 3 * s)
      (fun r hr => hEc0 r (hSubHi hr)) (fun s hs => hEc1 s (hSubLo hs))
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    change fgmJointMeasure (fgmExtremalTheta x01) (fgmExtremalTheta_abs_le_one x01) x01 (I_hi ×ˢ I_lo) = _
    rw [hRect, int_1m3r_hi, int_2m3r_lo]
    have hth : fgmExtremalTheta x01 = 1 := by simp [fgmExtremalTheta, x01, pairIdx]
    rw [hth]
    norm_num
  · have hRect := fgmJointMeasure_rect_eq (fgmExtremalTheta_abs_le_one x00) x00
      (1 / 2) (2 / 3) (1 / 2) (2 / 3) (by norm_num) (by norm_num) hSubHi hSubHi
      (fun r => 1 - 3 * r) (fun s => 1 - 3 * s)
      (fun r hr => hEc0 r (hSubHi hr)) (fun s hs => hEc0 s (hSubHi hs))
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    change fgmJointMeasure (fgmExtremalTheta x00) (fgmExtremalTheta_abs_le_one x00) x00 (I_hi ×ˢ I_hi) = _
    rw [hRect, int_1m3r_hi]
    have hth : fgmExtremalTheta x00 = -1 := by simp [fgmExtremalTheta, x00, pairIdx]
    rw [hth]
    norm_num

theorem fgm_univ_subset_eight_regions :
    (Set.univ : Set (ℝ × ℝ)) ⊆
      {p : ℝ × ℝ | p.1 < 1 / 3} ∪ {p : ℝ × ℝ | 2 / 3 < p.1} ∪
      {p : ℝ × ℝ | p.2 < 1 / 3} ∪ {p : ℝ × ℝ | 2 / 3 < p.2} ∪
      (Set.Icc (1 / 3 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 3 : ℝ) (1 / 2)) ∪
      (Set.Icc (1 / 3 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 2 : ℝ) (2 / 3)) ∪
      (Set.Icc (1 / 2 : ℝ) (2 / 3) ×ˢ Set.Icc (1 / 3 : ℝ) (1 / 2)) ∪
      (Set.Icc (1 / 2 : ℝ) (2 / 3) ×ˢ Set.Icc (1 / 2 : ℝ) (2 / 3)) := by
  refine Set.univ_subset_iff.mpr (Set.eq_univ_iff_forall.mpr fun p => ?_)
  rcases lt_or_ge p.1 (1 / 3) with h1l | h1g
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1l))))))
  · rcases lt_or_ge (2 / 3) p.1 with h1r | h1le
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1r))))))
    · rcases lt_or_ge p.2 (1 / 3) with h2l | h2g
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2l)))))
      · rcases lt_or_ge (2 / 3) p.2 with h2r | h2le
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2r))))
        · rcases le_total p.1 (1 / 2) with h1lo | h1hi
          · rcases le_total p.2 (1 / 2) with h2lo | h2hi
            · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1g, h1lo⟩, ⟨h2g, h2lo⟩⟩)))
            · exact Or.inl (Or.inl (Or.inr ⟨⟨h1g, h1lo⟩, ⟨h2hi, h2le⟩⟩))
          · rcases le_total p.2 (1 / 2) with h2lo | h2hi
            · exact Or.inl (Or.inr ⟨⟨h1hi, h1le⟩, ⟨h2g, h2lo⟩⟩)
            · exact Or.inr ⟨⟨h1hi, h1le⟩, ⟨h2hi, h2le⟩⟩

noncomputable def fourWayOvMeasure
    (μ : (Fin 2 → Fin 2) → Measure (ℝ × ℝ)) (ν : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  ν.withDensity fun p =>
    min ((μ (fun i => if i = 0 then 0 else 0)).rnDeriv ν p)
      (min ((μ (fun i => if i = 0 then 0 else 1)).rnDeriv ν p)
        (min ((μ (fun i => if i = 0 then 1 else 0)).rnDeriv ν p)
          ((μ (fun i => if i = 0 then 1 else 1)).rnDeriv ν p)))

theorem fourWayOvMeasure_univ
    (μ : (Fin 2 → Fin 2) → Measure (ℝ × ℝ)) (ν : Measure (ℝ × ℝ)) :
    fourWayOvMeasure μ ν Set.univ = fourWayRnOverlap μ ν := by
  dsimp only [fourWayOvMeasure, fourWayRnOverlap]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

theorem fourWayOvMeasure_le
    (μ : (Fin 2 → Fin 2) → Measure (ℝ × ℝ)) (ν : Measure (ℝ × ℝ))
    [SigmaFinite ν] [∀ x, IsProbabilityMeasure (μ x)]
    (h_ac : ∀ x, μ x ≪ ν) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    fourWayOvMeasure μ ν S ≤ μ (fun i => if i = 0 then 0 else 0) S ∧
    fourWayOvMeasure μ ν S ≤ μ (fun i => if i = 0 then 0 else 1) S ∧
    fourWayOvMeasure μ ν S ≤ μ (fun i => if i = 0 then 1 else 0) S ∧
    fourWayOvMeasure μ ν S ≤ μ (fun i => if i = 0 then 1 else 1) S := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hwd := Measure.withDensity_rnDeriv_eq (μ (fun i => if i = 0 then 0 else 0)) ν (h_ac _)
    calc
      fourWayOvMeasure μ ν S ≤
          (ν.withDensity ((μ (fun i => if i = 0 then 0 else 0)).rnDeriv ν)) S := by
        rw [fourWayOvMeasure, withDensity_apply _ hS, withDensity_apply _ hS]
        exact setLIntegral_mono_ae' hS (Filter.Eventually.of_forall fun _ _ => min_le_left _ _)
      _ = μ (fun i => if i = 0 then 0 else 0) S := by rw [hwd]
  · have hwd := Measure.withDensity_rnDeriv_eq (μ (fun i => if i = 0 then 0 else 1)) ν (h_ac _)
    calc
      fourWayOvMeasure μ ν S ≤
          (ν.withDensity ((μ (fun i => if i = 0 then 0 else 1)).rnDeriv ν)) S := by
        rw [fourWayOvMeasure, withDensity_apply _ hS, withDensity_apply _ hS]
        exact setLIntegral_mono_ae' hS (Filter.Eventually.of_forall fun _ _ =>
          le_trans (min_le_right _ _) (min_le_left _ _))
      _ = μ (fun i => if i = 0 then 0 else 1) S := by rw [hwd]
  · have hwd := Measure.withDensity_rnDeriv_eq (μ (fun i => if i = 0 then 1 else 0)) ν (h_ac _)
    calc
      fourWayOvMeasure μ ν S ≤
          (ν.withDensity ((μ (fun i => if i = 0 then 1 else 0)).rnDeriv ν)) S := by
        rw [fourWayOvMeasure, withDensity_apply _ hS, withDensity_apply _ hS]
        exact setLIntegral_mono_ae' hS (Filter.Eventually.of_forall fun _ _ =>
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      _ = μ (fun i => if i = 0 then 1 else 0) S := by rw [hwd]
  · have hwd := Measure.withDensity_rnDeriv_eq (μ (fun i => if i = 0 then 1 else 1)) ν (h_ac _)
    calc
      fourWayOvMeasure μ ν S ≤
          (ν.withDensity ((μ (fun i => if i = 0 then 1 else 1)).rnDeriv ν)) S := by
        rw [fourWayOvMeasure, withDensity_apply _ hS, withDensity_apply _ hS]
        exact setLIntegral_mono_ae' hS (Filter.Eventually.of_forall fun _ _ =>
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      _ = μ (fun i => if i = 0 then 1 else 1) S := by rw [hwd]

theorem fourWayRnOverlap_bound_abstract
    (μ : (Fin 2 → Fin 2) → Measure (ℝ × ℝ)) (ν : Measure (ℝ × ℝ))
    [SigmaFinite ν] [∀ x, IsProbabilityMeasure (μ x)]
    (h_ac : ∀ x, μ x ≪ ν)
    (hL1 : μ (fun i => if i = 0 then 1 else 0) {p : ℝ × ℝ | p.1 < 1 / 3} = 0)
    (hR1 : μ (fun i => if i = 0 then 0 else 0) {p : ℝ × ℝ | 2 / 3 < p.1} = 0)
    (hL2 : μ (fun i => if i = 0 then 0 else 1) {p : ℝ × ℝ | p.2 < 1 / 3} = 0)
    (hR2 : μ (fun i => if i = 0 then 0 else 0) {p : ℝ × ℝ | 2 / 3 < p.2} = 0)
    (hQ1 : μ (fun i => if i = 0 then 1 else 1)
      (Set.Icc (1 / 3 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 3 : ℝ) (1 / 2)) = ENNReal.ofReal (7 / 256))
    (hQ2 : μ (fun i => if i = 0 then 1 else 0)
      (Set.Icc (1 / 3 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 2 : ℝ) (2 / 3)) = ENNReal.ofReal (7 / 256))
    (hQ3 : μ (fun i => if i = 0 then 0 else 1)
      (Set.Icc (1 / 2 : ℝ) (2 / 3) ×ˢ Set.Icc (1 / 3 : ℝ) (1 / 2)) = ENNReal.ofReal (7 / 256))
    (hQ4 : μ (fun i => if i = 0 then 0 else 0)
      (Set.Icc (1 / 2 : ℝ) (2 / 3) ×ˢ Set.Icc (1 / 2 : ℝ) (2 / 3)) = ENNReal.ofReal (7 / 256)) :
    fourWayRnOverlap μ ν ≤ ENNReal.ofReal (7 / 64) := by
  have hL1m : MeasurableSet ({p : ℝ × ℝ | p.1 < 1 / 3} : Set (ℝ × ℝ)) :=
    measurableSet_Iio.preimage measurable_fst
  have hR1m : MeasurableSet ({p : ℝ × ℝ | 2 / 3 < p.1} : Set (ℝ × ℝ)) :=
    measurableSet_Ioi.preimage measurable_fst
  have hL2m : MeasurableSet ({p : ℝ × ℝ | p.2 < 1 / 3} : Set (ℝ × ℝ)) :=
    measurableSet_Iio.preimage measurable_snd
  have hR2m : MeasurableSet ({p : ℝ × ℝ | 2 / 3 < p.2} : Set (ℝ × ℝ)) :=
    measurableSet_Ioi.preimage measurable_snd
  have oL1 : fourWayOvMeasure μ ν {p : ℝ × ℝ | p.1 < 1 / 3} = 0 :=
    le_antisymm ((fourWayOvMeasure_le μ ν h_ac hL1m).2.2.1.trans (le_of_eq hL1)) zero_le
  have oR1 : fourWayOvMeasure μ ν {p : ℝ × ℝ | 2 / 3 < p.1} = 0 :=
    le_antisymm ((fourWayOvMeasure_le μ ν h_ac hR1m).1.trans (le_of_eq hR1)) zero_le
  have oL2 : fourWayOvMeasure μ ν {p : ℝ × ℝ | p.2 < 1 / 3} = 0 :=
    le_antisymm ((fourWayOvMeasure_le μ ν h_ac hL2m).2.1.trans (le_of_eq hL2)) zero_le
  have oR2 : fourWayOvMeasure μ ν {p : ℝ × ℝ | 2 / 3 < p.2} = 0 :=
    le_antisymm ((fourWayOvMeasure_le μ ν h_ac hR2m).1.trans (le_of_eq hR2)) zero_le
  have hovQ1 : fourWayOvMeasure μ ν
      (Set.Icc (1 / 3 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 3 : ℝ) (1 / 2)) ≤ ENNReal.ofReal (7 / 256) :=
    (fourWayOvMeasure_le μ ν h_ac (measurableSet_Icc.prod measurableSet_Icc)).2.2.2.trans (le_of_eq hQ1)
  have hovQ2 : fourWayOvMeasure μ ν
      (Set.Icc (1 / 3 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 2 : ℝ) (2 / 3)) ≤ ENNReal.ofReal (7 / 256) :=
    (fourWayOvMeasure_le μ ν h_ac (measurableSet_Icc.prod measurableSet_Icc)).2.2.1.trans (le_of_eq hQ2)
  have hovQ3 : fourWayOvMeasure μ ν
      (Set.Icc (1 / 2 : ℝ) (2 / 3) ×ˢ Set.Icc (1 / 3 : ℝ) (1 / 2)) ≤ ENNReal.ofReal (7 / 256) :=
    (fourWayOvMeasure_le μ ν h_ac (measurableSet_Icc.prod measurableSet_Icc)).2.1.trans (le_of_eq hQ3)
  have hovQ4 : fourWayOvMeasure μ ν
      (Set.Icc (1 / 2 : ℝ) (2 / 3) ×ˢ Set.Icc (1 / 2 : ℝ) (2 / 3)) ≤ ENNReal.ofReal (7 / 256) :=
    (fourWayOvMeasure_le μ ν h_ac (measurableSet_Icc.prod measurableSet_Icc)).1.trans (le_of_eq hQ4)
  have hSum : ENNReal.ofReal (7 / 256) + ENNReal.ofReal (7 / 256) +
      ENNReal.ofReal (7 / 256) + ENNReal.ofReal (7 / 256) = ENNReal.ofReal (7 / 64) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hU1 := measure_mono (μ := fourWayOvMeasure μ ν) fgm_univ_subset_eight_regions
  have hUnion8 : ∀ (m : Measure (ℝ × ℝ)) (A B C D E F G H : Set (ℝ × ℝ)),
      m (A ∪ B ∪ C ∪ D ∪ E ∪ F ∪ G ∪ H) ≤ m A + m B + m C + m D + m E + m F + m G + m H := by
    intro m A B C D E F G H
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    exact measure_union_le A B
  have hU2 := hUnion8 (fourWayOvMeasure μ ν)
    {p : ℝ × ℝ | p.1 < 1 / 3} {p : ℝ × ℝ | 2 / 3 < p.1}
    {p : ℝ × ℝ | p.2 < 1 / 3} {p : ℝ × ℝ | 2 / 3 < p.2}
    (Set.Icc (1 / 3 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 3 : ℝ) (1 / 2))
    (Set.Icc (1 / 3 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 2 : ℝ) (2 / 3))
    (Set.Icc (1 / 2 : ℝ) (2 / 3) ×ˢ Set.Icc (1 / 3 : ℝ) (1 / 2))
    (Set.Icc (1 / 2 : ℝ) (2 / 3) ×ˢ Set.Icc (1 / 2 : ℝ) (2 / 3))
  rw [oL1, oR1, oL2, oR2, zero_add, zero_add, zero_add, zero_add] at hU2
  have hU3 := hU2.trans ((add_le_add (add_le_add (add_le_add hovQ1 hovQ2) hovQ3) hovQ4).trans_eq hSum)
  rw [← fourWayOvMeasure_univ μ ν]
  exact hU1.trans hU3

/-- **Continuous FGM Copula Marginals Preserved & 4-Way Overlap `< 1 / 4` (`fgm_marginals_preserved_overlap_below_quarter`):**
For every `θ ∈ [-1, 1]`, `fgmJointMeasure θ hθ x` preserves exact single-copy marginals
`epistemicMu0` and `epistemicMu1`, while under the canonical extremal parameter assignment
`fgmExtremalTheta` the 4-way Radon–Nikodym overlap wrt `unitSquareMeasure` drops strictly below
the independent product bound `1 / 4` to at most `7 / 64`. -/
theorem fgm_marginals_preserved_overlap_below_quarter :
    (∀ (θ : ℝ) (hθ : |θ| ≤ 1) (x : Fin 2 → Fin 2),
      (fgmJointMeasure θ hθ x).map Prod.fst = epistemicPrep (x 0) ∧
      (fgmJointMeasure θ hθ x).map Prod.snd = epistemicPrep (x 1)) ∧
    (fourWayRnOverlap
        (fun x => fgmJointMeasure (fgmExtremalTheta x) (fgmExtremalTheta_abs_le_one x) x)
        unitSquareMeasure ≤ ENNReal.ofReal (7 / 64) ∧
      ENNReal.ofReal (7 / 64) < ENNReal.ofReal (1 / 4)) := by
  have hMarg : ∀ (θ : ℝ) (hθ : |θ| ≤ 1) (x : Fin 2 → Fin 2),
      (fgmJointMeasure θ hθ x).map Prod.fst = epistemicPrep (x 0) ∧
      (fgmJointMeasure θ hθ x).map Prod.snd = epistemicPrep (x 1) :=
    fun θ hθ x => ⟨fgmJointMeasure_map_fst hθ x, fgmJointMeasure_map_snd hθ x⟩
  haveI : IsProbabilityMeasure unitSquareMeasure := unitSquareMeasure_isProbability
  haveI : ∀ x, IsProbabilityMeasure (fgmJointMeasure (fgmExtremalTheta x) (fgmExtremalTheta_abs_le_one x) x) :=
    fun x => fgmJointMeasure_isProbability (fgmExtremalTheta_abs_le_one x) x
  have h00 : pairIdx 0 0 = (fun i : Fin 2 => if i = 0 then 0 else 0) := funext fun _ => rfl
  have h01 : pairIdx 0 1 = (fun i : Fin 2 => if i = 0 then 0 else 1) := funext fun _ => rfl
  have h10 : pairIdx 1 0 = (fun i : Fin 2 => if i = 0 then 1 else 0) := funext fun _ => rfl
  have h11 : pairIdx 1 1 = (fun i : Fin 2 => if i = 0 then 1 else 1) := funext fun _ => rfl
  have hUpper : fourWayRnOverlap
      (fun x => fgmJointMeasure (fgmExtremalTheta x) (fgmExtremalTheta_abs_le_one x) x)
      unitSquareMeasure ≤ ENNReal.ofReal (7 / 64) :=
    fourWayRnOverlap_bound_abstract
      (fun x => fgmJointMeasure (fgmExtremalTheta x) (fgmExtremalTheta_abs_le_one x) x)
      unitSquareMeasure fgmExtremal_ac_unitSquare
      ((fgm_off_overlap_null _).2.1 rfl) ((fgm_off_overlap_null _).1 rfl)
      ((fgm_off_overlap_null _).2.2.2 rfl) ((fgm_off_overlap_null _).2.2.1 rfl)
      (by rw [← h11]; exact fgmExtremal_quadrant_measures.1)
      (by rw [← h10]; exact fgmExtremal_quadrant_measures.2.1)
      (by rw [← h01]; exact fgmExtremal_quadrant_measures.2.2.1)
      (by rw [← h00]; exact fgmExtremal_quadrant_measures.2.2.2)
  have hLt : ENNReal.ofReal (7 / 64) < ENNReal.ofReal (1 / 4) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  exact ⟨hMarg, hUpper, hLt⟩

/-- Disjoint partition intervals for the extremal `3 × 3` Fréchet–Hoeffding cell model. -/
def frechetCellInterval (i : Fin 3) : Set ℝ :=
  match i with
  | 0 => Set.Ico (0 : ℝ) (1 / 3)
  | 1 => Set.Ico (1 / 3 : ℝ) (2 / 3)
  | 2 => Set.Icc (2 / 3 : ℝ) 1

theorem frechetCellInterval_measurable (i : Fin 3) : MeasurableSet (frechetCellInterval i) := by
  fin_cases i
  · exact measurableSet_Ico
  · exact measurableSet_Ico
  · exact measurableSet_Icc

theorem frechetCellInterval_disjoint {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (frechetCellInterval i) (frechetCellInterval j) := by
  refine Set.disjoint_left.mpr fun r hri hrj => ?_
  fin_cases i <;> fin_cases j <;> simp at hij
  all_goals dsimp [frechetCellInterval] at hri hrj
  all_goals linarith [hri.1, hri.2, hrj.1, hrj.2]

/-- Allowed `3 × 3` support predicate for the extremal Fréchet–Hoeffding joint law. -/
def frechetCellPred (x : Fin 2 → Fin 2) (p : ℝ × ℝ) : Prop :=
  match x 0, x 1 with
  | 0, 0 => (p.1 ∈ frechetCellInterval 0 ∧ p.2 ∈ frechetCellInterval 1) ∨
            (p.1 ∈ frechetCellInterval 1 ∧ p.2 ∈ frechetCellInterval 0)
  | 0, 1 => (p.1 ∈ frechetCellInterval 0 ∧ p.2 ∈ frechetCellInterval 1) ∨
            (p.1 ∈ frechetCellInterval 1 ∧ p.2 ∈ frechetCellInterval 2)
  | 1, 0 => (p.1 ∈ frechetCellInterval 1 ∧ p.2 ∈ frechetCellInterval 0) ∨
            (p.1 ∈ frechetCellInterval 2 ∧ p.2 ∈ frechetCellInterval 1)
  | 1, 1 => (p.1 ∈ frechetCellInterval 1 ∧ p.2 ∈ frechetCellInterval 2) ∨
            (p.1 ∈ frechetCellInterval 2 ∧ p.2 ∈ frechetCellInterval 1)

noncomputable def frechetDensity (x : Fin 2 → Fin 2) (p : ℝ × ℝ) : ℝ :=
  by classical exact if frechetCellPred x p then 9 / 2 else 0

theorem frechetDensity_measurable (x : Fin 2 → Fin 2) : Measurable (frechetDensity x) := by
  classical
  have hset : MeasurableSet {p : ℝ × ℝ | frechetCellPred x p} := by
    have h01 : ∀ b : Fin 2, b = 0 ∨ b = 1 := fun b => by fin_cases b <;> [left; right] <;> rfl
    rcases h01 (x 0) with hx0 | hx0 <;> rcases h01 (x 1) with hx1 | hx1 <;>
      simp only [frechetCellPred, hx0, hx1]
    all_goals
      (simp only [Set.setOf_or, Set.setOf_and]
       exact MeasurableSet.union
         (MeasurableSet.inter (measurable_fst (frechetCellInterval_measurable _))
           (measurable_snd (frechetCellInterval_measurable _)))
         (MeasurableSet.inter (measurable_fst (frechetCellInterval_measurable _))
           (measurable_snd (frechetCellInterval_measurable _))))
  exact Measurable.ite hset measurable_const measurable_const

theorem frechetDensity_mem_Icc (x : Fin 2 → Fin 2) (p : ℝ × ℝ) :
    frechetDensity x p ∈ Set.Icc (0 : ℝ) (9 / 2) := by
  classical
  dsimp [frechetDensity]
  split_ifs <;> norm_num

/-- Extremal non-product `3 × 3` Fréchet–Hoeffding cell measure on `[0, 1] × [0, 1]`. -/
noncomputable def frechetJointMeasure (x : Fin 2 → Fin 2) : Measure (ℝ × ℝ) :=
  unitSquareMeasure.withDensity fun p => ENNReal.ofReal (frechetDensity x p)

theorem frechetJointMeasure_ac (x : Fin 2 → Fin 2) :
    frechetJointMeasure x ≪ unitSquareMeasure :=
  Measure.AbsolutelyContinuous.mk fun S hS hU => by
    unfold frechetJointMeasure
    rw [withDensity_apply _ hS]
    apply le_antisymm _ zero_le
    calc
      ∫⁻ p in S, ENNReal.ofReal (frechetDensity x p) ∂unitSquareMeasure
          ≤ ∫⁻ _ in S, ENNReal.ofReal (9 / 2) ∂unitSquareMeasure := by
        refine setLIntegral_mono_ae' hS (Filter.Eventually.of_forall fun p _ => ?_)
        exact ENNReal.ofReal_le_ofReal (frechetDensity_mem_Icc x p).2
      _ = ENNReal.ofReal (9 / 2) * unitSquareMeasure S := setLIntegral_const _ _
      _ = 0 := by rw [hU, mul_zero]

theorem frechetJointMeasure_set_eq (x : Fin 2 → Fin 2) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    frechetJointMeasure x S =
      ENNReal.ofReal (∫ p, S.indicator (frechetDensity x) p ∂unitSquareMeasure) := by
  haveI : IsProbabilityMeasure unitSquareMeasure := unitSquareMeasure_isProbability
  have hw_int : Integrable (frechetDensity x) unitSquareMeasure :=
    Integrable.of_mem_Icc 0 (9 / 2) (frechetDensity_measurable x).aemeasurable
      (ae_of_all _ fun p => frechetDensity_mem_Icc x p)
  unfold frechetJointMeasure
  rw [withDensity_apply _ hS]
  change ∫⁻ p, ENNReal.ofReal (frechetDensity x p) ∂(unitSquareMeasure.restrict S) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hw_int.restrict
    (Filter.Eventually.of_forall fun p => (frechetDensity_mem_Icc x p).1),
    MeasureTheory.integral_indicator hS]

theorem unitInterval_cell_real (i : Fin 3) :
    unitIntervalMeasure.real (frechetCellInterval i) = 1 / 3 := by
  rw [Measure.real]
  unfold unitIntervalMeasure
  rw [Measure.restrict_apply (frechetCellInterval_measurable i)]
  fin_cases i
  · change (volume (frechetCellInterval 0 ∩ Set.Icc (0 : ℝ) 1)).toReal = 1 / 3
    have hEq : frechetCellInterval 0 ∩ Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) (1 / 3) := by
      ext r; simp only [Set.mem_inter_iff, frechetCellInterval, Set.mem_Ico, Set.mem_Icc]
      constructor
      · intro h; exact h.1
      · intro h; exact ⟨h, h.1, by linarith [h.2]⟩
    rw [hEq, Real.volume_Ico, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  · change (volume (frechetCellInterval 1 ∩ Set.Icc (0 : ℝ) 1)).toReal = 1 / 3
    have hEq : frechetCellInterval 1 ∩ Set.Icc (0 : ℝ) 1 = Set.Ico (1 / 3 : ℝ) (2 / 3) := by
      ext r; simp only [Set.mem_inter_iff, frechetCellInterval, Set.mem_Ico, Set.mem_Icc]
      constructor
      · intro h; exact h.1
      · intro h; exact ⟨h, by linarith [h.1], by linarith [h.2]⟩
    rw [hEq, Real.volume_Ico, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  · change (volume (frechetCellInterval 2 ∩ Set.Icc (0 : ℝ) 1)).toReal = 1 / 3
    have hEq : frechetCellInterval 2 ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (2 / 3 : ℝ) 1 := by
      ext r; simp only [Set.mem_inter_iff, frechetCellInterval, Set.mem_Icc]
      constructor
      · intro h; exact h.1
      · intro h; exact ⟨h, by linarith [h.1], h.2⟩
    rw [hEq, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num

theorem unitInterval_indicator_cell_integral (i : Fin 3) :
    ∫ s : ℝ, (frechetCellInterval i).indicator (fun _ => (1 : ℝ)) s ∂unitIntervalMeasure = 1 / 3 := by
  haveI : IsProbabilityMeasure unitIntervalMeasure := unitIntervalMeasure_isProbability
  rw [integral_indicator_const (1 : ℝ) (frechetCellInterval_measurable i), smul_eq_mul, mul_one]
  exact unitInterval_cell_real i

theorem epistemicPrep_eq_three_halves_cells (b : Fin 2) {A : Set ℝ} (hA : MeasurableSet A) :
    (3 / 2 : ℝ) * unitIntervalMeasure.real (A ∩ frechetCellInterval (if b = 0 then 0 else 1)) +
      (3 / 2 : ℝ) * unitIntervalMeasure.real (A ∩ frechetCellInterval (if b = 0 then 1 else 2)) =
        (epistemicPrep b).real A := by
  haveI : IsProbabilityMeasure unitIntervalMeasure := unitIntervalMeasure_isProbability
  haveI : IsProbabilityMeasure (epistemicPrep b) := epistemicPrep_isProbability b
  have hDisj : Disjoint (A ∩ frechetCellInterval (if b = 0 then 0 else 1))
      (A ∩ frechetCellInterval (if b = 0 then 1 else 2)) := by
    refine Disjoint.mono Set.inter_subset_right Set.inter_subset_right (frechetCellInterval_disjoint ?_)
    fin_cases b <;> decide
  have hm1 : MeasurableSet (A ∩ frechetCellInterval (if b = 0 then 0 else 1)) :=
    hA.inter (frechetCellInterval_measurable _)
  have hm2 : MeasurableSet (A ∩ frechetCellInterval (if b = 0 then 1 else 2)) :=
    hA.inter (frechetCellInterval_measurable _)
  rw [← mul_add, ← measureReal_union hDisj hm2]
  by_cases hb : b = 0
  · subst hb
    have hUnion : (A ∩ frechetCellInterval 0) ∪ (A ∩ frechetCellInterval 1) =
        A ∩ Set.Ico (0 : ℝ) (2 / 3) := by
      ext r
      simp only [Set.mem_union, Set.mem_inter_iff, frechetCellInterval, Set.mem_Ico]
      constructor
      · rintro (⟨hrA, h0, h1⟩ | ⟨hrA, h1, h2⟩)
        · exact ⟨hrA, h0, by linarith⟩
        · exact ⟨hrA, by linarith, h2⟩
      · rintro ⟨hrA, h0, h2⟩
        rcases lt_or_ge r (1 / 3) with hlt | hge
        · exact Or.inl ⟨hrA, h0, hlt⟩
        · exact Or.inr ⟨hrA, hge, h2⟩
    have hSub : A ∩ Set.Ico (0 : ℝ) (2 / 3) ⊆ A ∩ Set.Icc (0 : ℝ) (2 / 3) :=
      Set.inter_subset_inter_right A fun r hr => ⟨hr.1, hr.2.le⟩
    have hDiff : (A ∩ Set.Icc (0 : ℝ) (2 / 3)) \ (A ∩ Set.Ico (0 : ℝ) (2 / 3)) ⊆ {(2 / 3 : ℝ)} := by
      intro r hr
      simp only [Set.mem_diff, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico, not_and, not_lt,
        Set.mem_singleton_iff] at hr ⊢
      linarith [hr.1.2.2, hr.2 hr.1.1 hr.1.2.1]
    have hVolEq : volume (A ∩ Set.Ico (0 : ℝ) (2 / 3)) = volume (A ∩ Set.Icc (0 : ℝ) (2 / 3)) := by
      apply le_antisymm (measure_mono hSub)
      have hNull : volume ((A ∩ Set.Icc (0 : ℝ) (2 / 3)) \ (A ∩ Set.Ico (0 : ℝ) (2 / 3))) = 0 :=
        measure_mono_null hDiff Real.volume_singleton
      calc
        volume (A ∩ Set.Icc (0 : ℝ) (2 / 3))
            ≤ volume ((A ∩ Set.Ico (0 : ℝ) (2 / 3)) ∪
                ((A ∩ Set.Icc (0 : ℝ) (2 / 3)) \ (A ∩ Set.Ico (0 : ℝ) (2 / 3)))) :=
          measure_mono fun r hr => by
            by_cases hm : r ∈ A ∩ Set.Ico (0 : ℝ) (2 / 3)
            · exact Or.inl hm
            · exact Or.inr ⟨hr, hm⟩
        _ ≤ volume (A ∩ Set.Ico (0 : ℝ) (2 / 3)) +
              volume ((A ∩ Set.Icc (0 : ℝ) (2 / 3)) \ (A ∩ Set.Ico (0 : ℝ) (2 / 3))) :=
          measure_union_le _ _
        _ = volume (A ∩ Set.Ico (0 : ℝ) (2 / 3)) := by rw [hNull, add_zero]
    have h00 : (if (0 : Fin 2) = 0 then (0 : Fin 3) else 1) = 0 := rfl
    have h01 : (if (0 : Fin 2) = 0 then (1 : Fin 3) else 2) = 1 := rfl
    rw [h00, h01]
    rw [hUnion, epistemicPrep_zero, Measure.real, Measure.real]
    unfold unitIntervalMeasure epistemicMu0
    have hIcoSub : A ∩ Set.Ico (0 : ℝ) (2 / 3) ∩ Set.Icc (0 : ℝ) 1 = A ∩ Set.Ico (0 : ℝ) (2 / 3) := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc]
      exact ⟨fun h => h.1, fun h => ⟨h, h.2.1, by linarith [h.2.2]⟩⟩
    rw [Measure.restrict_apply (hA.inter measurableSet_Ico), hIcoSub, hVolEq,
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  · have hb1 : b = 1 :=
      Fin.ext (by have hlt := b.isLt; have hne : b.val ≠ 0 := fun h => hb (Fin.ext h); omega)
    subst hb1
    have hUnion : (A ∩ frechetCellInterval 1) ∪ (A ∩ frechetCellInterval 2) =
        A ∩ Set.Icc (1 / 3 : ℝ) 1 := by
      ext r
      simp only [Set.mem_union, Set.mem_inter_iff, frechetCellInterval, Set.mem_Ico, Set.mem_Icc]
      constructor
      · rintro (⟨hrA, h1, h2⟩ | ⟨hrA, h2, h3⟩)
        · exact ⟨hrA, h1, by linarith⟩
        · exact ⟨hrA, by linarith, h3⟩
      · rintro ⟨hrA, h1, h3⟩
        rcases lt_or_ge r (2 / 3) with hlt | hge
        · exact Or.inl ⟨hrA, h1, hlt⟩
        · exact Or.inr ⟨hrA, hge, h3⟩
    have h10 : (if (1 : Fin 2) = 0 then (0 : Fin 3) else 1) = 1 := rfl
    have h11 : (if (1 : Fin 2) = 0 then (1 : Fin 3) else 2) = 2 := rfl
    rw [h10, h11]
    rw [hUnion, epistemicPrep_one, Measure.real, Measure.real]
    unfold unitIntervalMeasure epistemicMu1
    have hIccSub : A ∩ Set.Icc (1 / 3 : ℝ) 1 ∩ Set.Icc (0 : ℝ) 1 = A ∩ Set.Icc (1 / 3 : ℝ) 1 := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Icc]
      exact ⟨fun h => h.1, fun h => ⟨h, by linarith [h.2.1], h.2.2⟩⟩
    rw [Measure.restrict_apply (hA.inter measurableSet_Icc), hIccSub,
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]

theorem frechetJointMeasure_map_fst (x : Fin 2 → Fin 2) :
    (frechetJointMeasure x).map Prod.fst = epistemicPrep (x 0) := by
  haveI : IsProbabilityMeasure unitIntervalMeasure := unitIntervalMeasure_isProbability
  haveI : IsProbabilityMeasure unitSquareMeasure := unitSquareMeasure_isProbability
  haveI : IsProbabilityMeasure (epistemicPrep (x 0)) := epistemicPrep_isProbability (x 0)
  ext A hA
  rw [Measure.map_apply measurable_fst hA, frechetJointMeasure_set_eq x (measurable_fst hA)]
  have hInd_int : Integrable ((Prod.fst ⁻¹' A).indicator (frechetDensity x)) unitSquareMeasure := by
    refine Integrable.of_mem_Icc 0 (9 / 2)
      (((frechetDensity_measurable x).indicator (measurable_fst hA)).aemeasurable)
      (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ Prod.fst ⁻¹' A
    · rw [Set.indicator_of_mem hp]; exact frechetDensity_mem_Icc x p
    · rw [Set.indicator_of_notMem hp]; norm_num
  have hPair : ∀ (i₁ j₁ i₂ j₂ : Fin 3),
      (∀ p : ℝ × ℝ, frechetDensity x p =
        (9 / 2 : ℝ) * ((frechetCellInterval i₁).indicator (fun _ => (1 : ℝ)) p.1 *
            (frechetCellInterval j₁).indicator (fun _ => (1 : ℝ)) p.2 +
          (frechetCellInterval i₂).indicator (fun _ => (1 : ℝ)) p.1 *
            (frechetCellInterval j₂).indicator (fun _ => (1 : ℝ)) p.2)) →
      ∫ p, (Prod.fst ⁻¹' A).indicator (frechetDensity x) p ∂unitSquareMeasure =
        (3 / 2 : ℝ) * unitIntervalMeasure.real (A ∩ frechetCellInterval i₁) +
          (3 / 2 : ℝ) * unitIntervalMeasure.real (A ∩ frechetCellInterval i₂) := by
    intro i₁ j₁ i₂ j₂ hForm
    rw [unitSquareMeasure, MeasureTheory.integral_prod _ hInd_int]
    have hSlice : ∀ r : ℝ,
        (∫ s : ℝ, (Prod.fst ⁻¹' A).indicator (frechetDensity x) (r, s) ∂unitIntervalMeasure) =
          (3 / 2 : ℝ) * (A ∩ frechetCellInterval i₁).indicator (fun _ => (1 : ℝ)) r +
            (3 / 2 : ℝ) * (A ∩ frechetCellInterval i₂).indicator (fun _ => (1 : ℝ)) r := by
      intro r
      have hj1 : Integrable (fun s => (frechetCellInterval j₁).indicator (fun _ => (1 : ℝ)) s)
          unitIntervalMeasure :=
        (integrable_const (1 : ℝ)).indicator (frechetCellInterval_measurable j₁)
      have hj2 : Integrable (fun s => (frechetCellInterval j₂).indicator (fun _ => (1 : ℝ)) s)
          unitIntervalMeasure :=
        (integrable_const (1 : ℝ)).indicator (frechetCellInterval_measurable j₂)
      by_cases hr : r ∈ A
      · have hfn : (fun s : ℝ => (Prod.fst ⁻¹' A).indicator (frechetDensity x) (r, s)) =
            fun s : ℝ =>
              ((9 / 2 : ℝ) * (frechetCellInterval i₁).indicator (fun _ => (1 : ℝ)) r) *
                (frechetCellInterval j₁).indicator (fun _ => (1 : ℝ)) s +
              ((9 / 2 : ℝ) * (frechetCellInterval i₂).indicator (fun _ => (1 : ℝ)) r) *
                (frechetCellInterval j₂).indicator (fun _ => (1 : ℝ)) s := by
          funext s
          rw [Set.indicator_of_mem (show (r, s) ∈ Prod.fst ⁻¹' A from hr), hForm (r, s)]
          ring
        rw [hfn, integral_add (hj1.const_mul _) (hj2.const_mul _),
          integral_const_mul, integral_const_mul,
          unitInterval_indicator_cell_integral j₁, unitInterval_indicator_cell_integral j₂]
        by_cases h1 : r ∈ frechetCellInterval i₁ <;> by_cases h2 : r ∈ frechetCellInterval i₂
        · simp [h1, h2, hr]; ring
        · simp [h1, h2, hr]; ring
        · simp [h1, h2, hr]; ring
        · simp [h1, h2, hr]
      · have hfn : (fun s : ℝ => (Prod.fst ⁻¹' A).indicator (frechetDensity x) (r, s)) =
            fun _ => (0 : ℝ) := by
          funext s; rw [Set.indicator_of_notMem (show (r, s) ∉ Prod.fst ⁻¹' A from hr)]
        rw [hfn, integral_zero]
        have hnot1 : r ∉ A ∩ frechetCellInterval i₁ := fun h => hr h.1
        have hnot2 : r ∉ A ∩ frechetCellInterval i₂ := fun h => hr h.1
        rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
        ring
    simp_rw [hSlice]
    have hi1 : Integrable (fun r => (3 / 2 : ℝ) *
        (A ∩ frechetCellInterval i₁).indicator (fun _ => (1 : ℝ)) r) unitIntervalMeasure :=
      ((integrable_const (1 : ℝ)).indicator (hA.inter (frechetCellInterval_measurable i₁))).const_mul _
    have hi2 : Integrable (fun r => (3 / 2 : ℝ) *
        (A ∩ frechetCellInterval i₂).indicator (fun _ => (1 : ℝ)) r) unitIntervalMeasure :=
      ((integrable_const (1 : ℝ)).indicator (hA.inter (frechetCellInterval_measurable i₂))).const_mul _
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
      integral_indicator_const (1 : ℝ) (hA.inter (frechetCellInterval_measurable i₁)),
      integral_indicator_const (1 : ℝ) (hA.inter (frechetCellInterval_measurable i₂)),
      smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  have hMain :
      ∫ p, (Prod.fst ⁻¹' A).indicator (frechetDensity x) p ∂unitSquareMeasure =
        (epistemicPrep (x 0)).real A := by
    classical
    have hFormGen : ∀ (i₁ j₁ i₂ j₂ : Fin 3),
        (∀ p : ℝ × ℝ, frechetCellPred x p ↔
          (p.1 ∈ frechetCellInterval i₁ ∧ p.2 ∈ frechetCellInterval j₁) ∨
          (p.1 ∈ frechetCellInterval i₂ ∧ p.2 ∈ frechetCellInterval j₂)) →
        (i₁ ≠ i₂) →
        ∀ p : ℝ × ℝ, frechetDensity x p =
          (9 / 2 : ℝ) * ((frechetCellInterval i₁).indicator (fun _ => (1 : ℝ)) p.1 *
              (frechetCellInterval j₁).indicator (fun _ => (1 : ℝ)) p.2 +
            (frechetCellInterval i₂).indicator (fun _ => (1 : ℝ)) p.1 *
              (frechetCellInterval j₂).indicator (fun _ => (1 : ℝ)) p.2) := by
      intro i₁ j₁ i₂ j₂ hIff hi p
      dsimp [frechetDensity]
      by_cases h1 : p.1 ∈ frechetCellInterval i₁ <;> by_cases h2 : p.2 ∈ frechetCellInterval j₁ <;>
        by_cases h3 : p.1 ∈ frechetCellInterval i₂ <;> by_cases h4 : p.2 ∈ frechetCellInterval j₂
      all_goals
        first
        | exact absurd h3 (Set.disjoint_left.mp (frechetCellInterval_disjoint hi) h1)
        | (have hp : frechetCellPred x p := (hIff p).mpr (Or.inl ⟨h1, h2⟩)
           rw [if_pos hp]; simp [h1, h2, h3, h4])
        | (have hp : frechetCellPred x p := (hIff p).mpr (Or.inr ⟨h3, h4⟩)
           rw [if_pos hp]; simp [h1, h2, h3, h4])
        | (have hp : ¬ frechetCellPred x p := fun h => by
             rcases (hIff p).mp h with ⟨a, b⟩ | ⟨a, b⟩
             · first | exact h1 a | exact h2 b
             · first | exact h3 a | exact h4 b
           rw [if_neg hp]; simp [h1, h2, h3, h4])
    have h01 : ∀ b : Fin 2, b = 0 ∨ b = 1 := fun b => by fin_cases b <;> [left; right] <;> rfl
    rcases h01 (x 0) with hx0 | hx0 <;> rcases h01 (x 1) with hx1 | hx1
    · rw [hPair 0 1 1 0 (hFormGen 0 1 1 0 (fun p => by simp [frechetCellPred, hx0, hx1]) (by decide))]
      simpa [hx0] using epistemicPrep_eq_three_halves_cells 0 hA
    · rw [hPair 0 1 1 2 (hFormGen 0 1 1 2 (fun p => by simp [frechetCellPred, hx0, hx1]) (by decide))]
      simpa [hx0] using epistemicPrep_eq_three_halves_cells 0 hA
    · rw [hPair 1 0 2 1 (hFormGen 1 0 2 1 (fun p => by simp [frechetCellPred, hx0, hx1]) (by decide))]
      simpa [hx0] using epistemicPrep_eq_three_halves_cells 1 hA
    · rw [hPair 1 2 2 1 (hFormGen 1 2 2 1 (fun p => by simp [frechetCellPred, hx0, hx1]) (by decide))]
      simpa [hx0] using epistemicPrep_eq_three_halves_cells 1 hA
  rw [hMain, Measure.real, ENNReal.ofReal_toReal (measure_ne_top (epistemicPrep (x 0)) A)]

theorem frechetJointMeasure_map_snd (x : Fin 2 → Fin 2) :
    (frechetJointMeasure x).map Prod.snd = epistemicPrep (x 1) := by
  haveI : IsProbabilityMeasure unitIntervalMeasure := unitIntervalMeasure_isProbability
  haveI : IsProbabilityMeasure unitSquareMeasure := unitSquareMeasure_isProbability
  haveI : IsProbabilityMeasure (epistemicPrep (x 1)) := epistemicPrep_isProbability (x 1)
  ext B hB
  rw [Measure.map_apply measurable_snd hB, frechetJointMeasure_set_eq x (measurable_snd hB)]
  have hInd_int : Integrable ((Prod.snd ⁻¹' B).indicator (frechetDensity x)) unitSquareMeasure := by
    refine Integrable.of_mem_Icc 0 (9 / 2)
      (((frechetDensity_measurable x).indicator (measurable_snd hB)).aemeasurable)
      (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ Prod.snd ⁻¹' B
    · rw [Set.indicator_of_mem hp]; exact frechetDensity_mem_Icc x p
    · rw [Set.indicator_of_notMem hp]; norm_num
  have hPair : ∀ (i₁ j₁ i₂ j₂ : Fin 3),
      (∀ p : ℝ × ℝ, frechetDensity x p =
        (9 / 2 : ℝ) * ((frechetCellInterval i₁).indicator (fun _ => (1 : ℝ)) p.1 *
            (frechetCellInterval j₁).indicator (fun _ => (1 : ℝ)) p.2 +
          (frechetCellInterval i₂).indicator (fun _ => (1 : ℝ)) p.1 *
            (frechetCellInterval j₂).indicator (fun _ => (1 : ℝ)) p.2)) →
      ∫ p, (Prod.snd ⁻¹' B).indicator (frechetDensity x) p ∂unitSquareMeasure =
        (3 / 2 : ℝ) * unitIntervalMeasure.real (B ∩ frechetCellInterval j₁) +
          (3 / 2 : ℝ) * unitIntervalMeasure.real (B ∩ frechetCellInterval j₂) := by
    intro i₁ j₁ i₂ j₂ hForm
    rw [unitSquareMeasure, MeasureTheory.integral_prod _ hInd_int]
    let c₁ : ℝ := unitIntervalMeasure.real (B ∩ frechetCellInterval j₁)
    let c₂ : ℝ := unitIntervalMeasure.real (B ∩ frechetCellInterval j₂)
    have hSlice : ∀ r : ℝ,
        (∫ s : ℝ, (Prod.snd ⁻¹' B).indicator (frechetDensity x) (r, s) ∂unitIntervalMeasure) =
          ((9 / 2 : ℝ) * c₁) * (frechetCellInterval i₁).indicator (fun _ => (1 : ℝ)) r +
            ((9 / 2 : ℝ) * c₂) * (frechetCellInterval i₂).indicator (fun _ => (1 : ℝ)) r := by
      intro r
      have hfn : (fun s : ℝ => (Prod.snd ⁻¹' B).indicator (frechetDensity x) (r, s)) =
          fun s : ℝ =>
            ((9 / 2 : ℝ) * (frechetCellInterval i₁).indicator (fun _ => (1 : ℝ)) r) *
              (B ∩ frechetCellInterval j₁).indicator (fun _ => (1 : ℝ)) s +
            ((9 / 2 : ℝ) * (frechetCellInterval i₂).indicator (fun _ => (1 : ℝ)) r) *
              (B ∩ frechetCellInterval j₂).indicator (fun _ => (1 : ℝ)) s := by
        funext s
        by_cases hs : s ∈ B
        · rw [Set.indicator_of_mem (show (r, s) ∈ Prod.snd ⁻¹' B from hs), hForm (r, s)]
          by_cases h1 : s ∈ frechetCellInterval j₁ <;> by_cases h2 : s ∈ frechetCellInterval j₂
          · simp [hs, h1, h2]; ring
          · simp [hs, h1, h2]
          · simp [hs, h1, h2]
          · simp [hs, h1, h2]
        · rw [Set.indicator_of_notMem (show (r, s) ∉ Prod.snd ⁻¹' B from hs)]
          have hnot1 : s ∉ B ∩ frechetCellInterval j₁ := fun h => hs h.1
          have hnot2 : s ∉ B ∩ frechetCellInterval j₂ := fun h => hs h.1
          rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
          ring
      have hj1 : Integrable (fun s => (B ∩ frechetCellInterval j₁).indicator (fun _ => (1 : ℝ)) s)
          unitIntervalMeasure :=
        (integrable_const (1 : ℝ)).indicator (hB.inter (frechetCellInterval_measurable j₁))
      have hj2 : Integrable (fun s => (B ∩ frechetCellInterval j₂).indicator (fun _ => (1 : ℝ)) s)
          unitIntervalMeasure :=
        (integrable_const (1 : ℝ)).indicator (hB.inter (frechetCellInterval_measurable j₂))
      rw [hfn, integral_add (hj1.const_mul _) (hj2.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_indicator_const (1 : ℝ) (hB.inter (frechetCellInterval_measurable j₁)),
        integral_indicator_const (1 : ℝ) (hB.inter (frechetCellInterval_measurable j₂)),
        smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      dsimp [c₁, c₂]
      ring
    simp_rw [hSlice]
    have hi1 : Integrable (fun r => ((9 / 2 : ℝ) * c₁) *
        (frechetCellInterval i₁).indicator (fun _ => (1 : ℝ)) r) unitIntervalMeasure :=
      ((integrable_const (1 : ℝ)).indicator (frechetCellInterval_measurable i₁)).const_mul _
    have hi2 : Integrable (fun r => ((9 / 2 : ℝ) * c₂) *
        (frechetCellInterval i₂).indicator (fun _ => (1 : ℝ)) r) unitIntervalMeasure :=
      ((integrable_const (1 : ℝ)).indicator (frechetCellInterval_measurable i₂)).const_mul _
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
      unitInterval_indicator_cell_integral i₁, unitInterval_indicator_cell_integral i₂]
    ring
  have hMain :
      ∫ p, (Prod.snd ⁻¹' B).indicator (frechetDensity x) p ∂unitSquareMeasure =
        (epistemicPrep (x 1)).real B := by
    classical
    have hFormGen : ∀ (i₁ j₁ i₂ j₂ : Fin 3),
        (∀ p : ℝ × ℝ, frechetCellPred x p ↔
          (p.1 ∈ frechetCellInterval i₁ ∧ p.2 ∈ frechetCellInterval j₁) ∨
          (p.1 ∈ frechetCellInterval i₂ ∧ p.2 ∈ frechetCellInterval j₂)) →
        (i₁ ≠ i₂) →
        ∀ p : ℝ × ℝ, frechetDensity x p =
          (9 / 2 : ℝ) * ((frechetCellInterval i₁).indicator (fun _ => (1 : ℝ)) p.1 *
              (frechetCellInterval j₁).indicator (fun _ => (1 : ℝ)) p.2 +
            (frechetCellInterval i₂).indicator (fun _ => (1 : ℝ)) p.1 *
              (frechetCellInterval j₂).indicator (fun _ => (1 : ℝ)) p.2) := by
      intro i₁ j₁ i₂ j₂ hIff hi p
      dsimp [frechetDensity]
      by_cases h1 : p.1 ∈ frechetCellInterval i₁ <;> by_cases h2 : p.2 ∈ frechetCellInterval j₁ <;>
        by_cases h3 : p.1 ∈ frechetCellInterval i₂ <;> by_cases h4 : p.2 ∈ frechetCellInterval j₂
      all_goals
        first
        | exact absurd h3 (Set.disjoint_left.mp (frechetCellInterval_disjoint hi) h1)
        | (have hp : frechetCellPred x p := (hIff p).mpr (Or.inl ⟨h1, h2⟩)
           rw [if_pos hp]; simp [h1, h2, h3, h4])
        | (have hp : frechetCellPred x p := (hIff p).mpr (Or.inr ⟨h3, h4⟩)
           rw [if_pos hp]; simp [h1, h2, h3, h4])
        | (have hp : ¬ frechetCellPred x p := fun h => by
             rcases (hIff p).mp h with ⟨a, b⟩ | ⟨a, b⟩
             · first | exact h1 a | exact h2 b
             · first | exact h3 a | exact h4 b
           rw [if_neg hp]; simp [h1, h2, h3, h4])
    have h01 : ∀ b : Fin 2, b = 0 ∨ b = 1 := fun b => by fin_cases b <;> [left; right] <;> rfl
    rcases h01 (x 0) with hx0 | hx0 <;> rcases h01 (x 1) with hx1 | hx1
    · rw [hPair 0 1 1 0 (hFormGen 0 1 1 0 (fun p => by simp [frechetCellPred, hx0, hx1]) (by decide))]
      rw [add_comm]
      simpa [hx1] using epistemicPrep_eq_three_halves_cells 0 hB
    · rw [hPair 0 1 1 2 (hFormGen 0 1 1 2 (fun p => by simp [frechetCellPred, hx0, hx1]) (by decide))]
      simpa [hx1] using epistemicPrep_eq_three_halves_cells 1 hB
    · rw [hPair 1 0 2 1 (hFormGen 1 0 2 1 (fun p => by simp [frechetCellPred, hx0, hx1]) (by decide))]
      simpa [hx1] using epistemicPrep_eq_three_halves_cells 0 hB
    · rw [hPair 1 2 2 1 (hFormGen 1 2 2 1 (fun p => by simp [frechetCellPred, hx0, hx1]) (by decide))]
      rw [add_comm]
      simpa [hx1] using epistemicPrep_eq_three_halves_cells 1 hB
  rw [hMain, Measure.real, ENNReal.ofReal_toReal (measure_ne_top (epistemicPrep (x 1)) B)]

theorem frechetJointMeasure_isProbability (x : Fin 2 → Fin 2) :
    IsProbabilityMeasure (frechetJointMeasure x) where
  measure_univ := by
    have hfst := congrArg (fun m : Measure ℝ => m Set.univ) (frechetJointMeasure_map_fst x)
    dsimp only at hfst
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at hfst
    haveI : IsProbabilityMeasure (epistemicPrep (x 0)) := epistemicPrep_isProbability (x 0)
    rw [measure_univ (μ := epistemicPrep (x 0))] at hfst
    exact hfst

/-- **Extremal Fréchet–Hoeffding Zero 4-Way Overlap with Single-Copy Overlap `1 / 2`
(`extremal_nonproduct_zero_fourway_overlap_single_half`):**
The explicit piecewise `3 × 3` cell measure `frechetJointMeasure` preserves exact single-copy
marginals `epistemicMu0` and `epistemicMu1` (whose single-copy continuous overlap is `1 / 2`),
yet `frechetJointMeasure (0,0)` and `frechetJointMeasure (1,1)` are mutually singular so the
4-way Radon–Nikodym overlap vanishes identically (`= 0`). -/
theorem extremal_nonproduct_zero_fourway_overlap_single_half :
    (∀ x : Fin 2 → Fin 2,
      (frechetJointMeasure x).map Prod.fst = epistemicPrep (x 0) ∧
      (frechetJointMeasure x).map Prod.snd = epistemicPrep (x 1)) ∧
    (fourWayRnOverlap frechetJointMeasure unitSquareMeasure = 0) ∧
    (∫⁻ r, min (epistemicMu0.rnDeriv unitIntervalMeasure r)
      (epistemicMu1.rnDeriv unitIntervalMeasure r) ∂unitIntervalMeasure = ENNReal.ofReal (1 / 2)) := by
  haveI : IsProbabilityMeasure unitSquareMeasure := unitSquareMeasure_isProbability
  haveI : IsProbabilityMeasure unitIntervalMeasure := unitIntervalMeasure_isProbability
  haveI : IsProbabilityMeasure (frechetJointMeasure (pairIdx 0 0)) :=
    frechetJointMeasure_isProbability (pairIdx 0 0)
  haveI : IsProbabilityMeasure (frechetJointMeasure (pairIdx 1 1)) :=
    frechetJointMeasure_isProbability (pairIdx 1 1)
  let S00 : Set (ℝ × ℝ) := {p : ℝ × ℝ | frechetCellPred (pairIdx 0 0) p}
  have hS00_meas : MeasurableSet S00 := by
    have hEq : S00 = (frechetCellInterval 0 ×ˢ frechetCellInterval 1) ∪
        (frechetCellInterval 1 ×ˢ frechetCellInterval 0) := by
      ext p; simp [S00, frechetCellPred, pairIdx]
    rw [hEq]
    exact ((frechetCellInterval_measurable 0).prod (frechetCellInterval_measurable 1)).union
      ((frechetCellInterval_measurable 1).prod (frechetCellInterval_measurable 0))
  have hSing : frechetJointMeasure (pairIdx 0 0) ⟂ₘ frechetJointMeasure (pairIdx 1 1) := by
    refine ⟨S00ᶜ, hS00_meas.compl, ?_, ?_⟩
    · rw [frechetJointMeasure_set_eq (pairIdx 0 0) hS00_meas.compl]
      have h0 : ∀ p, S00ᶜ.indicator (frechetDensity (pairIdx 0 0)) p = 0 := by
        intro p
        by_cases hp : p ∈ S00ᶜ
        · rw [Set.indicator_of_mem hp]
          classical
          have hnot : ¬ frechetCellPred (pairIdx 0 0) p := hp
          simp [frechetDensity, hnot]
        · rw [Set.indicator_of_notMem hp]
      simp_rw [h0]
      simp
    · rw [compl_compl, frechetJointMeasure_set_eq (pairIdx 1 1) hS00_meas]
      have h0 : ∀ p, S00.indicator (frechetDensity (pairIdx 1 1)) p = 0 := by
        intro p
        by_cases hp : p ∈ S00
        · rw [Set.indicator_of_mem hp]
          classical
          have hnot : ¬ frechetCellPred (pairIdx 1 1) p := by
            intro h11
            have h00 : frechetCellPred (pairIdx 0 0) p := hp
            simp only [frechetCellPred, pairIdx] at h00 h11
            rcases h00 with ⟨a0, b1⟩ | ⟨a1, b0⟩
            · rcases h11 with ⟨a1, _⟩ | ⟨a2, _⟩
              · exact Set.disjoint_left.mp (frechetCellInterval_disjoint (by decide)) a0 a1
              · exact Set.disjoint_left.mp (frechetCellInterval_disjoint (by decide)) a0 a2
            · rcases h11 with ⟨_, b2⟩ | ⟨_, b1⟩
              · exact Set.disjoint_left.mp (frechetCellInterval_disjoint (by decide)) b0 b2
              · exact Set.disjoint_left.mp (frechetCellInterval_disjoint (by decide)) b0 b1
          simp [frechetDensity, hnot]
        · rw [Set.indicator_of_notMem hp]
      simp_rw [h0]
      simp
  have h2way : ∫⁻ p, min ((frechetJointMeasure (pairIdx 0 0)).rnDeriv unitSquareMeasure p)
      ((frechetJointMeasure (pairIdx 1 1)).rnDeriv unitSquareMeasure p) ∂unitSquareMeasure = 0 :=
    measure_rnDeriv_overlap_zero_of_mutuallySingular
      (frechetJointMeasure (pairIdx 0 0)) (frechetJointMeasure (pairIdx 1 1))
      unitSquareMeasure hSing (frechetJointMeasure_ac _) (frechetJointMeasure_ac _)
  have h4way : fourWayRnOverlap frechetJointMeasure unitSquareMeasure = 0 := by
    apply le_antisymm _ zero_le
    calc
      fourWayRnOverlap frechetJointMeasure unitSquareMeasure
          ≤ ∫⁻ p, min ((frechetJointMeasure (pairIdx 0 0)).rnDeriv unitSquareMeasure p)
              ((frechetJointMeasure (pairIdx 1 1)).rnDeriv unitSquareMeasure p) ∂unitSquareMeasure := by
        refine lintegral_mono fun p => ?_
        exact min_le_min (le_rfl) (le_trans (min_le_right _ _) (min_le_right _ _))
      _ = 0 := h2way
  exact ⟨fun x => ⟨frechetJointMeasure_map_fst x, frechetJointMeasure_map_snd x⟩,
    h4way, epistemic_rnDeriv_overlap_eq_half unitIntervalMeasure
      epistemicMu0_ac_unitInterval epistemicMu1_ac_unitInterval⟩

/-! ## Section 2: Quantitative `δ`-Relaxed Preparation-Independence Bound -/

/-- Total variation distance `sup_A |P.real A - Q.real A|` over measurable events `A`. -/
noncomputable def measureTVDist {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) : ℝ :=
  sSup { r : ℝ | ∃ A : Set Ω, MeasurableSet A ∧ r = |P.real A - Q.real A| }

theorem tvSet_nonempty {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) :
    { r : ℝ | ∃ A : Set Ω, MeasurableSet A ∧ r = |P.real A - Q.real A| }.Nonempty :=
  ⟨0, ∅, MeasurableSet.empty, by simp⟩

theorem tvSet_bddAbove {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    BddAbove { r : ℝ | ∃ A : Set Ω, MeasurableSet A ∧ r = |P.real A - Q.real A| } := by
  refine ⟨1, ?_⟩
  rintro r ⟨A, _, rfl⟩
  have hP0 : 0 ≤ P.real A := measureReal_nonneg
  have hQ0 : 0 ≤ Q.real A := measureReal_nonneg
  have hP1 : P.real A ≤ 1 := by
    calc P.real A ≤ P.real Set.univ := measureReal_mono (Set.subset_univ A) (measure_ne_top P _)
    _ = 1 := probReal_univ
  have hQ1 : Q.real A ≤ 1 := by
    calc Q.real A ≤ Q.real Set.univ := measureReal_mono (Set.subset_univ A) (measure_ne_top Q _)
    _ = 1 := probReal_univ
  rw [abs_le]
  constructor <;> linarith

theorem measureTVDist_nonneg {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    0 ≤ measureTVDist P Q :=
  le_csSup (tvSet_bddAbove P Q) ⟨∅, MeasurableSet.empty, by simp⟩

theorem measureTVDist_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    measureTVDist P P = 0 := by
  apply le_antisymm _ (measureTVDist_nonneg P P)
  refine csSup_le (tvSet_nonempty P P) ?_
  rintro r ⟨A, _, rfl⟩
  simp

theorem measureTVDist_symm {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) :
    measureTVDist P Q = measureTVDist Q P := by
  unfold measureTVDist
  congr 1
  ext r
  simp [abs_sub_comm]

theorem abs_measureReal_sub_le_measureTVDist {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Set Ω} (hA : MeasurableSet A) :
    |P.real A - Q.real A| ≤ measureTVDist P Q :=
  le_csSup (tvSet_bddAbove P Q) ⟨A, hA, rfl⟩

theorem measureTVDist_triangle {Ω : Type*} [MeasurableSpace Ω] (P Q R : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    measureTVDist P R ≤ measureTVDist P Q + measureTVDist Q R := by
  refine csSup_le (tvSet_nonempty P R) ?_
  rintro r ⟨A, hA, rfl⟩
  exact (abs_sub_le (P.real A) (Q.real A) (R.real A)).trans
    (add_le_add (abs_measureReal_sub_le_measureTVDist P Q hA)
      (abs_measureReal_sub_le_measureTVDist Q R hA))

/-- Every measurable space `Ω` carries an `OperationalSpace.Distinguishability` pseudometric on
probability measures given by `measureTVDist`. -/
noncomputable def probMeasureDistinguishability (Ω : Type*) [MeasurableSpace Ω] :
    OperationalSpace.Distinguishability {μ : Measure Ω // IsProbabilityMeasure μ} where
  dist μ ν := measureTVDist μ.1 ν.1
  dist_nonneg μ ν := @measureTVDist_nonneg Ω _ μ.1 ν.1 μ.2 ν.2
  dist_self μ := @measureTVDist_self Ω _ μ.1 μ.2
  dist_symm μ ν := measureTVDist_symm μ.1 ν.1
  dist_triangle μ ν ρ := @measureTVDist_triangle Ω _ μ.1 ν.1 ρ.1 μ.2 ν.2 ρ.2

set_option genSizeOfSpec false in
/-- `δ`-relaxed `n`-copy ontological model replacing `Measure.pi` with general joint probability
measures `μJoint : (Fin n → Fin 2) → Measure (Fin n → Λ)` alongside single-copy reference measures
`μ₀, μ₁ : Measure Λ`. -/
structure JointPreparationModel (Λ : Type*) [MeasurableSpace Λ] (n : ℕ) (κ : Type*) [Fintype κ] where
  μ₀ : Measure Λ
  μ₁ : Measure Λ
  μ₀_prob : IsProbabilityMeasure μ₀
  μ₁_prob : IsProbabilityMeasure μ₁
  μJoint : (Fin n → Fin 2) → Measure (Fin n → Λ)
  μJoint_prob : ∀ x, IsProbabilityMeasure (μJoint x)
  ξ : κ → (Fin n → Λ) → ℝ
  ξ_measurable : ∀ k, Measurable (ξ k)
  ξ_nonneg : ∀ k ω, 0 ≤ ξ k ω
  ξ_sum_one : ∀ ω, ∑ k : κ, ξ k ω = 1

def JointPreparationModel.prepMeasure {Λ : Type*} [MeasurableSpace Λ] {n : ℕ} {κ : Type*}
    [Fintype κ] (M : JointPreparationModel Λ n κ) (b : Fin 2) : Measure Λ :=
  if b = 0 then M.μ₀ else M.μ₁

theorem JointPreparationModel.prepMeasure_isProbability {Λ : Type*} [MeasurableSpace Λ] {n : ℕ}
    {κ : Type*} [Fintype κ] (M : JointPreparationModel Λ n κ) (b : Fin 2) :
    IsProbabilityMeasure (M.prepMeasure b) := by
  fin_cases b
  · exact M.μ₀_prob
  · exact M.μ₁_prob

/-- Reference independent `n`-copy product preparation `Measure.pi (fun i => M.prepMeasure (x i))`. -/
noncomputable def JointPreparationModel.prodRef {Λ : Type*} [MeasurableSpace Λ] {n : ℕ}
    {κ : Type*} [Fintype κ] (M : JointPreparationModel Λ n κ) (x : Fin n → Fin 2) :
    Measure (Fin n → Λ) :=
  Measure.pi fun i => M.prepMeasure (x i)

theorem JointPreparationModel.prodRef_isProbability {Λ : Type*} [MeasurableSpace Λ] {n : ℕ}
    {κ : Type*} [Fintype κ] (M : JointPreparationModel Λ n κ) (x : Fin n → Fin 2) :
    IsProbabilityMeasure (M.prodRef x) := by
  haveI : ∀ i : Fin n, IsProbabilityMeasure (M.prepMeasure (x i)) :=
    fun i => M.prepMeasure_isProbability (x i)
  unfold JointPreparationModel.prodRef
  infer_instance

def JointPreparationModel.ReproducesBorn {Λ : Type*} [MeasurableSpace Λ] {n : ℕ} {κ : Type*}
    [Fintype κ] (M : JointPreparationModel Λ n κ) (bornProb : κ → (Fin n → Fin 2) → ℝ) : Prop :=
  ∀ (k : κ) (x : Fin n → Fin 2),
    ∫ ω, M.ξ k ω ∂(M.μJoint x) = bornProb k x

/-- Canonical single-copy continuous overlap integral wrt `M.μ₀ + M.μ₁`. -/
noncomputable def JointPreparationModel.singleCopyOverlap {Λ : Type*} [MeasurableSpace Λ]
    {n : ℕ} {κ : Type*} [Fintype κ] (M : JointPreparationModel Λ n κ) : ℝ :=
  (∫⁻ l, min (M.μ₀.rnDeriv (M.μ₀ + M.μ₁) l) (M.μ₁.rnDeriv (M.μ₀ + M.μ₁) l) ∂(M.μ₀ + M.μ₁)).toReal

theorem JointPreparationModel.singleCopyOverlap_nonneg {Λ : Type*} [MeasurableSpace Λ]
    {n : ℕ} {κ : Type*} [Fintype κ] (M : JointPreparationModel Λ n κ) :
    0 ≤ M.singleCopyOverlap :=
  ENNReal.toReal_nonneg

theorem JointPreparationModel.ξ_le_one {Λ : Type*} [MeasurableSpace Λ] {n : ℕ} {κ : Type*}
    [Fintype κ] (M : JointPreparationModel Λ n κ) (k : κ) (ω : Fin n → Λ) :
    M.ξ k ω ≤ 1 := by
  have hle : M.ξ k ω ≤ ∑ j : κ, M.ξ j ω :=
    Finset.single_le_sum (fun j _ => M.ξ_nonneg j ω) (Finset.mem_univ k)
  linarith [M.ξ_sum_one ω]

theorem JointPreparationModel.ξ_integrable {Λ : Type*} [MeasurableSpace Λ] {n : ℕ} {κ : Type*}
    [Fintype κ] (M : JointPreparationModel Λ n κ) (k : κ) (x : Fin n → Fin 2) :
    Integrable (M.ξ k) (M.μJoint x) := by
  haveI : IsProbabilityMeasure (M.μJoint x) := M.μJoint_prob x
  refine (integrable_const (1 : ℝ)).mono' (M.ξ_measurable k).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (M.ξ_nonneg k ω)]
  exact M.ξ_le_one k ω

/-- **Quantitative `δ`-Relaxed PBR Stability (`relaxed_pbr_overlap_le_of_tv_bound`):**
If a `JointPreparationModel` reproduces an antidistinguishable Born table and every joint
preparation `M.μJoint x` is within total variation `δ` of the independent product `M.prodRef x`,
then the single-copy epistemic overlap satisfies `M.singleCopyOverlap ^ n ≤ (Fintype.card κ : ℝ) * δ`. -/
theorem relaxed_pbr_overlap_le_of_tv_bound {Λ : Type*} [MeasurableSpace Λ]
    {n : ℕ} {κ : Type*} [Fintype κ] [Nonempty κ]
    (M : JointPreparationModel Λ n κ) (bornProb : κ → (Fin n → Fin 2) → ℝ)
    (hrep : M.ReproducesBorn bornProb)
    (hanti : ∀ k : κ, ∃ x : Fin n → Fin 2, bornProb k x = 0)
    {δ : ℝ} (hδ : ∀ x : Fin n → Fin 2, measureTVDist (M.μJoint x) (M.prodRef x) ≤ δ) :
    M.singleCopyOverlap ^ n ≤ (Fintype.card κ : ℝ) * δ := by
  haveI : IsProbabilityMeasure M.μ₀ := M.μ₀_prob
  haveI : IsProbabilityMeasure M.μ₁ := M.μ₁_prob
  let ν : Measure Λ := M.μ₀ + M.μ₁
  haveI : IsFiniteMeasure ν := inferInstance
  let f₀ : Λ → ℝ≥0∞ := M.μ₀.rnDeriv ν
  let f₁ : Λ → ℝ≥0∞ := M.μ₁.rnDeriv ν
  let g : Λ → ℝ≥0∞ := fun l => min (f₀ l) (f₁ l)
  let r₀ : Λ → ℝ≥0∞ := fun l => f₀ l - g l
  let r₁ : Λ → ℝ≥0∞ := fun l => f₁ l - g l
  have hf₀ : Measurable f₀ := Measure.measurable_rnDeriv M.μ₀ ν
  have hf₁ : Measurable f₁ := Measure.measurable_rnDeriv M.μ₁ ν
  have hg : Measurable g := hf₀.min hf₁
  have h₀_ac : M.μ₀ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hνs =>
    (add_eq_zero.mp (by simpa only [ν, Measure.add_apply] using hνs)).1
  have h₁_ac : M.μ₁ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hνs =>
    (add_eq_zero.mp (by simpa only [ν, Measure.add_apply] using hνs)).2
  have hwd₀ : ν.withDensity f₀ = M.μ₀ := Measure.withDensity_rnDeriv_eq M.μ₀ ν h₀_ac
  have hwd₁ : ν.withDensity f₁ = M.μ₁ := Measure.withDensity_rnDeriv_eq M.μ₁ ν h₁_ac
  let m : Measure Λ := ν.withDensity g
  let rem₀ : Measure Λ := ν.withDensity r₀
  let rem₁ : Measure Λ := ν.withDensity r₁
  have hAdd₀ : m + rem₀ = M.μ₀ := by
    rw [← hwd₀]
    refine Measure.ext fun A hA => ?_
    rw [Measure.add_apply, withDensity_apply _ hA, withDensity_apply _ hA, withDensity_apply _ hA,
      ← lintegral_add_left hg]
    congr 1
    funext l
    exact add_tsub_cancel_of_le (min_le_left _ _)
  have hAdd₁ : m + rem₁ = M.μ₁ := by
    rw [← hwd₁]
    refine Measure.ext fun A hA => ?_
    rw [Measure.add_apply, withDensity_apply _ hA, withDensity_apply _ hA, withDensity_apply _ hA,
      ← lintegral_add_left hg]
    congr 1
    funext l
    exact add_tsub_cancel_of_le (min_le_right _ _)
  have hm_fin : IsFiniteMeasure m := ⟨by
    have hle : m Set.univ ≤ M.μ₀ Set.univ := by rw [← hAdd₀, Measure.add_apply]; exact le_self_add
    exact lt_of_le_of_lt hle (by rw [measure_univ]; simp)⟩
  have hrem₀_fin : IsFiniteMeasure rem₀ := ⟨by
    have hle : rem₀ Set.univ ≤ M.μ₀ Set.univ := by rw [← hAdd₀, Measure.add_apply]; exact le_add_self
    exact lt_of_le_of_lt hle (by rw [measure_univ]; simp)⟩
  have hrem₁_fin : IsFiniteMeasure rem₁ := ⟨by
    have hle : rem₁ Set.univ ≤ M.μ₁ Set.univ := by rw [← hAdd₁, Measure.add_apply]; exact le_add_self
    exact lt_of_le_of_lt hle (by rw [measure_univ]; simp)⟩
  let piM : Measure (Fin n → Λ) := Measure.pi (fun _ : Fin n => m)
  haveI : IsFiniteMeasure m := hm_fin
  haveI : IsFiniteMeasure piM := inferInstance
  have hm_univ : m Set.univ = ENNReal.ofReal M.singleCopyOverlap := by
    have h1 : m Set.univ = ∫⁻ l, g l ∂ν := by
      rw [withDensity_apply _ MeasurableSet.univ]; simp
    rw [h1]
    have hfin : ∫⁻ l, g l ∂ν ≠ ⊤ := by
      have hle : ∫⁻ l, g l ∂ν ≤ M.μ₀ Set.univ := by
        rw [← h1]; rw [← hAdd₀, Measure.add_apply]; exact le_self_add
      exact ne_top_of_le_ne_top (measure_ne_top M.μ₀ _) hle
    exact (ENNReal.ofReal_toReal hfin).symm
  have hpiM_univ : piM.real Set.univ = M.singleCopyOverlap ^ n := by
    have hU : (Set.univ : Set (Fin n → Λ)) = Set.univ.pi (fun _ => Set.univ) := by ext ω; simp
    rw [Measure.real]
    change (Measure.pi (fun _ : Fin n => m) Set.univ).toReal = _
    rw [hU, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, hm_univ, ENNReal.toReal_ofReal M.singleCopyOverlap_nonneg]
  let c : ℝ := (Fintype.card κ : ℝ)⁻¹
  have hc_pos : 0 < c := by
    dsimp [c]
    exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  let E : κ → Set (Fin n → Λ) := fun k => {ω | c ≤ M.ξ k ω}
  have hE_meas : ∀ k, MeasurableSet (E k) :=
    fun k => measurableSet_le measurable_const (M.ξ_measurable k)
  have hE_cov : (Set.univ : Set (Fin n → Λ)) ⊆ ⋃ k : κ, E k := by
    intro ω _
    by_contra hnone
    have hlt : ∀ k : κ, M.ξ k ω < c := fun k =>
      not_le.mp fun hk => hnone (Set.mem_iUnion.mpr ⟨k, hk⟩)
    have hsum : ∑ k : κ, M.ξ k ω < ∑ _k : κ, c :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => hlt k
    have hsum_c : ∑ _k : κ, c = 1 := by
      simp [c]
    linarith [M.ξ_sum_one ω, hsum_c]
  have hpiM_Ek_le : ∀ k : κ, piM.real (E k) ≤ δ := by
    intro k
    obtain ⟨x, hx⟩ := hanti k
    haveI : IsProbabilityMeasure (M.μJoint x) := M.μJoint_prob x
    haveI : IsProbabilityMeasure (M.prodRef x) := M.prodRef_isProbability x
    have hint_zero : ∫ ω, M.ξ k ω ∂(M.μJoint x) = 0 := by rw [hrep k x, hx]
    have hlint_zero : ∫⁻ ω, ENNReal.ofReal (M.ξ k ω) ∂(M.μJoint x) = 0 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (M.ξ_integrable k x)
        (Filter.Eventually.of_forall fun ω => M.ξ_nonneg k ω), hint_zero]
      simp
    have hJoint_zero : (M.μJoint x) (E k) = 0 := by
      have hmul : ENNReal.ofReal c * (M.μJoint x) (E k) = 0 := by
        apply le_antisymm _ zero_le
        calc
          ENNReal.ofReal c * (M.μJoint x) (E k)
              = ∫⁻ _ in E k, ENNReal.ofReal c ∂(M.μJoint x) := by rw [setLIntegral_const]
          _ ≤ ∫⁻ ω in E k, ENNReal.ofReal (M.ξ k ω) ∂(M.μJoint x) :=
              setLIntegral_mono_ae' (hE_meas k)
                (Filter.Eventually.of_forall fun ω hω => ENNReal.ofReal_le_ofReal hω)
          _ ≤ ∫⁻ ω, ENNReal.ofReal (M.ξ k ω) ∂(M.μJoint x) := setLIntegral_le_lintegral (E k) _
          _ = 0 := hlint_zero
      rcases mul_eq_zero.mp hmul with hc0 | hEk0
      · exact absurd hc0 (ENNReal.ofReal_pos.mpr hc_pos).ne'
      · exact hEk0
    have hRef_le : (M.prodRef x).real (E k) ≤ δ := by
      have hReal0 : (M.μJoint x).real (E k) = 0 := by rw [Measure.real, hJoint_zero, ENNReal.toReal_zero]
      have htv := abs_measureReal_sub_le_measureTVDist (M.μJoint x) (M.prodRef x) (hE_meas k)
      rw [hReal0, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg] at htv
      exact htv.trans (hδ x)
    let rem : Fin n → Measure Λ := fun i => if x i = 0 then rem₀ else rem₁
    have hrem_fin : ∀ i : Fin n, IsFiniteMeasure (rem i) := by
      intro i
      by_cases hxi : x i = 0
      · simp only [rem, hxi, ↓reduceIte]; exact hrem₀_fin
      · simp only [rem, hxi, ↓reduceIte]; exact hrem₁_fin
    have hsplit : M.prodRef x = Measure.pi (fun i => m + rem i) := by
      unfold JointPreparationModel.prodRef
      congr 1
      funext i
      by_cases hxi : x i = 0
      · simp only [JointPreparationModel.prepMeasure, rem, hxi, ↓reduceIte, hAdd₀]
      · simp only [JointPreparationModel.prepMeasure, rem, hxi, ↓reduceIte, hAdd₁]
    have hle_prod : piM (E k) ≤ (M.prodRef x) (E k) := by
      rw [hsplit]
      exact measure_pi_apply_le_pi_add (fun _ => m) rem (E k)
    have hle_real : piM.real (E k) ≤ (M.prodRef x).real (E k) := by
      rw [Measure.real, Measure.real]
      exact ENNReal.toReal_mono (measure_ne_top (M.prodRef x) _) hle_prod
    exact hle_real.trans hRef_le
  have hCovFin : (Set.univ : Set (Fin n → Λ)) ⊆ ⋃ k ∈ (Finset.univ : Finset κ), E k := by
    intro ω hω
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hE_cov hω)
    exact Set.mem_biUnion (Finset.mem_univ k) hk
  calc
    M.singleCopyOverlap ^ n = piM.real Set.univ := hpiM_univ.symm
    _ ≤ piM.real (⋃ k ∈ (Finset.univ : Finset κ), E k) :=
        measureReal_mono hCovFin (measure_ne_top piM _)
    _ ≤ ∑ k ∈ (Finset.univ : Finset κ), piM.real (E k) :=
        measureReal_biUnion_finset_le Finset.univ E
    _ ≤ ∑ _k ∈ (Finset.univ : Finset κ), δ :=
        Finset.sum_le_sum fun k _ => hpiM_Ek_le k
    _ = (Fintype.card κ : ℝ) * δ := by simp

/-- **Exact Recovery at `δ = 0` (`relaxed_pbr_recovers_zero_at_delta_zero`):**
When `δ = 0` and `0 < n`, `JointPreparationModel` collapses to preparation independence, forcing
`M.singleCopyOverlap = 0`, `M.μ₀ ⟂ₘ M.μ₁`, and vanishing continuous Radon–Nikodym overlap integral. -/
theorem relaxed_pbr_recovers_zero_at_delta_zero {Λ : Type*} [MeasurableSpace Λ]
    {n : ℕ} (hn : 0 < n) {κ : Type*} [Fintype κ] [Nonempty κ]
    (M : JointPreparationModel Λ n κ) (bornProb : κ → (Fin n → Fin 2) → ℝ)
    (hrep : M.ReproducesBorn bornProb)
    (hanti : ∀ k : κ, ∃ x : Fin n → Fin 2, bornProb k x = 0)
    (hδ0 : ∀ x : Fin n → Fin 2, measureTVDist (M.μJoint x) (M.prodRef x) ≤ 0) :
    M.singleCopyOverlap = 0 ∧
    M.μ₀ ⟂ₘ M.μ₁ ∧
    ∫⁻ l, min (M.μ₀.rnDeriv (M.μ₀ + M.μ₁) l) (M.μ₁.rnDeriv (M.μ₀ + M.μ₁) l) ∂(M.μ₀ + M.μ₁) = 0 := by
  have hpow : M.singleCopyOverlap ^ n ≤ (Fintype.card κ : ℝ) * 0 :=
    relaxed_pbr_overlap_le_of_tv_bound M bornProb hrep hanti hδ0
  have hpow0 : M.singleCopyOverlap ^ n = 0 :=
    le_antisymm (by simpa using hpow) (pow_nonneg M.singleCopyOverlap_nonneg n)
  have hov0 : M.singleCopyOverlap = 0 := (pow_eq_zero_iff hn.ne').mp hpow0
  have hJointEq : ∀ x, M.μJoint x = M.prodRef x := by
    intro x
    haveI : IsProbabilityMeasure (M.μJoint x) := M.μJoint_prob x
    haveI : IsProbabilityMeasure (M.prodRef x) := M.prodRef_isProbability x
    refine Measure.ext fun A hA => ?_
    have htv := abs_measureReal_sub_le_measureTVDist (M.μJoint x) (M.prodRef x) hA
    have hzero : |(M.μJoint x).real A - (M.prodRef x).real A| = 0 :=
      le_antisymm (htv.trans (hδ0 x)) (abs_nonneg _)
    have heqR : (M.μJoint x).real A = (M.prodRef x).real A := sub_eq_zero.mp (abs_eq_zero.mp hzero)
    rw [Measure.real, Measure.real] at heqR
    have h1 := congrArg ENNReal.ofReal heqR
    rwa [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
  let M_indep : MeasureOnticModel Λ n κ :=
    { μ₀ := M.μ₀
      μ₁ := M.μ₁
      μ₀_prob := M.μ₀_prob
      μ₁_prob := M.μ₁_prob
      ξ := M.ξ
      ξ_measurable := M.ξ_measurable
      ξ_nonneg := M.ξ_nonneg
      ξ_sum_one := M.ξ_sum_one }
  have hrep_indep : M_indep.ReproducesBorn bornProb := by
    intro k x
    have hprod : M_indep.prodMeasure x = M.prodRef x := by
      unfold MeasureOnticModel.prodMeasure JointPreparationModel.prodRef
      congr 1
    rw [hprod, ← hJointEq x]
    exact hrep k x
  have hSing : M.μ₀ ⟂ₘ M.μ₁ :=
    measure_mutuallySingular_of_antidistinguishable M_indep bornProb hrep_indep hanti
  haveI : IsProbabilityMeasure M.μ₀ := M.μ₀_prob
  haveI : IsProbabilityMeasure M.μ₁ := M.μ₁_prob
  exact ⟨hov0, hSing, measure_rnDeriv_sum_overlap_zero_of_mutuallySingular M.μ₀ M.μ₁ hSing⟩

noncomputable def fin3PrepMeasure (b : Fin 2) : Measure (Fin 3) :=
  ∑ l : Fin 3, ENNReal.ofReal (singleCopyMu b l) • Measure.dirac l

theorem fin3PrepMeasure_apply (b : Fin 2) (l : Fin 3) :
    fin3PrepMeasure b {l} = ENNReal.ofReal (singleCopyMu b l) := by
  unfold fin3PrepMeasure
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single l]
  · rw [Measure.dirac_apply' l MeasurableSet.of_discrete, Set.indicator_of_mem (Set.mem_singleton l),
      Pi.one_apply, mul_one]
  · intro l' _ hne
    rw [Measure.dirac_apply' l' MeasurableSet.of_discrete,
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne), mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ l) hmem

theorem fin3PrepMeasure_isProbability (b : Fin 2) : IsProbabilityMeasure (fin3PrepMeasure b) where
  measure_univ := by
    unfold fin3PrepMeasure
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    have hsum : ∑ l : Fin 3, singleCopyMu b l = 1 := by
      fin_cases b <;> norm_num [singleCopyMu, Fin.sum_univ_three]
    have hnn : ∀ l ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ singleCopyMu b l := by
      intro l _; fin_cases b <;> fin_cases l <;> norm_num [singleCopyMu]
    rw [← ENNReal.ofReal_sum_of_nonneg hnn, hsum, ENNReal.ofReal_one]

noncomputable def fin3PairJoint11 : Measure (Fin 2 → Fin 3) :=
  ENNReal.ofReal (1 / 4) • Measure.dirac (fun i => if i = 0 then (0 : Fin 3) else 2) +
  ENNReal.ofReal (1 / 4) • Measure.dirac (fun i => if i = 0 then (2 : Fin 3) else 0) +
  ENNReal.ofReal (1 / 2) • Measure.dirac (fun _ => (2 : Fin 3))

theorem fin3PairJoint11_isProbability : IsProbabilityMeasure fin3PairJoint11 where
  measure_univ := by
    unfold fin3PairJoint11
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

noncomputable def fin3ConverseResp (k : Fin 4) (ω : Fin 2 → Fin 3) : ℝ :=
  match ω 0, ω 1 with
  | 0, 0 => if k = 3 then 1 else 0
  | 0, 1 => if k = 1 then 1 else 0
  | 1, 0 => if k = 2 then 1 else 0
  | 1, 1 => if k = 3 then 1 else 0
  | 0, 2 => if k = 0 then 1 else 0
  | 1, 2 => if k = 2 then 1 else 0
  | 2, 0 => if k = 0 then 1 else 0
  | 2, 1 => if k = 1 then 1 else 0
  | 2, 2 => if k = 1 ∨ k = 2 then 1 / 2 else 0

/-- **Sharp Converse Witness (`relaxedPBRConverseWitness`):**
Explicit `Fin 3`, `n = 2` `JointPreparationModel` with single-copy overlap `1 / 2` and total
variation deviation `≤ 1 / 4` from `Measure.pi`, reproducing the exact 2-copy PBR Born table of
`|0⟩` and `|+⟩` (`pbrTwoCopyProj`). -/
noncomputable def relaxedPBRConverseWitness : JointPreparationModel (Fin 3) 2 (Fin 4) where
  μ₀ := fin3PrepMeasure 0
  μ₁ := fin3PrepMeasure 1
  μ₀_prob := fin3PrepMeasure_isProbability 0
  μ₁_prob := fin3PrepMeasure_isProbability 1
  μJoint x :=
    if x 0 = 1 ∧ x 1 = 1 then fin3PairJoint11
    else Measure.pi (fun i => if x i = 0 then fin3PrepMeasure 0 else fin3PrepMeasure 1)
  μJoint_prob x := by
    by_cases hx : x 0 = 1 ∧ x 1 = 1
    · simp only [hx, and_self, ↓reduceIte]; exact fin3PairJoint11_isProbability
    · simp only [hx, ↓reduceIte]
      haveI : ∀ i : Fin 2, IsProbabilityMeasure (if x i = 0 then fin3PrepMeasure 0 else fin3PrepMeasure 1) :=
        fun i => by by_cases hxi : x i = 0 <;> [simp [hxi, fin3PrepMeasure_isProbability]; simp [hxi, fin3PrepMeasure_isProbability]]
      infer_instance
  ξ := fin3ConverseResp
  ξ_measurable k := measurable_of_finite _
  ξ_nonneg k ω := by
    have h012 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := fun a => by fin_cases a <;> simp
    rcases h012 (ω 0) with ha | ha | ha <;> rcases h012 (ω 1) with hb | hb | hb <;>
      simp [fin3ConverseResp, ha, hb] <;> split_ifs <;> norm_num
  ξ_sum_one ω := by
    have h012 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := fun a => by fin_cases a <;> simp
    rcases h012 (ω 0) with ha | ha | ha <;> rcases h012 (ω 1) with hb | hb | hb <;>
      (simp [Fin.sum_univ_four, fin3ConverseResp, ha, hb]; try norm_num)

theorem integral_fin_three_prod (μ ν : Measure (Fin 3))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : (Fin 2 → Fin 3) → ℝ) :
    ∫ ω, f ω ∂(Measure.pi fun i : Fin 2 => if i = 0 then μ else ν) =
      ∑ a : Fin 3, ∑ b : Fin 3, (μ.real {a}) * (ν.real {b}) * f (fun i => if i = 0 then a else b) := by
  haveI : IsProbabilityMeasure (Measure.pi fun i : Fin 2 => if i = 0 then μ else ν) := inferInstance
  let e : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
    { toFun := fun ω => (ω 0, ω 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun ω => funext fun i => by fin_cases i <;> rfl
      right_inv := fun p => by cases p; rfl }
  rw [integral_fintype Integrable.of_finite, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  let s : Fin 2 → Set (Fin 3) := fun i => if i = 0 then {a} else {b}
  have hSingleton : ({(fun i : Fin 2 => if i = 0 then a else b)} : Set (Fin 2 → Fin 3)) =
      Set.univ.pi s := by
    ext ω
    simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_true_left, s]
    constructor
    · intro h i; subst h; fin_cases i <;> simp
    · intro h; funext i
      by_cases hi : i = 0
      · subst hi; simpa [s] using h 0
      · have hi1 : i = 1 :=
          Fin.ext (by have hlt := i.isLt; have hne : i.val ≠ 0 := fun h' => hi (Fin.ext h'); omega)
        subst hi1; simpa [s] using h 1
  have he : e.symm (a, b) = (fun i : Fin 2 => if i = 0 then a else b) := rfl
  rw [he, smul_eq_mul, Measure.real, hSingleton, Measure.pi_pi, Fin.prod_univ_two]
  simp only [s, ↓reduceIte, Fin.one_eq_zero_iff]
  rw [ENNReal.toReal_mul, Measure.real, Measure.real]
  rfl

/-- **TV Distance Bound for `relaxedPBRConverseWitness` (`relaxedPBRConverse_tv_le`):** -/
theorem relaxedPBRConverse_tv_le :
    ∀ x : Fin 2 → Fin 2,
      measureTVDist (relaxedPBRConverseWitness.μJoint x) (relaxedPBRConverseWitness.prodRef x) ≤ 1 / 4 := by
  classical
  haveI : ∀ b : Fin 2, IsProbabilityMeasure (fin3PrepMeasure b) := fin3PrepMeasure_isProbability
  intro x
  by_cases hx : x 0 = 1 ∧ x 1 = 1
  · haveI : IsProbabilityMeasure (relaxedPBRConverseWitness.μJoint x) :=
      relaxedPBRConverseWitness.μJoint_prob x
    haveI : IsProbabilityMeasure (relaxedPBRConverseWitness.prodRef x) :=
      relaxedPBRConverseWitness.prodRef_isProbability x
    refine csSup_le (tvSet_nonempty _ _) ?_
    rintro r ⟨A, _, rfl⟩
    have hProdEq : relaxedPBRConverseWitness.prodRef x =
        Measure.pi (fun i : Fin 2 => if i = 0 then fin3PrepMeasure 1 else fin3PrepMeasure 1) := by
      unfold JointPreparationModel.prodRef
      congr 1; funext i
      by_cases hi : i = 0
      · simp [JointPreparationModel.prepMeasure, relaxedPBRConverseWitness, hi, hx.1]
      · have hi1 : i = 1 :=
          Fin.ext (by have hlt := i.isLt; have hne : i.val ≠ 0 := fun h => hi (Fin.ext h); omega)
        simp [JointPreparationModel.prepMeasure, relaxedPBRConverseWitness, hi1, hx.2]
    have hJeq : relaxedPBRConverseWitness.μJoint x = fin3PairJoint11 := by
      simp [relaxedPBRConverseWitness, hx]
    let p00 : Fin 2 → Fin 3 := fun _ => 0
    let p02 : Fin 2 → Fin 3 := fun i => if i = 0 then 0 else 2
    let p20 : Fin 2 → Fin 3 := fun i => if i = 0 then 2 else 0
    let p22 : Fin 2 → Fin 3 := fun _ => 2
    have hp02_eq : (fun i : Fin 2 => if i = 0 then (0 : Fin 3) else 2) = p02 := rfl
    have hp20_eq : (fun i : Fin 2 => if i = 0 then (2 : Fin 3) else 0) = p20 := rfl
    have hp22_eq : (fun _ : Fin 2 => (2 : Fin 3)) = p22 := rfl
    have hRealJ : (fin3PairJoint11).real A =
        (if p02 ∈ A then (1 / 4 : ℝ) else 0) +
        (if p20 ∈ A then (1 / 4 : ℝ) else 0) +
        (if p22 ∈ A then (1 / 2 : ℝ) else 0) := by
      have h14 : (ENNReal.ofReal (1 / 4)).toReal = 1 / 4 := ENNReal.toReal_ofReal (by norm_num)
      have h12 : (ENNReal.ofReal (1 / 2)).toReal = 1 / 2 := ENNReal.toReal_ofReal (by norm_num)
      rw [Measure.real]
      unfold fin3PairJoint11
      rw [Measure.add_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        Measure.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Measure.dirac_apply' _ MeasurableSet.of_discrete]
      rw [ENNReal.toReal_add
          (ENNReal.add_ne_top.mpr
            ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases h : p02 ∈ A <;> simp [hp02_eq, h]),
             ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases h : p20 ∈ A <;> simp [hp20_eq, h])⟩)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases h : p22 ∈ A <;> simp [hp22_eq, h])),
        ENNReal.toReal_add
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases h : p02 ∈ A <;> simp [hp02_eq, h]))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases h : p20 ∈ A <;> simp [hp20_eq, h])),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, h14, h12]
      by_cases h02 : p02 ∈ A <;> by_cases h20 : p20 ∈ A <;> by_cases h22 : p22 ∈ A <;>
        simp [hp02_eq, hp20_eq, hp22_eq, h02, h20, h22]
    have hRealP : (relaxedPBRConverseWitness.prodRef x).real A =
        (if p00 ∈ A then (1 / 4 : ℝ) else 0) +
        (if p02 ∈ A then (1 / 4 : ℝ) else 0) +
        (if p20 ∈ A then (1 / 4 : ℝ) else 0) +
        (if p22 ∈ A then (1 / 4 : ℝ) else 0) := by
      have hInd : (relaxedPBRConverseWitness.prodRef x).real A =
          ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂(relaxedPBRConverseWitness.prodRef x) := by
        rw [integral_indicator_const (1 : ℝ) MeasurableSet.of_discrete, smul_eq_mul, mul_one]
      rw [hInd, hProdEq, integral_fin_three_prod]
      have hm1 : ∀ l : Fin 3, (fin3PrepMeasure 1).real {l} = singleCopyMu 1 l := by
        intro l
        rw [Measure.real, fin3PrepMeasure_apply, ENNReal.toReal_ofReal (by fin_cases l <;> norm_num [singleCopyMu])]
      simp_rw [hm1]
      simp only [Fin.sum_univ_three, singleCopyMu, Fin.reduceEq, ↓reduceIte]
      have h00 : (fun i : Fin 2 => if i = 0 then (0 : Fin 3) else 0) = p00 := by
        funext i; fin_cases i <;> rfl
      have h02' : (fun i : Fin 2 => if i = 0 then (0 : Fin 3) else 2) = p02 := rfl
      have h20' : (fun i : Fin 2 => if i = 0 then (2 : Fin 3) else 0) = p20 := rfl
      have h22' : (fun i : Fin 2 => if i = 0 then (2 : Fin 3) else 2) = p22 := by
        funext i; fin_cases i <;> rfl
      rw [h00, h02', h20', h22']
      by_cases c00 : p00 ∈ A <;> by_cases c02 : p02 ∈ A <;>
        by_cases c20 : p20 ∈ A <;> by_cases c22 : p22 ∈ A <;>
        simp [c00, c02, c20, c22] <;> norm_num
    rw [hJeq, hRealJ, hRealP]
    by_cases c00 : p00 ∈ A <;> by_cases c22 : p22 ∈ A <;> simp [*] <;> (ring_nf; norm_num)
  · have hEq : relaxedPBRConverseWitness.μJoint x = relaxedPBRConverseWitness.prodRef x := by
      unfold JointPreparationModel.prodRef JointPreparationModel.prepMeasure
      simp only [relaxedPBRConverseWitness, hx, ↓reduceIte]
    haveI : IsProbabilityMeasure (relaxedPBRConverseWitness.prodRef x) :=
      relaxedPBRConverseWitness.prodRef_isProbability x
    rw [hEq, measureTVDist_self]
    norm_num

/-- **Discrete Sum Formula for `fin3PairJoint11` (`fin3PairJoint11_sum_eq`):** -/
theorem fin3PairJoint11_sum_eq (g : (Fin 2 → Fin 3) → ℝ) :
    (∑ ω : Fin 2 → Fin 3, (fin3PairJoint11).real {ω} * g ω) =
      (1 / 4 : ℝ) * g (fun i => if i = 0 then 0 else 2) +
      (1 / 4 : ℝ) * g (fun i => if i = 0 then 2 else 0) +
      (1 / 2 : ℝ) * g (fun _ => 2) := by
  have hm11 : ∀ ω : Fin 2 → Fin 3,
      (fin3PairJoint11).real {ω} =
        (if ω = (fun i => if i = 0 then (0 : Fin 3) else 2) then (1 / 4 : ℝ) else 0) +
        (if ω = (fun i => if i = 0 then (2 : Fin 3) else 0) then (1 / 4 : ℝ) else 0) +
        (if ω = (fun _ => (2 : Fin 3)) then (1 / 2 : ℝ) else 0) := by
    intro ω
    have hterm : ∀ (c : ℝ) (q : Fin 2 → Fin 3),
        (ENNReal.ofReal c * ({ω} : Set (Fin 2 → Fin 3)).indicator 1 q) =
          ENNReal.ofReal (if ω = q then c else 0) := by
      intro c q
      by_cases h : ω = q <;> simp [h]
    rw [Measure.real]
    unfold fin3PairJoint11
    rw [Measure.add_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Measure.dirac_apply' _ MeasurableSet.of_discrete,
      hterm (1 / 4), hterm (1 / 4), hterm (1 / 2),
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
        ENNReal.ofReal_ne_top,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by split_ifs <;> norm_num),
      ENNReal.toReal_ofReal (by split_ifs <;> norm_num),
      ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]
  simp_rw [hm11]
  let e : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
    { toFun := fun ω => (ω 0, ω 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun ω => funext fun i => by fin_cases i <;> rfl
      right_inv := fun p => by cases p; rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp [Fin.sum_univ_three, e, funext_iff, Fin.forall_fin_two]
  ring

/-- **Born Rule Reproduction `(1, 1)` Branch (`relaxedPBRConverse_reproducesBorn_11`):** -/
theorem relaxedPBRConverse_reproducesBorn_11 (k : Fin 4) (x : Fin 2 → Fin 2)
    (hx0 : x 0 = 1) (hx1 : x 1 = 1) :
    (∫ ω, relaxedPBRConverseWitness.ξ k ω ∂(relaxedPBRConverseWitness.μJoint x)) =
      (pbrTwoCopyProj k * ((pbrTwoCopyInputState (x 0)).mat ⊗ₖ (pbrTwoCopyInputState (x 1)).mat)).trace.re := by
  have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2_4 : Real.sqrt 2 ^ 4 = 4 := by nlinarith [hrt2]
  have hrt2_6 : Real.sqrt 2 ^ 6 = 8 := by nlinarith [hrt2, hrt2_4]
  have hBornEval : ∀ (k : Fin 4) (a b : Fin 2),
      (pbrTwoCopyProj k * ((pbrTwoCopyInputState a).mat ⊗ₖ (pbrTwoCopyInputState b).mat)).trace.re =
        ((star (ketProd (pbrTwoCopyInputKet a) (pbrTwoCopyInputKet b)) ⬝ᵥ pbrTwoCopyBasisKet k) *
          (star (pbrTwoCopyBasisKet k) ⬝ᵥ ketProd (pbrTwoCopyInputKet a) (pbrTwoCopyInputKet b))).re := by
    intro k a b
    rw [pbrTwoCopyInputState_mat_eq a, pbrTwoCopyInputState_mat_eq b,
      ← densityPure_ketProd_eq_kronecker, pbrTwoCopyProj, pureProj_mul_pureState_trace]
  have hJ : relaxedPBRConverseWitness.μJoint x = fin3PairJoint11 := by
    simp [relaxedPBRConverseWitness, hx0, hx1]
  rw [hJ]
  haveI : IsProbabilityMeasure fin3PairJoint11 := fin3PairJoint11_isProbability
  rw [integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul, fin3PairJoint11_sum_eq]
  rw [hx0, hx1, hBornEval]
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
    pbrTwoCopyBasisKet_eval, ketProd, pbrTwoCopyInputKet,
    if_neg (by decide : (1 : Fin 2) ≠ 0), plusVec]
  dsimp only [relaxedPBRConverseWitness]
  fin_cases k <;> simp [fin3ConverseResp]
  all_goals (ring_nf; (try rw [hrt2_4]); (try rw [hrt2_6]); norm_num)

/-- **Exact 2-Copy PBR Born Rule Reproduction (`relaxedPBRConverse_reproducesBorn`):** -/
theorem relaxedPBRConverse_reproducesBorn :
    relaxedPBRConverseWitness.ReproducesBorn (fun k x =>
      (pbrTwoCopyProj k * ((pbrTwoCopyInputState (x 0)).mat ⊗ₖ (pbrTwoCopyInputState (x 1)).mat)).trace.re) := by
  haveI : ∀ b : Fin 2, IsProbabilityMeasure (fin3PrepMeasure b) := fin3PrepMeasure_isProbability
  intro k x
  have hm : ∀ (b : Fin 2) (l : Fin 3), (fin3PrepMeasure b).real {l} = singleCopyMu b l := by
    intro b l
    rw [Measure.real, fin3PrepMeasure_apply,
      ENNReal.toReal_ofReal (by fin_cases b <;> fin_cases l <;> norm_num [singleCopyMu])]
  have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2_4 : Real.sqrt 2 ^ 4 = 4 := by nlinarith [hrt2]
  have hrt2_6 : Real.sqrt 2 ^ 6 = 8 := by nlinarith [hrt2, hrt2_4]
  have hBornEval : ∀ (k : Fin 4) (a b : Fin 2),
      (pbrTwoCopyProj k * ((pbrTwoCopyInputState a).mat ⊗ₖ (pbrTwoCopyInputState b).mat)).trace.re =
        ((star (ketProd (pbrTwoCopyInputKet a) (pbrTwoCopyInputKet b)) ⬝ᵥ pbrTwoCopyBasisKet k) *
          (star (pbrTwoCopyBasisKet k) ⬝ᵥ ketProd (pbrTwoCopyInputKet a) (pbrTwoCopyInputKet b))).re := by
    intro k a b
    rw [pbrTwoCopyInputState_mat_eq a, pbrTwoCopyInputState_mat_eq b,
      ← densityPure_ketProd_eq_kronecker, pbrTwoCopyProj, pureProj_mul_pureState_trace]
  have h01 : ∀ b : Fin 2, b = 0 ∨ b = 1 := fun b => by fin_cases b <;> [left; right] <;> rfl
  rcases h01 (x 0) with hx0 | hx0 <;> rcases h01 (x 1) with hx1 | hx1
  · have hne : ¬ (x 0 = 1 ∧ x 1 = 1) := by rw [hx0, hx1]; decide
    have hJ : relaxedPBRConverseWitness.μJoint x =
        Measure.pi (fun i : Fin 2 => if i = 0 then fin3PrepMeasure 0 else fin3PrepMeasure 0) := by
      simp only [relaxedPBRConverseWitness, hne, ↓reduceIte]
      congr 1; funext i
      rcases h01 i with hi | hi <;> simp [hi, hx0, hx1]
    rw [hJ, integral_fin_three_prod]
    simp_rw [hm]
    rw [hx0, hx1, hBornEval]
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
      pbrTwoCopyBasisKet_eval, ketProd, pbrTwoCopyInputKet, ket0]
    dsimp only [relaxedPBRConverseWitness]
    fin_cases k <;> simp [Fin.sum_univ_three, singleCopyMu, fin3ConverseResp]
    all_goals (ring_nf; (try rw [hrt2]); norm_num)
  · have hne : ¬ (x 0 = 1 ∧ x 1 = 1) := by rw [hx0, hx1]; decide
    have hJ : relaxedPBRConverseWitness.μJoint x =
        Measure.pi (fun i : Fin 2 => if i = 0 then fin3PrepMeasure 0 else fin3PrepMeasure 1) := by
      simp only [relaxedPBRConverseWitness, hne, ↓reduceIte]
      congr 1; funext i
      rcases h01 i with hi | hi <;> simp [hi, hx0, hx1]
    rw [hJ, integral_fin_three_prod]
    simp_rw [hm]
    rw [hx0, hx1, hBornEval]
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
      pbrTwoCopyBasisKet_eval, ketProd, pbrTwoCopyInputKet,
      if_neg (by decide : (1 : Fin 2) ≠ 0), ket0, plusVec]
    dsimp only [relaxedPBRConverseWitness]
    fin_cases k <;> simp [Fin.sum_univ_three, singleCopyMu, fin3ConverseResp]
    all_goals (ring_nf; (try rw [hrt2]); (try rw [hrt2_4]); norm_num)
  · have hne : ¬ (x 0 = 1 ∧ x 1 = 1) := by rw [hx0, hx1]; decide
    have hJ : relaxedPBRConverseWitness.μJoint x =
        Measure.pi (fun i : Fin 2 => if i = 0 then fin3PrepMeasure 1 else fin3PrepMeasure 0) := by
      simp only [relaxedPBRConverseWitness, hne, ↓reduceIte]
      congr 1; funext i
      rcases h01 i with hi | hi <;> simp [hi, hx0, hx1]
    rw [hJ, integral_fin_three_prod]
    simp_rw [hm]
    rw [hx0, hx1, hBornEval]
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
      pbrTwoCopyBasisKet_eval, ketProd, pbrTwoCopyInputKet,
      if_neg (by decide : (1 : Fin 2) ≠ 0), ket0, plusVec]
    dsimp only [relaxedPBRConverseWitness]
    fin_cases k <;> simp [Fin.sum_univ_three, singleCopyMu, fin3ConverseResp]
    all_goals (ring_nf; (try rw [hrt2]); (try rw [hrt2_4]); norm_num)
  · exact relaxedPBRConverse_reproducesBorn_11 k x hx0 hx1

/-- **Single-Copy Epistemic Overlap for `relaxedPBRConverseWitness` (`relaxedPBRConverse_singleCopyOverlap`):** -/
theorem relaxedPBRConverse_singleCopyOverlap :
    relaxedPBRConverseWitness.singleCopyOverlap = 1 / 2 ∧
      ¬ (relaxedPBRConverseWitness.μ₀ ⟂ₘ relaxedPBRConverseWitness.μ₁) := by
  let μ₀ := fin3PrepMeasure 0
  let μ₁ := fin3PrepMeasure 1
  let ν := μ₀ + μ₁
  haveI : IsProbabilityMeasure μ₀ := fin3PrepMeasure_isProbability 0
  haveI : IsProbabilityMeasure μ₁ := fin3PrepMeasure_isProbability 1
  haveI : IsFiniteMeasure ν := inferInstance
  have h₀_ac : μ₀ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hνs =>
    (add_eq_zero.mp (by simpa only [ν, Measure.add_apply] using hνs)).1
  have h₁_ac : μ₁ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hνs =>
    (add_eq_zero.mp (by simpa only [ν, Measure.add_apply] using hνs)).2
  have hwd₀ := Measure.withDensity_rnDeriv_eq μ₀ ν h₀_ac
  have hwd₁ := Measure.withDensity_rnDeriv_eq μ₁ ν h₁_ac
  have hrn : ∀ l : Fin 3,
      μ₀.rnDeriv ν l * ν {l} = μ₀ {l} ∧ μ₁.rnDeriv ν l * ν {l} = μ₁ {l} := by
    intro l
    have e0 := congrArg (fun m : Measure (Fin 3) => m {l}) hwd₀
    have e1 := congrArg (fun m : Measure (Fin 3) => m {l}) hwd₁
    dsimp only at e0 e1
    rw [withDensity_apply _ MeasurableSet.of_discrete, lintegral_singleton] at e0 e1
    exact ⟨e0, e1⟩
  have hν_val : ∀ l : Fin 3, ν {l} = ENNReal.ofReal (singleCopyMu 0 l) + ENNReal.ofReal (singleCopyMu 1 l) := by
    intro l
    dsimp only [ν, μ₀, μ₁]
    rw [Measure.add_apply, fin3PrepMeasure_apply, fin3PrepMeasure_apply]
  have hrn0 : μ₀.rnDeriv ν 0 = ENNReal.ofReal (1 / 2) ∧ μ₁.rnDeriv ν 0 = ENNReal.ofReal (1 / 2) := by
    have hν0 : ν {0} = 1 := by
      rw [hν_val 0]
      simp only [singleCopyMu, ↓reduceIte]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have h := hrn 0
    rw [hν0, mul_one, mul_one, fin3PrepMeasure_apply, fin3PrepMeasure_apply] at h
    simpa [singleCopyMu] using h
  have hrn1 : μ₁.rnDeriv ν 1 = 0 := by
    have hν1 : ν {1} = ENNReal.ofReal (1 / 2) := by
      rw [hν_val 1]; simp [singleCopyMu]
    have h := (hrn 1).2
    rw [hν1, fin3PrepMeasure_apply] at h
    simp only [singleCopyMu, Fin.reduceEq, ↓reduceIte, ENNReal.ofReal_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hrn2 : μ₀.rnDeriv ν 2 = 0 := by
    have hν2 : ν {2} = ENNReal.ofReal (1 / 2) := by
      rw [hν_val 2]; simp [singleCopyMu]
    have h := (hrn 2).1
    rw [hν2, fin3PrepMeasure_apply] at h
    simp only [singleCopyMu, ↓reduceIte, ENNReal.ofReal_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hLint : ∫⁻ l, min (μ₀.rnDeriv ν l) (μ₁.rnDeriv ν l) ∂ν = ENNReal.ofReal (1 / 2) := by
    rw [lintegral_fintype]
    simp only [Fin.sum_univ_three, hrn0.1, hrn0.2, hrn1, hrn2, min_self, min_zero, zero_min,
      zero_mul, add_zero]
    have hν0 : ν {0} = 1 := by
      rw [hν_val 0]
      simp only [singleCopyMu, ↓reduceIte]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [hν0, mul_one]
  have hovEq : relaxedPBRConverseWitness.singleCopyOverlap = 1 / 2 := by
    change (∫⁻ l, min (μ₀.rnDeriv ν l) (μ₁.rnDeriv ν l) ∂ν).toReal = 1 / 2
    rw [hLint, ENNReal.toReal_ofReal (by norm_num)]
  have hNotSing : ¬ (relaxedPBRConverseWitness.μ₀ ⟂ₘ relaxedPBRConverseWitness.μ₁) := by
    intro hSing
    have h0 := measure_rnDeriv_sum_overlap_zero_of_mutuallySingular μ₀ μ₁ hSing
    rw [hLint] at h0
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne' h0
  exact ⟨hovEq, hNotSing⟩

/-- **Sharp Converse Theorem (`relaxed_pbr_converse_witness`):**
`relaxedPBRConverseWitness` satisfies `measureTVDist (μJoint x) (prodRef x) ≤ 1 / 4` for all `x`,
reproduces the exact 2-copy PBR Born probabilities of `pbrTwoCopyProj` on `|0⟩, |+⟩`, and retains
strictly positive single-copy epistemic overlap `1 / 2 > 0` (with `¬ (μ₀ ⟂ₘ μ₁)`). -/
theorem relaxed_pbr_converse_witness :
    (∀ x : Fin 2 → Fin 2,
      measureTVDist (relaxedPBRConverseWitness.μJoint x) (relaxedPBRConverseWitness.prodRef x) ≤ 1 / 4) ∧
    relaxedPBRConverseWitness.ReproducesBorn (fun k x =>
      (pbrTwoCopyProj k * ((pbrTwoCopyInputState (x 0)).mat ⊗ₖ (pbrTwoCopyInputState (x 1)).mat)).trace.re) ∧
    (relaxedPBRConverseWitness.singleCopyOverlap = 1 / 2 ∧
      ¬ (relaxedPBRConverseWitness.μ₀ ⟂ₘ relaxedPBRConverseWitness.μ₁)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact relaxedPBRConverse_tv_le
  · exact relaxedPBRConverse_reproducesBorn
  · exact relaxedPBRConverse_singleCopyOverlap

/-! ## Section 3: Retrocausal / Measurement-Dependent Loophole & Situational Split -/

set_option genSizeOfSpec false in
/-- Measurement-dependent (retrocausal) `n`-copy ontological model over `[MeasurableSpace Λ]` with
context space `κ` and `n`-qubit outcome space `Fin n → Bool`: preparation distributions `μ x M`
depend on the measurement context `M : κ`, violating measurement independence ("free choice"). -/
structure MeasurementDependentOnticModel (Λ : Type*) [MeasurableSpace Λ]
    (n : ℕ) (κ : Type*) [Fintype κ] where
  μ : (Fin n → Fin 2) → κ → Measure (Fin n → Λ)
  μ_prob : ∀ x M, IsProbabilityMeasure (μ x M)
  ξ : κ → (Fin n → Bool) → (Fin n → Λ) → ℝ
  ξ_measurable : ∀ M k, Measurable (ξ M k)
  ξ_nonneg : ∀ M k ω, 0 ≤ ξ M k ω
  ξ_sum_one : ∀ M ω, ∑ k : Fin n → Bool, ξ M k ω = 1

/-- Measurement independence holds when preparation distributions do not depend on context `M`. -/
def MeasurementDependentOnticModel.IsMeasurementIndependent {Λ : Type*} [MeasurableSpace Λ]
    {n : ℕ} {κ : Type*} [Fintype κ] (model : MeasurementDependentOnticModel Λ n κ) : Prop :=
  ∀ (x : Fin n → Fin 2) (M₁ M₂ : κ), model.μ x M₁ = model.μ x M₂

/-- Reproducing a context-indexed table of Born probabilities. -/
def MeasurementDependentOnticModel.ReproducesBornTable {Λ : Type*} [MeasurableSpace Λ]
    {n : ℕ} {κ : Type*} [Fintype κ] (model : MeasurementDependentOnticModel Λ n κ)
    (bornProb : κ → (Fin n → Bool) → (Fin n → Fin 2) → ℝ) : Prop :=
  ∀ (M : κ) (k : Fin n → Bool) (x : Fin n → Fin 2),
    ∫ ω, model.ξ M k ω ∂(model.μ x M) = bornProb M k x

/-- Embed any preparation-independent `MeasureOnticModel` (with shared preparation measures for
both `M = false` and `M = true`) into `MeasurementDependentOnticModel Λ n Bool`. -/
noncomputable def MeasureOnticModel.toMeasurementDependent {Λ : Type*} [MeasurableSpace Λ]
    {n : ℕ} (M_base : MeasureOnticModel Λ n (Fin n → Bool))
    (ξ_false : (Fin n → Bool) → (Fin n → Λ) → ℝ)
    (hξ_meas : ∀ k, Measurable (ξ_false k))
    (hξ_nn : ∀ k ω, 0 ≤ ξ_false k ω)
    (hξ_sum : ∀ ω, ∑ k : Fin n → Bool, ξ_false k ω = 1) :
    MeasurementDependentOnticModel Λ n Bool where
  μ x _ := M_base.prodMeasure x
  μ_prob x _ := M_base.prodMeasure_isProbability x
  ξ ctx k ω := if ctx then M_base.ξ k ω else ξ_false k ω
  ξ_measurable ctx k := by cases ctx <;> [exact hξ_meas k; exact M_base.ξ_measurable k]
  ξ_nonneg ctx k ω := by cases ctx <;> [exact hξ_nn k ω; exact M_base.ξ_nonneg k ω]
  ξ_sum_one ctx ω := by cases ctx <;> [exact hξ_sum ω; exact M_base.ξ_sum_one ω]

/-- Single-bit (`M : Bool`) measurement-dependent `n`-copy epistemic witness over `Λ = ℝ`:
- For `M = false` (`Z^{⊗ n}`): uses the independent product of continuous `epistemicMu0`,
  `epistemicMu1` (overlap `1 / 2`) with `epistemicRespZ`.
- For `M = true` (arbitrary `n`-qubit orthogonal projection family `P`): uses 1 bit of context `M`
  to select `Measure.dirac` single-copy encoding `0 ↦ 0, 1 ↦ 1`, reproducing `P`'s Born table. -/
noncomputable def retrocausalTwoStateModel (n : ℕ)
    (P : (Fin n → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hP : IsOrthoProjFamily P) :
    MeasurementDependentOnticModel ℝ n Bool where
  μ x ctx :=
    if ctx then
      Measure.pi (fun i => if x i = 0 then Measure.dirac (0 : ℝ) else Measure.dirac 1)
    else
      Measure.pi (fun i => epistemicPrep (x i))
  μ_prob x ctx := by
    cases ctx
    · haveI : ∀ i : Fin n, IsProbabilityMeasure (epistemicPrep (x i)) :=
        fun i => epistemicPrep_isProbability (x i)
      simp only [Bool.false_eq_true, ↓reduceIte]; infer_instance
    · haveI : ∀ i : Fin n, IsProbabilityMeasure
          (if x i = 0 then Measure.dirac (0 : ℝ) else Measure.dirac (1 : ℝ)) := fun i => by
        by_cases hxi : x i = 0 <;> [simp [hxi]; simp [hxi]] <;> infer_instance
      simp only [↓reduceIte]; infer_instance
  ξ ctx k ω :=
    if ctx then
      (P k * (DensityState.pure
        (fun y : Fin n → Bool =>
          ∏ i : Fin n, pbrTwoCopyInputKet (if decide (ω i = 1) then 1 else 0) (if y i then 1 else 0))
        (by
          let f : Fin n → Bool → ℂ := fun i b =>
            star (pbrTwoCopyInputKet (if decide (ω i = 1) then 1 else 0) (if b then 1 else 0)) *
              pbrTwoCopyInputKet (if decide (ω i = 1) then 1 else 0) (if b then 1 else 0)
          have hps := Fintype.prod_sum f
          simp only [dotProduct, Pi.star_apply, star_prod]
          calc
            ∑ y : Fin n → Bool,
                (∏ i : Fin n, star (pbrTwoCopyInputKet (if decide (ω i = 1) then 1 else 0) (if y i then 1 else 0))) *
                (∏ i : Fin n, pbrTwoCopyInputKet (if decide (ω i = 1) then 1 else 0) (if y i then 1 else 0))
                = ∑ y : Fin n → Bool, ∏ i : Fin n, f i (y i) := by
              refine Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm
            _ = ∏ i : Fin n, ∑ b : Bool, f i b := hps.symm
            _ = ∏ _i : Fin n, (1 : ℂ) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              have hn := pbrTwoCopyInputKet_norm (if decide (ω i = 1) then 1 else 0)
              simpa [f, dotProduct, Fin.sum_univ_two, add_comm] using hn
            _ = 1 := Finset.prod_const_one)).mat).trace.re
    else
      ∏ i : Fin n, epistemicRespZ (k i) (fun _ => ω i)
  ξ_measurable ctx k := by
    cases ctx
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine Finset.measurable_prod Finset.univ fun i _ => ?_
      have hcomp : (fun ω : Fin n → ℝ => epistemicRespZ (k i) (fun _ => ω i)) =
          fun ω => if k i then (if ω i ≤ 2 / 3 then 1 else 0) else (if 2 / 3 < ω i then 1 else 0) := rfl
      rw [hcomp]
      cases hk : k i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
          measurable_const measurable_const
      · simp only [↓reduceIte]
        exact Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
          measurable_const measurable_const
    · simp only [↓reduceIte]
      have hφ : Measurable (fun ω : Fin n → ℝ => fun i : Fin n =>
          if decide (ω i = 1) then (1 : Fin 2) else 0) := by
        refine measurable_pi_lambda _ fun i => ?_
        have hEq : (fun ω : Fin n → ℝ => if decide (ω i = 1) then (1 : Fin 2) else 0) =
            fun ω => if ω i = 1 then (1 : Fin 2) else 0 := by
          funext ω; by_cases h : ω i = 1 <;> simp [h]
        rw [hEq]
        exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
          measurable_const measurable_const
      let g : (Fin n → Fin 2) → ℝ := fun x =>
        (P k * (DensityState.pure
          (fun y : Fin n → Bool => ∏ i : Fin n, pbrTwoCopyInputKet (x i) (if y i then 1 else 0))
          (by
            let f : Fin n → Bool → ℂ := fun i b =>
              star (pbrTwoCopyInputKet (x i) (if b then 1 else 0)) *
                pbrTwoCopyInputKet (x i) (if b then 1 else 0)
            have hps := Fintype.prod_sum f
            simp only [dotProduct, Pi.star_apply, star_prod]
            calc
              ∑ y : Fin n → Bool,
                  (∏ i : Fin n, star (pbrTwoCopyInputKet (x i) (if y i then 1 else 0))) *
                  (∏ i : Fin n, pbrTwoCopyInputKet (x i) (if y i then 1 else 0))
                  = ∑ y : Fin n → Bool, ∏ i : Fin n, f i (y i) := by
                refine Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm
              _ = ∏ i : Fin n, ∑ b : Bool, f i b := hps.symm
              _ = ∏ _i : Fin n, (1 : ℂ) := by
                refine Finset.prod_congr rfl fun i _ => ?_
                have hn := pbrTwoCopyInputKet_norm (x i)
                simpa [f, dotProduct, Fin.sum_univ_two, add_comm] using hn
              _ = 1 := Finset.prod_const_one)).mat).trace.re
      change Measurable (g ∘ fun ω : Fin n → ℝ => fun i : Fin n =>
        if decide (ω i = 1) then (1 : Fin 2) else 0)
      exact (measurable_of_finite g).comp hφ
  ξ_nonneg ctx k ω := by
    cases ctx
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine Finset.prod_nonneg fun i _ => ?_
      cases k i <;> dsimp [epistemicRespZ] <;> split_ifs <;> norm_num
    · simp only [↓reduceIte]
      rw [Matrix.trace_mul_comm]
      exact (DensityState.pure _ _).psd.trace_mul_nonneg (isPosSemidef_of_starProjection (hP.1 k))
  ξ_sum_one ctx ω := by
    cases ctx
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => epistemicRespZ b (fun _ => ω i))]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [Fintype.sum_bool]
      dsimp [epistemicRespZ]
      by_cases h : ω i ≤ 2 / 3
      · simp [h, not_lt.mpr h]
      · simp [h, lt_of_not_ge h]
    · simp only [↓reduceIte]
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hP.2.1, Matrix.one_mul]
      exact (DensityState.pure _ _).trace_re

/-- Target Born probability table for context `M : Bool`:
- `M = false`: `n`-copy Pauli-`Z` product probabilities on `|0⟩`/`|+⟩`
- `M = true`: `n`-qubit orthogonal projection family `P` on `pbrTwoCopyInputKet`. -/
noncomputable def twoStateContextBornTable (n : ℕ)
    (P : (Fin n → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Bool → (Fin n → Bool) → (Fin n → Fin 2) → ℝ :=
  fun ctx k x =>
    if ctx then
      (P k * (DensityState.pure
        (fun y : Fin n → Bool => ∏ i : Fin n, pbrTwoCopyInputKet (x i) (if y i then 1 else 0))
        (by
          let f : Fin n → Bool → ℂ := fun i b =>
            star (pbrTwoCopyInputKet (x i) (if b then 1 else 0)) *
              pbrTwoCopyInputKet (x i) (if b then 1 else 0)
          have hps := Fintype.prod_sum f
          simp only [dotProduct, Pi.star_apply, star_prod]
          calc
            ∑ y : Fin n → Bool,
                (∏ i : Fin n, star (pbrTwoCopyInputKet (x i) (if y i then 1 else 0))) *
                (∏ i : Fin n, pbrTwoCopyInputKet (x i) (if y i then 1 else 0))
                = ∑ y : Fin n → Bool, ∏ i : Fin n, f i (y i) := by
              refine Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm
            _ = ∏ i : Fin n, ∑ b : Bool, f i b := hps.symm
            _ = ∏ _i : Fin n, (1 : ℂ) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              have hn := pbrTwoCopyInputKet_norm (x i)
              simpa [f, dotProduct, Fin.sum_univ_two, add_comm] using hn
            _ = 1 := Finset.prod_const_one)).mat).trace.re
    else
      ∏ i : Fin n, (pauliZProj (k i) * (pbrTwoCopyInputState (x i)).mat).trace.re

/-- Average single-copy preparation measure across `M ∈ Bool` (uniform 1-bit context prior):
`(1/2) epistemicPrep b + (1/2) dirac (if b = 0 then 0 else 1)`. -/
noncomputable def retrocausalAvgSingleMu (b : Fin 2) : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • epistemicPrep b +
    ENNReal.ofReal (1 / 2) • (if b = 0 then Measure.dirac (0 : ℝ) else Measure.dirac 1)

theorem retrocausalAvgSingleMu_isProbability (b : Fin 2) :
    IsProbabilityMeasure (retrocausalAvgSingleMu b) where
  measure_univ := by
    haveI : IsProbabilityMeasure (epistemicPrep b) := epistemicPrep_isProbability b
    unfold retrocausalAvgSingleMu
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      measure_univ]
    by_cases hb : b = 0
    · simp only [hb, ↓reduceIte, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · simp only [hb, ↓reduceIte, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num

theorem measure_pi_dirac_real {n : ℕ} (v : Fin n → ℝ) :
    Measure.pi (fun i : Fin n => Measure.dirac (v i)) = Measure.dirac v := by
  apply Measure.pi_eq
  intro s hs
  rw [Measure.dirac_apply' v (MeasurableSet.univ_pi hs)]
  by_cases hv : v ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hv, Pi.one_apply]
    have hmem : ∀ i : Fin n, v i ∈ s i := fun i => hv i (Set.mem_univ i)
    refine (Finset.prod_eq_one fun i _ => ?_).symm
    rw [Measure.dirac_apply' (v i) (hs i), Set.indicator_of_mem (hmem i), Pi.one_apply]
  · rw [Set.indicator_of_notMem hv]
    have hex : ∃ i : Fin n, v i ∉ s i := by
      by_contra hall
      push Not at hall
      exact hv fun i _ => hall i
    obtain ⟨i₀, hi₀⟩ := hex
    refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
    rw [Measure.dirac_apply' (v i₀) (hs i₀), Set.indicator_of_notMem hi₀]

/-- **Single-Bit Retrocausal Epistemic Witness (`measurement_dependent_epistemic_reproduces_born`):**
For EVERY `n : ℕ` and EVERY complete orthogonal projection family `P` on `n` qubits (including
`pbrTwoCopyProj` at `n = 2`), the 1-bit (`M : Bool`) measurement-dependent model
`retrocausalTwoStateModel n P hP` reproduces `twoStateContextBornTable n P` on both `Z^{⊗ n}`
and `P` while retaining `1 / 2` overlap on `M = false` and strictly positive average single-copy
overlap `¬ (retrocausalAvgSingleMu 0 ⟂ₘ retrocausalAvgSingleMu 1)`. -/
theorem measurement_dependent_epistemic_reproduces_born (n : ℕ)
    (P : (Fin n → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hP : IsOrthoProjFamily P) :
    (retrocausalTwoStateModel n P hP).ReproducesBornTable (twoStateContextBornTable n P) ∧
    (∫⁻ r, min (epistemicMu0.rnDeriv unitIntervalMeasure r)
      (epistemicMu1.rnDeriv unitIntervalMeasure r) ∂unitIntervalMeasure = ENNReal.ofReal (1 / 2)) ∧
    ¬ (retrocausalAvgSingleMu 0 ⟂ₘ retrocausalAvgSingleMu 1) := by
  have hRep : (retrocausalTwoStateModel n P hP).ReproducesBornTable (twoStateContextBornTable n P) := by
    intro ctx k x
    cases ctx
    · simp only [retrocausalTwoStateModel, twoStateContextBornTable, Bool.false_eq_true, ↓reduceIte]
      haveI : ∀ i : Fin n, IsProbabilityMeasure (epistemicPrep (x i)) :=
        fun i => epistemicPrep_isProbability (x i)
      let s : Fin n → Set ℝ := fun i => if k i then Set.Iic (2 / 3 : ℝ) else Set.Ioi (2 / 3 : ℝ)
      have hs_meas : ∀ i, MeasurableSet (s i) := fun i => by
        cases hk : k i
        · simp only [s, hk, Bool.false_eq_true, ↓reduceIte]; exact measurableSet_Ioi
        · simp only [s, hk, ↓reduceIte]; exact measurableSet_Iic
      have hfn : (fun ω : Fin n → ℝ => ∏ i : Fin n, epistemicRespZ (k i) (fun _ => ω i)) =
          (Set.univ.pi s).indicator (fun _ => (1 : ℝ)) := by
        funext ω
        by_cases hω : ω ∈ Set.univ.pi s
        · rw [Set.indicator_of_mem hω]
          refine Finset.prod_eq_one fun i _ => ?_
          have hi := hω i (Set.mem_univ i)
          cases hk : k i <;> simp [s, hk] at hi <;> simp [epistemicRespZ, hi]
        · rw [Set.indicator_of_notMem hω]
          have hex : ∃ i : Fin n, ω i ∉ s i := by
            by_contra hall; push Not at hall; exact hω fun i _ => hall i
          obtain ⟨i₀, hi₀⟩ := hex
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          cases hk : k i₀ <;> simp [s, hk] at hi₀ <;> simp [epistemicRespZ, hi₀]
      rw [hfn, integral_indicator_const (1 : ℝ) (MeasurableSet.univ_pi hs_meas), smul_eq_mul,
        mul_one, Measure.real, Measure.pi_pi]
      have hprodReal : (∏ i : Fin n, epistemicPrep (x i) (s i)).toReal =
          ∏ i : Fin n, (epistemicPrep (x i) (s i)).toReal := ENNReal.toReal_prod
      rw [hprodReal]
      refine Finset.prod_congr rfl fun i _ => ?_
      have h01 : ∀ b : Fin 2, b = 0 ∨ b = 1 := fun b => by fin_cases b <;> [left; right] <;> rfl
      have h1d : (epistemicPrep (x i) (s i)).toReal =
          (pauliZProj (k i) * (pbrTwoCopyInputState (x i)).mat).trace.re := by
        cases hk : k i <;> rcases h01 (x i) with hx | hx
        · dsimp only [s]; rw [hk, hx, epistemicPrep_zero, if_neg Bool.false_ne_true]
          unfold epistemicMu0
          have hEmpty : Set.Ioi (2 / 3 : ℝ) ∩ Set.Icc (0 : ℝ) (2 / 3) = ∅ := by
            ext r; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc,
              Set.mem_empty_iff_false, iff_false, not_and]; intro h _ h2; linarith
          rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioi, hEmpty,
            measure_empty, mul_zero, ENNReal.toReal_zero]
          simp [pauliZProj, pbrTwoCopyInputState, ket0State_mat_eq, projZ1, projZ0, Matrix.trace,
            Fin.sum_univ_two]
        · dsimp only [s]; rw [hk, hx, epistemicPrep_one, if_neg Bool.false_ne_true]
          unfold epistemicMu1
          have hInt : Set.Ioi (2 / 3 : ℝ) ∩ Set.Icc (1 / 3 : ℝ) 1 = Set.Ioc (2 / 3 : ℝ) 1 := by
            ext r; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
            exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by linarith [h.1], h.2⟩⟩
          rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioi, hInt,
            Real.volume_Ioc, ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
          simp [pauliZProj, pbrTwoCopyInputState, plusState_mat_eq, projZ1, projXPlus, Matrix.trace,
            Fin.sum_univ_two]
          norm_num
        · dsimp only [s]; rw [hk, hx, epistemicPrep_zero, if_pos rfl]
          unfold epistemicMu0
          have hInt : Set.Iic (2 / 3 : ℝ) ∩ Set.Icc (0 : ℝ) (2 / 3) = Set.Icc (0 : ℝ) (2 / 3) := by
            ext r; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
            exact ⟨fun h => h.2, fun h => ⟨h.2, h⟩⟩
          rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iic, hInt,
            Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
          simp [pauliZProj, pbrTwoCopyInputState, ket0State_mat_eq, projZ0, Matrix.trace,
            Fin.sum_univ_two]
        · dsimp only [s]; rw [hk, hx, epistemicPrep_one, if_pos rfl]
          unfold epistemicMu1
          have hInt : Set.Iic (2 / 3 : ℝ) ∩ Set.Icc (1 / 3 : ℝ) 1 = Set.Icc (1 / 3 : ℝ) (2 / 3) := by
            ext r; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
            exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, by linarith [h.2]⟩⟩
          rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iic, hInt,
            Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
          simp [pauliZProj, pbrTwoCopyInputState, plusState_mat_eq, projZ0, projXPlus, Matrix.trace,
            Fin.sum_univ_two]
          norm_num
      exact h1d
    · simp only [retrocausalTwoStateModel, twoStateContextBornTable, ↓reduceIte]
      let v : Fin n → ℝ := fun i => if x i = 0 then 0 else 1
      have hcomp : (fun i : Fin n => if x i = 0 then Measure.dirac (0 : ℝ) else Measure.dirac 1) =
          fun i => Measure.dirac (v i) := funext fun i => by by_cases h : x i = 0 <;> simp [v, h]
      rw [hcomp, measure_pi_dirac_real v, integral_dirac]
      have h01 : ∀ b : Fin 2, b = 0 ∨ b = 1 := fun b => by fin_cases b <;> [left; right] <;> rfl
      have hv : ∀ i : Fin n, (if decide (v i = 1) then (1 : Fin 2) else 0) = x i := fun i => by
        rcases h01 (x i) with hxi | hxi <;> simp [v, hxi]
      simp only [hv]
  haveI : IsProbabilityMeasure unitIntervalMeasure := unitIntervalMeasure_isProbability
  have hov1 : ∫⁻ r, min (epistemicMu0.rnDeriv unitIntervalMeasure r)
      (epistemicMu1.rnDeriv unitIntervalMeasure r) ∂unitIntervalMeasure = ENNReal.ofReal (1 / 2) :=
    epistemic_rnDeriv_overlap_eq_half unitIntervalMeasure
      epistemicMu0_ac_unitInterval epistemicMu1_ac_unitInterval
  have hNotSing : ¬ (retrocausalAvgSingleMu 0 ⟂ₘ retrocausalAvgSingleMu 1) := by
    rintro ⟨T, hT, h0, h1⟩
    have h0' : epistemicMu0 T = 0 := by
      have hle : ENNReal.ofReal (1 / 2) * epistemicMu0 T ≤ retrocausalAvgSingleMu 0 T := by
        unfold retrocausalAvgSingleMu
        rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
        exact le_self_add
      rw [h0] at hle
      rcases mul_eq_zero.mp (le_antisymm hle zero_le) with hc | hT0
      · exact absurd hc (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      · exact hT0
    have h1' : epistemicMu1 Tᶜ = 0 := by
      have hle : ENNReal.ofReal (1 / 2) * epistemicMu1 Tᶜ ≤ retrocausalAvgSingleMu 1 Tᶜ := by
        unfold retrocausalAvgSingleMu
        rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
        exact le_self_add
      rw [h1] at hle
      rcases mul_eq_zero.mp (le_antisymm hle zero_le) with hc | hTc0
      · exact absurd hc (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      · exact hTc0
    have hSingEp : epistemicMu0 ⟂ₘ epistemicMu1 := ⟨T, hT, h0', h1'⟩
    haveI : IsProbabilityMeasure epistemicMu0 := epistemicMu0_isProbability
    haveI : IsProbabilityMeasure epistemicMu1 := epistemicMu1_isProbability
    have hZ := measure_rnDeriv_overlap_zero_of_mutuallySingular epistemicMu0 epistemicMu1
      unitIntervalMeasure hSingEp epistemicMu0_ac_unitInterval epistemicMu1_ac_unitInterval
    rw [hov1] at hZ
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hZ
  exact ⟨hRep, hov1, hNotSing⟩

def fin2BoolEquivFin2Prod : (Fin 2 → Bool) ≃ Fin 2 × Fin 2 where
  toFun y := (if y 0 then 1 else 0, if y 1 then 1 else 0)
  invFun p i := if i = 0 then decide (p.1 = 1) else decide (p.2 = 1)
  left_inv y := funext fun i => by
    by_cases hi : i = 0
    · subst hi; cases hy0 : y 0 <;> simp [hy0]
    · have hi1 : i = 1 :=
        Fin.ext (by have hlt := i.isLt; have hne : i.val ≠ 0 := fun h => hi (Fin.ext h); omega)
      subst hi1; cases hy1 : y 1 <;> simp [hy1]
  right_inv p := by
    rcases p with ⟨a, b⟩
    have h01 : ∀ c : Fin 2, c = 0 ∨ c = 1 := fun c => by fin_cases c <;> [left; right] <;> rfl
    rcases h01 a with ha | ha <;> rcases h01 b with hb | hb <;> simp [ha, hb]

noncomputable def pbrTwoCopyProjBool (k : Fin 2 → Bool) :
    Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  let v : (Fin 2 → Bool) → ℂ :=
    fun y => pbrTwoCopyBasisKet (fin4EquivFin2Prod.symm (fin2BoolEquivFin2Prod k))
      (fin2BoolEquivFin2Prod y)
  Matrix.vecMulVec v (star v)

theorem pbrTwoCopyProjBool_complete : IsOrthoProjFamily pbrTwoCopyProjBool := by
  let e : (Fin 2 → Bool) ≃ Fin 4 := fin2BoolEquivFin2Prod.trans fin4EquivFin2Prod.symm
  refine isOrthoProjFamily_of_orthonormal_equiv (Equiv.refl (Fin 2 → Bool))
    (fun k y => pbrTwoCopyBasisKet (e k) (fin2BoolEquivFin2Prod y)) ?_
  intro j k
  have hsum : star (fun y => pbrTwoCopyBasisKet (e j) (fin2BoolEquivFin2Prod y)) ⬝ᵥ
      (fun y => pbrTwoCopyBasisKet (e k) (fin2BoolEquivFin2Prod y)) =
      star (pbrTwoCopyBasisKet (e j)) ⬝ᵥ pbrTwoCopyBasisKet (e k) := by
    simp only [dotProduct, Pi.star_apply]
    exact Equiv.sum_comp fin2BoolEquivFin2Prod
      (fun p => star (pbrTwoCopyBasisKet (e j) p) * pbrTwoCopyBasisKet (e k) p)
  rw [hsum, pbr_two_copy_basis_orthonormal (e j) (e k)]
  by_cases hjk : j = k
  · simp [hjk]
  · simp [hjk, e.injective.ne hjk]

/-- Deterministic `ψ`-ontic `MeasureOnticModel` over `ℝ` (`μ₀ = δ_0, μ₁ = δ_1`) reproducing `pbrTwoCopyProj`
on `|0⟩, |+⟩` (`n = 2`). -/
noncomputable def deterministicTwoCopyOnticModel :
    MeasureOnticModel ℝ 2 (Fin 2 → Bool) where
  μ₀ := Measure.dirac 0
  μ₁ := Measure.dirac 1
  μ₀_prob := inferInstance
  μ₁_prob := inferInstance
  ξ k ω :=
    (pbrTwoCopyProjBool k * (DensityState.pure
      (fun y : Fin 2 → Bool =>
        ∏ i : Fin 2, pbrTwoCopyInputKet (if decide (ω i = 1) then 1 else 0) (if y i then 1 else 0))
      (by
        let f : Fin 2 → Bool → ℂ := fun i b =>
          star (pbrTwoCopyInputKet (if decide (ω i = 1) then 1 else 0) (if b then 1 else 0)) *
            pbrTwoCopyInputKet (if decide (ω i = 1) then 1 else 0) (if b then 1 else 0)
        have hps := Fintype.prod_sum f
        simp only [dotProduct, Pi.star_apply, star_prod]
        calc
          ∑ y : Fin 2 → Bool,
              (∏ i : Fin 2, star (pbrTwoCopyInputKet (if decide (ω i = 1) then 1 else 0) (if y i then 1 else 0))) *
              (∏ i : Fin 2, pbrTwoCopyInputKet (if decide (ω i = 1) then 1 else 0) (if y i then 1 else 0))
              = ∑ y : Fin 2 → Bool, ∏ i : Fin 2, f i (y i) := by
            refine Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm
          _ = ∏ i : Fin 2, ∑ b : Bool, f i b := hps.symm
          _ = ∏ _i : Fin 2, (1 : ℂ) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            have hn := pbrTwoCopyInputKet_norm (if decide (ω i = 1) then 1 else 0)
            simpa [f, dotProduct, Fin.sum_univ_two, add_comm] using hn
          _ = 1 := Finset.prod_const_one)).mat).trace.re
  ξ_measurable k := by
    have hφ : Measurable (fun ω : Fin 2 → ℝ => fun i : Fin 2 =>
        if decide (ω i = 1) then (1 : Fin 2) else 0) := by
      refine measurable_pi_lambda _ fun i => ?_
      have hEq : (fun ω : Fin 2 → ℝ => if decide (ω i = 1) then (1 : Fin 2) else 0) =
          fun ω => if ω i = 1 then (1 : Fin 2) else 0 := by
        funext ω; by_cases h : ω i = 1 <;> simp [h]
      rw [hEq]
      exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
        measurable_const measurable_const
    let g : (Fin 2 → Fin 2) → ℝ := fun x =>
      (pbrTwoCopyProjBool k * (DensityState.pure
        (fun y : Fin 2 → Bool => ∏ i : Fin 2, pbrTwoCopyInputKet (x i) (if y i then 1 else 0))
        (by
          let f : Fin 2 → Bool → ℂ := fun i b =>
            star (pbrTwoCopyInputKet (x i) (if b then 1 else 0)) *
              pbrTwoCopyInputKet (x i) (if b then 1 else 0)
          have hps := Fintype.prod_sum f
          simp only [dotProduct, Pi.star_apply, star_prod]
          calc
            ∑ y : Fin 2 → Bool,
                (∏ i : Fin 2, star (pbrTwoCopyInputKet (x i) (if y i then 1 else 0))) *
                (∏ i : Fin 2, pbrTwoCopyInputKet (x i) (if y i then 1 else 0))
                = ∑ y : Fin 2 → Bool, ∏ i : Fin 2, f i (y i) := by
              refine Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm
            _ = ∏ i : Fin 2, ∑ b : Bool, f i b := hps.symm
            _ = ∏ _i : Fin 2, (1 : ℂ) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              have hn := pbrTwoCopyInputKet_norm (x i)
              simpa [f, dotProduct, Fin.sum_univ_two, add_comm] using hn
            _ = 1 := Finset.prod_const_one)).mat).trace.re
    change Measurable (g ∘ fun ω : Fin 2 → ℝ => fun i : Fin 2 =>
      if decide (ω i = 1) then (1 : Fin 2) else 0)
    exact (measurable_of_finite g).comp hφ
  ξ_nonneg k ω := by
    rw [Matrix.trace_mul_comm]
    exact (DensityState.pure _ _).psd.trace_mul_nonneg
      (isPosSemidef_of_starProjection (pbrTwoCopyProjBool_complete.1 k))
  ξ_sum_one ω := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul,
      pbrTwoCopyProjBool_complete.2.1, Matrix.one_mul]
    exact (DensityState.pure _ _).trace_re

/-- **Situational Separation of Retrocausal vs. Preparation-Independent Models
(`pbr_retrocausal_vs_independent_situational_split`):**
Both the measurement-dependent 1-bit epistemic witness and the measurement-independent `ψ`-ontic
model reproduce the exact same Born probability tables for `Z^{⊗ 2}` and `pbrTwoCopyProj` on
`|0⟩, |+⟩`, forming a `ProjectionAudit.Situational` fiber split that refutes every Born-table-only
classifier and is resolved by widening with context-preparation probes (`OperationalSituationSplit`). -/
theorem pbr_retrocausal_vs_independent_situational_split
    (bornCert : (Bool → (Fin 2 → Bool) → (Fin 2 → Fin 2) → ℝ) → Prop) :
    let coarseBorn : MeasurementDependentOnticModel ℝ 2 Bool →
        Bool → (Fin 2 → Bool) → (Fin 2 → Fin 2) → ℝ :=
      fun model M k x => ∫ ω, model.ξ M k ω ∂(model.μ x M)
    Situational coarseBorn MeasurementDependentOnticModel.IsMeasurementIndependent ∧
    ¬ ((∀ model, model.IsMeasurementIndependent → bornCert (coarseBorn model)) ∧
       (∀ model, bornCert (coarseBorn model) → model.IsMeasurementIndependent)) := by
  let leftModel : MeasurementDependentOnticModel ℝ 2 Bool :=
    retrocausalTwoStateModel 2 pbrTwoCopyProjBool pbrTwoCopyProjBool_complete
  let ξ_Z : (Fin 2 → Bool) → (Fin 2 → ℝ) → ℝ := fun k ω =>
    ∏ i : Fin 2, (if k i then (if ω i = 0 then (1 : ℝ) else 1 / 2) else (if ω i = 0 then 0 else 1 / 2))
  have hξ_Z_meas : ∀ k, Measurable (ξ_Z k) := by
    intro k
    refine Finset.measurable_prod Finset.univ fun i _ => ?_
    cases hk : k i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
        measurable_const measurable_const
    · simp only [↓reduceIte]
      exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
        measurable_const measurable_const
  have hξ_Z_nn : ∀ k ω, 0 ≤ ξ_Z k ω := fun k ω =>
    Finset.prod_nonneg fun i _ => by cases k i <;> split_ifs <;> norm_num
  have hξ_Z_sum : ∀ ω, ∑ k : Fin 2 → Bool, ξ_Z k ω = 1 := by
    intro ω
    dsimp [ξ_Z]
    rw [← Fintype.prod_sum (fun (i : Fin 2) (b : Bool) =>
      if b then (if ω i = 0 then (1 : ℝ) else 1 / 2) else (if ω i = 0 then 0 else 1 / 2))]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Fintype.sum_bool]
    by_cases h : ω i = 0
    · simp [h]
    · simp [h]; norm_num
  let rightModel : MeasurementDependentOnticModel ℝ 2 Bool :=
    MeasureOnticModel.toMeasurementDependent deterministicTwoCopyOnticModel
      ξ_Z hξ_Z_meas hξ_Z_nn hξ_Z_sum
  have h01 : ∀ b : Fin 2, b = 0 ∨ b = 1 := fun b => by fin_cases b <;> [left; right] <;> rfl
  have hRightTable : rightModel.ReproducesBornTable (twoStateContextBornTable 2 pbrTwoCopyProjBool) := by
    intro ctx k x
    cases ctx
    · simp only [rightModel, MeasureOnticModel.toMeasurementDependent, twoStateContextBornTable,
        Bool.false_eq_true, ↓reduceIte]
      let v : Fin 2 → ℝ := fun i => if x i = 0 then 0 else 1
      have hprod : deterministicTwoCopyOnticModel.prodMeasure x = Measure.dirac v := by
        unfold MeasureOnticModel.prodMeasure
        have hcomp : (fun i : Fin 2 => deterministicTwoCopyOnticModel.prepMeasure (x i)) =
            fun i => Measure.dirac (v i) := by
          funext i; rcases h01 (x i) with hxi | hxi <;>
            simp [MeasureOnticModel.prepMeasure, deterministicTwoCopyOnticModel, v, hxi]
        rw [hcomp]
        exact measure_pi_dirac_real v
      rw [hprod, integral_dirac]
      dsimp [ξ_Z]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases hk : k i <;> rcases h01 (x i) with hxi | hxi
      · simp [v, hxi, pauliZProj, pbrTwoCopyInputState, ket0State_mat_eq, projZ1, projZ0,
          Matrix.trace, Fin.sum_univ_two]
      · simp [v, hxi, pauliZProj, pbrTwoCopyInputState, plusState_mat_eq, projZ1, projXPlus,
          Matrix.trace, Fin.sum_univ_two]
      · simp [v, hxi, pauliZProj, pbrTwoCopyInputState, ket0State_mat_eq, projZ0,
          Matrix.trace, Fin.sum_univ_two]
      · simp [v, hxi, pauliZProj, pbrTwoCopyInputState, plusState_mat_eq, projZ0, projXPlus,
          Matrix.trace, Fin.sum_univ_two]
    · simp only [rightModel, MeasureOnticModel.toMeasurementDependent, twoStateContextBornTable,
        ↓reduceIte]
      let v : Fin 2 → ℝ := fun i => if x i = 0 then 0 else 1
      have hprod : deterministicTwoCopyOnticModel.prodMeasure x = Measure.dirac v := by
        unfold MeasureOnticModel.prodMeasure
        have hcomp : (fun i : Fin 2 => deterministicTwoCopyOnticModel.prepMeasure (x i)) =
            fun i => Measure.dirac (v i) := by
          funext i; rcases h01 (x i) with hxi | hxi <;>
            simp [MeasureOnticModel.prepMeasure, deterministicTwoCopyOnticModel, v, hxi]
        rw [hcomp]
        exact measure_pi_dirac_real v
      rw [hprod, integral_dirac]
      have hv : ∀ i : Fin 2, (if decide (v i = 1) then (1 : Fin 2) else 0) = x i := fun i => by
        rcases h01 (x i) with hxi | hxi <;> simp [v, hxi]
      simp only [deterministicTwoCopyOnticModel, hv]
  have hCoarseEq : (fun M k x => ∫ ω, rightModel.ξ M k ω ∂(rightModel.μ x M)) =
      (fun M k x => ∫ ω, leftModel.ξ M k ω ∂(leftModel.μ x M)) := by
    funext M k x
    rw [hRightTable M k x,
      (measurement_dependent_epistemic_reproduces_born 2 pbrTwoCopyProjBool pbrTwoCopyProjBool_complete).1 M k x]
  have hRightIndep : rightModel.IsMeasurementIndependent := fun _ _ _ => rfl
  have hLeftNotIndep : ¬ leftModel.IsMeasurementIndependent := by
    intro hInd
    have hEq := congrArg (fun m : Measure (Fin 2 → ℝ) => m (Set.univ.pi fun _ => Set.Ioc (0 : ℝ) (2 / 3)))
      (hInd (fun _ => 0) false true)
    dsimp [leftModel, retrocausalTwoStateModel] at hEq
    have hLeftVal : (Measure.pi fun _ : Fin 2 => epistemicPrep 0)
        (Set.univ.pi fun _ => Set.Ioc (0 : ℝ) (2 / 3)) = 1 := by
      haveI : IsProbabilityMeasure (epistemicPrep 0) := by
        rw [epistemicPrep_zero]; exact epistemicMu0_isProbability
      rw [Measure.pi_pi]
      refine Finset.prod_eq_one fun _ _ => ?_
      rw [epistemicPrep_zero]
      unfold epistemicMu0
      have hInt : Set.Ioc (0 : ℝ) (2 / 3) ∩ Set.Icc (0 : ℝ) (2 / 3) = Set.Ioc (0 : ℝ) (2 / 3) := by
        ext r; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
        exact ⟨fun h => h.1, fun h => ⟨h, h.1.le, h.2⟩⟩
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioc, hInt,
        Real.volume_Ioc, ← ENNReal.ofReal_mul (by norm_num),
        show (3 / 2 : ℝ) * (2 / 3 - 0) = 1 by norm_num, ENNReal.ofReal_one]
    have hRightVal : (Measure.pi fun _ : Fin 2 => Measure.dirac (0 : ℝ))
        (Set.univ.pi fun _ => Set.Ioc (0 : ℝ) (2 / 3)) = 0 := by
      rw [measure_pi_dirac_real (fun _ : Fin 2 => (0 : ℝ)),
        Measure.dirac_apply' _ (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)]
      have hnot : (fun _ : Fin 2 => (0 : ℝ)) ∉ Set.univ.pi fun _ => Set.Ioc (0 : ℝ) (2 / 3) := by
        intro hmem
        have h0 := hmem 0 (Set.mem_univ 0)
        linarith [h0.1]
      rw [Set.indicator_of_notMem hnot]
    change (Measure.pi fun _ : Fin 2 => epistemicPrep 0)
        (Set.univ.pi fun _ => Set.Ioc (0 : ℝ) (2 / 3)) =
      (Measure.pi fun _ : Fin 2 => Measure.dirac (0 : ℝ))
        (Set.univ.pi fun _ => Set.Ioc (0 : ℝ) (2 / 3)) at hEq
    rw [hLeftVal, hRightVal] at hEq
    exact one_ne_zero hEq
  have hWideNe : (rightModel.μ (fun _ => 0) false).real (Set.univ.pi fun _ => Set.Ioc (0 : ℝ) (2 / 3)) ≠
      (leftModel.μ (fun _ => 0) false).real (Set.univ.pi fun _ => Set.Ioc (0 : ℝ) (2 / 3)) := by
    have hL : (leftModel.μ (fun _ => 0) false).real (Set.univ.pi fun _ => Set.Ioc (0 : ℝ) (2 / 3)) = 1 := by
      dsimp [leftModel, retrocausalTwoStateModel]
      haveI : IsProbabilityMeasure (epistemicPrep 0) := by
        rw [epistemicPrep_zero]; exact epistemicMu0_isProbability
      rw [Measure.real, Measure.pi_pi]
      have h1 : (∏ _i : Fin 2, epistemicPrep 0 (Set.Ioc (0 : ℝ) (2 / 3))) = 1 := by
        refine Finset.prod_eq_one fun _ _ => ?_
        rw [epistemicPrep_zero]
        unfold epistemicMu0
        have hInt : Set.Ioc (0 : ℝ) (2 / 3) ∩ Set.Icc (0 : ℝ) (2 / 3) = Set.Ioc (0 : ℝ) (2 / 3) := by
          ext r; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
          exact ⟨fun h => h.1, fun h => ⟨h, h.1.le, h.2⟩⟩
        rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioc, hInt,
          Real.volume_Ioc, ← ENNReal.ofReal_mul (by norm_num),
          show (3 / 2 : ℝ) * (2 / 3 - 0) = 1 by norm_num, ENNReal.ofReal_one]
      rw [h1, ENNReal.toReal_one]
    have hR : (rightModel.μ (fun _ => 0) false).real (Set.univ.pi fun _ => Set.Ioc (0 : ℝ) (2 / 3)) = 0 := by
      dsimp [rightModel, MeasureOnticModel.toMeasurementDependent, MeasureOnticModel.prodMeasure]
      have hcomp : (fun i : Fin 2 => deterministicTwoCopyOnticModel.prepMeasure 0) =
          fun _ => Measure.dirac (0 : ℝ) := rfl
      rw [Measure.real, hcomp, measure_pi_dirac_real (fun _ : Fin 2 => (0 : ℝ)),
        Measure.dirac_apply' _ (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)]
      have hnot : (fun _ : Fin 2 => (0 : ℝ)) ∉ Set.univ.pi fun _ => Set.Ioc (0 : ℝ) (2 / 3) := by
        intro hmem; linarith [(hmem 0 (Set.mem_univ 0)).1]
      rw [Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
    rw [hL, hR]
    norm_num
  let split : OperationalSituationSplit (MeasurementDependentOnticModel ℝ 2 Bool)
      (Bool → (Fin 2 → Bool) → (Fin 2 → Fin 2) → ℝ) ℝ :=
    { coarse := fun model M k x => ∫ ω, model.ξ M k ω ∂(model.μ x M)
      wide := fun model => (model.μ (fun _ => 0) false).real (Set.univ.pi fun _ => Set.Ioc (0 : ℝ) (2 / 3))
      target := MeasurementDependentOnticModel.IsMeasurementIndependent
      left := rightModel
      right := leftModel
      coarse_eq := hCoarseEq
      target_left := hRightIndep
      not_target_right := hLeftNotIndep
      wide_ne := hWideNe }
  have hRes := operationalSplit_refutes_coarse_and_widening_separates split bornCert
  exact ⟨hRes.1, hRes.2.2.1⟩

end QuantumFrontierFoundations
