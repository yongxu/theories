import ProbabilisticLearning.Agnostic
import StatisticalLearningBounds.VCRademacher
import RealDynamics.FrobeniusResidual
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-!
# Algorithmic Uniform Stability, McDiarmid Concentration, & Regularized ERM (`StatisticalLearningBounds.UniformStability`)

Frontier F1 Pillar E + Wall E (Method §12 Item 7 closure). Establishes finite-sample
generalization bounds from algorithmic stability independently of hypothesis-class VC capacity:

1. **Uniform Replace-One Stability & Expected Generalization Gap (`uniform_stability_expected_gen_gap_le`):**
   For any `β`-uniformly stable learner `A : (Fin m → Z) → H` and i.i.d. probability measure `D`,
   coordinate-swap symmetry on `(draws D m).prod D` proves `|expectedGenGap D A ℓ| ≤ β`.
2. **McDiarmid Bounded-Difference Concentration (`mcdiarmid_bounded_diff_mgf_le`, `mcdiarmid_bounded_diff_tail_le`):**
   Inductive proof on `m` using `measurePreserving_piFinSuccAbove` + Hoeffding's lemma
   (`hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`) + `HasSubgaussianMGF.measure_ge_le`.
3. **Bousquet–Elisseeff High-Probability Stability Bound (`uniform_stability_high_prob_le`):**
   Combining the expected gap bound (`≤ β`) with bounded difference `2 * β + M / m` yields
   `(draws D m) {s | risk D (ℓ (A s)) - empRisk s (ℓ (A s)) ≥ β + ε} ≤ ENNReal.ofReal (exp (-2 * ε^2 / (m * (2 * β + M / m)^2)))`.
4. **Strongly Convex Regularized ERM (`strongly_convex_reg_erm_uniform_stability`):**
   For convex `L`-Lipschitz losses and `λ`-ridge regularization `(λ / 2) * eucSqNorm w`,
   every pair of adjacent-sample minimizers obeys `eucNorm (w_s - w_{s'}) ≤ 2 * L / (λ * m)`
   and loss stability `≤ 2 * L^2 / (λ * m)`.
5. **Wall E (`memorizing_interpolator_unstable_overfits`, `stability_vs_vc_separation`):**
   An explicit lookup memorizer achieves `empRisk = 0`, overfits at constant positive excess risk,
   and refutes `IsUniformlyStable _ _ β` for every `β < 1`, while a `0`-stable constant learner
   on infinite-VC `Set.univ : Set (ℕ → Bool)` separates algorithmic stability from finite VC
   dimension.
-/

namespace StatisticalLearningBounds.UniformStability

open MeasureTheory ProbabilityTheory ProbabilisticLearning.Agnostic PassThrough StatisticalLearningBounds.VCRademacher
open scoped BigOperators ENNReal NNReal
open Classical

/-- Any measurable space supporting a probability measure is nonempty. -/
theorem nonempty_of_isProb {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] : Nonempty Z := by
  by_contra hEmp
  have hU : (Set.univ : Set Z) = ∅ := Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hEmp)
  have h0 : D Set.univ = 0 := by rw [hU, measure_empty]
  exact one_ne_zero (measure_univ.symm.trans h0)

/-! ## 1. Replace-One Stability & Coordinate-Swap Symmetry -/

/-- Replace the `i`-th sample entry of `s : Fin m → Z` with `z'`. -/
def replaceAt {m : ℕ} {Z : Type*} (s : Fin m → Z) (i : Fin m) (z' : Z) : Fin m → Z :=
  Function.update s i z'

/-- Uniform replace-one loss stability at sensitivity `β`. -/
def IsUniformlyStable {m : ℕ} {Z H : Type*} (A : (Fin m → Z) → H) (ℓ : H → Z → ℝ)
    (β : ℝ) : Prop :=
  ∀ (s : Fin m → Z) (i : Fin m) (z' z : Z), |ℓ (A s) z - ℓ (A (replaceAt s i z')) z| ≤ β

/-- Expected generalization gap `E_S [risk D (ℓ (A S)) - empRisk S (ℓ (A S))]`. -/
noncomputable def expectedGenGap {m : ℕ} {Z H : Type*} [MeasurableSpace Z]
    (D : Measure Z) (A : (Fin m → Z) → H) (ℓ : H → Z → ℝ) : ℝ :=
  ∫ s : Fin m → Z, (risk D (ℓ (A s)) - empRisk s (ℓ (A s))) ∂(draws D m)

/-- Swap the `i`-th entry of `s` with the fresh draw `z'` on `(Fin m → Z) × Z`. -/
def swapSampleAt {m : ℕ} {Z : Type*} (i : Fin m) (p : (Fin m → Z) × Z) : (Fin m → Z) × Z :=
  (replaceAt p.1 i p.2, p.1 i)

theorem swapSampleAt_measurable {m : ℕ} {Z : Type*} [MeasurableSpace Z] (i : Fin m) :
    Measurable (swapSampleAt (Z := Z) i) := by
  refine Measurable.prodMk ?_ ((measurable_pi_apply i).comp measurable_fst)
  refine measurable_pi_iff.mpr fun j => ?_
  by_cases hj : j = i
  · subst hj
    simpa [swapSampleAt, replaceAt, Function.update] using measurable_snd
  · simpa [swapSampleAt, replaceAt, Function.update, hj] using
      (measurable_pi_apply j).comp measurable_fst

theorem measurePreserving_swapSampleAt {m : ℕ} {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] (i : Fin m) :
    MeasurePreserving (swapSampleAt (Z := Z) i) ((draws D m).prod D) ((draws D m).prod D) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m' =>
    let e : (Fin (m' + 1) → Z) ≃ᵐ Z × (Fin m' → Z) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => Z) i
    let hmp : MeasurePreserving e (draws D (m' + 1)) (D.prod (draws D m')) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m' + 1) => D) i
    let eProd : ((Fin (m' + 1) → Z) × Z) ≃ᵐ ((Z × (Fin m' → Z)) × Z) :=
      e.prodCongr (MeasurableEquiv.refl Z)
    have heProd : MeasurePreserving eProd ((draws D (m' + 1)).prod D)
        ((D.prod (draws D m')).prod D) :=
      hmp.prod (MeasurePreserving.id D)
    let u : ((Z × (Fin m' → Z)) × Z) ≃ᵐ ((Z × Z) × (Fin m' → Z)) :=
      (MeasurableEquiv.prodAssoc.trans
        ((MeasurableEquiv.refl Z).prodCongr MeasurableEquiv.prodComm)).trans
        MeasurableEquiv.prodAssoc.symm
    have hu : MeasurePreserving u ((D.prod (draws D m')).prod D)
        ((D.prod D).prod (draws D m')) :=
      (measurePreserving_prodAssoc D D (draws D m')).symm.comp
        (((MeasurePreserving.id D).prod (Measure.measurePreserving_swap (μ := draws D m') (ν := D))).comp
          (measurePreserving_prodAssoc D (draws D m') D))
    let rot : ((Z × (Fin m' → Z)) × Z) ≃ᵐ ((Z × (Fin m' → Z)) × Z) :=
      (u.trans (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl (Fin m' → Z)))).trans u.symm
    have hrot : MeasurePreserving rot ((D.prod (draws D m')).prod D)
        ((D.prod (draws D m')).prod D) :=
      (hu.symm.comp ((Measure.measurePreserving_swap (μ := D) (ν := D)).prod
        (MeasurePreserving.id (draws D m')))).comp hu
    let swapE : ((Fin (m' + 1) → Z) × Z) ≃ᵐ ((Fin (m' + 1) → Z) × Z) :=
      (eProd.trans rot).trans eProd.symm
    have hFull : MeasurePreserving swapE ((draws D (m' + 1)).prod D) ((draws D (m' + 1)).prod D) :=
      (heProd.symm.comp hrot).comp heProd
    have hEq : (swapE : (Fin (m' + 1) → Z) × Z → (Fin (m' + 1) → Z) × Z) = swapSampleAt i := by
      funext ⟨s, z'⟩
      have hSwapEq : swapE (s, z') = (Fin.insertNth i z' (fun k => s (i.succAbove k)), s i) := rfl
      rw [hSwapEq]
      dsimp only [swapSampleAt]
      apply Prod.ext
      · dsimp only
        funext j
        by_cases hj : j = i
        · subst hj
          rw [Fin.insertNth_apply_same, replaceAt, Function.update_self]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          rw [Fin.insertNth_apply_succAbove, replaceAt, Function.update_of_ne (Fin.succAbove_ne i k)]
      · rfl
    simpa [hEq] using hFull

/-- **Expected Generalization Gap of a Uniformly Stable Learner (`uniform_stability_expected_gen_gap_le`):**
Under i.i.d. draws from `D`, `|E_S [risk D (ℓ (A S)) - empRisk S (ℓ (A S))]| ≤ β`. -/
theorem uniform_stability_expected_gen_gap_le {m : ℕ} {Z H : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] (hm : 1 ≤ m)
    (A : (Fin m → Z) → H) (ℓ : H → Z → ℝ) (β M : ℝ)
    (hMeas : Measurable (fun p : (Fin m → Z) × Z => ℓ (A p.1) p.2))
    (hBound : ∀ s z, ℓ (A s) z ∈ Set.Icc 0 M)
    (hStable : IsUniformlyStable A ℓ β) :
    |expectedGenGap D A ℓ| ≤ β := by
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmNe : (m : ℝ) ≠ 0 := hmPos.ne'
  have hM0 : 0 ≤ M := by
    obtain ⟨z₀⟩ := nonempty_of_isProb D
    exact (hBound (fun _ => z₀) z₀).1.trans (hBound (fun _ => z₀) z₀).2
  have hIntProd : Integrable (fun p : (Fin m → Z) × Z => ℓ (A p.1) p.2) ((draws D m).prod D) :=
    Integrable.of_mem_Icc 0 M hMeas.aemeasurable (ae_of_all _ fun p => hBound p.1 p.2)
  have hIntRisk : Integrable (fun s => risk D (ℓ (A s))) (draws D m) := by
    simpa [risk] using hIntProd.integral_prod_left
  have hCoordMeas : ∀ i : Fin m, Measurable (fun s : Fin m → Z => ℓ (A s) (s i)) := fun i =>
    hMeas.comp (measurable_id.prodMk (measurable_pi_apply i))
  have hCoordInt : ∀ i : Fin m, Integrable (fun s : Fin m → Z => ℓ (A s) (s i)) (draws D m) :=
    fun i => Integrable.of_mem_Icc 0 M (hCoordMeas i).aemeasurable (ae_of_all _ fun s => hBound s (s i))
  have hIntEmp : Integrable (fun s => empRisk s (ℓ (A s))) (draws D m) := by
    unfold empRisk
    exact (integrable_finsetSum Finset.univ fun i _ => hCoordInt i).div_const (m : ℝ)
  have hGapEq : expectedGenGap D A ℓ =
      (∑ i : Fin m, ∫ p : (Fin m → Z) × Z, (ℓ (A p.1) p.2 - ℓ (A (replaceAt p.1 i p.2)) p.2)
        ∂((draws D m).prod D)) / m := by
    unfold expectedGenGap
    rw [integral_sub hIntRisk hIntEmp]
    have hExpRisk : ∫ s, risk D (ℓ (A s)) ∂(draws D m) =
        ∫ p : (Fin m → Z) × Z, ℓ (A p.1) p.2 ∂((draws D m).prod D) :=
      (integral_prod _ hIntProd).symm
    have hExpEmp : ∫ s, empRisk s (ℓ (A s)) ∂(draws D m) =
        (∑ i : Fin m, ∫ s, ℓ (A s) (s i) ∂(draws D m)) / m := by
      unfold empRisk
      rw [integral_div, integral_finsetSum Finset.univ fun i _ => hCoordInt i]
    have hTermSwap : ∀ i : Fin m, ∫ s, ℓ (A s) (s i) ∂(draws D m) =
        ∫ p : (Fin m → Z) × Z, ℓ (A (replaceAt p.1 i p.2)) p.2 ∂((draws D m).prod D) := by
      intro i
      have hConstProd : ∫ s, ℓ (A s) (s i) ∂(draws D m) =
          ∫ p : (Fin m → Z) × Z, ℓ (A p.1) (p.1 i) ∂((draws D m).prod D) := by
        have hInt1 : Integrable (fun p : (Fin m → Z) × Z => ℓ (A p.1) (p.1 i)) ((draws D m).prod D) :=
          (hCoordInt i).comp_fst D
        rw [integral_prod _ hInt1]
        simp [integral_const]
      rw [hConstProd]
      have hmp := measurePreserving_swapSampleAt D i
      have hMeasSwap : AEStronglyMeasurable (fun p : (Fin m → Z) × Z => ℓ (A p.1) (p.1 i))
          (Measure.map (swapSampleAt i) ((draws D m).prod D)) := by
        rw [hmp.map_eq]
        exact ((hCoordMeas i).comp measurable_fst).aestronglyMeasurable
      have hMapInt : ∫ p : (Fin m → Z) × Z, ℓ (A p.1) (p.1 i)
          ∂(Measure.map (swapSampleAt i) ((draws D m).prod D)) =
          ∫ p : (Fin m → Z) × Z, ℓ (A (replaceAt p.1 i p.2)) p.2 ∂((draws D m).prod D) := by
        rw [integral_map (swapSampleAt_measurable i).aemeasurable hMeasSwap]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        simp [swapSampleAt, replaceAt, Function.update]
      rw [hmp.map_eq] at hMapInt
      exact hMapInt
    have hIntSwapped : ∀ i : Fin m, Integrable
        (fun p : (Fin m → Z) × Z => ℓ (A (replaceAt p.1 i p.2)) p.2)
        ((draws D m).prod D) := by
      intro i
      have hMap : Measurable (fun p : (Fin m → Z) × Z => (replaceAt p.1 i p.2, p.2)) := by
        refine Measurable.prodMk ?_ measurable_snd
        refine measurable_pi_iff.mpr fun j => ?_
        by_cases hj : j = i
        · subst hj; simpa [replaceAt, Function.update] using measurable_snd
        · simpa [replaceAt, Function.update, hj] using (measurable_pi_apply j).comp measurable_fst
      exact Integrable.of_mem_Icc 0 M (hMeas.comp hMap).aemeasurable
        (ae_of_all _ fun p => hBound (replaceAt p.1 i p.2) p.2)
    rw [hExpRisk, hExpEmp]
    have hSumConst : (∑ _i : Fin m, ∫ p : (Fin m → Z) × Z, ℓ (A p.1) p.2 ∂((draws D m).prod D)) =
        (m : ℝ) * ∫ p : (Fin m → Z) × Z, ℓ (A p.1) p.2 ∂((draws D m).prod D) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hSumDiff : (∑ i : Fin m, ∫ p : (Fin m → Z) × Z,
        (ℓ (A p.1) p.2 - ℓ (A (replaceAt p.1 i p.2)) p.2) ∂((draws D m).prod D)) =
        (m : ℝ) * ∫ p : (Fin m → Z) × Z, ℓ (A p.1) p.2 ∂((draws D m).prod D) -
          ∑ i : Fin m, ∫ p : (Fin m → Z) × Z, ℓ (A (replaceAt p.1 i p.2)) p.2 ∂((draws D m).prod D) := by
      have hSub : ∀ i : Fin m, ∫ p : (Fin m → Z) × Z,
          (ℓ (A p.1) p.2 - ℓ (A (replaceAt p.1 i p.2)) p.2) ∂((draws D m).prod D) =
          ∫ p : (Fin m → Z) × Z, ℓ (A p.1) p.2 ∂((draws D m).prod D) -
            ∫ p : (Fin m → Z) × Z, ℓ (A (replaceAt p.1 i p.2)) p.2 ∂((draws D m).prod D) :=
        fun i => integral_sub hIntProd (hIntSwapped i)
      rw [Finset.sum_congr rfl fun i _ => hSub i, Finset.sum_sub_distrib, hSumConst]
    simp_rw [hTermSwap]
    rw [hSumDiff, sub_div, mul_div_cancel_left₀ _ hmNe]
  rw [hGapEq, abs_div, abs_of_pos hmPos, div_le_iff₀ hmPos]
  calc
    |∑ i : Fin m, ∫ p : (Fin m → Z) × Z,
        (ℓ (A p.1) p.2 - ℓ (A (replaceAt p.1 i p.2)) p.2) ∂((draws D m).prod D)|
      ≤ ∑ i : Fin m, |∫ p : (Fin m → Z) × Z,
          (ℓ (A p.1) p.2 - ℓ (A (replaceAt p.1 i p.2)) p.2) ∂((draws D m).prod D)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, ∫ p : (Fin m → Z) × Z,
          |ℓ (A p.1) p.2 - ℓ (A (replaceAt p.1 i p.2)) p.2| ∂((draws D m).prod D) :=
        Finset.sum_le_sum fun i _ => abs_integral_le_integral_abs
    _ ≤ ∑ _i : Fin m, ∫ _p : (Fin m → Z) × Z, β ∂((draws D m).prod D) := by
        refine Finset.sum_le_sum fun i _ => integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (integrable_const β) (ae_of_all _ fun p => hStable p.1 i p.2 p.2)
    _ = β * m := by simp [integral_const, nsmul_eq_mul, mul_comm]

/-! ## 2. Bounded Difference of the Generalization Gap & McDiarmid's Inequality -/

/-- Bounded coordinate-variation predicate for functions on `Fin m → Z`. -/
def HasBoundedDiff {m : ℕ} {Z : Type*} (f : (Fin m → Z) → ℝ) (c : ℝ) : Prop :=
  ∀ (s : Fin m → Z) (i : Fin m) (z' : Z), |f s - f (replaceAt s i z')| ≤ c

/-- Replacing one coordinate changes `risk D (ℓ (A s)) - empRisk s (ℓ (A s))` by at most
`2 * β + M / m`. -/
theorem gen_gap_bounded_diff_le {m : ℕ} {Z H : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] (hm : 1 ≤ m)
    (A : (Fin m → Z) → H) (ℓ : H → Z → ℝ) (β M : ℝ)
    (hMeas : Measurable (fun p : (Fin m → Z) × Z => ℓ (A p.1) p.2))
    (hBound : ∀ s z, ℓ (A s) z ∈ Set.Icc 0 M)
    (hStable : IsUniformlyStable A ℓ β) :
    HasBoundedDiff (fun s : Fin m → Z => risk D (ℓ (A s)) - empRisk s (ℓ (A s)))
      (2 * β + M / m) := by
  intro s i z'
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmNe : (m : ℝ) ≠ 0 := hmPos.ne'
  have hsInt : Integrable (ℓ (A s)) D :=
    Integrable.of_mem_Icc 0 M (hMeas.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (ae_of_all _ fun z => hBound s z)
  have hs'Int : Integrable (ℓ (A (replaceAt s i z'))) D :=
    Integrable.of_mem_Icc 0 M (hMeas.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (ae_of_all _ fun z => hBound (replaceAt s i z') z)
  have hRiskDiff : |risk D (ℓ (A s)) - risk D (ℓ (A (replaceAt s i z')))| ≤ β := by
    unfold risk
    rw [← integral_sub hsInt hs'Int]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const β)
      (ae_of_all _ fun z => hStable s i z' z)).trans ?_
    simp [integral_const]
  have hEmpDiff : |empRisk s (ℓ (A s)) - empRisk (replaceAt s i z') (ℓ (A (replaceAt s i z')))| ≤
      β + M / m := by
    unfold empRisk
    rw [← sub_div, abs_div, abs_of_pos hmPos, div_le_iff₀ hmPos, ← Finset.sum_sub_distrib]
    have hSplit : (∑ j : Fin m, (ℓ (A s) (s j) - ℓ (A (replaceAt s i z')) (replaceAt s i z' j))) =
        (ℓ (A s) (s i) - ℓ (A (replaceAt s i z')) z') +
          ∑ j ∈ Finset.univ.erase i, (ℓ (A s) (s j) - ℓ (A (replaceAt s i z')) (s j)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · simp [replaceAt, Function.update]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [replaceAt, Function.update, hne]
    rw [hSplit]
    have hiBound : |ℓ (A s) (s i) - ℓ (A (replaceAt s i z')) z'| ≤ M := by
      have h1 := hBound s (s i)
      have h2 := hBound (replaceAt s i z') z'
      exact abs_sub_le_iff.mpr ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
    have hRestBound : |∑ j ∈ Finset.univ.erase i, (ℓ (A s) (s j) - ℓ (A (replaceAt s i z')) (s j))| ≤
        ((m : ℝ) - 1) * β := by
      calc
        |∑ j ∈ Finset.univ.erase i, (ℓ (A s) (s j) - ℓ (A (replaceAt s i z')) (s j))|
          ≤ ∑ j ∈ Finset.univ.erase i, |ℓ (A s) (s j) - ℓ (A (replaceAt s i z')) (s j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.univ.erase i, β :=
            Finset.sum_le_sum fun j _ => hStable s i z' (s j)
        _ = ((Finset.univ.erase i).card : ℝ) * β := by simp [nsmul_eq_mul]
        _ = ((m : ℝ) - 1) * β := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            have h1m : 1 ≤ m := hm
            rw [Nat.cast_sub h1m, Nat.cast_one]
    have hBetaNonneg : 0 ≤ β := (abs_nonneg _).trans (hStable s i z' (s i))
    calc
      |(ℓ (A s) (s i) - ℓ (A (replaceAt s i z')) z') +
          ∑ j ∈ Finset.univ.erase i, (ℓ (A s) (s j) - ℓ (A (replaceAt s i z')) (s j))|
        ≤ |ℓ (A s) (s i) - ℓ (A (replaceAt s i z')) z'| +
            |∑ j ∈ Finset.univ.erase i, (ℓ (A s) (s j) - ℓ (A (replaceAt s i z')) (s j))| :=
          abs_add_le _ _
      _ ≤ M + ((m : ℝ) - 1) * β := add_le_add hiBound hRestBound
      _ ≤ M + m * β := by linarith
      _ = (β + M / m) * m := by field_simp [hmNe]; ring
  calc
    |(risk D (ℓ (A s)) - empRisk s (ℓ (A s))) -
        (risk D (ℓ (A (replaceAt s i z'))) - empRisk (replaceAt s i z') (ℓ (A (replaceAt s i z'))))|
      = |(risk D (ℓ (A s)) - risk D (ℓ (A (replaceAt s i z')))) -
          (empRisk s (ℓ (A s)) - empRisk (replaceAt s i z') (ℓ (A (replaceAt s i z'))))| := by ring_nf
    _ ≤ |risk D (ℓ (A s)) - risk D (ℓ (A (replaceAt s i z')))| +
          |empRisk s (ℓ (A s)) - empRisk (replaceAt s i z') (ℓ (A (replaceAt s i z')))| :=
        abs_sub _ _
    _ ≤ β + (β + M / m) := add_le_add hRiskDiff hEmpDiff
    _ = 2 * β + M / m := by ring

/-- **McDiarmid Exponential Moment Bound (`mcdiarmid_bounded_diff_mgf_le`):**
For any measurable bounded function `f : (Fin m → Z) → ℝ` with `HasBoundedDiff f c`,
`f - E[f]` is sub-Gaussian with variance parameter `m * (‖c‖₊ / 2)^2`. -/
theorem mcdiarmid_bounded_diff_mgf_le {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] :
    ∀ (m : ℕ) (f : (Fin m → Z) → ℝ) (c : ℝ),
      0 ≤ c → Measurable f → (∃ B : ℝ, ∀ s, |f s| ≤ B) → HasBoundedDiff f c →
      HasSubgaussianMGF (fun s => f s - ∫ u, f u ∂(draws D m))
        (m * (‖c‖₊ / 2) ^ 2) (draws D m)
  | 0, f, c, _, hf, _, _ => by
    have hZero : (fun s : Fin 0 → Z => f s - ∫ u, f u ∂(draws D 0)) = 0 := by
      funext s
      have hEq : (fun u : Fin 0 → Z => f u) = fun _ => f s := by
        funext u
        congr 1
        exact Subsingleton.elim u s
      rw [hEq, integral_const]
      simp
    have hZ : HasSubgaussianMGF (0 : (Fin 0 → Z) → ℝ) 0 (draws D 0) := HasSubgaussianMGF.zero
    rw [hZero, Nat.cast_zero, zero_mul]
    exact hZ
  | m + 1, f, c, hc0, hf, ⟨B, hB⟩, hDiff => by
    -- Peel coordinate `0` via `MeasurableEquiv.piFinSuccAbove _ 0` (`s ↦ (s 0, Fin.tail s)`).
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Z) 0
    have hmp : MeasurePreserving e (draws D (m + 1)) (D.prod (draws D m)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => D) 0
    let fPair : Z × (Fin m → Z) → ℝ := fun p => f (e.symm p)
    have hfPairMeas : Measurable fPair := hf.comp e.symm.measurable
    have hfPairBound : ∀ p, |fPair p| ≤ B := fun p => hB (e.symm p)
    have hfPairInt : Integrable fPair (D.prod (draws D m)) :=
      Integrable.of_mem_Icc (-B) B hfPairMeas.aemeasurable
        (ae_of_all _ fun p => abs_le.mp (hfPairBound p))
    let gOuter : (Fin m → Z) → ℝ := fun tail => ∫ z, fPair (z, tail) ∂D
    have hgOuterMeas : Measurable gOuter :=
      (MeasureTheory.StronglyMeasurable.integral_prod_left' hfPairMeas.stronglyMeasurable).measurable
    have hgOuterBound : ∀ tail, |gOuter tail| ≤ B := fun tail => by
      refine abs_integral_le_integral_abs.trans ?_
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const B)
        (ae_of_all _ fun z => hfPairBound (z, tail))).trans ?_
      simp [integral_const]
    have hgOuterDiff : HasBoundedDiff gOuter c := by
      intro tail j z'
      have h1 : Integrable (fun z => fPair (z, tail)) D :=
        Integrable.of_mem_Icc (-B) B
          (hfPairMeas.comp (measurable_id.prodMk measurable_const)).aemeasurable
          (ae_of_all _ fun z => abs_le.mp (hfPairBound (z, tail)))
      have h2 : Integrable (fun z => fPair (z, replaceAt tail j z')) D :=
        Integrable.of_mem_Icc (-B) B
          (hfPairMeas.comp (measurable_id.prodMk measurable_const)).aemeasurable
          (ae_of_all _ fun z => abs_le.mp (hfPairBound (z, replaceAt tail j z')))
      change |∫ z, fPair (z, tail) ∂D - ∫ z, fPair (z, replaceAt tail j z') ∂D| ≤ c
      rw [← integral_sub h1 h2]
      refine abs_integral_le_integral_abs.trans ?_
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const c)
        (ae_of_all _ fun z => ?_)).trans (by simp [integral_const])
      have hRep : e.symm (z, replaceAt tail j z') = replaceAt (e.symm (z, tail)) j.succ z' := by
        have hLHS : e.symm (z, replaceAt tail j z') = Fin.insertNth (0 : Fin (m + 1)) z (replaceAt tail j z') := rfl
        have hRHS : e.symm (z, tail) = Fin.insertNth (0 : Fin (m + 1)) z tail := rfl
        rw [hLHS, hRHS]
        funext k
        refine Fin.cases ?_ (fun r => ?_) k
        · simp [replaceAt, Function.update, (Fin.succ_ne_zero j).symm]
        · have h1' := Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) => Z) 0 z
            (replaceAt tail j z') r
          have h2' := Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) => Z) 0 z tail r
          rw [Fin.succAbove_zero] at h1' h2'
          by_cases hr : r = j
          · subst hr
            rw [h1']
            unfold replaceAt
            rw [Function.update_self, Function.update_self]
          · rw [h1']
            unfold replaceAt
            rw [Function.update_of_ne (Fin.succ_inj.ne.mpr hr), h2', Function.update_of_ne hr]
      simpa [fPair, hRep] using hDiff (e.symm (z, tail)) j.succ z'
    have hIH := mcdiarmid_bounded_diff_mgf_le D m gOuter c hc0 hgOuterMeas ⟨B, hgOuterBound⟩ hgOuterDiff
    have hMeanEq : ∫ u, f u ∂(draws D (m + 1)) = ∫ tail, gOuter tail ∂(draws D m) := by
      have h1 : ∫ u, f u ∂(draws D (m + 1)) = ∫ p, fPair p ∂(D.prod (draws D m)) := by
        simpa [fPair] using (hmp.symm.integral_comp' f).symm
      rw [h1, integral_prod_symm _ hfPairInt]
    have hCondSub : ∀ tail : Fin m → Z,
        HasSubgaussianMGF (fun z => fPair (z, tail) - gOuter tail) ((‖c‖₊ / 2) ^ 2) D := by
      intro tail
      let lo : ℝ := ⨅ z : Z, fPair (z, tail)
      let hi : ℝ := ⨆ z : Z, fPair (z, tail)
      have hBddBelow : BddBelow (Set.range fun z : Z => fPair (z, tail)) :=
        ⟨-B, by rintro _ ⟨z, rfl⟩; exact (abs_le.mp (hfPairBound (z, tail))).1⟩
      have hBddAbove : BddAbove (Set.range fun z : Z => fPair (z, tail)) :=
        ⟨B, by rintro _ ⟨z, rfl⟩; exact (abs_le.mp (hfPairBound (z, tail))).2⟩
      have hIcc : ∀ z : Z, fPair (z, tail) - gOuter tail ∈ Set.Icc (lo - gOuter tail) (hi - gOuter tail) :=
        fun z => ⟨sub_le_sub_right (ciInf_le hBddBelow z) _, sub_le_sub_right (le_ciSup hBddAbove z) _⟩
      have hIntZero : ∫ z, (fPair (z, tail) - gOuter tail) ∂D = 0 := by
        have h1 : Integrable (fun z => fPair (z, tail)) D :=
          Integrable.of_mem_Icc (-B) B
            (hfPairMeas.comp (measurable_id.prodMk measurable_const)).aemeasurable
            (ae_of_all _ fun z => abs_le.mp (hfPairBound (z, tail)))
        rw [integral_sub h1 (integrable_const _)]
        simp [gOuter, integral_const]
      have hSub0 := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        ((hfPairMeas.comp (measurable_id.prodMk measurable_const)).sub_const _).aemeasurable
        (ae_of_all _ hIcc) hIntZero
      have hSpan : hi - lo ≤ c := by
        have hNonempty : Nonempty Z := nonempty_of_isProb D
        rw [sub_le_iff_le_add]
        refine ciSup_le fun z₁ => ?_
        rw [← sub_le_iff_le_add']
        refine le_ciInf fun z₂ => ?_
        have hRep0 : e.symm (z₁, tail) = replaceAt (e.symm (z₂, tail)) 0 z₁ := by
          have hLHS : e.symm (z₁, tail) = Fin.insertNth (0 : Fin (m + 1)) z₁ tail := rfl
          have hRHS : e.symm (z₂, tail) = Fin.insertNth (0 : Fin (m + 1)) z₂ tail := rfl
          rw [hLHS, hRHS]
          funext k
          refine Fin.cases ?_ (fun r => ?_) k
          · simp [replaceAt, Function.update]
          · have h1' := Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) => Z) 0 z₁ tail r
            have h2' := Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) => Z) 0 z₂ tail r
            rw [Fin.succAbove_zero] at h1' h2'
            rw [h1', replaceAt, Function.update_of_ne (Fin.succ_ne_zero r), h2']
        have hStep : -c ≤ fPair (z₂, tail) - fPair (z₁, tail) := by
          simpa [fPair, hRep0] using (abs_le.mp (hDiff (e.symm (z₂, tail)) 0 z₁)).1
        change fPair (z₁, tail) - c ≤ fPair (z₂, tail)
        linarith
      have hWidth : (‖(hi - gOuter tail) - (lo - gOuter tail)‖₊ / 2) ^ 2 ≤ (‖c‖₊ / 2) ^ 2 := by
        have hEq : (hi - gOuter tail) - (lo - gOuter tail) = hi - lo := by ring
        rw [hEq]
        have hLoHi : 0 ≤ hi - lo := by
          obtain ⟨z₀⟩ := nonempty_of_isProb D
          linarith [ciInf_le hBddBelow z₀, le_ciSup hBddAbove z₀]
        have hNN : ‖hi - lo‖₊ ≤ ‖c‖₊ := by
          rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm, Real.norm_of_nonneg hLoHi,
            Real.norm_of_nonneg hc0]
          exact hSpan
        gcongr
      exact ⟨hSub0.integrable_exp_mul, fun t => (hSub0.mgf_le t).trans <|
        Real.exp_le_exp.mpr <| by
          have hCoe : (((‖(hi - gOuter tail) - (lo - gOuter tail)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) ≤
              (((‖c‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) := by exact_mod_cast hWidth
          nlinarith [sq_nonneg t]⟩
    have hCenterMeas : Measurable (fun s => f s - ∫ u, f u ∂(draws D (m + 1))) := hf.sub_const _
    refine ⟨fun t => ?_, fun t => ?_⟩
    · refine Integrable.of_mem_Icc (Real.exp (-|t| * (2 * B))) (Real.exp (|t| * (2 * B)))
        (Real.continuous_exp.measurable.comp (measurable_const.mul hCenterMeas)).aemeasurable
        (ae_of_all _ fun s => ?_)
      have hMeanBound : |∫ u, f u ∂(draws D (m + 1))| ≤ B := by
        refine abs_integral_le_integral_abs.trans ?_
        refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const B)
          (ae_of_all _ hB)).trans (by simp [integral_const])
      have hAbsDiff : |f s - ∫ u, f u ∂(draws D (m + 1))| ≤ 2 * B := by
        calc
          |f s - ∫ u, f u ∂(draws D (m + 1))| ≤ |f s| + |∫ u, f u ∂(draws D (m + 1))| := abs_sub _ _
          _ ≤ B + B := add_le_add (hB s) hMeanBound
          _ = 2 * B := by ring
      have hMul : |t * (f s - ∫ u, f u ∂(draws D (m + 1)))| ≤ |t| * (2 * B) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hAbsDiff (abs_nonneg t)
      exact ⟨Real.exp_le_exp.mpr (by linarith [(abs_le.mp hMul).1]),
        Real.exp_le_exp.mpr (abs_le.mp hMul).2⟩
    · rw [mgf]
      have hPush : ∫ s, Real.exp (t * (f s - ∫ u, f u ∂(draws D (m + 1)))) ∂(draws D (m + 1)) =
          ∫ p : Z × (Fin m → Z), Real.exp (t * (fPair p - ∫ tail, gOuter tail ∂(draws D m)))
            ∂(D.prod (draws D m)) := by
        simpa [fPair, hMeanEq] using
          (hmp.symm.integral_comp' fun s => Real.exp (t * (f s - ∫ u, f u ∂(draws D (m + 1))))).symm
      rw [hPush]
      have hIntPairExp : Integrable (fun p : Z × (Fin m → Z) =>
          Real.exp (t * (fPair p - ∫ tail, gOuter tail ∂(draws D m)))) (D.prod (draws D m)) := by
        have hMeanBound : |∫ tail, gOuter tail ∂(draws D m)| ≤ B := by
          refine abs_integral_le_integral_abs.trans ?_
          refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const B)
            (ae_of_all _ hgOuterBound)).trans (by simp [integral_const])
        refine Integrable.of_mem_Icc (Real.exp (-|t| * (2 * B))) (Real.exp (|t| * (2 * B)))
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul (hfPairMeas.sub_const _))).aemeasurable
          (ae_of_all _ fun p => ?_)
        have hAbsDiff : |fPair p - ∫ tail, gOuter tail ∂(draws D m)| ≤ 2 * B :=
          (abs_sub _ _).trans (by linarith [hfPairBound p, hMeanBound])
        have hMul : |t * (fPair p - ∫ tail, gOuter tail ∂(draws D m))| ≤ |t| * (2 * B) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hAbsDiff (abs_nonneg t)
        exact ⟨Real.exp_le_exp.mpr (by linarith [(abs_le.mp hMul).1]),
          Real.exp_le_exp.mpr (abs_le.mp hMul).2⟩
      rw [integral_prod_symm _ hIntPairExp]
      have hInnerStep : ∀ tail : Fin m → Z,
          (∫ z, Real.exp (t * (fPair (z, tail) - ∫ u, gOuter u ∂(draws D m))) ∂D) ≤
            Real.exp (((‖c‖₊ / 2) ^ 2 : ℝ) * t ^ 2 / 2) *
              Real.exp (t * (gOuter tail - ∫ u, gOuter u ∂(draws D m))) := by
        intro tail
        have hFac : (fun z => Real.exp (t * (fPair (z, tail) - ∫ u, gOuter u ∂(draws D m)))) =
            fun z => Real.exp (t * (fPair (z, tail) - gOuter tail)) *
              Real.exp (t * (gOuter tail - ∫ u, gOuter u ∂(draws D m))) := by
          funext z
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hFac, integral_mul_const]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        simpa [mgf, mul_comm] using (hCondSub tail).mgf_le t
      have hOuterInt : Integrable
          (fun tail => Real.exp (((‖c‖₊ / 2) ^ 2 : ℝ) * t ^ 2 / 2) *
            Real.exp (t * (gOuter tail - ∫ u, gOuter u ∂(draws D m)))) (draws D m) :=
        (hIH.integrable_exp_mul t).const_mul _
      calc
        ∫ tail, (∫ z, Real.exp (t * (fPair (z, tail) - ∫ u, gOuter u ∂(draws D m))) ∂D)
            ∂(draws D m)
          ≤ ∫ tail, Real.exp (((‖c‖₊ / 2) ^ 2 : ℝ) * t ^ 2 / 2) *
              Real.exp (t * (gOuter tail - ∫ u, gOuter u ∂(draws D m))) ∂(draws D m) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ => (Real.exp_pos _).le)
              hOuterInt (ae_of_all _ hInnerStep)
        _ = Real.exp (((‖c‖₊ / 2) ^ 2 : ℝ) * t ^ 2 / 2) *
              mgf (fun tail => gOuter tail - ∫ u, gOuter u ∂(draws D m)) (draws D m) t := by
            rw [integral_const_mul, mgf]
        _ ≤ Real.exp (((‖c‖₊ / 2) ^ 2 : ℝ) * t ^ 2 / 2) *
              Real.exp (((m * (‖c‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (hIH.mgf_le t) (Real.exp_pos _).le
        _ = Real.exp (((((m + 1 : ℕ) * (‖c‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) * t ^ 2 / 2) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring

/-- **McDiarmid Upper-Tail Inequality (`mcdiarmid_bounded_diff_tail_le`).** -/
theorem mcdiarmid_bounded_diff_tail_le {m : ℕ} {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] (hm : 1 ≤ m)
    (f : (Fin m → Z) → ℝ) (c ε : ℝ)
    (hc : 0 < c) (hε : 0 ≤ ε)
    (hf : Measurable f) (hb : ∃ B : ℝ, ∀ s, |f s| ≤ B) (hDiff : HasBoundedDiff f c) :
    (draws D m) {s | ε ≤ f s - ∫ u, f u ∂(draws D m)} ≤
      ENNReal.ofReal (Real.exp (-2 * ε ^ 2 / ((m : ℝ) * c ^ 2))) := by
  have hSub := mcdiarmid_bounded_diff_mgf_le D m f c hc.le hf hb hDiff
  have hReal := hSub.measure_ge_le hε
  have hNeTop : (draws D m) {s | ε ≤ f s - ∫ u, f u ∂(draws D m)} ≠ ⊤ := measure_ne_top _ _
  have hLe : (draws D m) {s | ε ≤ f s - ∫ u, f u ∂(draws D m)} ≤
      ENNReal.ofReal (Real.exp (-ε ^ 2 / (2 * ((m * (‖c‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)))) := by
    rw [← ENNReal.ofReal_toReal hNeTop, ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal hReal
  refine hLe.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have hEq : (2 * ((m * (‖c‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) = (m : ℝ) * c ^ 2 / 2 := by
    push_cast
    rw [Real.norm_of_nonneg hc.le]
    ring
  have hmNe : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hEq]
  have hDiv : -ε ^ 2 / ((m : ℝ) * c ^ 2 / 2) = -2 * ε ^ 2 / ((m : ℝ) * c ^ 2) := by
    field_simp [hmNe, hc.ne']
  exact hDiv.le

/-! ## 3. Bousquet–Elisseeff High-Probability Generalization Bound -/

/-- **Bousquet–Elisseeff High-Probability Uniform Stability Bound (`uniform_stability_high_prob_le`):**
For any `β`-uniformly stable learner with `[0, M]`-bounded loss, `risk D (ℓ (A s)) - empRisk s (ℓ (A s))`
stays below `β + ε` except with probability at most `exp (-2 * ε^2 / (m * (2 * β + M / m)^2))`. -/
theorem uniform_stability_high_prob_le {m : ℕ} {Z H : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] (hm : 1 ≤ m)
    (A : (Fin m → Z) → H) (ℓ : H → Z → ℝ) (β M ε : ℝ)
    (hMeas : Measurable (fun p : (Fin m → Z) × Z => ℓ (A p.1) p.2))
    (hBound : ∀ s z, ℓ (A s) z ∈ Set.Icc 0 M)
    (hStable : IsUniformlyStable A ℓ β) (hMpos : 0 < 2 * β + M / m) (hε : 0 < ε) :
    (draws D m) {s | β + ε ≤ risk D (ℓ (A s)) - empRisk s (ℓ (A s))} ≤
      ENNReal.ofReal (Real.exp (-2 * ε ^ 2 / ((m : ℝ) * (2 * β + M / m) ^ 2))) := by
  let Φ : (Fin m → Z) → ℝ := fun s => risk D (ℓ (A s)) - empRisk s (ℓ (A s))
  have hExp : |expectedGenGap D A ℓ| ≤ β :=
    uniform_stability_expected_gen_gap_le D hm A ℓ β M hMeas hBound hStable
  have hPhiMeas : Measurable Φ := by
    have h1 : Measurable (fun s => risk D (ℓ (A s))) :=
      (MeasureTheory.StronglyMeasurable.integral_prod_right' hMeas.stronglyMeasurable).measurable
    have h2 : Measurable (fun s => empRisk s (ℓ (A s))) := by
      unfold empRisk
      refine (Finset.measurable_sum Finset.univ fun i _ => ?_).div_const _
      exact hMeas.comp (measurable_id.prodMk (measurable_pi_apply i))
    exact h1.sub h2
  have hPhiBound : ∃ B : ℝ, ∀ s, |Φ s| ≤ B := by
    refine ⟨M, fun s => ?_⟩
    have hRiskIcc : risk D (ℓ (A s)) ∈ Set.Icc 0 M := by
      have hsInt : Integrable (ℓ (A s)) D :=
        Integrable.of_mem_Icc 0 M (hMeas.comp (measurable_const.prodMk measurable_id)).aemeasurable
          (ae_of_all _ fun z => hBound s z)
      refine ⟨integral_nonneg fun z => (hBound s z).1, ?_⟩
      exact (integral_mono_of_nonneg (ae_of_all _ fun z => (hBound s z).1) (integrable_const M)
        (ae_of_all _ fun z => (hBound s z).2)).trans (by simp [integral_const])
    have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hEmpIcc : empRisk s (ℓ (A s)) ∈ Set.Icc 0 M := by
      unfold empRisk
      refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hBound s (s i)).1) hmPos.le, ?_⟩
      rw [div_le_iff₀ hmPos]
      calc
        ∑ i : Fin m, ℓ (A s) (s i) ≤ ∑ _i : Fin m, M := Finset.sum_le_sum fun i _ => (hBound s (s i)).2
        _ = M * m := by simp [nsmul_eq_mul, mul_comm]
    exact abs_sub_le_iff.mpr ⟨by linarith [hRiskIcc.2, hEmpIcc.1], by linarith [hRiskIcc.1, hEmpIcc.2]⟩
  have hDiff := gen_gap_bounded_diff_le D hm A ℓ β M hMeas hBound hStable
  have hSubset : {s | β + ε ≤ Φ s} ⊆ {s | ε ≤ Φ s - ∫ u, Φ u ∂(draws D m)} := by
    intro s hs
    have hMeanLe : ∫ u, Φ u ∂(draws D m) ≤ β := (abs_le.mp hExp).2
    change β + ε ≤ Φ s at hs
    change ε ≤ Φ s - ∫ u, Φ u ∂(draws D m)
    linarith
  exact (measure_mono hSubset).trans
    (mcdiarmid_bounded_diff_tail_le D hm Φ (2 * β + M / m) ε hMpos hε.le hPhiMeas hPhiBound hDiff)

/-! ## 4. Strongly Convex Regularized ERM (`λ`-Ridge Stability) -/

/-- `λ`-ridge regularized empirical objective over `Fin d → ℝ`. -/
noncomputable def regEmpObj {m d : ℕ} {Z : Type*} (s : Fin m → Z) (ℓ : (Fin d → ℝ) → Z → ℝ)
    (lam : ℝ) (w : Fin d → ℝ) : ℝ :=
  empRisk s (fun z => ℓ w z) + (lam / 2) * eucSqNorm w

theorem eucSqNorm_convex_combo {d : ℕ} (t : ℝ) (w₁ w₂ : Fin d → ℝ) :
    eucSqNorm ((1 - t) • w₁ + t • w₂) =
      (1 - t) * eucSqNorm w₁ + t * eucSqNorm w₂ - t * (1 - t) * eucSqNorm (w₁ - w₂) := by
  rw [eucSqNorm_add, eucSqNorm_smul, eucSqNorm_smul, eucDot_smul_left, eucDot_smul_right,
    eucSqNorm_sub]
  ring

/-- **Strong Convexity Gives `O(L² / (λ m))` Uniform Stability (`strongly_convex_reg_erm_uniform_stability`):**
For any convex `L`-Lipschitz loss `ℓ` and `lam > 0`, any minimizers `w_s, w_{s'}` of `regEmpObj` on
adjacent samples `s, s' = replaceAt s i z'` satisfy `eucNorm (w_s - w_{s'}) ≤ 2 * L / (lam * m)`
and pointwise loss difference `≤ 2 * L ^ 2 / (lam * m)`. -/
theorem strongly_convex_reg_erm_uniform_stability {m d : ℕ} {Z : Type*} (hm : 1 ≤ m)
    (s : Fin m → Z) (i : Fin m) (z' : Z) (ℓ : (Fin d → ℝ) → Z → ℝ)
    (lam L : ℝ) (hLam : 0 < lam) (hL : 0 ≤ L)
    (hConv : ∀ z : Z, ConvexOn ℝ Set.univ (fun w => ℓ w z))
    (hLip : ∀ (w₁ w₂ : Fin d → ℝ) (z : Z), |ℓ w₁ z - ℓ w₂ z| ≤ L * eucNorm (w₁ - w₂))
    {w₁ w₂ : Fin d → ℝ}
    (hMin₁ : ∀ w : Fin d → ℝ, regEmpObj s ℓ lam w₁ ≤ regEmpObj s ℓ lam w)
    (hMin₂ : ∀ w : Fin d → ℝ, regEmpObj (replaceAt s i z') ℓ lam w₂ ≤
      regEmpObj (replaceAt s i z') ℓ lam w) :
    eucNorm (w₁ - w₂) ≤ 2 * L / (lam * m) ∧
      ∀ z : Z, |ℓ w₁ z - ℓ w₂ z| ≤ 2 * L ^ 2 / (lam * m) := by
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmNe : (m : ℝ) ≠ 0 := hmPos.ne'
  have hParamBound : ∀ t : ℝ, 0 < t → t < 1 →
      (1 - t) * lam * eucSqNorm (w₁ - w₂) ≤ 2 * L / m * eucNorm (w₁ - w₂) := by
    intro t ht0 ht1
    let u₁ : Fin d → ℝ := (1 - t) • w₁ + t • w₂
    let u₂ : Fin d → ℝ := (1 - t) • w₂ + t • w₁
    have ht1nn : 0 ≤ 1 - t := by linarith
    have htSum : (1 - t) + t = 1 := by ring
    have hConvEmp₁ : empRisk s (fun z => ℓ u₁ z) ≤
        (1 - t) * empRisk s (fun z => ℓ w₁ z) + t * empRisk s (fun z => ℓ w₂ z) := by
      unfold empRisk
      have hSumLe : ∑ j : Fin m, ℓ u₁ (s j) ≤
          ∑ j : Fin m, ((1 - t) * ℓ w₁ (s j) + t * ℓ w₂ (s j)) :=
        Finset.sum_le_sum fun j _ =>
          (hConv (s j)).2 (Set.mem_univ w₁) (Set.mem_univ w₂) ht1nn ht0.le htSum
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hSumLe
      have hDiv := div_le_div_of_nonneg_right hSumLe hmPos.le
      linarith [show ((1 - t) * ∑ j, ℓ w₁ (s j) + t * ∑ j, ℓ w₂ (s j)) / m =
        (1 - t) * ((∑ j, ℓ w₁ (s j)) / m) + t * ((∑ j, ℓ w₂ (s j)) / m) by ring]
    have hConvEmp₂ : empRisk (replaceAt s i z') (fun z => ℓ u₂ z) ≤
        (1 - t) * empRisk (replaceAt s i z') (fun z => ℓ w₂ z) +
          t * empRisk (replaceAt s i z') (fun z => ℓ w₁ z) := by
      unfold empRisk
      have hSumLe : ∑ j : Fin m, ℓ u₂ (replaceAt s i z' j) ≤
          ∑ j : Fin m, ((1 - t) * ℓ w₂ (replaceAt s i z' j) +
            t * ℓ w₁ (replaceAt s i z' j)) :=
        Finset.sum_le_sum fun j _ =>
          (hConv (replaceAt s i z' j)).2 (Set.mem_univ w₂) (Set.mem_univ w₁) ht1nn ht0.le htSum
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hSumLe
      have hDiv := div_le_div_of_nonneg_right hSumLe hmPos.le
      linarith [show ((1 - t) * ∑ j, ℓ w₂ (replaceAt s i z' j) +
          t * ∑ j, ℓ w₁ (replaceAt s i z' j)) / m =
        (1 - t) * ((∑ j, ℓ w₂ (replaceAt s i z' j)) / m) +
          t * ((∑ j, ℓ w₁ (replaceAt s i z' j)) / m) by ring]
    have hO₁ := hMin₁ u₁
    have hO₂ := hMin₂ u₂
    unfold regEmpObj at hO₁ hO₂
    have hSq₁ := eucSqNorm_convex_combo t w₁ w₂
    have hSq₂ := eucSqNorm_convex_combo t w₂ w₁
    rw [eucSqNorm_sub] at hSq₁ hSq₂
    have hSymmSq : eucSqNorm (w₂ - w₁) = eucSqNorm (w₁ - w₂) := by
      have : w₂ - w₁ = -(w₁ - w₂) := by ring
      rw [this, eucSqNorm_neg]
    have hSq₁' : eucSqNorm u₁ = (1 - t) * eucSqNorm w₁ + t * eucSqNorm w₂ -
        t * (1 - t) * eucSqNorm (w₁ - w₂) := by
      simpa [u₁, eucSqNorm_sub] using eucSqNorm_convex_combo t w₁ w₂
    have hSq₂' : eucSqNorm u₂ = (1 - t) * eucSqNorm w₂ + t * eucSqNorm w₁ -
        t * (1 - t) * eucSqNorm (w₁ - w₂) := by
      simpa [u₂, eucSqNorm_sub, hSymmSq] using eucSqNorm_convex_combo t w₂ w₁
    have hSumObj : t * (1 - t) * lam * eucSqNorm (w₁ - w₂) ≤
        t * ((empRisk s (fun z => ℓ w₂ z) - empRisk s (fun z => ℓ w₁ z)) +
          (empRisk (replaceAt s i z') (fun z => ℓ w₁ z) -
            empRisk (replaceAt s i z') (fun z => ℓ w₂ z))) := by
      nlinarith
    have hCancel : (empRisk s (fun z => ℓ w₂ z) - empRisk s (fun z => ℓ w₁ z)) +
        (empRisk (replaceAt s i z') (fun z => ℓ w₁ z) -
          empRisk (replaceAt s i z') (fun z => ℓ w₂ z)) =
        ((ℓ w₂ (s i) - ℓ w₁ (s i)) + (ℓ w₁ z' - ℓ w₂ z')) / m := by
      unfold empRisk
      have hTerm : ∑ j : Fin m, (ℓ w₂ (s j) - ℓ w₁ (s j) +
          (ℓ w₁ (replaceAt s i z' j) - ℓ w₂ (replaceAt s i z' j))) =
          (ℓ w₂ (s i) - ℓ w₁ (s i)) + (ℓ w₁ z' - ℓ w₂ z') := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hZero : ∑ j ∈ Finset.univ.erase i, (ℓ w₂ (s j) - ℓ w₁ (s j) +
            (ℓ w₁ (replaceAt s i z' j) - ℓ w₂ (replaceAt s i z' j))) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [replaceAt, Function.update, hne]
        rw [hZero, add_zero]
        simp [replaceAt, Function.update]
      calc
        ((∑ j, ℓ w₂ (s j)) / m - (∑ j, ℓ w₁ (s j)) / m) +
            ((∑ j, ℓ w₁ (replaceAt s i z' j)) / m - (∑ j, ℓ w₂ (replaceAt s i z' j)) / m)
          = (∑ j, (ℓ w₂ (s j) - ℓ w₁ (s j) +
              (ℓ w₁ (replaceAt s i z' j) - ℓ w₂ (replaceAt s i z' j)))) / m := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            ring
        _ = ((ℓ w₂ (s i) - ℓ w₁ (s i)) + (ℓ w₁ z' - ℓ w₂ z')) / m := by rw [hTerm]
    have hLip₁ : ℓ w₂ (s i) - ℓ w₁ (s i) ≤ L * eucNorm (w₁ - w₂) := by
      have := (abs_le.mp (hLip w₂ w₁ (s i))).2
      rwa [eucNorm_sub_comm] at this
    have hLip₂ : ℓ w₁ z' - ℓ w₂ z' ≤ L * eucNorm (w₁ - w₂) :=
      (abs_le.mp (hLip w₁ w₂ z')).2
    have hRhs : ((ℓ w₂ (s i) - ℓ w₁ (s i)) + (ℓ w₁ z' - ℓ w₂ z')) / m ≤
        2 * L / m * eucNorm (w₁ - w₂) := by
      have hNum : (ℓ w₂ (s i) - ℓ w₁ (s i)) + (ℓ w₁ z' - ℓ w₂ z') ≤ 2 * L * eucNorm (w₁ - w₂) := by
        linarith
      have := div_le_div_of_nonneg_right hNum hmPos.le
      linarith [show 2 * L * eucNorm (w₁ - w₂) / m = 2 * L / m * eucNorm (w₁ - w₂) by ring]
    have hMul : t * ((1 - t) * lam * eucSqNorm (w₁ - w₂)) ≤ t * (2 * L / m * eucNorm (w₁ - w₂)) := by
      nlinarith [hSumObj, hCancel, hRhs]
    exact le_of_mul_le_mul_left hMul ht0
  have hUnif : lam * eucSqNorm (w₁ - w₂) ≤ 2 * L / m * eucNorm (w₁ - w₂) := by
    by_contra hGt
    push Not at hGt
    let δ : ℝ := lam * eucSqNorm (w₁ - w₂) - 2 * L / m * eucNorm (w₁ - w₂)
    have hδ : 0 < δ := sub_pos.mpr hGt
    by_cases hSq0 : eucSqNorm (w₁ - w₂) = 0
    · rw [hSq0, mul_zero] at hGt
      have hN0 : eucNorm (w₁ - w₂) = 0 := by unfold eucNorm; rw [hSq0, Real.sqrt_zero]
      rw [hN0, mul_zero] at hGt
      linarith
    have hSqPos : 0 < lam * eucSqNorm (w₁ - w₂) :=
      mul_pos hLam (lt_of_le_of_ne (eucSqNorm_nonneg _) (Ne.symm hSq0))
    let t : ℝ := min (1 / 2) (δ / (2 * (lam * eucSqNorm (w₁ - w₂))))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (mul_pos (by norm_num) hSqPos))
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hTLe : t * (lam * eucSqNorm (w₁ - w₂)) ≤ δ / 2 := by
      have h1 : t ≤ δ / (2 * (lam * eucSqNorm (w₁ - w₂))) := min_le_right _ _
      calc
        t * (lam * eucSqNorm (w₁ - w₂)) ≤
            (δ / (2 * (lam * eucSqNorm (w₁ - w₂)))) * (lam * eucSqNorm (w₁ - w₂)) :=
          mul_le_mul_of_nonneg_right h1 hSqPos.le
        _ = δ / 2 := by field_simp [hSqPos.ne']
    have hB := hParamBound t ht0 ht1
    linarith
  have hNormBound : eucNorm (w₁ - w₂) ≤ 2 * L / (lam * m) := by
    by_cases hN0 : eucNorm (w₁ - w₂) = 0
    · rw [hN0]
      positivity
    have hNPos : 0 < eucNorm (w₁ - w₂) := lt_of_le_of_ne (eucNorm_nonneg _) (Ne.symm hN0)
    rw [← eucNorm_sq] at hUnif
    have hStep : lam * eucNorm (w₁ - w₂) ≤ 2 * L / m := by
      nlinarith
    rw [le_div_iff₀ (mul_pos hLam hmPos)]
    rw [le_div_iff₀ hmPos] at hStep
    linarith
  refine ⟨hNormBound, fun z => ?_⟩
  calc
    |ℓ w₁ z - ℓ w₂ z| ≤ L * eucNorm (w₁ - w₂) := hLip w₁ w₂ z
    _ ≤ L * (2 * L / (lam * m)) := mul_le_mul_of_nonneg_left hNormBound hL
    _ = 2 * L ^ 2 / (lam * m) := by ring

/-! ## 5. Wall E: Lookup Memorizer Instability & Stability–VC Separation -/

/-- Lookup memorizer predicting `true` on seen inputs and `false` elsewhere. -/
def memorizingLearner {m : ℕ} (s : Fin m → ℕ × Bool) : ℕ → Bool :=
  fun x => decide (∃ i : Fin m, (s i).1 = x)

/-- Constant predictor returning `true` everywhere (`0`-uniformly stable even over infinite VC classes). -/
def constantTrueLearner {m : ℕ} (_s : Fin m → ℕ × Bool) : ℕ → Bool :=
  fun _ => true

/-- Named `Prop` witness for Wall E: lookup memorizer fails stability and overfits, while constant
learner has `β = 0` stability on infinite-VC `Set.univ : Set (ℕ → Bool)`. -/
structure StabilityWallWitness (m : ℕ) : Prop where
  memorizer_zero_emp_risk :
    ∀ s : Fin m → ℕ × Bool, (∀ i, (s i).2 = true) →
      empRisk s (zeroOneLoss (memorizingLearner s)) = 0
  memorizer_refutes_stability :
    ∀ β : ℝ, β < 1 → ¬ IsUniformlyStable (memorizingLearner (m := m))
      (fun h z => zeroOneLoss h z) β
  constant_zero_stable :
    IsUniformlyStable (constantTrueLearner (m := m)) (fun h z => zeroOneLoss h z) 0

/-- **Wall E (`memorizing_interpolator_unstable_overfits`):**
For every `m ≥ 1`, lookup memorization has zero empirical risk on all-`true` labels yet refutes
`IsUniformlyStable _ _ β` for all `β < 1`. -/
theorem memorizing_interpolator_unstable_overfits (m : ℕ) (hm : 1 ≤ m) :
    StabilityWallWitness m where
  memorizer_zero_emp_risk s hs := by
    unfold empRisk
    have hZero : ∑ i : Fin m, zeroOneLoss (memorizingLearner s) (s i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hDec : memorizingLearner s (s i).1 = true := by
        simp [memorizingLearner]
      simp [zeroOneLoss, hDec, hs i]
    rw [hZero, zero_div]
  memorizer_refutes_stability β hβ hStab := by
    let s : Fin m → ℕ × Bool := fun _ => (0, true)
    let i0 : Fin m := ⟨0, hm⟩
    have h0 : memorizingLearner s 1 = false := by
      simp [memorizingLearner, s]
    have h1 : memorizingLearner (replaceAt s i0 (1, true)) 1 = true := by
      simp [memorizingLearner, replaceAt, Function.update]
      exact ⟨i0, rfl⟩
    have hDiff := hStab s i0 (1, true) (1, true)
    simp [zeroOneLoss, h0, h1] at hDiff
    linarith
  constant_zero_stable s i z' z := by
    simp [constantTrueLearner, zeroOneLoss]

/-- **Stability vs. Finite VC Separation (`stability_vs_vc_separation`):**
`constantTrueLearner` achieves `0`-uniform stability on `Set.univ : Set (ℕ → Bool)` even though
`Set.univ` has unbounded VC dimension (`VCRademacher.univ_not_finite_vcDim`). -/
theorem stability_vs_vc_separation (m : ℕ) :
    IsUniformlyStable (constantTrueLearner (m := m)) (fun h z => zeroOneLoss h z) 0 ∧
      (∀ d : ℕ, ¬ VCRademacher.HasVCDimAtMost (Set.univ : Set (ℕ → Bool)) d) :=
  ⟨fun _ _ _ _ => by simp [constantTrueLearner, zeroOneLoss],
   VCRademacher.univ_not_finite_vcDim⟩

end StatisticalLearningBounds.UniformStability
