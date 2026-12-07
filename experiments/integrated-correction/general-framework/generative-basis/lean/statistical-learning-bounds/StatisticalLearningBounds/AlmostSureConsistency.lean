import StatisticalLearningBounds.VCRademacher
import ProbabilisticLearning.Agnostic
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Countable Finite-VC Almost-Sure Uniform Convergence & ERM Consistency (`StatisticalLearningBounds.AlmostSureConsistency`)

Frontier F1 Pillar F + Wall F (Method §12 Item 7 closure). Lifts `VCRademacher.vc_uniform_error_le`
from finite subfamilies to countable hypothesis classes over infinite i.i.d. sample streams
`streamDraws D := Measure.infinitePi (fun _ : ℕ => D)`:

1. **Infinite Product Prefix Projection (`measurePreserving_prefixSample`):**
   Projects `ω : ℕ → Z` onto `prefixSample m ω : Fin m → Z` via `Measure.infinitePi_map_restrict`
   and `Measure.pi_map_piCongrLeft`, certifying `MeasurePreserving (prefixSample m) (streamDraws D) (draws D m)`.
2. **Countable Finite-VC Uniform Tail Bound (`vc_countable_uniform_error_le`):**
   Monotone continuity of measure over `Finset.range N` lifts `VCRademacher.vc_uniform_error_le`
   to any countable measurable family `h : ℕ → X → Bool` in `H` (`HasVCDimAtMost H d`), keeping
   the `|F|`-independent Sauer–Shelah polynomial tail bound.
3. **Borel–Cantelli Summability & Almost-Sure Uniform Convergence (`vc_tail_summable`,
   `vc_countable_almost_sure_uniform_convergence`):**
   Proves summability of the Sauer–Shelah × exponential tail via `Nat.choose_le_pow` and
   `summable_pow_mul_geometric_of_norm_lt_one`, then applies `ae_eventually_notMem` across
   rational thresholds `1 / (q + 1)` to conclude
   `∀ᵐ ω ∂(streamDraws D), Tendsto (fun m => ⨆ k, |risk D (zeroOneLoss (h k)) - empRisk (prefixSample m ω) (zeroOneLoss (h k))|) atTop (𝓝 0)`.
4. **Almost-Sure Approximate ERM Consistency (`erm_almost_sure_risk_consistency`):**
   Every sequence of approximate ERM selectors `ĥ` with empirical slack `δ m → 0` converges
   almost surely in population risk to `⨅ k, risk D (zeroOneLoss (h k))`.
5. **Wall F (`infinite_vc_almost_sure_consistency_wall`):**
   Over `ℝ × Bool` with uniform Lebesgue `[0, 1]` feature law and always-`true` labels, `Set.univ`
   has unbounded VC dimension (`∀ d, ¬ HasVCDimAtMost (Set.univ : Set (ℝ → Bool)) d`), and for
   EVERY stream `ω` and EVERY `m ≥ 1`, the empirical-`0` lookup memorizer satisfies `empRisk = 0`
   yet `risk = 1`, refuting uniform convergence across `Set.univ` on every realization.
-/

namespace StatisticalLearningBounds.AlmostSureConsistency

open MeasureTheory ProbabilityTheory ProbabilisticLearning.Agnostic StatisticalLearningBounds.VCRademacher
open scoped BigOperators ENNReal NNReal Topology
open Classical

/-! ## 1. Infinite Product Stream Law & Finite Prefix Projection -/

/-- Infinite i.i.d. sample stream measure on `ℕ → Z`. -/
noncomputable def streamDraws {Z : Type*} [MeasurableSpace Z] (D : Measure Z)
    [IsProbabilityMeasure D] : Measure (ℕ → Z) :=
  Measure.infinitePi (fun _ : ℕ => D)

theorem streamDraws_isProb {Z : Type*} [MeasurableSpace Z] (D : Measure Z)
    [IsProbabilityMeasure D] : IsProbabilityMeasure (streamDraws D) := by
  unfold streamDraws
  infer_instance

/-- First `m` coordinates of an infinite sample stream `ω : ℕ → Z`. -/
def prefixSample (m : ℕ) {Z : Type*} (ω : ℕ → Z) : Fin m → Z :=
  fun i => ω i.1

theorem measurable_prefixSample (m : ℕ) {Z : Type*} [MeasurableSpace Z] :
    Measurable (prefixSample m (Z := Z)) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply i.1

/-- Equivalence between `Fin m` and the subtype `(Finset.range m : Set ℕ)`. -/
def finRangeEquiv (m : ℕ) : Fin m ≃ (Finset.range m : Set ℕ) where
  toFun i := ⟨i.1, Finset.mem_range.mpr i.2⟩
  invFun j := ⟨j.1, Finset.mem_range.mp j.2⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Projecting `streamDraws D` to the first `m` coordinates preserves `draws D m`. -/
theorem measurePreserving_prefixSample {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] (m : ℕ) :
    MeasurePreserving (prefixSample m (Z := Z)) (streamDraws D) (draws D m) := by
  let I : Finset ℕ := Finset.range m
  let eqv := MeasurableEquiv.piCongrLeft (fun _ : Fin m => Z) (finRangeEquiv m).symm
  have hRes : MeasurePreserving I.restrict (streamDraws D) (Measure.pi fun _ : I => D) :=
    ⟨Finset.measurable_restrict I, Measure.infinitePi_map_restrict (fun _ : ℕ => D)⟩
  have hCong : MeasurePreserving eqv (Measure.pi fun _ : I => D) (draws D m) := by
    have hMap : (Measure.pi fun _ : I => D).map eqv = draws D m := by
      simpa [eqv, draws] using
        Measure.pi_map_piCongrLeft (finRangeEquiv m).symm (fun _ : Fin m => D)
    exact ⟨eqv.measurable, hMap⟩
  have hCompEq : ((eqv : (I → Z) → (Fin m → Z)) ∘ I.restrict) = prefixSample m (Z := Z) := by
    funext ω i
    simp [eqv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft, finRangeEquiv,
      Finset.restrict, prefixSample]
  simpa [hCompEq] using hCong.comp hRes

/-! ## 2. Countable Finite-VC Uniform Tail Bound & Summability -/

/-- **Countable Finite-VC Uniform Error Bound (`vc_countable_uniform_error_le`):**
For any countable measurable subfamily `h : ℕ → X → Bool` inside a VC-bounded class `H`, the
Sauer–Shelah tail bound holds uniformly over all `k : ℕ`. -/
theorem vc_countable_uniform_error_le {X : Type*} [MeasurableSpace (X × Bool)]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    {H : Set (X → Bool)} {d m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    (hLarge : 4 * Real.exp (-(m : ℝ) * ε ^ 2 / 2) ≤ 1)
    (hVC : HasVCDimAtMost H d)
    (h : ℕ → X → Bool)
    (hh : ∀ k : ℕ, h k ∈ H ∧ Measurable (zeroOneLoss (h k))) :
    (draws D m) {s | ∃ k : ℕ, |risk D (zeroOneLoss (h k)) - empRisk s (zeroOneLoss (h k))| ≥ ε} ≤
      ENNReal.ofReal
        (4 * ((∑ k ∈ Finset.Iic d, (2 * m).choose k : ℕ) : ℝ) *
          Real.exp (-(m : ℝ) * ε ^ 2 / 8)) := by
  let E : ℕ → Set (Fin m → X × Bool) := fun N =>
    {s | ∃ g ∈ (Finset.range N).image h,
      |risk D (zeroOneLoss g) - empRisk s (zeroOneLoss g)| ≥ ε}
  have hMono : Monotone E := by
    intro N₁ N₂ hN s ⟨g, hg, hdev⟩
    rcases Finset.mem_image.mp hg with ⟨k, hk, rfl⟩
    refine ⟨h k, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hN), rfl⟩, hdev⟩
  have hUnion : {s : Fin m → X × Bool | ∃ k : ℕ,
      |risk D (zeroOneLoss (h k)) - empRisk s (zeroOneLoss (h k))| ≥ ε} = ⋃ N : ℕ, E N := by
    ext s
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, E, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, h k, ⟨k, Nat.lt_succ_self k, rfl⟩, hk⟩
    · rintro ⟨N, _, ⟨k, _, rfl⟩, hk⟩
      exact ⟨k, hk⟩
  rw [hUnion]
  have hTend : Filter.Tendsto (fun N : ℕ => (draws D m) (E N)) Filter.atTop
      (𝓝 ((draws D m) (⋃ N : ℕ, E N))) :=
    tendsto_measure_iUnion_atTop hMono
  refine le_of_tendsto hTend (Filter.Eventually.of_forall fun N => ?_)
  refine vc_uniform_error_le D hm hε hLarge hVC ((Finset.range N).image h) ?_
  intro g hg
  rcases Finset.mem_image.mp hg with ⟨k, _, rfl⟩
  exact hh k

/-- Growth-function bound `(∑ k ∈ Iic d, (2 * m).choose k : ℝ) ≤ (d + 1) * (2 * m + 1) ^ d`. -/
theorem growth_sum_le_poly (d m : ℕ) :
    ((∑ k ∈ Finset.Iic d, (2 * m).choose k : ℕ) : ℝ) ≤ (d + 1 : ℝ) * ((2 * m + 1 : ℝ) ^ d) := by
  have hNat : ∑ k ∈ Finset.Iic d, (2 * m).choose k ≤ (d + 1) * (2 * m + 1) ^ d := by
    calc
      ∑ k ∈ Finset.Iic d, (2 * m).choose k
        ≤ ∑ _k ∈ Finset.Iic d, (2 * m + 1) ^ d := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkLe : k ≤ d := Finset.mem_Iic.mp hk
            calc
              (2 * m).choose k ≤ (2 * m) ^ k := Nat.choose_le_pow (2 * m) k
              _ ≤ (2 * m + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ _) k
              _ ≤ (2 * m + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos _) hkLe
      _ = (d + 1) * (2 * m + 1) ^ d := by
            simp [Nat.card_Iic]
  exact_mod_cast hNat

/-- **Borel–Cantelli Summability of the Sauer–Shelah Tail (`vc_tail_summable`):**
For every `d : ℕ` and `ε > 0`, the VC tail upper bounds are summable in `ℝ` and finite in `ENNReal`. -/
theorem vc_tail_summable (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Summable (fun m : ℕ =>
      4 * ((∑ k ∈ Finset.Iic d, (2 * m).choose k : ℕ) : ℝ) *
        Real.exp (-(m : ℝ) * ε ^ 2 / 8)) ∧
    (∑' m : ℕ, ENNReal.ofReal
      (4 * ((∑ k ∈ Finset.Iic d, (2 * m).choose k : ℕ) : ℝ) *
        Real.exp (-(m : ℝ) * ε ^ 2 / 8))) ≠ ⊤ := by
  let r : ℝ := Real.exp (-ε ^ 2 / 8)
  have hrPos : 0 < r := Real.exp_pos _
  have hrLtOne : r < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < ε ^ 2 / 8 := by positivity
    linarith
  have hrNorm : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hrPos.le]
    exact hrLtOne
  have hBaseSumm : Summable (fun m : ℕ => (m : ℝ) ^ d * r ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one d hrNorm
  have hShiftSumm : Summable (fun m : ℕ => ((2 * m + 1 : ℕ) : ℝ) ^ d * r ^ m) := by
    have hSplit : ∀ m : ℕ, ((2 * m + 1 : ℕ) : ℝ) ^ d * r ^ m ≤
        (3 : ℝ) ^ d * ((m + 1 : ℕ) : ℝ) ^ d * r ^ m := by
      intro m
      have hmLe : (2 * m + 1 : ℝ) ≤ 3 * (m + 1 : ℝ) := by linarith
      have hPow : (2 * m + 1 : ℝ) ^ d ≤ (3 * (m + 1 : ℝ)) ^ d :=
        pow_le_pow_left₀ (by positivity) hmLe d
      calc
        ((2 * m + 1 : ℕ) : ℝ) ^ d * r ^ m = (2 * m + 1 : ℝ) ^ d * r ^ m := by push_cast; rfl
        _ ≤ (3 * (m + 1 : ℝ)) ^ d * r ^ m := mul_le_mul_of_nonneg_right hPow (pow_nonneg hrPos.le _)
        _ = (3 : ℝ) ^ d * ((m + 1 : ℕ) : ℝ) ^ d * r ^ m := by push_cast; rw [mul_pow]
    have hShift1 : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ d * r ^ (m + 1)) :=
      (summable_nat_add_iff 1).mpr hBaseSumm
    have hShift2 : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ d * r ^ m) := by
      have hMul : Summable (fun m : ℕ => r⁻¹ * (((m + 1 : ℕ) : ℝ) ^ d * r ^ (m + 1))) :=
        hShift1.mul_left r⁻¹
      refine hMul.congr fun m => ?_
      rw [pow_succ']
      field_simp [hrPos.ne']
    have hShift3 : Summable (fun m : ℕ => (3 : ℝ) ^ d * ((m + 1 : ℕ) : ℝ) ^ d * r ^ m) := by
      simpa [mul_assoc] using hShift2.mul_left ((3 : ℝ) ^ d)
    exact Summable.of_nonneg_of_le (fun m => by positivity) hSplit hShift3
  have hMainSumm : Summable (fun m : ℕ =>
      4 * ((∑ k ∈ Finset.Iic d, (2 * m).choose k : ℕ) : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 8)) := by
    have hDom : Summable (fun m : ℕ => 4 * (d + 1 : ℝ) * (((2 * m + 1 : ℕ) : ℝ) ^ d * r ^ m)) :=
      hShiftSumm.mul_left (4 * (d + 1 : ℝ))
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hDom
    have hExp : Real.exp (-(m : ℝ) * ε ^ 2 / 8) = r ^ m := by
      dsimp [r]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hExp]
    have hPoly := growth_sum_le_poly d m
    have hCast : ((2 * m + 1 : ℕ) : ℝ) = (2 * m + 1 : ℝ) := by push_cast; rfl
    rw [hCast]
    nlinarith [pow_nonneg hrPos.le m]
  exact ⟨hMainSumm, hMainSumm.tsum_ofReal_ne_top⟩

/-! ## 3. Almost-Sure Uniform Convergence & ERM Risk Consistency -/

/-- Helper splitting an `ENNReal` infinite sum at `k` without triggering `whnf` on measure terms. -/
theorem ennreal_tsum_eq_sum_add_tsum_add (f : ℕ → ℝ≥0∞) (k : ℕ) :
    (∑' m : ℕ, f m) = (∑ m ∈ Finset.range k, f m) + ∑' m : ℕ, f (m + k) := by
  rw [← ENNReal.sum_add_tsum_compl (Finset.range k) f]
  congr 1
  let e : ℕ ≃ ↥((Finset.range k : Set ℕ)ᶜ) :=
    { toFun := fun n => ⟨n + k, by simp⟩
      invFun := fun i => i.1 - k
      left_inv := fun n => Nat.add_sub_cancel n k
      right_inv := fun i => by
        have hi : k ≤ i.1 := not_lt.mp (by simpa using i.2)
        exact Subtype.ext (Nat.sub_add_cancel hi) }
  exact (e.tsum_eq (fun i : ↥((Finset.range k : Set ℕ)ᶜ) => f i.1)).symm

/-- Helper for `vc_countable_almost_sure_uniform_convergence`: for each rational scale
`1 / (q + 1)`, Borel–Cantelli yields eventual uniform deviation `≤ 1 / (q + 1)`. -/
theorem vc_countable_uniform_tail_eventually_le {X : Type*} [MeasurableSpace (X × Bool)]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    {H : Set (X → Bool)} {d : ℕ} (hVC : HasVCDimAtMost H d)
    (h : ℕ → X → Bool)
    (hh : ∀ k : ℕ, h k ∈ H ∧ Measurable (zeroOneLoss (h k))) (q : ℕ) :
    ∀ᵐ ω ∂(streamDraws D), ∀ᶠ m : ℕ in Filter.atTop,
      ⨆ k : ℕ, |risk D (zeroOneLoss (h k)) - empRisk (prefixSample m ω) (zeroOneLoss (h k))| ≤
        (1 : ℝ) / (q + 1) := by
  haveI : IsProbabilityMeasure (streamDraws D) := streamDraws_isProb D
  let ε : ℝ := (1 : ℝ) / ((q : ℝ) + 1)
  have hε : 0 < ε := by positivity
  let εHalf : ℝ := ε / 2
  have hεHalf : 0 < εHalf := by positivity
  let tailSet : ℕ → Set (ℕ → X × Bool) := fun m =>
    {ω | ∃ k : ℕ, |risk D (zeroOneLoss (h k)) - empRisk (prefixSample m ω) (zeroOneLoss (h k))| ≥ εHalf}
  have hTsum : (∑' m : ℕ, (streamDraws D) (tailSet m)) ≠ ⊤ := by
    obtain ⟨_, hFin⟩ := vc_tail_summable d hεHalf
    let b : ℕ → ℝ≥0∞ := fun m =>
      ENNReal.ofReal
        (4 * ((∑ k ∈ Finset.Iic d, (2 * m).choose k : ℕ) : ℝ) *
          Real.exp (-(m : ℝ) * εHalf ^ 2 / 8))
    have hEvLarge : ∀ᶠ m : ℕ in Filter.atTop, 4 * Real.exp (-(m : ℝ) * εHalf ^ 2 / 2) ≤ 1 := by
      have hExpZero : Filter.Tendsto (fun m : ℕ => 4 * Real.exp (-(m : ℝ) * εHalf ^ 2 / 2))
          Filter.atTop (𝓝 0) := by
        have h1 : Filter.Tendsto (fun m : ℕ => -(m : ℝ) * εHalf ^ 2 / 2)
            Filter.atTop Filter.atBot := by
          have hPos : 0 < εHalf ^ 2 / 2 := by positivity
          have hNat : Filter.Tendsto (fun m : ℕ => (m : ℝ)) Filter.atTop Filter.atTop :=
            tendsto_natCast_atTop_atTop
          have hProd := hNat.atTop_mul_const hPos
          have hNeg := Filter.tendsto_neg_atTop_atBot.comp hProd
          refine hNeg.congr fun m => ?_
          dsimp only [Function.comp_apply]
          ring
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 4
      exact hExpZero.eventually (Iic_mem_nhds (by norm_num))
    rw [Filter.eventually_atTop] at hEvLarge
    obtain ⟨M₀, hM₀⟩ := hEvLarge
    let M₁ : ℕ := max 1 M₀
    rw [ennreal_tsum_eq_sum_add_tsum_add (fun m => (streamDraws D) (tailSet m)) M₁]
    have hHeadNeTop : (∑ m ∈ Finset.range M₁, (streamDraws D) (tailSet m)) ≠ ⊤ :=
      ne_of_lt (ENNReal.sum_lt_top.mpr fun m _ => measure_lt_top _ _)
    have hTailLe : (∑' m : ℕ, (streamDraws D) (tailSet (m + M₁))) ≤ ∑' m : ℕ, b (m + M₁) := by
      refine ENNReal.tsum_le_tsum fun m => ?_
      have hGe1 : 1 ≤ m + M₁ := le_trans (le_max_left 1 M₀) (Nat.le_add_left M₁ m)
      have hLarge : 4 * Real.exp (-((m + M₁ : ℕ) : ℝ) * εHalf ^ 2 / 2) ≤ 1 :=
        hM₀ (m + M₁) (le_trans (le_max_right 1 M₀) (Nat.le_add_left M₁ m))
      have hPre : tailSet (m + M₁) =
          (prefixSample (m + M₁)) ⁻¹'
            {s | ∃ k : ℕ, |risk D (zeroOneLoss (h k)) - empRisk s (zeroOneLoss (h k))| ≥ εHalf} := rfl
      have hSetMeas : MeasurableSet
          {s : Fin (m + M₁) → X × Bool |
            ∃ k : ℕ, |risk D (zeroOneLoss (h k)) - empRisk s (zeroOneLoss (h k))| ≥ εHalf} := by
        have hEq : {s : Fin (m + M₁) → X × Bool |
            ∃ k : ℕ, |risk D (zeroOneLoss (h k)) - empRisk s (zeroOneLoss (h k))| ≥ εHalf} =
            ⋃ k : ℕ, {s | εHalf ≤ |risk D (zeroOneLoss (h k)) - empRisk s (zeroOneLoss (h k))|} := by
          ext s; simp
        rw [hEq]
        refine MeasurableSet.iUnion fun k => measurableSet_le measurable_const ?_
        refine continuous_abs.measurable.comp (measurable_const.sub ?_)
        unfold empRisk
        exact (Finset.measurable_sum Finset.univ fun i _ =>
          (hh k).2.comp (measurable_pi_apply i)).div_const _
      have hmp := measurePreserving_prefixSample D (m + M₁)
      rw [hPre, hmp.measure_preimage hSetMeas.nullMeasurableSet]
      exact vc_countable_uniform_error_le D hGe1 hεHalf hLarge hVC h hh
    have hTailShiftFin : (∑' m : ℕ, b (m + M₁)) ≠ ⊤ := by
      have hSub : (∑' m : ℕ, b (m + M₁)) ≤ ∑' m : ℕ, b m := by
        calc
          ∑' m : ℕ, b (m + M₁) ≤ (∑ m ∈ Finset.range M₁, b m) + ∑' m : ℕ, b (m + M₁) :=
            le_add_self
          _ = ∑' m : ℕ, b m := (ennreal_tsum_eq_sum_add_tsum_add b M₁).symm
      exact ne_top_of_le_ne_top hFin hSub
    exact ENNReal.add_ne_top.mpr ⟨hHeadNeTop, ne_top_of_le_ne_top hTailShiftFin hTailLe⟩
  filter_upwards [ae_eventually_notMem hTsum] with ω hEvNot
  refine hEvNot.mono fun m hmNot => ?_
  have hKLe : ∀ k : ℕ,
      |risk D (zeroOneLoss (h k)) - empRisk (prefixSample m ω) (zeroOneLoss (h k))| ≤ εHalf := by
    intro k
    by_contra hGt
    push Not at hGt
    exact hmNot ⟨k, hGt.le⟩
  refine (ciSup_le hKLe).trans ?_
  dsimp [εHalf, ε]
  linarith

/-- **Almost-Sure Uniform Convergence for Countable Finite-VC Classes (`vc_countable_almost_sure_uniform_convergence`):**
Under `streamDraws D`, the supremum deviation over `h : ℕ → X → Bool` converges to `0` almost surely. -/
theorem vc_countable_almost_sure_uniform_convergence {X : Type*} [MeasurableSpace (X × Bool)]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    {H : Set (X → Bool)} {d : ℕ} (hVC : HasVCDimAtMost H d)
    (h : ℕ → X → Bool)
    (hh : ∀ k : ℕ, h k ∈ H ∧ Measurable (zeroOneLoss (h k))) :
    ∀ᵐ ω ∂(streamDraws D),
      Filter.Tendsto
        (fun m : ℕ =>
          ⨆ k : ℕ, |risk D (zeroOneLoss (h k)) - empRisk (prefixSample m ω) (zeroOneLoss (h k))|)
        Filter.atTop (𝓝 0) := by
  have hBoundTerm : ∀ (m : ℕ) (ω : ℕ → X × Bool) (k : ℕ),
      |risk D (zeroOneLoss (h k)) - empRisk (prefixSample m ω) (zeroOneLoss (h k))| ≤ 1 := by
    intro m ω k
    have hk := (hh k).2
    have h01 : ∀ z, zeroOneLoss (h k) z ∈ Set.Icc (0 : ℝ) 1 := by
      intro z; unfold zeroOneLoss; split_ifs <;> norm_num
    have hRisk : risk D (zeroOneLoss (h k)) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨integral_nonneg fun z => (h01 z).1, ?_⟩
      exact (integral_mono_of_nonneg (ae_of_all _ fun z => (h01 z).1) (integrable_const 1)
        (ae_of_all _ fun z => (h01 z).2)).trans (by simp [integral_const])
    have hEmp : empRisk (prefixSample m ω) (zeroOneLoss (h k)) ∈ Set.Icc (0 : ℝ) 1 := by
      by_cases hm0 : m = 0
      · subst hm0; simp [empRisk]
      have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      unfold empRisk
      refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (h01 _).1) hmPos.le, ?_⟩
      rw [div_le_iff₀ hmPos]
      calc
        ∑ i : Fin m, zeroOneLoss (h k) (prefixSample m ω i) ≤ ∑ _i : Fin m, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => (h01 _).2
        _ = 1 * m := by simp [nsmul_eq_mul]
    exact abs_sub_le_iff.mpr ⟨by linarith [hRisk.2, hEmp.1], by linarith [hRisk.1, hEmp.2]⟩
  have hQ : ∀ q : ℕ, ∀ᵐ ω ∂(streamDraws D), ∀ᶠ m : ℕ in Filter.atTop,
      ⨆ k : ℕ, |risk D (zeroOneLoss (h k)) - empRisk (prefixSample m ω) (zeroOneLoss (h k))| ≤
        (1 : ℝ) / (q + 1) :=
    vc_countable_uniform_tail_eventually_le D hVC h hh
  filter_upwards [ae_all_iff.mpr hQ] with ω hAllQ
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hδ
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hAllQ q)
  refine ⟨M, fun m hm => ?_⟩
  have hNonneg : 0 ≤ ⨆ k : ℕ,
      |risk D (zeroOneLoss (h k)) - empRisk (prefixSample m ω) (zeroOneLoss (h k))| := by
    have hBdd : BddAbove (Set.range fun k : ℕ =>
        |risk D (zeroOneLoss (h k)) - empRisk (prefixSample m ω) (zeroOneLoss (h k))|) :=
      ⟨1, by rintro _ ⟨k, rfl⟩; exact hBoundTerm m ω k⟩
    exact le_trans (abs_nonneg _) (le_ciSup hBdd 0)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hNonneg]
  exact lt_of_le_of_lt (hM m hm) (by simpa [one_div] using hq)

/-- **Almost-Sure Consistency of Approximate ERM (`erm_almost_sure_risk_consistency`):**
Any empirical risk minimizer sequence `ĥ` with slack `δ m → 0` converges almost surely in
population risk to the Bayes-optimal class risk `⨅ k, risk D (zeroOneLoss (h k))`. -/
theorem erm_almost_sure_risk_consistency {X : Type*} [MeasurableSpace (X × Bool)]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    {H : Set (X → Bool)} {d : ℕ} (hVC : HasVCDimAtMost H d)
    (h : ℕ → X → Bool) (hh : ∀ k : ℕ, h k ∈ H ∧ Measurable (zeroOneLoss (h k)))
    (hHat : ∀ m : ℕ, (Fin m → X × Bool) → ℕ) (δ : ℕ → ℝ)
    (hSlack : ∀ (m : ℕ) (s : Fin m → X × Bool) (k : ℕ),
      empRisk s (zeroOneLoss (h (hHat m s))) ≤ empRisk s (zeroOneLoss (h k)) + δ m)
    (hδ0 : Filter.Tendsto δ Filter.atTop (𝓝 0)) :
    ∀ᵐ ω ∂(streamDraws D),
      Filter.Tendsto
        (fun m : ℕ => risk D (zeroOneLoss (h (hHat m (prefixSample m ω)))))
        Filter.atTop (𝓝 (⨅ k : ℕ, risk D (zeroOneLoss (h k)))) := by
  have hRiskIcc : ∀ k : ℕ, risk D (zeroOneLoss (h k)) ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    have h01 : ∀ z, zeroOneLoss (h k) z ∈ Set.Icc (0 : ℝ) 1 := by
      intro z; unfold zeroOneLoss; split_ifs <;> norm_num
    refine ⟨integral_nonneg fun z => (h01 z).1, ?_⟩
    exact (integral_mono_of_nonneg (ae_of_all _ fun z => (h01 z).1) (integrable_const 1)
      (ae_of_all _ fun z => (h01 z).2)).trans (by simp [integral_const])
  have hBddInf : BddBelow (Set.range fun k : ℕ => risk D (zeroOneLoss (h k))) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (hRiskIcc k).1⟩
  filter_upwards [vc_countable_almost_sure_uniform_convergence D hVC h hh] with ω hUnif
  rw [Metric.tendsto_atTop] at hUnif hδ0 ⊢
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := (ciInf_lt_iff hBddInf).mp
    (lt_add_of_pos_right (⨅ k : ℕ, risk D (zeroOneLoss (h k))) (by positivity : 0 < ε / 4))
  obtain ⟨M₁, hM₁⟩ := hUnif (ε / 4) (by positivity)
  obtain ⟨M₂, hM₂⟩ := hδ0 (ε / 4) (by positivity)
  refine ⟨max M₁ M₂, fun m hm => ?_⟩
  have hSupBdd : BddAbove (Set.range fun k : ℕ =>
      |risk D (zeroOneLoss (h k)) - empRisk (prefixSample m ω) (zeroOneLoss (h k))|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨k, rfl⟩
    have h01 : ∀ z, zeroOneLoss (h k) z ∈ Set.Icc (0 : ℝ) 1 := by
      intro z; unfold zeroOneLoss; split_ifs <;> norm_num
    have hE : empRisk (prefixSample m ω) (zeroOneLoss (h k)) ∈ Set.Icc (0 : ℝ) 1 := by
      by_cases hm0 : m = 0
      · subst hm0; simp [empRisk]
      have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      unfold empRisk
      refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (h01 _).1) hmPos.le, ?_⟩
      rw [div_le_iff₀ hmPos]
      calc
        ∑ i : Fin m, zeroOneLoss (h k) (prefixSample m ω i) ≤ ∑ _i : Fin m, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => (h01 _).2
        _ = 1 * m := by simp [nsmul_eq_mul]
    have hAbs1 : |risk D (zeroOneLoss (h k))| ≤ 1 := by
      rw [abs_of_nonneg (hRiskIcc k).1]; exact (hRiskIcc k).2
    have hAbs2 : |empRisk (prefixSample m ω) (zeroOneLoss (h k))| ≤ 1 := by
      rw [abs_of_nonneg hE.1]; exact hE.2
    exact (abs_sub _ _).trans (by linarith)
  have hSupLt : (⨆ k : ℕ, |risk D (zeroOneLoss (h k)) - empRisk (prefixSample m ω) (zeroOneLoss (h k))|) < ε / 4 := by
    simpa [Real.dist_eq, sub_zero, abs_of_nonneg (le_trans (abs_nonneg _) (le_ciSup hSupBdd 0))] using
      hM₁ m (le_trans (le_max_left _ _) hm)
  have hDevHat : |risk D (zeroOneLoss (h (hHat m (prefixSample m ω)))) -
      empRisk (prefixSample m ω) (zeroOneLoss (h (hHat m (prefixSample m ω))))| < ε / 4 :=
    lt_of_le_of_lt (le_ciSup hSupBdd (hHat m (prefixSample m ω))) hSupLt
  have hDevK0 : |risk D (zeroOneLoss (h k₀)) -
      empRisk (prefixSample m ω) (zeroOneLoss (h k₀))| < ε / 4 :=
    lt_of_le_of_lt (le_ciSup hSupBdd k₀) hSupLt
  have hDeltaLt : δ m < ε / 4 := by
    have := hM₂ m (le_trans (le_max_right _ _) hm)
    rw [Real.dist_eq, sub_zero] at this
    exact (abs_lt.mp this).2
  have hGeInf : (⨅ k : ℕ, risk D (zeroOneLoss (h k))) ≤
      risk D (zeroOneLoss (h (hHat m (prefixSample m ω)))) :=
    ciInf_le hBddInf (hHat m (prefixSample m ω))
  have hGapLe : risk D (zeroOneLoss (h (hHat m (prefixSample m ω)))) -
      (⨅ k : ℕ, risk D (zeroOneLoss (h k))) < ε := by
    have hS := hSlack m (prefixSample m ω) k₀
    linarith [(abs_lt.mp hDevHat).2, (abs_lt.mp hDevK0).1, hk₀]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hGeInf)]
  exact hGapLe

/-! ## 4. Wall F: Infinite-VC Uniform Convergence & ERM Memorizer Failure -/

/-- Exact lookup memorizer on `ℝ × Bool` returning `true` only on seen feature values. -/
noncomputable def realMemorizer {m : ℕ} (s : Fin m → ℝ × Bool) : ℝ → Bool :=
  fun x => decide (∃ i : Fin m, (s i).1 = x)

/-- Unit-interval Lebesgue feature law paired with label `true`. -/
noncomputable def unitIntervalTrueLaw : Measure (ℝ × Bool) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun x => (x, true))

theorem unitIntervalTrueLaw_isProb : IsProbabilityMeasure unitIntervalTrueLaw := by
  haveI : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    constructor
    rw [Measure.restrict_apply .univ, Set.univ_inter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  exact Measure.isProbabilityMeasure_map (measurable_id.prodMk measurable_const).aemeasurable

/-- Named `Prop` witness for Wall F: `Set.univ : Set (ℝ → Bool)` has infinite VC dimension and
for EVERY `ω : ℕ → ℝ × Bool` with `true` labels and EVERY `m ≥ 1`, the ERM memorizer has
`empRisk = 0` yet `risk = 1`. -/
structure InfiniteVCWallWitness : Prop where
  infinite_vc : ∀ d : ℕ, ¬ HasVCDimAtMost (Set.univ : Set (ℝ → Bool)) d
  memorizer_zero_emp_risk :
    ∀ (m : ℕ) (ω : ℕ → ℝ × Bool), (∀ i, (ω i).2 = true) →
      empRisk (prefixSample m ω) (zeroOneLoss (realMemorizer (prefixSample m ω))) = 0
  memorizer_unit_risk :
    ∀ (m : ℕ) (ω : ℕ → ℝ × Bool),
      risk unitIntervalTrueLaw (zeroOneLoss (realMemorizer (prefixSample m ω))) = 1
  uniform_deviation_one_everywhere :
    ∀ (m : ℕ) (ω : ℕ → ℝ × Bool), 1 ≤ m → (∀ i, (ω i).2 = true) →
      ∃ h ∈ (Set.univ : Set (ℝ → Bool)),
        |risk unitIntervalTrueLaw (zeroOneLoss h) -
          empRisk (prefixSample m ω) (zeroOneLoss h)| = 1

theorem realMemorizer_unit_risk (m : ℕ) (ω : ℕ → ℝ × Bool) :
    risk unitIntervalTrueLaw (zeroOneLoss (realMemorizer (prefixSample m ω))) = 1 := by
  haveI : IsProbabilityMeasure unitIntervalTrueLaw := unitIntervalTrueLaw_isProb
  let s := prefixSample m ω
  have hFiniteZero : volume {x : ℝ | realMemorizer s x = true} = 0 := by
    have hEq : {x : ℝ | realMemorizer s x = true} = ⋃ i : Fin m, {(s i).1} := by
      ext x; simp [realMemorizer]
    rw [hEq]
    exact measure_iUnion_null fun _ => measure_singleton _
  have hAeFalse : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), realMemorizer s x = false := by
    have hNull : (volume.restrict (Set.Icc (0 : ℝ) 1)) {x : ℝ | realMemorizer s x = true} = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hFiniteZero.le)
    exact ae_iff.mpr (by simpa [Bool.not_eq_false] using hNull)
  unfold risk
  change ∫ z : ℝ × Bool, zeroOneLoss (realMemorizer s) z ∂unitIntervalTrueLaw = 1
  unfold unitIntervalTrueLaw
  have hMeasLoss : Measurable (zeroOneLoss (realMemorizer s)) := by
    have hDec : Measurable (realMemorizer s) := by
      refine measurable_to_bool ?_
      have hSet : (realMemorizer s) ⁻¹' {true} = ⋃ i : Fin m, {(s i).1} := by
        ext x; simp [realMemorizer]
      rw [hSet]
      exact MeasurableSet.iUnion fun _ => measurableSet_singleton _
    exact Measurable.ite (measurableSet_eq_fun (hDec.comp measurable_fst) measurable_snd)
      measurable_const measurable_const
  have hMapMeas : Measurable (fun x : ℝ => (x, true)) := measurable_id.prodMk measurable_const
  rw [integral_map hMapMeas.aemeasurable hMeasLoss.aestronglyMeasurable]
  have hAeOne : (fun x => zeroOneLoss (realMemorizer s) (x, true)) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun _ => (1 : ℝ) :=
    hAeFalse.mono fun x hx => by simp [zeroOneLoss, hx]
  rw [integral_congr_ae hAeOne, integral_const]
  simp

theorem realMemorizer_zero_emp_risk (m : ℕ) (ω : ℕ → ℝ × Bool)
    (hTrue : ∀ i, (ω i).2 = true) :
    empRisk (prefixSample m ω) (zeroOneLoss (realMemorizer (prefixSample m ω))) = 0 := by
  by_cases hm0 : m = 0
  · subst hm0; simp [empRisk]
  let s := prefixSample m ω
  change empRisk s (zeroOneLoss (realMemorizer s)) = 0
  unfold empRisk
  have hZero : ∑ i : Fin m, zeroOneLoss (realMemorizer s) (s i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hDec : realMemorizer s (s i).1 = true := by simp [realMemorizer]
    have hLbl : (s i).2 = true := hTrue i.1
    simp [zeroOneLoss, hDec, hLbl]
  rw [hZero, zero_div]

/-- **Wall F (`infinite_vc_almost_sure_consistency_wall`):**
Over `unitIntervalTrueLaw`, `Set.univ : Set (ℝ → Bool)` has unbounded VC dimension and the
empirical-`0` memorizer suffers population risk `1` for every sample size `m ≥ 1` and every stream
`ω`, refuting almost-sure uniform convergence without finite VC dimension. -/
theorem infinite_vc_almost_sure_consistency_wall : InfiniteVCWallWitness where
  infinite_vc d hVC := by
    let s : Fin (d + 1) → ℝ := fun i => (i.val : ℝ)
    have hAll : traceFamily (Set.univ : Set (ℝ → Bool)) s = Finset.univ := by
      ext A
      simp only [mem_traceFamily_iff, Set.mem_univ, true_and, Finset.mem_univ, iff_true]
      refine ⟨fun x => decide (∃ i : Fin (d + 1), (i.val : ℝ) = x ∧ i ∈ A), fun i => ?_⟩
      simp only [s, decide_eq_true_eq]
      constructor
      · intro hi; exact ⟨i, rfl, hi⟩
      · rintro ⟨j, hj, hjA⟩
        have hVal : j.val = i.val := by exact_mod_cast hj
        exact Fin.ext hVal ▸ hjA
    have hShat : (traceFamily (Set.univ : Set (ℝ → Bool)) s).Shatters Finset.univ := by
      rw [hAll]; exact Finset.univ_shatters
    have hCard : d + 1 ≤ (traceFamily (Set.univ : Set (ℝ → Bool)) s).vcDim := by
      simpa [Finset.card_univ, Fintype.card_fin] using hShat.card_le_vcDim
    have hLe := hVC (d + 1) s
    omega
  memorizer_zero_emp_risk := realMemorizer_zero_emp_risk
  memorizer_unit_risk := realMemorizer_unit_risk
  uniform_deviation_one_everywhere m ω _hm hTrue := by
    refine ⟨realMemorizer (prefixSample m ω), Set.mem_univ _, ?_⟩
    have hZero := realMemorizer_zero_emp_risk m ω hTrue
    have hOne := realMemorizer_unit_risk m ω
    rw [hZero, hOne]
    norm_num

end StatisticalLearningBounds.AlmostSureConsistency
