import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-!
# Poincaré Recurrence, Kac Return Time, Infinite-Measure Wall & Ultrafilter Tail (`InfiniteDimOperational.PoincareKacAndUltrafilterTail`)

AI-written (Row `DFC1`, 8 December 2026). Closes classical ergodic benchmarks (`08-METHOD.md` §8)
and the infinite-domain `freeTailRule` ultrafilter equivalence:

1. **Poincaré Recurrence (`poincare_recurrence_ae`):**
   Every finite-measure-preserving transformation `T` on `[MeasurableSpace α]` is conservative,
   so almost every `x ∈ A` returns to `A` infinitely often.
2. **Kac's Return Time Theorem (`kac_return_time_sum_eq_swept`, `kac_return_time_le_univ`,
   `kac_ergodic_return_time_eq_univ`):**
   Decomposing preimages of hitting sets `R_k` via `T ⁻¹' R_k = R_{k+1} ⊔ A_{k+1}` with
   `μ(R_m) → 0` and `ENNReal.tsum_comm` proves `∑' n, n * μ(A_n) = μ(⋃ n, T^[n] ⁻¹' A) ≤ μ univ`,
   strengthening to exact equality `μ univ` whenever `T` is ergodic and `0 < μ A`.
3. **Infinite-Measure Sharpness Wall (`poincare_infinite_measure_shift_wall`):**
   The unit shift `z ↦ z + 1` on `ℤ` preserves the infinite counting measure `Measure.count`,
   yet `A = {0}` has positive measure `1` and never returns.
4. **`freeTailRule` Ultrafilter Equivalence (`ultrafilterTail_finite_forces_constant`,
   `ultrafilterTail_nonconstant_iff_infinite`):**
   A non-constant `ChangedByNoSingle C f` functional on `C → Bool` exists if and only if
   `Infinite C`, constructed via a non-principal ultrafilter extending `Filter.cofinite`.

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, `native_decide`, or unnamed `instance`, and depend only on Lean's three
standard axioms via Mathlib.
-/

namespace InfiniteDimOperational

open scoped BigOperators ENNReal
open MeasureTheory Filter

/-! ## Section 1: Poincaré Recurrence for Finite-Measure-Preserving Maps -/

/-- **Poincaré Recurrence (`poincare_recurrence_ae`):**
For any measure-preserving map `T` on a finite measure space `(α, μ)` and measurable `A`,
`μ`-almost every point of `A` visits `A` infinitely many times under iteration of `T`. -/
theorem poincare_recurrence_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {T : α → α}
    (hmp : MeasurePreserving T μ μ) {A : Set α} (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ, x ∈ A → ∃ᶠ n in Filter.atTop, T^[n] x ∈ A :=
  hmp.conservative.ae_mem_imp_frequently_image_mem hA.nullMeasurableSet

/-! ## Section 2: Kac's Return-Time Lemma & Ergodic Equality -/

/-- First-hitting sets `R_k` outside `A`: `R_0 = A` and `R_{k+1} = Aᶜ ∩ T ⁻¹' R_k`. -/
def kac_hittingSet {α : Type*} (A : Set α) (T : α → α) : ℕ → Set α
  | 0 => A
  | k + 1 => Aᶜ ∩ T ⁻¹' kac_hittingSet A T k

/-- Exact first-return level sets `A_n` within `A`: `A_0 = ∅` and `A_{k+1} = A ∩ T ⁻¹' R_k`. -/
def kac_returnLevel {α : Type*} (A : Set α) (T : α → α) : ℕ → Set α
  | 0 => ∅
  | k + 1 => A ∩ T ⁻¹' kac_hittingSet A T k

/-- Swept forward-preimage union `⋃ n : ℕ, T^[n] ⁻¹' A` of points eventually reaching `A`. -/
def kac_sweptSet {α : Type*} (A : Set α) (T : α → α) : Set α :=
  ⋃ n : ℕ, T^[n] ⁻¹' A

theorem kac_hittingSet_measurable {α : Type*} [MeasurableSpace α]
    {A : Set α} {T : α → α} (hA : MeasurableSet A) (hT : Measurable T) :
    ∀ k : ℕ, MeasurableSet (kac_hittingSet A T k)
  | 0 => hA
  | k + 1 => hA.compl.inter ((kac_hittingSet_measurable hA hT k).preimage hT)

theorem kac_returnLevel_measurable {α : Type*} [MeasurableSpace α]
    {A : Set α} {T : α → α} (hA : MeasurableSet A) (hT : Measurable T) :
    ∀ n : ℕ, MeasurableSet (kac_returnLevel A T n)
  | 0 => MeasurableSet.empty
  | k + 1 => hA.inter ((kac_hittingSet_measurable hA hT k).preimage hT)

theorem kac_sweptSet_measurable {α : Type*} [MeasurableSpace α]
    {A : Set α} {T : α → α} (hA : MeasurableSet A) (hT : Measurable T) :
    MeasurableSet (kac_sweptSet A T) :=
  MeasurableSet.iUnion fun n => hA.preimage (hT.iterate n)

theorem kac_hittingSet_mem_iff {α : Type*} (A : Set α) (T : α → α) :
    ∀ (k : ℕ) (x : α), x ∈ kac_hittingSet A T k ↔ (∀ j < k, T^[j] x ∉ A) ∧ T^[k] x ∈ A
  | 0, x => by simp [kac_hittingSet]
  | k + 1, x => by
    have ih := kac_hittingSet_mem_iff A T k (T x)
    simp only [kac_hittingSet, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage]
    rw [ih]
    constructor
    · rintro ⟨hxA, hRest, hHit⟩
      refine ⟨fun j hj => ?_, by simpa [Function.iterate_succ_apply] using hHit⟩
      cases j with
      | zero => exact hxA
      | succ j' =>
        simpa [Function.iterate_succ_apply] using hRest j' (Nat.succ_lt_succ_iff.mp hj)
    · rintro ⟨hPrev, hHit⟩
      refine ⟨by simpa using hPrev 0 (Nat.zero_lt_succ k), fun j hj => ?_, ?_⟩
      · simpa [Function.iterate_succ_apply] using hPrev (j + 1) (Nat.succ_lt_succ_iff.mpr hj)
      · simpa [Function.iterate_succ_apply] using hHit

theorem kac_hittingSet_pairwise_disjoint {α : Type*} (A : Set α) (T : α → α) :
    Pairwise fun j k => Disjoint (kac_hittingSet A T j) (kac_hittingSet A T k) := by
  intro j k hne
  rcases Nat.lt_or_gt_of_ne hne with hjk | hkj
  · refine Set.disjoint_left.mpr fun x hxj hxk => ?_
    have hj := (kac_hittingSet_mem_iff A T j x).mp hxj
    have hk := (kac_hittingSet_mem_iff A T k x).mp hxk
    exact hk.1 j hjk hj.2
  · refine Set.disjoint_left.mpr fun x hxj hxk => ?_
    have hj := (kac_hittingSet_mem_iff A T j x).mp hxj
    have hk := (kac_hittingSet_mem_iff A T k x).mp hxk
    exact hj.1 k hkj hk.2

theorem kac_iUnion_hittingSet_eq_swept {α : Type*} (A : Set α) (T : α → α) :
    (⋃ k : ℕ, kac_hittingSet A T k) = kac_sweptSet A T := by
  classical
  ext x
  simp only [Set.mem_iUnion, kac_sweptSet, Set.mem_preimage]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, ((kac_hittingSet_mem_iff A T k x).mp hk).2⟩
  · intro hEx
    let k : ℕ := Nat.find hEx
    refine ⟨k, (kac_hittingSet_mem_iff A T k x).mpr ⟨?_, Nat.find_spec hEx⟩⟩
    intro j hj
    exact Nat.find_min hEx hj

theorem kac_preimage_hittingSet_eq {α : Type*} (A : Set α) (T : α → α) (k : ℕ) :
    T ⁻¹' kac_hittingSet A T k = kac_hittingSet A T (k + 1) ∪ kac_returnLevel A T (k + 1) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_union, kac_hittingSet, kac_returnLevel,
    Set.mem_inter_iff, Set.mem_compl_iff]
  tauto

theorem kac_hittingSet_disjoint_returnLevel {α : Type*} (A : Set α) (T : α → α) (k : ℕ) :
    Disjoint (kac_hittingSet A T (k + 1)) (kac_returnLevel A T (k + 1)) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 => hx1.1 hx2.1

theorem kac_measure_hittingSet_succ {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {T : α → α} (hmp : MeasurePreserving T μ μ)
    {A : Set α} (hA : MeasurableSet A) (k : ℕ) :
    μ (kac_hittingSet A T k) = μ (kac_hittingSet A T (k + 1)) + μ (kac_returnLevel A T (k + 1)) := by
  rw [← hmp.measure_preimage (kac_hittingSet_measurable hA hmp.measurable k).nullMeasurableSet,
    kac_preimage_hittingSet_eq,
    measure_union (kac_hittingSet_disjoint_returnLevel A T k)
      (kac_returnLevel_measurable hA hmp.measurable (k + 1))]

theorem kac_measure_hittingSet_tendsto_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {T : α → α}
    (hmp : MeasurePreserving T μ μ) {A : Set α} (hA : MeasurableSet A) :
    Filter.Tendsto (fun k : ℕ => μ (kac_hittingSet A T k)) Filter.atTop (nhds 0) := by
  have hSumEq : ∑' k : ℕ, μ (kac_hittingSet A T k) = μ (⋃ k : ℕ, kac_hittingSet A T k) :=
    (measure_iUnion (kac_hittingSet_pairwise_disjoint A T)
      (kac_hittingSet_measurable hA hmp.measurable)).symm
  have hNeTop : ∑' k : ℕ, μ (kac_hittingSet A T k) ≠ ∞ := by
    rw [hSumEq]
    exact measure_ne_top μ _
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hNeTop

theorem kac_measure_hittingSet_eq_tsum {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {T : α → α}
    (hmp : MeasurePreserving T μ μ) {A : Set α} (hA : MeasurableSet A) (n : ℕ) :
    μ (kac_hittingSet A T n) = ∑' k : ℕ, μ (kac_returnLevel A T (n + k + 1)) := by
  have hFin : ∀ M : ℕ,
      μ (kac_hittingSet A T n) =
        (∑ k ∈ Finset.range M, μ (kac_returnLevel A T (n + k + 1))) +
          μ (kac_hittingSet A T (n + M)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, kac_measure_hittingSet_succ hmp hA (n + M),
        show n + M + 1 = n + (M + 1) by omega,
        add_comm (μ (kac_hittingSet A T (n + (M + 1)))) (μ (kac_returnLevel A T (n + (M + 1)))),
        ← add_assoc]
  have hLim : Filter.Tendsto
      (fun M : ℕ => (∑ k ∈ Finset.range M, μ (kac_returnLevel A T (n + k + 1))) +
        μ (kac_hittingSet A T (n + M)))
      Filter.atTop (nhds ((∑' k : ℕ, μ (kac_returnLevel A T (n + k + 1))) + 0)) := by
    refine (ENNReal.tendsto_nat_tsum _).add ?_
    simpa only [Nat.add_comm] using
      (kac_measure_hittingSet_tendsto_zero hmp hA).comp (Filter.tendsto_add_atTop_nat n)
  rw [add_zero] at hLim
  have hConst : Filter.Tendsto (fun _ : ℕ => μ (kac_hittingSet A T n))
      Filter.atTop (nhds (μ (kac_hittingSet A T n))) := tendsto_const_nhds
  have hFun : (fun _ : ℕ => μ (kac_hittingSet A T n)) =
      (fun M : ℕ => (∑ k ∈ Finset.range M, μ (kac_returnLevel A T (n + k + 1))) +
        μ (kac_hittingSet A T (n + M))) := funext hFin
  rw [hFun] at hConst
  exact tendsto_nhds_unique hConst hLim

/-- **Kac Return-Time Sum Identity (`kac_return_time_sum_eq_swept`):**
For any finite-measure-preserving map `T` and measurable `A`,
`∑' n, n * μ (kac_returnLevel A T n) = μ (kac_sweptSet A T)`. -/
theorem kac_return_time_sum_eq_swept {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {T : α → α}
    (hmp : MeasurePreserving T μ μ) {A : Set α} (hA : MeasurableSet A) :
    ∑' n : ℕ, (n : ℝ≥0∞) * μ (kac_returnLevel A T n) = μ (kac_sweptSet A T) := by
  let g : ℕ → ℕ → ℝ≥0∞ := fun n j => if n < j then μ (kac_returnLevel A T j) else 0
  have hg_row : ∀ n : ℕ, ∑' j : ℕ, g n j = ∑' k : ℕ, μ (kac_returnLevel A T (n + k + 1)) := by
    intro n
    have hLim1 : Filter.Tendsto (fun M : ℕ => ∑ j ∈ Finset.range (M + (n + 1)), g n j)
        Filter.atTop (nhds (∑' j : ℕ, g n j)) :=
      (ENNReal.tendsto_nat_tsum _).comp (Filter.tendsto_add_atTop_nat (n + 1))
    have hLim2 : Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, μ (kac_returnLevel A T (n + k + 1)))
        Filter.atTop (nhds (∑' k : ℕ, μ (kac_returnLevel A T (n + k + 1)))) :=
      ENNReal.tendsto_nat_tsum _
    have hFun : (fun M : ℕ => ∑ j ∈ Finset.range (M + (n + 1)), g n j) =
        (fun M : ℕ => ∑ k ∈ Finset.range M, μ (kac_returnLevel A T (n + k + 1))) := by
      funext M
      rw [Nat.add_comm M (n + 1), Finset.sum_range_add]
      have hZero : ∑ j ∈ Finset.range (n + 1), g n j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj_lt : j < n + 1 := Finset.mem_range.mp hj
        have hnj : ¬ n < j := by omega
        dsimp only [g]
        rw [if_neg hnj]
      rw [hZero, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hlt : n < n + 1 + k := by omega
      dsimp only [g]
      rw [if_pos hlt, Nat.add_right_comm]
    rw [hFun] at hLim1
    exact tendsto_nhds_unique hLim1 hLim2
  have hg_col : ∀ j : ℕ, ∑' n : ℕ, g n j = (j : ℝ≥0∞) * μ (kac_returnLevel A T j) := by
    intro j
    have hSum : ∑' n : ℕ, g n j = ∑ n ∈ Finset.range j, g n j := by
      refine tsum_eq_sum fun n hn => ?_
      rw [Finset.mem_range] at hn
      simp [g, hn]
    rw [hSum]
    calc
      ∑ n ∈ Finset.range j, g n j = ∑ _n ∈ Finset.range j, μ (kac_returnLevel A T j) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        simp [g, Finset.mem_range.mp hn]
      _ = (j : ℝ≥0∞) * μ (kac_returnLevel A T j) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  calc
    ∑' n : ℕ, (n : ℝ≥0∞) * μ (kac_returnLevel A T n) = ∑' j : ℕ, ∑' n : ℕ, g n j := by
      refine tsum_congr fun j => (hg_col j).symm
    _ = ∑' n : ℕ, ∑' j : ℕ, g n j := ENNReal.tsum_comm
    _ = ∑' n : ℕ, ∑' k : ℕ, μ (kac_returnLevel A T (n + k + 1)) := by
      refine tsum_congr fun n => hg_row n
    _ = ∑' n : ℕ, μ (kac_hittingSet A T n) := by
      refine tsum_congr fun n => (kac_measure_hittingSet_eq_tsum hmp hA n).symm
    _ = μ (⋃ n : ℕ, kac_hittingSet A T n) :=
      (measure_iUnion (kac_hittingSet_pairwise_disjoint A T)
        (kac_hittingSet_measurable hA hmp.measurable)).symm
    _ = μ (kac_sweptSet A T) := by rw [kac_iUnion_hittingSet_eq_swept]

/-- **Kac Inequality (`kac_return_time_le_univ`):**
For any finite-measure-preserving map `T`, `∑' n, n * μ (kac_returnLevel A T n) ≤ μ Set.univ`. -/
theorem kac_return_time_le_univ {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {T : α → α}
    (hmp : MeasurePreserving T μ μ) {A : Set α} (hA : MeasurableSet A) :
    ∑' n : ℕ, (n : ℝ≥0∞) * μ (kac_returnLevel A T n) ≤ μ Set.univ := by
  rw [kac_return_time_sum_eq_swept hmp hA]
  exact measure_mono (Set.subset_univ _)

/-- **Kac's Ergodic Return-Time Theorem (`kac_ergodic_return_time_eq_univ`):**
When `T` is ergodic with respect to a finite measure `μ` and `0 < μ A`, the expected return
sum equals the full measure of the space: `∑' n, n * μ (kac_returnLevel A T n) = μ Set.univ`. -/
theorem kac_ergodic_return_time_eq_univ {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {T : α → α}
    (hErg : Ergodic T μ) {A : Set α} (hA : MeasurableSet A) (hA_pos : 0 < μ A) :
    ∑' n : ℕ, (n : ℝ≥0∞) * μ (kac_returnLevel A T n) = μ Set.univ := by
  rw [kac_return_time_sum_eq_swept hErg.toMeasurePreserving hA]
  have hSm : MeasurableSet (kac_sweptSet A T) :=
    kac_sweptSet_measurable hA hErg.toMeasurePreserving.measurable
  have hPre : T ⁻¹' kac_sweptSet A T ⊆ kac_sweptSet A T := by
    intro x hx
    simp only [Set.mem_preimage, kac_sweptSet, Set.mem_iUnion] at hx ⊢
    obtain ⟨n, hn⟩ := hx
    exact ⟨n + 1, by simpa [Function.iterate_succ_apply] using hn⟩
  rcases hErg.ae_empty_or_univ_of_preimage_ae_le hSm.nullMeasurableSet hPre.eventuallyLE with
    hEmpty | hUniv
  · have hZero : μ (kac_sweptSet A T) = 0 := by
      simpa using measure_congr hEmpty
    have hSub : A ⊆ kac_sweptSet A T := by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨0, by simpa using hx⟩
    have hLe : μ A ≤ 0 := (measure_mono hSub).trans hZero.le
    exact absurd hA_pos (not_lt_of_ge hLe)
  · exact measure_congr hUniv

/-! ## Section 3: Infinite-Measure Sharpness Wall -/

/-- The counting measure on `ℤ` is not finite. -/
theorem poincare_count_int_infinite : ¬ IsFiniteMeasure (Measure.count : Measure ℤ) := by
  intro hFin
  have hLt : (Measure.count : Measure ℤ) Set.univ < ⊤ := hFin.measure_univ_lt_top
  have hFinSet : (Set.univ : Set ℤ).Finite := Measure.count_apply_lt_top.mp hLt
  exact Set.infinite_univ hFinSet

/-- **Infinite-Measure Sharpness Wall (`poincare_infinite_measure_shift_wall`):**
The shift `T z = z + 1` on `ℤ` preserves the infinite counting measure `Measure.count`,
`A = {0}` has positive measure `1`, yet `0` never returns to `{0}` for any `n ≥ 1`, refuting
almost-everywhere recurrence when `[IsFiniteMeasure μ]` is dropped. -/
theorem poincare_infinite_measure_shift_wall :
    let T : ℤ → ℤ := fun z => z + 1
    let μ : Measure ℤ := Measure.count
    let A : Set ℤ := ({0} : Set ℤ)
    MeasurePreserving T μ μ ∧
    0 < μ A ∧
    ¬ (∀ᵐ z ∂μ, z ∈ A → ∃ᶠ n in Filter.atTop, T^[n] z ∈ A) := by
  intro T μ A
  have hmp : MeasurePreserving T μ μ := by
    refine ⟨measurable_from_top, ?_⟩
    ext s hs
    rw [Measure.map_apply measurable_from_top hs]
    have hPre : T ⁻¹' s = (fun z : ℤ => z - 1) '' s := by
      ext z
      simp only [Set.mem_preimage, Set.mem_image, T]
      constructor
      · intro hz
        exact ⟨z + 1, hz, by omega⟩
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
    have hInj : Function.Injective (fun z : ℤ => z - 1) := fun a b h => by
      dsimp only at h
      omega
    rw [hPre, Measure.count_injective_image hInj s]
  have hPos : 0 < μ A := by
    dsimp only [μ, A]
    rw [Measure.count_singleton]
    exact zero_lt_one
  have hIter : ∀ (n : ℕ) (z : ℤ), T^[n] z = z + (n : ℤ) := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply', ih z]
      dsimp only [T]
      omega
  have hNotRec : ¬ (∀ᵐ z ∂μ, z ∈ A → ∃ᶠ n in Filter.atTop, T^[n] z ∈ A) := by
    intro hAE
    have hAll := Measure.ae_count_iff.mp hAE
    have hFreq := hAll 0 (by simp [A])
    obtain ⟨n, hn_ge, hn_mem⟩ := (Filter.frequently_atTop.mp hFreq) 1
    rw [hIter n 0] at hn_mem
    simp only [A, Set.mem_singleton_iff, zero_add] at hn_mem
    omega
  exact ⟨hmp, hPos, hNotRec⟩

/-! ## Section 4: `freeTailRule` Ultrafilter Equivalence -/

/-- A functional `f : (C → Bool) → Bool` is changed by no single coordinate if flipping or
modifying any single coordinate `c : C` leaves `f` invariant. -/
def ChangedByNoSingle (C : Type*) (f : (C → Bool) → Bool) : Prop :=
  ∀ (c : C) (x y : C → Bool), (∀ d : C, d ≠ c → x d = y d) → f x = f y

/-- **Finite-Domain Tail Constancy (`ultrafilterTail_finite_forces_constant`):**
On any finite coordinate domain `C`, every `ChangedByNoSingle C f` functional is constant. -/
theorem ultrafilterTail_finite_forces_constant (C : Type*) [Finite C]
    (f : (C → Bool) → Bool) (hf : ChangedByNoSingle C f) (x y : C → Bool) :
    f x = f y := by
  classical
  letI : Fintype C := Fintype.ofFinite C
  suffices h : ∀ (S : Finset C) (z : C → Bool),
      (∀ d : C, d ∉ S → z d = y d) → f z = f y from
    h Finset.univ x (fun d hd => absurd (Finset.mem_univ d) hd)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro z hz
    have hEq : z = y := funext fun d => hz d (by simp)
    rw [hEq]
  | @insert c S hc ih =>
    intro z hz
    let z' : C → Bool := Function.update z c (y c)
    have hStep : f z = f z' := hf c z z' (fun d hdc => by simp [z', hdc])
    have hz' : ∀ d : C, d ∉ S → z' d = y d := by
      intro d hd
      by_cases hdc : d = c
      · subst hdc; simp [z']
      · simp only [z', Function.update_of_ne hdc]
        exact hz d (by simp [hdc, hd])
    exact hStep.trans (ih z' hz')

/-- **`freeTailRule` Ultrafilter Equivalence (`ultrafilterTail_nonconstant_iff_infinite`):**
There exists a non-constant `ChangedByNoSingle C f` functional on `C → Bool` if and only if
`Infinite C`, constructed in the backward direction from `Ultrafilter.exists_le Filter.cofinite`. -/
theorem ultrafilterTail_nonconstant_iff_infinite (C : Type*) :
    (∃ f : (C → Bool) → Bool, ChangedByNoSingle C f ∧ ∃ x y, f x ≠ f y) ↔ Infinite C := by
  classical
  constructor
  · rintro ⟨f, hf, x, y, hne⟩
    rw [← not_finite_iff_infinite]
    intro hFin
    exact hne (ultrafilterTail_finite_forces_constant C f hf x y)
  · intro hInf
    haveI : Infinite C := hInf
    obtain ⟨U, hU⟩ := Ultrafilter.exists_le (Filter.cofinite : Filter C)
    let f : (C → Bool) → Bool := fun x => if { c : C | x c = true } ∈ U then true else false
    refine ⟨f, ?_, fun _ => true, fun _ => false, ?_⟩
    · intro c x y hAgree
      have hc_mem : ({c}ᶜ : Set C) ∈ (U : Filter C) :=
        hU (Filter.mem_cofinite.mpr (by simp only [compl_compl]; exact Set.finite_singleton c))
      have hIff : { d : C | x d = true } ∈ U ↔ { d : C | y d = true } ∈ U := by
        constructor
        · intro hx
          refine Filter.mem_of_superset (Filter.inter_mem hx hc_mem) ?_
          rintro d ⟨hxd, hdc⟩
          have hdc' : d ≠ c := by simpa using hdc
          change y d = true
          rw [← hAgree d hdc']
          exact hxd
        · intro hy
          refine Filter.mem_of_superset (Filter.inter_mem hy hc_mem) ?_
          rintro d ⟨hyd, hdc⟩
          have hdc' : d ≠ c := by simpa using hdc
          change x d = true
          rw [hAgree d hdc']
          exact hyd
      dsimp only [f]
      by_cases hx : { d : C | x d = true } ∈ U
      · simp [hx, hIff.mp hx]
      · simp [hx, mt hIff.mpr hx]
    · have hTrue : { d : C | (fun _ : C => true) d = true } ∈ U := by
        rw [show { d : C | (fun _ : C => true) d = true } = Set.univ from by ext; simp]
        exact U.univ_mem
      have hFalse : { d : C | (fun _ : C => false) d = true } ∉ U := by
        rw [show { d : C | (fun _ : C => false) d = true } = ∅ from by ext; simp]
        exact U.empty_notMem
      dsimp only [f]
      rw [if_pos hTrue, if_neg hFalse]
      decide

end InfiniteDimOperational
