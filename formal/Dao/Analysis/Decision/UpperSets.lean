import Dao.Analysis.Probability.Divergences
import Mathlib.Data.Set.Card
import Mathlib.Order.UpperLower.Basic

/-!
# Comparing two laws when only an order on outcomes is fixed

**Main theorem.** `expectLeIff`: every monotone real evaluation has weakly larger expectation under `ν` than under `μ` iff every upper set carries weakly larger probability mass under `ν`.

We use the same evaluation on the two laws but need not agree on its scale
or on how to compare incomparable outcomes. An upper set is an event that
persists under improvement. Its probability loss witnesses the worst loss
over all monotone evaluations in the unit interval.

Which comparisons to require, and whether the two laws describe the relevant
consequences, remain inputs to this test.
-/

namespace Dao.Analysis.Decision.UpperSets

open Dao.Analysis.Probability.Divergences
open Classical

variable {α : Type*} [Fintype α]

noncomputable def expect (μ : FinDist α) (f : α → ℝ) : ℝ :=
  ∑ x, μ.w x * f x

noncomputable def mass (μ : FinDist α) (U : Set α) : ℝ :=
  ∑ x, if x ∈ U then μ.w x else 0

private theorem expectAddEvent (μ : FinDist α) (f : α → ℝ) (U : Set α) (c : ℝ) :
    expect μ (fun x => f x + U.indicator (fun _ => c) x) = expect μ f + c * mass μ U := by
  unfold expect mass
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ U <;> simp [hx, add_mul, mul_comm]

theorem expectIndicator (μ : FinDist α) (U : Set α) :
    expect μ (U.indicator (fun _ => 1)) = mass μ U := by
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ U <;> simp [hx]

/-- If no comparisons at all are required of evaluations, even weak
improvement for every evaluation forces identical laws. -/
theorem unrestrictedIff (μ ν : FinDist α) :
    (∀ f : α → ℝ, expect μ f ≤ expect ν f) ↔ μ = ν := by
  refine ⟨fun h => ?_, fun e _ => le_of_eq (by rw [e])⟩
  have hw (a : α) : μ.w a ≤ ν.w a := by
    simpa [expect] using h (fun x => if x = a then 1 else 0)
  exact FinDist.ext fun a => (Finset.sum_eq_sum_iff_of_le (fun x _ => hw x)).mp
    (μ.sumEqOne.trans ν.sumEqOne.symm) a (Finset.mem_univ a)

section Preorder

variable [Preorder α]

omit [Fintype α] in
private theorem eventMono {U : Set α} (hU : IsUpperSet U) {c : ℝ} (hc : 0 ≤ c) :
    Monotone (U.indicator (fun _ => c)) := by
  intro x y hxy
  by_cases hx : x ∈ U
  · simp [hx, hU hxy hx]
  · by_cases hy : y ∈ U <;> simp [hx, hy, hc]

/-- Peel off the highest remaining level of the evaluation. Its increment
multiplies the probability of the upper set at that level. -/
private theorem levelBound (μ ν : FinDist α) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ U, IsUpperSet U → mass μ U - mass ν U ≤ ε)
    (a b : ℝ) (s : Finset ℝ) (hab : a ≤ b) (hs : ∀ t ∈ s, t ∈ Set.Icc a b)
    (f : α → ℝ) (hf : Monotone f) (hr : ∀ x, f x ∈ insert a s) :
    expect μ f - expect ν f ≤ (b - a) * ε := by
  induction s using Finset.induction_on_max generalizing b f with
  | empty =>
    have he : f = fun _ => a := funext fun x => by simpa using hr x
    rw [he]
    simp only [expect, ← Finset.sum_mul, μ.sumEqOne, ν.sumEqOne, sub_self]
    exact mul_nonneg (sub_nonneg.mpr hab) hε
  | insert c s htop ih =>
    have hc := hs c (Finset.mem_insert_self _ _)
    let t := insert a s
    have ht : t.Nonempty := ⟨a, Finset.mem_insert_self _ _⟩
    let d := t.max' ht
    have hd : d ∈ t := t.max'_mem ht
    have hdc : d ≤ c := by
      rcases Finset.mem_insert.mp hd with he | hm
      · exact he.le.trans hc.1
      · exact (htop d hm).le
    let g := fun x => min (f x) d
    let U := {x | c ≤ f x}
    have hU : IsUpperSet U := fun _ _ hxy hx => le_trans hx (hf hxy)
    have hstep : ∀ x, g x ∈ t ∧ f x = g x + U.indicator (fun _ => c - d) x := by
      intro x
      have hx : f x ∈ insert c t := by simpa [t, Finset.insert_comm a c] using hr x
      rcases Finset.mem_insert.mp hx with he | hm
      · simp [g, U, he, min_eq_right hdc, hd]
      · have hle : f x ≤ d := t.le_max' _ hm
        have hzero : U.indicator (fun _ => c - d) x = 0 := by
          by_cases hx : x ∈ U
          · rw [Set.indicator_of_mem hx]
            exact sub_eq_zero.mpr (le_antisymm (le_trans hx hle) hdc)
          · exact Set.indicator_of_notMem hx _
        simp [g, min_eq_left hle, hm, hzero]
    have hprev := ih d (t.le_max' a (Finset.mem_insert_self _ _))
      (fun r hr => ⟨(hs r (Finset.mem_insert_of_mem hr)).1,
        t.le_max' _ (Finset.mem_insert_of_mem hr)⟩) g
      (fun _ _ hxy => min_le_min (hf hxy) le_rfl) (fun x => (hstep x).1)
    rw [show f = _ from funext fun x => (hstep x).2,
      expectAddEvent μ g U (c - d), expectAddEvent ν g U (c - d)]
    linarith only [hprev, mul_le_mul_of_nonneg_left (h U hU) (sub_nonneg.mpr hdc),
      mul_le_mul_of_nonneg_right hc.2 hε]

/-- Finite first-order stochastic dominance. The order can leave outcomes
incomparable. A monotone evaluation may assign them different values. -/
theorem expectLeIff (μ ν : FinDist α) :
    (∀ f : α → ℝ, Monotone f → expect μ f ≤ expect ν f) ↔
    ∀ U, IsUpperSet U → mass μ U ≤ mass ν U := by
  constructor
  · intro h U hU
    simpa only [expectIndicator] using h _ (eventMono hU zero_le_one)
  · intro h f hf
    let s := insert 0 (Finset.univ.image f)
    have hs : s.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
    have hb := levelBound μ ν le_rfl (fun U hU => sub_nonpos.mpr (h U hU))
      (s.min' hs) (s.max' hs) s (s.min'_le_max' hs)
      (fun r hr => ⟨s.min'_le _ hr, s.le_max' _ hr⟩) f hf
      (fun x => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ x))))
    simpa using hb

/-- An upper set attains the largest expected loss over monotone evaluations
with values in the unit interval. Its own indicator is such an evaluation. -/
theorem worstLoss (μ ν : FinDist α) :
    ∃ U, IsUpperSet U ∧ IsGreatest
      {d : ℝ | ∃ f : α → ℝ, Monotone f ∧ (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
        d = expect μ f - expect ν f} (mass μ U - mass ν U) := by
  obtain ⟨U, hU, hmax⟩ := Set.exists_max_image {V : Set α | IsUpperSet V}
    (fun V => mass μ V - mass ν V) (Set.toFinite _) ⟨∅, isUpperSet_empty⟩
  have hε : 0 ≤ mass μ U - mass ν U := by
    simpa [mass] using hmax ∅ isUpperSet_empty
  refine ⟨U, hU, ⟨_, eventMono hU zero_le_one, ?_, ?_⟩, ?_⟩
  · intro x
    by_cases hx : x ∈ U <;> simp [hx]
  · rw [expectIndicator, expectIndicator]
  rintro _ ⟨f, hf, hr, rfl⟩
  have hb := levelBound μ ν hε hmax 0 1 (Finset.univ.image f) zero_le_one
    (fun _ ht => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht; exact hr x)
    f hf (fun x => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
  simpa using hb

end Preorder

variable [PartialOrder α]

/-- A strictly monotone evaluation leaves room to raise any one outcome
until its first strictly better successor ties it. -/
private theorem raiseAt (f : α → ℝ) (hf : StrictMono f) (a : α) :
    ∃ c : ℝ, 0 < c ∧ Monotone (fun x => f x + ({a} : Set α).indicator (fun _ => c) x) := by
  have room : ∃ c : ℝ, 0 < c ∧ ∀ y, a < y → f a + c ≤ f y := by
    by_cases hn : (Set.Ioi a).Nonempty
    · obtain ⟨b, hb, hmin⟩ := Set.exists_min_image _ f (Set.toFinite _) hn
      exact ⟨f b - f a, sub_pos.mpr (hf hb), fun y hy => by simpa using hmin y hy⟩
    · exact ⟨1, zero_lt_one, fun y hy => (hn ⟨y, hy⟩).elim⟩
  obtain ⟨c, hc, hroom⟩ := room
  refine ⟨c, hc, fun x y hxy => ?_⟩
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  by_cases hx : x = a
  · subst x
    simpa [hlt.ne'] using hroom y hlt
  · by_cases hy : y = a
    · subst y
      simpa [hx] using (hf hlt).le.trans (le_add_of_nonneg_right hc.le)
    · simpa [hx, hy] using (hf hlt).le

/-- All strictly monotone evaluations improve strictly exactly when every
upper set retains at least its old probability and the laws differ.
Strictness pertains to pairs ordered by the given partial order. -/
theorem expectLtIff (μ ν : FinDist α) :
    (∀ f : α → ℝ, StrictMono f → expect μ f < expect ν f) ↔
    (∀ U, IsUpperSet U → mass μ U ≤ mass ν U) ∧ μ ≠ ν := by
  constructor
  · intro h
    -- A strictly monotone test exists even when some outcomes are incomparable.
    let r := fun x : α => ((Set.Iic x).ncard : ℝ)
    have hr : StrictMono r := fun _ _ hxy =>
      Nat.cast_lt.mpr (Set.ncard_lt_ncard (Set.Iic_ssubset_Iic.mpr hxy))
    have hgain := h r hr
    refine ⟨?_, fun he => (ne_of_lt hgain) (by rw [he])⟩
    intro U hU
    by_contra! hlose
    -- If an upper event lost mass, an extra reward there could erase the gain.
    let c := (expect ν r - expect μ r) / (mass μ U - mass ν U)
    have hc : 0 < c := div_pos (sub_pos.mpr hgain) (sub_pos.mpr hlose)
    have htest := h (fun x => r x + U.indicator (fun _ => c) x)
      (fun _ _ hxy => add_lt_add_of_lt_of_le (hr hxy) (eventMono hU hc.le hxy.le))
    rw [expectAddEvent μ r U c, expectAddEvent ν r U c] at htest
    have he : c * (mass μ U - mass ν U) = expect ν r - expect μ r :=
      div_mul_cancel₀ _ (sub_pos.mpr hlose).ne'
    linarith only [he, htest]
  · rintro ⟨h, hne⟩ f hf
    have hweak := (expectLeIff μ ν).mpr h
    by_contra! hrev
    -- A tie would imply pointwise domination, hence equality of the two laws.
    have hw (x : α) : μ.w x ≤ ν.w x := by
      obtain ⟨c, hc, hg⟩ := raiseAt f hf x
      have he := hweak _ hg
      rw [expectAddEvent μ f {x} c, expectAddEvent ν f {x} c] at he
      simp [mass] at he
      apply (mul_le_mul_iff_right₀ hc).mp
      linarith only [he, hrev]
    exact hne (FinDist.ext fun x => (Finset.sum_eq_sum_iff_of_le (fun y _ => hw y)).mp
      (μ.sumEqOne.trans ν.sumEqOne.symm) x (Finset.mem_univ x))

end Dao.Analysis.Decision.UpperSets
