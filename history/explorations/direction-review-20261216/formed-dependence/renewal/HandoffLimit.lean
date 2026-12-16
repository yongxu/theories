import Four
import Mathlib.Data.Finset.Card

/-! A finite bound on sender exhaustion, including mixed schedules with
arbitrarily many other legal contacts. No further divisions in the plan. -/
namespace Division
open Finset
variable {I K : Type} [Fintype K] [DecidableEq I]

def losses (s : Stock I K) : Plan I → Nat
  | [] => 0
  | (i,j)::L => (if gain (s i) (s j) = 1 then 1 else 0) + losses (pay s i j) L

def issued (s : Stock I K) : Plan I → Stock I K
  | [] => s
  | (i,j)::L => issued (pay s i j) L

variable [Fintype I] {s : Stock I K} {L : Plan I} {i j : I}
open scoped Classical in
noncomputable def activeSet (s : Stock I K) := univ.filter (fun p => s p ≠ fun _ => 0)

theorem pair_size (on : Meets s i j) : 2 ≤ (activeSet s).card := by
  have q : ({i,j} : Finset I) ⊆ activeSet s := by
    intro p h
    simp only [mem_insert,mem_singleton] at h
    rw [activeSet,mem_filter]
    refine ⟨mem_univ _,fun z => ?_⟩
    rcases h with rfl|rfl
    · exact no_meeting z _ on
    · exact no_meeting z _ on.rev
  simpa [card_pair on.1] using card_le_card q

theorem decreases (on : Meets s i j) :
    (if gain (s i) (s j) = 1 then 1 else 0) + (activeSet (pay s i j)).card ≤
    (activeSet s).card := by
  have sub : activeSet (pay s i j) ⊆ activeSet s := by
    intro p h
    rw [activeSet,mem_filter] at h ⊢
    exact ⟨mem_univ _,fun z => h.2 (no_revival z on)⟩
  split
  · next e =>
    have lt : activeSet (pay s i j) ⊂ activeSet s := by
      refine ⟨sub,fun r => ?_⟩
      have a : i ∈ activeSet s := mem_filter.mpr ⟨mem_univ _,fun z => no_meeting z _ on⟩
      exact (mem_filter.mp (r a)).2 ((zero_after_payment on).mpr e)
    have := card_lt_card lt
    omega
  · simpa using card_le_card sub

theorem budget (ok : Allowed s L) :
    losses s L + (activeSet (issued s L)).card ≤ (activeSet s).card := by
  induction L generalizing s with
  | nil => simp [losses,issued]
  | cons p L ih =>
    obtain ⟨i,j⟩ := p
    rw [Allowed] at ok
    rw [losses,issued,add_assoc]
    exact (Nat.add_le_add_left (ih ok.2) _).trans (decreases ok.1)

theorem pending (ok : Allowed s L) (after : Meets (issued s L) i j) :
    losses s L + 2 ≤ (activeSet s).card :=
  (Nat.add_le_add_left (pair_size after) _).trans (budget ok)

theorem finite_losses (ok : Allowed s L) (nonempty : L ≠ []) :
    losses s L + 1 ≤ (activeSet s).card := by
  induction L generalizing s with
  | nil => exact False.elim (nonempty rfl)
  | cons p L ih =>
    obtain ⟨i,j⟩ := p
    rw [Allowed] at ok
    rw [losses,add_assoc]
    by_cases e : L = []
    · subst L
      have size := pair_size ok.1
      rw [losses]
      split <;> omega
    · exact (Nat.add_le_add_left (ih ok.2 e) _).trans (decreases ok.1)

end Division
