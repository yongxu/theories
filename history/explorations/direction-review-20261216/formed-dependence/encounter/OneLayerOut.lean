import WhatBothStillMiss
import MakingAnotherWay

/-! On these two paths the first extra witness need not be
selected beforehand. Either existing support suffices. In this
particular world the extra layer also covers every *single* next
attempt, not just the exhibited two. -/
namespace Composite.Ties.Return.Gap
open Finset Equiv Composite.Possibility.Four Interval

def asked (s : Scene G) (k : G) := child (X,J) ∈ near (asScene (net s)) {k}
instance (s : Scene G) (k : G) : Decidable (asked s k) := by unfold asked;infer_instance

theorem alive_made : Made alive :=
  legal.1.2.2 ▸ (show Made s₄ from setup.2 ▸ from_empty _ _).after other

theorem one_more :
    U ∈ reach alive (X,J) 1 ∧ L ∈ reach alive (X,J) 1 ∧
    asked afterA U ∧ asked afterA L ∧ ¬asked vacant U ∧ ¬asked vacant L ∧
    ¬Visible (asScene (net afterA)) (X,J) ∧ Visible (asScene (net vacant)) (X,J) := by
  repeat' first | apply And.intro | decide

theorem all_same_range :
    ¬Covered alive (X,J) 0 ∧ Covered alive (X,J) 1 := by
  refine ⟨fun m => (show ¬among other (reach alive (X,J) 0) by unfold among;decide)
     (m other legal.2.1.1 (by decide)),covered_iff.mpr ?_⟩
  have n : outside alive (X,J) 1 = ∅ := by decide
  rw [n]; simp [noPair]

theorem radius_needed :
    (¬ ∃ yes, AccurateHere alive (X,J) 0 yes) ∧
     AccurateHere alive (X,J) 1 (tryIfMissing (X,J)) := by
  have h : enabled alive.here X J := by decide
  have v : child (X,J) ∉ alive.here := by decide
  exact ⟨fun t => all_same_range.1 ((exact_range alive_made h v).mp t),
    Covered.suffices alive_made h v all_same_range.2⟩

theorem now_decidable :
    tryIfMissing (X,J) (atRange afterA (X,J) 1) = false ∧
    tryIfMissing (X,J) (atRange vacant (X,J) 1) = true := by
  have a : nextOrNow alive afterA := .inr ⟨other,legal.2.1.2.2.symm⟩
  have b : nextOrNow alive vacant := .inr ⟨aside,later_events.1.2.2.symm⟩
  have p := radius_needed.2 _ a opposite.1
  have q := radius_needed.2 _ b opposite.2.1
  rw [show child (X,J) = T by decide] at p q
  exact ⟨Bool.eq_false_iff.mpr (fun t => opposite.2.2.2.2.1 (p.mp t)),
    q.mpr opposite.2.2.2.2.2⟩

end Composite.Ties.Return.Gap
