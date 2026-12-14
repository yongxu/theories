import GiveWay

/-! Simultaneously raised signs remain separated by at least
one unfinished comparison. One side really has to be present
for the other side to withdraw. -/
set_option autoImplicit false
namespace JointDecision.Arrival.Frame
open Finset
universe u
variable {I : Type u} {f : Frame I} {i j : I} {a : Try I}

theorem alone (ok : f.Safe) (upI : up (f.atSite i) = true) (noI : due (f.atSite i) = ∅)
    (upJ : up (f.atSite j) = true) (noJ : due (f.atSite j) = ∅) : i = j := by
  by_contra ne
  have h := ok.separate i j ne upI upJ
  simp [noI,noJ] at h

variable [DecidableEq I] [Fintype I]

theorem separateAfter (ok : f.Safe) (h : allowed (f.atSite i) a)
    (ne : j ≠ i) (active : up ((move f i a).atSite i) = true) (other : up (f.atSite j) = true) :
    j ∈ due ((move f i a).atSite i) ∨ i ∈ due (f.atSite j) := by
  rw [here] at active ⊢
  cases a with
  | raise => exact .inl (mem_erase.mpr ⟨ne,mem_univ _⟩)
  | yieldTo k =>
    change k ∈ due (f.atSite i) at h
    have old := ok.separate i j ne.symm (owing h) other
    cases b : up (f.atSite k) with
    | true => rw [predicts,b,after,if_pos rfl] at active;contradiction
    | false =>
      have different : j ≠ k := by rintro rfl;rw [other] at b;contradiction
      simpa [predicts,after,b,due,different] using old
  | meet =>
    change f.atSite i = _ at h
    have old := ok.separate i j ne.symm (by rw [h];rfl) other
    simpa [after,due,h] using old
  | act b =>
    change f.atSite i = _ at h
    have old := ok.separate i j ne.symm (by rw [h];rfl) other
    simpa [after,due,h] using old
  | lower => contradiction

theorem canStillAct (ok : f.Safe) (h : allowed (f.atSite i) a) :
    (move f i a).made = true ∨ ∃ j, (move f i a).atSite j ≠ .finished := by
  cases a with
  | raise => exact .inr ⟨i,by simp [after]⟩
  | meet => exact .inr ⟨i,by simp [after]⟩
  | act => exact .inl rfl
  | lower => exact .inl (ok.leaving _ h)
  | yieldTo j =>
    right
    cases b : up (f.atSite j) with
    | false => exact ⟨i,by simp [predicts,after,b]⟩
    | true =>
      have ne : j ≠ i := by rintro rfl;exact ok.distinct _ h
      refine ⟨j,?_⟩
      rw [there ne]
      intro e
      rw [e] at b
      contradiction

theorem remains (ok : f.Safe) (h : allowed (f.atSite i) a) : (move f i a).Safe := by
  constructor
  · intro j
    by_cases ji : j = i
    · subst j
      rw [here]
      have no := ok.distinct i
      cases a with
      | yieldTo k =>
        rw [after]
        split
        · exact notMem_empty _
        exact fun e => no (mem_erase.mp e).2
      | raise => exact notMem_erase _ _
      | meet => exact notMem_empty _
      | act => exact notMem_empty _
      | lower => exact notMem_empty _
    rw [there ji]
    exact ok.distinct _
  · intro j k ne act live
    by_cases ji : j = i
    · subst j
      rw [there ne.symm] at live ⊢
      exact separateAfter ok h ne.symm act live
    rw [there ji] at act ⊢
    by_cases ki : k = i
    · subst k
      exact (separateAfter ok h ne live act).symm
    rw [there ki] at live ⊢
    exact ok.separate _ _ ne act live
  · intro j b hereB
    by_cases ji : j = i
    · subst j
      rw [here] at hereB
      cases a <;> simp [after,predicts] at hereB
      · split at hereB <;> contradiction
      exact hereB.symm
    rw [there ji] at hereB
    have same := ok.heard j b hereB
    cases a <;> try exact same
    change f.atSite i = _ at h
    exact (ji (alone ok (by rw [hereB];rfl) (by rw [hereB];rfl)
      (by rw [h];rfl) (by rw [h];rfl))).elim
  · intro j leave
    by_cases ji : j = i
    · subst j
      rw [here] at leave
      cases a <;> simp [after,move] at leave ⊢
      split at leave <;> contradiction
    rw [there ji] at leave
    have yes := ok.leaving j leave
    cases a <;> simp [move,yes]
  exact canStillAct ok h

end JointDecision.Arrival.Frame
