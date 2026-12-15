import UnknownPreparation

/-! One additional active partner permits every question in a commuting family. The answering rule needs to address that partner. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Several
variable {k r a b : G} {H : State G}

theorem turnsOutward (lock : blockedBy s s z) (fresh : k ∉ s)
    (act : k*z ≠ z*k) : k*z ∉ s := by
  intro inside
  have m : k*z ∈ actsWith s z := mem_filter.mpr ⟨inside,(stillActive act).1⟩
  rw [← atRisk (Subset.refl _) lock] at m
  obtain ⟨x,hx,e⟩ := mem_image.mp m
  exact fresh (mul_right_cancel e ▸ (mem_filter.mp hx).1)

theorem useNewContact (m : Alternatives s H) (hz : z ∈ H) (old : between s H t)
    (fresh : k ∉ s) (act : k*z ≠ z*k) (on : enabled s a b) (prod : a*b = z) :
    endsAt (insert k t) (insert k t) (insert z (insert k t)) 2 (probeThenMake k z a b) := by
  have outer : k*z ∉ insert k t := by
    intro h
    have here := (mem_insert.mp h).resolve_left (Ne.symm (different act).1)
    exact turnsOutward (m.closes z hz) fresh act ((mem_union.mp (old.2 here)).resolve_right
      (fun inH => (stillActive act).1 (m.parallel _ inH _ hz)))
  have sub : s ⊆ (insert k t).erase z := by
    intro x hx
    exact mem_erase.mpr ⟨fun e => disjoint_left.mp m.apart hx (e.symm ▸ hz),
      mem_insert_of_mem (old.1 hx)⟩
  have h : commonTest ((insert k t).erase z) z k z := by
    refine ⟨fun e => notMem_erase _ _ e.2.1,⟨?_,mem_insert_self ..,act⟩,
      fun e => outer (mem_of_mem_erase e)⟩
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => act (by rw [e]),mem_insert_self ..⟩)
  obtain ⟨l,r⟩ := meetsBoth (notMem_erase _ _) h (enabledMore sub on) prod
  by_cases here : z ∈ insert k t
  · rw [insert_erase here] at r
    rw [insert_eq_of_mem here]
    exact r
  rw [erase_eq_of_notMem here] at l
  exact l

/-- Disjoint preparations without an identifying signal cannot
be pooled, even if none of the extra items are protected. -/
theorem sameContact (out : z ∉ s) (lock : blockedBy s s z)
    (ne : k ≠ z) (ne' : r ≠ z)
    (l : fulfills s (insert k s) z 2 p) (h : fulfills s (insert z (insert k s)) z 2 p)
    (l' : fulfills s (insert r s) z 2 p) (h' : fulfills s (insert z (insert r s)) z 2 p) :
    k = r ∧ k*z ≠ z*k := by
  have mk : z ∉ insert k s := by simp [out,Ne.symm ne]
  have mr : z ∉ insert r s := by simp [out,Ne.symm ne']
  cases p with
  | stop => exact (mk l.1).elim
  | ask x y p q =>
    have one := outsideOriginal mk (subset_insert _ _) lock l h
    have two := outsideOriginal mr (subset_insert _ _) lock l' h'
    have act := (firstIsAProbe mk l.1 h.1).2.2.2
    rcases one with ⟨rfl,m₁,no⟩|⟨rfl,m₁,no⟩
    · have e := (mem_insert.mp m₁).resolve_right no
      subst y
      rcases two with ⟨_,m₂,no'⟩|⟨e,_,_⟩
      · exact ⟨(mem_insert.mp m₂).resolve_right no',act.symm⟩
      exact (ne e).elim
    have e := (mem_insert.mp m₁).resolve_right no
    subst x
    rcases two with ⟨e,_,_⟩|⟨_,m₂,no'⟩
    · exact (ne e).elim
    exact ⟨(mem_insert.mp m₂).resolve_right no',act⟩

end Handoff.Several

end JointDecision.Attempts.Futures
