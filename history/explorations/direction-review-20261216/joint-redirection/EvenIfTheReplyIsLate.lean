import ThreeTimesOfReturn
import WheneverTheSecondActs

/-! The second reply may be delayed. A permutation brings it to the front while preserving the exact ending scene. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

variable {t : Later H}

theorem movedToFront (a : Pending s e t) (ok : Local s l) (used : e ∈ l) :
    ∃ k, l.Perm (e::k) ∧ Local (born s e) k ∧ sceneAfter s l = sceneAfter (born s e) k := by
  induction l generalizing s with
  | nil => contradiction
  | cons f l ih =>
    by_cases eq : f = e
    · subst f
      refine ⟨l,List.Perm.refl _,?_,?_⟩
      · rw [← a.early];exact ok.2
      rw [sceneAfter,a.early]
    obtain ⟨k,p,h,after⟩ :=
      ih (a.pass ok.1 eq) ok.2 ((List.mem_cons.mp used).resolve_left (Ne.symm eq))
    rw [a.commute ok.1 eq] at h after
    exact ⟨f::k,(List.Perm.cons f p).trans (List.Perm.swap _ _ _),
      ⟨(a.after ok.1 eq).1,h⟩,after⟩

theorem usedBeforeEnd (a : Pending s e t) (h : Complete s l) : e ∈ l := by
  by_contra no
  have run := (a.stays l).mpr ((a.delay l).mpr ⟨h.1,no⟩)
  have k := ready_iff.mp (a.silent_end run).2.2.1
  rw [show options (sceneAfter s l) = ∅ from h.2] at k
  exact notMem_empty _ k

theorem asIfFirst (a : Pending s e t) (h : Complete s l) :
    ∃ k, l.Perm (e::k) ∧ Complete (born s e) k ∧ sceneAfter s l = sceneAfter (born s e) k := by
  obtain ⟨k,p,f,eq⟩ := movedToFront a h.1 (usedBeforeEnd a h)
  exact ⟨k,p,⟨f,eq ▸ h.2⟩,eq⟩

theorem fromFirst (a : Pending s e t) (h : Complete s l) (x : H) :
    (l.map child).count x = visits (born s e) x + if child e = x then 1 else 0 := by
  obtain ⟨k,p,done,_⟩ := asIfFirst a h
  rw [(p.map child).count x,List.map_cons,← completeCount a.2.2.2.2.2 done]
  by_cases same : child e = x
  · subst x;simp
  simp [same]

theorem noHelpFromDelay (a : Pending s e t) (h : Complete s l) (ne : child e ≠ x) :
    interrupted s x l ↔ (if x ∈ s.here then 0 else 1) < visits (born s e) x := by
  rw [interruptedIff h.1,fromFirst a h,if_neg ne,add_zero]

end Composite.Ties.Returns
