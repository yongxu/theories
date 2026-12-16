import AnyOrderOfReturns

/-! Distinguish being present now from being present after every allowed continuation. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

def aimed (s : Scene H) (w : State H) := (options s).filter fun e => child e ∈ w
def missing (s : Scene H) (w : State H) := (w \ s.here).card
def secure (s : Scene H) (w : State H) :=
  ∀ r, Local s r → w ⊆ (sceneAfter s r).here

theorem fixedNow (a : Settling s) :
    secure s w ↔ w ⊆ s.here ∧ aimed s w = ∅ := by
  constructor
  · intro ok
    have now : w ⊆ s.here := ok [] trivial
    refine ⟨now,eq_empty_of_forall_notMem ?_⟩
    intro e he
    obtain ⟨p,z⟩ := mem_filter.mp he
    have h := ready_iff.mpr p
    have later : child e ∈ (act s e).here := ok [e] ⟨h,trivial⟩ z
    rw [matter,step,if_pos h.2] at later
    change child e ∈ flip (child e) s.here at later
    simp [flip,now z] at later
  rintro ⟨sub,empty⟩ l h x xw
  have no : visits s x = 0 := by
    by_contra! bad
    obtain ⟨e,r,eq⟩ := available.mp (Nat.pos_of_ne_zero bad)
    have k : e ∈ aimed s w := mem_filter.mpr ⟨ready_iff.mp r,eq.symm ▸ xw⟩
    simp [empty] at k
  have stay : x ∈ s.here := sub xw
  clear sub empty xw
  induction l generalizing s with
  | nil => exact stay
  | cons e l ih =>
    have ne : child e ≠ x := by
      intro eq
      have := (available (s := s) (x := x)).mpr ⟨e,h.1,eq⟩
      omega
    have keep : x ∈ (act s e).here := by
      rw [matter,step,if_pos h.1.2];exact (other _ ne.symm).2 stay
    exact ih (a.remains h.1) h.2 ((allOthers a h.1 ne).trans no) keep

theorem ifAllCanReturn (a : Settling s) (yes : w ⊆ harvest s) :
    secure s w ↔ aimed s w = ∅ := by
  rw [fixedNow a]
  refine ⟨And.right,fun empty => ⟨?_,empty⟩⟩
  intro i hi
  rcases mem_union.mp (yes hi) with now|later
  · exact now
  obtain ⟨e,he,rfl⟩ := mem_image.mp later
  have k : e ∈ aimed s w := mem_filter.mpr ⟨he,hi⟩
  simp [empty] at k

theorem oneNewAtMost (h : Ready s e) (w : State H) :
    missing s w ≤ missing (act s e) w + 1 := by
  have incl : w \ s.here ⊆ insert (child e) (w \ (act s e).here) := by
    intro x hx
    obtain ⟨part,out⟩ := mem_sdiff.mp hx
    by_cases eq : x = child e
    · exact mem_insert.mpr (.inl eq)
    refine mem_insert.mpr (.inr (mem_sdiff.mpr ⟨part,?_⟩))
    rw [matter,step,if_pos h.2]
    exact mt (other _ eq).mp out
  exact (card_le_card incl).trans (card_insert_le _ _)

theorem whenSeen (h : Local s l) (now : w ⊆ (sceneAfter s l).here) :
    missing s w ≤ l.length := by
  induction l generalizing s with
  | nil =>
    change w ⊆ s.here at now
    simp [missing,sdiff_eq_empty_iff_subset.mpr now]
  | cons e l ih =>
    exact (oneNewAtMost h.1 w).trans (Nat.succ_le_succ (ih h.2 now))

theorem soonest {s : Scene H} (a : Settling s) (yes : w ⊆ harvest s) :
    ∃ l, Local s l ∧ w ⊆ (sceneAfter s l).here ∧ l.length = missing s w := by
  by_cases sub : w ⊆ s.here
  · exact ⟨[],trivial,sub,by simp [missing,sdiff_eq_empty_iff_subset.mpr sub]⟩
  obtain ⟨x,xw,out⟩ := not_subset.mp sub
  obtain ⟨e,he,eq⟩ := mem_image.mp ((mem_union.mp (yes xw)).resolve_left out)
  subst x
  have h := ready_iff.mpr he
  have more : w \ (act s e).here = (w \ s.here).erase (child e) := by
    rw [matter,step,if_pos h.2]
    change w \ flip (child e) s.here = _
    ext i
    simp only [flip,out,↓reduceIte,mem_erase,mem_sdiff,mem_insert]
    tauto
  have next : missing (act s e) w + 1 = missing s w := by
    unfold missing;rw [more];exact card_erase_add_one (mem_sdiff.mpr ⟨xw,out⟩)
  obtain ⟨l,valid,last,eq⟩ := soonest (a.remains h) (by rw [(a.step_law h).1];exact yes)
  exact ⟨e::l,⟨h,valid⟩,last,by rw [List.length_cons,eq,next]⟩
termination_by missing s w
decreasing_by omega

end Composite.Ties.Returns
