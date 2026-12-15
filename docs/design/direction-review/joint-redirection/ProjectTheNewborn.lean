import ThreeTimesOfReturn
import OneLinkAway

/-! At a settling step, projecting the newborn onto one of its two parents preserves every one-link connection. The parents were already in contact. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

def edge (s : Scene H) (p q : H) :=
  (p = q ∧ p ∈ s.here) ∨
  (∃ f ∈ s.parents, p ∈ family f ∧ q ∈ family f) ∨
  ∃ f ∈ s.cuts ∪ s.calls, p ∈ pair f ∧ q ∈ pair f

theorem fromNearby (a : s.later = ∅) {m : State H} :
    x ∈ near s m ↔ ∃ p ∈ m, edge s p x := by
  simp only [near,names,view,mem_union,mem_inter,mem_biUnion,mem_filter,a,notMem_empty,
    false_and,exists_false,or_false,edge]
  constructor
  · rintro (((⟨i,b⟩|⟨f,⟨b,j⟩,v⟩)|⟨f,⟨b,j⟩,v⟩)|⟨f,⟨b,j⟩,v⟩)
    · exact ⟨x,i,.inl ⟨rfl,b⟩⟩
    · obtain ⟨y,t,h⟩ : ∃ y ∈ m, y ∈ family f := by
        rcases j with u|u|u
        · exact ⟨_,u,by simp [family,pair]⟩
        · exact ⟨_,u,by simp [family,pair]⟩
        · exact ⟨_,u,by simp [family]⟩
      exact ⟨_,t,.inr (.inl ⟨f,b,h,v⟩)⟩
    · rcases j with u|u
      all_goals exact ⟨_,u,.inr (.inr ⟨f,.inl b,by simp [pair],v⟩)⟩
    · rcases j with u|u
      all_goals exact ⟨_,u,.inr (.inr ⟨f,.inr b,by simp [pair],v⟩)⟩
  rintro ⟨p,k,(⟨rfl,h⟩|⟨f,h,pf,qf⟩|⟨f,h,pf,qf⟩)⟩
  · exact .inl (.inl (.inl ⟨k,h⟩))
  · have j : f.1 ∈ m ∨ f.2 ∈ m ∨ child f ∈ m := by
      simp only [family,pair,mem_insert,mem_singleton] at pf
      grind
    exact .inl (.inl (.inr ⟨f,⟨h,j⟩,qf⟩))
  have j : f.1 ∈ m ∨ f.2 ∈ m := by
    simp only [pair,mem_insert,mem_singleton] at pf
    grind
  rcases h with b|b
  · exact .inl (.inr ⟨f,⟨b,j⟩,qf⟩)
  exact .inr ⟨f,⟨b,j⟩,qf⟩

def project (e : Call H) (p : H) := if p = child e then e.1 else p

theorem projectPair {p : H} (h : p ∈ family e) : project e p ∈ pair e := by
  unfold project
  split
  · simp [pair]
  next n => exact (mem_insert.mp h).resolve_left n

theorem projectOld {p : H} (h : Ready s e)
    (kept : p ∈ s.here) (still : p ∈ (act s e).here) : project e p = p := by
  have eq : p ≠ child e := by
    intro same
    subst p
    rw [matter,step,if_pos h.2] at still
    change child e ∈ flip (child e) s.here at still
    simp [flip,kept] at still
  exact if_neg eq

theorem inFamily {p : H} {f : Call H} (a : Sound s) (b : f ∈ s.parents)
    (h : p ∈ family f) : p ∈ s.here := by
  obtain ⟨⟨u,v⟩,k⟩ := a.1 _ b
  simp only [family,pair,mem_insert,mem_singleton] at h
  grind

theorem inPair {p : H} {f : Call H} (a : Sound s) (b : f ∈ s.cuts ∪ s.calls)
    (h : p ∈ pair f) : p ∈ s.here := by
  apply participant (e := f)
  · exact (mem_union.mp b).elim (a.2.1 f) (a.2.2.1 f)
  simp only [pair,mem_insert,mem_singleton] at h
  unfold touches
  grind


theorem stillAPair (a : Settling s) (h : Ready s e) :
    (act s e).cuts ∪ (act s e).calls ⊆ s.cuts ∪ s.calls := by
  apply union_subset
  · rw [act,if_pos h.2]
    split
    · exact (filter_subset _ _).trans
        (insert_subset (mem_union_right _ h.1) subset_union_left)
    exact (erase_subset _ _).trans subset_union_left
  rw [(a.change h).2.2]
  split
  · exact subset_union_right
  exact (erase_subset _ _).trans subset_union_right

theorem edgeBefore {p q : H} (sound : Sound s) (a : Settling s) (h : Ready s e)
    (link : edge (act s e) p q) : edge s (project e p) (project e q) := by
  have st := live_act sound e
  rcases link with ⟨rfl,u⟩|⟨f,v,pf,qf⟩|⟨f,v,pf,qf⟩
  · refine .inl ⟨rfl,?_⟩
    unfold project
    split
    · exact h.2.1
    next ne =>
      rw [matter,step,if_pos h.2] at u
      exact (other _ ne).mp u
  · rcases mem_insert.mp ((a.change h).2.1 v) with eq|prior
    · subst f
      exact .inr (.inr ⟨e,mem_union_right _ h.1,projectPair pf,projectPair qf⟩)
    rw [projectOld h (inFamily sound prior pf) (inFamily st v pf),
      projectOld h (inFamily sound prior qf) (inFamily st v qf)]
    exact .inr (.inl ⟨f,prior,pf,qf⟩)
  have prior := stillAPair a h v
  rw [projectOld h (inPair sound prior pf) (inPair st v pf),
    projectOld h (inPair sound prior qf) (inPair st v qf)]
  exact .inr (.inr ⟨f,prior,pf,qf⟩)

end Composite.Ties.Returns
