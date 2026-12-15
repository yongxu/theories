import WhoHoldsTheRecord

/-! Track opportunities through a delayed response. Before the response, include the calls it would release. A withdrawal uses none of this list. A birth uses exactly one. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

variable {c d : Finset (Call H)} {f : Call H} {t : Later H}

def availableLater (s : Scene H) (c : Finset (Call H)) :=
  (Settling s ∧ c = options s) ∨
   ∃ e t, Pending s e t ∧ c = waitingFor s e

def spend (s : Scene H) (c : Finset (Call H)) (e : Call H) :=
  if child e ∈ s.here then c else c.erase e

theorem fewer (s : Scene H) (c : Finset (Call H)) (e : Call H) : spend s c e ⊆ c := by
  unfold spend;split
  · exact Subset.refl _
  · exact erase_subset _ _

theorem stillOnList (a : availableLater s c) (h : Ready s f) : f ∈ c := by
  rcases a with ⟨_,rfl⟩|⟨_,_,a,rfl⟩
  · exact ready_iff.mp h
  exact earlierIncluded a h

theorem goneAfterBirth (h : Ready s e) : e ∉ options (born s e) := by
  intro seen
  obtain ⟨b,_⟩ := ready_iff.mpr seen
  rcases mem_union.mp b with v|new
  · exact notMem_erase _ _ v
  obtain ⟨u,_,eq⟩ := mem_image.mp new
  have k : touches (child e) e := by
    nth_rw 2 [← eq]
    unfold release place
    split <;> simp [touches]
  have ne := (twoChildren h.2.2.2).1
  have nr := (twoChildren (Ne.symm h.2.2.2)).2
  exact k.elim (fun v => ne v.symm) (fun v => nr v.symm)

theorem nextList (a : availableLater s c) (h : Ready s f) :
    availableLater (act s f) (spend s c f) := by
  rcases a with ⟨a,rfl⟩|⟨e,t,a,rfl⟩
  · exact .inl ⟨a.remains h,(a.available h).symm⟩
  by_cases eq : f = e
  · subst f
    rw [a.early]
    exact .inl ⟨a.2.2.2.2.2,by
      rw [spend,if_neg a.2.1,waitingFor,erase_insert (goneAfterBirth h)]⟩
  refine .inr ⟨e,t,a.pass h eq,?_⟩
  have other := (a.2.2.2.2.1 _ h.1 eq).2.2.2.1
  have same : child f ∈ (born s e).here ↔ child f ∈ s.here := by simp [born,other]
  rw [spend,waitingFor,waitingFor,a.commute h eq,a.2.2.2.2.2.available (a.after h eq).1]
  by_cases y : child f ∈ s.here
  · rw [if_pos y,if_pos (same.mpr y)]
  rw [if_neg y,if_neg (mt same.mp y),erase_insert_of_ne (Ne.symm eq)]

/-- Usable even if the actual scene retains additional, dormant
links. The list only describes the steps that can still be started. -/
def within (s : Scene H) (c : Finset (Call H)) : Script H → Prop
  | [] => True
  | f::l => Ready s f ∧ f ∈ c ∧ within (act s f) (spend s c f) l

theorem followsList (a : availableLater s c) (h : Local s l) : within s c l := by
  induction l generalizing s c with
  | nil => trivial
  | cons f l ih => exact ⟨h.1,stillOnList a h.1,ih (nextList a h.1) h.2⟩

end Composite.Ties.Returns
