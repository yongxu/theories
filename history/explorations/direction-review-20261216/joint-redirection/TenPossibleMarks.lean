import AChoiceAmongUses
import MoreTimeEarlier

/-! These are witnesses, not an exhaustive list. For a lower
bound on the number of conflicting joint uses, it is enough to
exhibit deliveries which a purported conflict must all rule out. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures

def freeMarks : State M := {sr 10,sr 8,sr 2}
def otherMarks : State M := {r 5,r (-5),r 7,r (-7),r (-2)}
def earlyMarks := freeMarks ∪ otherMarks
def marks := earlyMarks ∪ {direction true,direction false}

def canLeave (C : State M) (z : M) :=
  z ∉ C ∧ usable C (sr 6) z ∧ usable C (sr 4) z

instance (C : State M) (z : M) : Decidable (canLeave C z) := by
  unfold canLeave;infer_instance

variable {z w : M} {C D : State M}

theorem canLeave.enlarge (yes : canLeave C z) (sub : C ⊆ D) (out : z ∉ D) :
    canLeave D z := by
  have grow (a : M) (ok : usable C a z) : usable D a z := by
    obtain ⟨⟨i,m,j,n,h,e⟩,x,l,r,p⟩ := ok
    exact ⟨⟨_,erase_subset_erase a sub m,_,erase_subset_erase a sub n,h,e⟩,x,sub l,r,p⟩
  exact ⟨out,grow _ yes.2.1,grow _ yes.2.2⟩

theorem canLeave.handoff (yes : canLeave (insert w stock) z) (hw : w ∈ expanded) :
    builds (insert z (insert w stock)) (insert w stock) ∧
    short (insert z (insert w stock)) (insert w stock) := by
  obtain ⟨u,v,made⟩ : ∃ u v, run stock [(u,v)] = insert w stock := by
    by_cases pres : w ∈ stock
    · rw [insert_eq_of_mem pres];exact ⟨sr 4,sr 4,by decide⟩
    obtain ⟨u,hu,v,hv,act,rfl⟩ := ((inRound stock w).mp hw).resolve_left pres
    exact ⟨u,v,by rw [run,run,inserted ⟨hu,hv,act⟩ pres]⟩
  obtain ⟨i,m,j,n,h,e⟩ := yes.2.1.1
  have built : builds (insert z (insert w stock)) (insert w stock) :=
    prepareMore made yes.1 ⟨i,erase_subset _ _ m,j,erase_subset _ _ n,h,e⟩
  have left : canMake (insert w stock) (sr 6) :=
    ⟨sr 4,mem_insert_of_mem (by decide),r 2,mem_insert_of_mem (by decide),by decide,by decide⟩
  have right : canMake (insert w stock) (sr 4) :=
    ⟨r 2,mem_insert_of_mem (by decide),sr 6,mem_insert_of_mem (by decide),by decide,by decide⟩
  exact ⟨built,(whenUseful (mem_insert_of_mem (by decide)) (mem_insert_of_mem (by decide))
    (by decide) left right yes.1 built.linked).mpr yes.2⟩

/-- Three marks can be laid over any particular old one-step
product other than the mark itself. -/
theorem freely {z : M} (m : z ∈ freeMarks) (ne : w ≠ z) : canLeave (insert w stock) z := by
  have h := (by decide : ∀ z ∈ freeMarks, canLeave stock z) z m
  exact h.enlarge (subset_insert ..) (by simp [Ne.symm ne,h.1])

theorem available {z : M} (m : z ∈ marks) : ∃ w ∈ expanded, canLeave (insert w stock) z := by
  have all : ∀ z ∈ marks, ∃ w ∈ ({sr 4,sr 1,sr (-3),sr 5} : State M),
      canLeave (insert w stock) z := by decide
  obtain ⟨x,h,g⟩ := all z m
  exact ⟨x,(by decide : ({sr 4,sr 1,sr (-3),sr 5} : State M) ⊆ expanded) h,g⟩

end InTime.Arrivals.Remainder
