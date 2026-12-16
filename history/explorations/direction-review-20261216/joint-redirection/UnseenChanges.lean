import OuterLinks
import AnEarlyOpening

/-! The exact view of a remote withdrawal. Only the contact itself can add a report to this neighborhood. This includes any co-parent junctions it triggers. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

variable {m : State H} {f : Call H}

def incidentTo (m : State H) (f : Call H) := f.1 ∈ m ∨ f.2 ∈ m

instance (m : State H) (f : Call H) : Decidable (incidentTo m f) := by
  unfold incidentTo;infer_instance

omit [DecidableEq H] in
theorem contactSurvives (h : enabled s.here f.1 f.2) : ¬ touches (child f) f :=
  fun p => p.elim (fun q => (twoChildren h.2.2).1 q.symm)
    (fun q => (twoChildren (Ne.symm h.2.2)).2 q.symm)

theorem Outside.atTheEdge (k : Outside s m (child f)) (h : enabled s.here f.1 f.2) :
    view (cut s f) m =
    {view s m with cuts :=
      if incidentTo m f then insert f (view s m).cuts else (view s m).cuts} := by
  rw [scene_eq]
  refine ⟨?_,?_,?_,?_,?_⟩
  · ext x
    have v := k.self
    simp only [view,cut,remove,mem_inter,mem_erase]
    grind
  · ext a
    simp only [view,cut,remove,mem_filter]
    refine ⟨fun p => ⟨p.1.1,p.2⟩,fun p => ⟨⟨p.1,?_⟩,p.2⟩⟩
    have g := k.birth a p.1
    grind
  · ext a
    have no := contactSurvives h
    have p := k.loss a
    by_cases see : incidentTo m f <;>
      simp only [view,cut,remove,mem_filter,mem_insert,see,if_true,if_false] <;>
      unfold incidentTo at see <;> grind
  · ext a
    simp only [view,cut,remove,mem_filter,mem_union,mem_image]
    constructor
    · rintro ⟨⟨old|⟨j,⟨yes,_⟩,rfl⟩,_⟩,hit⟩
      · exact ⟨old,hit⟩
      obtain ⟨l,r,_⟩ := k.noJoinsHere yes
      exact (hit.elim l r).elim
    intro p
    exact ⟨⟨.inl p.1,fun eq => (not_or.mpr (k.call _ p.1 eq)) p.2⟩,p.2⟩
  ext a
  simp only [view,cut,remove,mem_filter,mem_union,mem_image]
  constructor
  · rintro ⟨⟨old|⟨j,yes,rfl⟩,_⟩,hit⟩
    · exact ⟨old,hit⟩
    obtain ⟨_,_,l,r⟩ := k.noJoinsHere yes
    exact (hit.elim l r).elim
  intro p
  have g := k.wait a p.1
  exact ⟨⟨.inl p.1,by grind⟩,p.2⟩

theorem Outside.asBefore (k : Outside s m (child f)) (h : enabled s.here f.1 f.2)
    (far : ¬incidentTo m f) : view (cut s f) m = view s m := by
  rw [k.atTheEdge h,if_neg far]

theorem Outside.oldNames (k : Outside s m (child f)) (h : enabled s.here f.1 f.2) :
    near s m ⊆ near (cut s f) m := by
  intro p u
  simp only [near,names,mem_union,mem_biUnion] at u ⊢
  rw [k.atTheEdge h]
  split
  · simp only [mem_insert];grind
  exact u

end Composite.Ties.Returns
