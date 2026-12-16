import EvenIfTheReplyIsLate

/-! Suppressing a mark is different from erasing a contact. Under Settling, erasure simulates the active choices and their physical results, without simulating who can see whom. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

variable {b : Marks H}

def active (s : Scene H) (b : Marks H) : Scene H := {s with calls := b}

omit [DecidableEq H] in
theorem liveMarks (sub : b ⊆ s.calls) : Ready (active s b) e ↔ Lit s b e :=
  ⟨fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

theorem activeStill (a : Settling s) (sub : b ⊆ s.calls) : Settling (active s b) :=
  ⟨a.1,fun _ hi _ hj => a.2.1 _ (sub hi) _ (sub hj),fun _ hi => a.2.2 _ (sub hi)⟩

theorem markChanges (a : Settling s) (sub : b ⊆ s.calls) (h : Lit s b e) :
    respond s b e = if child e ∈ s.here then b else b.erase e := by
  have f : b.filter (fun p => ¬touches (child e) p) = b :=
    filter_true_of_mem (fun p hp => a.2.1 e h.1.1 p (sub hp))
  rw [respond,dispatch,if_pos h.1.2]
  simp [a.none h.1.1,kinLoss,kinPorts,kin,raw,a.1,relay,f]

theorem remainMarked (a : Settling s) (sub : b ⊆ s.calls) (h : Lit s b e) :
    respond s b e ⊆ (act s e).calls := by
  rw [markChanges a sub h,(a.change h.1).2.2]
  split
  · exact sub
  exact erase_subset_erase _ sub

theorem sameAsActive (a : Settling s) (sub : b ⊆ s.calls) (h : Lit s b e) :
    active (act s e) (respond s b e) = act (active s b) e := by
  have he := (liveMarks sub).mpr h
  apply (scene_eq _ _).mpr
  refine ⟨?_,?_,?_,?_,?_⟩
  · change (act s e).here = _
    rw [matter,matter];rfl
  · rw [act,if_pos h.1.2,act,if_pos he.2]
    simp only [active]
    split <;> rfl
  · rw [act,if_pos h.1.2,act,if_pos he.2]
    simp only [active]
    split <;> rfl
  · exact (markChanges a sub h).trans ((activeStill a sub).change he).2.2.symm
  exact (a.change h.1).1.trans ((activeStill a sub).change he).1.symm

theorem sameOptions (a : Settling s) (sub : b ⊆ s.calls) (l : Script H) :
    Responding s b l ↔ Local (active s b) l := by
  induction l generalizing s b with
  | nil => rfl
  | cons f l ih =>
    rw [Responding,Local,liveMarks sub]
    apply and_congr_right
    intro h
    rw [← sameAsActive a sub h,ih (a.remains h.1) (remainMarked a sub h)]

theorem afterActive (a : Settling s) (sub : b ⊆ s.calls) (run : Responding s b l) :
    Local s l ∧ kinAfter s b l ⊆ (sceneAfter s l).calls ∧
      active (sceneAfter s l) (kinAfter s b l) = sceneAfter (active s b) l := by
  induction l generalizing s b with
  | nil => exact ⟨trivial,sub,rfl⟩
  | cons f l ih =>
    obtain ⟨h,p,k⟩ := ih (a.remains run.1.1) (remainMarked a sub run.1) run.2
    rw [sceneAfter,sceneAfter,kinAfter,← sameAsActive a sub run.1,k]
    exact ⟨⟨run.1.1,h⟩,p,rfl⟩

end Composite.Ties.Returns
