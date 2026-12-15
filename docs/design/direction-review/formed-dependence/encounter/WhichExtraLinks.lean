import AfterOneChoice

/-! Ask which unrelated live births can change the responses.
The extra births here need not have the same shape as the examples. -/
namespace Composite.Ties.Return
open Finset
variable {H : Type*} [Group H] [DecidableEq H]

namespace Surround
variable (a : Surround H)
def supports (i : Bool) (k : H) (e : Call H) :=
  ∃ f ∈ a.links, touches k f ∧ (i = true → touches (otherEnd k f) e)

theorem extra_support {s : Scene H} {e : Call H} (m : a.Free (child e)) (i : Bool) (k : H) :
    eligible i (a.put s) k e ↔ eligible i s k e ∨
      (¬touches k e ∧ a.supports i k e) := by
  cases i
  · have j : (remove (a.put s) (child e)).parents =
        (remove s (child e)).parents ∪ a.links := by
      simp only [remove,put,filter_union,filter_true_of_mem m.2]
    simp only [eligible,remains,j,mem_union,supports,Bool.false_eq_true,IsEmpty.forall_iff,
      and_true,if_false]
    grind
  · simp only [eligible,saw,put,mem_union,supports,forall_true_left,if_true]
    grind

theorem old_birth {s : Scene H} {e : Call H} (m : a.Free (child e)) (i : Bool)
    (f : Call H) (b : f ∈ offered i (a.put s) e) :
    ∃ g ∈ s.parents, touches (child e) g ∧
      eligible i (a.put s) (otherEnd (child e) g) e ∧ substitute (child e) g = f := by
  obtain ⟨g,n,rfl⟩ := mem_image.mp b
  obtain ⟨k,u,v⟩ := mem_filter.mp n
  exact ⟨g,(mem_union.mp k).resolve_right (fun c => (m.2 g c).1 u),u,v,rfl⟩

theorem still_offered {s : Scene H} {e : Call H} (m : a.Free (child e)) (i : Bool) :
    offered i s e ⊆ offered i (a.put s) e := by
  intro f b
  obtain ⟨g,k,rfl⟩ := mem_image.mp b
  obtain ⟨n,u,v⟩ := mem_filter.mp k
  exact mem_image.mpr ⟨g,mem_filter.mpr ⟨mem_union_left _ n,u,
    (a.extra_support m i _).mpr (.inl v)⟩,rfl⟩

end Surround

namespace Trial
variable {w : Trial H} (h : Valid w) (a : Surround H) (i : Bool)
include h

set_option maxHeartbeats 450000 in
theorem Valid.same_break (v : a.Free w.v) :
    go (full i) (a.put w.board) w.last = (a.put w.waiting,{w.reply}) := by
  have y : a.Free (child w.last) := by rw [h.leave]; exact v
  have r : offered i (a.put w.board) w.last = {w.reply} := by
    have old := a.still_offered (s := w.board) y i
    rw [h.sole i] at old
    refine Subset.antisymm ?_ old
    intro f b
    obtain ⟨g,k,t,u,rfl⟩ := a.old_birth (s := w.board) y i f b
    rw [h.leave] at t u ⊢
    rcases (board_iff ..).mp k with rfl|rfl|n
    · simp [substitute,otherEnd,child,h.parent,place,reply]
    · rw [show otherEnd w.v w.first = w.x from away _ h.separate.2.2.1 rfl] at u
      exact (u.1 ((in_place ..).mpr (.inl rfl))).elim
    · exact ((h.unaffected _ n).1 t).elim
  have d : departing i (a.put w.board) w.last = departing i w.board w.last := by
    rw [(h.both_tests i).1]
    apply a_single_reply (s := a.put w.board) i r (a.enabled_still h.last_ready.1) (mem_union_left _ h.last_ready.2.1)
    rw [a.same_act h.last_ready.1 y,h.one_scene.1]
    exact a.enabled_still h.at_loss.1
  rw [a.same_go _ h.last_ready.1 y h.living.1 d,h.one_scene.1,h.start_break]
  rfl

end Trial
end Composite.Ties.Return
