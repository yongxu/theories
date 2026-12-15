import AllRemainingOrders
import AnEarlyOpening

/-! A birth which can be moved earlier past every intervening
contact. The assumption is a finite incidence test on the present
scene. The distinguished port t may have any number of companions.
No schedule for the birth is assumed. -/
namespace Composite.Ties
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e f : Call H} {t : Later H}

def Pending (s : Scene H) (e : Call H) (t : Later H) :=
  Ready s e ∧ child e ∉ s.here ∧ t ∈ s.later ∧ (∀ u ∈ s.later, touches u.1 e) ∧
  (∀ f ∈ s.calls, f ≠ e → (∀ u ∈ s.later, ¬touches u.1 f) ∧ ¬touches (child e) f ∧
    ¬touches (child f) e ∧ child f ≠ child e ∧ ∀ u ∈ s.later, child f ≠ u.2.2) ∧
  Settling (born s e)

instance (s : Scene H) (e : Call H) (t : Later H) : Decidable (Pending s e t) := by
  unfold Pending; infer_instance

theorem Pending.early (a : Pending s e t) : act s e = born s e := by
  rw [act,if_pos a.1.2,if_neg a.2.1]

theorem Pending.after (a : Pending s e t) (h : Ready s f) (n : f ≠ e) :
    Ready (born s e) f ∧ joins s f = ∅ := by
  have b : Ready (born s e) f :=
    ⟨mem_union_left _ (mem_erase.mpr ⟨n,h.1⟩),
      mem_insert_of_mem h.2.1,mem_insert_of_mem h.2.2.1,h.2.2.2⟩
  refine ⟨b,?_⟩
  have first : s.parents.filter (fun x => touches (child f) x ∧
      touches (otherEnd (child f) x) f) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨q,u,v⟩ := mem_filter.mp hx
    exact a.2.2.2.2.2.2.2 f b.1 x (mem_insert_of_mem q) u v
  simp [joins,first]

theorem Pending.no_release (a : Pending s e t) (h : f ∈ s.calls) (n : f ≠ e) :
    s.later.filter (fun u => touches u.1 f) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro u b
  obtain ⟨p,g⟩ := mem_filter.mp b
  exact (a.2.2.2.2.1 f h n).1 u p g

theorem Pending.before (a : Pending s e t) (h : Ready s f) (n : f ≠ e) :
    (act s f).calls = (if child f ∈ s.here then s.calls else s.calls.erase f) ∧
    (act s f).later = s.later ∧ Ready (act s f) e ∧ child e ∉ (act s f).here := by
  obtain ⟨k,_,u,l,r⟩ := a.2.2.2.2.1 f h.1 n
  have y : ∀ g ∈ s.calls, ¬touches (child f) g := by
    intro g z
    by_cases d : g = e
    · exact d.symm ▸ u
    exact a.2.2.2.2.2.2.1 f (a.after h n).1.1 g (mem_union_left _ (mem_erase.mpr ⟨d,z⟩))
  have z : ∀ w ∈ s.later, w.1 ≠ child f ∧ w.2.2 ≠ child f :=
    fun w b => ⟨fun v => u (v ▸ a.2.2.2.1 w b),Ne.symm (r w b)⟩
  have z₁ : e.1 ≠ child f := fun v => u (.inl v)
  have z₂ : e.2 ≠ child f := fun v => u (.inr v)
  have p : (act s f).calls = (if child f ∈ s.here then s.calls else s.calls.erase f) ∧
      (act s f).later = s.later := by
    rw [act,if_pos h.2]
    split
    · simp [cut,remove,(a.after h n).2,filter_true_of_mem y,filter_true_of_mem z]
    · simp [born,a.no_release h.1 n,filter_true_of_mem k]
  refine ⟨p.1,p.2,⟨?_,?_⟩,?_⟩
  · rw [p.1]
    split
    · exact a.1.1
    · exact mem_erase.mpr ⟨Ne.symm n,a.1.1⟩
  · rw [matter,step,if_pos h.2]
    change enabled (flip (child f) s.here) _ _
    rw [enabled,other _ z₁,other _ z₂]
    exact a.1.2
  · rw [matter,step,if_pos h.2]
    exact fun v => a.2.1 ((other _ (Ne.symm l)).mp v)

theorem Pending.commute (a : Pending s e t) (h : Ready s f) (n : f ≠ e) :
    born (act s f) e = act (born s e) f := by
  obtain ⟨_,_,u,l,_⟩ := a.2.2.2.2.1 f h.1 n
  have m := (a.after h n).1
  have b := (a.before h n).1
  have w := (a.before h n).2.1
  have v := (a.2.2.2.2.2.change m)
  have calls : (born (act s f) e).calls = (act (born s e) f).calls := by
    rw [v.2.2]
    change ((act s f).calls.erase e ∪ _) = _
    rw [b]
    have d : f ∉ (s.later.filter (fun t => touches t.1 e)).image (release (child e)) := by
      intro q
      obtain ⟨x,_,rfl⟩ := mem_image.mp q
      apply (a.2.2.2.2.1 _ h.1 n).2.1
      unfold release place; split <;> simp [touches]
    simp only [born,w,mem_insert,l,false_or]
    ext x
    split <;> simp only [mem_union,mem_erase]
    grind
  have later : (born (act s f) e).later = (act (born s e) f).later := by
    rw [v.1]
    change (act s f).later.filter _ = ∅
    rw [w]
    exact a.2.2.2.2.2.1
  refine (scene_eq _ _).mpr ⟨?_,?_,?_,calls,later⟩
  all_goals
    rw [act,if_pos h.2,act,if_pos m.2]
    have q : child f ∈ (born s e).here ↔ child f ∈ s.here := by simp [born,l]
    simp only [q]
    split <;> ext x <;>
      simp only [cut,remove,born,mem_insert,mem_erase,mem_filter] <;> grind

theorem Pending.pass (a : Pending s e t) (h : Ready s f) (n : f ≠ e) :
    Pending (act s f) e t := by
  obtain ⟨g,y,k,v⟩ := a.before h n
  refine ⟨k,v,y.symm ▸ a.2.2.1,by rw [y]; exact a.2.2.2.1,?_,?_⟩
  · intro r b
    rw [y]
    apply a.2.2.2.2.1 r
    rw [g] at b
    split at b
    · exact b
    · exact (mem_erase.mp b).2
  · rw [a.commute h n]
    exact a.2.2.2.2.2.remains (a.after h n).1

end Composite.Ties
