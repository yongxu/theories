import BeforeAnyRequest

/-! Additional material and live births can change what is offered
at a loss. Isolate precisely where they can enter the previous proof. -/
namespace Composite.Ties.Return
open Finset
variable {H : Type*} [Group H] [DecidableEq H]

structure Surround (H : Type*) where
  items : State H
  links : Marks H

namespace Surround
variable (a : Surround H)
def put (s : Scene H) : Scene H :=
  {s with here := s.here ∪ a.items, parents := s.parents ∪ a.links}

def Free (p : H) :=
  p ∉ a.items ∧ ∀ f ∈ a.links, ¬touches p f ∧ child f ≠ p

variable {s : Scene H} {e : Call H} {p : H}

theorem enabled_still (b : enabled s.here e.1 e.2) :
    enabled (a.put s).here e.1 e.2 :=
  ⟨mem_union_left _ b.1,mem_union_left _ b.2.1,b.2.2⟩

theorem ready_still (b : Sound s) (f : Call H) :
    Ready (a.put s) f ↔ Ready s f := by
  constructor
  · rintro ⟨k,_,_,n⟩
    obtain ⟨u,v⟩ := b.2.2.1 f k
    exact ⟨k,u,v,n⟩
  · exact fun m => ⟨m.1,a.enabled_still m.2⟩

theorem same_options (b : Sound s) : options (a.put s) = options s := by
  ext f
  rw [← ready_iff,← ready_iff,a.ready_still b]

theorem same_release (b : Sound s) (p : H) :
    released (a.put s) p = released s p := by
  have k : ∀ f, Ready (remove (a.put s) p) f ↔ Ready (remove s p) f := by
    intro f
    rw [lost_end,lost_end,a.ready_still b]
  ext f
  rw [report_iff,report_iff,Notified,Notified,k]
  rfl

theorem same_joins (b : a.Free (child e)) (s : Scene H) :
    joins (a.put s) e = joins s e := by
  have z : a.links.filter (fun f => touches (child e) f ∧ touches (otherEnd (child e) f) e)
      = ∅ := by
    apply eq_empty_of_forall_notMem
    intro f m
    obtain ⟨u,t,_⟩ := mem_filter.mp m
    exact (b.2 _ u).1 t
  simp only [joins,put,filter_union,z,union_empty]

theorem same_act (k : enabled s.here e.1 e.2) (b : a.Free (child e)) :
    act (a.put s) e = a.put (act s e) := by
  have u : child e ∈ (a.put s).here ↔ child e ∈ s.here := by simp [put,b.1]
  simp only [act,a.enabled_still k,k,u,if_true]
  split
  · have z : a.links.filter (fun f => ¬touches (child e) f ∧ child f ≠ child e) = a.links :=
      filter_true_of_mem b.2
    simp only [cut,a.same_joins b]
    simp only [remove,put,filter_union,z,erase_union_distrib,erase_eq_of_notMem b.1]
  · simp only [born,put,insert_union]

theorem same_heard (k : enabled s.here e.1 e.2) (b : a.Free (child e)) (m : Sound s) :
    heard (a.put s) e = heard s e := by
  have u : child e ∈ (a.put s).here ↔ child e ∈ s.here := by simp [put,b.1]
  simp only [heard,k,a.enabled_still k,u,a.same_release m]

theorem same_wake (r : Rule) (k : enabled s.here e.1 e.2)
    (b : a.Free (child e)) (m : Sound s)
    (d : departing r.identify (a.put s) e = departing r.identify s e) :
    wake r (a.put s) e = wake r s e := by
  rw [wake,wake,d,a.same_act k b,a.same_options (live_act m e),a.same_heard k b m]
  rfl

theorem same_go (r : Rule) (k : enabled s.here e.1 e.2)
    (b : a.Free (child e)) (m : Sound s)
    (d : departing r.identify (a.put s) e = departing r.identify s e) :
    go r (a.put s) e = (a.put (act s e),wake r s e) := by
  rw [go,a.same_act k b,a.same_wake r k b m d]

theorem unoffered (b : a.Free (child e)) (z : s.parents = ∅) (i : Bool) :
    departing i (a.put s) e = ∅ := by
  apply eq_empty_of_forall_notMem
  intro f m
  obtain ⟨_,_,_,g,h,t,_⟩ := (only_at_the_break i ..).mp m
  simp only [put,z,empty_union] at h
  exact (b.2 g h).1 t

theorem new_in_both (b : a.Free (child e)) (n : child e ∉ s.here) (i : Bool) :
    departing i (a.put s) e = departing i s e := by
  rw [no_birth_trigger i (s := a.put s) (by simp [put,b.1,n]),no_birth_trigger i n]

end Surround
end Composite.Ties.Return
