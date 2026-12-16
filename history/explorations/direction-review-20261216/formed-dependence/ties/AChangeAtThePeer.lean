import EveryChoice

/-! A possible intervention. A waiting peer can expose one bit about
its own incident withdrawals. A change of that bit must travel along
a surviving edge. An absent report is never a positive notice. -/
namespace Composite.Ties
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H} {p : H}

/-- One bit at the far end of a waiting edge, with the role it has
already been assigned. It has no access to the requested product. -/
def occupied (s : Scene H) (t : Later H) :=
  decide (∃ f ∈ s.cuts, (if t.2.1 then f.2 else f.1) = t.2.2)

def notices (s : Scene H) (p : H) :=
  (remove s p).later.filter fun t => occupied s t = true ∧ occupied (remove s p) t = false

def Notified (s : Scene H) (p : H) (e : Call H) :=
  Ready (remove s p) e ∧ ∃ t ∈ notices s p, touches t.1 e

instance (s : Scene H) (p : H) (e : Call H) : Decidable (Notified s p e) := by
  unfold Notified; infer_instance

def released (s : Scene H) (p : H) := (options (remove s p)).filter (Notified s p)

theorem at_peer (s : Scene H) (t : Later H) :
    occupied s t = occupied (view s {t.2.2}) t := by
  rw [Bool.eq_iff_iff]
  cases t with | mk w v =>
    cases v with | mk d k =>
      cases d <;> simp [occupied,view]

theorem actual_loss {t : Later H} (h : t ∈ notices s p) :
    t ∈ s.later ∧ t.1 ≠ p ∧ t.2.2 ≠ p ∧ place t.2.1 p t.2.2 ∈ s.cuts := by
  obtain ⟨a,b,c⟩ := mem_filter.mp h
  obtain ⟨u,y,k⟩ := mem_filter.mp a
  refine ⟨u,y,k,?_⟩
  rcases t with ⟨w,d,z⟩
  cases d <;> simp [occupied,remove,touches,place] at b c k ⊢
  all_goals grind

theorem linked_report (h : Notified s p e) :
    Ready s e ∧ ¬touches p e ∧ ∃ t ∈ s.later,
      touches t.1 e ∧ t.1 ≠ p ∧ t.2.2 ≠ p ∧ place t.2.1 p t.2.2 ∈ s.cuts := by
  obtain ⟨q,t,u,v⟩ := h
  obtain ⟨a,b⟩ := lost_end s p e |>.mp q
  obtain ⟨f,g⟩ := actual_loss u
  exact ⟨a,b,t,f,v,g⟩

theorem report_iff : e ∈ released s p ↔ Notified s p e :=
  ⟨fun m => (mem_filter.mp m).2,fun m => mem_filter.mpr ⟨ready_iff.mp m.1,m⟩⟩

/-- If there are no other withdrawals, an intersection with either
endpoint of the old withdrawal is necessary and sufficient. -/
theorem single_cut {f : Call H} (h : s.cuts = {f}) (p : H) (e : Call H) :
    Notified s p e ↔ Ready (remove s p) e ∧
    ∃ t ∈ (remove s p).later, touches t.1 e ∧ place t.2.1 p t.2.2 = f := by
  constructor
  · rintro ⟨a,t,k,u⟩
    have c := (actual_loss k).2.2.2
    rw [h,mem_singleton] at c
    exact ⟨a,t,(mem_filter.mp k).1,u,c⟩
  · rintro ⟨a,t,b,c,rfl⟩
    refine ⟨a,t,mem_filter.mpr ⟨b,?_⟩,c⟩
    rcases t with ⟨w,d,z⟩
    cases d <;> simp [occupied,remove,h,place,touches]

end Composite.Ties
