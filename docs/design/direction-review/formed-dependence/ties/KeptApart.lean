import PassItOn

/-! A packet per still attached port. The receiver now knows through
which attachment it arrived. In general its other contacts may have
different products. No comparison with a name from beyond the port is
needed, but the port can itself carry substantial information. -/
namespace Composite.Ties
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
  {p : H} {t : Later H}

def fits (e : Call H) (t : Later H) := twiceAt t.2.1 t.2.2 (child e) = t.1

instance (e : Call H) (t : Later H) : Decidable (fits e t) := by
  unfold fits; infer_instance

/-- Given an actual pulse, the receiver can test whether acting once
would make the item whose loss prompted that pulse. -/
theorem fits_iff (h : t ∈ routes s p) : fits e t ↔ child e = p := by
  exact (show fits e t ↔ twiceAt t.2.1 t.2.2 (child e) = twiceAt t.2.1 t.2.2 p from
    by rw [(concrete h).2.2]; rfl).trans (separates _ _)

def listen (s : Scene H) (r : Finset (Later H)) := s.calls.filter fun e =>
  ∃ t ∈ r, touches t.1 e ∧ fits e t

/-- Read only this call and the ports of its participants. -/
theorem local_listener (s : Scene H) (r : Finset (Later H)) (e : Call H) :
    e ∈ listen s r ↔
    e ∈ listen (view s (pair e)) (r.filter fun t => touches t.1 e) := by
  simp [listen,view,pair]
  grind

def selective (s : Scene H) (p : H) := listen (remove s p) (routes s p)

theorem pass_exact : e ∈ selective s p ↔ e ∈ sever s ∅ p ∧ child e = p := by
  rw [arrival]
  constructor
  · intro a
    obtain ⟨k,t,h,b,f⟩ := mem_filter.mp a
    exact ⟨⟨k,t,h,b⟩,(fits_iff h).mp f⟩
  · rintro ⟨⟨k,t,h,b⟩,n⟩
    exact mem_filter.mpr ⟨k,t,h,b,(fits_iff h).mpr n⟩

theorem returned_first (h : e ∈ selective s p) (active : Ready (remove s p) e) :
    Visible (remove s p) e ∧
    (act (remove s p) e).here = insert p (remove s p).here ∧
    (p ∈ s.here → (act (remove s p) e).here = s.here) := by
  have a := (pass_exact.mp h).2
  have n : child e ∉ (remove s p).here := by simp [a,remove]
  rw [act,if_pos active.2,if_neg n]
  refine ⟨fun _ u => (n u).elim,?_,?_⟩
  · change insert (child e) _ = _
    rw [a]
  · intro m
    change insert (child e) (s.here.erase p) = _
    rw [a,insert_erase m]

/-- With the target fixed to returning precisely the lost operation,
every admissible response using this pulse must pass the local test.
There is no claim that this particular target is appropriate. -/
theorem greatest (b : Marks H) (uses : b ⊆ sever s ∅ p) :
    b ⊆ selective s p ↔ ∀ e ∈ b, child e = p :=
  ⟨fun sub _ h => (pass_exact.mp (sub h)).2,
   fun all e h => pass_exact.mpr ⟨uses h,all e h⟩⟩

end Composite.Ties
