import AnImmediateReply

/-! From the disappearance of a birth record while both parents remain in sight, one end can infer a loss and find a call capable of reversing that loss. Nothing here selects the time of the first encounter. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

namespace Repair
variable {i : H} {f g : Call H}

/-- Only the previous and current incident reports of the same place.
There is no event argument, protected name or test on the global inventory. -/
def ask (previous current : Scene H) : Finset (Call H) :=
  current.calls.filter fun f => child f ≠ f.2*f.1 ∧
    ∃ g ∈ previous.parents, g ∉ current.parents ∧
      g.1 ∈ names current ∧ g.2 ∈ names current ∧ child g = child f

def atEnd (s t : Scene H) (i : H) :=
  ask (view s {i}) (view t {i})

theorem noChange (v : Scene H) : ask v v = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro f h
  obtain ⟨_,_,g,a,b,_⟩ := mem_filter.mp h
  exact b a

theorem oneLoss (a : Sound s)
    (old : g ∈ (view s {i}).parents)
    (out : g ∉ (view (act s e) {i}).parents)
    (u : g.1 ∈ near (act s e) {i}) (v : g.2 ∈ near (act s e) {i}) :
    child g ∈ s.here ∧ child g ∉ (act s e).here ∧ child e = child g := by
  obtain ⟨p,m⟩ := mem_filter.mp old
  have gone : g ∉ (act s e).parents := fun b => out (mem_filter.mpr ⟨b,m⟩)
  have ends : Has (act s e).here g :=
    ⟨inside (live_act a e) _ u,inside (live_act a e) _ v⟩
  refine ⟨(a.1 _ p).2,?_⟩
  rw [act] at gone ends ⊢
  split at gone
  next ok =>
    rw [if_pos ok] at ends ⊢
    split at gone
    next yes =>
      rw [if_pos yes] at ends ⊢
      have m : child e ∉ (cut s e).here := notMem_erase _ _
      have d : ¬touches (child e) g := fun k => m (participant ends k)
      have b : child e = child g := by
        by_contra ne
        exact gone (mem_filter.mpr ⟨p,d,Ne.symm ne⟩)
      exact ⟨b ▸ m,b⟩
    exact (gone (mem_insert_of_mem p)).elim
  exact (gone p).elim

theorem request (a : Sound s) (p : f ∈ atEnd s (act s e) i) :
    touches i f ∧ Ready (act s e) f ∧ Visible (act s e) f ∧
    child e = child f ∧ child f ∈ s.here ∧ child f ∉ (act s e).here := by
  obtain ⟨q,j,g,old,out,u,v,k⟩ := mem_filter.mp p
  obtain ⟨r,t⟩ := mem_filter.mp q
  have seen : touches i f := t.imp mem_singleton.mp mem_singleton.mp
  have h := (live_act a e).2.2.1 _ r
  rw [← k]
  obtain ⟨x,y,z⟩ := oneLoss a old out u v
  exact ⟨seen,⟨r,h.1,h.2,j⟩,fun _ c => (y (k.symm ▸ c)).elim,z,x,y⟩

theorem ifTaken (a : Sound s) (p : f ∈ atEnd s (act s e) i) :
    (act (act s e) f).here = s.here ∧ f ∉ (act (act s e) f).calls := by
  obtain ⟨_,r,_,eq,old,no⟩ := request a p
  have k : enabled s.here e.1 e.2 := by
    by_contra bad
    rw [act,if_neg bad] at no
    exact no old
  rw [act,if_pos r.2,if_neg no]
  refine ⟨?_,goneAtBirth r.2⟩
  change insert (child f) (act s e).here = _
  rw [act,if_pos k,if_pos (eq.symm ▸ old : child e ∈ s.here)]
  change insert (child f) (s.here.erase (child e)) = _
  rw [eq,insert_erase old]

end Repair

end Composite.Ties.Returns
