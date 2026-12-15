import WhoCouldSee

/-! When the participants can reply before anyone else acts, the continued availability of their call tells them whether to repeat it. The inventory is recovered, the option itself is spent. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

theorem goneAtBirth (a : enabled s.here e.1 e.2) : e ∉ (born s e).calls := by
  intro g
  rcases mem_union.mp g with p|p
  · exact notMem_erase _ _ p
  obtain ⟨t,_,b⟩ := mem_image.mp p
  apply contactSurvives a
  have k : touches (child e) (release (child e) t) := by
    unfold release place
    split
    · exact .inl rfl
    · exact .inr rfl
  rwa [b] at k

theorem stillOffered (r : Ready s e) :
    Ready (act s e) e ↔ child e ∈ s.here := by
  refine ⟨?_,fun c => (keepsBoth r.2 r c).mpr (contactSurvives r.2)⟩
  intro k
  by_contra n
  rw [act,if_pos r.2,if_neg n] at k
  exact goneAtBirth r.2 k.1

theorem ownCall (a : enabled s.here e.1 e.2) :
    e ∈ (view s {e.1}).calls ↔ Ready s e :=
  ⟨fun k => ⟨(mem_filter.mp k).1,a⟩,fun k => mem_filter.mpr ⟨k.1,.inl (mem_singleton_self _)⟩⟩

/-- A reply is not a rollback. It uses the same ordinary contact again. -/
def replyTo (t : Scene H) (f : Call H) :=
  if f ∈ (view t {f.1}).calls then act t f else t

theorem replyEffect (r : Ready s e) :
    let t := act s e
    let u := replyTo t e
    (e ∈ (view t {e.1}).calls ↔ child e ∈ s.here) ∧
    (e ∈ (view t {e.1}).calls → Ready t e ∧ Visible t e) ∧
    u.here = insert (child e) s.here ∧ e ∉ u.calls ∧
    e ∈ u.parents ∧ e ∉ u.cuts := by
  dsimp only
  have acted := r.2
  by_cases b : child e ∈ s.here
  · have ready := (stillOffered r).mpr b
    have yes := (ownCall ready.2).mpr ready
    have gone : child e ∉ (act s e).here := (goneJustNow b acted).mpr rfl
    refine ⟨iff_of_true yes b,fun _ => ⟨ready,fun _ c => (gone c).elim⟩,?_⟩
    rw [replyTo,if_pos yes,act,if_pos ready.2,if_neg gone]
    refine ⟨?_,goneAtBirth ready.2,mem_insert_self _ _,notMem_erase _ _⟩
    change insert (child e) (act s e).here = _
    rw [act,if_pos acted,if_pos b]
    change insert (child e) (s.here.erase (child e)) = _
    simp [b]
  · have no : e ∉ (view (act s e) {e.1}).calls := by
      rw [act,if_pos acted,if_neg b]
      exact fun k => goneAtBirth acted (mem_filter.mp k).1
    refine ⟨iff_of_false no b,fun k => (no k).elim,?_⟩
    rw [replyTo,if_neg no,act,if_pos acted,if_neg b]
    exact ⟨rfl,goneAtBirth acted,mem_insert_self _ _,notMem_erase _ _⟩

end Composite.Ties.Returns
