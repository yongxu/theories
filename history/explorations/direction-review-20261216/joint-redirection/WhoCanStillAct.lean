import WhoRemovedIt
import AllRemainingOrders

/-! Count admissible tests without recomputing full histories. If the pending contact would withdraw an existing result then an extra event can disable it exactly by removing one of its participants. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

variable {f : Call H} {b : Marks H}

theorem keepsBoth (h : enabled s.here f.1 f.2) (ready : Ready s e)
    (live : child e ∈ s.here) : Ready (act s f) e ↔ ¬ touches (child f) e := by
  constructor
  · rintro ⟨_,v,w,_⟩ (l|r)
    · exact (goneJustNow ready.2.1 h).mpr l.symm v
    exact (goneJustNow ready.2.2.1 h).mpr r.symm w
  intro no
  have left : e.1 ≠ child f := fun v => no (.inl v)
  have right : e.2 ≠ child f := fun v => no (.inr v)
  refine ⟨?_,?_,?_,ready.2.2.2⟩
  · rw [act,if_pos h]
    split
    · exact mem_filter.mpr ⟨mem_union_left _ ready.1,no⟩
    next v =>
      have ne : e ≠ f := fun eq => v (eq ▸ live)
      exact mem_union_left _ (mem_erase.mpr ⟨ne,ready.1⟩)
  · rw [matter,step,if_pos h];exact (other _ left).mpr ready.2.1
  rw [matter,step,if_pos h];exact (other _ right).mpr ready.2.2.1

theorem stillMarked (h : enabled s.here f.1 f.2) (lit : Lit s b e)
    (live : child e ∈ s.here) (ready : Ready (act s f) e) :
    e ∈ respond s b f := by
  rw [respond,dispatch,if_pos h]
  split
  · exact mem_filter.mpr ⟨mem_union_left _ (mem_union_left _ lit.2),
      (keepsBoth h lit.1 live).mp ready⟩
  next v =>
    have ne : e ≠ f := fun eq => v (eq ▸ live)
    exact mem_union_left _ (mem_erase.mpr ⟨ne,lit.2⟩)

def surviving (s : Scene H) (e : Call H) :=
  (possibleContacts s).filter (fun f => ¬ touches (child f) e)

theorem remainingContacts (lit : Lit s b e) (live : child e ∈ s.here) :
    f ∈ surviving s e ↔ enabled s.here f.1 f.2 ∧ Lit (act s f) (respond s b f) e := by
  rw [surviving,mem_filter,possibleExactly]
  refine and_congr_right fun h => ?_
  rw [← keepsBoth h lit.1 live]
  exact ⟨fun p => ⟨p,stillMarked h lit live p⟩,And.left⟩

theorem answerAfterOne (live : child e ∈ s.here)
    (no : ∀ g ∈ s.cuts, child g ≠ child e) (cover : coveredBy s e (child e))
    (h : enabled s.here f.1 f.2) (can : Ready (act s f) e) :
    let t := act s f
    child e ∈ (if sawLoss t e (child e) then act t e else t).here := by
  have r := (coverage live no).mpr cover f h can
  dsimp only
  split
  next seen =>
    rw [matter,step,if_pos can.2]
    exact (target _ _).mpr (r.mp seen)
  next absent => exact not_not.mp (mt r.mpr absent)

end Composite.Ties.Returns
