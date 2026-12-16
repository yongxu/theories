import TwoEndings

/-! A reachable violation of separation, suggested by independent review.
The second request is spent or overwritten by the first, depending on
the order. No initial requests or extra materials are supplied. -/
namespace Composite.Possibility.Four.Echo
open Composite.Invitation Finset

def crossed : Local := history (bare old) [(X,C),(Y,X),(Y,X),(X,C)]

theorem actual_conflict :
    Live old [(X,C),(Y,X),(Y,X),(X,C)] ∧
    crossed.here = old ∧ crossed.note Y = Mark.ask true X ∧
    crossed.note X = Mark.ask true C ∧ crossed.note C = Mark.blank ∧
    ¬Free crossed := by
  simp only [Live]
  refine ⟨by decide,by decide,rfl,rfl,rfl,?_⟩
  unfold Free
  decide

theorem can_prevent :
    let a := follow crossed [Y]
    let b := follow crossed [X,Y]
    Follows crossed [Y] ∧ Follows crossed [X,Y] ∧
    Stopped a ∧ Stopped b ∧ a.here = insert (Y*X) old ∧
    b.here = insert (X*C) a.here ∧ X*C ∉ a.here := by
  have h : CanAdd crossed Y X (Y*X) ∧ CanAdd crossed X C (X*C) := by decide
  have g : CanAdd (addOne crossed X C (X*C)) Y X (Y*X) := by decide
  simp only [follow,Follows,adds h.1,adds h.2,adds g]
  exact ⟨⟨h.1.1,trivial⟩,⟨h.2.1,g.1,trivial⟩,no_requests (by decide),
    no_requests (by decide),rfl,insert_comm ..,by decide⟩

end Composite.Possibility.Four.Echo
