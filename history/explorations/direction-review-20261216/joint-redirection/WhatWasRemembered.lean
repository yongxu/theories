import VisibleAfterTheirOwnCalls

/-! Starting with real histories for both uniform and nonuniform conventions. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Inquiry

open Concern.Arrangements
variable {R F : Rule G}

namespace Neighbors

variable {s₀ : Lot G}

def fromHere (R : Rule G) (reset : Call G → Bool) :
    Lot G → Script G → Lot G
  | b, [] => b
  | b, (x,y)::after => fromHere R reset (encounter R reset b x y) after

theorem exactPast (reset : Call G → Bool)
    (agree : film R s₀.stock L = film old s₀.stock L) :
    fromHere R reset s₀ L = ⟨run s₀.stock L,written s₀.stock s₀.marks L⟩ := by
  induction L generalizing s₀ with
  | nil => cases s₀; rfl
  | cons p tail ih =>
    rcases p with ⟨x,y⟩
    have base : applyRule old s₀.stock (x,y) = step s₀.stock x y := by simp [applyRule,old]
    rw [film,film,base,List.cons.injEq] at agree
    have eq : exchangeAt R (reset (x,y)) s₀.stock s₀.marks (x,y) =
        tick s₀.stock s₀.marks x y := by
      exact sameTags R (reset (x,y)) s₀.stock s₀.marks [(x,y)]
        (by simp only [film,base,agree.1])
    rw [fromHere,encounter,agree.1,eq]
    exact ih (s₀ := ⟨step s₀.stock x y,tick s₀.stock s₀.marks x y⟩) (agree.1 ▸ agree.2)

end Neighbors

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
