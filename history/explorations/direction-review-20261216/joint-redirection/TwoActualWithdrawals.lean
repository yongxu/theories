import FromTheSameFour

/-! A common history and two possible attempts. In both cases the last action was a directly seen withdrawal on a live invitation. The loss can be seen from different places. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

namespace FromOneDeparture

def event (xGone : Bool) : Call G := if xGone then (T,J) else (B,T)
def afterLossOf (c xGone : Bool) := Ties.act (nowHere c) (event xGone)
def pathOf (c xGone : Bool) := orderOf c ++ [event xGone]
def choice (xGone : Bool) : Call G := if xGone then (U,K) else (D,K)
def need (xGone : Bool) := if xGone then X else W

theorem atTheMoment (c b : Bool) :
    let s := nowHere c
    let t := afterLossOf c b
    let f := event b
    Ready s f ∧ Withdrawal s f ∧ child f = need b ∧
    (X ∈ t.here ↔ b = false) ∧ (W ∈ t.here ↔ b = true) ∧
    Ready t (U,K) ∧ Ready t (D,K) ∧
    ¬touches K f ∧ ¬touches U f ∧ ¬touches D f := by
  cases c <;> cases b <;> decide

theorem startingHere (c b : Bool) :
    Ties.Local arrived (pathOf c b) ∧ VisiblePath arrived (pathOf c b) ∧
    sceneAfter arrived (pathOf c b) = afterLossOf c b ∧
    throughLinks root (prelude ++ pathOf c b) = afterLossOf c b := by
  have v : VisiblePath arrived (pathOf c b) := by
    rw [pathOf,visible_append,(eitherWay c).2.2]
    exact ⟨(eitherWay c).2.1,(atTheMoment c b).2.1.2.2,trivial⟩
  have k : sceneAfter arrived (pathOf c b) = afterLossOf c b := by
    rw [pathOf,after_append,(eitherWay c).2.2]
    rfl
  refine ⟨?_,v,k,?_⟩
  · have cat (s : Site) (l r : Script G) : Ties.Local s (l ++ r) ↔
        Ties.Local s l ∧ Ties.Local (sceneAfter s l) r := by
      induction l generalizing s with
      | nil => simp [Ties.Local,sceneAfter]
      | cons f l ih => simp only [List.cons_append,Ties.Local,sceneAfter,ih,and_assoc]
    rw [pathOf,cat,(eitherWay c).2.2]
    exact ⟨(eitherWay c).1,(atTheMoment c b).1,trivial⟩
  have a : VisiblePath root (prelude ++ pathOf c b) := by
    rw [visible_append,reach.2.1]
    exact ⟨reach.1,v⟩
  rw [same_path (s := root) (empty_links _) a,after_append,reach.2.1,k]

theorem sameTwo (b : Bool) :
    lookTwice (afterLossOf true b) = lookTwice (nowHere true) := by
  cases b <;> simp only [lookTwice,Prod.mk.injEq,scene_eq] <;> decide

theorem atEachSide (c b : Bool) :
    let s := nowHere c
    let t := afterLossOf c b
    X ∈ s.here ∧ W ∈ s.here ∧ X ≠ W ∧
    (T,J) ∈ s.cuts ∧ J ∈ one s (U,K) ∧ T ∉ one s (U,K) ∧
    D ∈ one s (U,K) ∧
    (X ∈ two t (U,K) ↔ c = false ∧ b = false) ∧
    (X ∈ Ties.near t {T} ↔ b = false) ∧
    (X ∈ Ties.near t {D} ↔ c = false ∧ b = false) ∧
    (X ∈ layer t (U,K) 3 ↔ b = false) := by
  cases c <;> cases b <;> decide

theorem firstLayer (c b : Bool) :
    localUK (afterLossOf c b) = localUK (nowHere c) := by
  cases c <;> cases b <;> simp only [scene_eq] <;> decide

end FromOneDeparture

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
