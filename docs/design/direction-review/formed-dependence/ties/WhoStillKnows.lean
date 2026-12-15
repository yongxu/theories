import WhenKLeaves
import AnotherHasActed

/-! Two more real withdrawals remove first the direct witness, then
the remnant it left elsewhere. Neither branch waits for a different
number of steps. The same original marked pair is still the only one. -/
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset

def outside (other : Bool) := if other then D else U

def remnant (other : Bool) : Site :=
  ⟨{outside other,X,B,P,K,W,J,A,M},{(K,A)},{(B,P),(B,W)},pulse,
    if other then {(B,true,X),(J,true,K),(M,true,A),(M,true,P)}
    else {(J,true,K),(M,true,A),(M,true,P)}⟩

def isolated (other : Bool) : Site :=
  ⟨{outside other,X,P,K,W,J,A,M},{(K,A)},{(W,P)},pulse,
    {(J,true,K),(M,true,A),(M,true,P)}⟩

def delay (other : Bool) : Script G := [gap other,(B,W),(W,P)]

theorem witness_goes (i : Bool) :
    Withdrawal (laterSite i) (B,W) ∧
    Ties.act (laterSite i) (B,W) = remnant i ∧
    routes (laterSite i) T = ∅ ∧
    forward (laterSite i) pulse (B,W) = pulse := by
  cases i <;> simp only [Withdrawal,scene_eq] <;> decide

set_option maxRecDepth 2500 in
theorem its_mark_goes (i : Bool) :
    Withdrawal (remnant i) (W,P) ∧
    Ties.act (remnant i) (W,P) = isolated i ∧
    routes (remnant i) B = {(M,true,P)} ∧
    selective (remnant i) B = ∅ ∧
    forward (remnant i) pulse (W,P) = pulse := by
  cases i <;> simp only [Withdrawal,scene_eq] <;> decide

/-- The two arms have the same incoming ports and the same immediate
observation throughout the delay. One more layer at the first step,
or enough layers before the last, would have made a difference. -/
theorem during :
    view (laterSite true) {J,M} = view (laterSite false) {J,M} ∧
    view (remnant true) {J,M} = view (remnant false) {J,M} ∧
    (B,true,X) ∈ (Ties.heard (remnant true) (J,M) 2).later ∧
    (B,true,X) ∉ (Ties.heard (remnant false) (J,M) 2).later ∧
    child (B,W) = T ∧ child (W,P) = B := by
  simp only [scene_eq]; decide

theorem history_with_delay (i : Bool) :
    VisiblePath afterLoss (delay i) ∧
    sceneAfter afterLoss (delay i) = isolated i ∧
    marksAfter afterLoss pulse (delay i) = pulse ∧
    options (isolated i) = pulse ∧
    Lit (isolated i) pulse (J,M) := by
  obtain ⟨_,n,a,b,_⟩ := meanwhile i
  obtain ⟨x,c,_,d⟩ := witness_goes i
  obtain ⟨y,f,_,_,g⟩ := its_mark_goes i
  simp only [delay,VisiblePath,sceneAfter,marksAfter,a,b,c,d,f,g]
  refine ⟨⟨fun _ m => (n m).elim,x.2.2,y.2.2,trivial⟩,trivial,trivial,?_⟩
  cases i <;> simp only [Lit] <;> decide

theorem reachable_with_mark (i : Bool) :
    let history := past ++ additions ++ (T,X) :: delay i
    throughLinks root history = isolated i ∧ marksAfter root ∅ history = pulse := by
  have a : Ties.act shared (T,X) = afterLoss := after_loss.1
  have g := history_with_delay i
  have v : VisiblePath root (past ++ additions ++ (T,X) :: delay i) := by
    rw [visible_append,before_loss.2,VisiblePath,a]
    exact ⟨before_loss.1.1,two_causes.1.2.2,g.1⟩
  have app (s : Site) (b : Marks G) (l r : Script G) :
      marksAfter s b (l ++ r) = marksAfter (sceneAfter s l) (marksAfter s b l) r := by
    induction l generalizing s b with
    | nil => rfl
    | cons e l ih => exact ih _ _
  dsimp only
  rw [same_path (show Sound root from empty_links _) v,after_append,app,before_loss.2,
    dormant before_loss.1.2,sceneAfter,marksAfter,a,after_loss.2]
  exact ⟨g.2.1,g.2.2.1⟩

end Composite.Possibility.Four.Echo.Linked.Crossing
