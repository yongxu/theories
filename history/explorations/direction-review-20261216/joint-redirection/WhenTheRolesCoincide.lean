import FourAreNecessary

/-! Swap two neighboring contacts. Every call succeeds and the final stock agrees, but no common local rule on complete operand histories can cope. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Four
open Composite Finset Several
set_option maxRecDepth 4096

namespace Local
open Roles

def oppositeOrder : Script M :=
  [askL 0,askR 0,startPair 0,lCall 0,lCall 0,rCall 0,rCall 0]
def turned := run source (making ++ oppositeOrder)
def turnedLog := hear source (fun _ => []) (making ++ oppositeOrder)

theorem changedOnlyOrder :
    trials 0 0 0 = [askL 0,askR 0,startPair 0,lCall 0,rCall 0,lCall 0,rCall 0] ∧
    Live stock (trials 0 0 0) ∧ Live stock oppositeOrder ∧
    turned = actualStock 0 0 0 ∧
    turnedLog h = [L,L,R,R] ∧ turnedLog (key 0) = turnedLog h ∧
    heardHere 0 0 0 (key 0) = reachWord ∧ heardHere 0 0 0 h = turnedLog h := by
  rw [show trials 0 0 0 = [askL 0,askR 0,startPair 0,lCall 0,rCall 0,lCall 0,rCall 0] by decide]
  simp only [oppositeOrder,Live]
  decide

theorem collision (fire : Word → Bool) :
    ¬work false fire turned turnedLog := by
  intro ok
  have m : between stock (options goal) (insert u (insert v stock)) :=
    ⟨by decide,by decide⟩
  rw [show turned = insert (key 0) (insert u (insert v stock)) by decide] at ok
  have one := mustOffer paired.origins (member goal false) m
    (oldPair false).1 (oldPair false).2 (by decide) ok
  have same := (by decide : turnedLog (key 0) = turnedLog h)
  have yes := one.2.1
  rw [same] at yes
  exact Bool.false_ne_true ((one.2.2 h (by decide) (by decide)).symm.trans yes)

theorem yetPossible :
    work false (voice four) (actualStock 0 0 0) (heardHere 0 0 0) ∧
    Roles.result turned u b g (some (key 0)) := by
  refine ⟨works 0 0 0 le_rfl false,?_⟩
  rw [changedOnlyOrder.2.2.2.1]
  have fit := fitsKey 0 (le_rfl : (0 : Fin 6) ≤ 0)
  exact (answers fit ((allReady 0 0 0 le_rfl).aloneHere fit) false).2.2.2

end Local

end JointDecision.Attempts.Futures.Handoff.Four
