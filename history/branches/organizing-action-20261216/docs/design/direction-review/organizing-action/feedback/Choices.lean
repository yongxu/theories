import Amend

/-! Hold the first two outgoing pulses fixed. Among ways to change
the two connections and the one quiet event, which ones also let
the next partner work independently? -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Repair.InUse

structure Choice where
  rule : Bool
  outlet : Bool
  skipMark : Bool

namespace Choice

/-- Change the rule on beat one, if at all. It no longer affects
this draft. Finish the second pulse on the old line before either
changing the line or omitting the second maintenance event. -/
def apply (p : Choice) (s : InUse) (fault : Bool) : InUse :=
  let b := (port s.scene.work).getD false
  let c := via (wire s.wires.2) fault
  ⟨advance p.skipMark (advance false s.scene),twice s.ear (some (via c b)),
    turnAt p.rule b s.wires.1,turnAt p.outlet b s.wires.2⟩

/-- The rest follows the ordinary, unmodified page rule. -/
def after (p : Choice) (s : InUse) (fault : Bool) (k : Nat) : H :=
  let t := p.apply s fault
  listenVia (via (wire t.wires.2) fault) t.scene.pages t.scene.work t.ear k

def deliveredSign (p : Choice) (b c : Bool) :=
  via (via p.outlet c) (via p.skipMark b)

theorem history (p : Choice) (s : InUse) (fault b : Bool)
    (live : port s.scene.work = some b)
    (time : 3 ≤ size s.scene.work) (prev : size s.scene.pages.previous = size s.scene.work)
    (k : Nat) (le : k ≤ size s.scene.work - 2) :
    p.after s fault k = (Nat.repeat
      (fun h => hit h (p.deliveredSign b (via (wire s.wires.2) fault))) k
      (twice s.ear (some (via (via (wire s.wires.2) fault) b)))) := by
  let t := p.apply s fault
  have scene : t.scene = advance p.skipMark (advance false s.scene) := rfl
  obtain ⟨len,held,_,_,sign⟩ := choose s.scene b p.skipMark live time prev
  rw [← scene] at len held sign
  have actual : via (wire t.wires.2) fault = via p.outlet (via (wire s.wires.2) fault) := by
    simp only [t,apply,(turning ..).1,composition]
  induction k with
  | zero => simp [after,apply,live,listenVia,Nat.repeat]
  | succ k ih =>
    have eq : view t.scene.pages t.scene.work k = some (via p.skipMark b) := by
      rw [signal _ sign _ (by omega),held,Nat.sub_eq_zero_of_le (by omega)]
      rfl
    change listenVia (via (wire t.wires.2) fault) t.scene.pages t.scene.work t.ear (k+1) = _
    rw [listenVia,eq,Option.map_some]
    change contact (p.after s fault k) (some (via (via (wire t.wires.2) fault) _)) = _
    rw [ih (by omega),actual,Nat.repeat]
    rfl

theorem result (p : Choice) (s : InUse) (fault e b : Bool)
    (unit : outside s.ear = unitAt e) (live : port s.scene.work = some b)
    (time : 3 ≤ size s.scene.work) (odd : size s.scene.work%2 = 1)
    (prev : size s.scene.pages.previous = size s.scene.work) :
    size (p.after s fault (size s.scene.work-2)) =
      if p.deliveredSign b (via (wire s.wires.2) fault) = !e then 0 else 2 := by
  obtain ⟨len,held,_,_,sign⟩ := choose s.scene b p.skipMark live time prev
  simp only [after,apply]
  rw [size]
  rw [transmitted _ _ sign _ _ (by rw [len]; exact Nat.le_refl _),held,
    held_when (by rw [len]; omega),twice_outside,unit,(turning ..).1,
    ← composition p.outlet (wire s.wires.2) fault,
    Feedback.held,if_neg (by change (size s.scene.work-2)%2 ≠ 0; omega)]
  unfold deliveredSign
  cases e <;> cases via (via p.outlet (via (wire s.wires.2) fault)) (via p.skipMark b) <;> rfl

end Choice
end Organizing.Ports.Drafts.Feedback.Arrival.Repair.InUse
