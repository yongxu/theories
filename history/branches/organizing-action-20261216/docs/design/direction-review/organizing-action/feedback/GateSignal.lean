import SameVisit

set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

/-! Keep the sensor on the old side. Each paid bit now travels
from that sensor to the writer's stop switch. No pulse direction
or message choice travels along this extra connection. -/

/-- true means stop. The bit and its delivery count as one check. -/
def stopBit (h : H) : Bool := (port h).isNone

inductive Order where
  | write (b : Bool)
  | tell (visitor bit : Bool)
  deriving DecidableEq

def gated (visitor : Bool) (h : H) (s : Bool) : Nat → List Order
  | 0 => []
  | r+1 =>
    let bit := stopBit h
    .tell visitor bit ::
      if bit then [] else .write (!s) :: gated visitor (hit h (!s)) (!s) r

def drive (visitor : Bool) (h : H) (s : Bool) (r : Nat) : Nat → List Order
  | 0 => gated visitor h s r
  | i+1 => .write (!s) :: drive visitor (hit h (!s)) (!s) r i

def pen : Order → Option Bool
  | .write b => some b
  | .tell _ _ => none

def sentBit (visitor : Bool) : Order → Option Bool
  | .write _ => none
  | .tell who bit => if who = visitor then some bit else none

def Executes (visitor : Bool) (h : H) (p : Plan) (xs : List Order) :=
  xs.filterMap pen = run h p ∧ (xs.filterMap (sentBit visitor)).length = cost h p ∧
    xs.filterMap (sentBit (!visitor)) = []

theorem gate_control (visitor : Bool) (h : H) (s : Bool) (r : Nat) :
    Executes visitor h (searchEnd s r) (gated visitor h s r) := by
  induction r generalizing h s with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ r ih =>
    obtain ⟨pulses,paid,alone⟩ := ih (hit h (!s)) (!s)
    have diff : visitor ≠ !visitor := by cases visitor <;> decide
    rw [Executes,gated,searchEnd,run,cost]
    split
    next z => simp [stopBit] at z; simp [z,sentBit,pen,run,cost,diff]
    next live =>
      simp [stopBit] at live
      simp [live,List.filterMap_cons,sentBit,pen,run,cost,diff,pulses,paid,alone]

theorem control (visitor : Bool) (h : H) (s : Bool) (r i : Nat) :
    Executes visitor h (certain s r i) (drive visitor h s r i) := by
  induction i generalizing h s with
  | zero => exact gate_control visitor h s r
  | succ i ih =>
    obtain ⟨pulses,paid,alone⟩ := ih (hit h (!s)) (!s)
    simp [List.filterMap_cons,Executes,drive,certain,pen,sentBit,run,cost,pulses,paid,alone]

def signal (visitor : Bool) (m : Nat) (h : H) (seen : List Bool) :=
  let s := seen.getLast?.getD false
  if seen.length = m+2 then drive visitor h s (m-1) m else drive visitor h s 0 1

theorem same_stop (visitor : Bool) (m : Nat) (h : H) (seen : List Bool) :
    Executes visitor h (fewer m seen) (signal visitor m h seen) := by
  unfold fewer signal
  dsimp only
  split <;> exact control ..

theorem who_checks (m : Nat) (pos : 2 ≤ m) (h : H) (sm : size h ≤ m) (b visitor : Bool) :
    let xs := run h (firstLeg m b)
    let work := walk h xs
    let seen := voices h xs
    let orders := signal visitor m work seen
    let tail := orders.filterMap pen
    xs.length ≤ m+1 ∧ (∃ u, Fires (turnHere m) seen (b,u)) ∧
    EmptyAt h xs tail ∧ xs.length + tail.length ≤ 3*m ∧
    cost h (firstLeg m b) + (orders.filterMap (sentBit visitor)).length ≤ 2*m-1 ∧
    orders.filterMap (sentBit (!visitor)) = [] := by
  let xs := run h (firstLeg m b)
  obtain ⟨le,_,go,max,_⟩ := readiness m h b pos sm
  obtain ⟨zero,len,cheap⟩ := economical m h b pos sm
  obtain ⟨eq,bill,none⟩ := same_stop visitor m (walk h xs) (voices h xs)
  have early := (first_tests m b h pos).1
  dsimp only
  rw [eq,bill,EmptyAt,walk_append]
  unfold xs at *
  exact ⟨le,go,zero,by omega,by omega,none⟩

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
