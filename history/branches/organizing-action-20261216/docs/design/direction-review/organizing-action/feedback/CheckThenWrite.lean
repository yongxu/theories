import Price
import FirstTurn

/-! Spend q checks first. For the d remaining units of uncertainty
use the fixed message. The extra e pairs fill a longer appointment. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

def beats (d q e : Nat) := 3*d+d%2+2*q+2*e

def flex (d e : Nat) (b : Bool) : Nat → Plan
  | 0 => line (code d b ++ reflect e (!b))
  | q+1 => .ask (line (reflect (beats d (q+1) e / 2) (!b)))
      (.put b (after [b] (flex d e (!b) q)))

theorem cost_line (h : H) (xs : List Bool) : cost h (line xs) = 0 := by
  induction xs generalizing h with
  | nil => rfl
  | cons a xs ih => rw [line,cost,ih]

theorem cost_after (h : H) (p : Plan) (xs : List Bool) :
    cost h (after xs p) = cost h p := by
  induction p generalizing h with
  | done => exact cost_line h xs
  | put a p ih => rw [after,cost,ih,cost]
  | ask p q r s => rw [after,cost,cost,r,s]

theorem bill (d e : Nat) (b : Bool) (q : Nat) (h : H) :
    cost h (flex d e b q) ≤ q := by
  induction q generalizing b h with
  | zero => rw [flex,cost_line]; omega
  | succ q ih =>
    rw [flex,cost,cost_line,cost,cost_after]
    split
    · omega
    · exact Nat.succ_le_succ (ih _ _)

theorem live_step (h : H) (d e : Nat) (b : Bool) (q : Nat) (live : port h ≠ none) :
    run h (flex d e b (q+1)) = b :: (run (hit h b) (flex d e (!b) q) ++ [b]) := by
  rw [flex,run,if_neg live,run,run_after]

theorem zero_step (h : H) (d e : Nat) (b : Bool) (q : Nat) (z : port h = none) :
    run h (flex d e b (q+1)) = reflect (beats d (q+1) e / 2) (!b) := by
  rw [flex,run,if_pos z,run_line]

theorem duration (h : H) (d e : Nat) (b : Bool) (q : Nat) :
    (run h (flex d e b q)).length = beats d q e ∧
      outside (walk h (run h (flex d e b q))) = outside h := by
  induction q generalizing b h with
  | zero =>
    rw [flex,run_line,List.length_append,(paid _ _ h).1,(returns _ _ h).1,
      walk_append,(returns ..).2,(paid ..).2]
    unfold beats; omega
  | succ q ih =>
    by_cases z : port h = none
    · rw [zero_step _ _ _ _ _ z,(returns _ _ h).1,(returns ..).2]
      unfold beats; omega
    · obtain ⟨len,ends⟩ := ih (hit h b) (!b)
      rw [live_step _ _ _ _ _ z,List.length_cons,List.length_append,len,List.length_singleton,
        walk_cons,walk_append,eq_walk ends,walk_cons]
      exact ⟨by unfold beats; omega,OneLook.double h b⟩

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
