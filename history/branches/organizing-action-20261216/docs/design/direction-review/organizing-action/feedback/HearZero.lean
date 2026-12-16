import OneSign

/-! A sender can emit a pulse or branch on current silence.
In particular it cannot read the sign, balance or future record. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

inductive Plan where
  | done
  | put (b : Bool) (next : Plan)
  | ask (atZero live : Plan)

def run (h : H) : Plan → List Bool
  | .done => []
  | .put b p => b :: run (hit h b) p
  | .ask p q => if port h = none then run h p else run h q

def line : List Bool → Plan
  | [] => .done
  | a::xs => .put a (line xs)

def after (xs : List Bool) : Plan → Plan
  | .done => line xs
  | .put a p => .put a (after xs p)
  | .ask p q => .ask (after xs p) (after xs q)

theorem run_line (h : H) (xs : List Bool) : run h (line xs) = xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons a xs ih => rw [line,run,ih]

theorem run_after (h : H) (p : Plan) (xs : List Bool) :
    run h (after xs p) = run h p ++ xs := by
  induction p generalizing h with
  | done => exact run_line h xs
  | put a p ih => rw [after,run,ih,run,List.cons_append]
  | ask p q r s => rw [after,run,run]; split <;> first | apply r | apply s

def perform (p : Bool → Plan) : Sender := fun b h => run h (p b)

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
