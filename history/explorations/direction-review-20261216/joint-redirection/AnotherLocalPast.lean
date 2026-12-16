import TheNextCaller
import AfterARealWithdrawal

/-! Let each successful left operand transmit whether it has ever played that role before. This bit is initialized and generated at the actual encounters, never read from a name. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared

structure Tag where
  sent : Bool
  level : Fin 4
  deriving DecidableEq

def fresh : Tag := ⟨false,0⟩
def send (c : Tag) : Tag := ⟨true,c.level⟩
def advance : Fin 4 → Fin 4
  | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 3

/-- A sender's first outing leaves a persistent distinction from
repeated arrivals. Other arrivals count up to two. -/
def takeIn (bit : Bool) (c : Tag) : Tag :=
  ⟨c.sent, if bit then advance c.level else 3⟩

def live (c : Tag) := c.sent && decide (c.level = 2)
abbrev Field (G : Type*) := G → Tag

theorem shut (x : Tag) (off : x.level = 3) (bit : Bool) :
    takeIn bit x = x := by
  cases x
  simp only at off
  cases bit <;> simp [takeIn,off,advance]

def exchange (v : Field G) (x y a : G) : Tag :=
  if a = x then send (v x) else
  if a = y then takeIn (v x).sent (v y) else
  if a = x*y then fresh else v a

def tick (s : State G) (v : Field G) (x y : G) :=
  if enabled s x y then exchange v x y else v

def written (s : State G) (v : Field G) : Script G → Field G
  | [] => v
  | (x,y)::L => written (step s x y) (tick s v x y) L

def bare (s : State G) (L : Script G) := written s (fun _ => fresh) L

theorem sendSide (v : Field G) (x y : G) : exchange v x y x = send (v x) :=
  if_pos rfl

theorem getSide (v : Field G) (on : x*y ≠ y*x) :
    exchange v x y y = takeIn (v x).sent (v y) := by
  have ne : y ≠ x := fun e => on (by rw [e])
  rw [exchange,if_neg ne,if_pos rfl]

theorem clearProduct (v : Field G) (on : x*y ≠ y*x) :
    exchange v x y (x*y) = fresh := by
  rw [exchange,if_neg (different on).1.symm,if_neg (different on).2.symm,if_pos rfl]

theorem untouched (v : Field G) (a : G) (left : a ≠ x) (right : a ≠ y)
    (other : a ≠ x*y) : exchange v x y a = v a := by
  rw [exchange,if_neg left,if_neg right,if_neg other]

theorem sequence (s : State G) (v : Field G) (L K : Script G) :
    written s v (L ++ K) = written (run s L) (written s v L) K := by
  induction L generalizing s v with
  | nil => rfl
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    exact ih _ _

theorem executed (v : Field G) (on : enabled s x y) :
    written s v [(x,y)] = exchange v x y := by simp [written,tick,on]

end Handoff.Shared

end JointDecision.Attempts.Futures
