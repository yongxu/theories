import VisibleStart
import SameBatch

/-!
# Execute the reader against real round histories

Only the simulator gets the split. The plan is selected before it.
-/
set_option autoImplicit false
namespace CheckFeedback

open Concern.Reaction.OldUse Concern.Reaction.Window
open LongPreparation ThinReply PlanAssay

def edge (_ _ : Nat) := True
def r : Round edge 0 1 := ⟨hop (v := 2) trivial,hop (v := 3) trivial⟩
def t : Round edge 0 1 := ⟨hop (v := 3) trivial,hop (v := 2) trivial⟩
def q : Round edge 0 1 := ⟨r.first,t.second⟩
def skip : Round edge 0 1 := ⟨t.first,r.second⟩
def routes := [r,t,q]

def one : Round edge 0 1 :=
  flipRound (DelayEffect.rerun (flipRound q)
    (.step (.step (.stay _) (y := 2) (z := 3) trivial) trivial))

example : ArrivalOrder.oneBack 2 2 one := by unfold ArrivalOrder.oneBack; decide
example : ¬ AssayMarks.touch 2 2 skip := by unfold AssayMarks.touch; decide
example : ¬ SpareFlight.spare (· ∈ routes) 2 2 := by rw [← TrialBudget.listed]; decide

def schedule (N L : Nat) (s : State Nat) (qs : List (Round edge 0 1)) (w : Nat := 3) :=
  match prepare N L 2 2 w s qs with
  | .outside => "outside"
  | .blocked => "blocked"
  | .use j p => toString j ++ if beforeLast p then " early" else " last"

def observe (N : Nat) (k : Int) (s : State Nat) :=
  match prepare N 3 2 2 3 s routes with
  | .use _ p => some (run (real _ N 3 2 2 3 (AssaySize.divert 0 1 k)) p s)
  | _ => none

def five := play 3 3 2 2 3 ⟨[],[]⟩ (List.replicate 5 r)
def other := play 3 3 2 2 3 ⟨[],[]⟩ (List.replicate 5 t)
def shiftOne (m : Nat) :=
  let N := 2*m+3
  let L := 3*m+6
  let go := play N L 2 2 3 (⟨[],[]⟩ : State Nat)
  let pre := go (skip :: preparation q r m)
  let post := go (preparation q r m ++ [skip])
  (schedule N L pre routes,schedule N L post routes,schedule N L pre (skip :: routes))

def order (d h k : Nat) (first : Bool) :=
  let N := 2*d+h+4
  let L := 3*d+h+8
  let block := ArrivalOrder.sequence one q r d h k
  let s := play N L 2 2 3 ⟨[],[]⟩ (if first then skip :: block else block ++ [skip])
  (s.book.length,free N L s.busy,schedule N L s routes)

#guard order 2 3 0 true == (11,4,"blocked")
#guard order 2 3 0 false == (11,4,"3 last")
#guard order 2 3 1 false == (11,4,"4 last")
#guard order 2 3 2 false == (11,4,"5 last")
#guard order 2 3 3 false == (11,4,"6 last")
#guard schedule 3 3 five [r,t] == "outside"
#guard schedule 3 3 five routes 0 == "outside"
#guard schedule 3 3 ⟨[],[]⟩ routes == "0 early"
#guard schedule 2 3 five routes == "blocked"
#guard schedule 3 3 five routes == "1 last"
#guard schedule 4 3 five routes == "2 early"
#guard schedule 6 3 five routes == "1 last"
#guard schedule 3 3 other routes == "1 last"
#guard observe 3 0 five == some (false,true)
#guard observe 3 2 five == some (false,false)
#guard observe 3 5 five == some (true,false)
#guard observe 3 (-5) other == some (true,false)
#guard observe 6 (-2) other == some (false,false)
#guard shiftOne 4 == ("blocked","5 last","2 early")

#eval (List.range 6).map fun a => observe 3 (Int.ofNat a) five
#eval (List.range 5).map fun m => shiftOne (m+1)
#eval order 2 3 0 true :: (List.range 4).map fun k => order 2 3 k false

end CheckFeedback
