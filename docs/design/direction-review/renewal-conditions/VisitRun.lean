import PastVisit
import AfterLast

/-!
# Two real withdrawals or a one-tick delay

The same swap is requested in both runs. Only its return at tick
three is suppressed. The optional interlock acts on the three raw
sites of protect. Neither order can inspect the earlier visit.
-/
namespace ReturnFuel.Rebuild.Fault.Front

open Dao.Core.LocalRegeneration
open Relay (Stage)
open ReturnPass (Piece)
open Common (World)

def width : Stream := fun n => decide (n ≠ 2)

def order (hold : Bool) (n : Nat) (s : State) : Order :=
  let c := protect s
  ⟨if n = 3 then false else c.turn, !hold || c.allowA, !hold || c.allowB⟩

def advanceRow (hold : Bool) (n : Nat) (r : Row) :=
  r.act (order hold n r.field) (width n) (width n)

def path (hold here : Bool) : Nat → Row
  | 0 => ⟨handLine here,.rest,.rest⟩
  | n+1 => advanceRow hold n (path hold here n)

def machines (d e : Piece) (hold here : Bool) : Nat → World
  | 0 => ⟨warm d 5,warm e 5,handLine here⟩
  | n+1 =>
    let z := machines d e hold here n
    applyOrder z (order hold n z.line) (width n) (width n)

theorem followsPath (d e : Piece) (hold here : Bool) (n : Nat) :
    Fits (machines d e hold here n) (path hold here n) := by
  induction n with
  | zero => rw [machines,reached,reached]; exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    rw [machines,path]
    dsimp only [advanceRow]
    rw [ih.1]
    exact real ih _ _ _

def beforeVote (hold : Bool) (n : Nat) (r : Row) : State :=
  let c := order hold n r.field
  FixedContact.leave (if c.turn then swing r.field else r.field) (r.takeA c,false) (r.takeB c,false)

theorem verify {hold : Bool} {n : Nat} {r t : Row}
    (a : (advanceRow hold n r).a = t.a) (b : (advanceRow hold n r).b = t.b)
    (f : Same (step (beforeVote hold n r)) t.field) :
    advanceRow hold n r = t := by
  change Row.mk (step (beforeVote hold n r)) (advanceRow hold n r).a (advanceRow hold n r).b = _
  rw [a,b,funext f]

def together (s : State) (z : Stage) : Row := ⟨s,z,z⟩

/-- Through the last tick common to the two runs. -/
def early (here : Bool) : Nat → Row
  | 0 => together (paired here false) .rest
  | 1 => together (withVisit [-10,-9,-2,-1] here true) .ready
  | 2 => together (withVisit [-10,-7,-3,0] here false) .launch
  | 3 => together (withVisit [-9,-8,-5,-2,-1] here true) .miss
  | _ => together (withVisit [-10,-7,-6,-4,-3,0] here false) .rest

private theorem opens (hold here : Bool) (i : Nat) (h : i < 4) :
    advanceRow hold i (early here i) = early here (i+1) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
    cases hold <;> cases here <;> refine verify rfl rfl (checked rfl ?_) <;>
    intro k <;> match k with | 0 | 1 | _+2 => rfl

theorem opened (hold here : Bool) (i : Nat) (h : i ≤ 4) :
    path hold here i = early here i := by
  induction i with
  | zero => rw [path,prepare]; rfl
  | succ i ih => rw [path,ih (by omega),opens _ _ _ h]

def paid (hold here : Bool) (n : Nat) :=
  let r := path hold here n
  let c := order hold n r.field
  (r.takeA c,r.takeB c)

theorem actualDraw (d e : Piece) (hold here : Bool) (n : Nat) :
    let z := machines d e hold here n
    let c := order hold n z.line
    (used z.a (z.line (-7) && c.allowA),used z.b (z.line (-4) && c.allowB)) =
      paid hold here n := by
  intro z c
  obtain ⟨f,a,b⟩ := followsPath d e hold here n
  dsimp only [z,c,paid]
  rw [f]
  exact Prod.ext (Stage.agrees a _ true true).2.1 (Stage.agrees b _ true true).2.1

#print axioms followsPath
#print axioms opened
#print axioms actualDraw

end ReturnFuel.Rebuild.Fault.Front
