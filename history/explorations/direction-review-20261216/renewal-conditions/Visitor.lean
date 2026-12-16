import Travel
import Dao.Core.Continuation

/-!
# Later questions about an actual earlier encounter

The observer can move left, right or stay. Each step advances BOTH
machines and the same physical line. Questions have no effect on the
line. The hidden contact bit is not a field of the observation state.
-/
namespace ReturnFuel.Rebuild.Fault.Front

open Common (World)
open ReturnPass (Piece)
open Dao.Core

structure Reader where
  time : Nat
  scene : World
  place : Int

def walk (hold : Bool) (v : Nat) (r : Reader) (j : Move v) : Reader :=
  ⟨r.time+1,applyOrder r.scene (order hold r.time r.scene.line) (width r.time) (width r.time),
    r.place+j.val⟩

def ask (_ : Unit) (r : Reader) := register r.scene.line r.place = true

def arrive (u z : Piece) (hold here : Bool) (n : Nat) (i : Int) : Reader :=
  ⟨n,machines u z hold here n,i⟩

variable (u z : Piece) {v : Nat}

theorem itinerary (hold here : Bool) (n : Nat) (i : Int) (w : List (Move v)) :
    w.foldl (walk hold v) (arrive u z hold here n i) =
      arrive u z hold here (n+w.length) (i+offset w) := by
  induction w generalizing i n with
  | nil => simp [offset]
  | cons j w ih =>
    change w.foldl (walk hold v) (arrive u z hold here (n+1) (i+j.val)) = _
    rw [ih,List.length_cons,offset,Int.add_assoc,show n+1+w.length = n+(w.length+1) by omega]

theorem readAfter (hold here : Bool) (n : Nat) (i : Int) (w : List (Move v)) :
    Continuation.after (walk hold v) ask (w,()) (arrive u z hold here n i) ↔
      register (path hold here (n+w.length)).field (i+offset w) = true := by
  change ask () (w.foldl _ _) ↔ _
  rw [itinerary]
  change register (machines u z hold here (n+w.length)).line _ = true ↔ _
  rw [(followsPath u z hold here (n+w.length)).1]
  rfl

def splitBy (hold : Bool) (n : Nat) (w : List (Move v)) :=
  ¬ (Continuation.after (walk hold v) ask (w,()) (arrive u z hold false n 10) ↔
     Continuation.after (walk hold v) ask (w,()) (arrive u z hold true n 10))

/-- Ending exactly at the moving difference is necessary and sufficient.
Use 15+d so that d=0 is the last immediate reading. -/
theorem splitIff (d : Nat) (w : List (Move v)) :
    splitBy u z false (15+d) w ↔ offset w = ((d+w.length : Nat) : Int) := by
  rw [splitBy,readAfter,readAfter,Nat.add_assoc,← Bool.eq_iff_iff]
  exact (onlyRegister (d+w.length) (10+offset w)).trans (by omega)

theorem recovered (d : Nat) (w : List (Move v)) (ok : splitBy u z false (15+d) w)
    (here : Bool) :
    Continuation.after (walk false v) ask (w,()) (arrive u z false here (15+d) 10) ↔
      here = true := by
  rw [readAfter,Nat.add_assoc,(splitIff u z d w).mp ok]
  have atTip (h : Bool) (k : Nat) :
      register (path false h (15+k)).field (10+(k:Int)) = h := by
    cases h
    · have on := (front false k (10+(k:Int))).mpr ⟨by omega,Int.le_refl _⟩
      rw [register,on]
      rfl
    · have off (j : Int) (l : 10+(k:Int) ≤ j) :
          (path false true (15+k)).field j = false := by
        apply Bool.eq_false_iff.mpr
        rw [Ne,front]
        change ¬ (_ ∧ j ≤ 9+(k:Int))
        omega
      rw [register,off _ (by omega),off _ (by omega)]
      rfl
  rw [atTip]

theorem noWaitNeeded (n : Nat) (v : Nat) : splitBy u z true n ([] : List (Move v)) := by
  rw [splitBy,readAfter,readAfter]
  simp [offset,holds]

#print axioms itinerary
#print axioms readAfter
#print axioms splitIff
#print axioms recovered
#print axioms noWaitNeeded

end ReturnFuel.Rebuild.Fault.Front
