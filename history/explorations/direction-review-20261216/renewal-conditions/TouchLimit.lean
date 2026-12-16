import Shield

/-!
# Exactly how late can a one-step reader still recover an answer?

Assume a common, known arrival time. The old two-site contact is the
only additional action. Without a common time, even arbitrary repeated
contact cannot separate consecutive histories with the same right edge.
-/
namespace ReturnFuel.Rebuild.Fault.Front.Touch

open Dao.Core.LocalRegeneration
open ReturnPass (Piece)
open Dao.Core

def flat (here : Bool) (d : Nat) (i : Int) : Plot :=
  ⟨sites (strip (-16-(d:Int)) (tip here+(d:Int))),i⟩

theorem fromFlat (here : Bool) (d : Nat) : openAt here d = flat here d 10 := by
  have e : (path false here (15+d)).field = (flat here d 10).field := by
    funext i
    rw [Bool.eq_iff_iff,front,flat,inside]
  rw [openAt,e]
  rfl

theorem eastWall (d : Nat) (i : Int) (enough : i+5 ≤ 10+(d:Int)) (l : 4 ≤ d) :
    Shield false (9+(d:Int)) (flat false d i) (flat true d i) := by
  refine ⟨rfl,by omega,by simp [coord,flat]; omega,?_,?_⟩
  · intro j b
    rw [Bool.eq_iff_iff]
    simp only [flat,inside]
    change j ≤ 9+(d:Int) at b
    simp [tip]
    omega
  · intro j a b
    simp [flat,coord,inside,tip]
    omega

theorem westWall (d : Nat) :
    Shield true (16+(d:Int)) (openAt false d) (openAt true (d+1)) := by
  rw [fromFlat,fromFlat]
  refine ⟨rfl,by omega,by simp [coord,flat]; omega,?_,?_⟩
  · intro j b
    rw [Bool.eq_iff_iff]
    change -j ≤ 16+(d:Int) at b
    simp [flat,inside,tip]
    omega
  · intro j a b
    simp [flat,coord,inside,tip]
    omega

def wait : Action := ⟨false,⟨0,by decide⟩⟩
def touch : Action := ⟨true,⟨0,by decide⟩⟩
def reach : Action := ⟨true,⟨1,by decide⟩⟩

def probe : Nat → List Action
  | 1 => [wait,reach]
  | 2 => [reach]
  | 3 => [reach,reach]
  | 4 => [touch,reach]
  | _ => []

theorem found (d : Nat) (early : d ≤ 4) (here : Bool) :
    read ((probe d).foldl go (openAt here d)) = here := by
  rw [fromFlat]
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    cases here <;> decide +kernel

def splits (d : Nat) (w : List Action) :=
  read (w.foldl go (openAt false d)) ≠ read (w.foldl go (openAt true d))

theorem touchIff (d : Nat) : (∃ w, splits d w) ↔ d ≤ 4 := by
  constructor
  · rintro ⟨w,h⟩
    by_cases l : d ≤ 4
    · exact l
    rw [splits,fromFlat,fromFlat] at h
    exact False.elim (h ((eastWall d 10 (by omega) (by omega)).never w))
  · intro e
    exact ⟨probe d,by rw [splits,found _ e,found _ e]; decide⟩

variable (u z : Piece)

theorem activeSame (d : Nat) :
    Continuation.Same actual ask (arrive u z false false (15+d) 10)
      (arrive u z false true (15+d) 10) ↔ 5 ≤ d := by
  constructor
  · intro same
    by_cases l : 5 ≤ d
    · exact l
    obtain ⟨w,h⟩ := (touchIff d).mpr (by omega)
    have eq := same (w,())
    rw [question,question,← Bool.eq_iff_iff] at eq
    exact False.elim (h eq)
  · rintro l ⟨w,⟨⟩⟩
    rw [question,question,← Bool.eq_iff_iff,fromFlat,fromFlat]
    exact (eastWall d 10 (by omega) (by omega)).never w

theorem noDate (d : Nat) :
    Continuation.Same actual ask (arrive u z false false (15+d) 10)
      (arrive u z false true (15+(d+1)) 10) := by
  rintro ⟨w,⟨⟩⟩
  rw [question,question,← Bool.eq_iff_iff]
  exact (westWall d).never w

#print axioms fromFlat
#print axioms eastWall
#print axioms westWall
#print axioms found
#print axioms touchIff
#print axioms activeSame
#print axioms noDate

end ReturnFuel.Rebuild.Fault.Front.Touch
