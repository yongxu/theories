import Visitor

/-!
# What the old answer costs the later reader

The frontier starts at the original register at tick 15. Delays are
measured from there. Count time, speed and distance independently.
The unlimited version is the core's largest invariant of agreement.
-/
namespace ReturnFuel.Rebuild.Fault.Front

open Dao.Core
open ReturnPass (Piece)

variable (u z : Piece)

def Within (v d h cost : Nat) :=
  ∃ w : List (Move v), w.length ≤ h ∧ distance w ≤ cost ∧ splitBy u z false (15+d) w

theorem affordable (v d h cost : Nat) :
    Within u z v d h cost ↔ ∃ n, n ≤ h ∧ d+n ≤ v*n ∧ d+n ≤ cost := by
  constructor
  · rintro ⟨w,len,pay,ok⟩
    have a := travel w
    rw [(splitIff u z d w).mp ok] at a
    exact ⟨_,len,by omega,by omega⟩
  · rintro ⟨n,l,q,c⟩
    obtain ⟨w,len,off,pay⟩ := forward v n (d+n) q
    exact ⟨w,by omega,by omega,(splitIff u z d w).mpr (by rw [len,off])⟩

def By (v d h : Nat) :=
  ∃ w : List (Move v), w.length ≤ h ∧ splitBy u z false (15+d) w

theorem deadline (v d h : Nat) :
    By u z v d h ↔ d = 0 ∨ d+h ≤ v*h := by
  constructor
  · rintro ⟨w,len,ok⟩
    have ⟨a,b⟩ := travel w
    rw [(splitIff u z d w).mp ok] at a
    by_cases zero : v = 0
    · subst v
      rw [Nat.zero_mul] at b
      exact .inl (by omega)
    right
    induction len with
    | refl => omega
    | step _ ih => rw [Nat.mul_succ]; omega
  · rintro (rfl|later)
    · exact ⟨[],Nat.zero_le _,(splitIff u z _ _).mpr rfl⟩
    · obtain ⟨w,len,off,_⟩ := forward v h (d+h) later
      exact ⟨w,Nat.le_of_eq len,(splitIff u z d w).mpr (by rw [len,off])⟩

theorem twiceAsFast (d h cost : Nat) :
    Within u z 2 d h cost ↔ d ≤ h ∧ 2*d ≤ cost := by
  rw [affordable]
  constructor
  · rintro ⟨i,l,g,c⟩
    omega
  · rintro ⟨l,c⟩
    exact ⟨d,l,by omega,by omega⟩

theorem alwaysHere (v n : Nat) :
    ¬ Continuation.Same (walk true v) ask
      (arrive u z true false n 10) (arrive u z true true n 10) :=
  fun h => noWaitNeeded u z n v (h ([],()))

theorem sameIff (v d : Nat) :
    Continuation.Same (walk false v) ask
      (arrive u z false false (15+d) 10) (arrive u z false true (15+d) 10) ↔
      0 < d ∧ v ≤ 1 := by
  constructor
  · intro same
    have no : ¬ By u z v d d := by
      rintro ⟨w,_,q⟩
      exact q (same (w,()))
    have t := mt (deadline u z v d d).mpr no
    refine ⟨by omega,?_⟩
    by_cases ge : 2 ≤ v
    · have enough := Nat.mul_le_mul_right d ge
      exact False.elim (t (.inr (by omega)))
    · omega
  rintro ⟨later,slow⟩ ⟨w,⟨⟩⟩
  apply Classical.byContradiction
  intro split
  have hit : By u z v d w.length := ⟨w,Nat.le_refl _,split⟩
  have can := (deadline u z v d w.length).mp hit
  have a := Nat.mul_le_mul_right w.length slow
  rw [Nat.one_mul] at a
  omega

theorem invariant (v d : Nat) :
    Persistence.BestSound (Continuation.sync (walk false v))
      (fun p => Observation.ContextEq ask p.1 p.2)
      (arrive u z false false (15+d) 10,arrive u z false true (15+d) 10) ↔
      0 < d ∧ v ≤ 1 :=
  (Continuation.sameIffBestSound _ _ _ _).symm.trans (sameIff u z v d)

#print axioms affordable
#print axioms deadline
#print axioms twiceAsFast
#print axioms alwaysHere
#print axioms sameIff
#print axioms invariant

end ReturnFuel.Rebuild.Fault.Front
