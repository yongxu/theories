import Cage
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases

/-! Consistency witnesses, not an identification of space with the integers. -/
namespace Composite.Two
open Equiv

def mirror (k : ℤ) : Perm ℤ where
  toFun x := k-x
  invFun x := k-x
  left_inv x := by change k-(k-x) = x; omega
  right_inv x := by change k-(k-x) = x; omega

theorem reflection (k : ℤ) : mirror k * mirror k = 1 := by
  ext x
  change k-(k-x) = x
  omega

def infinitePair : Two (Perm ℤ) :=
  ⟨mirror 0,mirror 1,reflection 0,reflection 1⟩

theorem advance (n : Nat) : (infinitePair.r^n) 0 = (n : ℤ) := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply,ih]
    change 1-(0-(n : ℤ)) = _
    omega

theorem witness : infinitePair.Free := by
  intro i j e
  have h := congrArg (fun p : Perm ℤ => p 0) e
  change (infinitePair.r^i) 0 = (infinitePair.r^j) 0 at h
  rw [advance,advance] at h
  omega

def triangle : Two (Perm (Fin 3)) where
  a := swap 0 1
  b := swap 1 2
  aa := by ext x; simp
  bb := by ext x; simp

theorem triangle_starts : triangle.b * triangle.a ≠ triangle.a * triangle.b := by
  intro e
  have h := congrArg (fun p : Perm (Fin 3) => p 0) e
  exact (by decide : (2 : Fin 3) ≠ 1) h

theorem triangle_period : triangle.r^3 = 1 := by
  ext x
  fin_cases x <;> rfl

theorem triangle_bound [DecidableEq (Perm (Fin 3))] (L : Script (Perm (Fin 3))) :
    (run triangle.seed L).card ≤ 6 :=
  bound (by decide) triangle_period L

end Composite.Two
