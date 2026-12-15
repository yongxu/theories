import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! A route is written in execution order. False means
a charged reflection and true means a neutral one. Each charged
reflection contributes X to the power of the number of previous
neutral reflections. Trailing neutral reflections are recorded
separately. -/
namespace Radar.Radiation.Signal.Menu
noncomputable section
open Polynomial

def depth : List Bool → ℕ
  | [] => 0
  | false :: w => depth w
  | true :: w => depth w + 1

def code : List Bool → ℤ[X]
  | [] => 0
  | false :: w => code w + 1
  | true :: w => code w * X

theorem present (w : List Bool) : 0 < eval 0 (code (false :: w)) := by
  have n : 0 ≤ eval 0 (code w) := by
    induction w with
    | nil => simp [code]
    | cons c w ih =>
      cases c <;> simp only [code,eval_add,eval_mul,eval_X,eval_one] <;> omega
  rw [code,eval_add,eval_one]
  omega

theorem head_red (w : List Bool) : code (false :: w) ≠ 0 := by
  intro h
  have a := present w
  rw [h,eval_zero] at a
  exact lt_irrefl _ a

theorem head_color (w v : List Bool) : code (false :: w) ≠ code (true :: v) := by
  intro h
  have a := present w
  rw [h,code,eval_mul,eval_X,mul_zero] at a
  exact lt_irrefl _ a

theorem recover {w v : List Bool} (h : depth w = depth v) (k : code w = code v) : w = v := by
  induction w generalizing v with
  | nil =>
    match v with
    | [] => rfl
    | false :: v => exact False.elim (head_red _ k.symm)
    | true :: v => simp [depth] at h
  | cons c w ih =>
    match c, v with
    | false, [] => exact False.elim (head_red _ k)
    | true, [] => simp [depth] at h
    | false, true :: v => exact False.elim (head_color _ _ k)
    | true, false :: v => exact False.elim (head_color _ _ k.symm)
    | false, false :: v =>
      rw [code,code] at k
      exact congrArg (List.cons false) (ih h (add_right_cancel k))
    | true, true :: v =>
      rw [code,code] at k
      rw [depth,depth] at h
      exact congrArg (List.cons true) (ih (Nat.add_right_cancel h) (mul_right_cancel₀ X_ne_zero k))

theorem block (w : List Bool) (n : ℕ) :
    code (List.replicate n false ++ w) = code w + n ∧
      depth (List.replicate n false ++ w) = depth w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,code,depth,ih.1,ih.2,Nat.cast_succ,add_assoc]
    exact ⟨rfl,rfl⟩

theorem realize (p : ℤ[X]) :
    ∃ w v, depth w = depth v ∧ code w - code v = p := by
  induction p using Polynomial.recOnHorner with
  | M0 => exact ⟨[],[],rfl,sub_self _⟩
  | MC p a _ _ ih =>
    obtain ⟨w,v,k,h⟩ := ih
    cases a with
    | ofNat n =>
      refine ⟨List.replicate n false ++ w,v,((block w n).2).trans k,?_⟩
      rw [(block w n).1,← h,Int.ofNat_eq_natCast,map_natCast]
      ring
    | negSucc n =>
      refine ⟨w,List.replicate (n+1) false ++ v,k.trans (block v (n+1)).2.symm,?_⟩
      rw [(block v _).1,← h,Int.negSucc_eq,map_neg,map_add,map_natCast,map_one,Nat.cast_succ]
      ring
  | MX p _ ih =>
    obtain ⟨w,v,k,h⟩ := ih
    exact ⟨true::w,true::v,congrArg (·+1) k,by rw [code,code,← h,sub_mul]⟩

end
end Radar.Radiation.Signal.Menu
