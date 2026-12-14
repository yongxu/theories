import Contact
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Coupling is tested by a change of order of two single-site actions.
No relation on pairs occurs in either action. -/
namespace Division
open Equiv

abbrev Stock (I K : Type) := I → K → ℤ
variable {I K : Type} [Fintype K]

structure Packet (K : Type) where
  x : ℤ
  w : K → ℤ
  y : ℤ

def gain (u v : K → ℤ) := -∑ k, u k * v k

theorem swap (u v : K → ℤ) : gain u v = gain v u := by
  simp only [gain,mul_comm]

def push (u : K → ℤ) : Perm (Packet K) where
  toFun p := ⟨p.x, fun k => p.w k + p.x * u k, p.y⟩
  invFun p := ⟨p.x, fun k => p.w k - p.x * u k, p.y⟩
  left_inv p := by simp
  right_inv p := by simp

def sample (v : K → ℤ) : Perm (Packet K) where
  toFun p := ⟨p.x,p.w,p.y + gain p.w v⟩
  invFun p := ⟨p.x,p.w,p.y - gain p.w v⟩
  left_inv p := by simp
  right_inv p := by simp

def cycle (u v : K → ℤ) := (sample v)⁻¹ * (push u)⁻¹ * sample v * push u

theorem pulse (u v : K → ℤ) (p : Packet K) :
    cycle u v p = ⟨p.x,p.w,p.y + p.x * gain u v⟩ := by
  have e : gain (fun k => p.w k + p.x * u k) v = gain p.w v + p.x * gain u v := by
    simp only [gain,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  change Packet.mk p.x (fun k => p.w k + p.x * u k - p.x * u k)
    (p.y + gain (fun k => p.w k + p.x * u k) v -
      gain (fun k => p.w k + p.x * u k - p.x * u k) v) = _
  simp only [add_sub_cancel_right,e]
  congr 1
  ring

theorem zero_iff (u v : K → ℤ) : cycle u v = 1 ↔ gain u v = 0 := by
  constructor
  · intro h
    have e := pulse u v ⟨1,fun _ => 0,0⟩
    rw [h] at e
    simpa using (congrArg Packet.y e).symm
  · intro h
    ext p : 1
    rw [pulse,h,mul_zero,add_zero]; rfl

theorem effective (u v : K → ℤ) :
    Contact.carry (push u) (sample v) ≠ sample v ↔ gain u v ≠ 0 := by
  rw [ne_eq,Contact.fixed,ne_eq,← zero_iff,cycle]
  apply not_congr
  change push u * sample v = sample v * push u ↔ _
  rw [mul_assoc,← mul_inv_rev,inv_mul_eq_one,eq_comm]

def Meets (s : Stock I K) (i j : I) := i ≠ j ∧ gain (s i) (s j) ≠ 0

theorem occurrence (s : Stock I K) (i j : I) :
    Meets s i j ↔ i ≠ j ∧ Contact.carry (push (s i)) (sample (s j)) ≠ sample (s j) := by
  rw [effective]; rfl

theorem Meets.rev {s : Stock I K} {i j : I} (h : Meets s i j) : Meets s j i :=
  ⟨h.1.symm, by rw [swap]; exact h.2⟩

end Division
