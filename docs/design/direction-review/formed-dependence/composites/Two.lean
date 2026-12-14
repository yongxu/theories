import Catalysis

/-! Two involutions. Indices denote products for the proofs.
The execution rule in Catalysis has no integer index. -/
namespace Composite

structure Two (G : Type*) [Group G] where
  a : G
  b : G
  aa : a * a = 1
  bb : b * b = 1

namespace Two
variable {G : Type*} [Group G] (d : Two G)

def r := d.b * d.a
def f (n : Nat) := d.r^n * d.a
def Free := Function.Injective (fun n : Nat => d.r^n)

@[simp] theorem zero : d.f 0 = d.a := by simp [f]
@[simp] theorem one : d.f 1 = d.b := by simp [f,r,mul_assoc,d.aa]
theorem forward (n : Nat) : d.r * d.f n = d.f (n+1) := by
  rw [f,f,pow_succ',mul_assoc]
theorem extract (n : Nat) : d.f n * d.a = d.r^n := by simp [f,mul_assoc,d.aa]

theorem turn : d.a * d.r = d.r⁻¹ * d.a := by
  have l : d.a⁻¹ = d.a := inv_eq_of_mul_eq_one_right d.aa
  have m : d.b⁻¹ = d.b := inv_eq_of_mul_eq_one_right d.bb
  rw [r,mul_inv_rev,l,m,mul_assoc]

theorem reverse_power (n : Nat) : d.a * d.r^n = (d.r^n)⁻¹ * d.a := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = d.a * (d.r^n * d.r) := by rw [pow_succ]
      _ = (d.r^n)⁻¹ * (d.r⁻¹ * d.a) := by rw [← mul_assoc,ih,mul_assoc,d.turn]
      _ = _ := by rw [pow_succ',mul_inv_rev,mul_assoc]

theorem back (n : Nat) : d.f n * d.r^n = d.a := by
  rw [f,mul_assoc,reverse_power,← mul_assoc,mul_inv_cancel,one_mul]

theorem self (n : Nat) : d.f n * d.f n = 1 := by
  rw [show d.f n * d.f n = d.f n * (d.r^n*d.a) from rfl,← mul_assoc,d.back,d.aa]

variable {d} (fr : d.Free)
include fr

theorem Free.wake : d.b * d.a ≠ d.a * d.b := by
  intro h
  have small : d.r^2 = d.r^0 := by
    rw [pow_two,r,pow_zero,mul_assoc,← mul_assoc d.a,h.symm,mul_assoc,d.aa,mul_one,d.bb]
  exact (by decide : 2 ≠ (0:Nat)) (fr small)

theorem Free.clash (n : Nat) : d.r * d.f n ≠ d.f n * d.r := by
  intro h
  have eq : d.r * d.a = d.a * d.r := by
    apply mul_left_cancel (a := d.r^n)
    rw [← mul_assoc,← pow_succ,pow_succ',mul_assoc,← f,h,f,mul_assoc]
  have b : d.r = d.r⁻¹ := mul_right_cancel (eq.trans d.turn)
  have e : d.r^2 = d.r^0 := by
    rw [pow_two,pow_zero]
    exact (congrArg (· * d.r) b).trans (inv_mul_cancel _)
  exact (by decide : 2 ≠ (0:Nat)) (fr e)

theorem Free.separate (n m : Nat) : d.f n ≠ d.r^m := by
  intro h
  apply fr.clash n
  rw [h,← pow_succ,← pow_succ']

theorem Free.diff {n m : Nat} (h : n ≠ m) : d.f n ≠ d.f m :=
  fun e => h (fr (mul_right_cancel e))

theorem Free.odd {n : Nat} (nz : n ≠ 0) : d.f n * d.a ≠ d.a * d.f n := by
  intro h
  have e : (d.r^n) * (d.r^n) = 1 := by
    rw [← d.extract n,mul_assoc,← mul_assoc d.a,← h,mul_assoc,d.aa,mul_one,d.self]
  rw [← pow_add] at e
  have t := fr (show d.r^(n+n) = d.r^0 by rw [pow_zero,e])
  omega

end Two
end Composite
