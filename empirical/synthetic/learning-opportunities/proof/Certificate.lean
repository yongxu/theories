import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic

/-! Sufficient certificates on the whole ball. Measurements may have bounded error.
A certificate is a linear combination of the constraint rows. Over the admissible
set its value has a ceiling, yet matching the observation and any nonnegative
signed score would place it above that ceiling. -/
set_option autoImplicit false
namespace Asked.Certificate
open Finset
variable {ι κ K : Type} [Field K]

def product (s : Finset ι) (v z : ι → K) := ∑ i ∈ s, v i * z i

def size (s : Finset ι) (z : ι → K) := ∑ i ∈ s, z i ^ 2

def combine (r : Finset κ) (B : κ → ι → K) (y : κ → K) : ι → K :=
  fun i => ∑ j ∈ r, y j * B j i

theorem transpose (s : Finset ι) (r : Finset κ) (B : κ → ι → K) (y : κ → K) (z : ι → K) :
    product s (combine r B y) z = product r y (fun j => product s (B j) z) := by
  simp only [product, combine, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem force (s : Finset ι) (v z : ι → K) (R b signed : K)
    (budget : size s z ≤ R) (positive : 0 ≤ b)
    (gap : size s v * R < b^2)
    (obs : b + signed ≤ product s v z) :
    signed < 0 := by
  apply lt_of_not_ge
  intro bad
  have le : b ≤ product s v z := le_trans (le_add_of_nonneg_right bad) obs
  have bound : product s v z ^ 2 ≤ size s v * size s z :=
    Finset.sum_mul_sq_le_sq_mul_sq s v z
  have nonneg : 0 ≤ size s v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  exact (not_lt_of_ge ((pow_le_pow_left₀ positive le 2).trans
    (bound.trans (mul_le_mul_of_nonneg_left budget nonneg)))) gap

/-- The errors may be correlated. A rowwise bound on their contributions suffices. -/
theorem certified (s : Finset ι) (r : Finset κ) (B : κ → ι → K)
    (y t loss c : κ → K) (z : ι → K) (R a : K)
    (budget : size s z ≤ R)
    (observed : ∀ j ∈ r,
      (y j * t j - loss j) + y j * c j * a ≤ y j * product s (B j) z)
    (positive : 0 ≤ product r y t - ∑ j ∈ r, loss j)
    (gap : size s (combine r B y) * R < (product r y t - ∑ j ∈ r, loss j)^2) :
    product r y c * a < 0 := by
  apply force s _ z _ _ _ budget positive gap
  rw [transpose]
  simpa only [product, sum_add_distrib, sum_sub_distrib, sum_mul] using
    (Finset.sum_le_sum observed)

end Asked.Certificate
