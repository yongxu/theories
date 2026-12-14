import Loop

/-! Splitting along the constant direction. Nothing in update distinguishes
that direction. The hypotheses below describe initial data, not a schedule. -/
namespace Return
noncomputable section
open Matrix Finset
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

structure Balanced (C : Matrix I J ℝ) (d e : ℝ) : Prop where
  rows : ∀ i, ∑ j, C i j = 0
  cols : ∀ j, ∑ i, C i j = 0
  dot : ∀ j l, ∑ i, C i j * C i l = (if j = l then d else 0) - e

def mix (C : Matrix I J ℝ) (x y : ℝ) : Matrix I J ℝ :=
  .of fun i j => x * C i j + y

def iterateGain (r x : ℝ) := x * turn (r*x^2)
def bulk (I J : Type*) [Fintype I] [Fintype J] : ℝ :=
  Fintype.card I * (Fintype.card J : ℝ) / 2

variable {C : Matrix I J ℝ} {d e : ℝ} (b : Balanced C d e)
include b

theorem Balanced.right (x y : ℝ) (j l : J) :
    ((mix C x y)ᵀ * mix C x y) j l =
      (if j = l then x^2*d else 0) + (Fintype.card I * y^2 - x^2*e) := by
  have eq (i : I) : mix C x y i j * mix C x y i l =
      x^2 * (C i j * C i l) + x*y * C i j + x*y * C i l + y^2 := by
    simp only [mix,of_apply]; ring
  rw [Matrix.mul_apply]
  simp only [transpose_apply,eq,sum_add_distrib,← mul_sum,b.cols,b.dot,sum_const,
    card_univ,nsmul_eq_mul]
  split <;> ring

theorem Balanced.left (x y : ℝ) (i k : I) :
    response (mix C x y) i k =
      x^2 * response C i k + Fintype.card J * y^2 / 2 := by
  have eq (j : J) : mix C x y i j * mix C x y k j =
      x^2 * (C i j * C k j) + x*y * C i j + x*y * C k j + y^2 := by
    simp only [mix,of_apply]; ring
  rw [entry,entry]
  simp only [eq,sum_add_distrib,← mul_sum,b.rows,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem Balanced.step (x y : ℝ) (zero : d = Fintype.card J * e) :
    update (mix C x y) =
      mix C (iterateGain (d/2) x) (iterateGain (bulk I J) y) := by
  have row (i : I) : ∑ j, mix C x y i j = Fintype.card J * y := by
    simp [mix,sum_add_distrib,← mul_sum,b.rows]
  rw [raw]
  ext i j
  have dot : (mix C x y * ((mix C x y)ᵀ * mix C x y)) i j =
      mix C x y i j * (x^2*d) +
      (Fintype.card J * y) * (Fintype.card I * y^2 - x^2*e) := by
    rw [Matrix.mul_apply]
    simp only [b.right,mul_add,sum_add_distrib,← sum_mul,row,mul_ite,mul_zero,
      sum_ite_eq',mem_univ,if_true]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,dot]
  simp only [mix,of_apply,iterateGain,turn,bulk,zero]
  ring

theorem Balanced.orbit (x y : ℝ) (zero : d = Fintype.card J * e) (n : Nat) :
    update^[n] (mix C x y) =
      mix C ((iterateGain (d/2))^[n] x) ((iterateGain (bulk I J))^[n] y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,b.step _ _ zero,
      Function.iterate_succ_apply',Function.iterate_succ_apply']

omit b in
theorem energy (r x : ℝ) (n : Nat) :
    r*((iterateGain r)^[n] x)^2 = gain^[n] (r*x^2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih,iterateGain,gain,turn]
    ring

end
end Return
