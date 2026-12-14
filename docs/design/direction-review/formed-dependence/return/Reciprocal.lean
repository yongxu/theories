import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both the input and output of a round are the same rectangular array.
The loop response used in the round is computed, not stored. -/
namespace Return
noncomputable section
open Matrix Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Units in which the two contributions of a pair have total squared size 2. -/
def response (B : Matrix I J ℝ) := (1/2 : ℝ) • (B * Bᵀ)

def update (B : Matrix I J ℝ) :=
  (3/2 : ℝ) • B - (1/2 : ℝ) • (response B * B)

/-- In the assumed linear-plus-one-return family of corrections,
keeping the unit mode and removing its first-order error fix both gains.
The two probes are finite symmetric differences at the level of coefficients. -/
theorem calibration (a b : ℝ) :
    (∀ e : ℝ, a * (1+e) + b * (1+e)^3 = 1 + b * e^2 * (3+e)) ↔
      a = 3/2 ∧ b = -(1/2) := by
  constructor
  · intro h
    constructor <;> linarith [h 0,h 1]
  · rintro ⟨rfl,rfl⟩ e
    ring

theorem raw (B : Matrix I J ℝ) :
    update B = (3/2 : ℝ) • B - (1/4 : ℝ) • (B * (Bᵀ * B)) := by
  rw [update,response,Matrix.smul_mul,smul_smul,Matrix.mul_assoc]
  norm_num

omit [Fintype I] in
theorem entry (B : Matrix I J ℝ) (i k : I) :
    response B i k = (∑ j, B i j * B k j) / 2 := by
  simp only [response,Matrix.smul_apply,Matrix.mul_apply,Matrix.transpose_apply,smul_eq_mul]
  ring

omit [Fintype I] in
theorem reciprocal (B : Matrix I J ℝ) (i k : I) : response B i k = response B k i := by
  rw [entry,entry]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

def erase [DecidableEq I] (B : Matrix I J ℝ) (k : I) : Matrix I J ℝ :=
  .of fun i j => if i = k then 0 else B i j

/-- Removing a whole contributor and recomputing every response, including
the response matrix itself. This equality does not freeze any coefficient. -/
theorem deletion [DecidableEq I] (B : Matrix I J ℝ) {i k : I} (ne : i ≠ k) (j : J) :
    update (erase B k) i j - update B i j = response B i k * B k j / 2 := by
  have split : (response B * B) i j =
      response B i k * B k j + (response (erase B k) * erase B k) i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply,← add_sum_erase _ _ (mem_univ k),
      ← add_sum_erase _ (fun l => response (erase B k) i l * erase B k l j) (mem_univ k)]
    have z : erase B k k j = 0 := by simp [erase]
    rw [z,mul_zero,zero_add]
    congr 1
    apply sum_congr rfl
    intro l hl
    simp [entry,erase,ne,(mem_erase.mp hl).1]
  simp only [update,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,split,
    show erase B k i j = B i j by simp [erase,ne]]
  ring

def Acts [DecidableEq I] (B : Matrix I J ℝ) (k i : I) :=
  ∃ j, update (erase B k) i j ≠ update B i j

theorem acts_iff [DecidableEq I] (B : Matrix I J ℝ) {i k : I} (ne : i ≠ k) :
    Acts B k i ↔ response B i k ≠ 0 := by
  constructor
  · rintro ⟨j,h⟩ z
    apply h
    apply sub_eq_zero.mp
    rw [deletion B ne,z,zero_mul,zero_div]
  · intro h
    have some : ∃ j, B k j ≠ 0 := by
      by_contra! all
      exact h (by simp [entry,all])
    obtain ⟨j,n⟩ := some
    refine ⟨j,fun e => ?_⟩
    have eq := deletion B ne j
    rw [e,sub_self] at eq
    exact div_ne_zero (mul_ne_zero h n) (by norm_num : (2:ℝ) ≠ 0) eq.symm

end
end Return
