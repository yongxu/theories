import Range
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! The response is recomputed at every round. Polynomial evaluation on the
initial response is a consequence, not a frozen-response approximation. -/
namespace Pulse
noncomputable section
open Polynomial Matrix Return

/-- Degree and leading coefficient counts, without natural-number division. -/
def count (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + (2*r+1) * count r n

theorem count_identity (r n : ℕ) : 2 * (r * count r n) + 1 = (2*r+1)^n := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count,pow_succ,← ih]; ring

def iterPoly (p : ℝ[X]) : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => p.comp (X * iterPoly p n ^ 2) * iterPoly p n

theorem sizes {p : ℝ[X]} (hp : p ≠ 0) (n : ℕ) :
    iterPoly p n ≠ 0 ∧
    (iterPoly p n).natDegree = p.natDegree * count p.natDegree n ∧
    (iterPoly p n).leadingCoeff = p.leadingCoeff ^ count p.natDegree n := by
  induction n with
  | zero => simp [count, iterPoly]
  | succ n ih =>
    let q := iterPoly p n
    have hq : q ≠ 0 := ih.1
    have deg : (X * q ^ 2).natDegree = 1 + 2 * q.natDegree := by
      rw [natDegree_mul X_ne_zero (pow_ne_zero 2 hq),natDegree_X,natDegree_pow]
    have lead : (p.comp (X * q ^ 2)).leadingCoeff =
        p.leadingCoeff * (q.leadingCoeff ^ 2) ^ p.natDegree := by
      rw [leadingCoeff_comp (by rw [deg]; omega),leadingCoeff_mul,leadingCoeff_X,
        leadingCoeff_pow,one_mul]
    have nz : p.comp (X * q ^ 2) ≠ 0 := by
      apply leadingCoeff_ne_zero.mp
      rw [lead]
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp)
        (pow_ne_zero _ (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hq)))
    rw [iterPoly]
    refine ⟨mul_ne_zero nz hq,?_,?_⟩
    · rw [natDegree_mul nz hq,natDegree_comp,deg]
      dsimp only [q]
      rw [ih.2.1,count]
      ring
    · rw [leadingCoeff_mul,lead]
      dsimp only [q]
      rw [ih.2.2,count,← pow_mul,← pow_mul,← mul_assoc,← pow_succ',← pow_add]
      congr 1
      ring

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

def run (p : ℝ[X]) (B : Matrix I J ℝ) : Matrix I J ℝ :=
  aeval (response B) p * B

theorem symmEval (B : Matrix I J ℝ) (p : ℝ[X]) :
    (aeval (response B) p)ᵀ = aeval (response B) p := by
  have h : (response B)ᵀ = response B := Matrix.ext fun i j => reciprocal B j i
  rw [aeval_eq_sum_range]
  simp only [transpose_sum,transpose_smul,transpose_pow,h]

theorem response_run (B : Matrix I J ℝ) (p : ℝ[X]) :
    response (run p B) = aeval (response B) (X * p ^ 2) := by
  have eq : X * p ^ 2 = p * X * p := by ring
  rw [eq,map_mul,map_mul,aeval_X,run]
  let A := aeval (response B) p
  have h : Aᵀ = A := symmEval B p
  change response (A * B) = A * response B * A
  simp only [response,transpose_mul,h,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

theorem iterate (p : ℝ[X]) (B : Matrix I J ℝ) (n : ℕ) :
    (run p)^[n] B = run (iterPoly p n) B := by
  induction n with
  | zero => simp [iterPoly,run]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,iterPoly]
    unfold run at *
    rw [map_mul,aeval_comp,Matrix.mul_assoc,← response_run]
    rfl

def law : ℝ[X] := C (3/2) - C (1/2) * X

theorem law_update : (run law : Matrix I J ℝ → Matrix I J ℝ) = Return.update := by
  funext B
  simp only [run, law, map_sub, map_mul, aeval_C, aeval_X,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_mul, Return.update]

theorem degree_law : law.natDegree = 1 := by
  have n : (C (1/2:ℝ) * X).natDegree = 1 := by
    rw [natDegree_mul (by simp) X_ne_zero, natDegree_C, natDegree_X]
  rw [law, sub_eq_add_neg, natDegree_add_eq_right_of_natDegree_lt (by
    rw [natDegree_C,natDegree_neg,n]; decide), natDegree_neg,n]

theorem law_ne : law ≠ 0 := by
  intro h
  have eq := degree_law
  rw [h,natDegree_zero] at eq
  contradiction

theorem degree_iter (n : ℕ) : (iterPoly law n).natDegree = count 1 n := by
  rw [(sizes law_ne n).2.1,degree_law,one_mul]

theorem radius (n : ℕ) : 2 * count 1 n + 1 = 3 ^ n := by
  simpa using count_identity 1 n

end
end Pulse
