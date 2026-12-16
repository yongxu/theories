import Comparison

/-! Compare two dynamics from an arbitrary common rectangular input.
Agreement at the second update implies agreement at all times. It also
forces period dividing two from the first update onward. -/
namespace Return
open Matrix Finset
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem squares {M : Matrix I J ℝ} (h : M * Mᵀ = 0) : M = 0 := by
  ext i j
  have d : ∑ k, M i k * M i k = 0 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun h i) i
  have z := (sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (M i k))).mp d j (mem_univ j)
  exact mul_self_eq_zero.mp z

/-- A matrix with columns in the column space of B that is orthogonal
to every column of B must vanish. No invertibility is needed. -/
theorem detected (B Y : Matrix I J ℝ)
    (inside : ∀ X : Matrix I I ℝ, X * B = 0 → X * Y = 0)
    (off : response B * Y = 0) : Y = 0 := by
  have e : B * (Bᵀ * Y) = 0 := by
    rw [response,Matrix.smul_mul,Matrix.mul_assoc] at off
    exact (smul_eq_zero.mp off).resolve_left (by norm_num)
  have z : Yᵀ * B = 0 := by
    apply squares
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,e,Matrix.mul_zero]
  have a := inside (Y * Yᵀ) (by rw [Matrix.mul_assoc,z,Matrix.mul_zero])
  have b : Y * Yᵀ = 0 := by
    apply squares
    rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc,a,Matrix.zero_mul]
  exact squares b

variable [DecidableEq I]

theorem commutes (B : Matrix I J ℝ) :
    response B * correct B = correct B * response B := by
  rw [correct,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]

theorem vanishes (B : Matrix I J ℝ) (X : Matrix I I ℝ) (h : X * B = 0) :
    X * correct B * B = 0 := by
  rw [Matrix.mul_assoc,← rewrite_step,raw,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,
    ← Matrix.mul_assoc,h,Matrix.zero_mul,smul_zero,smul_zero,sub_zero]

theorem held_step (B C : Matrix I J ℝ) : held B C = correct B * C := by
  rw [held,correct,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul]

omit [DecidableEq I] in
theorem same_product {B X : Matrix I J ℝ} (h : update X = held B X) :
    response X * X = response B * X := by
  ext i j
  have e := congrFun (congrFun h i) j
  simp only [update,held,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at e
  linarith

theorem cycle (B : Matrix I J ℝ) (agree : update (update B) = held B (update B)) :
    held B (held B (update B)) = update B := by
  let C := update B
  let D := correct B
  have matchC : response C * C = response B * C := same_product agree
  rw [held_step,held_step]
  apply sub_eq_zero.mp
  apply detected B
  · intro X h
    rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,show update B = D * B from rewrite_step B]
    have l := vanishes B X h
    have m := vanishes B (X*D) l
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc]
    exact sub_eq_zero.mpr ((vanishes B (X*D*D) m).trans l.symm)
  · rw [Matrix.mul_sub,← Matrix.mul_assoc,commutes,Matrix.mul_assoc,
      ← Matrix.mul_assoc (response B),commutes,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,← matchC]
    have e : response C = D * D * response B := by
      rw [show C = update B from rfl,closes,Matrix.mul_assoc,commutes,← Matrix.mul_assoc]
    exact sub_eq_zero.mpr (congrArg (· * C) e.symm)

theorem next_commutes (B : Matrix I J ℝ) :
    response (update B) * correct B = correct B * response (update B) := by
  rw [closes]
  calc
    _ = correct B * ((response B * correct B) * correct B) := by simp only [Matrix.mul_assoc]
    _ = correct B * ((correct B * response B) * correct B) := by rw [commutes]

theorem same_response (B : Matrix I J ℝ) (agree : update (update B) = held B (update B)) :
    response (held B (update B)) = response (update B) := by
  let C := update B
  let D := correct B
  have commute : response C * D = D * response C := next_commutes B
  have self : Dᵀ = D := by
    simp only [D,correct,transpose_sub,transpose_smul,transpose_one,
      show (response B)ᵀ = response B from Matrix.ext fun i j => reciprocal B j i]
  have done2 : D * (D * C) = C := by simpa only [held_step] using cycle B agree
  rw [held_step]
  change response (D * C) = response C
  have e : response (D*C) = D * (response C * D) := by
    rw [response,response,transpose_mul,self,Matrix.smul_mul,Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
  rw [e,commute,response,Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,Matrix.mul_assoc D D C,done2]

theorem two_rounds (B : Matrix I J ℝ) :
    update (update B) = held B (update B) ↔
    ∀ n : Nat, update^[n] B = (held B)^[n] B := by
  constructor
  · intro agree
    have step : update (held B (update B)) = update B := by
      rw [update,same_response B agree]
      change held (update B) (held B (update B)) = update B
      rw [held_step,held_step]
      have x : correct (update B) * correct B = correct B * correct (update B) := by
        have e := next_commutes B
        change ((3/2:ℝ) • (1 : Matrix I I ℝ) - (1/2:ℝ) • response (update B)) * _ = _
        rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,e]
        rw [show correct (update B) = (3/2:ℝ) • (1 : Matrix I I ℝ) - (1/2:ℝ) • response (update B) from rfl,
          Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one]
      rw [← Matrix.mul_assoc,x,Matrix.mul_assoc,← rewrite_step,agree,← held_step,cycle B agree]
    have all (n : Nat) : update^[n+1] B = (held B)^[n+1] B ∧
        (update^[n+1] B = update B ∨ update^[n+1] B = held B (update B)) := by
      induction n with
      | zero => exact ⟨rfl,.inl rfl⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply' update (n+1),Function.iterate_succ_apply' (held B) (n+1),
          ← ih.1]
        rcases ih.2 with e|e
        · rw [e,agree]; exact ⟨rfl,.inr rfl⟩
        · rw [e,step,cycle B agree]; exact ⟨rfl,.inl rfl⟩
    rintro (_|n)
    · rfl
    · exact (all n).1
  · intro all; exact all 2

theorem repeats (B : Matrix I J ℝ) (agree : update (update B) = held B (update B)) (n : Nat) :
    update^[n+3] B = update^[n+1] B := by
  have e : update^[3] B = update B :=
    ((two_rounds B).mp agree 3).trans (cycle B agree)
  rw [Function.iterate_add_apply,Function.iterate_add_apply update n 1,e]
  rfl

omit [DecidableEq I] [Fintype I] in
theorem rescale (C : Matrix I J ℝ) (a : ℝ) :
    response (a • C) = a^2 • response C := by
  rw [response,response,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul a,
    ← pow_two,smul_comm]

omit [DecidableEq I] in
/-- When a nonzero state would give the same next reading under both
rules, a single common change in magnitude separates them. -/
theorem probe {B C : Matrix I J ℝ} (same : update C = held B C)
    (live : C ≠ 0) (a : ℝ) (nz : a ≠ 0) (change : a^2 ≠ 1) :
    update (a • C) ≠ held B (a • C) := by
  intro h
  have m := same_product h
  rw [rescale,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,← same_product same] at m
  apply live
  apply detected C _ (fun X hx => hx)
  ext i j
  have e := congrFun (congrFun m i) j
  simp only [Matrix.smul_apply,smul_eq_mul] at e
  have p : a * (a^2 - 1) * (response C * C) i j = 0 := by linarith
  exact (mul_eq_zero.mp p).resolve_left (mul_ne_zero nz (sub_ne_zero.mpr change))

end
end Return
