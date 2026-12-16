import OddPaths

/-! Why an MLP can fail in the opposite direction. No assumption of
positive weights. Apply only after checking the endpoint gap and the
norm of the saved parameters. Arithmetic here is over the reals. -/
noncomputable section
namespace Composite.Invitation.Readout
open Finset
variable {I J : Type} [Fintype I] [Fintype J]

structure Model (I J : Type) where
  row : J → I → ℝ
  bias : J → ℝ
  coeff : J → ℝ
  shift : ℝ

def dot (w : I → ℝ) (b : ℝ) (x : I → ℝ) := b + ∑ i, w i * x i

def evaluate (m : Model I J) (x : I → ℝ) :=
  dot m.coeff m.shift (fun j => max 0 (dot (m.row j) (m.bias j) x))

def bound (m : Model I J) := ∑ j, |m.coeff j| * ∑ i, |m.row j i|

theorem row_bound (w x y r : I → ℝ) (b : ℝ) (h : ∀ i, |x i - y i| ≤ r i) :
    |dot w b x - dot w b y| ≤ ∑ i, |w i| * r i := by
  simp only [dot,add_sub_add_left_eq_sub,← sum_sub_distrib,← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem clipping (x y : ℝ) : |max 0 x - max 0 y| ≤ |x-y| := by
  have a := le_abs_self (x-y)
  have b := neg_le_abs (x-y)
  have c := abs_nonneg (x-y)
  rw [abs_le,max_def,max_def]
  split_ifs <;> constructor <;> linarith

theorem stable (m : Model I J) {x y : I → ℝ} {e : ℝ}
    (h : ∀ i, |x i - y i| ≤ e) : |evaluate m x - evaluate m y| ≤ bound m * e := by
  unfold evaluate bound
  rw [sum_mul]
  simp_rw [mul_assoc]
  apply row_bound
  intro j
  rw [sum_mul]
  exact (clipping _ _).trans (row_bound _ _ _ (fun _ => e) _ h)

/-- Each old coordinate and each pure added-block coordinate lies in
[0,1]. If there are at least 56 times as many new points as old ones,
the mixture lies within 1/57 of the new block alone. -/
theorem small_original (n k x a : ℝ) (p : 0 < n) (many : 56*n ≤ k)
    (u : 0 ≤ x) (v : x ≤ 1) (r : 0 ≤ a) (s : a ≤ 1) :
    |(n*x+k*a)/(n+k)-a| ≤ 1/57 := by
  have t : 0 < n+k := by linarith
  have h : (n*x+k*a)/(n+k)-a = n*(x-a)/(n+k) := by
    rw [div_sub' t.ne']
    congr 1
    ring
  rw [h,abs_div,abs_of_pos t,abs_mul,abs_of_pos p,div_le_iff₀ t]
  have z : |x-a| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  linarith only [mul_le_mul_of_nonneg_left z p.le,many]

/-- These numerical premises are calculated by endpoint.py using
the exact dyadic values in each saved model. No training is assumed. -/
theorem wrong_choice (m : Model I J) (x y a b : I → ℝ)
    (weight : bound m < 183)
    (gap : 6526/1000 < evaluate m a - evaluate m b)
    (u : ∀ i, |x i - a i| ≤ 1/57)
    (v : ∀ i, |y i - b i| ≤ 1/57) :
    evaluate m y < evaluate m x := by
  obtain ⟨l,_⟩ := abs_le.mp (stable m u)
  obtain ⟨_,r⟩ := abs_le.mp (stable m v)
  linarith

end Composite.Invitation.Readout
