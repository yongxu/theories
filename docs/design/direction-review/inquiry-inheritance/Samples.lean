import Ternary
import WordEvidence

/-!
# Two coordinates from one file of ternary outcomes

Each trial returns one of the three outcomes of the same meter. The
recursion adds both scores from that outcome. Successive trials draw
independently from p. When p is a posterior predictive law, this requires
independent repetitions of that conditional experiment, including the
hidden source draw. A single persistent unknown preparation may correlate
the trials and is outside this sampling assumption.

The estimator uses only the recorded outcomes and their count. It is a
real vector, which can lie outside the physically admissible disk.
-/

namespace Samples
open Dao.Analysis.Probability ContactEcho EchoPrediction
noncomputable section

def dx : Fin 3 → ℝ := ![1, 1, -5/3]
def dy : Fin 3 → ℝ := ![2, -2, 0]

variable (p : FinDist (Fin 3))

/-- Expectation of a test on the two running totals. -/
def jointReplay : ℕ → ℝ → ℝ → (ℝ → ℝ → ℝ) → ℝ
  | 0, a, b, test => test a b
  | n+1, a, b, test =>
    ∑ o, p.w o * jointReplay n (a + dx o) (b + dy o) test

/-- Tests receive both sample means, based on the same n observations. -/
def estimate (n : ℕ) (test : ℝ → ℝ → ℝ) :=
  jointReplay p n 0 0 (fun a b => test (a / n) (b / n))

def sqError (X Y x y : ℝ) := (x-X)^2 + (y-Y)^2

theorem marginalX (n : ℕ) (a b : ℝ) (f : ℝ → ℝ) :
    jointReplay p n a b (fun x _ => f x) = WordEvidence.replay p dx n a f := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [jointReplay, ih, WordEvidence.replay]

theorem marginalY (n : ℕ) (a b : ℝ) (g : ℝ → ℝ) :
    jointReplay p n a b (fun _ y => g y) = WordEvidence.replay p dy n b g := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [jointReplay, ih, WordEvidence.replay]

private theorem additive (n : ℕ) (a b : ℝ) (f g : ℝ → ℝ → ℝ) :
    jointReplay p n a b (fun x y => f x y + g x y) =
      jointReplay p n a b f + jointReplay p n a b g := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [jointReplay, ih, mul_add, Finset.sum_add_distrib]

/-- Transfer a pointwise comparison to the law of the common file. -/
theorem compare (n : ℕ) (f g : ℝ → ℝ → ℝ) (c : ℝ)
    (h : ∀ x y, f x y ≤ c * g x y) :
    estimate p n f ≤ c * estimate p n g := by
  have aux (m : ℕ) (a b : ℝ) :
      jointReplay p m a b (fun u v => f (u/n) (v/n)) ≤
        c * jointReplay p m a b (fun u v => g (u/n) (v/n)) := by
    induction m generalizing a b with
    | zero => exact h _ _
    | succ m ih =>
      rw [jointReplay, jointReplay, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_left_comm c]
      exact mul_le_mul_of_nonneg_left (ih _ _) (p.nonneg i)
  exact aux n 0 0

theorem moments (X Y : ℝ) (law : ∀ i, p.w i = Ternary.code X Y i) :
    (∑ i, p.w i * dx i) = X ∧
    (∑ i, p.w i * dy i) = Y ∧
    (∑ i, p.w i * ((dx i)^2 + (dy i)^2)) = 25/6 + 5*X/6 := by
  refine ⟨?_,?_,?_⟩ <;>
    norm_num [law, Ternary.code, dx, dy, Fin.sum_univ_three, Matrix.cons_val_two] <;> ring

private theorem divide (d : Fin 3 → ℝ) (n : ℕ) (a : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    WordEvidence.replay p d n a (fun x => f x / c) =
      WordEvidence.replay p d n a f / c := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [WordEvidence.replay, ih, ← mul_div_assoc, ← Finset.sum_div]

private theorem average (d : Fin 3 → ℝ) (u : ℝ) (m : ∑ i, p.w i * d i = u)
    {n : ℕ} (hn : 0 < n) :
    WordEvidence.replay p d n 0 (fun a => a / n) = u := by
  have aux (k : ℕ) (start : ℝ) :
      WordEvidence.replay p d k start (fun a => a) = start + k*u := by
    induction k generalizing start with
    | zero => simp [WordEvidence.replay]
    | succ k ih =>
      simp only [WordEvidence.replay, ih, mul_add, Finset.sum_add_distrib,
        ← Finset.sum_mul, p.sumEqOne, m, Nat.cast_succ]
      ring
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [divide p d n 0 (fun a => a) n, aux, zero_add, mul_div_cancel_left₀ _ pos.ne']

theorem unbiased (X Y : ℝ) (law : ∀ i, p.w i = Ternary.code X Y i)
    {n : ℕ} (hn : 0 < n) :
    estimate p n (fun x _ => x) = X ∧ estimate p n (fun _ y => y) = Y := by
  obtain ⟨mx,my,_⟩ := moments p X Y law
  unfold estimate
  rw [marginalX p n 0 0 (fun x => x / n), marginalY p n 0 0 (fun y => y / n)]
  exact ⟨average p dx X mx hn,average p dy Y my hn⟩

private theorem variance (d : Fin 3 → ℝ) (u : ℝ) (m : ∑ i, p.w i * d i = u)
    {n : ℕ} (hn : 0 < n) :
    WordEvidence.replay p d n 0 (fun a => (a/n-u)^2) =
      ((∑ i, p.w i * d i ^ 2) - u^2) / n := by
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  have rewriteTest : (fun a : ℝ => (a/n-u)^2) =
      (fun a => (a-(n:ℝ)*u)^2 / (n:ℝ)^2) := by
    funext a
    field_simp
  rw [rewriteTest, divide p d n 0 (fun a => (a-(n:ℝ)*u)^2),
    WordEvidence.moment p d u _ m rfl, zero_add, sub_self]
  field_simp
  ring

/-- No independence between the two coordinates is used here. -/
theorem mse (X Y : ℝ) (law : ∀ i, p.w i = Ternary.code X Y i)
    {n : ℕ} (hn : 0 < n) :
    estimate p n (sqError X Y) = (25/6 + 5*X/6 - X^2 - Y^2) / n := by
  obtain ⟨mx,my,total⟩ := moments p X Y law
  simp only [mul_add,Finset.sum_add_distrib] at total
  unfold estimate sqError
  rw [additive p n 0 0 (fun a _ => (a/n-X)^2) (fun _ b => (b/n-Y)^2),
    marginalX p n 0 0 (fun a => (a/n-X)^2), marginalY p n 0 0 (fun b => (b/n-Y)^2),
    variance p dx X mx hn, variance p dy Y my hn, ← add_div, ← total]
  ring

theorem bound (X Y : ℝ) (law : ∀ i, p.w i = Ternary.code X Y i)
    {n : ℕ} (hn : 0 < n) :
    estimate p n (sqError X Y) ≤ (625/144) / n := by
  rw [mse p X Y law hn]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [sq_nonneg (X - 5/12),sq_nonneg Y]

variable {I R : Type} [Fintype I] [Fintype R]
  (μ : FinDist I) (prep : I → Phase) (K : FinKernel I R) (s : Retention) (r : R)

theorem predictMse {n : ℕ} (hn : 0 < n) :
    estimate (predict μ prep K s Ternary.meter r) n
      (sqError (mean μ prep K s Phase.x r) (mean μ prep K s Phase.y r)) =
    (25/6 + 5 * mean μ prep K s Phase.x r / 6 -
        (mean μ prep K s Phase.x r)^2 - (mean μ prep K s Phase.y r)^2) / n :=
  mse _ _ _ (Ternary.coordinates μ prep K s r) hn

theorem predictBound {n : ℕ} (hn : 0 < n) :
    estimate (predict μ prep K s Ternary.meter r) n
      (sqError (mean μ prep K s Phase.x r) (mean μ prep K s Phase.y r)) ≤
    (625/144) / n :=
  bound _ _ _ (Ternary.coordinates μ prep K s r) hn

/-- The constant is sharp for this estimator. A single fixed horizontal
preparation at retention 5/12 attains it for every positive sample size. -/
theorem sharp {n : ℕ} (hn : 0 < n) :
    let level : Retention := ⟨5/12,by norm_num,by norm_num⟩
    estimate (predict μ (fun _ => LateRead.horizontal) K level Ternary.meter r) n
      (sqError (5/12) 0) = (625/144) / n := by
  let level : Retention := ⟨5/12,by norm_num,by norm_num⟩
  have result := predictMse μ (fun _ => LateRead.horizontal) K level r hn
  simp only [mean, LateRead.horizontal, level, mul_one, mul_zero, FinDist.sumEqOne,
    Finset.sum_const_zero] at result
  rw [show (25/6 + 5 * ((5:ℝ)/12) / 6 - (5/12)^2 - 0^2) = 625/144 by norm_num] at result
  exact result

end
#print axioms marginalX
#print axioms marginalY
#print axioms compare
#print axioms moments
#print axioms unbiased
#print axioms mse
#print axioms bound
#print axioms predictMse
#print axioms predictBound
#print axioms sharp
end Samples
