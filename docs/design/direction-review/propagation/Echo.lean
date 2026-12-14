import ThresholdPath
import ExcitationCost

/-! A common one-entry test. The notion of "one round" still charges
the same for a dense multiplication as for a sparse one. -/
namespace Pulse
noncomputable section
open Matrix Return
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def echo (B : Matrix I J ℝ) (i : I) (j : J) (n : ℕ) :=
  update (inject (update^[n] B) i j) i j

variable {B X : Matrix I J ℝ} {i k : I} {j : J} {m n : ℕ}

theorem reads (off : ∀ l, B l j = 0) (n : ℕ) :
    echo B i j n = 5/4 - response (update^[n] B) i i / 2 :=
  probe _ _ _ (Path.unused off n)

theorem before (off : ∀ l, B l j = 0) (far : Beyond B (count 1 n + 1) i k) (s : ℝ) :
    echo B i j n = echo (scale B k s) i j n := by
  have other (l : I) : scale B k s l j = 0 := by simp [scale,off]
  have eq (a : J) : update^[n] B i a = update^[n] (scale B k s) i a := by
    rw [iteration,iteration,← degree_iter] at *
    exact outer_eq _ far s _
  rw [reads off,reads other,entry,entry]
  simp only [eq]

/-- Any implementation separating even this one pair must have sufficient
depth. No requirement that it also work on all other tables. -/
theorem needs_layers {s : ℝ} {d : ℕ}
    (far : Beyond B d i k) (gap : echo B i j n ≠ echo (scale B k s) i j n)
    {M : Type*} (L : Layers B M) (read : M → ℝ) {t : ℕ}
    (a : read (L.mem t B i) = echo B i j n)
    (b : read (L.mem t (scale B k s) i) = echo (scale B k s) i j n) :
    d ≤ t := by
  by_contra! lt
  have e := local_depth (i := i) (k := k) (t := t) L s (fun q h => far q (by omega))
  exact gap (a.symm.trans ((congrArg read e).trans b))

theorem row_limits (h : Contractive B) (off : ∀ l, B l j = 0) (le : m ≤ n) :
    3/4 ≤ echo B i j n ∧ echo B i j n ≤ echo B i j m := by
  have b := contract_all h n (point i)
  rw [residual_at] at b
  have c := increasing h (point i) le
  simp only [at_point] at c
  rw [reads off,reads off]
  constructor <;> linarith

/-- One cheap approximate preparation in *one* history controls the
difference for *all* times, including after signals have crossed. -/
theorem suppress {s ε : ℝ} (h : Contractive B) (hx : Contractive (scale B k s))
    (off : ∀ l, B l j = 0) (far : Beyond B (count 1 m + 1) i k)
    (u : J → ℝ) (cost : 2 * mass u ≤ (9/4:ℝ)^m * ε) (n : ℕ) :
    |echo B i j n - echo (scale B k s) i j n| ≤
      (17/16 * mass (point i - B *ᵥ u) + 17*ε)/2 := by
  have small := hit h m (point i) u cost
  have pos := contract_all h m (point i)
  by_cases le : m ≤ n
  · have other (l : I) : scale B k s l j = 0 := by simp [scale,off]
    obtain ⟨a,b⟩ := row_limits (i := i) h off le
    obtain ⟨c,d⟩ := row_limits (i := i) hx other le
    rw [← before off far s] at d
    rw [residual_at] at small
    rw [reads off m] at b d
    rw [abs_le]
    constructor <;> linarith
  · have mono : Monotone (count 1) := by
      apply monotone_nat_of_le_succ; intro r; rw [count]; omega
    have less := mono (show n ≤ m by omega)
    rw [before off (fun q l => far q (by omega)) s,sub_self,abs_zero]
    linarith

end
end Pulse
