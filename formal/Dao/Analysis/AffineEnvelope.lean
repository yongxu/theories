import Dao.Core.Dissipation.TimeEnvelope
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# 仿射时间包络的实数闭式

有限几何和在因子等于一时仍有定义。传播上界只要求因子非负。
-/

namespace Dao.Analysis.AffineEnvelope

open Dao.Core.Kernel.Unfolding Dao.Core.Dissipation.TimeEnvelope

variable {S A : Type*} (P : ℕ → Process S A) (e : ℕ → S → ℝ)

/-- 初始预算取实际误差，每步的加性扰动按剩余步数加权。 -/
theorem affineEnvelopeRun {ρ δ : ℝ} (hρ : 0 ≤ ρ)
    (stepBound : ∀ t s a s', (P t).step s a s' → e (t + 1) s' ≤ ρ * e t s + δ)
    (state : ℕ → S) (act : ℕ → A)
    (steps : ∀ t, (P t).step (state t) (act t) (state (t + 1))) (n : ℕ) :
    e n (state n) ≤ ρ ^ n * e 0 (state 0) + δ * ∑ k ∈ Finset.range n, ρ ^ k := by
  let b := fun t : ℕ => ρ ^ t * e 0 (state 0) + δ * ∑ k ∈ Finset.range t, ρ ^ k
  have budget (t : ℕ) : ρ * b t + δ = b (t + 1) := by
    dsimp only [b]
    rw [geom_sum_succ, pow_succ']
    ring
  have cert := envelopeCert P (· ≤ ·) le_trans e (fun _ x => ρ * x + δ) b
    (fun _ {_ _} h => add_le_add (mul_le_mul_of_nonneg_left h hρ) (le_refl δ)) stepBound
    (fun t => (budget t).le)
  exact envelopeRun cert state act steps (by change e 0 (state 0) ≤ b 0; simp [b]) n

/-- 扰动为零时，初始误差乘上几何因子即为逐步预算。 -/
theorem geometricEnvelopeRun {ρ : ℝ} (hρ : 0 ≤ ρ)
    (stepBound : ∀ t s a s', (P t).step s a s' → e (t + 1) s' ≤ ρ * e t s)
    (state : ℕ → S) (act : ℕ → A)
    (steps : ∀ t, (P t).step (state t) (act t) (state (t + 1))) (n : ℕ) :
    e n (state n) ≤ ρ ^ n * e 0 (state 0) := by
  simpa only [zero_mul, add_zero] using affineEnvelopeRun P e (δ := 0) hρ
    (fun t s a s' h => by simpa only [add_zero] using stepBound t s a s' h) state act steps n

end Dao.Analysis.AffineEnvelope
