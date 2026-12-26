import Dao.Core.Dissipation.TimeEnvelope
import Dao.Core.Kernel.Unfolding
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Real Affine Time Envelopes & Geometric Storage Increments

**Main theorem.** `affineEnvelopeRun`: an `n`-step process obeying `e (t + 1) s' ≤ ρ * e t s + δ` with `ρ ≥ 0` stays bounded by `ρ ^ n * e 0 (state 0) + δ * ∑ k < n, ρ ^ k`.

Proved inside this model:
- `affineEnvelopeRun` and `geometricEnvelopeRun`: closed-form real upper bounds
  `ρⁿ e₀ + δ Σ_{k<n} ρᵏ` for Core time envelopes (`ρ ≥ 0`, including `ρ = 1`).
- `geometricUniformIncrement`: ratio `q > 1` on `v ≥ base > 0` yields a positive uniform additive
  increment `δ = (q - 1) * base` that crosses any real bound in finitely many steps.

Scope:
- Merges the former micro-shards `AffineEnvelope.lean` and `GeometricIncrement.lean` into a single
  acyclic leaf imported by both `Geometry.WillemsDissipative` and `Dynamics.*`.

Contract:
- Domain-free Rank-1 substrate (`Dao.Analysis.Dynamics`); zero upper-rank imports.
-/

namespace Dao.Analysis.Dynamics.Envelopes

open Dao.Core.Kernel.Unfolding Dao.Core.Dissipation.TimeEnvelope

/-! ## 1. Affine & Geometric Time Envelopes -/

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

/-! ## 2. Geometric Uniform Increments -/

/-- 在 `v ≥ base > 0` 上，乘以 `q > 1` 至少增加 `(q - 1) * base`。
从 `base` 逐次累加这个量能越过任意实数上界。 -/
theorem geometricUniformIncrement {base q : ℝ} (positive : 0 < base) (rate : 1 < q) (bound : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ v, base ≤ v → v + δ ≤ q * v) ∧
      ∃ n : ℕ, bound < Nat.rec base (fun _ v => v + δ) n := by
  let δ := (q - 1) * base
  have hδ : 0 < δ := mul_pos (sub_pos.mpr rate) positive
  refine ⟨δ, hδ, fun v hv => ?_, ?_⟩
  · dsimp only [δ]
    linarith only [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr rate.le)]
  · obtain ⟨n, hn⟩ := exists_nat_gt ((bound - base) / δ)
    have level (i : ℕ) : Nat.rec base (fun _ v => v + δ) i = base + (i : ℝ) * δ := by
      induction i with
      | zero => simp
      | succ i ih => simp [ih, add_mul, add_assoc]
    exact ⟨n, by rw [level]; linarith only [(div_lt_iff₀ hδ).mp hn]⟩

end Dao.Analysis.Dynamics.Envelopes
