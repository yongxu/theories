import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic

/-! # 从几何放大得到固定的实数增量 -/

namespace Dao.Analysis.GeometricIncrement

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

end Dao.Analysis.GeometricIncrement
