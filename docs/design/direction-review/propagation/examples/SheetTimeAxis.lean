import NullSheet
import TimeMargin

/-! A positive combination of the two null axes is timelike. The
factor k⁰ orients it even if both axes point to the past. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable (S : Sheet g)


theorem dot_le (g : Metric V) (x y : V) : g.dot x y ≤ ‖x‖ * ‖y‖ := by
  have q := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  linarith [g.polar x y]

theorem time_margin {p : ℝ × V} (t : 0 < p.1) (h : 0 < g.tensor p p) :
    ∃ a : ℝ, 0 < a ∧ ∀ w, Future w → a * ‖w‖ ≤ g.tensor p w := by
  rw [Metric.tensor_apply,g.square] at h
  refine ⟨p.1 - ‖p.2‖,by nlinarith [norm_nonneg p.2],?_⟩
  intro w i
  have q := (dot_le g p.2 w.2).trans (mul_le_mul_of_nonneg_left i (norm_nonneg _))
  rw [LocalFrame.simple_norm i,Metric.tensor_apply]
  linarith

theorem pair_sign : 0 < S.k.1 * S.l.1 := by
  have eq {w : ℝ × V} (z : g.tensor w w = 0) : ‖w.2‖ = |w.1| := by
    rw [Metric.tensor_apply,g.square] at z
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by rw [sq_abs];linarith)
  have a := dot_le g S.k.2 (-S.l.2)
  rw [map_neg,norm_neg,eq S.kk,eq S.ll,← abs_mul] at a
  have b : g.tensor S.k S.l = 1 := S.kl
  rw [Metric.tensor_apply] at b
  by_contra! r
  rw [abs_of_nonpos r] at a
  linarith

theorem joint_margin {a b : ℝ} (r : 0 < a) (t : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ w, Future w →
      c * ‖w‖ ≤ S.k.1 * (a * S.α w + b * S.β w) := by
  let z := S.k.1 • (a • S.k + b • S.l)
  have n : S.k.1 ≠ 0 := left_ne_zero_of_mul S.pair_sign.ne'
  have p : 0 < z.1 := by
    change 0 < S.k.1 * (a * S.k.1 + b * S.l.1)
    nlinarith [mul_pos r (sq_pos_of_ne_zero n),mul_pos t S.pair_sign]
  have u : g.tensor z z = S.k.1 ^ 2 * (2*a*b) := by
    simp only [z,map_add,map_smul,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,
      show g.tensor S.k S.k = 0 from S.kk,show g.tensor S.k S.l = 1 from S.kl,
      show g.tensor S.l S.k = 1 from S.lk,show g.tensor S.l S.l = 0 from S.ll]
    ring
  obtain ⟨c,j,f⟩ := time_margin p (show 0 < g.tensor z z by rw [u];positivity)
  refine ⟨c,j,fun w i => ?_⟩
  simpa only [z,map_add,map_smul,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,α,β]
    using f w i

end Sheet
end
end Radar.Optics
