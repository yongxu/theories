import Margin
import ShortWindows

/-! A strictly positive margin in each moving frame gives all the
local bounds, with no common coordinate system for the margins. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

theorem controlled {τ : U → ℝ} (d : ∀ x ∈ F.region, DifferentiableAt ℝ τ x)
    (c : ∀ x ∈ F.region, ContinuousAt (fderiv ℝ τ) x)
    (strict : ∀ x ∈ F.region, ∃ a : ℝ, 0 < a ∧ ∀ w, Future w →
      a * ‖w‖ ≤ fderiv ℝ τ x (F.vec x w)) :
    F.TimeControl g τ := by
  refine ⟨d,fun x i => ?_⟩
  obtain ⟨a,b,h⟩ := strict _ i
  have t : ContinuousAt (fun y => (fderiv ℝ τ y).comp (F.vec y)) x :=
    (c _ i).clm_comp (F.smooth _ i).continuousAt
  let K := ‖F.vec x‖ + 1
  have m : 0 < K := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  have u : ∀ᶠ y in 𝓝 x, ‖F.vec y‖ < K :=
    (F.smooth _ i).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  have r := half_pos b
  refine ⟨K/(a/2),div_pos m r,?_⟩
  filter_upwards [margin t b h,u] with y q n v j
  let w := F.back y v
  have e := q _ ((F.causal_iff g _ _).mp j)
  rw [ContinuousLinearMap.comp_apply,F.onto] at e
  calc
    ‖v‖ = ‖F.vec y w‖ := congrArg norm (F.onto _ _).symm
    _ ≤ K * ‖w‖ := ((F.vec y).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right n.le (norm_nonneg _))
    _ = K/(a/2) * (a/2 * ‖w‖) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left e (div_pos m r).le

end
end Radar.LocalFrame
