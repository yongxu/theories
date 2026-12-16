import Overlap

/-! Strict control of future velocities survives small changes of
the point. The margin at the central event is measured in frame units. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

omit [NormedSpace ℝ V] in
theorem simple_norm {w : ℝ × V} (r : Future w) : ‖w‖ = w.1 := by
  have p : 0 ≤ w.1 := (norm_nonneg _).trans r
  rw [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg p,max_eq_left r]

omit [NormedSpace ℝ U] in
theorem margin {P : U → (ℝ × V) →L[ℝ] ℝ} {a : ℝ}
    (c : ContinuousAt P x) (t : 0 < a)
    (h : ∀ w, Future w → a * ‖w‖ ≤ P x w) :
    ∀ᶠ y in 𝓝 x, ∀ w, Future w → a/2 * ‖w‖ ≤ P y w := by
  filter_upwards [c.eventually (Metric.ball_mem_nhds _ (half_pos t))] with y b w j
  have e : ‖P x - P y‖ < a/2 := by
    rwa [← dist_eq_norm,dist_comm,← Metric.mem_ball]
  have k := ((P x-P y).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right e.le (norm_nonneg _))
  rw [ContinuousLinearMap.sub_apply,Real.norm_eq_abs] at k
  linarith [(le_abs_self _).trans k,h w j]

theorem strong_form {a : ℝ} (i : x ∈ F.region) {p : U →L[ℝ] ℝ}
    (t : 0 < a) (h : ∀ w, Future w → a * ‖w‖ ≤ p (F.vec x w)) :
    ∀ᶠ y in 𝓝 x, ∀ v, F.causal g y v → 0 ≤ p v := by
  have c : ContinuousAt (fun y => p.comp (F.vec y)) x :=
    continuousAt_const.clm_comp (F.smooth _ i).continuousAt
  filter_upwards [margin c t h] with y b v j
  have r := b _ ((F.causal_iff g _ _).mp j)
  rw [ContinuousLinearMap.comp_apply,F.onto] at r
  exact (mul_nonneg (half_pos t).le (norm_nonneg _)).trans r

end
end Radar.LocalFrame
