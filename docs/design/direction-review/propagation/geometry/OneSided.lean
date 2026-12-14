import MetricClock
import Timetables

/-! A one-sided velocity test is vacuous, even on a square wavefront.
Let the clock stretch at first order to absorb the extra motion. -/
namespace Radar
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def loose (v : V) (s : ℝ) : (ℝ × V) →+ (ℝ × V) where
  toFun z := ((1+s*‖v‖)*z.1,z.2 + (s*z.1) • v)
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,mul_add,add_smul]
    exact Prod.ext rfl (by simp only [Prod.snd_add]; abel)

theorem loose_starts (v : V) (z : ℝ × V) : loose v 0 z = z := by
  simp [loose]

theorem loose_moves (v : V) (s : ℝ) (p : 0 ≤ s) (z : ℝ × V) (q : Future z) :
    Future (loose v s z) := by
  have h : 0 ≤ z.1 := (norm_nonneg _).trans q
  apply (norm_add_le _ _).trans
  change ‖z.2‖ + ‖(s*z.1) • v‖ ≤ (1+s*‖v‖)*z.1
  rw [norm_smul_of_nonneg (mul_nonneg p h)]
  unfold Future at q
  linarith

theorem loose_slope (v : V) (z : ℝ × V) :
    HasDerivAt (fun s => loose v s z) (‖v‖*z.1,z.1 • v) 0 := by
  have d := hasDerivAt_id' (0:ℝ)
  have a := ((hasDerivAt_const _ (1:ℝ)).add (d.mul_const ‖v‖)).mul_const z.1
  have b := (hasDerivAt_const _ z.2).add ((d.mul_const z.1).smul_const v)
  simpa [loose] using a.prodMk b

theorem loose_any (v : V) : HasDerivAt (fun s => loose v s (1,0)) (‖v‖,v) 0 := by
  simpa using loose_slope v (1,0)

theorem square_corner : ¬Mobile (ℝ × ℝ) := by
  intro h
  obtain ⟨g⟩ := produces_metric h
  have p := g.parallelogram ((1,0) : ℝ × ℝ) (0,1)
  norm_num [Prod.norm_def,Real.norm_eq_abs] at p

end
end Radar

namespace Relay.Travel
noncomputable section

abbrev box := AddMonoidHom.id (ℝ × ℝ)

theorem square_control : ∃ (D : Travel (ℝ × ℝ)) (p : D.Separated),
    let M := D.realize p
    M.clock.gauge.Reciprocal ∧ (∀ x, ‖box x‖ = M.clock.gauge.radar.time x) ∧
      ¬M.clock.Free box := by
  let D := roundUp box
  let p := distinct box Function.injective_id
  let M := D.realize p
  have rate (x) : M.clock.rate x = ‖box x‖ := by
    rw [show M.clock = D from D.clock_eq p]
    exact round_rate box x
  obtain ⟨sync,size⟩ := faithful box M.clock rate
  have full : Submodule.span ℝ (Set.range box) = ⊤ := by
    rw [eq_top_iff]
    exact fun x _ => Submodule.subset_span ⟨x,rfl⟩
  exact ⟨D,p,sync,size,fun h => Radar.square_corner
    (Radar.Metric.exact_criterion.mpr ((M.clock.free_iff box sync full size).mp h))⟩

end
end Relay.Travel
