import Reversal

/-! Exact changes of frame with calibrated clocks. The parameter is a
vector in the open unit ball. The normalization has no effect on
whether the final readings distinguish the two orders. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)


def change (u : V) (z : ℝ × V) :=
  (1-g.dot u u)⁻¹ • g.tilt u 1 z

theorem change_scale (s : ℝ) (u : V) (z : ℝ × V) :
    g.change (s • u) z = (1-s*s*g.dot u u)⁻¹ • g.tilt u s z := by
  have k : g.dot (s • u) (s • u) = s*s*g.dot u u := by
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    ring
  rw [change,k]
  congr 1
  apply Prod.ext
  · simp only [tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_smul,LinearMap.smul_apply,
      smul_eq_mul]
    ring
  · simp only [tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_smul,LinearMap.smul_apply,
      smul_eq_mul]
    module

theorem calibrated {u : V} (p : g.dot u u < 1) (z : ℝ × V) :
    g.lorentz (g.change u z) (g.change u z) = g.lorentz z z := by
  have mul (c : ℝ) (x : ℝ × V) :
      g.lorentz (c • x) (c • x) = c^2 * g.lorentz x x := by
    simp only [lorentz,Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.smul_apply,smul_eq_mul]
    ring
  have e : 1 - g.dot u u ≠ 0 := ne_of_gt (sub_pos.mpr p)
  rw [change,mul,g.norm_rule,one_mul,one_mul]
  field_simp

theorem change_later {u : V} (p : g.dot u u < 1) {z : ℝ × V} (h : Future z) :
    Future (g.change u z) := by
  apply (g.future_iff _).mpr
  rw [calibrated _ p]
  exact ⟨mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr p.le)) (g.later _ _ _ h),
    ((g.future_iff _).mp h).2⟩

theorem homogeneous (s c : ℝ) (u : V) (z : ℝ × V) :
    g.tilt u s (c • z) = c • g.tilt u s z := by
  apply Prod.ext
  · simp only [tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Prod.smul_fst,Prod.smul_snd,
      map_smul,smul_eq_mul]
    ring
  · simp only [tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Prod.smul_fst,Prod.smul_snd,
      map_smul,smul_eq_mul]
    module

theorem two_changes (s : ℝ) (u v : V) (z : ℝ × V) :
    g.change (s • u) (g.change (s • v) z) =
    ((1-s*s*g.dot u u)⁻¹ * (1-s*s*g.dot v v)⁻¹) • g.tilt u s (g.tilt v s z) := by
  rw [g.change_scale,g.change_scale,g.homogeneous,smul_smul]

theorem exchange_changes {u v : V} {R : V →ₗ[ℝ] V} (h : g.Reorders R 1 u v) (z : ℝ × V) :
    lift R (g.change u (g.change v z)) = g.change v (g.change u (lift R z)) := by
  have m (c : ℝ) (y : ℝ × V) : lift R (c • y) = c • lift R y := by
    simp [lift,Prod.smul_mk]
  unfold Reorders at h
  simp only [change,g.homogeneous,m,h,smul_smul]
  rw [mul_comm]

end
end Radar.Metric
