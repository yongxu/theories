import ExtraReading
import Transport

/-! Even a continuous path of calibrated observers can change
the longitudinal reading by a finite amount, leaving every
transverse direction, including its normalization, unchanged. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
  {e a b u v : V} {P Q R : End V}

local notation "W" => ℝ × V
variable {z w : ℝ × V} (ee : g.dot e e = 1)

def longitudinal (ee : g.dot e e = 1) : RayPath e where
  charts t := g.standard (under_limit ee t)
  start z := by
    ext <;> simp [standard_apply,change,tilt,speed]
  tracks z := by
    simp only [standard_apply,change_scale,ee,mul_one,tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    have c : Continuous speed := by unfold speed; fun_prop (disch := intros; positivity)
    have d : Continuous (fun t => (1-speed t*speed t)⁻¹) :=
      (continuous_const.sub (c.mul c)).inv₀ (fun t => (speed_small t).ne')
    apply d.smul
    fun_prop
  reflects _ := g.reflects _
  ray t := by
    have h := speed_small t
    have w : 0 ≤ speed t := by unfold speed; positivity
    exact ⟨(1-speed t*speed t)⁻¹*(1+speed t)^2,by positivity,scaled_ray ee t⟩

include ee

theorem no_stretch (t : ℝ) : g.stretch ((longitudinal ee).charts t) = 1 := by
  change g.stretch (g.standard (under_limit ee t)) = 1
  rw [stretch,(g.standard_straight (under_limit ee t)).2.1,Real.sqrt_one]

theorem just_tone (t : ℝ) :
    g.induced ((longitudinal ee).charts t) e = LinearMap.id := by
  apply ends_agree ee (induced_axis ee _) rfl
  intro x p _
  have i := (side_iff ee x).mp p
  have m : g.dot x (speed t • e) = 0 := by rw [g.sym,map_smul,LinearMap.smul_apply,i,smul_zero]
  rw [induced_side _ i,viewed_apply,no_stretch ee t,
    show ((longitudinal ee).charts t).act (0,x) = (0,x) from g.stays (under_limit ee t) m]
  simp [screen_apply]

theorem tone_test :
    ∃ A : RayPath e, (∀ t, g.stretch (A.charts t) = 1 ∧
      g.induced (A.charts t) e = LinearMap.id) ∧
      g.tone e (A.charts 0) = 1 ∧ g.tone e (A.charts 1) = 3 := by
  refine ⟨longitudinal ee,fun t => ⟨no_stretch ee t,just_tone ee t⟩,?_,?_⟩
  · rw [tone,RayPath.start,no_stretch ee 0,div_one]
  · rw [tone,no_stretch ee 1,div_one]
    change ((g.standard (under_limit ee 1)).act (1,e)).1 = _
    rw [scaled_ray ee]
    norm_num [speed]

end
end Radar.Metric
