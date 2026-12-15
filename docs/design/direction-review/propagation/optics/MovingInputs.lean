import FrameCurvature

/-! Joint smoothness when the point, direction and arguments vary
together. This will give a genuine initial-value problem. -/
namespace Radar.LocalFrame
noncomputable section
open scoped ContDiff
variable {U V X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "W" => ℝ × V
variable (F : LocalFrame U (ℝ × V)) {g : Metric V} {e a b : V} (p : g.Basis3 e a b)
  {x : X} {r : X → U} {u v w : X → ℝ × V}

theorem bracket_inputs (h : r x ∈ F.region) (s : ContDiffAt ℝ ∞ r x)
    (a : ContDiffAt ℝ ∞ u x) (b : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => F.bracket (r y) (u y) (v y)) x := by
  have t : ContDiffAt ℝ ∞ F.vec (r x) := F.smooth _ h
  have d := (t.fderiv_right (m := ∞) (by simp)).comp x s
  have z := t.comp x s
  exact ((F.dual _ h).comp x s).clm_apply
    (((d.clm_apply (z.clm_apply a)).clm_apply b).sub ((d.clm_apply (z.clm_apply b)).clm_apply a))

theorem connection_inputs (h : r x ∈ F.region) (s : ContDiffAt ℝ ∞ r x)
    (a : ContDiffAt ℝ ∞ u x) (b : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => F.omega p (r y) (u y) (v y)) x :=
  (((F.smooth_omega p h).comp x s).clm_apply a).clm_apply b

theorem riem_inputs (h : r x ∈ F.region) (s : ContDiffAt ℝ ∞ r x)
    (a : ContDiffAt ℝ ∞ u x) (b : ContDiffAt ℝ ∞ v x) (c : ContDiffAt ℝ ∞ w x) :
    ContDiffAt ℝ ∞ (fun y => F.riem p (r y) (u y) (v y) (w y)) x := by
  have z := (F.smooth _ h).comp x s
  have d := ((F.smooth_omega p h).fderiv_right (m := ∞) (by simp)).comp x s
  have ij := ((d.clm_apply (z.clm_apply a)).clm_apply b).clm_apply c
  have ji := ((d.clm_apply (z.clm_apply b)).clm_apply a).clm_apply c
  have uv := F.connection_inputs p h s a (F.connection_inputs p h s b c)
  have vu := F.connection_inputs p h s b (F.connection_inputs p h s a c)
  exact ((((ij.sub ji).add uv).sub vu)).sub
    (F.connection_inputs p h s (F.bracket_inputs h s a b) c)

end
end Radar.LocalFrame
