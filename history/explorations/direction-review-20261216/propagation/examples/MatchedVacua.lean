import VacuumClass
import LightData

/-! Two metrics on the very same open ball. The reciprocal scale
is 1 + G(x,x)/4 in the curved model. Both pass all the vacuum
null tests. At the origin even the connection coefficients match. -/
namespace Radar.Ruler
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (A : Ruler (ℝ × V)) {g : Metric V} {e a b : V} (p : g.Basis3 e a b)
  {x : ℝ × V}

def curved (p : g.Basis3 e a b) : Ruler (ℝ × V) where
  region := _root_.Metric.ball 0 2
  opened := _root_.Metric.isOpen_ball
  connected := (convex_ball _ _).isPreconnected
  rate y := 1 + g.tensor y y / 4
  positive y h := by
    rw [_root_.Metric.mem_ball,dist_zero_right] at h
    have m := (norm_snd_le y).trans_lt h
    rw [Metric.tensor_apply,g.square]
    nlinarith [sq_nonneg y.1,norm_nonneg y.2]
  smooth _ _ := contDiffAt_const.add
    ((LocalFrame.smooth_tensor p contDiffAt_id contDiffAt_id).div_const _)

theorem origin : (0 : W) ∈ (curved p).region :=
  _root_.Metric.mem_ball_self (by norm_num : (0:ℝ) < 2)

theorem curved_rate (x : W) : (curved p).rate x = 1 + g.tensor x x / 4 := rfl

theorem curved_profile (y) (_ : y ∈ (curved p).region) :
    (curved p).rate y = potential g 0 (1/2) y + 1 := by
  simp only [curved_rate,potential,map_zero,LinearMap.zero_apply]
  ring

theorem curved_gradient : (curved p).Gradient g (profile 0 (1/2)) :=
  (curved p).gradient_profile p (curved_profile p)

theorem curved_vacuum : (curved p).frame.Vacuum p 3 := by
  simpa using (curved p).vacuum_of_profile p (curved_profile p)

theorem flat_gradient (g : Metric V) : A.flat.Gradient g (fun _ => 0) := by
  refine ⟨fun _ _ => contDiffAt_const,fun y h v => ?_⟩
  simp [flat]

theorem flat_vacuum : A.flat.frame.Vacuum p 0 := by
  intro y h
  have z (u : W) : fderiv ℝ (fun _ : W => (0 : W)) y u = (0:ℝ) • u := by simp
  simpa using (A.flat_gradient g).ricci p h z

theorem flat_zero (h : x ∈ A.region) (u v : W) :
    A.flat.frame.omega p x u v = 0 := by simp [(A.flat_gradient g).omega p h]

theorem curved_omega (h : x ∈ (curved p).region) (u v : W) :
    (curved p).frame.omega p x u v =
      (g.tensor u v / 2) • x - (g.tensor x v / 2) • u := by
  rw [(curved_gradient p).omega p h,profile,zero_add,map_smul g.tensor,LinearMap.smul_apply]
  simp only [smul_eq_mul]
  module

theorem same_first (u v : W) :
    (curved p).frame.omega p 0 u v = (curved p).flat.frame.omega p 0 u v := by
  rw [curved_omega p (origin p),(curved p).flat_zero p (origin p)]
  simp

theorem same_light_scale (h : x ∈ (curved p).region) (null : g.tensor x x = 0)
    (v w : W) : (curved p).frame.metricAt g x v w =
      (curved p).flat.frame.metricAt g x v w := by
  rw [(curved p).value g h,(curved p).flat.value g h,curved_rate,null]
  simp [flat]

theorem curved_R (h : x ∈ (curved p).region) (u v w : W) :
    (curved p).frame.riem p x u v w = g.tensor v w • u - g.tensor u w • v := by
  rw [(curved_gradient p).isotropic p h (profile_derivative 0 (1/2) x),curved_rate]
  have eq : g.tensor (profile 0 (1/2) x) (profile 0 (1/2) x) -
      2*(1+g.tensor x x/4)*(1/2) = -1 := by
    simp only [profile,zero_add,map_smul,LinearMap.smul_apply,smul_eq_mul]
    ring
  rw [eq,neg_one_smul,neg_sub]

theorem flat_R (h : x ∈ A.region) (u v w : W) :
    A.flat.frame.riem p x u v w = 0 := by
  have z (t : W) : fderiv ℝ (fun _ : W => (0 : W)) x t = (0:ℝ) • t := by simp
  simp [(A.flat_gradient g).isotropic p h z]

end
end Radar.Ruler
