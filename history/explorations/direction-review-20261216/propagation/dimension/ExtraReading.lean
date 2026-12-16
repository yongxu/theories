import FollowLight
import Standard

/-! An extra readout that survives all the same handoffs. Compare
the scale of a light vector with the scale of a calibrated clock.
The ratio is blind to common changes of unit. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
  {e a b u v : V} {P Q R : End V}

local notation "W" => ℝ × V
variable {z w : ℝ × V} (ee : g.dot e e = 1)

variable {F H : Chart V}

def tone (g : Metric V) (e : V) (F : Chart V) := (F.act (1,e)).1 / g.stretch F

theorem tone_pos (g : Metric V) (p : F.Reflects) (i : Keeps F e) : 0 < g.tone e F := by
  obtain ⟨c,r,u⟩ := i
  apply div_pos _ (g.stretch_pos p)
  simpa [u] using r

theorem tone_mul (g : Metric V) (p : F.Reflects) (i : Keeps H e) :
    g.tone e (reread F H) = g.tone e F * g.tone e H := by
  obtain ⟨c,_,u⟩ := i
  rw [tone,tone,tone,g.stretches p]
  change (F.act (H.act (1,e))).1 / _ = _
  rw [u,F.linear,Prod.smul_fst,Prod.smul_fst]
  simp only [smul_eq_mul]
  ring

theorem same_tone (g : Metric V) {P Q R S : Chart V}
    (q : Q.Reflects) (r : R.Reflects) (s : S.Reflects)
    (i : Keeps P e) (j : Keeps Q e) (k : Keeps R e)
    (eq : ∀ z, R.act (P.act z) = Q.act (R.act z)) :
    g.tone e (reread S P) = g.tone e (reread S Q) := by
  have h : g.tone e (reread R P) = g.tone e (reread Q R) := by
    simp only [tone,stretch,reread,AddMonoidHom.comp_apply,eq]
  rw [g.tone_mul r i,g.tone_mul q k,mul_comm (g.tone e Q)] at h
  rw [g.tone_mul s i,g.tone_mul s j,mul_left_cancel₀ (g.tone_pos r k).ne' h]

def speed (t : ℝ) := t^2 / (1+t^2)

theorem speed_small (t : ℝ) : 0 < 1-speed t*speed t := by
  have s : 0 ≤ speed t := by unfold speed; positivity
  have h : speed t < 1 := (div_lt_one (by positivity : 0 < 1+t^2)).mpr (by linarith)
  nlinarith

include ee

theorem under_limit (t : ℝ) : g.dot (speed t • e) (speed t • e) < 1 := by
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,ee,mul_one]
  exact sub_pos.mp (speed_small t)

theorem scaled_ray (t : ℝ) :
    (g.standard (under_limit ee t)).act (1,e) =
      ((1-speed t*speed t)⁻¹*(1+speed t)^2) • ((1,e) : W) := by
  rw [standard_apply,change_scale,ee,mul_one,← smul_smul]
  congr 1
  apply Prod.ext
  · simp only [tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,ee,Prod.smul_fst,smul_eq_mul]
    ring
  · simp only [tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,ee,Prod.smul_snd]
    module

end
end Radar.Metric
