import ModeScreen

/-! Transport a covariant field and read its electric direction
with the new clock. The result agrees with the ray-screen action,
without knowledge of either positive scaling factor. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x k a b : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

open Metric
variable {e u : V} {L : Chart V} (h : L.Reflects) (i : Keeps L e)

def push (g : Metric V) (L : Chart V) (k a : W) : (Op) :=
  (g.stretch L ^ 4)⁻¹ • polar g (L.act k) (L.act a)

include h in
theorem covariant (g : Metric V) (k a u v : W) :
    g.tensor (push g L k a (L.act u)) (L.act v) = g.tensor (polar g k a u) v := by
  have pos := (g.stretch_pos h).ne'
  have eq : g.tensor (L.act (1,0)) (L.act (1,0)) = g.stretch L ^ 2 :=
    (Real.sq_sqrt (g.positive_scale L h).le).symm
  simp only [push,LinearMap.smul_apply,polar_apply,map_smul,map_sub,LinearMap.sub_apply,
    smul_eq_mul]
  rw [g.change_form L h k u,g.change_form L h a v,g.change_form L h a u,
    g.change_form L h k v,eq]
  field_simp

theorem polar_ray (g : Metric V) (k a : W) (c : ℝ) :
    polar g (c • k) a = c • polar g k a := by
  apply LinearMap.ext
  intro v
  simp only [polar_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  module

theorem normalize (x : V) {c : ℝ} (p : 0 < c) : unit (c • x) = unit x := by
  rw [unit,norm_smul,Real.norm_eq_abs,abs_of_pos p,mul_comm,mul_inv,← smul_smul,
    inv_smul_smul₀ p.ne']
  rfl

include h i

theorem electric (g : Metric V) (u : V) :
    unit (push g L (1,e) (0,u) (1,0)).2 = observed e L.act u := by
  obtain ⟨c,r,d⟩ := i
  have pos := g.stretch_pos h
  simp only [push,d,polar_ray,LinearMap.smul_apply,recover_side,Prod.smul_snd]
  rw [normalize _ (by positivity : 0 < (g.stretch L ^ 4)⁻¹),normalize _ r]
  rfl

theorem detected (ee : g.dot e e = 1) (p : side e u) (w : ‖u‖ = 1) :
    unit (push g L (1,e) (0,u) (1,0)).2 = g.induced L e u :=
  (electric h i g u).trans ((unit_seen ee h i).2 u p w).symm

theorem projected [FiniteDimensional ℝ V] (ee : g.dot e e = 1) (p : side e u) :
    Mode g (1,e) (push g L (1,e) (0,u)) := by
  have perp := same_side h i ((beside_iff ee).mp p)
  obtain ⟨c,_,d⟩ := i
  rw [push,d,polar_ray]
  exact ((polar_mode (by simp [tensor_apply,ee])
    ((g.tensor_symm _ _).trans perp)).scale _).scale _

end
end Radar.Maxwell
