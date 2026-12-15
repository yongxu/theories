import DarkGradient

/-! Derivatives in the original frame on both sides of
the wavefront, including the join. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Dark
variable [FiniteDimensional ℝ V] (S : Sheet g)
  {e a b : V} (p : g.Basis3 e a b)

theorem second_part (i : x ∈ S.zone) (v : W) :
    (S.frame start).D v (fun y => S.β y * slope (S.α y)) x =
    S.speed start x v * slope (S.α x) + S.β x * (change (S.α x)*S.α v) := by
  have a := S.point start (S.beta_smooth.differentiable (by simp) x) v
  have b := S.point start (f := fun y => slope (S.α y))
    ((slope_smooth.comp S.alpha_smooth).differentiable (by simp) x) v
  have c := S.point start (f := fun y => S.β y * slope (S.α y))
    ((S.beta_smooth.mul (slope_smooth.comp S.alpha_smooth)).differentiable (by simp) x) v
  rw [c.unique (a.mul b),S.D_radius start i,slope_rate S i]
  simp only [zero_smul,add_zero]

theorem variation (i : x ∈ S.zone) (v : W) :
    (S.frame start).D v ((alternative S).grad p) x =
      (slope (S.α x)*S.α v) • S.l +
      (S.speed start x v * slope (S.α x) + S.β x * (change (S.α x)*S.α v)) • S.k := by
  have a := S.point start (f := fun y => offset (S.α y))
    ((offset_smooth.comp S.alpha_smooth).differentiable (by simp) x) v
  have b := S.point start (f := fun y => S.β y * slope (S.α y))
    ((S.beta_smooth.mul (slope_smooth.comp S.alpha_smooth)).differentiable (by simp) x) v
  have c := S.point start (((alternative S).regular p i).differentiableAt (by simp)) v
  have e : Continuous (fun t : ℝ => x+t • (S.frame start).vec x v) := by fun_prop
  have j : ∀ᶠ t : ℝ in 𝓝 0, x+t • (S.frame start).vec x v ∈ S.zone :=
    e.continuousAt.eventually (S.open_zone.mem_nhds (by simpa using i))
  rw [c.unique (((a.smul_const S.l).add (b.smul_const S.k)).congr_of_eventuallyEq
    (j.mono fun _ u => gradient S p u)),offset_rate S i,second_part S i]

end Dark
end
end Radar.Optics
