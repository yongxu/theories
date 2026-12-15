import DarkRuler

/-! Compute the gradient of the inserted rate. Terms involving
the original potential vanish by disjoint support. -/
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

def N (x : W) := offset (S.α x) • S.l + (S.β x * slope (S.α x)) • S.k

theorem offset_rate (i : x ∈ S.zone) (v : W) :
    (S.frame start).D v (fun y => offset (S.α y)) x = slope (S.α x)*S.α v := by
  rw [S.D_profile start (offset_smooth.differentiable (by simp) _) i,(d_offset _).deriv]

theorem slope_rate (i : x ∈ S.zone) (v : W) :
    (S.frame start).D v (fun y => slope (S.α y)) x = change (S.α x)*S.α v := by
  rw [S.D_profile start (slope_smooth.differentiable (by simp) _) i,(d_slope _).deriv]

theorem read (i : x ∈ S.zone) (v : W) :
    (S.frame start).D v (alternative S).rate x =
      S.speed start x v * offset (S.α x) + S.β x * (slope (S.α x)*S.α v) := by
  have a := S.point start (S.beta_smooth.differentiable (by simp) x) v
  have b := S.point start (f := fun y => offset (S.α y))
    ((offset_smooth.comp S.alpha_smooth).differentiable (by simp) x) v
  have c := S.point start (((alternative S).smooth i).differentiableAt (by simp)) v
  have e : Continuous (fun t : ℝ => x+t • (S.frame start).vec x v) := by fun_prop
  have j : ∀ᶠ t : ℝ in 𝓝 0, x+t • (S.frame start).vec x v ∈ S.zone :=
    e.continuousAt.eventually (S.open_zone.mem_nhds (by simpa using i))
  rw [c.unique (((a.mul b).const_add 1).congr_of_eventuallyEq
    (j.mono fun _ u => scale S u)),S.D_radius start i,offset_rate S i]
  simp only [zero_smul,add_zero]

theorem gradient (i : x ∈ S.zone) : (alternative S).grad p x = N S x := by
  apply g.nondegenerate
  intro v
  rw [← (alternative S).gradient p,read S i,N]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  change _ = offset (S.α x) * S.β v + S.β x * slope (S.α x) * S.α v
  rcases le_total (S.α x) 0 with h|h
  · rw [Sheet.speed,(off S i h).1]
    ring
  rw [(after S h).1]
  ring

end Dark
end
end Radar.Optics
