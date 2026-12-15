import SheetBracket

/-! Determine the connection by the Levi-Civita conditions in
arbitrary dimension. Uniqueness and the differential bracket prevent
putting the desired expansion into the connection by hand. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable (S : Sheet g)

variable (m : Potential)

def Ω (x u v : W) :=
  (S.b m x*S.α u) • S.turn v + S.R m x v • S.P u - S.H u v • S.Z m x

theorem Z_read (x v : W) : g.tensor (S.Z m x) v = S.R m x v := by
  rw [Z,map_add,LinearMap.add_apply,map_smul,map_smul,LinearMap.smul_apply,
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  rfl

theorem turn_read (v w : W) :
    g.tensor (S.turn v) w = S.β v*S.α w - S.α v*S.β w := by
  rw [S.turn_apply,map_sub,LinearMap.sub_apply,map_smul,map_smul,LinearMap.smul_apply,
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  rfl

theorem lowered (x u v w : W) :
    g.tensor (S.Ω m x u v) w =
      S.b m x*S.α u*(S.β v*S.α w-S.α v*S.β w) + S.R m x v*S.H u w - S.H u v*S.R m x w := by
  simp only [Ω,map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,S.turn_read,S.Z_read,S.h_apply]

theorem metric (x u v w : W) :
    g.tensor (S.Ω m x u v) w + g.tensor v (S.Ω m x u w) = 0 := by
  rw [g.tensor_symm v,S.lowered,S.lowered]
  ring

variable [FiniteDimensional ℝ V]

theorem levi (h : x ∈ S.zone) : Levi (S.frame m) g x (S.Ω m x) := by
  refine ⟨fun u v => ?_,S.metric m x⟩
  rw [S.bracket m h,Ω,Ω,S.h_sym v u,S.turn_apply,S.turn_apply]
  module

theorem phase (h : x ∈ S.zone) : Fronts (S.frame m) g S.α (fun _ => S.k) x := by
  refine ⟨S.alpha_smooth.contDiffAt,?_⟩
  filter_upwards [S.open_zone.mem_nhds h] with y i using S.D_phase m i

end Sheet
end
end Radar.Optics
