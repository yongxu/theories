import Compass
import SheetPlane
import SheetOperator

/-! Use any second active unit direction as the fourth leg of the
curvature measurement. It need not exhaust all spatial directions. -/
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

structure Second (b : W) : Prop where
  first : S.α b = 0
  last : S.β b = 0
  pol : S.pol b = 0
  unit : g.tensor b b = -1
  onPlane : S.P b = b

variable {b : ℝ × V}

def device (d : S.Second b) : Compass g where
  k := S.k
  l := S.l
  a := S.a
  b := b
  kk := S.kk
  kl := S.kl
  ll := S.ll
  ka := S.ka
  kb := d.first
  la := S.la
  lb := d.last
  aa := S.aa
  ab := d.pol
  bb := d.unit

theorem on_two {e a b : V} (t : g.Triad e a b) : (two t).Second (0,b) := by
  constructor <;> simp [α,β,pol,two,plane_apply,opposite,Metric.tensor_apply,t.eb,t.ab,t.bb]

variable (m : Potential)

theorem tidal_reading [FiniteDimensional ℝ V] (i : x ∈ S.zone) (u v w z : W) :
    g.tensor (S.curvature m x u v w) z =
    -S.bb m x * (S.β v*S.α u - S.α v*S.β u) * (S.β w*S.α z - S.α w*S.β z) +
    g.tensor (S.Q₀ m x v) w * S.H u z - g.tensor (S.Q₀ m x u) w * S.H v z +
    S.H v w * g.tensor (S.Q m x u) z - S.H w u * g.tensor (S.Q m x v) z := by
  rw [S.curvature_eq m i,radial]
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smulRight_apply,
    comp_apply,map_add,map_sub,map_smul,smul_eq_mul,S.turn_read,S.h_apply,
    g.tensor_symm w (S.Q₀ m x u)]
  ring

end Sheet
end
end Radar.Optics
