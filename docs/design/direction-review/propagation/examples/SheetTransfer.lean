import SheetRoutes

/-! On the shared directions the field, stress and connection
are carried by the very same linear map that preserves causal order. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Axes
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {h : Metric U}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : Metric Z}
  (X : Axes g) (Y : Axes h) (L : Axes f)

theorem transverse (c : X.Complete) (u v : W) :
    Y.patch.H (X.send Y u) (X.send Y v) = X.patch.H u v := by
  rw [Sheet.h_apply,← X.plane Y,X.preserves Y c,Sheet.h_apply]

theorem profile (F : ℝ → ℝ) (x : W) :
    Y.patch.strength F (X.send Y x) = X.patch.strength F x := by
  simp only [Sheet.strength,Sheet.δ,X.wave Y,X.radius Y]

theorem electric (F : ℝ → ℝ) (x u : W) :
    X.send Y (X.patch.emitter (X.patch.strength F) x u) =
    Y.patch.emitter (Y.patch.strength F) (X.send Y x) (X.send Y u) := by
  rw [Sheet.amplitude,Sheet.amplitude,LinearMap.smul_apply,LinearMap.smul_apply,
    X.profile Y,map_smul,polar_apply,polar_apply]
  congr 1
  change X.send Y (X.patch.α u • (0,X.a) - X.patch.pol u • X.patch.k) =
    Y.patch.α (X.send Y u) • (0,Y.a) - Y.patch.pol (X.send Y u) • Y.patch.k
  rw [map_sub,map_smul,map_smul,X.one Y,X.k Y,X.wave Y,X.pol Y]

variable (m : Potential)

theorem connect (c : X.Complete) (x u v : W) :
    X.send Y (X.patch.Ω m x u v) =
    Y.patch.Ω m (X.send Y x) (X.send Y u) (X.send Y v) := by
  simp only [Sheet.Ω,Sheet.b,Sheet.turn_apply,Sheet.R_apply,Sheet.Z,Sheet.δ,Sheet.c,
    Sheet.B,map_sub,map_add,map_smul,X.coord Y,X.wave Y,X.radius Y,X.k Y,X.l Y,
    X.plane Y,X.transverse Y c]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]

theorem transport (F : ℝ → ℝ) (x u v : W) :
    stress h (Y.patch.emitter (Y.patch.strength F) (X.send Y x)) (X.send Y u) (X.send Y v) =
    stress g (X.patch.emitter (X.patch.strength F) x) u v := by
  rw [Sheet.energy,Sheet.energy,X.profile Y,LinearMap.smul_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,flux_apply,flux_apply,X.pull Y,X.pull Y,Y.k X]

end Axes
end
end Radar.Optics
