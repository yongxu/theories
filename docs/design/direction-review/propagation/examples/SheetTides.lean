import SheetTransfer

/-! Curvature and its contraction can be checked in the larger
space without restricting the trace to a chosen subspace. -/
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

variable (m : Potential)

theorem source (x v : W) :
    X.send Y (X.patch.Q m x v) =
    Y.patch.Q m (X.send Y x) (X.send Y v) := by
  simp only [Sheet.Q_apply,Sheet.J,Sheet.cross,Sheet.b,Sheet.δ,Sheet.axis_apply,
    map_add,map_smul,X.k Y,X.l Y,X.wave Y,X.radius Y,X.coord Y]

theorem entry (c : X.Complete) (x v w : W) :
    h.tensor (Y.patch.Q₀ m (X.send Y x) (X.send Y v)) (X.send Y w) =
    g.tensor (X.patch.Q₀ m x v) w := by
  simp only [Sheet.read_zero,Sheet.J,Sheet.cross,Sheet.b,Sheet.weight,Sheet.c,Sheet.δ,
    Sheet.B,X.wave Y,X.radius Y,X.coord Y,X.transverse Y c]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]

theorem tidal (c : X.Complete) (p : x ∈ X.patch.zone) (u v w : W) :
    X.send Y (X.patch.curvature m x u v w) =
    Y.patch.curvature m (X.send Y x) (X.send Y u) (X.send Y v) (X.send Y w) := by
  rw [X.patch.curvature_eq m p,Y.patch.curvature_eq m ((X.inside Y _).mpr p)]
  simp only [Sheet.radial,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    comp_apply,smulRight_apply,smul_eq_mul,Sheet.bb,Sheet.turn_apply,X.coord Y,
    g.tensor_symm w (X.patch.Q₀ m x u),h.tensor_symm (X.send Y w)
      (Y.patch.Q₀ m (X.send Y x) (X.send Y u)),X.entry Y m c,X.wave Y,X.radius Y,
    X.transverse Y c,map_sub,map_add,map_smul,X.plane Y,X.k Y,X.l Y,X.source Y m]

theorem ricci (c : X.Complete) (x v w : W) :
    Y.patch.ric m (X.send Y x) (X.send Y v) (X.send Y w) = X.patch.ric m x v w := by
  have r : X.patch.active = 2 := Sheet.two_active X.ortho
  have s : Y.patch.active = 2 := Sheet.two_active Y.ortho
  simp only [Sheet.contracted,Sheet.beamRic,Sheet.baseRic,Sheet.sideRic,r,s,Sheet.bb,
    Sheet.J,Sheet.cross,Sheet.b,Sheet.δ,Sheet.weight,Sheet.c,Sheet.B,X.wave Y,X.radius Y,
    X.coord Y,X.transverse Y c]

end Axes
end
end Radar.Optics
