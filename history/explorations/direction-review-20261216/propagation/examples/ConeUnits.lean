import MovingUnits

/-! The auxiliary frame change is determined by the null cones
and the map. It makes the derivative an isometry at every point. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U} {e a b l m n : V} (p : g.Basis3 e a b) (q : g.Basis3 l m n)

namespace Overlap.SameCones
variable {C : Overlap F H} (d : C.SameCones g)

def units : F.Units where
  ruler := {
    region := F.region
    opened := F.opened
    connected := F.connected
    rate y := (Real.sqrt (C.factor g y))⁻¹
    positive _ i := inv_pos.mpr (Real.sqrt_pos.mpr (d.positive i))
    smooth _ i := ((C.smooth_factor p i).sqrt (d.positive i).ne').inv
      (Real.sqrt_pos.mpr (d.positive i)).ne' }
  matches_region := rfl

theorem relation (i : x ∈ F.region) :
    (d.units p).rate x ^ 2 * C.factor g x = 1 := by
  classical
  change (if x ∈ F.region then (Real.sqrt (C.factor g x))⁻¹ else 1) ^ 2 * _ = _
  rw [if_pos i,inv_pow,Real.sq_sqrt (d.positive i).le,inv_mul_cancel₀ (d.positive i).ne']

theorem normalized : ((d.units p).normal C).Calibrated g := by
  constructor
  · intro y i v
    exact ((d.units p).future g y v).trans (d y i v)
  intro y i
  rw [Overlap.factor,LocalFrame.Units.matrix,map_smul,map_smul,LinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
  exact d.relation p i

end Overlap.SameCones
end
end Radar
