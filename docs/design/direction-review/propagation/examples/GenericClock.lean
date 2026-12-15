import SheetTime
import EverySheet
import OrderCone

/-! On the entire expanding chart the endpoint relation recovers
each local future cone. No light pulse or field law is required. -/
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

variable [FiniteDimensional ℝ V] (m : Potential)

theorem recover (b : x ∈ S.zone) :
    LocalFrame.endpointCone ((S.frame m).Reaches g) x =
      {w | Future ((S.frame m).back x w)} := by
  rw [(S.tight m).recover b]
  exact Set.ext fun _ => (S.frame m).causal_iff g _ _

end Sheet
end
end Radar.Optics
