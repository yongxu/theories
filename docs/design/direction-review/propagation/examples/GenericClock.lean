import SheetTime
import OrderCone

/-! For a lit solution on the entire expanding chart the global
endpoint relation recovers each local future cone. Finite dimension is assumed. The equations fix the rank of the
expanding part, and neither time orientation of the null pair is preferred. -/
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

variable {q : (ℝ × V) → ℝ} {j Λ : ℝ} {S m}
namespace Solution
variable (d : S.Solution m q j Λ)
include d

theorem chronology (i : x ∈ S.zone) (lit : q x ≠ 0) :
    ∃ τ, (S.frame m).TimeControl g τ := by
  obtain ⟨_,_,_,M,_,_,_,_,a⟩ := d.forces i lit
  exact ⟨_,S.time_control m M Λ a⟩

theorem recover (i : x ∈ S.zone) (lit : q x ≠ 0) {y} (b : y ∈ S.zone) :
    LocalFrame.endpointCone ((S.frame m).Reaches g) y =
      {w | Future ((S.frame m).back y w)} := by
  obtain ⟨_,u⟩ := d.chronology i lit
  rw [u.tight.recover b]
  exact Set.ext fun _ => (S.frame m).causal_iff g _ _

end Solution
end Sheet
end
end Radar.Optics
