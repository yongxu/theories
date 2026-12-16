import ProperControls
import MeasuredFour

/-! Assume a directional test on the space of long-run round-trip
readings. The dimension constraint predicts two tests with integer
messages. Sharing this space alone does not implement the test. -/
namespace Relay.Medium
noncomputable section
open Set Radar Radar.Carrier
variable {G W I O K Q : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → K → Port S} (M : Medium L P)

local notation "V" => (M.clock.gauge.build.carrier)
local notation "a" => (M.clock.gauge.build.position)

theorem return_dimension [FiniteDimensional ℝ V]
    (comp : Comparable L P) (sync : M.clock.gauge.Reciprocal)
    (mobile : M.Freedom a) (T : Test V Q) (r : T.Steering)
    {ε : ℝ} (c : T.Stable ε) (b : T.Contrast ε) :
    FourOnly M.SendsBefore ∧ FourOnly M.ReturnsBefore ∧ M.LeavesSignal a ∧
    Module.finrank ℝ (ℝ × V) = 4 ∧
    ∃ g, M.Reconstruction a g ∧ g.Three := by
  obtain ⟨g,h,u,v,w,t⟩ := M.from_messages comp sync mobile
  have m : g.Three := Metric.of_rank (Test.dimension (r.settings g) c b)
  have p := u.mpr m
  exact ⟨p,v.mpr m,w.mp p,t.mp p,g,h,m⟩

end
end Relay.Medium
