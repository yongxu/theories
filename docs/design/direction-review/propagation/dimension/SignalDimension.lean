import RayHandOff
import FollowLight
import FromTransmission

/-! In the radar space made from the actual integer clock,
one conditional four-dimensional statement only needs the measured
cone and transverse direction reports. The operating range of
the handoff beyond this statement is a separate physical question. -/
namespace Relay.Medium
noncomputable section
open Set Radar
variable {G W I O T V : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (M : Medium L P) (a : G →+ V)

def LeavesSignal :=
  Metric.SignalMemory (fun z : ℝ × V => M.EventuallyCovers a z.1 z.2)

variable {a} (comp : Comparable L P) (sync : M.clock.gauge.Reciprocal)
    (full : Submodule.span ℝ (range a) = ⊤)
    (size : ∀ x, ‖a x‖ = M.clock.gauge.radar.time x)
include comp sync full size

theorem signal_rank (mobile : M.Freedom a) :
    M.LeavesSignal a ↔ Module.finrank ℝ V = 3 := by
  obtain ⟨g⟩ := (M.free_test comp sync full size).mp mobile
  exact Metric.signal_dimension (fun z => M.eventual a comp sync full size z.1 z.2) g

omit full size in
theorem clock_signal (mobile : M.Freedom M.clock.gauge.build.position) :
    M.LeavesSignal M.clock.gauge.build.position ↔
    Module.finrank ℝ M.clock.gauge.build.carrier = 3 :=
  M.signal_rank comp sync M.clock.gauge.build.generating M.clock.gauge.build.measured mobile

omit full size in
theorem clock_four (mobile : M.Freedom M.clock.gauge.build.position)
    (h : M.LeavesSignal M.clock.gauge.build.position) :
    let a := M.clock.gauge.build.position
    ∃ g, M.Reconstruction a g ∧ g.Three ∧
      Module.finrank ℝ (ℝ × M.clock.gauge.build.carrier) = 4 := by
  obtain ⟨g,r⟩ := (M.from_clocks comp sync).mp mobile
  have t : g.Three := Metric.of_rank ((M.clock_signal comp sync mobile).mp h)
  exact ⟨g,r,t,t.spacetime⟩

end
end Relay.Medium
