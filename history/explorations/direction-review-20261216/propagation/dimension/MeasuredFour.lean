import ScaleCuts
import SignalDimension

/-! Connect the fixed integer labels to the previous direction
experiment. This is an equivalence of tests under the specified
model assumptions. No conversion device is inferred. -/
namespace Relay.Medium
noncomputable section
open Filter Topology Set Radar Radar.CausalCuts
variable {G W I O T V : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (M : Medium L P)

variable (comp : Comparable L P) (sync : M.clock.gauge.Reciprocal)
    (mobile : M.Freedom M.clock.gauge.build.position)

def FourOnly {X : Type*} (B : X → X → ℕ → Prop) :=
  Recurs B (Fin 4) ∧ ¬Recurs B (Fin 5)

/-- Once the round-trip norm has an inner product, no condition
on the one-way offset enters this test. -/
theorem from_returns (g : Radar.Metric M.clock.gauge.build.carrier) :
    FourOnly M.ReturnsBefore ↔ g.Three := by
  let model := M.clock.gauge.build
  rw [FourOnly,M.round_patterns _ model.measured model.generating,
    M.round_patterns _ model.measured model.generating]
  exact (CausalCuts.four g).trans Metric.rank_iff.symm

include comp sync mobile

theorem from_messages :
    let a := M.clock.gauge.build.position
    ∃ g, M.Reconstruction a g ∧
      (FourOnly M.SendsBefore ↔ g.Three) ∧
      (FourOnly M.ReturnsBefore ↔ g.Three) ∧
      (FourOnly M.SendsBefore ↔ M.LeavesSignal a) ∧
      (FourOnly M.SendsBefore ↔ Module.finrank ℝ (ℝ × M.clock.gauge.build.carrier) = 4) := by
  obtain ⟨g,r⟩ := (M.from_clocks comp sync).mp mobile
  let model := M.clock.gauge.build
  have f : FourOnly M.SendsBefore ↔ Module.finrank ℝ model.carrier = 3 := by
    rw [FourOnly,M.forward_patterns _ model.measured model.generating sync,
      M.forward_patterns _ model.measured model.generating sync]
    exact CausalCuts.four g
  refine ⟨g,r,f.trans Metric.rank_iff.symm,M.from_returns g,
    f.trans (M.clock_signal comp sync mobile).symm,
    fun h => (show g.Three from Metric.of_rank (f.mp h)).spacetime,?_⟩
  intro h
  haveI : Module.Finite ℝ (ℝ × model.carrier) := Module.finite_of_finrank_pos
    (by rw [h]; decide)
  haveI : Module.Finite ℝ model.carrier := Module.Finite.of_surjective
    (LinearMap.snd ℝ ℝ model.carrier) (fun x => ⟨(0,x),rfl⟩)
  change Module.finrank ℝ (ℝ × model.carrier) = 4 at h
  rw [Module.finrank_prod,Module.finrank_self] at h
  exact f.mpr (by omega)

end
end Relay.Medium
