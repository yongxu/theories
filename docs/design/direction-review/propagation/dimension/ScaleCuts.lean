import RepeatedCuts
import RawReaders

/-! An unbounded sequence of successful finite order tables at
fixed integer labels is enough. No continuum label or imposed
convergence of experimental coordinates is part of this test. -/
namespace Relay.Medium
noncomputable section
open Filter Topology Set Radar Radar.CausalCuts
variable {G W I O T V : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (M : Medium L P)

variable {J : Type*} [Finite J]

theorem return_table :
    (Recurs M.ReturnsBefore J ↔ Allows M.RoundTest J) ∧
    (Allows M.RoundTest J ↔ Persists M.ReturnsBefore J) :=
  table_iff (fun _ _ => Iff.rfl) (fun X Y => (M.round_cost X Y).2)

theorem send_table :
    (Recurs M.SendsBefore J ↔ Allows M.DirectTest J) ∧
    (Allows M.DirectTest J ↔ Persists M.SendsBefore J) :=
  table_iff (fun _ _ => Iff.rfl) (fun X Y => (M.forward_cost X Y).2)

variable (a : G →+ V) (size : ∀ x, ‖a x‖ = M.clock.gauge.radar.time x)
  (full : Submodule.span ℝ (range a) = ⊤) (g : Radar.Metric V)
include size full

theorem round_patterns :
    Recurs M.ReturnsBefore J ↔ Allows (Flat (V := V)) J :=
  M.return_table.1.trans (M.round_cuts a size full)

theorem forward_patterns (s : M.clock.gauge.Reciprocal) :
    Recurs M.SendsBefore J ↔ Allows (Flat (V := V)) J :=
  M.send_table.1.trans (M.forward_cuts a size full s)

include g

theorem round_exact (n : ℕ) :
    (Recurs M.ReturnsBefore (Fin n) ∧ ¬ Recurs M.ReturnsBefore (Fin (n+1))) ↔
      FiniteDimensional ℝ V ∧ n = Module.finrank ℝ V + 1 := by
  rw [M.round_patterns a size full,M.round_patterns a size full]
  exact CausalCuts.exact g n

theorem forward_exact (s : M.clock.gauge.Reciprocal) (n : ℕ) :
    (Recurs M.SendsBefore (Fin n) ∧ ¬ Recurs M.SendsBefore (Fin (n+1))) ↔
      FiniteDimensional ℝ V ∧ n = Module.finrank ℝ V + 1 := by
  rw [M.forward_patterns a size full s,M.forward_patterns a size full s]
  exact CausalCuts.exact g n

end
end Relay.Medium
