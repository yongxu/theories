import DoubleBound
import GuardClocks

/-! Existence of one finite guarded table is equivalent to
unbounded recurrence of a strict table under the stated law on bills. -/
namespace Relay.Medium
noncomputable section
open Filter Topology Set Radar Radar.CausalCuts
variable {G W I O T V : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (M : Medium L P)

open Guard

variable {J : Type*} [Finite J] {d : ℕ}

theorem guarded (lag : Ahead (direct M.clock) M.clock.gauge d) :
    (Tested (direct M.clock) d J ↔ Recurs M.SendsBefore J) ∧
    (Tested (Guard.round M.clock) d J ↔ Recurs M.ReturnsBefore J) := by
  have f : M.DirectTest = Under M.clock.gauge := by
    funext X Y
    exact propext (M.forward_cost X Y).1
  have b : M.RoundTest = Under M.clock.gauge.radar := by
    funext X Y
    exact propext (M.round_cost X Y).1
  rw [M.send_table.1,M.return_table.1,f,b]
  exact ⟨(outbound M.clock).iff lag,(return_trip M.clock).iff (round_lag lag)⟩

theorem finite_round (s : Savings (direct M.clock) d)
    (a : G →+ V) (size : ∀ x, ‖a x‖ = M.clock.gauge.radar.time x)
    (full : Submodule.span ℝ (range a) = ⊤) :
    Tested (Guard.round M.clock) d J ↔ Allows (Flat (V := V)) J :=
  (M.guarded ((outbound _).ahead s)).2.trans (M.round_patterns a size full)

theorem finite_direct (s : Savings (direct M.clock) d)
    (a : G →+ V) (size : ∀ x, ‖a x‖ = M.clock.gauge.radar.time x)
    (full : Submodule.span ℝ (range a) = ⊤) (sync : M.clock.gauge.Reciprocal) :
    Tested (direct M.clock) d J ↔ Allows (Flat (V := V)) J :=
  (M.guarded ((outbound _).ahead s)).1.trans (M.forward_patterns a size full sync)

end
end Relay.Medium
