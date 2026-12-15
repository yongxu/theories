import FiniteTable

/-! The round trip version can be checked on that clock alone.
The upper bound quantifies over all choices of labels. -/
namespace Relay.Medium
noncomputable section
open Filter Topology Set Radar Radar.CausalCuts
variable {G W I O T V : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (M : Medium L P)

open Guard
variable {J : Type*} [Finite J] {d : ℕ}
  (a : G →+ V) (size : ∀ x, ‖a x‖ = M.clock.gauge.radar.time x)
  (full : Submodule.span ℝ (range a) = ⊤) (g : Radar.Metric V)

include size full

theorem by_returns (s : Savings (Guard.round M.clock) d) :
    Tested (Guard.round M.clock) d J ↔ Allows (Flat (V := V)) J := by
  have r : M.RoundTest = Under M.clock.gauge.radar := by
    funext X Y
    exact propext (M.round_cost X Y).1
  rw [(return_trip _).iff ((return_trip _).ahead s),← r,M.round_cuts a size full]

include g

theorem guard_returns (s : Savings (Guard.round M.clock) d) (n : ℕ) :
    (Tested (Guard.round M.clock) d (Fin n) ∧ ¬Tested (Guard.round M.clock) d (Fin (n+1))) ↔
      FiniteDimensional ℝ V ∧ n = Module.finrank ℝ V + 1 := by
  rw [M.by_returns a size full s,M.by_returns a size full s]
  exact CausalCuts.exact g n

theorem guard_direct (s : Savings (direct M.clock) d) (sync : M.clock.gauge.Reciprocal)
    (n : ℕ) :
    (Tested (direct M.clock) d (Fin n) ∧ ¬Tested (direct M.clock) d (Fin (n+1))) ↔
      FiniteDimensional ℝ V ∧ n = Module.finrank ℝ V + 1 := by
  rw [M.finite_direct s a size full sync,M.finite_direct s a size full sync]
  exact CausalCuts.exact g n

end
end Relay.Medium
