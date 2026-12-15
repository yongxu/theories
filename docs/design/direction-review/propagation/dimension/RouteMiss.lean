import MissWitness
import FiniteReach

/-! Allow intermediate sites that are not terminals. Two separately
chosen scalar bounds certify the outward and return journey. -/
namespace Relay.Medium
noncomputable section
open Filter Topology Set Radar Radar.CausalCuts
variable {G W I O T V : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (M : Medium L P)

def Blocked (X Y : ℤ × G) :=
  ∃ φ : G →+ ℝ, M.Height φ ∧ (Y.1:ℝ)-X.1 ≤ φ (Y.2-X.2)

def BlockedRound (X Y : ℤ × G) :=
  ∃ φ ψ : G →+ ℝ, M.Height φ ∧ M.Height ψ ∧
    2*((Y.1:ℝ)-X.1) ≤ φ (Y.2-X.2) + ψ (-(Y.2-X.2))

variable (law : ∀ φ : G →+ ℝ, M.Height φ ↔ ∀ x, φ x ≤ M.clock.rate x)
include law

theorem blocked_iff (X Y : ℤ × G) : M.Blocked X Y ↔ ¬M.DirectTest X Y := by
  rw [(M.forward_cost X Y).1,not_lt]
  constructor
  · rintro ⟨φ,h,a⟩
    exact a.trans ((law φ).mp h _)
  intro h
  obtain ⟨φ,a,t⟩ := M.envelope (Y.2-X.2)
  exact ⟨φ,(law φ).mpr a,h.trans_eq t.symm⟩

theorem blocked_round_iff (X Y : ℤ × G) : M.BlockedRound X Y ↔ ¬M.RoundTest X Y := by
  rw [(M.round_cost X Y).1,not_lt]
  let u := Y.2-X.2
  change M.BlockedRound X Y ↔ (Y.1:ℝ)-X.1 ≤ (M.clock.rate u + M.clock.rate (-u))/2
  rw [le_div_iff₀' zero_lt_two]
  constructor
  · rintro ⟨φ,ψ,h,k,a⟩
    exact a.trans (add_le_add ((law φ).mp h _) ((law ψ).mp k _))
  intro h
  obtain ⟨φ,a,t⟩ := M.envelope u
  obtain ⟨ψ,b,s⟩ := M.envelope (-u)
  exact ⟨φ,ψ,(law φ).mpr a,(law ψ).mpr b,h.trans_eq (congrArg₂ (· + ·) t s).symm⟩

end
end Relay.Medium

namespace Relay.TrackPlan

theorem denial {G : Type*} [AddCommGroup G] (D : TrackPlan G)
    (s : Function.Surjective D.jump) (X Y : ℤ × G) :
    let M := D.medium s
    (M.Blocked X Y ↔ ¬M.DirectTest X Y) ∧
    (M.BlockedRound X Y ↔ ¬M.RoundTest X Y) :=
  ⟨(D.medium s).blocked_iff (D.exact_heights s) X Y,
    (D.medium s).blocked_round_iff (D.exact_heights s) X Y⟩

end Relay.TrackPlan
