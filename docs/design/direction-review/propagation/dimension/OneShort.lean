import LastTick
import GuardClocks

/-! Giving every pair one extra tick turns the inclusive test
into a strict one at this single scale, with any reserve below one. -/
namespace Relay.Medium
noncomputable section
open Filter Topology Set Radar Radar.CausalCuts
variable {G W I O T V : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (M : Medium L P)

open Guard

theorem last_to_early {X Y : ℤ × G} {b : ℝ} (lt : b < 1) {yes : Prop}
    (ok : M.SendsBy X Y 1 ↔ yes) :
    WithSlack (direct M.clock) b X (Guard.shift 1 Y) yes ∧
    WithSlack (direct M.clock) b (Guard.shift (-1) X) Y yes := by
  let k := M.clock.ticks (Y.2-X.2)
  have h : (k:ℝ) ≤ (Y.1:ℝ)-X.1 ↔ yes := by
    rw [M.by_cost] at ok
    simpa only [Travel.bill,one_smul,Nat.cast_one,one_mul] using ok
  have miss (n : ¬ yes) : (Y.1:ℝ)-X.1+1 ≤ k := by
    have e : Y.1-X.1 < (k:ℤ) := by exact_mod_cast lt_of_not_ge (h.not.mpr n)
    exact_mod_cast Int.add_one_le_of_lt e
  simp only [WithSlack,Guard.shift,Int.cast_add,Int.cast_neg,Int.cast_one,direct]
  change ((yes → (k:ℝ)+b < _) ∧ (¬yes → _ ≤ (k:ℝ))) ∧
    ((yes → (k:ℝ)+b < _) ∧ (¬yes → _ ≤ (k:ℝ)))
  exact ⟨⟨fun t => by linarith [h.mpr t],fun t => by linarith [miss t]⟩,
    ⟨fun t => by linarith [h.mpr t],fun t => by linarith [miss t]⟩⟩

theorem small_guard {J : Type*} {p : J → ℤ × G} {y z : Set J → ℤ × G}
    {b : ℝ} (lt : b < 1) (t : Table M.SendsBy p y z 1) :
    Tested (direct M.clock) b J :=
  ⟨p,fun A => Guard.shift 1 (y A),fun A => Guard.shift (-1) (z A),fun A i =>
    ⟨(M.last_to_early lt (t A i).1).1,(M.last_to_early lt (t A i).2).2⟩⟩

end
end Relay.Medium
