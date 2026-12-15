import FiniteTable
import LineSavings
import OneShort

/-! The exact transition in one fixed medium. Missing any part
of the one-tick allowance permits every finite size at a single
scale. Keeping the allowance gives the true capacity. -/
namespace Relay.Deadline
noncomputable section
open Set Lattice Filter Radar Radar.CausalCuts

open Guard

theorem guard_limit (n : ℕ) (b : ℝ) :
    Tested (direct system.clock) b (Fin n) ↔ b < 1 ∨ n ≤ 4 := by
  have h (m : ℕ) : Tested (direct system.clock) (↑(1:ℕ) : ℝ) (Fin m) ↔ m ≤ 4 := by
    have size : ∀ x, system.clock.rate x = ‖grid 3 x‖ := fun x => (budget x).1
    obtain ⟨s,r⟩ := Travel.faithful _ system.clock size
    have u := system.finite_direct (J := Fin m) (d := 1) (by simpa using saves)
      _ r (full_grid 3) s
    rw [u,capacity (euclidean 3),finrank_euclideanSpace_fin]
  constructor
  · intro t
    by_cases b1 : b < 1
    · exact Or.inl b1
    have red {X Y : ℤ × Grid 3} {yes : Prop}
        (e : WithSlack (direct system.clock) b X Y yes) :
        WithSlack (direct system.clock) (↑(1:ℕ) : ℝ) X Y yes :=
      ⟨fun i => by rw [Nat.cast_one]; linarith [e.1 i],e.2⟩
    obtain ⟨p,y,z,a⟩ := t
    exact Or.inr ((h n).mp ⟨p,y,z,fun A i => ⟨red (a A i).1,red (a A i).2⟩⟩)
  rintro (lt|le)
  · obtain ⟨p,y,z,q⟩ := all_sizes system_clock n
    exact system.small_guard lt (q 1 (by decide)).1
  exact (outbound _).complete b (((outbound _).iff ((outbound _).ahead
    (show Savings (direct system.clock) (↑(1:ℕ) : ℝ) from by simpa using saves))).mp
      ((h n).mpr le))

theorem threshold (n : ℕ) (b : ℝ) :
    (Tested (direct system.clock) b (Fin n) ↔ b < 1 ∨ n ≤ 4) ∧
    (Tested (Guard.round system.clock) b (Fin n) ↔ b < 1 ∨ n ≤ 4) := by
  rw [symmetric]
  exact ⟨guard_limit n b,guard_limit n b⟩

end
end Relay.Deadline
