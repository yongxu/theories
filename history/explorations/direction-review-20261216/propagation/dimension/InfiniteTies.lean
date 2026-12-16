import AllBits

/-! At every scale the inclusive question allows arbitrarily
large tables. The strict large-scale order has exactly four
dimensions. Both observations concern one fixed lattice medium. -/
namespace Relay.Deadline
noncomputable section
open Set Lattice Filter Radar Radar.CausalCuts

def system := delay.realize separate

theorem system_clock : system.clock = delay := delay.clock_eq separate

theorem budget (x : Grid 3) :
    system.clock.rate x = ‖grid 3 x‖ ∧
    (system.clock.ticks x:ℝ) ≤ system.clock.rate x + 1 := by
  rw [system_clock,stable]
  exact ⟨rfl,(close x).2⟩

theorem mismatch :
    let M := system
    M.clock.LocallyFinite ∧ M.clock.Separated ∧ M.clock.gauge.Reciprocal ∧
      M.Freedom (grid 3) ∧ Medium.FourOnly M.SendsBefore ∧ Medium.FourOnly M.ReturnsBefore ∧
      ∀ n : ℕ, ∃ (p : Fin n → ℤ × Grid 3) (y z : Set (Fin n) → ℤ × Grid 3),
        ∀ m : ℕ, 0 < m → Table M.SendsBy p y z m ∧ Table M.ReturnsBy p y z m := by
  let M := system
  have size (x) : M.clock.rate x = ‖grid 3 x‖ := (budget x).1
  obtain ⟨s,r⟩ := Travel.faithful _ M.clock size
  have comp := uniform_iff.mp M.converting
  have dim : Module.Finite ℝ (E 3) ∧ 4 = Module.finrank ℝ (E 3) + 1 :=
    ⟨inferInstance,by rw [finrank_euclideanSpace_fin]⟩
  exact ⟨system_clock.symm ▸ bounded,system_clock.symm ▸ separate,s,
    (M.free_test comp s (full_grid 3) r).mpr ⟨euclidean 3⟩,
    (M.forward_exact _ r (full_grid 3) (euclidean 3) s 4).mpr dim,
    (M.round_exact _ r (full_grid 3) (euclidean 3) 4).mpr dim,
    all_sizes system_clock⟩

end
end Relay.Deadline
