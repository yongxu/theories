import EveryRepeat
import FixedTrack

/-! Terminal order tests on the two fixed choices of stable
clock in the reversible network. -/
namespace Relay.TrackPlan
noncomputable section
open Filter Lattice Set Radar Radar.CausalCuts

namespace Catalog
variable (C : Catalog Sites)

theorem five :
    ∃ (p : Fin 5 → ℤ × Sites) (y z : Set (Fin 5) → ℤ × Sites),
      ∀ m : ℕ, 0 < m → (C.slow.medium C.all).BothTables p y z m := by
  let M := C.slow.medium C.all
  have rate : ∀ x, M.clock.rate x = ‖Lattice.four x‖ :=
    C.rate Lattice.four (C.sizes halves) 0
  obtain ⟨s,r⟩ := Travel.faithful _ M.clock rate
  apply M.every_repeat (fun x => (rate x).trans (r x))
  rw [← M.send_table.1,M.forward_patterns _ r full_four s,capacity (euclidean 4),
    finrank_euclideanSpace_fin]

theorem only_four (k : ℕ) :
    let M := (C.fast k).medium C.all
    Medium.FourOnly M.SendsBefore ∧ Medium.FourOnly M.ReturnsBefore := by
  let M := (C.fast k).medium C.all
  have rate : ∀ x, M.clock.rate x = ‖halves x‖ :=
    C.rate halves (C.sizes Lattice.four) k
  obtain ⟨s,r⟩ := Travel.faithful _ M.clock rate
  have dim : Module.Finite ℝ (E 3) ∧ 4 = Module.finrank ℝ (E 3) + 1 :=
    ⟨inferInstance,by rw [finrank_euclideanSpace_fin]⟩
  exact ⟨(M.forward_exact _ r halves_full (euclidean 3) s 4).mpr dim,
    (M.round_exact _ r halves_full (euclidean 3) 4).mpr dim⟩

end Catalog
end
end Relay.TrackPlan
