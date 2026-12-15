import ReceiverSplit
import ChosenDial
import Coordinates

/-! A reversible three-dimensional medium with the exact station
property. The curved schedule is realized on integer site and
date labels in this very medium. -/
namespace Relay.TrackPlan
noncomputable section
open Filter Lattice Set Radar Radar.Gradiometer Medium

variable {n : ℕ} {D : TrackPlan (Grid n)}

theorem Catalog.grid_shape (C : Catalog (Grid n)) (q : ℕ → ℕ) (m : ℕ) :
    (C.layout (grid n) q m).Shape n (grid n) :=
  C.shape _ (distinct_grid n) (full_grid n) _ _

theorem Shape.placed (h : D.Shape n (grid n)) (i : Function.Surjective D.jump) :
    let M := D.medium i
    M.AllTargets (grid n) ∧ M.clock.gauge.Reciprocal ∧
    Nonempty (Representation M (grid n) id) := by
  have all := (h.targets i).mpr (grid_finite n)
  obtain ⟨_,_,_,_,_,_,full,_,_,_,sync,_⟩ := h
  exact ⟨all,sync,represent full sync all tendsto_id⟩

/-- Both moving displays permit passing information forward.
The schedule supplies the nonlinear reading of the central clock. -/
theorem same_network :
    ∃ D : TrackPlan (Grid 3), D.Shape 3 (grid 3) ∧
      ∃ h : Function.Surjective D.jump,
      let M := D.medium h
      M.AllTargets (grid 3) ∧
      ∃ C : Stations (Grid 3), M.Waits id C ∧ ¬ M.AffineRow (grid 3) id C ∧
        ∀ d ∈ Ioo (0:ℝ) 1, ∃ R : Stations (Grid 3), M.Waits id R ∧
          Representation.Recorded (M := M) (N := id) C R (-arrival d) (-d) 0 ∧
          Representation.Recorded (M := M) (N := id) C R (-d) 0 d ∧
          Representation.Recorded (M := M) (N := id) C R 0 d (arrival d) := by
  obtain ⟨A⟩ := catalog_exists (Grid 3)
  have ready := A.grid_shape (fun _ => 0) 0
  obtain ⟨all,_,⟨U⟩⟩ := ready.placed A.all
  have h : (euclidean 3).Three := Radar.Metric.of_rank (by simp [E])
  obtain ⟨e,a,b,p⟩ := h
  refine ⟨_,ready,A.all,all,U.row (falling p 0),U.keeps _,U.center_nonaffine tendsto_id p,?_⟩
  intro d hd
  exact ⟨_,(U.programmed p hd).2⟩

end
end Relay.TrackPlan
