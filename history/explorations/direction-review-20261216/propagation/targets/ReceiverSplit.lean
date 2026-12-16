import CoarseDensity
import AllStations
import SharpSplit

/-! The two reversible networks that agree on a prescribed finite
log separate at the stronger question about the actual receiver.
Here 3 and 4 count space coordinates alone. -/
namespace Relay
noncomputable section
open Filter Topology Set
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W I O T : Type*} {S : Survey W I O} {L : Lab W} {P : G → T → Port S}
    (M : Medium L P) {a : G →+ V} {N : ℕ → ℕ} {X : ℕ → G} {v : V} {t : ℝ}

theorem Medium.radar_iff [FiniteDimensional ℝ V] (small : M.clock.LocallyFinite)
    (comp : Comparable L P) (sync : M.clock.gauge.Reciprocal)
    (full : Submodule.span ℝ (range a) = ⊤) (size : ∀ x, ‖a x‖ = M.clock.gauge.radar.time x) :
    M.AllTargets a ↔ FiniteBalls a := by
  rw [Medium.targets_iff comp sync full size]
  exact ⟨fun h => h.finite_balls small,Travel.finite_controlled _ full⟩

namespace Lattice

theorem grid_finite (m : ℕ) : FiniteBalls (grid m) := by
  intro C
  obtain ⟨n,k⟩ := exists_nat_gt C
  exact (bounded_grid m n).subset (fun _ h => h.trans k.le)

theorem four_finite : FiniteBalls four := grid_finite 4

theorem three_infinite : ¬ FiniteBalls three := by
  intro h
  obtain ⟨F,_⟩ := finite_balls_unique three four h four_finite full_three full_four
  have m := F.finrank_eq
  rw [finrank_euclideanSpace_fin,finrank_euclideanSpace_fin] at m
  exact (by decide : (3:ℕ) ≠ 4) m

end Lattice

namespace TrackPlan
open Lattice

theorem Shape.targets {D : TrackPlan G} {n : ℕ} {a : G →+ E n}
    (h : D.Shape n a) (i : Function.Surjective D.jump) :
    (D.medium i).AllTargets a ↔ FiniteBalls a := by
  obtain ⟨_,_,small,_,_,_,full,_,_,_,sync,size,_⟩ := h
  exact (D.medium i).radar_iff small (uniform_iff.mp (D.medium i).converting) sync full size

theorem target_split (F : Finset Sites) (n : ℕ) :
    ∃ D H : TrackPlan Sites, D.Shape 3 three ∧ H.Shape 4 four ∧ D.SameData H F n ∧
      ∃ (i : Function.Surjective D.jump) (j : Function.Surjective H.jump),
        (∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
          ∃ X, Near three N X 0 ∧ ¬ (D.medium i).Exact N X 0) ∧
        (H.medium j).AllTargets four := by
  obtain ⟨D,H,m,b,h⟩ := sharp_split F n
  refine ⟨D,H,m,b,h,?_⟩
  obtain ⟨i,j,_⟩ := h
  refine ⟨i,j,?_,(b.targets j).mpr four_finite⟩
  have bad : ¬ (D.medium i).Nearby three := by
    intro near
    have q := m.targets i
    obtain ⟨_,_,_,_,_,_,full,_,_,_,sync,size,_⟩ := m
    exact three_infinite (q.mp
      ((Medium.nearby_iff (uniform_iff.mp (D.medium i).converting) sync full size).mp near))
  unfold Medium.Nearby at bad
  push Not at bad
  exact bad

end TrackPlan
end
end Relay
