import BoundaryWave
import Worlds

/-! The boundary is realized in ordinary Euclidean four-space.
There are unit directions left besides the polarization, and
every such rate equals half the rate in the polarization. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x k a b : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable {r : (ℝ × V) → ℝ} {F : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {C : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {P Q : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable [FiniteDimensional ℝ V] {K : (ℝ × V) → ℝ × V} {L : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
local notation "O" => ((1,0) : ℝ × V)

open Metric Relay.Lattice

def Realized (g : Metric V) :=
  ∃ e u v : V, g.Triad e u v ∧ AtBoundary g e u

theorem five (g : Metric V) (rank : Module.finrank ℝ V = 4) : Realized g := by
  haveI : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ V)
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  let e := unit x
  obtain ⟨y,hy,ey⟩ := missing (g.dot e) (by rw [Module.finrank_self,rank]; decide)
  let u := unit y
  obtain ⟨z,hz,t⟩ := missing ((g.dot e).prod (g.dot u))
    (by rw [Module.finrank_prod,Module.finrank_self,rank]; decide)
  have p : g.Triad e u (unit z) := ⟨g.dot_unit hx,g.dot_unit hy,g.dot_unit hz,g.unit_right ey,
    g.unit_right (congrArg Prod.fst t),g.unit_right (congrArg Prod.snd t)⟩
  exact ⟨e,u,_,p,boundary p.ee p.ea p.aa (by
    rw [Module.finrank_prod,Module.finrank_self,rank])⟩

omit [FiniteDimensional ℝ V] in
theorem attained : Realized (euclidean 4) := five _ (by simp [E])

end
end Radar.Maxwell
