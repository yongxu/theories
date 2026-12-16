import ShapeCommutator
import SheetFocus

/-! For aligned radiation on both geometries the curvature
commutator rules out a derivative along the rays wherever
radial and transverse curvatures differ. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable (S : Sheet g)

variable [FiniteDimensional ℝ V] (m : Potential)

variable {e a b : V} {p : g.Basis3 e a b} {S m} {A : (S.frame m).Units}

def Aligned (S : Sheet g) (m : Potential) (p : g.Basis3 e a b) (A : (S.frame m).Units) :=
  ∀ y ∈ S.zone, ∃ t, A.Shape p y S.k t

namespace Aligned

variable (d : S.Aligned m p A)
include d

theorem obstruction (i : x ∈ S.zone) :
    (S.bb m x - S.cross m x) * S.α (A.grad p x) = 0 := by
  have z : (S.frame m).omega p x S.k S.k = 0 := by
    rw [S.match_omega m p i,S.Ωk,S.L_apply,S.kk,S.pk]
    simp
  have y := LocalFrame.Units.component (p := p) (A := A) (F := S.frame m)
    (k := S.k) (l := S.l) (z := S.k) i d S.kk S.lk S.kk z S.l
  have a := LocalFrame.Units.component (p := p) (A := A) (F := S.frame m)
    (k := S.k) (l := S.l) (z := S.a) i d S.kk S.lk S.ak z S.a
  rw [show g.tensor S.k S.l = 1 from S.kl] at y
  rw [show g.tensor S.a S.a = -1 from S.aa] at a
  have r := y.symm.trans (S.axial m p i (A.grad p x))
  have s := a.symm.trans (S.lateral m p i (A.grad p x))
  linarith only [r,s]

end Aligned
end Sheet
end
end Radar.Optics
