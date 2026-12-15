import StationaryRate
import NearbyContrast

/-! Even an arbitrary replacement of the radiation strength
must leave the scale constant if its direction is retained and
there is no new radiation where the old field was dark. -/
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

variable {q : (ℝ × V) → ℝ} {j Λ : ℝ}

namespace Solution
variable (d : S.Solution m q j Λ)
include d

theorem flat_jet (i : x ∈ S.zone) (lit : q x ≠ 0) (h : S.Aligned m p A) :
    A.grad p x = 0 ∧ ∀ v, A.hess p x v = 0 := by
  obtain ⟨pos,n,_,_,_,t⟩ := d.forces i lit
  have full := (S.all_four n).mpr (show g.Three from ⟨e,a,b,p⟩).spacetime
  exact t.lit_fixed pos h full i lit

theorem scalar (h : S.Aligned m p A)
    (dark : ∀ y ∈ S.zone, q y = 0 → A.Shape p y S.k 0) :
    A.ScalarOn p (A.level p S.k S.l) S.zone := by
  refine ⟨Subset.rfl,S.open_zone,fun _ i => A.smooth_level p i _ _,?_⟩
  intro y i v
  by_cases z : q y = 0
  · rw [(dark y i z).value S.kk S.lk,zero_mul,zero_smul,add_zero]
  have r := (d.flat_jet i z h).2
  simp [LocalFrame.Units.level,r]

theorem uniform (i : x ∈ S.zone) (lit : q x ≠ 0)
    (h : S.Aligned m p A) (dark : ∀ y ∈ S.zone, q y = 0 → A.Shape p y S.k 0) :
    ∃ c, ∀ y ∈ S.zone, A.rate y = c := by
  have r := d.flat_jet i lit h
  exact (d.scalar h dark).constant (fun _ u _ => u) i (by simp [LocalFrame.Units.level,r.2]) r.1

end Solution
end Sheet
end
end Radar.Optics
