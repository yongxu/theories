import StretchRead

/-! Realize both free conversion factors for every illuminated
solution. The event map is bijective on the whole region. -/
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

variable {e a b : V} {S m}

variable {q : (ℝ × V) → ℝ} {j Λ : ℝ}

namespace Solution
variable (d : S.Solution m q j Λ)
include d

theorem stretched (p : g.Basis3 e a b) (i : x ∈ S.zone) (lit : q x ≠ 0)
    {c l : ℝ} (r : 0 < c) (u : 0 < l) :
    ∃ m' q', ∃ C : Overlap (S.frame m) (S.frame m'),
      S.Solution m' q' (j/l^2) (Λ/c^2) ∧ C.SameCones g ∧
      BijOn C.atPoint S.zone S.zone ∧
      ∀ y ∈ S.zone, C.factor g y = c^2 ∧ q' (C.atPoint y) = (l/c)*q y ∧
        (∀ v, C.matrix y v = c • v) ∧
        (∀ v w, g.tensor (S.emitter q' (C.atPoint y) (C.matrix y v)) (C.matrix y w) =
          (l*c) * g.tensor (S.emitter q y v) w) ∧
        (∀ v w, S.matter q' (C.atPoint y) (C.matrix y v) (C.matrix y w) =
          l^2 * S.matter q y v w) ∧
        (∀ v w, S.matter q' (C.atPoint y) v w = (l/c)^2 * S.matter q y v w) := by
  obtain ⟨pos,n,_,M,f,k⟩ := d.forces i lit
  have full := (S.all_four n).mpr (show g.Three from ⟨e,a,b,p⟩).spacetime
  refine ⟨_,_,S.resize m M Λ r,k.transformed pos n full r u,k.cones full r,?_,fun y t =>
    ⟨k.factor full r t,k.amplitude_change r t l,k.tangent full r t,
      k.form full r l t,k.stress_form full r l t,k.reading r l t⟩⟩
  refine ⟨fun _ h => S.stretch_mem r h,?_,?_⟩
  · exact (show Function.LeftInverse (S.stretch c⁻¹) (S.stretch c) from
      S.stretch_undo full r).injective.injOn
  intro y h
  refine ⟨S.stretch c⁻¹ y,S.stretch_mem (inv_pos.mpr r) h,?_⟩
  simpa only [inv_inv] using S.stretch_undo full (inv_pos.mpr r) y

end Solution
end Sheet
end
end Radar.Optics
