import SheetBack
import SheetReduced

/-! No match of the dark regions, amplitudes, polarization,
clock rates or cosmological constants is assumed. A light test
with a conserved source is enough to force the same dark set. -/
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

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {q : (ℝ × V) → ℝ} {j Λ κ : ℝ} {r s t : V} (h : g.Basis3 r s t)
  {H : LocalFrame Z (ℝ × V)} {C : Overlap (S.frame m) H}
  {B : Z → (ℝ × V) →ₗ[ℝ] (ℝ × V)}


variable {T : Field Z V} {w : (ℝ × V) → ℝ} {L : ℝ}
  (p : g.Basis3 e a b) (cones : C.SameCones g)
  (law : (H.patch h).Einstein r s t (H.ricci h) T κ L)
  (align : ∀ y ∈ S.zone, ∀ u v, T (C.atPoint y) (C.matrix y u) (C.matrix y v) =
    w y * S.α u * S.α v)
include cones law align

namespace Solution
variable (d : S.Solution m q j Λ)
include d p

theorem constrained (i : x ∈ S.zone) (lit : q x ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ a*L = Λ ∧ ∀ y ∈ S.zone,
      C.factor g y = a ∧ κ*w y = 2*j*q y^2 := by
  let D := cones.units p
  have target (y) (r : y ∈ S.zone) :
      D.frame.AlongRay p y S.k (κ*(D.rate y ^ 2 * w y)) :=
    ⟨L,other_ricci h p cones law align r⟩
  have c (y) (r : y ∈ S.zone) : D.frame.ricci p y S.l S.k = L := by
    have t := other_ricci h p cones law align r S.l S.k
    simpa only [S.kk,mul_zero,show g.tensor S.l S.k = 1 from S.lk,mul_one,add_zero] using t
  exact d.reduced p cones target c i lit

end Solution
end Sheet
end
end Radar.Optics
