import SheetExtra
import SheetReading

/-! At any event where light is added, allow a different local
observer to check the single energy balance. No other component
and no global conservation law is supplied. -/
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
  (align : ∀ y ∈ S.zone, ∀ u v, T (C.atPoint y) (C.matrix y u) (C.matrix y v) =
    w y * S.α u * S.α v)
include cones align

namespace Solution
variable (d : S.Solution m q j Λ)
include d p

variable (K : Horizon.Constants)
  (smooth : (H.patch h).Smooth T)
  (sym : ∀ y ∈ H.region, ∀ u v, T y u v = T y v u)
  (gaps : H.Chosen h T K)
  (spot : ∀ y ∈ S.zone, q y = 0 → w y ≠ 0 →
    ∃ z : (ℝ × V), Future z ∧ g.tensor z z = 1 ∧ (H.patch h).div r s t T (C.atPoint y) z = 0)
include smooth sym gaps spot

theorem projected (i : x ∈ S.zone) (lit : q x ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ y ∈ S.zone,
      C.factor g y = a ∧ K.coupling * w y = 2*j*q y^2 ∧
      a * H.remainder h T K.coupling (C.atPoint y) = Λ := by
  let A := cones.units p
  let D := A.normal C
  have c : D.Calibrated g := cones.normalized p
  have n := (LocalFrame.chosen_iff h K smooth).mp gaps
  have paired (y) (r : y ∈ A.frame.region) (v z : W) :
      T (D.atPoint y) (D.matrix y v) (D.matrix y z) =
        A.rate y ^ 2 * w y * g.tensor S.k v * g.tensor S.k z := by
    change T (C.atPoint y) ((A.normal C).matrix y v) ((A.normal C).matrix y z) = _
    rw [LocalFrame.Units.matrix,LocalFrame.Units.matrix]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,align y r,α]
    ring
  have target (y) (r : y ∈ S.zone) :
      A.frame.AlongRay p y S.k (K.coupling * (A.rate y^2 * w y)) :=
    cones.ray_back p h r n (paired y r)
  have u := d.constant_rest (d.active_two i lit) target
  have fixed : ∃ L, ∀ y ∈ S.zone, A.frame.ricci p y S.l S.k = L := by
    apply u
    intro y j dark added
    obtain ⟨z,f,t,e⟩ := spot y j dark (by intro l;apply added;rw [l,mul_zero,mul_zero])
    obtain ⟨v,rfl⟩ := c.surjective p j z
    refine ⟨v,(c.future.test j v).mpr f,(c.iso j v v).symm.trans t,?_⟩
    rw [c.ray_derivative p h n paired S.kk S.lk smooth sym j]
    exact mul_eq_zero_of_right _ e
  obtain ⟨L,k⟩ := fixed
  obtain ⟨a,r,b,z⟩ := d.reduced p cones target k i lit
  refine ⟨a,r,fun y j => ⟨(z y j).1,(z y j).2,?_⟩⟩
  change a * H.remainder h T K.coupling (D.atPoint y) = Λ
  rw [c.ray_reading p h n paired S.kk S.lk j,k y j,b]

end Solution
end Sheet
end
end Radar.Optics
