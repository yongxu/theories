import SheetWeight
import ConeSource

/-! Every smooth map carrying the local causal cones and the
electromagnetic two-form to another geometry passing the nine
light tests has exactly one metric scale, the coupling ratio. -/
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

namespace Solution
variable (d : S.Solution m q j Λ) (p : g.Basis3 e a b) (cones : C.SameCones g)
include d cones p
variable (same : C.SameField g (S.emitter q) B)
    (law : (H.patch h).Nine r s t (H.ricci h) (fun y => stress g (B y)) κ)
include same law

theorem factor (i : x ∈ S.zone) (lit : q x ≠ 0) :
    ∀ y ∈ S.zone, C.factor g y = κ / (2*j) := by
  let D := cones.units p
  let R (y : W) := κ * (D.rate y ^ 4 * q y ^ 2)
  have target (y) (a : y ∈ S.zone) : D.frame.AlongRay p y S.k (R y) :=
    cones.rescaled p h same law a (S.energy q y)
  obtain ⟨c,u,b⟩ := d.proportional target
    (fun y _ z => by simp [R,z]) i lit
  have w := (b x i).2
  simp only [R,(b x i).1] at w
  have l : κ*c^2 = 2*j := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 u.ne') (pow_ne_zero 2 lit))
    linarith only [w]
  intro y a
  have t : D.rate y ^ 2 * C.factor g y = 1 := cones.relation p a
  rw [(b y a).1] at t
  apply (eq_div_iff (mul_pos zero_lt_two d.positive).ne').mpr
  rw [← l]
  linear_combination κ * t

end Solution
end Sheet
end
end Radar.Optics
