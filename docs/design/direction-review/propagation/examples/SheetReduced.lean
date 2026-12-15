import ConeUnits
import SheetVacuum

/-! Once the comparison Ricci tensor has a constant metric
part, determine the common scale and the full stress weights. -/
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


variable {w : (ℝ × V) → ℝ} {L : ℝ}
  (p : g.Basis3 e a b) (cones : C.SameCones g)
include cones

namespace Solution
variable (d : S.Solution m q j Λ)
include d p

theorem reduced
    (target : ∀ y ∈ S.zone, (cones.units p).frame.AlongRay p y S.k
      (κ*((cones.units p).rate y ^ 2 * w y)))
    (fixed : ∀ y ∈ S.zone, (cones.units p).frame.ricci p y S.l S.k = L)
    (i : x ∈ S.zone) (lit : q x ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ a*L = Λ ∧ ∀ y ∈ S.zone,
      C.factor g y = a ∧ κ*w y = 2*j*q y^2 := by
  let D := cones.units p
  have a : S.Aligned m p D := d.aligned target
  have c (y) (r : y ∈ S.zone) : D.frame.ricci p y S.l S.k = L := fixed _ r
  have n := d.active_two i lit
  obtain ⟨u,t⟩ := D.uniform p (d.fixed_gradient n a c i lit)
  have pos : 0 < u := (t x i) ▸ D.pos x
  have l := d.cosmological n a c i lit x i
  rw [t x i] at l
  refine ⟨(u^2)⁻¹,inv_pos.mpr (pow_pos pos _),?_,?_⟩
  · rw [l,inv_mul_cancel_left₀ (pow_ne_zero 2 pos.ne')]
  intro y r
  have k : D.rate y ^ 2 * C.factor g y = 1 := cones.relation p r
  rw [t y r] at k
  refine ⟨(inv_eq_of_mul_eq_one_right k).symm,?_⟩
  obtain ⟨_,er⟩ := target y r
  have e := er S.l S.l
  obtain ⟨_,f⟩ := d.ray p r
  have b := d.homogeneous n a c i lit y r S.l S.l
  rw [f] at b
  have z := b.symm.trans e
  simp only [show g.tensor S.l S.l = 0 from S.ll,show g.tensor S.k S.l = 1 from S.kl,
    mul_zero,mul_one,zero_add] at z
  apply mul_left_cancel₀ (pow_ne_zero 2 (D.pos y).ne')
  change D.rate y^2 * (2*j * q y^2) = κ * (D.rate y^2 * w y) at z
  linarith only [z]

end Solution
end Sheet
end
end Radar.Optics
