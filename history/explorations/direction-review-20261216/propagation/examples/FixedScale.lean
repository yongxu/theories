import RayTest
import KernelScale
import StressTrace
import SheetNoDarkAssumption

/-! A constant ruler ratio forces a matching radiation stress.
No identification of the two polarizations is required. -/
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


variable {L : ℝ} (p : g.Basis3 e a b) (cones : C.SameCones g)
  (law : (H.patch h).Einstein r s t (H.ricci h) (fun y => stress g (B y)) κ L)

namespace Solution
variable (d : S.Solution m q j Λ)
include d p

theorem precise_ricci (i : x ∈ S.zone) (u v : W) :
    (S.frame m).ricci p x u v = Λ * g.tensor u v + 2*j * (q x)^2 * S.α u * S.α v := by
  apply LocalFrame.ray_einstein p i (show g.tensor S.k S.k = 0 from S.kk)
    ((S.equation m p _ _ _).mpr d.gravity)
  intro z w
  simp only [S.matter_eq,LinearMap.smul_apply,smul_eq_mul,flux_apply,mul_assoc]

variable {A : (S.frame m).Units}
theorem still_ricci (i : x ∈ S.zone) (z : ∀ᶠ y in 𝓝 x, A.grad p y = 0)
    (u v : W) :
    A.frame.ricci p x u v = A.rate x^2 * Λ * g.tensor u v +
      (A.rate x ^ 2 * (2*j * (q x)^2)) * S.α u * S.α v := by
  have r : A.hess p x = 0 := LinearMap.ext (A.stationary p x z)
  rw [A.ricci p i,d.precise_ricci p i]
  simp only [r,map_zero,LinearMap.zero_apply,z.self_of_nhds]
  ring

include cones law
theorem still_stress (i : x ∈ S.zone)
    (z : ∀ᶠ y in 𝓝 x, (cones.units p).grad p y = 0) :
    let D := cones.units p
    L = D.rate x ^ 2 * Λ ∧
    ∀ u v, κ * stress g (B (C.atPoint x)) (C.matrix x u) (C.matrix x v) =
      2*j * (q x)^2 * S.α u * S.α v := by
  let D := cones.units p
  have m := cones.normalized p
  have hx : x ∈ D.frame.region := i
  have hz := C.inside x i
  have r := LocalFrame.ray_half p (F := D.frame) (show g.tensor S.k S.k = 0 from S.kk)
    (d.still_ricci p i z)
  have a := m.scalar p h hx
  change Patch.halfTrace _ _ _ (H.ricci h) (C.atPoint x) = _ at a
  rw [Electromagnetic.trace law hz,r] at a
  have b : L = D.rate x ^ 2 * Λ := mul_left_cancel₀ two_ne_zero a
  refine ⟨b,fun u v => ?_⟩
  have l := m.ricci p h hx u v
  rw [show ((cones.units p).normal C).atPoint x = C.atPoint x from rfl,
    Electromagnetic.ricci law hz,m.iso hx,d.still_ricci p i z,b] at l
  simp only [LocalFrame.Units.matrix,map_smul,LinearMap.smul_apply,smul_eq_mul] at l
  apply mul_left_cancel₀ (pow_ne_zero 2 (D.pos x).ne')
  unfold D at l ⊢
  linarith only [l]

end Solution
end Sheet
end
end Radar.Optics
