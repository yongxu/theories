import StretchLaw
import StretchCones

/-! How the covariant field, covariant stress and locally
measured energy differ in a pair of actual solutions. -/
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

variable {c l : ℝ} {Λ j : ℝ} {M : Mass} {f : ℝ → ℝ} {q : (ℝ × V) → ℝ}

namespace Matches
variable {S m} (k : S.Matches m q j Λ M f) (d : S.Full) (r : 0 < c)
include k r

include d in
theorem form (l : ℝ) (i : x ∈ S.zone) (u v : W) :
    let C := S.resize m M Λ r
    g.tensor (S.emitter (S.strength (resizedPulse f c l)) (C.atPoint x) (C.matrix x u))
      (C.matrix x v) = (l*c) * g.tensor (S.emitter q x u) v := by
  dsimp only
  rw [k.tangent d r i,k.tangent d r i,S.amplitude,S.amplitude]
  have z : S.strength (resizedPulse f c l) ((S.resize m M Λ r).atPoint x) =
      l/c * q x := k.amplitude_change r i l
  simp only [z,map_smul,LinearMap.smul_apply,smul_eq_mul]
  field_simp

theorem reading (l : ℝ) (i : x ∈ S.zone) (v w : W) :
    S.matter (S.strength (resizedPulse f c l)) (S.stretch c x) v w =
    (l/c)^2 * S.matter q x v w := by
  rw [S.matter_eq,S.matter_eq,k.amplitude_change r i l]
  simp only [LinearMap.smul_apply,smul_eq_mul,mul_pow,mul_assoc]

include d in
theorem stress_form (l : ℝ) (i : x ∈ S.zone) (u v : W) :
    let C := S.resize m M Λ r
    S.matter (S.strength (resizedPulse f c l)) (C.atPoint x) (C.matrix x u) (C.matrix x v) =
      l^2 * S.matter q x u v := by
  dsimp only
  rw [k.tangent d r i,k.tangent d r i]
  refine (k.reading r l i (c • u) (c • v)).trans ?_
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  field_simp

end Matches
end Sheet
end
end Radar.Optics
