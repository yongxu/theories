import SheetStretch

/-! Calculate the derivative in the two physical frames.
Neither cone matching nor a calibration factor is assumed. -/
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

omit [FiniteDimensional ℝ V] in
theorem stretch_full (d : S.Full) (c : ℝ) (v : W) :
    S.stretch c v = c • v + (1-c) • S.P v := by
  have h : S.axis v + S.P v = v := d v
  rw [S.stretch_apply,eq_sub_of_add_eq h]
  module

variable {S m}
namespace Matches
variable (k : S.Matches m q j Λ M f)
include k

omit [FiniteDimensional ℝ V] in
theorem size (r : 0 < c) (i : x ∈ S.zone) :
    S.B ((M.stretched c).make (Λ/c^2)) (S.stretch c x) = S.B m x := by
  simp only [B,coord,S.stretch_phase,S.stretch_radius,k.2.2.2 _ _ i,
    Mass.make,Mass.stretched,mul_div_cancel_left₀ _ r.ne']
  have a : 0 < S.β x := i
  field_simp

theorem tangent (d : S.Full) (r : 0 < c) (i : x ∈ S.zone) (v : W) :
    (S.resize m M Λ r).matrix x v = c • v := by
  let F := S.frame ((M.stretched c).make (Λ/c^2))
  apply (F.move (S.stretch c x)).injective
  change F.vec (S.stretch c x) _ = F.vec (S.stretch c x) _
  let L := (S.stretch c).toContinuousLinearMap
  have t : (S.resize m M Λ r).atPoint = L := rfl
  refine ((S.resize m M Λ r).link x v).trans ?_
  rw [LocalFrame.D,t,L.hasFDerivAt.fderiv,map_smul]
  change S.stretch c ((S.frame m).vec x v) = c •
    (S.frame ((M.stretched c).make (Λ/c^2))).vec (S.stretch c x) v
  rw [S.vec m i,S.vec _ (S.stretch_mem r i),k.size r i,map_add,map_sub,map_smul,map_smul,
    S.stretch_full d,S.stretch_full d,S.stretch_full d,S.pk,S.proj,δ,δ,S.stretch_radius,
    mul_inv_rev]
  linear_combination (norm := module)
    -((S.β x)⁻¹ * (inv_mul_cancel₀ r.ne')) • (S.P v)

end Matches
end Sheet
end
end Radar.Optics
