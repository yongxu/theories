import RawScale
import ComparisonSystem

/-! On a regular patch all components satisfy the same equation,
with coefficients that still make sense at any suspected singularity. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U} {e a b l m n : V} (p : g.Basis3 e a b) (q : g.Basis3 l m n)

namespace Overlap
open LocalFrame
variable {C : Overlap F H}
local notation "J" => ℝ × ℝ × (ℝ × V)

theorem SameCones.transport (c : C.SameCones g) (i : x ∈ F.region) :
    DifferentiableAt ℝ (C.state p) x ∧
    ∀ v, fderiv ℝ (C.state p) x v = C.direct p q v x (C.state p x) := by
  let A := c.units p
  let B (y : U) := (A.rate y,auxiliary A p y,A.grad p y)
  have a : C.state p =ᶠ[𝓝 x] B := by
    filter_upwards [F.opened.mem_nhds i] with y j using c.raw_state p j
  have d := ((A.smooth i).differentiableAt (by simp)).hasFDerivAt.prodMk
    ((((smooth_aux p (A := A) i).differentiableAt (by simp)).hasFDerivAt).prodMk
      ((A.regular p i).differentiableAt (by simp)).hasFDerivAt)
  have t := d.congr_of_eventuallyEq a
  refine ⟨t.differentiableAt,?_⟩
  intro v
  let w := F.back x v
  have r := A.gradient p x w
  have s : F.D w (auxiliary A p) x =
      g.tensor (adjusted p (C.gap p q x) w) (A.grad p x) := aux_rate p q c i w
  have h : A.hess p x w = A.rate x • adjusted p (C.gap p q x) w +
      auxiliary A p x • w := recover_hess p q c i w
  rw [A.hess_apply,← eq_sub_iff_add_eq] at h
  rw [t.fderiv,a.self_of_nhds,C.direct_apply]
  change (fderiv ℝ A.rate x v,fderiv ℝ (auxiliary A p) x v,fderiv ℝ (A.grad p) x v) = _
  simp only [w,D,F.onto] at r s h
  rw [r,s,h]

end Overlap
end
end Radar
