import AuxRate

/-! Define the raw state everywhere. Only its restriction to a
regular open set is used as a differentiable function. -/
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

def reciprocal (C : Overlap F H) (g : Metric V) (y : U) :=
  (Real.sqrt (C.factor g y))⁻¹

def arrow (C : Overlap F H) (_ : g.Basis3 e a b) (y : U) : W :=
  Metric.raised e a b ((fderiv ℝ (C.reciprocal g) y).comp (F.vec y))

def state (C : Overlap F H) (p : g.Basis3 e a b) (y : U) : J :=
  (C.reciprocal g y,
   g.tensor (C.arrow p y) (C.arrow p y) / (2 * C.reciprocal g y),C.arrow p y)

theorem state_bound (C : Overlap F H) (h : 0 < C.factor g x) :
    1 ≤ ‖C.state p x‖ ^ 2 * C.factor g x := by
  have a : ‖C.reciprocal g x‖ ≤ ‖C.state p x‖ := norm_fst_le (C.state p x)
  have r : ‖C.reciprocal g x‖ ^ 2 * C.factor g x = 1 := by
    rw [Real.norm_eq_abs,sq_abs,reciprocal,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']
  exact r.ge.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) a 2) h.le)

namespace SameCones
variable (c : C.SameCones g)
theorem raw_rate (i : x ∈ F.region) : C.reciprocal g x = (c.units p).rate x := by
  classical
  change _ = (if x ∈ F.region then (Real.sqrt (C.factor g x))⁻¹ else 1)
  rw [if_pos i]
  rfl

theorem raw_grad (i : x ∈ F.region) : C.arrow p x = (c.units p).grad p x := by
  have t : C.reciprocal g =ᶠ[𝓝 x] (c.units p).rate := by
    filter_upwards [F.opened.mem_nhds i] with y j using c.raw_rate p j
  rw [arrow,Units.grad,t.fderiv_eq]

theorem raw_state (i : x ∈ F.region) : C.state p x =
    ((c.units p).rate x, auxiliary (c.units p) p x, (c.units p).grad p x) := by
  rw [state,c.raw_rate p i,c.raw_grad p i]
  rfl

end SameCones
end Overlap
end
end Radar
