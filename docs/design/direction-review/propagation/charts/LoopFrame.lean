import OrderEither

/-! A shear of the time coordinate depending on position. Spatial
rectangles can accumulate an arbitrary negative coordinate time. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

namespace Loop
variable [FiniteDimensional ℝ V] {e a b : V} (p : g.Basis3 e a b) (r : ℝ)

def component (g : Metric V) (e : V) : (W) →L[ℝ] ℝ :=
  (g.dot e).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ V)

def shift (g : Metric V) (a : V) (t : ℝ) : (W) →L[ℝ] (W) :=
  ContinuousLinearMap.id ℝ (W) + t • (component g a).smulRight ((1,0) : W)

theorem shift_value (g : Metric V) (a : V) (t : ℝ) (v : W) :
    shift g a t v = (v.1 + t * g.dot a v.2, v.2) := by
  change v + t • (g.dot a v.2 • ((1,0) : W)) = _
  ext <;> simp

theorem shift_cancel (g : Metric V) (a : V) (t s : ℝ) (u : t+s = 0) (v : W) :
    shift g a t (shift g a s v) = v := by
  rw [shift_value,shift_value]
  apply Prod.ext
  · change v.1 + s * g.dot a v.2 + t * g.dot a v.2 = v.1
    linear_combination g.dot a v.2 * u
  rfl

def leanBy (g : Metric V) (a : V) (t : ℝ) : (W) ≃L[ℝ] (W) where
  toFun := shift g a t
  invFun := shift g a (-t)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := shift_cancel g a (-t) t (neg_add_cancel _)
  right_inv := shift_cancel g a t (-t) (add_neg_cancel _)
  continuous_toFun := (shift g a t).continuous
  continuous_invFun := (shift g a (-t)).continuous

def frame (_p : g.Basis3 e a b) (r : ℝ) : LocalFrame (W) (W) where
  region := Set.univ
  opened := isOpen_univ
  connected := isPreconnected_univ
  move x := leanBy g a (r * component g e x)
  smooth _ _ := contDiffAt_const.add
    ((contDiffAt_const.mul (component g e).contDiff.contDiffAt).smul contDiffAt_const)
  dual _ _ := contDiffAt_const.add
    ((contDiffAt_const.mul (component g e).contDiff.contDiffAt).neg.smul contDiffAt_const)

theorem permits (x v : W) :
    (frame p r).causal g x v ↔ ‖v.2‖ ≤ v.1 - r*g.dot e x.2*g.dot a v.2 := by
  rw [causal_iff]
  change Future (shift g a (-(r*g.dot e x.2)) v) ↔ _
  rw [shift_value,neg_mul,← sub_eq_add_neg]
  rfl

end Loop
end
end Radar.LocalFrame
