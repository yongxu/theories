import RemoveTrace

/-! Compare the pulled-back Ricci tensors even where the derivative
of the map could be singular. The adjusted difference stays smooth. -/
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

def gap (C : Overlap F H) (p : g.Basis3 e a b) (q : g.Basis3 l m n) (y : U) : Form (W) :=
  (H.ricci q (C.atPoint y)).compl₁₂ (C.matrix y).toLinearMap (C.matrix y).toLinearMap -
    F.ricci p y

theorem gap_apply (C : Overlap F H) (x : U) (v w : W) : C.gap p q x v w =
    H.ricci q (C.atPoint x) (C.matrix x v) (C.matrix x w) - F.ricci p x v w := rfl

theorem moving_ricci (H : LocalFrame Z (W)) {f : U → Z} (i : f x ∈ H.region)
    (d : ContDiffAt ℝ ∞ f x)
    {v w : U → ℝ × V} (a : ContDiffAt ℝ ∞ v x) (b : ContDiffAt ℝ ∞ w x) :
    ContDiffAt ℝ ∞ (fun y => H.ricci p (f y) (v y) (w y)) x := by
  haveI := p.finite
  let R := fun y : U => (H.ricci p (f y) (w y)).toContinuousLinearMap
  have h : ContDiffAt ℝ ∞ R x := by
    apply p.clm_smooth
    intro z
    have t : ContDiffAt ℝ ∞ (fun y => (H.ricci p (f y) z).toContinuousLinearMap) x :=
      p.clm_smooth fun u => (H.smooth_ricci p i z u).comp x d
    apply (t.clm_apply b).congr_of_eventuallyEq
    filter_upwards [d.continuousAt.eventually (H.opened.mem_nhds i)] with y j using H.ricci_sym p j _ _
  apply (h.clm_apply a).congr_of_eventuallyEq
  filter_upwards [d.continuousAt.eventually (H.opened.mem_nhds i)] with y j using H.ricci_sym p j _ _

variable (C)
theorem smooth_gap (i : x ∈ F.region) {v w : U → ℝ × V}
    (s : ContDiffAt ℝ ∞ v x) (t : ContDiffAt ℝ ∞ w x) :
    ContDiffAt ℝ ∞ (fun y => C.gap p q y (v y) (w y)) x :=
  (moving_ricci q H (C.inside x i) (C.smooth _ i) ((C.regular i).clm_apply s)
    ((C.regular i).clm_apply t)).sub
    (moving_ricci p F (f := id) i contDiffAt_id s t)

end Overlap
end
end Radar
