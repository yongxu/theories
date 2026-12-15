import TimeBound

/-! An interval defined only by who can reach whom shrinks in
the ordinary topology. In particular no event can lie on a nontrivial loop. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

namespace TimeControl
variable {τ : U → ℝ} (h : F.TimeControl g τ)
include h

theorem tight : F.Tight g := by
  intro x i N n
  obtain ⟨L,p,b⟩ := h.bounds x i
  obtain ⟨R,r,a⟩ := Metric.mem_nhds_iff.mp (inter_mem n b)
  have c : ContinuousAt (fun y => L * (τ y - τ x)) x :=
    continuousAt_const.mul ((h.diff _ i).continuousAt.sub continuousAt_const)
  have v : L * (τ x - τ x) < R := by simpa using r
  filter_upwards [c.eventually (gt_mem_nhds v)] with y u
  intro z e j
  have s : L * (τ z - τ x) < R :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (h.ordered j) _) p.le).trans_lt u
  have speed (w) (q : ‖w-x‖ < R) := (a (show w ∈ Metric.ball x R by
    rwa [Metric.mem_ball,dist_eq_norm])).2
  have t := (h.bound p speed e s).trans_lt s
  exact (a (show z ∈ Metric.ball x R by rwa [Metric.mem_ball,dist_eq_norm])).1

end TimeControl

theorem Tight.antisymm (h : F.Tight g) (a : F.Reaches g x y) (b : F.Reaches g y x) : x = y := by
  by_contra n
  have e := h x (endpoints a).1 {y}ᶜ (IsOpen.mem_nhds isOpen_compl_singleton n)
  exact e.self_of_nhds y a b rfl

end
end Radar.LocalFrame
