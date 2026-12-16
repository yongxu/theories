import FieldChange
import Ricci

/-! The terms from a changing calibration cancel in curvature.
The derivative of the connection itself need not transform as
a tensor. -/
namespace Radar.Overlap.Calibrated
noncomputable section
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {C : Overlap F H} {g : Metric V} {x : U} {e a b l m n : V}
  (p : g.Basis3 e a b) (q : g.Basis3 l m n) (c : C.Calibrated g)
include c

theorem bracket_action (h : x ∈ F.region) (u v w : W) :
    H.covariant q (H.lie (fun _ => u) (fun _ => v)) (fun _ => w) (C.atPoint x) =
    C.matrix x (F.covariant p (F.lie (C.pull p u) (C.pull p v)) (C.pull p w) x) := by
  apply c.cov_change p q h (C.smooth_pull p h w) contDiffAt_const
  · exact C.lie h (C.smooth_pull p h u) (C.smooth_pull p h v)
      contDiffAt_const contDiffAt_const
      (fun _ t => (c.pull_at p t u).symm) (fun _ t => (c.pull_at p t v).symm)
  · exact fun _ t => (c.pull_at p t w).symm

theorem curvature (h : x ∈ F.region) (u v w : W) :
    H.riem q (C.atPoint x) (C.matrix x u) (C.matrix x v) (C.matrix x w) =
      C.matrix x (F.riem p x u v w) := by
  have r := H.commutator_covariant q (C.inside x h)
    (contDiffAt_const (c := C.matrix x u)) (contDiffAt_const (c := C.matrix x v))
    (contDiffAt_const (c := C.matrix x w))
  rw [c.twice p q h,c.twice p q h,c.bracket_action p q h,
    ← map_sub,← map_sub,F.commutator_covariant p h (C.smooth_pull p h _)
      (C.smooth_pull p h _) (C.smooth_pull p h _),c.undo p h,c.undo p h,c.undo p h] at r
  exact r.symm

include p in
theorem trace_invariant (h : x ∈ F.region) (A B : Module.End ℝ (W))
    (eq : ∀ u, B (C.matrix x u) = C.matrix x (A u)) :
    LinearMap.trace ℝ (W) B = LinearMap.trace ℝ (W) A := by
  let e' := LinearEquiv.ofBijective (C.matrix x).toLinearMap
    ⟨c.injective h,c.surjective p h⟩
  have m : B = e'.conj A := by
    apply LinearMap.ext
    intro z
    obtain ⟨u,rfl⟩ := e'.surjective z
    change B (e' u) = e' (A (e'.symm (e' u)))
    rw [e'.symm_apply_apply]
    exact eq u
  rw [m,LinearMap.trace_conj']

theorem ricci (h : x ∈ F.region) (u v : W) :
    H.ricci q (C.atPoint x) (C.matrix x u) (C.matrix x v) =
      F.ricci p x u v := by
  rw [H.ricci_trace,F.ricci_trace]
  exact c.trace_invariant p h _ _ (fun i => c.curvature p q h i u v)

end
end Radar.Overlap.Calibrated
