import ResponseModel
import SplitFrame
import CapConnection

/-! Lift an arbitrary actual base geometry, without assuming
it is flat or homogeneous. Check the proposed connection against
the moving frame and compute the full curvature and its trace. -/
namespace Radar.Optics.Extra
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff

variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Metric V} {h : Metric Z}
local notation "W" => ℝ × V
local notation "L" => ℝ × Z
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
local notation "OpL" => (ℝ × Z) →ₗ[ℝ] (ℝ × Z)

namespace Split
variable (P : Split g h)
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
variable (M : Model U V) (μ B : ℝ) {x : U × Plane}

def extend : Model (U × Plane) Z where
  frame := P.frame M.frame μ
  Ω := fun x v w => P.both (M.Ω x.1 (P.base v) (P.base w)) (turn μ x.2 (P.side v) (P.side w))
  tide := fun x v w => P.block (M.tide x.1 (P.base v) (P.base w))
    (swing μ (P.side v) (P.side w))
  Y := fun x => P.addRic (M.Y x.1) μ
  field := fun x => P.addFlux (M.field x.1) B

theorem both_add (u v : W) (s t : Plane) :
    P.both u s + P.both v t = P.both (u+v) (s+t) :=
  (map_add P.read.symm (u,s) (v,t)).symm

theorem both_sub (u v : W) (s t : Plane) :
    P.both u s - P.both v t = P.both (u-v) (s-t) :=
  (map_sub P.read.symm (u,s) (v,t)).symm

theorem both_diff {f : U → (ℝ × V)} {z : Plane → Plane}
    (a : DifferentiableAt ℝ f x.1) (b : DifferentiableAt ℝ z x.2) :
    DifferentiableAt ℝ (fun y : U × Plane => P.both (f y.1) (z y.2)) x :=
  P.read.symm.toContinuousLinearMap.differentiableAt.comp x
    ((a.comp x differentiableAt_fst).prodMk (b.comp x differentiableAt_snd))

theorem D_both {f : U → (ℝ × V)} {z : Plane → Plane}
    (a : DifferentiableAt ℝ f x.1) (b : DifferentiableAt ℝ z x.2) (u : L) :
    (P.frame M.frame μ).D u (fun y => P.both (f y.1) (z y.2)) x =
    P.both (M.frame.D (P.base u) f x.1) ((cap μ).D (P.side u) z x.2) := by
  have p := a.hasFDerivAt.comp x (ContinuousLinearMap.fst ℝ U Plane).hasFDerivAt
  have q := b.hasFDerivAt.comp x (ContinuousLinearMap.snd ℝ U Plane).hasFDerivAt
  have t := P.read.symm.toContinuousLinearMap.hasFDerivAt.comp x (p.prodMk q)
  exact DFunLike.congr_fun t.fderiv _

theorem extended_levi (i : x ∈ (P.frame M.frame μ).region) (l : M.Geometry g x.1) :
    Levi (P.frame M.frame μ) h x ((P.extend M μ B).Ω x) := by
  constructor
  · intro u v
    simp only [extend,P.both_sub,P.bracket _ _ i,l.levi.torsion,frame_bracket μ i.2]
  intro u v w
  simp only [extend,P.units,P.base_both,P.side_both]
  linarith only [l.levi.metric (P.base u) (P.base v) (P.base w),
    parallel μ x.2 (P.side u) (P.side v) (P.side w)]

theorem extended_bend (i : x ∈ (P.frame M.frame μ).region) (l : M.Geometry g x.1)
    (u v w : L) :
    (P.extend M μ B).bend x u v w = (P.extend M μ B).tide x v w u := by
  have D (j k n : L) : (P.frame M.frame μ).D j (fun y => (P.extend M μ B).Ω y k n) x =
      P.both (M.frame.D (P.base j) (fun y => M.Ω y (P.base k) (P.base n)) x.1)
        ((cap μ).D (P.side j) (fun y => turn μ y (P.side k) (P.side n)) x.2) :=
    P.D_both M μ (l.regular _ _) ((turn_smooth μ _ _).contDiffAt.differentiableAt (by simp)) _
  rw [Model.bend]
  change (P.frame M.frame μ).D u _ _ - (P.frame M.frame μ).D v _ _ + _ - _ - _ = _
  rw [D,D]
  simp only [extend,P.bracket _ _ i,P.base_both,P.side_both,P.both_sub,P.both_add,P.block_apply]
  exact congrArg₂ P.both (l.curvature _ _ _) (cap_bend μ i.2 _ _ _)

theorem geometry [FiniteDimensional ℝ V] (i : x ∈ (P.frame M.frame μ).region)
    (l : M.Geometry g x.1) : (P.extend M μ B).Geometry h x := by
  refine ⟨P.extended_levi M μ B i l,fun v w => ?_,P.extended_bend M μ B i l,fun v w => ?_⟩
  · exact P.both_diff (l.regular _ _) ((turn_smooth μ _ _).contDiffAt.differentiableAt (by simp))
  simp only [extend,P.ric_value,P.trace_block,l.ricci,cap_ric]
  ring

end Split
end
end Radar.Optics.Extra
