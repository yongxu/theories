import ExtraDirections
import Mathlib.Analysis.Normed.Operator.Prod

/-! The full coframe is the product of the two computed frames
in the isometric splitting. Verify actual derivatives on the product
chart before combining the two connection formulas. -/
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
  (F : LocalFrame U (ℝ × V)) (μ : ℝ)

def frame : LocalFrame (U × Plane) (ℝ × Z) where
  region := F.region ×ˢ part μ
  opened := F.opened.prod (open_part μ)
  connected := F.connected.prod (cap μ).connected
  move y := P.read.trans ((F.move y.1).prodCongr ((cap μ).move y.2))
  smooth x i := by
    have a : ContDiffAt ℝ ∞ (fun y : U × Plane => F.vec y.1) x :=
      (F.smooth _ i.1).comp x contDiffAt_fst
    have b : ContDiffAt ℝ ∞ (fun y : U × Plane => (cap μ).vec y.2) x :=
      ((cap μ).smooth _ i.2).comp x contDiffAt_snd
    let m := ContinuousLinearMap.prodMapL ℝ (W) U Plane Plane
    exact (m.contDiff.contDiffAt.comp x (a.prodMk b)).clm_comp
      (contDiffAt_const (c := P.read.toContinuousLinearMap))
  dual x i := by
    have a : ContDiffAt ℝ ∞ (fun y : U × Plane => F.back y.1) x :=
      (F.dual _ i.1).comp x contDiffAt_fst
    have b : ContDiffAt ℝ ∞ (fun y : U × Plane => (cap μ).back y.2) x :=
      ((cap μ).dual _ i.2).comp x contDiffAt_snd
    let m := ContinuousLinearMap.prodMapL ℝ U (W) Plane Plane
    exact (contDiffAt_const (c := P.read.symm.toContinuousLinearMap)).clm_comp
      (m.contDiff.contDiffAt.comp x (a.prodMk b))

theorem vec (x : U × Plane) (u : L) :
    (P.frame F μ).vec x u =
    (F.vec x.1 (P.base u),(cap μ).vec x.2 (P.side u)) := rfl

theorem back (x v : U × Plane) :
    (P.frame F μ).back x v = P.both (F.back x.1 v.1) ((cap μ).back x.2 v.2) := rfl

variable {x : U × Plane}

theorem D_pair {Y T : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    {f : U → Y} {z : Plane → T} (a : DifferentiableAt ℝ f x.1)
    (b : DifferentiableAt ℝ z x.2) (u : L) :
    (P.frame F μ).D u (fun y => (f y.1,z y.2)) x =
      (F.D (P.base u) f x.1,(cap μ).D (P.side u) z x.2) := by
  have p := a.hasFDerivAt.comp x (ContinuousLinearMap.fst ℝ U Plane).hasFDerivAt
  have q := b.hasFDerivAt.comp x (ContinuousLinearMap.snd ℝ U Plane).hasFDerivAt
  exact DFunLike.congr_fun (p.prodMk q).fderiv _

theorem D_vec (i : x ∈ (P.frame F μ).region) (u v : L) :
    (P.frame F μ).D u (P.frame F μ).vec x v =
      (F.D (P.base u) F.vec x.1 (P.base v),(cap μ).D (P.side u) (cap μ).vec x.2 (P.side v)) := by
  have a : ContDiffAt ℝ ∞ F.vec x.1 := F.smooth _ i.1
  have b : ContDiffAt ℝ ∞ (cap μ).vec x.2 := (cap μ).smooth _ i.2
  have t : ContDiffAt ℝ ∞ (P.frame F μ).vec x := (P.frame F μ).smooth _ i
  rw [← (P.frame F μ).D_fixed t,← F.D_fixed a,← (cap μ).D_fixed b]
  exact P.D_pair F μ ((a.clm_apply contDiffAt_const).differentiableAt (by simp))
    ((b.clm_apply contDiffAt_const).differentiableAt (by simp)) u

theorem bracket (i : x ∈ (P.frame F μ).region) (u v : L) :
    (P.frame F μ).bracket x u v =
      P.both (F.bracket x.1 (P.base u) (P.base v))
        ((cap μ).bracket x.2 (P.side u) (P.side v)) := by
  rw [LocalFrame.bracket,P.D_vec F μ i,P.D_vec F μ i]
  rfl

end Split
end
end Radar.Optics.Extra
