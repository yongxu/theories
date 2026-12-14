import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel

/-! A local moving frame on an open chart, with smooth coefficients
in both directions. Actual Fréchet derivatives give the derivations.
No connection, curvature, dimension or metric is entered here. -/
namespace Radar
noncomputable section
open scoped ContDiff
open Filter Topology
variable {U E Y Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

structure LocalFrame (U E : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  region : Set U
  opened : IsOpen region
  connected : IsPreconnected region
  move : U → E ≃L[ℝ] U
  smooth : ∀ x ∈ region, ContDiffAt ℝ ∞ (fun y => (move y).toContinuousLinearMap) x
  dual : ∀ x ∈ region, ContDiffAt ℝ ∞ (fun y => (move y).symm.toContinuousLinearMap) x

namespace LocalFrame
variable (F : LocalFrame U E) {x : U}

def vec (x : U) := (F.move x).toContinuousLinearMap
def back (x : U) := (F.move x).symm.toContinuousLinearMap

theorem retract (x : U) (u : E) : F.back x (F.vec x u) = u := (F.move x).symm_apply_apply u

theorem onto (x : U) (w : U) : F.vec x (F.back x w) = w := (F.move x).apply_symm_apply w

def D (u : E) (f : U → Y) (x : U) := fderiv ℝ f x (F.vec x u)

theorem smooth_D (h : x ∈ F.region) (u : E) {f : U → Y} (a : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (F.D u f) x :=
  (a.fderiv_right (m := ∞) (by simp)).clm_apply ((F.smooth _ h).clm_apply contDiffAt_const)

theorem D_apply {f : U → Y →L[ℝ] Z} {y : U → Y}
    (a : ContDiffAt ℝ ∞ f x) (b : ContDiffAt ℝ ∞ y x) (u : E) :
    F.D u (fun z => f z (y z)) x = F.D u f x (y x) + f x (F.D u y x) := by
  unfold D
  rw [fderiv_clm_apply (a.differentiableAt (by simp)) (b.differentiableAt (by simp))]
  exact add_comm _ _

theorem D_fixed {f : U → Y →L[ℝ] Z}
    (a : ContDiffAt ℝ ∞ f x) (u : E) (y : Y) :
    F.D u (fun z => f z y) x = F.D u f x y := by
  rw [F.D_apply (y := fun _ => y) a contDiffAt_const]
  simp [D]

theorem D_add {f g : U → Y} (a : ContDiffAt ℝ ∞ f x) (b : ContDiffAt ℝ ∞ g x)
    (u : E) : F.D u (fun z => f z + g z) x = F.D u f x + F.D u g x := by
  exact DFunLike.congr_fun (((a.differentiableAt (by simp)).hasFDerivAt.add
    (b.differentiableAt (by simp)).hasFDerivAt).fderiv) _

theorem D_sub {f g : U → Y} (a : ContDiffAt ℝ ∞ f x) (b : ContDiffAt ℝ ∞ g x)
    (u : E) : F.D u (fun z => f z - g z) x = F.D u f x - F.D u g x := by
  exact DFunLike.congr_fun (((a.differentiableAt (by simp)).hasFDerivAt.sub
    (b.differentiableAt (by simp)).hasFDerivAt).fderiv) _

theorem D_congr (h : x ∈ F.region) {f g : U → Y}
    (eq : ∀ y ∈ F.region, f y = g y) (u : E) : F.D u f x = F.D u g x := by
  have localEq : f =ᶠ[𝓝 x] g := by
    filter_upwards [F.opened.mem_nhds h] with y hy using eq y hy
  rw [D,D,localEq.fderiv_eq]

def bracket (x : U) (u v : E) : E :=
  F.back x (F.D u F.vec x v - F.D v F.vec x u)

theorem bracket_eq (x : U) (u v : E) :
    F.vec x (F.bracket x u v) = F.D u F.vec x v - F.D v F.vec x u := F.onto _ _

theorem bracket_skew (x : U) (u v : E) : F.bracket x u v = -F.bracket x v u := by
  rw [bracket,bracket,← map_neg,neg_sub]

theorem smooth_bracket (h : x ∈ F.region) (u v : E) :
    ContDiffAt ℝ ∞ (fun z => F.bracket z u v) x := by
  have sv : ContDiffAt ℝ ∞ F.vec x := F.smooth _ h
  exact (F.dual _ h).clm_apply (((F.smooth_D h u sv).clm_apply contDiffAt_const).sub
    ((F.smooth_D h v sv).clm_apply contDiffAt_const))

theorem commutator (h : x ∈ F.region) {f : U → Y} (a : ContDiffAt ℝ ∞ f x) (u v : E) :
    F.D u (F.D v f) x - F.D v (F.D u f) x = F.D (F.bracket x u v) f x := by
  have sf := a.fderiv_right (m := ∞) (by simp)
  have sv : ContDiffAt ℝ ∞ F.vec x := F.smooth _ h
  have m (r s : E) : F.D r (F.D s f) x =
      F.D r (fderiv ℝ f) x (F.vec x s) + fderiv ℝ f x (F.D r F.vec x s) := by
    unfold D
    exact (F.D_apply sf (sv.clm_apply (contDiffAt_const (c := s))) r).trans
      (by rw [F.D_fixed sv]; rfl)
  rw [m,m]
  simp only [D,F.bracket_eq,map_sub]
  rw [a.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top) (F.vec x u) (F.vec x v)]
  abel

end LocalFrame
end
end Radar
