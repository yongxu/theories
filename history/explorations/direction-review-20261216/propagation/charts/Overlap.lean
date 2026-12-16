import Signals
import VectorFields

/-! A smooth map of patches. No inverse is assumed. The matrix
in the two moving frames is calculated from the derivative. -/
namespace Radar
noncomputable section
open scoped ContDiff
variable {U Z E Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Overlap (F : LocalFrame U E) (H : LocalFrame Z E) where
  atPoint : U → Z
  inside : ∀ x ∈ F.region, atPoint x ∈ H.region
  smooth : ∀ x ∈ F.region, ContDiffAt ℝ ∞ atPoint x

namespace Overlap
variable {F : LocalFrame U E} {H : LocalFrame Z E} (C : Overlap F H) {x : U}

def matrix (x : U) : E →L[ℝ] E :=
  (H.back (C.atPoint x)).comp ((fderiv ℝ C.atPoint x).comp (F.vec x))

theorem link (x : U) (u : E) :
    H.vec (C.atPoint x) (C.matrix x u) = F.D u C.atPoint x := H.onto _ _

theorem regular (h : x ∈ F.region) : ContDiffAt ℝ ∞ C.matrix x := by
  have a := C.smooth x h
  exact ((H.dual _ (C.inside x h)).comp x a).clm_comp
    ((a.fderiv_right (m := ∞) (by simp)).clm_comp (F.smooth _ h))

theorem chain (h : x ∈ F.region) {f : Z → Y} (s : ContDiffAt ℝ ∞ f (C.atPoint x))
    (u : E) :
    F.D u (fun y => f (C.atPoint y)) x = H.D (C.matrix x u) f (C.atPoint x) := by
  rw [LocalFrame.D,LocalFrame.D,C.link]
  exact DFunLike.congr_fun (((s.differentiableAt (by simp)).hasFDerivAt.comp x
    ((C.smooth _ h).differentiableAt (by simp)).hasFDerivAt).fderiv) (F.vec x u)

theorem link_deriv (h : x ∈ F.region) (u v : E) :
    F.D u (F.D v C.atPoint) x =
      H.D (C.matrix x u) H.vec (C.atPoint x) (C.matrix x v) +
      H.vec (C.atPoint x) (F.D u C.matrix x v) := by
  have s : ContDiffAt ℝ ∞ H.vec (C.atPoint x) := H.smooth _ (C.inside _ h)
  have r := C.regular h
  have eq : F.D v C.atPoint = fun y => H.vec (C.atPoint y) (C.matrix y v) :=
    funext (fun y => (C.link y v).symm)
  rw [eq,F.D_apply (s.fun_comp x (C.smooth x h)) (r.clm_apply contDiffAt_const),
    C.chain h s,F.D_fixed r]

theorem bracket (h : x ∈ F.region) (u v : E) :
    C.matrix x (F.bracket x u v) =
      H.bracket (C.atPoint x) (C.matrix x u) (C.matrix x v) +
      F.D u C.matrix x v - F.D v C.matrix x u := by
  apply (H.move (C.atPoint x)).injective
  change H.vec (C.atPoint x) _ = H.vec (C.atPoint x) _
  rw [C.link,← F.commutator h (C.smooth x h),C.link_deriv h,C.link_deriv h,
    map_sub,map_add,H.bracket_eq]
  abel

end Overlap
end
end Radar
