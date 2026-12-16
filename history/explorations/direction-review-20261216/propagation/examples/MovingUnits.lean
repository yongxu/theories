import Ruler
import CurvatureChange
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Rescale a moving frame. The rate is the reciprocal of the
factor multiplying lengths. No fixed coordinate axes are needed. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U} {e a b l m n : V} (p : g.Basis3 e a b) (q : g.Basis3 l m n)

structure LocalFrame.Units (F : LocalFrame U (ℝ × V)) where
  ruler : Ruler U
  matches_region : ruler.region = F.region

namespace LocalFrame.Units
variable (A : Units F)

def rate := A.ruler.scale

theorem pos (x : U) : 0 < A.rate x := A.ruler.live x

theorem smooth (i : x ∈ F.region) : ContDiffAt ℝ ∞ A.rate x :=
  A.ruler.regular (show x ∈ A.ruler.region from A.matches_region.symm ▸ i)

def frame : LocalFrame U (ℝ × V) where
  region := F.region
  opened := F.opened
  connected := F.connected
  move x := (F.move x).trans (A.ruler.dilation x)
  smooth x i := (A.ruler.frame.smooth _ (show x ∈ A.ruler.region from A.matches_region.symm ▸ i)).clm_comp (F.smooth x i)
  dual x i := (F.dual x i).clm_comp (A.ruler.frame.dual _ (show x ∈ A.ruler.region from A.matches_region.symm ▸ i))

theorem vec (x : U) (u : W) : A.frame.vec x u = A.rate x • F.vec x u := rfl

theorem back (x u : U) : A.frame.back x u = (A.rate x)⁻¹ • F.back x u :=
  map_smul (F.back x) _ _

theorem D_scale {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x : U) (v : W)
    (f : U → Y) : A.frame.D v f x = A.rate x • F.D v f x :=
  map_smul (fderiv ℝ f x) _ _

theorem future (g : Metric V) (x v : U) : A.frame.causal g x v ↔ F.causal g x v := by
  have j := inv_pos.mpr (A.pos x)
  rw [causal_iff,causal_iff,A.back]
  simp only [Future,Prod.smul_fst,Prod.smul_snd,norm_smul_of_nonneg j.le,smul_eq_mul,
    mul_le_mul_iff_right₀ j]

def normal (C : Overlap F H) : Overlap A.frame H where
  atPoint := C.atPoint
  inside := C.inside
  smooth := C.smooth

theorem matrix (C : Overlap F H) (x : U) (u : W) :
    (A.normal C).matrix x u = A.rate x • C.matrix x u := by
  change H.back (C.atPoint x) (A.frame.D u C.atPoint x) = _
  rw [A.D_scale,map_smul]
  rfl

end LocalFrame.Units
end
end Radar
