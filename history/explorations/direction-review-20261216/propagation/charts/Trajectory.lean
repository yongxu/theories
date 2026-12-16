import TwoCourses
import FreeFall
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The change of a freely falling trajectory. The displayed
acceleration discrepancy uses the same position and velocity. -/
namespace Radar.Overlap
noncomputable section
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  (C : Overlap F H) {g : Metric V} {x : U} {e a b l m n : V}
  (p : g.Basis3 e a b) (q : g.Basis3 l m n)
open Filter Topology
variable {p} {u : ℝ × V} (r : F.FreeFall p x u)

def imageVelocity (s : ℝ) := C.matrix (r.pos s) (r.vel s)

theorem motion (h : x ∈ F.region) :
    ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (C.atPoint ∘ r.pos)
      (H.vec (C.atPoint (r.pos s)) (C.imageVelocity r s)) s := by
  filter_upwards [r.moves,r.inside h] with s m t
  rw [imageVelocity,C.link]
  exact ((C.smooth _ t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s m

theorem acceleration (h : x ∈ F.region) :
    ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (C.imageVelocity r)
      (C.difference p q (r.pos s) (r.vel s) (r.vel s) -
        H.omega q (C.atPoint (r.pos s)) (C.imageVelocity r s) (C.imageVelocity r s)) s := by
  filter_upwards [r.moves,r.geodesic,r.inside h] with s m n t
  have d := (((C.regular t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s m).clm_apply n
  have eq : C.difference p q (r.pos s) (r.vel s) (r.vel s) -
      H.omega q (C.atPoint (r.pos s)) (C.imageVelocity r s) (C.imageVelocity r s) =
      F.D (r.vel s) C.matrix (r.pos s) (r.vel s) +
      C.matrix (r.pos s) (-F.omega p (r.pos s) (r.vel s) (r.vel s)) := by
    rw [difference,adapted,imageVelocity,map_neg]
    abel
  rw [eq]
  exact d

theorem start : C.imageVelocity r 0 = C.matrix x u := by
  rw [imageVelocity,r.initial,r.start]

variable {C} (c : C.Calibrated g)

/-- A calibrated change takes affinely parametrized to affinely
parametrized geodesics. -/
def Calibrated.mapped (h : x ∈ F.region) :
    H.FreeFall q (C.atPoint x) (C.matrix x u) where
  pos := C.atPoint ∘ r.pos
  vel := C.imageVelocity r
  start := by simp [r.start]
  initial := C.start r
  moves := C.motion r h
  geodesic := by
    filter_upwards [C.acceleration q r h,r.inside h] with s d t
    rw [c.future.no_change p q t (c.stationary t),zero_sub] at d
    exact d

end
end Radar.Overlap
