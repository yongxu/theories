import OpenWindows
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! If the derivative hits the timelike interior, reflection alone
makes it injective. Equal finite dimension then gives local openness. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U}

namespace Overlap
open LocalFrame
variable {C : Overlap F H}

def AcceptsTime (C : Overlap F H) (x : U) :=
  ∃ w, ‖(C.pushed x w).2‖ < (C.pushed x w).1

/-- Either sign suffices to start the argument. The endpoint
order later forces the positive clock to go to the future. -/
theorem time_of_scale (C : Overlap F H) (r : 0 < C.factor g x) :
    C.AcceptsTime x := by
  let w : W := C.matrix x (1,0)
  have p : 0 < g.tensor w w := r
  rw [Metric.tensor_apply,g.square] at p
  rcases le_total 0 w.1 with h|h
  · refine ⟨F.vec x (1,0),?_⟩
    change ‖w.2‖ < w.1
    nlinarith [norm_nonneg w.2]
  refine ⟨-F.vec x (1,0),?_⟩
  rw [map_neg,Prod.snd_neg,Prod.fst_neg,norm_neg]
  change ‖w.2‖ < -w.1
  nlinarith [norm_nonneg w.2]

namespace SameOrder
variable (o : C.SameOrder g) (d : F.Tight g) (i : x ∈ F.region)
  (time : C.AcceptsTime x)
include o d i time

theorem uncrushed : Function.Injective (fderiv ℝ C.atPoint x) := by
  have a (u) (p : fderiv ℝ C.atPoint x u = 0) : Future (F.back x u) := by
    apply (F.causal_iff g x u).mp
    apply o.reflects d i time
    rw [p,H.causal_iff,map_zero]
    simp [Future]
  intro u v e
  have h : fderiv ℝ C.atPoint x (u-v) = 0 := by rw [map_sub,e,sub_self]
  have j := a (-(u-v)) (by rw [map_neg,h,neg_zero])
  rw [map_neg] at j
  have t := Relay.pointed (a _ h) j
  exact sub_eq_zero.mp ((F.onto x (u-v)).symm.trans (by rw [t,map_zero]))

theorem opens [FiniteDimensional ℝ V] :
    map C.atPoint (𝓝 x) = 𝓝 (C.atPoint x) := by
  let e := (F.move x).symm.trans (H.move (C.atPoint x))
  haveI := (F.move x).toLinearEquiv.finiteDimensional
  haveI := (H.move (C.atPoint x)).toLinearEquiv.finiteDimensional
  haveI := FiniteDimensional.complete ℝ U
  haveI := FiniteDimensional.complete ℝ Z
  apply ((C.smooth _ i).hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
  rw [LinearMap.range_eq_top]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    e.toLinearEquiv.finrank_eq).mp (o.uncrushed d i time)

theorem through_clock [FiniteDimensional ℝ V] (v : U) :
    F.causal g x v ↔ H.causal g (C.atPoint x) (fderiv ℝ C.atPoint x v) :=
  ⟨o.image_pushes d i (o.opens d i time) v,o.reflects d i time⟩

end SameOrder
end Overlap
end
end Radar
