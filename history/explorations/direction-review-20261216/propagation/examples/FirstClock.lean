import ClockImage
import MovingKernel

/-! A smooth injective map of equal finite dimensions has a point
where the derivative is onto. Maximal rank and local integral
curves give the result without a prescribed inverse. -/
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

variable [FiniteDimensional ℝ V]
open Module

theorem first_full (i : x ∈ F.region) (inj : Set.InjOn C.atPoint F.region) :
    ∃ y ∈ F.region, Function.Surjective (fderiv ℝ C.atPoint y) := by
  haveI := (F.move x).toLinearEquiv.finiteDimensional
  haveI := (H.move (C.atPoint x)).toLinearEquiv.finiteDimensional
  haveI := FiniteDimensional.complete ℝ U
  let L := fderiv ℝ C.atPoint
  obtain ⟨y,j,m⟩ := largest (f := L) (show F.region.Nonempty from ⟨x,i⟩)
  obtain ⟨T,S,h⟩ := tests (L y)
  have t : ContDiffAt ℝ 1 L y :=
    ((C.smooth _ j).fderiv_right (m := ∞) (by simp)).of_le (by simp)
  have b : ∀ᶠ z in 𝓝 y, finrank ℝ (L z).toLinearMap.range ≤
      finrank ℝ (L y).toLinearMap.range := by
    filter_upwards [F.opened.mem_nhds j] with z u using m z u
  let e := (F.move x).symm.trans (H.move (C.atPoint x))
  refine ⟨y,j,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (L y).toLinearMap) e.toLinearEquiv.finrank_eq).mp ?_⟩
  intro u v q
  have a : L y (u-v) = 0 := by
    change L y u = L y v at q
    rw [map_sub,q,sub_self]
  obtain ⟨Y,d,r,k⟩ := kernel_motion t h b a
  exact sub_eq_zero.mp (r.symm.trans (keeps_field inj j d k))

theorem SameOrder.first_clock (o : C.SameOrder g) (short : F.Tight g)
    (i : x ∈ F.region) : ∃ y ∈ F.region, C.AcceptsTime y := by
  obtain ⟨y,j,h⟩ := first_full i (o.injective short)
  obtain ⟨v,b⟩ := h (H.vec (C.atPoint y) (1,0))
  refine ⟨y,j,v,?_⟩
  simp [pushed,b,H.retract]

end Overlap
end
end Radar
