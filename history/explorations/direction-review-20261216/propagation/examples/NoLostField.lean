import OrderEither
import TimeMargin
import Mathlib.Analysis.ODE.PicardLindelof

/-! An injective smooth event map cannot annihilate a smooth
nonvanishing vector field on an open neighborhood. Integrate the
field to get two events with the same image. -/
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

theorem keeps_field [CompleteSpace U] (one : Set.InjOn C.atPoint F.region)
    (i : x ∈ F.region) {Y : U → U} (d : ContDiffAt ℝ 1 Y x)
    (k : ∀ᶠ y in 𝓝 x, fderiv ℝ C.atPoint y (Y y) = 0) : Y x = 0 := by
  obtain ⟨z,r,ε,a,b⟩ := d.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have h : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt z (Y (z t)) t := by
    filter_upwards [Ioo_mem_nhds (show 0-ε < 0 by linarith)
      (show 0 < 0+ε by linarith)] with t ht using b t ht
  have e := h.self_of_nhds
  have j := e.continuousAt.eventually (F.opened.mem_nhds (show z 0 ∈ F.region by rwa [r]))
  have q : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (C.atPoint ∘ z) 0 t := by
    filter_upwards [j,h,e.continuousAt.eventually (show ∀ᶠ y in 𝓝 (z 0),
      fderiv ℝ C.atPoint y (Y y) = 0 by rwa [r])] with t u v s
    have p := ((C.smooth _ u).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ v
    rwa [s] at p
  obtain ⟨s,t,⟨l,m⟩,w⟩ := mem_nhds_iff_exists_Ioo_subset.mp q
  have p (v) (u : v ∈ Set.Ioo s t) : HasDerivAt (C.atPoint ∘ z) 0 v := w u
  have z0 : z =ᶠ[𝓝 0] fun _ => z 0 := by
    filter_upwards [Ioo_mem_nhds l m,j] with v u c
    apply one c j.self_of_nhds
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy => (p y hy).differentiableAt.differentiableWithinAt)
      (fun {y} hy => (p y hy).deriv) u ⟨l,m⟩
  have y := e.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq z0)
  rwa [r] at y

theorem SameOrder.injective (o : C.SameOrder g) (t : F.Tight g) :
    Set.InjOn C.atPoint F.region := by
  intro x i y j k
  have a := stationary g (C.inside y j)
  exact t.antisymm ((o x i y j).mpr (by rwa [k])) ((o y j x i).mpr (by rwa [k]))

end Overlap
end
end Radar
