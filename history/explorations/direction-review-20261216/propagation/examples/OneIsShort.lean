import OneFamily

/-! Every event has a shared unparameterized timelike free
trajectory. Every event of the time-zero slice is calibrated.
A second distinct direction at each event cannot be supplied. -/
namespace Radar.Ruler
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b)
  {x : ℝ × V}
open Real

theorem common_vertical (h : x ∈ (expanding V).region) :
    (expanding V).comparison.SamePath p p x (1,0) := by
  let c := 1+x.1
  have pos : 0 < c := (expanding V).positive x h
  let t := fun s : ℝ => log (c+s) - log c
  let d := fun s : ℝ => (c+s)⁻¹
  have near : ∀ᶠ s in 𝓝 (0:ℝ), 0 < c+s :=
    (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds
      (show 0 < c+(0:ℝ) by simpa using pos))
  refine ⟨upright p h,(1,0),comoving p h,t,d,-1/c^2,by simp [t],
    by simpa [d] using inv_pos.mpr pos,?_,?_,?_⟩
  · filter_upwards [near] with s hs
    simpa [t,d] using ((((hasDerivAt_id' s).const_add c).log hs.ne').sub_const (log c))
  · simpa [d] using (((hasDerivAt_id' (0:ℝ)).const_add c).inv (by simpa using pos.ne'))
  · filter_upwards [near] with s hs
    change (x.1+s,x.2) = vertical x (t s)
    rw [vertical,show exp (t s) = (c+s)/c by unfold t; rw [exp_sub,exp_log hs,exp_log pos]]
    change (x.1+s,x.2) = (c*((c+s)/c)-1,x.2)
    rw [mul_div_cancel₀ _ pos.ne']
    simp only [c,Prod.mk.injEq,and_true]
    ring

theorem one_is_short :
    let A := expanding V
    A.frame.Vacuum p (-3) ∧ A.flat.frame.Vacuum p 0 ∧
    A.comparison.SameCones g ∧
    (∀ x ∈ A.region, A.comparison.SamePath p p x (1,0)) ∧
    (∀ y : V, A.comparison.factor g (0,y) = 1) ∧
    ¬ A.comparison.TwoTracks p p := by
  let A := expanding V
  have slice (y : V) : A.comparison.factor g (0,y) = 1 := by
    rw [A.comparison_factor g (show (0,y) ∈ A.region by change (-1:ℝ) < 0; norm_num)]
    simp [A,expanding]
  refine ⟨expanding_vacuum p,A.flat_vacuum p,A.cones g,fun _ => common_vertical p,slice,?_⟩
  intro h
  have i : ((0:ℝ),(0:V)) ∈ A.flat.region := by change (-1:ℝ) < 0; norm_num
  have j : ((1:ℝ),(0:V)) ∈ A.flat.region := by change (-1:ℝ) < 1; norm_num
  have k := ((A.comparison.one_clock p p i).mpr ⟨A.cones g,slice _,h⟩).tick _ j
  rw [A.comparison_factor g j] at k
  norm_num [A,expanding] at k

end
end Radar.Ruler
