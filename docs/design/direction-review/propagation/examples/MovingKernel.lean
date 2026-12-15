import RangeTest

/-! Extend a kernel vector by subtracting a smooth local right
inverse applied to the tested derivative. -/
namespace Radar.Overlap
noncomputable section
open Filter Topology Set LinearMap Module
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]

theorem kernel_motion {L : U → U →L[ℝ] Z} {T : Z →L[ℝ] V} {S : V →L[ℝ] U}
    {x w : U} (dx : ContDiffAt ℝ 1 L x) (eq : (T.comp (L x)).comp S = 1)
    (rank : ∀ᶠ y in 𝓝 x, finrank ℝ (L y).toLinearMap.range ≤ finrank ℝ V)
    (zero : L x w = 0) :
    ∃ Y : U → U, ContDiffAt ℝ 1 Y x ∧ Y x = w ∧ ∀ᶠ y in 𝓝 x, L y (Y y) = 0 := by
  haveI := FiniteDimensional.complete ℝ V
  let M (y : U) := T.comp (L y)
  let A (y : U) := (M y).comp S
  let Y (y : U) := w - S (Ring.inverse (A y) (M y w))
  have d : ContDiffAt ℝ 1 M x := contDiffAt_const.clm_comp dx
  have b : ContDiffAt ℝ 1 A x := d.clm_comp contDiffAt_const
  have z : A x = 1 := eq
  have u : ContDiffAt ℝ 1 Ring.inverse (A x) := by
    rw [z]
    exact contDiffAt_ringInverse ℝ (1 : (V →L[ℝ] V)ˣ)
  refine ⟨Y,contDiffAt_const.sub (contDiffAt_const.clm_apply
    ((u.comp x b).clm_apply (d.clm_apply contDiffAt_const))),?_,?_⟩
  · simp [Y,M,zero]
  have t := b.continuousAt.eventually (Units.isOpen.mem_nhds
    (show IsUnit (A x) by rw [z]; exact isUnit_one))
  filter_upwards [rank,t] with y r h
  have a (v : V) : M y (S (Ring.inverse (A y) v)) = v := by
    change (A y * Ring.inverse (A y)) v = v
    rw [Ring.mul_inverse_cancel _ h,ContinuousLinearMap.one_apply]
  have e : Function.Surjective (M y) := fun v => ⟨_,a v⟩
  change Y y ∈ (L y).toLinearMap.ker
  rw [same_kernel (T := T) r e]
  change M y (w - S (Ring.inverse (A y) (M y w))) = 0
  rw [map_sub,a,sub_self]

end
end Radar.Overlap
