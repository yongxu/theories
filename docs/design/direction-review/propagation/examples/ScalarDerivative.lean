import Hessian

/-! A pointwise scalar derivative must be constant on this
connected patch. Commutation of mixed derivatives makes a second
direction essential. -/
namespace Radar.Ruler
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (A : Ruler (ℝ × V)) {g : Metric V} {e a b : V} (p : g.Basis3 e a b)
  {x : ℝ × V}
variable {A} {B : (ℝ × V) → ℝ × V} (d : A.Gradient g B)
include d

include p in
theorem Gradient.trace_smooth (h : x ∈ A.region) :
    ContDiffAt ℝ ∞ (traceClock g B) x := by
  have t := (d.1 _ h).fderiv_right (m := ∞) (by simp)
  have s := p.linear_smooth (g.tensor (1,0))
    (t.clm_apply (contDiffAt_const (c := ((1,0):W))))
  simpa only [traceClock,g.tensor_symm (1,0)] using s

variable (r : ∀ y ∈ A.region, ∀ u, fderiv ℝ B y u = traceClock g B y • u)

include r p in
theorem Gradient.trace_direction (h : x ∈ A.region) (u v : W) :
    fderiv ℝ (fderiv ℝ B) x u v = fderiv ℝ (traceClock g B) x u • v := by
  have t := (d.1 _ h).fderiv_right (m := ∞) (by simp)
  have a := A.flat.frame.D_congr h (f := fun y => fderiv ℝ B y v)
    (g := fun y => traceClock g B y • v) (fun y hy => r y hy v) u
  have m := ((d.trace_smooth p h).differentiableAt (by simp)).hasFDerivAt.smul_const v
  rw [A.flat.frame.D_fixed t,LocalFrame.D,LocalFrame.D,A.flat.vec h,m.fderiv] at a
  simpa only [flat,one_smul,ContinuousLinearMap.smulRight_apply] using a

include r p in
theorem Gradient.uniform :
    ∃ c : ℝ, ∀ y ∈ A.region, ∀ v, fderiv ℝ B y v = c • v := by
  have z (y) (hy : y ∈ A.region) : fderiv ℝ (traceClock g B) y = 0 := by
    let L := fderiv ℝ (traceClock g B) y
    have eq (u v : W) : L u • v = L v • u := by
      rw [show L = fderiv ℝ (traceClock g B) y from rfl,
        ← d.trace_direction p r hy,← d.trace_direction p r hy]
      exact (d.1 _ hy).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top) u v
    have f : L (1,0) = 0 := by
      have j := congrArg (fun w => g.dot e w.2) (eq (1,0) (0,e))
      simpa [p.ee] using j
    apply ContinuousLinearMap.ext
    intro v
    have j := congrArg Prod.fst (eq v (1,0))
    simpa [f] using j
  obtain ⟨c,u⟩ := A.opened.exists_is_const_of_fderiv_eq_zero A.connected
    (fun y hy => ((d.trace_smooth p hy).differentiableAt (by simp)).differentiableWithinAt)
    (fun {y} hy => z y hy)
  exact ⟨c,fun y hy v => by rw [r y hy,u y hy]⟩

end
end Radar.Ruler
