import ShellSpread

/-! A frozen width is still inconsistent. Twice differentiating in
the time direction determines the isotropic part and then kills it. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable {A H : Ruler (ℝ × V)} {N : (ℝ × V) → ℝ × V} {p : g.Basis3 e a b} {j : ℝ}

namespace Shell
open Maxwell.Cone
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable [FiniteDimensional ℝ V] {F : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)} {u v : ℝ × V}

variable (t : Balance A p F j) (d : A.Gradient g N) (w : Site A g F x)
include t d w

theorem along_clock (v : W) :
    HasDerivAt (fun s : ℝ => g.tensor (N (x+s • O)) v)
      (coeff A g F j x * g.tensor (ray x) v + offset A g F N j x * g.tensor O v) 0 := by
  have i := inner_rate g (at_line ((d.1 x w.mem).differentiableAt (by simp)) O)
    (hasDerivAt_const 0 v)
  rw [hessian t d w O,(lit_iff.mp w.light.here).2.1,mul_one] at i
  simpa only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    map_zero,add_zero] using i

theorem first (n : coeff A g F j x ≠ 0) :
    offset A g F N j x = ‖x.2‖⁻¹ * g.tensor (N x) O := by
  have b := along_clock t d w (ray x)
  have i := (rate_line d w O).const_mul (‖x.2‖⁻¹)
  have a := b.unique (i.congr_of_eventuallyEq (by
    filter_upwards [persistent d w p j n] with s h
    simpa only [ray,Prod.snd_add,Prod.smul_snd,smul_zero,add_zero] using width t d h.1 h.2))
  have m := (lit_iff.mp w.light.here).2
  simpa only [m.2.1,g.tensor_symm O (ray x),m.1,mul_zero,mul_one,zero_add] using a

theorem trace_zero (n : coeff A g F j x ≠ 0) : offset A g F N j x = 0 := by
  obtain ⟨c,z,r⟩ := all_rates d w p j O
  have m := transverse t d w r (by intro i; exact n (by simp [coeff,intensity,i]))
  have i := (along_clock t d w O).const_mul (‖x.2‖⁻¹)
  have a := HasDerivAt.unique r.rest (i.congr_of_eventuallyEq (by
    filter_upwards [persistent d w p j n] with s h
    simpa only [Prod.snd_add,Prod.smul_snd,smul_zero,add_zero] using first t d h.1 h.2))
  rw [m,(lit_iff.mp w.light.here).2.1,show g.tensor O O = 1 by simp [Metric.tensor_apply]] at a
  apply mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr w.off))
  linear_combination -a

theorem impossible (n : coeff A g F j x ≠ 0) : False := by
  obtain ⟨c,z,r⟩ := all_rates d w p j O
  have m := transverse t d w r (by intro i; exact n (by simp [coeff,intensity,i]))
  have i := HasDerivAt.congr_of_eventuallyEq r.rest (f₁ := fun _ => (0:ℝ)) (by
    filter_upwards [persistent d w p j n] with s h using (trace_zero t d h.1 h.2).symm)
  have u := i.unique (hasDerivAt_const 0 0)
  exact mul_ne_zero n (inv_ne_zero (norm_ne_zero_iff.mpr w.off)) (m.symm.trans u)

omit d in
theorem no_radial (nz : j ≠ 0) : F x = 0 := by
  by_contra v
  have q : 0 < intensity g F x := neg_pos.mpr ((lit_iff.mp w.light.here).2.negative v)
  exact impossible t (A.gradient p) w
    (mul_ne_zero (mul_ne_zero nz (pow_ne_zero _ (A.positive x w.mem).ne')) q.ne')

end Shell
end
end Radar.Radiation
