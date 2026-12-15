import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.Compact

/-! Exclude a first zero of a continuous observable. The auxiliary
state need not be defined by any limiting procedure on the zero set.
Only the coefficients must still be controlled there. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem no_frontier {f : ℝ → ℝ} {B : ℝ → Y} {P : ℝ → Y →L[ℝ] Y}
    (reg : ContinuousOn f (Icc 0 1)) (d : ContinuousOn P (Icc 0 1))
    (law : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t →
      HasDerivAt B (P t (B t)) t ∧ 1 ≤ ‖B t‖ ^ 2 * f t)
    (start : 0 < f 0) : 0 < f 1 := by
  by_contra! a
  have j := reg.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := 0))
  obtain ⟨r,⟨⟨i,k⟩,u⟩,minimal⟩ := (isCompact_Icc.of_isClosed_subset j inter_subset_left).exists_isLeast
    ⟨1,right_mem_Icc.mpr zero_le_one,a⟩
  change f r ≤ 0 at u
  have l : 0 < r := i.lt_of_ne fun e => (not_lt_of_ge u) (e ▸ start)
  have pos (t) (b : t ∈ Ico 0 r) : 0 < f t := by
    by_contra! h
    exact b.2.not_ge (minimal (show t ∈ Icc (0:ℝ) 1 ∩ f ⁻¹' Iic 0 from
      ⟨⟨b.1,b.2.le.trans k⟩,h⟩))
  obtain ⟨K,b⟩ := isCompact_Icc.exists_bound_of_continuousOn d
  let upper (t : ℝ) := (‖B 0‖ * Real.exp (K*t)) ^ 2 * f t
  have safe (t) (at_t : t ∈ Ico 0 r) : 1 ≤ upper t := by
    have seg (s) (w : s ∈ Icc 0 t) : s ∈ Icc (0:ℝ) 1 :=
      ⟨w.1,w.2.trans (at_t.2.le.trans k)⟩
    have sol (s) (w : s ∈ Icc 0 t) :=
      law s (seg _ w) (pos _ ⟨w.1,w.2.trans_lt at_t.2⟩)
    have g := norm_le_gronwallBound_of_norm_deriv_right_le (f := B)
      (f' := fun s => P s (B s)) (a := 0) (b := t) (K := K) (ε := 0)
      (fun s w => (sol s w).1.continuousAt.continuousWithinAt)
      (fun s w => (sol s (Ico_subset_Icc_self w)).1.hasDerivWithinAt) le_rfl
      (fun s w => by
        rw [add_zero]
        exact ((P s).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (b _ (seg _ (Ico_subset_Icc_self w))) (norm_nonneg _)))
      t (right_mem_Icc.mpr at_t.1)
    rw [gronwallBound_ε0,sub_zero] at g
    exact (sol t (right_mem_Icc.mpr at_t.1)).2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) g 2) (pos _ at_t).le)
  have closed : closure (Ico 0 r) = Icc 0 r := closure_Ico l.ne
  have e : ContinuousOn upper (closure (Ico 0 r)) := by
    rw [closed]
    have z : Continuous (fun t => (‖B 0‖ * Real.exp (K*t)) ^ 2) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).pow 2
    exact z.continuousOn.mul (reg.mono (Icc_subset_Icc_right k))
  have h := le_on_closure (f := fun _ => 1) safe continuousOn_const e
    (show r ∈ closure (Ico 0 r) from closed.symm ▸ right_mem_Icc.mpr i)
  exact not_le_of_gt zero_lt_one (h.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) u))

end
end Radar.Radiation
