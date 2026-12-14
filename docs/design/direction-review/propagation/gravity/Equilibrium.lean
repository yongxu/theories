import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A stationary quantity, with a local first derivative differentiable
at the event. No continuity assumption on second derivatives. Take
the observed differences from actual values in the past. -/
namespace Horizon
noncomputable section
open Filter Topology
variable {f g : ℝ → ℝ} {r t : ℝ}

def Rest (f : ℝ → ℝ) (r : ℝ) :=
  ∃ d : ℝ → ℝ, (∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt f (d s) s) ∧ d 0 = 0 ∧ HasDerivAt d r 0

theorem Rest.at_zero (h : Rest f r) : HasDerivAt f 0 0 := by
  obtain ⟨d,h,z,_⟩ := h
  simpa only [z] using h.self_of_nhds

theorem Rest.mul (h : Rest f r) (j : Rest g t) : Rest (fun s => f s * g s) (r*g 0+f 0*t) := by
  have a := h.at_zero
  have b := j.at_zero
  obtain ⟨d,h,z,p⟩ := h
  obtain ⟨e,j,w,q⟩ := j
  refine ⟨fun s => d s*g s + f s*e s,?_,by simp [z,w],?_⟩
  · filter_upwards [h,j] with s u v using u.mul v
  · simpa only [z,w,zero_mul,add_zero,zero_add] using (p.mul b).add (a.mul q)

theorem Rest.sub (h : Rest f r) (j : Rest g t) : Rest (fun s => f s - g s) (r-t) := by
  obtain ⟨d,h,z,p⟩ := h
  obtain ⟨e,j,w,q⟩ := j
  refine ⟨fun s => d s-e s,?_,by simp [z,w],p.sub q⟩
  filter_upwards [h,j] with s u v using u.sub v

theorem Rest.const_mul (h : Rest f r) (c : ℝ) : Rest (fun s => c*f s) (c*r) := by
  obtain ⟨d,h,z,p⟩ := h
  refine ⟨fun s => c*d s,?_,by simp [z],p.const_mul c⟩
  filter_upwards [h] with s u using u.const_mul c

theorem Rest.limit (h : Rest f r) :
    Tendsto (fun s => (f s-f 0) / s^2) (𝓝[<] (0:ℝ)) (𝓝 (r/2)) := by
  have cont := h.at_zero.continuousAt
  obtain ⟨d,h,z,p⟩ := h
  have hd : ∀ᶠ s in 𝓝[<] (0:ℝ), HasDerivAt (fun x => f x - f 0) (d s) s := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with s b using b.sub_const _
  have hg (s : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*s) s := by
    simpa [sq,two_mul] using (hasDerivAt_id' s).mul (hasDerivAt_id' s)
  have lt : ∀ᶠ s in 𝓝[<] (0:ℝ), s < 0 := self_mem_nhdsWithin
  apply HasDerivAt.lhopital_zero_nhdsLT hd (Eventually.of_forall hg)
    (lt.mono fun s hs => mul_ne_zero two_ne_zero hs.ne)
  · simpa using (cont.tendsto.sub_const (f 0)).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (0:ℝ)))
  · simpa using ((hg 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (0:ℝ))))
  · have slope := p.tendsto_slope_zero_left.div_const 2
    simp only [zero_add,z,sub_zero,smul_eq_mul] at slope
    apply slope.congr'
    filter_upwards with s
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

/-- A continuous source multiplied by affine distance.
At the equilibrium point its derivative is not required. -/
theorem flux {q j : ℝ → ℝ} (c : ContinuousAt j 0)
    (dq : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt q (s*j s) s) : Rest q (j 0) := by
  refine ⟨fun s => s*j s,dq,by simp,?_⟩
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply (c.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have ne : s ≠ 0 := hs
  simp [smul_eq_mul,ne]

end
end Horizon
