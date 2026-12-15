import ChargedLaunch
import Mathlib.Analysis.Calculus.LHopital

/-! Read a second-order separation along a chart, using
only differentiability of the velocity at the launch. The
curves need no analytic expansion. -/
namespace Radar.Optics.Extra
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

private theorem real_gap {f d : ℝ → ℝ} {v : ℝ} (a : f 0 = 0) (b : d 0 = 0)
    (j : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (d t) t) (m : HasDerivAt d v 0) :
    Tendsto (fun t => f t / t^2) (𝓝[>] 0) (𝓝 (v/2)) := by
  have ff := j.self_of_nhds.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [a] at ff
  have g (t : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
    simpa using ((hasDerivAt_id' t).pow 2)
  have gg := (g 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at gg
  refine HasDerivAt.lhopital_zero_nhdsGT (j.filter_mono nhdsWithin_le_nhds)
    (Eventually.of_forall g) ?_ ff gg ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (mul_pos two_pos (show 0 < t from ht)).ne'
  have r := m.tendsto_slope_zero_right.div_const 2
  simp only [b,zero_add,sub_zero,smul_eq_mul] at r
  refine r.congr fun t => ?_
  ring

theorem gap [FiniteDimensional ℝ U] {f d : ℝ → U} {v : U} (a : f 0 = 0) (b : d 0 = 0)
    (j : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (d t) t) (m : HasDerivAt d v 0) :
    Tendsto (fun t => (t^2)⁻¹ • f t) (𝓝[>] 0) (𝓝 ((1/2:ℝ) • v)) := by
  let w := Module.finBasis ℝ U
  have h (l : U →L[ℝ] ℝ) :
      Tendsto (fun t => l ((t^2)⁻¹ • f t)) (𝓝[>] (0:ℝ)) (𝓝 (l ((1/2:ℝ) • v))) := by
    have z : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (l ∘ f) ((l ∘ d) t) t :=
      j.mono fun t e => l.hasFDerivAt.comp_hasDerivAt t e
    have r := real_gap (by simp [a]) (by simp [b]) z (l.hasFDerivAt.comp_hasDerivAt _ m)
    simpa only [Function.comp_apply,map_smul,smul_eq_mul,div_eq_inv_mul,mul_one] using r
  have z : Tendsto (fun t => ∑ i, w.repr ((t^2)⁻¹ • f t) i • w i) (𝓝[>] (0:ℝ))
      (𝓝 (∑ i, w.repr ((1/2:ℝ) • v) i • w i)) :=
    tendsto_finsetSum _ fun i _ =>
      (h (w.coord i).toContinuousLinearMap).smul tendsto_const_nhds
  simpa only [w.sum_repr] using z

end
end Radar.Optics.Extra
