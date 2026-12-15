import Increments
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! A positive change of clock speed gives a local parameter with
a differentiable inverse. Only the germ is used. -/
namespace Radar
open Filter Topology

theorem retime {w b : ℝ → ℝ} (p : 0 < w 0)
    (dw : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt w (b s) s) :
    ∃ t r : ℝ → ℝ, t 0 = 0 ∧ r 0 = 0 ∧
      (∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt t (w s) s) ∧
      (∀ᶠ s in 𝓝 (0:ℝ), r (t s) = s) ∧
      (∀ᶠ u in 𝓝 (0:ℝ), HasDerivAt r (w (r u))⁻¹ u) := by
  let t := fun z => ∫ s in (0:ℝ)..z, w s
  have t0 : t 0 = 0 := by simp [t]
  have cont := dw.mono fun _ h => h.continuousAt
  have dt : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt t (w s) s := Horizon.increments cont
  have ht := hasStrictDerivAt_of_hasDerivAt_of_continuousAt dt cont.self_of_nhds
  let r := ht.localInverse t _ 0 p.ne'
  have left : ∀ᶠ s in 𝓝 (0:ℝ), r (t s) = s := ht.eventually_left_inverse p.ne'
  have r0 := left.self_of_nhds
  rw [t0] at r0
  refine ⟨t,r,t0,r0,dt,left,?_⟩
  have e : 𝓝 (0:ℝ) = map t (𝓝 0) := by rw [ht.map_nhds_eq p.ne',t0]
  rw [e,eventually_map]
  filter_upwards [eventually_eventually_nhds.mpr dt,cont,
    cont.self_of_nhds.eventually (eventually_gt_nhds p),eventually_eventually_nhds.mpr left]
    with s h c j a
  rw [a.self_of_nhds]
  have m := hasStrictDerivAt_of_hasDerivAt_of_continuousAt h c
  exact (m.to_local_left_inverse j.ne' a).hasDerivAt

end Radar
