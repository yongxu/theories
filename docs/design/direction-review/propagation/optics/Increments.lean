import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The signed flux between two events is an integral of the
density on the same ray. Only local continuity is required. -/
namespace Horizon
open Filter Topology Set MeasureTheory

theorem increments {f : ℝ → ℝ} (h : ∀ᶠ s in 𝓝 (0:ℝ), ContinuousAt f s) :
    ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun u => ∫ t in (0:ℝ)..u, f t) (f s) s := by
  obtain ⟨a,b,⟨t,u⟩,w⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  have d (x) (hx : x ∈ Ioo a b) : ContinuousAt f x := w hx
  have c := continuousOn_of_forall_continuousAt d
  filter_upwards [Ioo_mem_nhds t u] with s hs
  have incl := ordConnected_Ioo.uIcc_subset (show (0:ℝ) ∈ Ioo a b from ⟨t,u⟩) hs
  exact intervalIntegral.integral_hasDerivAt_right (c.mono incl).intervalIntegrable
    (c.stronglyMeasurableAtFilter isOpen_Ioo s hs) (d _ hs)

end Horizon
