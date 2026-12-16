import Equilibrium
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The positive branch of a stationary Gram determinant. -/
namespace Horizon.Rest
open Filter Topology
variable {f : ℝ → ℝ} {r : ℝ}

theorem locally_continuous (h : Rest f r) : ∀ᶠ s in 𝓝 (0:ℝ), ContinuousAt f s := by
  obtain ⟨_,m,_⟩ := h
  exact m.mono fun _ d => d.continuousAt

theorem root (h : Rest f r) (e : f 0 = 1) : Rest (fun s => √(f s)) (r/2) := by
  have a := h.at_zero
  have live := a.continuousAt.eventually (eventually_gt_nhds (show 0 < f 0 by rw [e];exact zero_lt_one))
  obtain ⟨d,t,z,p⟩ := h
  refine ⟨fun s => d s / (2 * √(f s)),?_,by simp [z],?_⟩
  · filter_upwards [t,live] with s u v using u.sqrt v.ne'
  · have j := p.fun_div ((a.sqrt (by simp [e])).const_mul 2) (by simp [e])
    convert j using 1
    simp [e,z]
    ring

end Horizon.Rest
