import OuterClock
import TravelTime

/-! A curve is tested only by reachability of its points from the
initial event. It need not be a causal curve or any part of a signal path. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

def Readable (F : LocalFrame U (W)) (g : Metric V) (x v : U) :=
  ∃ c : ℝ → U, c 0 = x ∧ HasDerivAt c v 0 ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), F.Reaches g x (c t)

theorem from_windows {c : ℝ → U} (i : x ∈ F.region)
    (j : c 0 = x) (h : HasDerivAt c v 0) (u : ∀ᶠ t in 𝓝[>] (0:ℝ), F.Reaches g x (c t))
    (stay : ∀ N ∈ 𝓝 x, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z,
      F.Reaches g x z → F.Reaches g z (c t) → z ∈ N) : F.causal g x v := by
  by_contra n
  obtain ⟨P,a,b⟩ := separate_velocity i n
  have t : ∀ᶠ w in 𝓝[>] (0:ℝ), 0 ≤ w⁻¹ • ((P ∘ c) (0 + w) - (P ∘ c) 0) := by
    filter_upwards [stay _ b,u,self_mem_nhdsWithin] with w k l pos
    have q : P x ≤ P (c w) := by
      apply order_scalar l (fun y _ => P.differentiableAt)
      intro z d e y q
      rw [P.hasFDerivAt.fderiv]
      exact k z d e _ q
    rw [smul_eq_mul,zero_add,Function.comp_apply,Function.comp_apply,j]
    exact mul_nonneg (inv_pos.mpr pos).le (sub_nonneg.mpr q)
  exact a.not_ge (ge_of_tendsto (P.hasFDerivAt.comp_hasDerivAt 0 h).tendsto_slope_zero_right t)

theorem Tight.causal_of_readable (short : F.Tight g) (i : x ∈ F.region)
    (r : F.Readable g x v) : F.causal g x v := by
  obtain ⟨c,j,h,u⟩ := r
  have s : Tendsto c (𝓝[>] 0) (𝓝 x) := j ▸
    (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact from_windows i j h u fun _ b => s.eventually (short x i _ b)

end
end Radar.LocalFrame
