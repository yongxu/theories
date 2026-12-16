import Margin
import Tangent

/-! A linear reading increases along every local causal segment yet
decreases in the proposed velocity outside the cone. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

theorem separate_velocity (i : x ∈ F.region) (h : ¬ F.causal g x v) :
    ∃ L : U →L[ℝ] ℝ, L v < 0 ∧ (∀ᶠ y in 𝓝 x, ∀ u, F.causal g y u → 0 ≤ L u) := by
  let w := F.back x v
  have r : w.1 < ‖w.2‖ := not_le.mp (mt (F.causal_iff g _ _).mpr h)
  obtain ⟨f,p⟩ := supporting w.2
  have a : ContinuousAt (fun t : ℝ => (1+t)*w.1) 0 := by fun_prop
  have b : (1+(0:ℝ))*w.1 < ‖w.2‖ := by simpa using r
  have e : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ (1+t)*w.1 < ‖w.2‖ := by
    filter_upwards [self_mem_nhdsWithin, (a.eventually (gt_mem_nhds b)).filter_mono
      nhdsWithin_le_nhds] with t i j using ⟨i,j⟩
  obtain ⟨s,d,l⟩ := e.exists
  let P := ((1+s) • ContinuousLinearMap.fst ℝ ℝ V - f.comp (ContinuousLinearMap.snd ℝ ℝ V))
  let L := P.comp (F.back x)
  have e (z : W) : P z = (1+s) * z.1 - f z.2 := rfl
  refine ⟨L,?_,strong_form i d ?_⟩
  · change P w < 0
    rw [e,p.2]
    exact sub_neg.mpr l
  intro z u
  unfold L
  rw [simple_norm u,ContinuousLinearMap.comp_apply,F.retract,e]
  linarith [(p.1 z.2).trans u]

end
end Radar.LocalFrame
