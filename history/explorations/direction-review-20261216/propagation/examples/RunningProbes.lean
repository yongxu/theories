import SheetReady
import FutureUnit

/-! An ideal probe moves toward the future for its entire
connected interval. A return may reflect anywhere along that
motion. Neither its speed nor its clock is needed to define
the set of possible reflections. -/
namespace Radar.Optics.Extra
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff

variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Metric V} {h : Metric Z}
local notation "W" => ℝ × V
local notation "L" => ℝ × Z
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
local notation "OpL" => (ℝ × Z) →ₗ[ℝ] (ℝ × Z)
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace Model
variable {M : Model U V} {x : U} {u : ℝ × V} {e : ℝ}

open Radiation LocalFrame
variable [FiniteDimensional ℝ V] (p : M.Probe x u e)
  (s : M.Compatible g) (t : g.tensor u u = 1) (l : 0 < u.1)

include s t l
theorem Probe.ahead {r : ℝ} (i : r ∈ p.domain) : 0 < (p.speed r).1 := by
  have c : ContinuousOn (fun w => (p.speed w).1) p.domain :=
    fun w k => (p.moves.force w k).continuousAt.fst.continuousWithinAt
  by_contra! n
  have m : 0 ∈ Icc (p.speed r).1 (p.speed 0).1 :=
    ⟨n,by rw [p.initial];exact l.le⟩
  obtain ⟨w,j,d⟩ := p.connected.intermediate_value i p.now c m
  change (p.speed w).1 = 0 at d
  have a := p.unit s t j
  rw [g.tensor_apply,g.square,d,zero_mul] at a
  linarith [sq_nonneg ‖(p.speed w).2‖]

theorem Probe.route {r w : ℝ} (i : r ∈ p.domain) (j : w ∈ p.domain) (d : r ≤ w) :
    M.frame.Reaches g (p.path r) (p.path w) := by
  let f (y : ℝ) := r + y * (w-r)
  have a (y) (m : y ∈ Icc (0:ℝ) 1) : f y ∈ p.domain := by
    apply (isPreconnected_iff_ordConnected.mp p.connected).out i j
    exact ⟨le_add_of_nonneg_right (mul_nonneg m.1 (sub_nonneg.mpr d)),
      by unfold f; nlinarith [m.2]⟩
  let D (y) := M.frame.vec (p.path y) (p.speed y)
  have h : M.frame.Reaches g ((p.path ∘ f) 0) ((p.path ∘ f) 1) := by
    refine .segment _ (fun y => (w-r) • D (f y)) (fun y m => p.moves.inside _ (a y m)) ?_ ?_
    · intro y m
      have df : HasDerivAt f (w-r) y := by
        simpa [f] using ((hasDerivAt_id' y).mul_const (w-r)).const_add r
      exact (p.moves.moves _ (a y m)).scomp y df
    intro y m
    apply causal_scale _ (sub_nonneg.mpr d)
    unfold D
    rw [causal_iff,Function.comp_apply,M.frame.retract]
    exact timelike_future (p.unit s t (a y m)) (p.ahead s t l (a y m))
  simpa [f] using h

theorem Probe.since {r : ℝ} (i : r ∈ p.domain) (d : 0 ≤ r) :
    M.frame.Reaches g x (p.path r) := by
  simpa only [p.start] using p.route s t l p.now i d

end Model
end
end Radar.Optics.Extra
