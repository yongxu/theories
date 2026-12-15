import TiltedParallel
import RateMap

/-! Change the scale only on the far side of the auxiliary null
plane. The detector's whole region after the delay is unchanged. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace SideWave
open Dark
variable (S : Sheet g) (o : ℝ × V) (d : ℝ) {e a b : V} (p : g.Basis3 e a b)

variable [FiniteDimensional ℝ V]

def clock (x : W) := 1 + offset (phase S o d x)

def gauge (p : g.Basis3 e a b) : (S.frame start).Units where
  ruler := {
    region := S.zone
    opened := S.open_zone
    connected := (S.frame start).connected
    rate := clock S o d
    positive _ _ := add_pos_of_pos_of_nonneg one_pos (offset_nonneg _)
    smooth _ _ := (contDiff_const.add (offset_smooth.comp (phase_smooth S o d p))).contDiffAt }
  matches_region := rfl

theorem rate_here (i : x ∈ S.zone) : (gauge S o d p).rate x = clock S o d x := by
  classical
  change (if x ∈ S.zone then clock S o d x else 1) = _
  rw [if_pos i]

theorem untouched (i : x ∈ S.zone) (t : 0 ≤ phase S o d x) :
    (gauge S o d p).rate x = 1 := by
  rw [rate_here S o d p i,clock,offset,second_zero (neg_nonpos.mpr t),add_zero]

theorem tilted (i : x ∈ S.zone) (t : phase S o d x < 0) :
    1 < (gauge S o d p).rate x := by
  rw [rate_here S o d p i,clock]
  exact lt_add_of_pos_right _ (second_pos (neg_pos.mpr t))

theorem unchanged (i : x ∈ S.zone) (t : 0 < phase S o d x) :
    ∀ᶠ y in 𝓝 x, (gauge S o d p).rate y = 1 := by
  filter_upwards [S.open_zone.mem_nhds i,
    (phase_smooth S o d p).continuous.continuousAt.eventually (Ioi_mem_nhds t)]
    with _ j v using untouched S o d p j (le_of_lt v)

end SideWave
end
end Radar.Optics
