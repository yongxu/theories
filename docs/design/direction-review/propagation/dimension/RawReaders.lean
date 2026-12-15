import RepeatLimit
import SampleCuts
import SampleDates

/-! The integer tests query actual addresses. The representation
is used only in the proof. Round trips need no synchronization. -/
namespace Relay.Medium
noncomputable section
open Filter Topology Set Radar Radar.CausalCuts
variable {G W I O T V : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (M : Medium L P)

variable (a : G →+ V) (size : ∀ x, ‖a x‖ = M.clock.gauge.radar.time x)

include size

omit [NormedSpace ℝ V] in
theorem read_round (X Y : ℤ × G) :
    M.RoundTest X Y ↔ Early (register a 0 X) (register a 0 Y) := by
  rw [(M.round_cost X Y).1,Early,lead]
  simp only [register,Prod.fst_sub,Prod.snd_sub,Pi.zero_apply,sub_zero,← map_sub,size,
    sub_pos]

omit [NormedSpace ℝ V] in
theorem read_forward (s : M.clock.gauge.Reciprocal) (X Y : ℤ × G) :
    M.DirectTest X Y ↔ Early (register a M.clock.gauge.drift X)
      (register a M.clock.gauge.drift Y) := by
  rw [(M.forward_cost X Y).1,Early,lead]
  simp only [register,Prod.fst_sub,Prod.snd_sub,← map_sub,size,sub_pos]
  have r := M.clock.gauge.split (Y.2-X.2)
  have b : M.clock.gauge.drift (Y.2-X.2) =
      M.clock.gauge.drift Y.2 - M.clock.gauge.drift X.2 := map_sub (M.clock.gauge.offset s) _ _
  change M.clock.rate _ = _ at r
  rw [r,b]
  constructor <;> intro h <;> linarith

variable (full : Submodule.span ℝ (range a) = ⊤)
include full

theorem round_cuts {J : Type*} [Finite J] :
    Allows M.RoundTest J ↔ Allows (Flat (V := V)) J :=
  sample_iff (M.read_round a size) (stations a full 0)

theorem forward_cuts {J : Type*} [Finite J] (s : M.clock.gauge.Reciprocal) :
    Allows M.DirectTest J ↔ Allows (Flat (V := V)) J :=
  sample_iff (M.read_forward a size s) (stations a full _)

end
end Relay.Medium
