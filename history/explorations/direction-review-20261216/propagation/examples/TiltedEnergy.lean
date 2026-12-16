import TiltedGradient

/-! Set the real electric amplitude by the curvature. The extra
factor in the square root converts to the new unit frame. -/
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

def intensity (t : ℝ) := Real.sqrt (1 + offset t) * extra t
def magnitude (x : W) := intensity (phase S o d x)
def arm (x : W) := magnitude S o d x • E S o x
def addedField := wave g (K S o) (arm S o d)
def total (x : W) := S.emitter (S.strength glow) x + addedField S o d x

omit [FiniteDimensional ℝ V] in
theorem intensity_smooth : ContDiff ℝ ∞ intensity :=
  ((contDiff_const.add offset_smooth).sqrt fun t =>
    (add_pos_of_pos_of_nonneg one_pos (offset_nonneg t)).ne').mul extra_smooth

include p in
theorem magnitude_smooth : ContDiff ℝ ∞ (magnitude S o d) :=
  intensity_smooth.comp (phase_smooth S o d p)

theorem square (i : x ∈ S.zone) :
    magnitude S o d x ^ 2 = (gauge S o d p).rate x * change (phase S o d x) := by
  rw [magnitude,intensity,mul_pow,extra_sq,Real.sq_sqrt
    (add_pos_of_pos_of_nonneg one_pos (offset_nonneg _)).le,rate_here S o d p i]
  rfl

omit [FiniteDimensional ℝ V] in
theorem factor (x : W) :
    addedField S o d x = magnitude S o d x • polar g (K S o x) (E S o x) := by
  apply LinearMap.ext
  intro v
  rw [addedField,wave,arm,polar_apply,LinearMap.smul_apply,polar_apply,map_smul,
    LinearMap.smul_apply,smul_eq_mul]
  module

theorem energy (x : W) :
    stress g (addedField S o d x) =
      magnitude S o d x ^ 2 • flux g (K S o x) := by
  rw [factor,(beam S o x).energy]

omit [FiniteDimensional ℝ V] in
theorem dark_at (t : 0 ≤ phase S o d x) : addedField S o d x = 0 := by
  have h : extra (phase S o d x) = 0 := expNegInvGlue.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos zero_le_two (neg_nonpos.mpr t))
  rw [factor,magnitude,intensity,h,mul_zero,zero_smul]

end SideWave
end
end Radar.Optics
