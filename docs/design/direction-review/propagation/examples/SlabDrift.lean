import SlabPaths

/-! Differentiate the two curves in their common phase.
Check the frame is the one from the original slab, with its
actual Levi-Civita derivative and raised two-form. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {s r z t w : ℝ}
  (p : g.Basis3 e a b) (d : s^2 = 1)
local notation "K" => ((1,e) : ℝ × V)
local notation "A" => ((0,a) : ℝ × V)

theorem shift_d (d : s^2 = 1) (z r : ℝ) : HasDerivAt (shift s z) (lift s z r) r := by
  have j := hasDerivAt_id' r
  convert (((elapsed_d d r).hasDerivAt.sub j).div_const 2).add
    ((((j.pow 3).const_mul (z^2)).div_const 6)) using 1
  norm_num [lift]
  ring

theorem point_d (d : s^2 = 1) (e a : V) (z r : ℝ) :
    HasDerivAt (point e a s z) (tangent e a s z r) r := by
  have i := hasDerivAt_id' r
  convert ((i.smul_const O).add ((shift_d d z r).smul_const ((1,e) : W))).add
    ((((i.pow 2).const_mul z).div_const 2).smul_const ((0,a) : W)) using 1
  norm_num [tangent]
  module

theorem length_d (s r : ℝ) : HasDerivAt (length s) (-s) r := by
  simpa [length] using ((hasDerivAt_id' r).const_mul s).const_sub 1

theorem lift_d (s z r : ℝ) : HasDerivAt (lift s z) (-s*length s r + z^2*r) r := by
  convert ((((length_d s r).pow 2).sub_const 1).add
    (((hasDerivAt_id' r).pow 2).const_mul (z^2))).div_const 2 using 1
  norm_num
  ring

def slope (e a : V) (s z r : ℝ) :=
  (-s*length s r + z^2*r) • ((1,e) : W) + z • ((0,a) : W)

theorem tangent_d (e a : V) (s z r : ℝ) :
    HasDerivAt (tangent e a s z) (slope e a s z r) r := by
  simpa only [tangent,slope,mul_one] using
    (((lift_d s z r).smul_const ((1,e) : W)).const_add O).add
      (((hasDerivAt_id' r).const_mul z).smul_const ((0,a) : W))

include d in
theorem speed_d (e a : V) (z : ℝ) (i : r ∈ slab) :
    HasDerivAt (speed e a s z) ((length s r)⁻¹ • slope e a s z r +
      (s/length s r ^ 2) • tangent e a s z r) r := by
  simpa only [speed,neg_neg] using
    ((length_d s r).inv (positive d i).ne').smul (tangent_d e a s z r)

variable [FiniteDimensional ℝ V]

def scene : Model (ℝ × V) V where
  frame := (model g K d).frame
  Ω := fun x u v => (model g K d).frame.omega p x u v
  tide := (model g K d).frame.radial p
  Y := fun x => (4*(model g K d).rate x^4) • (g.tensor K).smulRight K
  field := raised (factor g K s) (field g K A)

theorem compatible : (scene p d).Compatible g := by
  refine ⟨fun x _ => ?_,fun x _ v => ?_⟩
  · exact (polar_skew g K A).scale _
  exact (model g K d).frame.metric p x v v v

end
end Radar.Radiation.Signal
