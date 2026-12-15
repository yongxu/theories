import NullMatter
import BounceTest
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! A common phase parameter for both probes in one slab.
Construct the inverse clock on the full open interval of use.
A prescribed, finite send or reception time must be in it. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

variable {s r t : ℝ}

def length (s r : ℝ) := 1-s*r
def elapsed (s r : ℝ) := r - s*r^2 + r^3/3
def readAt (s : ℝ) := Function.invFun (elapsed s)
def duration (s : ℝ) := Ioo (elapsed s (-1)) (elapsed s 1)
def slab := Ioo (-1:ℝ) 1

theorem elapsed_d {s : ℝ} (d : s^2 = 1) (r : ℝ) :
    HasStrictDerivAt (elapsed s) (length s r ^ 2) r := by
  apply hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := fun u => length s u ^ 2)
  · apply Eventually.of_forall
    intro y
    have i := hasDerivAt_id' y
    convert (i.sub ((i.pow 2).const_mul s)).add ((i.pow 3).div_const 3) using 1
    norm_num [length]
    linear_combination y^2 * d
  unfold length
  fun_prop

theorem elapsed_continuous (s : ℝ) : Continuous (elapsed s) := by
  unfold elapsed
  fun_prop

variable (d : s^2 = 1)
include d

theorem grows : StrictMono (elapsed s) := by
  intro x y h
  have m : 0 < (y-x)^2 / 12 + (1 - s*(y+x)/2)^2 := by
    have z : 0 < y-x := sub_pos.mpr h
    positivity
  apply sub_pos.mp
  convert mul_pos (sub_pos.mpr h) m using 1
  unfold elapsed
  linear_combination -(y-x)*(y+x)^2/4 * d

theorem positive (i : r ∈ slab) : 0 < length s r := by
  obtain ⟨l,h⟩ := i
  unfold length
  rcases sq_eq_one_iff.mp d with rfl|rfl <;> linarith

theorem read_back (r : ℝ) : readAt s (elapsed s r) = r :=
  Function.leftInverse_invFun (grows d).injective _

theorem clock_inside (i : r ∈ slab) : elapsed s r ∈ duration s :=
  ⟨grows d i.1,grows d i.2⟩

theorem runs (i : t ∈ duration s) : readAt s t ∈ slab ∧ elapsed s (readAt s t) = t := by
  obtain ⟨r,_,e⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1)
    (elapsed_continuous s).continuousOn (Ioo_subset_Icc_self i)
  rw [← e,read_back d]
  exact ⟨⟨(grows d).lt_iff_lt.mp (e.symm ▸ i.1),(grows d).lt_iff_lt.mp (e.symm ▸ i.2)⟩,rfl⟩

theorem at_zero : readAt s 0 = 0 ∧ 0 ∈ duration s := by
  have z : elapsed s 0 = 0 := by simp [elapsed]
  simpa only [z] using (show readAt s (elapsed s 0) = 0 ∧ elapsed s 0 ∈ duration s from
    ⟨read_back d _,clock_inside d (by simp [slab])⟩)

theorem read_d (i : t ∈ duration s) :
    HasDerivAt (readAt s) (length s (readAt s t)^2)⁻¹ t := by
  obtain ⟨j,h⟩ := runs d i
  have m := (elapsed_d d (readAt s t)).to_local_left_inverse
    (pow_ne_zero _ (positive d j).ne') (Eventually.of_forall (read_back d))
  rw [h] at m
  exact m.hasDerivAt

end
end Radar.Radiation.Signal
