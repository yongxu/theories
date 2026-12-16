import LightTracks
import OneClock

/-! An explicit conformal change of the orthonormal frame. The
underlying events, regions and coordinate displacements are shared. -/
namespace Radar
noncomputable section
open Classical
open Filter Topology Set
open scoped ContDiff

structure Ruler (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  region : Set E
  opened : IsOpen region
  connected : IsPreconnected region
  rate : E → ℝ
  positive : ∀ x ∈ region, 0 < rate x
  smooth : ∀ x ∈ region, ContDiffAt ℝ ∞ rate x

namespace Ruler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (A : Ruler E) {x : E}

def flat : Ruler E where
  region := A.region
  opened := A.opened
  connected := A.connected
  rate _ := 1
  positive _ _ := zero_lt_one
  smooth _ _ := contDiffAt_const

def scale (x : E) := if x ∈ A.region then A.rate x else 1

theorem live (x : E) : 0 < A.scale x := by
  by_cases h : x ∈ A.region
  · simpa [scale,h] using A.positive x h
  · simp [scale,h]

theorem regular (h : x ∈ A.region) : ContDiffAt ℝ ∞ A.scale x := by
  apply (A.smooth _ h).congr_of_eventuallyEq
  filter_upwards [A.opened.mem_nhds h] with y hy using if_pos hy

def dilation (x : E) : E ≃L[ℝ] E where
  toFun y := A.scale x • y
  invFun y := (A.scale x)⁻¹ • y
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  left_inv y := inv_smul_smul₀ (A.live x).ne' y
  right_inv y := smul_inv_smul₀ (A.live x).ne' y
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

def frame : LocalFrame E E where
  region := A.region
  opened := A.opened
  connected := A.connected
  move := A.dilation
  smooth _ h := (A.regular h).smul (contDiffAt_const (c := ContinuousLinearMap.id ℝ E))
  dual x h := ((A.regular h).inv (A.live x).ne').smul
    (contDiffAt_const (c := ContinuousLinearMap.id ℝ E))

theorem vec (h : x ∈ A.region) (v : E) : A.frame.vec x v = A.rate x • v := by
  change A.scale x • v = _
  rw [scale,if_pos h]

theorem back (h : x ∈ A.region) (v : E) : A.frame.back x v = (A.rate x)⁻¹ • v := by
  change (A.scale x)⁻¹ • v = _
  rw [scale,if_pos h]

def comparison : Overlap A.flat.frame A.frame where
  atPoint := id
  inside _ h := h
  smooth _ _ := contDiffAt_id

theorem matrix (h : x ∈ A.region) (u : E) :
    A.comparison.matrix x u = (A.rate x)⁻¹ • u := by
  change A.frame.back x (fderiv ℝ id x (A.flat.frame.vec x u)) = _
  rw [fderiv_id,ContinuousLinearMap.id_apply,A.flat.vec h,A.back h]
  simp [flat]

end Ruler
end
end Radar
