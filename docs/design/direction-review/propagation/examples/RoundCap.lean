import SheetEinstein
import Mathlib.Topology.Connected.LocallyConnected

/-! An actual spatial two-surface with variable signed curvature.
Use a stereographic chart and the component of a positive scale
through the origin. The metric on these orthonormal components
is minus the Euclidean dot product. -/
namespace Radar.Optics.Extra
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff

abbrev Plane := ℝ × ℝ

def dot (u v : Plane) := u.1*v.1 + u.2*v.2
def area (u v : Plane) := u.1*v.2 - u.2*v.1

def J : Plane →ₗ[ℝ] Plane where
  toFun v := (-v.2,v.1)
  map_add' := by intro u v; ext <;> simp [add_comm]
  map_smul' := by intro c v;ext <;> simp

theorem rotate (u : Plane) : J u = (-u.2,u.1) := rfl

variable (μ : ℝ)

def width (x : Plane) := 1 - μ/4 * dot x x

theorem width_smooth : ContDiff ℝ ∞ (width μ) := by
  unfold width dot
  fun_prop

def part := connectedComponentIn {x | 0 < width μ x} 0

theorem origin : (0:Plane) ∈ part μ :=
  mem_connectedComponentIn (by simp [width,dot])

theorem open_part : IsOpen (part μ) :=
  (isOpen_lt continuous_const (width_smooth μ).continuous).connectedComponentIn

theorem positive {x : Plane} (i : x ∈ part μ) : 0 < width μ x :=
  (connectedComponentIn_subset _ _ i : x ∈ {x | 0 < width μ x})

def dilation (r : ℝ) (p : r ≠ 0) : Plane ≃L[ℝ] Plane where
  toFun := fun u => r • u
  invFun := fun v => r⁻¹ • v
  map_add' := smul_add r
  map_smul' := fun c v => smul_comm r c v
  left_inv := by intro u; simp only [smul_smul,inv_mul_cancel₀ p,one_smul]
  right_inv := by intro v; simp only [smul_smul,mul_inv_cancel₀ p,one_smul]
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

open Classical in
def localScale (x : Plane) : Plane ≃L[ℝ] Plane :=
  if i : x ∈ part μ then dilation (width μ x) (positive μ i).ne'
  else ContinuousLinearEquiv.refl ℝ _

theorem local_move {x : Plane} (i : x ∈ part μ) :
    (localScale μ x).toContinuousLinearMap = width μ x • (ContinuousLinearMap.id ℝ Plane) := by
  rw [localScale,dif_pos i]
  rfl

theorem local_back {x : Plane} (i : x ∈ part μ) :
    (localScale μ x).symm.toContinuousLinearMap =
      (width μ x)⁻¹ • (ContinuousLinearMap.id ℝ Plane) := by
  rw [localScale,dif_pos i]
  rfl

def cap : LocalFrame Plane Plane where
  region := part μ
  opened := open_part μ
  connected := isPreconnected_connectedComponentIn
  move := localScale μ
  smooth x i := by
    have a : ContDiffAt ℝ ∞ (fun y => width μ y • ContinuousLinearMap.id ℝ Plane) x :=
      (width_smooth μ).contDiffAt.smul contDiffAt_const
    exact a.congr_of_eventuallyEq (by
      filter_upwards [(open_part μ).mem_nhds i] with y h using local_move μ h)
  dual x i := by
    have a : ContDiffAt ℝ ∞ (fun y => (width μ y)⁻¹ • ContinuousLinearMap.id ℝ Plane) x :=
      ((width_smooth μ).contDiffAt.inv (positive μ i).ne').smul contDiffAt_const
    exact a.congr_of_eventuallyEq (by
      filter_upwards [(open_part μ).mem_nhds i] with y h using local_back μ h)

theorem cap_vec {x : Plane} (i : x ∈ part μ) (v : Plane) :
    (cap μ).vec x v = width μ x • v :=
  DFunLike.congr_fun (local_move μ i) v

theorem cap_back {x : Plane} (i : x ∈ part μ) (v : Plane) :
    (cap μ).back x v = (width μ x)⁻¹ • v :=
  DFunLike.congr_fun (local_back μ i) v

end
end Radar.Optics.Extra
