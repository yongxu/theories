import DarkLight
import TraceBalance

/-! The missing test gives a local signal. At every point of the
earlier open half, every timelike observer detects a nonzero
energy balance defect, although every light direction passed. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Dark
variable [FiniteDimensional ℝ V] (S : Sheet g)
  {e a b : V} (p : g.Basis3 e a b)

variable (full : S.Full) (n : S.active = 2)
include full n

theorem remaining (i : x ∈ S.zone) :
    (alternative S).frame.remainder p (data S) 2 x = 6 * slope (S.α x) := by
  apply LocalFrame.remainder_ray p (k := S.k) (r := brightness S x) S.kk _
    (ricci S p full n i)
  intro v w
  rw [values,amount S i,mul_assoc]
  rfl

theorem imbalance (i : x ∈ S.zone) (v : W) :
    ((alternative S).frame.patch p).div e a b (data S) x v =
      3 * (alternative S).rate x * change (S.α x) * S.α v := by
  let A := alternative S
  have k := LocalFrame.balance_derivative p (κ := 2) (differentiable S p)
    (fun y _ => symmetric S y)
    (fun _ h j => all_null S p full n h _ (p.lightlike j).2) i v
  have d : DifferentiableAt ℝ (fun y => slope (S.α y)) x :=
    (slope_smooth.comp S.alpha_smooth).differentiable (by simp) _
  have c : (S.frame start).D v (fun y => 6 * slope (S.α y)) x =
      6 * (S.frame start).D v (fun y => slope (S.α y)) x :=
    DFunLike.congr_fun (d.hasFDerivAt.const_mul 6).fderiv ((S.frame start).vec x v)
  rw [A.frame.D_congr (g := fun y => 6 * slope (S.α y)) i
    (fun _ j => remaining S p full n j),A.D_scale,c,slope_rate S i] at k
  simp only [A,smul_eq_mul] at k
  linarith only [k]

theorem detected (i : x ∈ S.zone) (future : Future v) (unit : g.tensor v v = 1) :
    ((alternative S).frame.patch p).div e a b (data S) x v = 0 ↔ 0 ≤ S.α x := by
  rw [imbalance S p full n i]
  constructor
  · intro z
    by_contra! h
    have a : 0 < change (S.α x) := expNegInvGlue.pos_of_pos (neg_pos.mpr h)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (3:ℝ) ≠ 0)
      ((alternative S).pos x).ne') a.ne') (S.phase_ne_zero future unit) z
  intro h
  rw [(after S h).2.2,mul_zero,zero_mul]

end Dark
end
end Radar.Optics
