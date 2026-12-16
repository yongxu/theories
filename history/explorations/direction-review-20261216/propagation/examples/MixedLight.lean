import Illuminated

/-! Commuting the two derivatives of the gradient tests whether
the pointwise trace freedom is compatible with its neighbours. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable {A H : Ruler (ℝ × V)} {N : (ℝ × V) → ℝ × V} {p : g.Basis3 e a b} {j : ℝ}

namespace Illuminated
variable (t : Illuminated A p j) (d : A.Gradient g N)
include t d

omit t in
theorem smooth_offset (p : g.Basis3 e a b) (j : ℝ) (h : x ∈ A.region) :
    ContDiffAt ℝ ∞ (residue A g N j) x :=
  (d.trace_smooth p h).sub (contDiffAt_const.mul ((A.smooth _ h).pow 3))

theorem mixed (h : x ∈ A.region) (u v : W) :
    fderiv ℝ (fderiv ℝ N) x u v =
      (3*j*A.rate x^2 * g.tensor (N x) u * g.tensor (1,e) v) • ((1,e) : W)
      + fderiv ℝ (residue A g N j) x u • v := by
  have w := (d.1 _ h).fderiv_right (m := ∞) (by simp)
  have q := A.flat.frame.D_congr h (f := fun y => fderiv ℝ N y v)
    (g := fun y => (j*A.rate y^3*g.tensor (1,e) v) • ((1,e) : W) + residue A g N j y • v)
    (fun y hy => t.second d hy v) u
  have i := ((((A.smooth _ h).differentiableAt (by simp)).hasFDerivAt.pow 3).const_mul j)
  have m := ((i.mul_const (g.tensor (1,e) v)).smul_const ((1,e) : W)).add
    ((((smooth_offset d p j h).differentiableAt (by simp)).hasFDerivAt).smul_const v)
  rw [A.flat.frame.D_fixed w,LocalFrame.D,LocalFrame.D,A.flat.vec h] at q
  erw [m.fderiv] at q
  simp only [Ruler.flat,one_smul,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,d.2 _ h] at q
  rw [q]
  norm_num only [Nat.cast_ofNat,Nat.reduceSub]
  module

theorem commute (h : x ∈ A.region) (u v : W) :
    let c := 3*j*A.rate x^2
    let L := fderiv ℝ (residue A g N j) x
    (c*g.tensor (N x) u*g.tensor (1,e) v) • ((1,e) : W) + L u • v =
    (c*g.tensor (N x) v*g.tensor (1,e) u) • ((1,e) : W) + L v • u := by
  dsimp only
  rw [← t.mixed d h,← t.mixed d h]
  exact (d.1 _ h).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top) u v

end Illuminated
end
end Radar.Radiation
