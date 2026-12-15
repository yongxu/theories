import NullPair
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! The reciprocal length f varies in a null direction. Its
successive directional derivatives are s f² and 2 f³. Both
signs give exactly the same coefficient in the field equation. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable (unit : s^2 = 1)

def B (g : Metric V) (k : W) (unit : s^2 = 1) (x : W) :=
  (s * (model g k unit).rate x^2) • k

theorem rate_deriv (h : x ∈ interval g k) (v : W) :
    fderiv ℝ (model g k unit).rate x v =
      s * (model g k unit).rate x^2 * g.tensor k v := by
  have a := (((phase g k x v).const_mul s).const_sub 1).inv
    (by simpa [factor] using (factor_pos unit h).ne')
  have z : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have d : DifferentiableAt ℝ (model g k unit).rate (x+(0:ℝ) • v) := by
    simpa using ((model g k unit).smooth x h).differentiableAt (by simp)
  have r := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 z rfl
  have c := r.unique a
  simp only [zero_smul,add_zero] at c
  rw [c]
  simp only [model,factor,inv_pow]
  ring

theorem gradient (g : Metric V) (k : W) :
    (model g k unit).Gradient g (B g k unit) := by
  constructor
  · intro y h
    exact (contDiffAt_const.mul (((model g k unit).smooth y h).pow 2)).smul contDiffAt_const
  · intro y h v
    rw [rate_deriv unit h,B,map_smul,LinearMap.smul_apply,smul_eq_mul]

theorem B_deriv (h : x ∈ interval g k) (v : W) :
    fderiv ℝ (B g k unit) x v = (2*(model g k unit).rate x^3 * g.tensor k v) • k := by
  have d := (((((model g k unit).smooth x h).differentiableAt (by simp)).hasFDerivAt.pow 2
    ).const_mul s).smul_const k
  unfold B
  rw [d.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    rate_deriv unit h]
  congr 1
  norm_num
  linear_combination 2 * (model g k unit).rate x^3 * g.tensor k v * unit

theorem frame_deriv (h : x ∈ interval g k) (v : W) :
    (model g k unit).frame.D v (B g k unit) x =
      (2*(model g k unit).rate x^4 * g.tensor k v) • k := by
  rw [LocalFrame.D,(model g k unit).vec h,map_smul,B_deriv unit h,smul_smul]
  congr 1
  ring

end
end Radar.Radiation
