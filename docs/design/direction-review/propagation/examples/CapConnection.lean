import RoundCap

/-! Differentiate the stereographic frame. In the chosen signs,
the curvature has raised Ricci operator μ times the identity. -/
namespace Radar.Optics.Extra
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable (μ : ℝ) {x : Plane}

def turn (x u v : Plane) := (μ/2 * area x u) • J v

theorem turn_smooth (u v : Plane) : ContDiff ℝ ∞ (fun y => turn μ y u v) := by
  unfold turn area
  fun_prop

theorem parallel (x u v w : Plane) :
    dot (turn μ x u v) w + dot v (turn μ x u w) = 0 := by
  simp only [turn,dot,rotate,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem D_scale (i : x ∈ part μ) (u v : Plane) :
    (cap μ).D u (cap μ).vec x v = (-(μ/2) * width μ x * dot x u) • v := by
  have p := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := x)
  have q := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := x)
  have d := ((((p.mul p).add (q.mul q)).const_mul (μ/4)).const_sub 1).smul_const v
  have a : ContDiffAt ℝ ∞ (cap μ).vec x := (cap μ).smooth _ i
  rw [← (cap μ).D_fixed a,(cap μ).D_congr i (g := fun y => width μ y • v)
    (fun _ h => cap_vec μ h v),LocalFrame.D,cap_vec μ i]
  rw [show fderiv ℝ (fun y => width μ y • v) x = _ from d.fderiv]
  ext <;> simp [dot] <;> ring

theorem frame_bracket (i : x ∈ part μ) (u v : Plane) :
    (cap μ).bracket x u v = turn μ x u v - turn μ x v u := by
  rw [LocalFrame.bracket,D_scale μ i,D_scale μ i,cap_back μ i]
  have e : (-(μ/2) * width μ x * dot x u) • v -
      (-(μ/2) * width μ x * dot x v) • u =
      width μ x • (turn μ x u v - turn μ x v u) := by
    ext <;> simp [dot,turn,rotate,area] <;> ring
  rw [e,smul_smul,inv_mul_cancel₀ (positive μ i).ne',one_smul]

theorem D_turn (i : x ∈ part μ) (u v w : Plane) :
    (cap μ).D u (fun y => turn μ y v w) x =
      (μ/2 * width μ x * area u v) • J w := by
  have p := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := x)
  have q := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := x)
  have d := (((p.mul_const v.2).sub (q.mul_const v.1)).const_mul (μ/2)).smul_const (J w)
  rw [LocalFrame.D,cap_vec μ i]
  rw [show fderiv ℝ (fun y => turn μ y v w) x = _ from d.fderiv]
  ext <;> simp [area] <;> ring

def capCurvature (x u v w : Plane) :=
  (cap μ).D u (fun y => turn μ y v w) x - (cap μ).D v (fun y => turn μ y u w) x +
    turn μ x u (turn μ x v w) - turn μ x v (turn μ x u w) -
    turn μ x ((cap μ).bracket x u v) w

def swing (v w : Plane) : Plane →ₗ[ℝ] Plane :=
  (((v.2 • LinearMap.fst ℝ ℝ ℝ) - v.1 • LinearMap.snd ℝ ℝ ℝ)).smulRight (μ • J w)

theorem cap_bend (i : x ∈ part μ) (u v w : Plane) :
    capCurvature μ x u v w = swing μ v w u := by
  rw [capCurvature,D_turn μ i,D_turn μ i,frame_bracket μ i]
  ext <;> simp [swing,turn,area,rotate,width,dot] <;> ring

theorem cap_ric (v w : Plane) :
    trace ℝ Plane (swing μ v w) = -μ * dot v w := by
  rw [swing,trace_smulRight]
  simp [dot,rotate]
  ring

end
end Radar.Optics.Extra
