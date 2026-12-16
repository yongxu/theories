import TiltForce

/-! Four local thresholds. Two clocks may have unrelated
rates. The speed difference is left unspecified. Only the
four reported numbers enter the reading. -/
namespace Radar.Optics
noncomputable section

structure LocalRatios where
  radial : ℝ
  tilted : ℝ
  across : ℝ
  back : ℝ

namespace LocalRatios
variable {R : LocalRatios} {γ X M k l r : ℝ}

def top (R : LocalRatios) :=
  4*R.across^2*R.tilted - (R.across*R.back+1)^2*R.radial

def bottom (R : LocalRatios) :=
  (R.across*R.back-1)^2*R.radial

def Both (R : LocalRatios) := 0 < R.top ∧ 0 < R.bottom

def Usable (R : LocalRatios) := R.Both ∧ R.top ≠ R.bottom

def Matches (R T : LocalRatios) := R.top*T.bottom = T.top*R.bottom

def Outputs (R : LocalRatios) (k l r X Y : ℝ) :=
  R.radial = k^2*X ∧ R.tilted = l^2*Y ∧ R.across*l = r*k ∧ R.back*k = r*l

def Evaluates (R : LocalRatios) (γ X Y : ℝ) :=
  ∃ k l r : ℝ, 0 < k ∧ 0 < l ∧ 1 < r ∧ 2*r*γ = r^2+1 ∧ R.Outputs k l r X Y

theorem weights (a : Evaluates R γ X (γ^2*X+(γ^2-1)*M)) :
    ∃ s : ℝ, 0 < s ∧ R.top = s*M ∧ R.bottom = s*X := by
  obtain ⟨k,l,r,u,v,w,f,b,d,z,c⟩ := a
  have t : R.across*R.back = r^2 := by
    apply mul_right_cancel₀ (mul_pos v u).ne'
    calc
      _ = (R.across*l)*(R.back*k) := by ring
      _ = _ := by rw [z,c];ring
  have p : 4*r^2*γ^2 = (r^2+1)^2 := by rw [← f];ring
  have h : 4*R.across^2*R.tilted - (R.across*R.back+1)^2*R.radial =
      (r^2-1)^2*k^2*M := by
    rw [t,b,d]
    have g : R.across^2*l^2 = r^2*k^2 := by rw [← mul_pow,z,mul_pow]
    calc
      _ = 4*(R.across^2*l^2)*(γ^2*X+(γ^2-1)*M) - (r^2+1)^2*(k^2*X) := by ring
      _ = _ := by
        rw [g]
        linear_combination k^2*(X+M)*p
  have n : 0 < r^2-1 := by nlinarith
  refine ⟨(r^2-1)^2*k^2,by positivity,h,?_⟩
  rw [bottom,t,b,mul_assoc]

end LocalRatios
end
end Radar.Optics
