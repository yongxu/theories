import SheetBalance
import SheetPotential

/-! Einstein fixes the radial dependence of the potential. Remove
the cosmological contribution and compare the coefficient of 1/r inferred on
different parts of the same wavefront. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable (S : Sheet g)

variable [FiniteDimensional ℝ V] (m : Potential)

variable (Λ : ℝ)

def inferred (x : W) := S.β x*S.B m x - Λ/6*S.β x^3

theorem inferred_diff (i : x ∈ S.zone) :
    DifferentiableAt ℝ (S.inferred m Λ) x :=
  let d := S.beta_smooth.differentiable (by simp) x
  (d.mul ((S.B_smooth m i).differentiableAt (by simp))).sub ((d.pow 3).const_mul _)

omit [FiniteDimensional ℝ V] in
theorem radial_eq (i : x ∈ S.zone) (n : S.active = 2) (side : S.sideRic m x = Λ) :
    S.B m x + S.β x*S.b m x = Λ/2*S.β x^2 := by
  have r : 0 < S.β x := i
  simp only [sideRic,cross,weight,n,c,δ] at side
  field_simp at side
  linarith

theorem inferred_rate (i : x ∈ S.zone) (n : S.active = 2) (side : S.sideRic m x = Λ)
    (v : W) (e : S.α v = 0) : (S.frame m).D v (S.inferred m Λ) x = 0 := by
  have a := S.point m (S.beta_smooth.differentiable (by simp) x) v
  have b := S.point m ((S.B_smooth m i).differentiableAt (by simp)) v
  have h := S.point m (S.inferred_diff m Λ i) v
  rw [h.unique ((a.mul b).sub ((a.pow 3).const_mul (Λ/6))),S.D_radius m i,S.D_B m i,e]
  simp only [zero_smul,add_zero]
  linear_combination S.speed m x v * S.radial_eq m Λ i n side

open PotentialData

def extracted (m : Potential) (Λ : ℝ) : Mass where
  value s := m.value (s,1)-Λ/6
  smooth := by
    rw [contDiff_iff_contDiffAt]
    intro s
    have a : ContDiffAt ℝ ∞ (fun y : ℝ => (y,(1:ℝ))) s :=
      contDiffAt_id.prodMk contDiffAt_const
    exact ((m.smooth (s,1) one_pos).comp s a).sub contDiffAt_const

theorem determined (n : S.active = 2) (side : ∀ x ∈ S.zone, S.sideRic m x = Λ)
    (s r : ℝ) (h : 0 < r) :
    m.value (s,r) = ((extracted m Λ).make Λ).value (s,r) := by
  have e := S.on_slices m (Q := S.inferred m Λ)
    (fun x i => ⟨S.inferred_diff m Λ i,S.inferred_rate m Λ i n (side x i)⟩) (S.at_positive s h)
  simp only [sectionAt,inferred,B,S.at_radius,S.at_phase,S.at_coord,one_pow,one_mul,mul_one] at e
  change _ = (m.value (s,1)-Λ/6)/r + Λ/6*r^2
  field_simp
  linarith

end Sheet
end
end Radar.Optics
