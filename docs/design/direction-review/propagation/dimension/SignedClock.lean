import OppositeCuts

/-! A positive signed time separation can be oriented toward the
receiver. The spatial and constant terms then cancel in the sum. -/
namespace Radar.CausalCuts
noncomputable section
open Set Module
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {I : Type*} {p : I → ℝ × V} (g : Metric V)

variable [Fintype I]
open LinearMap

def row (u : W) : W := (1,u.2)

def beam (y z : W) : (W) →ₗ[ℝ] ℝ :=
  (sq g y - sq g z) • fst ℝ ℝ V +
    (2:ℝ) • (g.dot (y.2-z.2)).comp (snd ℝ ℝ V)

theorem decompose (y z x : W) :
    contrast g y z x = beam g y z (row x) - 2*(y.1-z.1)*x.1 := by
  simp only [contrast,sq,Metric.lorentz,row,beam,Prod.fst_sub,Prod.snd_sub,map_sub,
    sub_apply,add_apply,smul_apply,comp_apply,fst_apply,snd_apply,smul_eq_mul,
    g.sym x.2 y.2,g.sym x.2 z.2]
  ring

theorem cancelled {a : I → ℝ} (eq : ∑ i, a i • row (p i) = 0) (y z : W) :
    ∑ i, a i * contrast g y z (p i) = -2*(y.1-z.1) * (∑ i, a i * (p i).1) := by
  have e := congrArg (beam g y z) eq
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at e
  calc
    _ = (∑ i, a i * beam g y z (row (p i))) + -2*(y.1-z.1) * ∑ i, a i * (p i).1 := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [decompose]
      ring
    _ = _ := by rw [e,zero_add]

theorem balanced {a : I → ℝ} (eq : ∑ i, a i • row (p i) = 0) : ∑ i, a i = 0 := by
  have e := congrArg (fst ℝ ℝ V) eq
  simpa only [map_sum,map_smul,smul_eq_mul,row,fst_apply,mul_one,map_zero] using e

end
end Radar.CausalCuts
