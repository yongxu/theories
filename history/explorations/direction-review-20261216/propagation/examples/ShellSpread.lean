import ShellMix

/-! Use a longitudinal pair and a transverse pair separately.
The same derivative of the isotropic part occurs in both. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable {A H : Ruler (ℝ × V)} {N : (ℝ × V) → ℝ × V} {p : g.Basis3 e a b} {j : ℝ}

namespace Shell
open Maxwell.Cone
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable [FiniteDimensional ℝ V] {F : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)} {u v : ℝ × V}

variable (t : Balance A p F j) (d : A.Gradient g N) (w : Site A g F x)
variable {c z q m : ℝ}
include t d w

theorem longitudinal (a : Rates A g F N j x O c z) (b : Rates A g F N j x (ray x) q m) :
    z = q := by
  have h := commute t d w a b
  have k := (lit_iff.mp w.light.here).2
  have r : spread g x (ray x) = 0 := by
    simp [spread_apply,Metric.residual,ray,g.dot_unit w.off]
  rw [k.1,k.2.1,r] at h
  simp only [mul_zero,zero_smul,mul_one,zero_add,smul_zero,add_zero] at h
  have l := congrArg (g.tensor (ray x)) h
  simp only [map_smul,smul_eq_mul,map_add,k.1,k.2.1,mul_zero,mul_one,zero_add] at l
  have i := congrArg Prod.fst h
  simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,ray,mul_one] at i
  linarith

theorem transverse (a : Rates A g F N j x O c z) (n : F x ≠ 0) :
    z = coeff A g F j x * ‖x.2‖⁻¹ := by
  have h := lit_front w.light n (rate g w.off)
  obtain ⟨q,m,b⟩ := all_rates d w p j (F x O)
  have i := commute t d w a b
  rw [h.here.1,(g.tensor_symm _ _).trans (h.here.cross O),right_angle h] at i
  have y := congrArg (g.tensor (F x O)) i
  simp only [mul_zero,zero_smul,mul_one,zero_add,map_smul,map_add,smul_eq_mul,
    h.here.cross O,h.here.2.2.1.diagonal O,add_zero] at y
  apply mul_right_cancel₀ (h.here.negative n).ne
  linear_combination y

theorem width (n : coeff A g F j x ≠ 0) :
    g.tensor (N x) (ray x) = ‖x.2‖⁻¹ * A.rate x := by
  have f : F x ≠ 0 := fun h => n (by simp [coeff,intensity,h])
  obtain ⟨c,z,h⟩ := all_rates d w p j O
  obtain ⟨q,m,r⟩ := all_rates d w p j (ray x)
  have j' := (longitudinal t d w h r).symm.trans (transverse t d w h f)
  rw [ray_slope d w r] at j'
  apply mul_left_cancel₀ n
  unfold coeff at *
  linear_combination (A.rate x / 3) * j'

end Shell
end
end Radar.Radiation
