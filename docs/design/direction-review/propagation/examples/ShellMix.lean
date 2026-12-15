import ShellRate

/-! The direction k is allowed to vary. Keep its derivative in both
slots of the rank one term before commuting the derivatives. -/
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

theorem mixed (a : Rates A g F N j x u c z) (v : W) :
    fderiv ℝ (fderiv ℝ N) x u v =
      (c*g.tensor (ray x) v + coeff A g F j x*g.tensor (spread g x u) v) • ray x +
      (coeff A g F j x*g.tensor (ray x) v) • spread g x u + z • v := by
  have r := rate g w.off u
  have k := inner_rate g r (hasDerivAt_const 0 v)
  have b := ((HasDerivAt.mul a.amp k).smul r).add (HasDerivAt.smul_const a.rest v)
  have y := (d.1 x w.mem).fderiv_right (m := ∞) (by simp)
  have n := (at_line (y.differentiableAt (by simp)) u).clm_apply (hasDerivAt_const 0 v)
  have h := n.unique (b.congr_of_eventuallyEq (by
    filter_upwards [on_line w.around u] with i l using hessian t d l v))
  simp only [zero_smul,add_zero,map_zero,Pi.mul_apply] at h
  rw [h]
  module

theorem commute (a : Rates A g F N j x u c z) (b : Rates A g F N j x v q m) :
    (c*g.tensor (ray x) v) • ray x +
      (coeff A g F j x*g.tensor (ray x) v) • spread g x u + z • v =
    (q*g.tensor (ray x) u) • ray x +
      (coeff A g F j x*g.tensor (ray x) u) • spread g x v + m • u := by
  have eq := (d.1 _ w.mem).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top) u v
  rw [mixed t d w a,mixed t d w b,Maxwell.Cone.symmetric,g.tensor_symm u (spread g x v)] at eq
  linear_combination (norm := module) eq

end Shell
end
end Radar.Radiation
