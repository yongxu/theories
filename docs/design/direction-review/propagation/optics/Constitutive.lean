import ScalarProbe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! If the second field equation measures the divergence of
χF, calibration of χ at a single event cannot select dimension.
The exterior equation still acts on the original two-form. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x k a b : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable {r : (ℝ × V) → ℝ} {F : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {C : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {P Q : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

open Real
def weight (F : (ℝ × V) → (Op)) (c : (ℝ × V) → ℝ) (y : W) := c y • F y

def adjust (P : (ℝ × V) → (Op)) (A : (Op)) (z : ℝ) (l : (ℝ × V) →ₗ[ℝ] ℝ)
    (v : W) := z • P v + l.smulRight (A v)

theorem Data.multiply (p : Data g r F x P) (scale : Gradient g r x b) {c : (ℝ × V) → ℝ} {l : (ℝ × V) →ₗ[ℝ] ℝ}
    (d : ∀ u, HasDerivAt (fun t : ℝ => c (x+t • u)) (l u) 0) :
    Data g r (weight F c) x (adjust P (raised r F x) (c x) l) := by
  obtain ⟨C,h,w⟩ := p
  rw [scale.unique h] at w
  refine ⟨_,scale.compatible,fun u v => ?_⟩
  have eq (y : W) : raised r (weight F c) y = c y • raised r F y :=
    smul_comm _ _ _
  have j := (d u).smul (w u v)
  simp only [zero_smul,add_zero] at j
  simp only [eq,LinearMap.smul_apply]
  convert j using 1
  simp only [adjust,LinearMap.add_apply,LinearMap.smul_apply,smulRight_apply,
    correction,map_smul,smul_eq_mul]
  module

def compensate (r : (ℝ × V) → ℝ) (d : ℝ) (y : W) :=
  exp (d * log (r y))

theorem Gradient.weight_deriv (t : Gradient g r x b) (a : ℝ) (u : W) :
    HasDerivAt (fun s : ℝ => compensate r a (x+s • u))
      (((compensate r a x * a) • g.tensor b) u) 0 := by
  have q := (((t.2 u).log (by simpa using t.1.ne')).const_mul a).exp
  simp only [zero_smul,add_zero] at q
  convert q using 1
  simp only [LinearMap.smul_apply,smul_eq_mul,compensate]
  have n := t.1.ne'
  field_simp

variable [FiniteDimensional ℝ V]

def InMedium (g : Metric V) (r c : (ℝ × V) → ℝ) (F : (ℝ × V) → (Op)) (x : W) :=
  0 < r x ∧ 0 < c x ∧ Skew g (F x) ∧
  (∃ P, Data g r F x P ∧ Closed g P) ∧
  (∃ Q, Data g r (weight F c) x Q ∧ Silent Q)

theorem compensated (flat : FreeAt g (fun _ => 1) F x) (d : Gradient g r x b) :
    InMedium g r (compensate r (4-Module.finrank ℝ (W))) F x := by
  let a : ℝ := 4-Module.finrank ℝ (W)
  obtain ⟨Q,u⟩ := has_data flat d
  refine ⟨d.1,exp_pos _,flat.2.1,⟨Q,u,?_⟩,_,u.multiply d (d.weight_deriv a),?_⟩
  · obtain ⟨_,z,P,h,w,_⟩ := flat
    rw [u.unique d ((flat_data.mp h).revise d)]
    exact revised_closed b z _ w
  · intro v
    rw [adjust,map_add,map_smul,trace_smulRight,divergence flat d u]
    simp only [a,LinearMap.smul_apply,raised,map_smul,smul_eq_mul]
    ring

end
end Radar.Maxwell
