import Redshift

/-! The unique memoryless rate depending only on local energy
which cancels all Doppler factors. No continuity or positivity of
the response function is required. Darkness is outside this test. -/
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

namespace Cone
open Metric Set
local notation "O" => ((1,0) : ℝ × V)
variable {e p q : V} {t T : ℝ}

variable {s u : ℝ} {R C₀ M D N H : ℝ → ℝ} {v : ℝ × V}

theorem any_speed (g : Metric V) (h : g.dot e e = 1) (m : 0 < t) :
    ∃ v : W, 0 < v.1 ∧ g.tensor v v = 1 ∧ g.tensor (1,e) v = t := by
  refine ⟨((t+t⁻¹)/2,((t⁻¹-t)/2) • e),by positivity,?_,?_⟩
  · simp only [Metric.tensor_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,h]
    field_simp
    ring
  simp only [Metric.tensor_apply,map_smul,smul_eq_mul,h]
  ring

def Independent (g : Metric V) (k : W) (E : W → ℝ) (h : ℝ → ℝ) :=
  ∀ v : W, 0 < v.1 → g.tensor v v = 1 → ∀ c : ℝ, 0 < c → c * g.tensor k v = 1 →
    c * h (E v) = h (E O)

theorem only_rate {E : W → ℝ} {J : ℝ} (g : Metric V) (h : ℝ → ℝ)
    (ee : g.dot e e = 1) (pos : 0 < J)
    (stress_law : ∀ v, E v = J * g.tensor (1,e) v ^ 2) :
    Independent g (1,e) E h ↔ ∃ α, ∀ z > 0, h z = α * Real.sqrt z := by
  have o : E O = J := by rw [stress_law,paired,one_pow,mul_one]
  constructor
  · intro w
    refine ⟨h J / Real.sqrt J,fun z i => ?_⟩
    let t := Real.sqrt z / Real.sqrt J
    have m : 0 < t := div_pos (Real.sqrt_pos.mpr i) (Real.sqrt_pos.mpr pos)
    obtain ⟨v,r,n,s⟩ := any_speed g ee m
    have a := w v r n t⁻¹ (inv_pos.mpr m) (by rw [s,inv_mul_cancel₀ m.ne'])
    have b : E v = z := by
      rw [stress_law,s]
      unfold t
      rw [div_pow,Real.sq_sqrt i.le,Real.sq_sqrt pos.le]
      field_simp
    rw [o,b,inv_mul_eq_div] at a
    rw [(div_eq_iff m.ne').mp a]
    unfold t
    ring
  rintro ⟨α,r⟩ v _ _ c n s
  have b : 0 < E v := by
    rw [stress_law]
    exact mul_pos pos (sq_pos_of_ne_zero (fun h => by simp [h] at s))
  rw [o,r _ b,r _ pos,mul_left_comm,← Real.sqrt_sq n.le,← Real.sqrt_mul (sq_nonneg _),
    stress_law,show c^2*(J*g.tensor (1,e) v^2) = J by
      rw [mul_left_comm,← mul_pow,s];ring]

variable [FiniteDimensional ℝ V]
theorem unique_detector (w : Clear g r F x) (h : ℝ → ℝ) :
    Independent g (ray x) (energy g r F x) h ↔ ∃ α, ∀ z > 0, h z = α * Real.sqrt z := by
  have m := (lit_iff.mp w.1.here).2
  have k := m.2.1
  rw [ray,Metric.tensor_apply,one_mul,sub_eq_zero] at k
  apply only_rate g h k.symm
    (mul_pos (sq_pos_of_ne_zero (inv_ne_zero (pow_ne_zero 2 w.1.here.1.1.ne')))
      (neg_pos.mpr (m.negative w.2.1)))
  intro v
  rw [energy,raised,stress_changes,power m,mul_assoc]
  rfl

end Cone
end
end Radar.Maxwell
