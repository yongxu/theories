import ObserversLight
import Calibrated
import Mathlib.Tactic.LinearCombination

/-! Fix the image of one unit tick. Exclude an extra rotation by
asking that the spatial displacement caused by a change be parallel
to the tick's displacement, with the same orientation of timing.
The resulting chart is unique. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)

def straight (F : Chart V) : Prop :=
  F.Reflects ∧ g.tensor (F.act (1,0)) (F.act (1,0)) = 1 ∧ ∀ x : V,
    (∃ r : ℝ, (F.act (0,x)).2 = x + r • (F.act (1,0)).2) ∧
    0 ≤ (F.act (0,x)).1 * g.dot (F.act (1,0)).2 x

theorem timing {t y s q r : ℝ} (unit : t^2 - q = 1)
    (ortho : t*y = s+r*q) (norm : y^2 = 2*r*s + r^2*q)
    (positive : 0 ≤ y*s) : y = s := by
  have sq : y^2 = s^2 := by
    linear_combination (t*y+s+r*q)*ortho - y^2*unit - q*norm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
  · exact h
  · rw [h,neg_mul] at positive
    have x : s = 0 := by nlinarith [sq_nonneg s]
    rw [h,x,neg_zero]

variable {g} {F H : Chart V}

theorem straight.time (f : g.straight F) (x : V) :
    (F.act (0,x)).1 = g.dot (F.act (1,0)).2 x := by
  obtain ⟨⟨r,d⟩,p⟩ := f.2.2 x
  have eq := g.calibration F f.1 f.2.1
  apply timing (t := (F.act (1,0)).1) (q := g.dot (F.act (1,0)).2 (F.act (1,0)).2)
    (r := r) _ _ _ p
  · simpa [tensor_apply,sq] using f.2.1
  · have t := eq (1,0) (0,x)
    simp [tensor_apply,d,map_smul] at t
    linarith
  · have t := eq (0,x) (0,x)
    simp only [tensor_apply,d,map_add,LinearMap.add_apply,map_smul,
      LinearMap.smul_apply,smul_eq_mul,g.sym x (F.act (1,0)).2] at t
    linarith

theorem straight.form (f : g.straight F) (x : V) :
    (F.act (0,x)).2 = x + (g.dot (F.act (1,0)).2 x / ((F.act (1,0)).1+1)) •
      (F.act (1,0)).2 := by
  obtain ⟨r,d⟩ := (f.2.2 x).1
  let w := (F.act (1,0)).2
  let t := (F.act (1,0)).1
  by_cases n : w = 0
  · rw [d,show (F.act (1,0)).2 = 0 from n,smul_zero,smul_zero]
  have q : g.dot w w ≠ 0 := by rw [g.square]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr n)
  have unit : t*t - g.dot w w = 1 := f.2.1
  have tc : 0 ≤ t := ((g.future_iff _).mp (F.moves (1,0) (by simp [Future]))).1
  have e := g.calibration F f.1 f.2.1 (1,0) (0,x)
  rw [tensor_apply,tensor_apply,f.time,d,map_add,map_smul,smul_eq_mul] at e
  have eq : t * g.dot w x = g.dot w x + r * g.dot w w := by
    simpa [w,t,sub_eq_zero] using e
  have h : r = g.dot w x / (t+1) := by
    apply (eq_div_iff (by linarith : t+1 ≠ 0)).mpr
    apply mul_right_cancel₀ q
    linear_combination -(t+1)*eq + g.dot w x*unit
  exact d.trans (by rw [h])

theorem straight.unique (f : g.straight F) (h : g.straight H)
    (eq : F.act (1,0) = H.act (1,0)) (z : ℝ × V) : F.act z = H.act z := by
  have same (x : V) : F.act (0,x) = H.act (0,x) := by
    apply Prod.ext
    · rw [f.time,h.time,eq]
    · rw [f.form,h.form,eq]
  rw [show z = z.1 • ((1,0) : ℝ × V)+(0,z.2) by ext <;> simp,
    map_add,map_add,F.linear,H.linear,eq,same]

end
end Radar.Metric
