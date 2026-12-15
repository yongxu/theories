import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A passive oscillator driven for one common period. Time is measured in
radians of a 1 Hz clock. No observation, estimator or controller is used. -/
set_option autoImplicit false
noncomputable section
namespace Music
open Real

def tone (n : ℕ) (t : ℝ) : ℝ := cos (n * t)

def Motion (m : ℕ) (F x v : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (F t - (m : ℝ)^2 * x t) t

/-- Position and velocity at time T, starting at rest at zero. -/
def Ends (m : ℕ) (F : ℝ → ℝ) (T r k : ℝ) : Prop :=
  ∃ x v, Motion m F x v ∧ x 0 = 0 ∧ v 0 = 0 ∧ x T = r ∧ v T = k

def Finish (m : ℕ) (F : ℝ → ℝ) (r k : ℝ) : Prop := Ends m F (2 * π) r k

/-- Special case with zero final displacement. -/
def Kick (m : ℕ) (F : ℝ → ℝ) (k : ℝ) : Prop := Finish m F 0 k

variable {m n : ℕ} {F G x y v w : ℝ → ℝ} {a b r s : ℝ}

/-- No other solution from the same start can give a different velocity.
Apply conservation of energy to the difference of the two trajectories. -/
theorem Motion.sameVelocity (p : Motion m F x v) (q : Motion m F y w)
    (hx : x 0 = y 0) (hv : v 0 = w 0) (t : ℝ) : v t = w t := by
  let E := fun s => (v s - w s)^2 + ((m : ℝ) * (x s - y s))^2
  have flat (s : ℝ) : HasDerivAt E 0 s := by
    have dx := ((p s).1.sub (q s).1).const_mul (m : ℝ)
    have dv := (p s).2.sub (q s).2
    convert (dv.pow 2).add (dx.pow 2) using 1
    simp only [Pi.sub_apply]
    ring
  have h := is_const_of_deriv_eq_zero (fun s => (flat s).differentiableAt)
    (fun s => (flat s).deriv) t 0
  simp only [E, hx, hv, sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  apply sub_eq_zero.mp
  exact sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ((m : ℝ) * (x t - y t))])
    (sq_nonneg _))

theorem Kick.unique (p : Kick m F a) (q : Kick m F b) : a = b := by
  obtain ⟨_, _, h, x₀, v₀, _, rfl⟩ := p
  obtain ⟨_, _, g, y₀, w₀, _, rfl⟩ := q
  exact h.sameVelocity g (x₀.trans y₀.symm) (v₀.trans w₀.symm) _

theorem Ends.add {T : ℝ} (p : Ends m F T r a) (q : Ends m G T s b) :
    Ends m (fun t => F t + G t) T (r+s) (a+b) := by
  obtain ⟨x, v, h, x₀, v₀, x₁, v₁⟩ := p
  obtain ⟨y, w, g, y₀, w₀, y₁, w₁⟩ := q
  refine ⟨fun t => x t + y t, fun t => v t + w t, ?_, by simp [x₀,y₀],
    by simp [v₀,w₀], by simp [x₁,y₁], by simp [v₁,w₁]⟩
  intro t
  refine ⟨(h t).1.add (g t).1, ?_⟩
  convert (h t).2.add (g t).2 using 1
  ring

theorem Ends.scale {T : ℝ} (p : Ends m F T r a) (c : ℝ) :
    Ends m (fun t => c * F t) T (c*r) (c*a) := by
  obtain ⟨x, v, h, x₀, v₀, x₁, v₁⟩ := p
  refine ⟨fun t => c * x t, fun t => c * v t, ?_, by simp [x₀], by simp [v₀],
    by simp [x₁], by simp [v₁]⟩
  intro t
  refine ⟨(h t).1.const_mul c, ?_⟩
  convert (h t).2.const_mul c using 1
  ring

theorem Finish.add (p : Finish m F r a) (q : Finish m G s b) :
    Finish m (fun t => F t + G t) (r+s) (a+b) := Ends.add p q

theorem Finish.scale (p : Finish m F r a) (c : ℝ) :
    Finish m (fun t => c * F t) (c*r) (c*a) := Ends.scale p c

theorem Kick.add (p : Kick m F a) (q : Kick m G b) :
    Kick m (fun t => F t + G t) (a+b) := by
  simpa only [zero_add] using Finish.add (r := 0) (s := 0) p q

theorem Kick.scale (p : Kick m F a) (c : ℝ) : Kick m (fun t => c * F t) (c*a) := by
  simpa only [mul_zero] using Finish.scale (r := 0) p c

theorem sin_end (n : ℕ) : sin (n * (2 * π)) = 0 := by
  convert sin_nat_mul_pi (2*n) using 2
  push_cast
  ring

theorem angle (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (n : ℝ) * s) (n : ℝ) t := by
  simpa using (hasDerivAt_id' t).const_mul (n : ℝ)

theorem offAt (h : n ≠ m) (T : ℝ) :
    Ends m (tone n) T ((cos (n*T) - cos (m*T)) / ((m : ℝ)^2 - (n : ℝ)^2))
      ((-sin (n*T) * n - -sin (m*T) * m) / ((m : ℝ)^2 - (n : ℝ)^2)) := by
  have hsq : (m : ℝ)^2 - (n : ℝ)^2 ≠ 0 := by
    have hn : (n : ℝ) ≠ m := by exact_mod_cast h
    have ha : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hb : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    intro e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp e) with e | e
    · exact hn e.symm
    · exact hn (by linarith)
  let D := (m : ℝ)^2 - (n : ℝ)^2
  refine ⟨fun t => (cos (n*t) - cos (m*t)) / D,
    fun t => (-sin (n*t) * n - -sin (m*t) * m) / D, ?_, by simp, by simp,
    rfl, rfl⟩
  intro t
  refine ⟨((angle n t).cos.sub (angle m t).cos).div_const D, ?_⟩
  convert ((((angle n t).sin.neg.mul_const (n : ℝ)).sub
    ((angle m t).sin.neg.mul_const (m : ℝ))).div_const D) using 1
  unfold D tone
  field_simp
  ring

theorem off (h : n ≠ m) : Kick m (tone n) 0 := by
  simpa only [cos_nat_mul_two_pi, sin_end, sub_self, zero_div, neg_zero, zero_mul]
    using offAt h (2*π)

theorem onAt (hm : 0 < m) (T : ℝ) :
    Ends m (tone m) T (T * sin (m*T) / (2 * (m : ℝ)))
      ((sin (m*T) + T * (cos (m*T) * m)) / (2 * (m : ℝ))) := by
  have pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  let D := 2 * (m : ℝ)
  refine ⟨fun t => t * sin (m*t) / D,
    fun t => (sin (m*t) + t * (cos (m*t) * m)) / D, ?_, by simp, by simp,
    rfl, rfl⟩
  intro t
  constructor
  · convert ((hasDerivAt_id' t).mul (angle m t).sin).div_const D using 1
    ring
  · convert ((angle m t).sin.add ((hasDerivAt_id' t).mul
      ((angle m t).cos.mul_const (m : ℝ)))).div_const D using 1
    unfold D tone
    field_simp
    ring

theorem on (hm : 0 < m) : Kick m (tone m) π := by
  have pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have h := onAt hm (2*π)
  simp only [sin_end, cos_nat_mul_two_pi, zero_add, one_mul, mul_zero, zero_div] at h
  rw [show 2*π*(m : ℝ)/(2*m) = π by field_simp] at h
  exact h

/-- The two input frequencies are n and n+d. The receiver m lies below
both. The difference enters through the product, without a frequency
comparison in the equation of motion. -/
theorem cross (hm : 0 < m) (hn : m < n) (d : ℕ) :
    Kick m (fun t => 2 * tone n t * tone (n+d) t) (if d = m then π else 0) := by
  have low : Kick m (tone d) (if d = m then π else 0) := by
    split
    · subst d
      exact on hm
    · exact off (by assumption)
  have high : Kick m (tone (n+d+n)) 0 := off (by omega)
  have prod : (fun t => 2 * tone n t * tone (n+d) t) =
      fun t => tone d t + tone (n+d+n) t := by
    funext t
    unfold tone
    rw [show (↑(n+d+n) : ℝ) * t = ↑(n+d) * t + (n : ℝ) * t by push_cast; ring,
      show (d : ℝ) * t = ↑(n+d) * t - (n : ℝ) * t by push_cast; ring,
      cos_sub, cos_add]
    ring
  rw [prod]
  simpa only [add_zero] using low.add high

theorem alone (hm : 0 < m) (hn : m < n) (c : ℝ) :
    Kick m (fun t => (c * tone n t)^2) 0 := by
  have k := (cross hm hn 0).scale (c^2 / 2)
  rw [if_neg (Nat.ne_of_gt hm).symm, mul_zero] at k
  convert k using 1
  funext t
  simp only [Nat.add_zero]
  ring

/-- Squaring after superposition differs from squaring locally.
Signed amplitudes allow a reversal of phase by half a turn. -/
theorem together (hm : 0 < m) (hn : m < n) (d : ℕ) (a b : ℝ) :
    Kick m (fun t => (a * tone n t + b * tone (n+d) t)^2)
      (if d = m then a*b*π else 0) := by
  have k := ((alone hm hn a).add (alone hm (show m < n+d by omega) b)).add
    ((cross hm hn d).scale (a*b))
  simp only [zero_add, mul_ite, mul_zero] at k
  convert k using 1
  funext t
  ring

theorem linear (hn : m < n) (d : ℕ) (a b : ℝ) :
    Kick m (fun t => a * tone n t + b * tone (n+d) t) 0 := by
  simpa only [mul_zero, zero_add] using
    ((off (Nat.ne_of_gt hn)).scale a).add
      ((off (show n+d ≠ m by omega)).scale b)

/-- A listener is not required. The same three tones can affect two
different passive modes. Contributions at the same gap add with signs. -/
theorem triple (hm : 0 < m) (hn : m < n) (d : ℕ) (a b c : ℝ) :
    Kick m (fun t => (a * tone n t + b * tone (n+d) t + c * tone (n+d+d) t)^2)
      ((if d = m then (a+c)*b*π else 0) + (if d+d = m then a*c*π else 0)) := by
  have k := (((together hm hn d a b).add (alone hm (show m < n+d+d by omega) c)).add
    ((cross hm (show m < n+d by omega) d).scale (b*c))).add
      ((cross hm hn (d+d)).scale (a*c))
  simp only [add_zero, ← Nat.add_assoc, mul_ite, mul_zero] at k
  convert k using 1
  · funext t
    ring
  · split <;> ring

/-- The two phases produce different outcomes at the adjacent gap.
At twice the gap a nonzero response persists in both cases. -/
theorem twoModes (hm : 0 < m) (hn : m+m < n) (c : ℝ) :
    let F := fun t => (tone n t + tone (n+m) t + c * tone (n+m+m) t)^2
    Kick m F ((1+c)*π) ∧ Kick (m+m) F (c*π) := by
  have ne : m+m ≠ m := by omega
  constructor
  · simpa only [ne, if_false, ite_true, one_mul, mul_one, add_zero] using
      triple hm (show m < n by omega) m 1 1 c
  · simpa only [ne.symm, if_false, ite_true, one_mul, zero_add] using
      triple (show 0 < m+m by omega) hn m 1 1 c

end Music
