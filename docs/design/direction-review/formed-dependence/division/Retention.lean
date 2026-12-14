import TwoLeft

/-! Let the same contact act on the current response coefficients
themselves. No destination outside the pair occurs in this definition. -/
namespace Division
variable {I K : Type} [Fintype K]

def tilt (u v : K → ℤ) : K → ℤ := fun k => v k + gain u v * u k

theorem add_gain (u v w : K → ℤ) (c : ℤ) :
    gain (fun k => v k + c * u k) w = gain v w + c * gain u w := by
  simp only [gain,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem tilt_gain (u v w : K → ℤ) :
    gain (tilt u v) w = gain v w + gain u v * gain u w := add_gain _ _ _ _

theorem tilt_source (u v : K → ℤ) :
    gain u (tilt u v) = gain u v * (1 + gain u u) := by
  rw [swap,tilt_gain,swap v u]; ring

variable [DecidableEq I] (s : Stock I K) {a b m : I}

def retain (m b : I) : Stock I K :=
  fun i k => send s (fun j => s j k) m b i

theorem untouched {i : I} (ne : i ≠ b) : retain s m b i = s i := by
  funext k; rw [retain,effect,if_neg ne]

theorem retained (m b : I) : retain s m b b = tilt (s m) (s b) := by
  funext k; rw [retain,effect,if_pos rfl,tilt,mul_comm]

theorem silent (z : gain (s m) (s b) = 0) : retain s m b = s := by
  funext i k
  by_cases e : i = b
  · subst i; rw [retained,tilt,z,zero_mul,add_zero]
  · rw [untouched s e]

theorem change (ne : a ≠ b) (m : I) :
    gain (retain s m b a) (retain s m b b) =
      gain (s a) (s b) + gain (s a) (s m) * gain (s m) (s b) := by
  rw [untouched s ne,retained,swap,tilt_gain,swap (s b),swap (s m) (s a),mul_comm]

theorem opens (ne : a ≠ b) (am : a ≠ m) (mb : m ≠ b) (off : ¬Meets s a b) :
    CanAffect (retain s m b) (both a b) a b ↔ Meets s a m ∧ Meets s m b := by
  have z : gain (s a) (s b) = 0 := by by_contra h; exact off ⟨ne,h⟩
  rw [isolated_affect _ ne]
  simp [Meets,change s ne,z,ne,am,mb,mul_eq_zero]

theorem after_exit (ne : a ≠ b) (off : ¬Meets s a b) (m : I) (delta : ℤ) :
    CanAdjust (retain s m b) (both a b) a b delta ↔
      gain (s a) (s m) * gain (s m) (s b) ∣ delta := by
  have z : gain (s a) (s b) = 0 := by by_contra h; exact off ⟨ne,h⟩
  rw [isolated_adjust _ ne,change s ne,z,zero_add]

/-- Same endpoints, equal response to the source variation. The longer
plan needs the mediator while transmitting. The shorter one does not. -/
theorem equal_response (ne : a ≠ b) (am : a ≠ m) (mb : m ≠ b) (off : ¬Meets s a b) :
    response (retain s m b) [(a,b)] a b = response s [(a,m),(m,b)] a b := by
  have z : gain (s a) (s b) = 0 := by by_contra h; exact off ⟨ne,h⟩
  rw [one_use _ ne,two_uses s ne am mb,change s ne,z,zero_add]

theorem direction (ne : a ≠ b) (am : Meets s a m) (mb : Meets s m b)
    (off : ¬Meets s a b) :
    Meets s b m ∧ CanAffect (retain s m b) (both a b) a b ∧
    ¬CanAffect (retain s b m) (both a b) a b := by
  refine ⟨mb.rev,(opens s ne am.1 mb.1 off).mpr ⟨am,mb⟩,?_⟩
  rw [isolated_affect _ ne,Meets,untouched s am.1,untouched s mb.1.symm]
  exact off

end Division
