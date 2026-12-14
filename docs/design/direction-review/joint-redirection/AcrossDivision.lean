import SignalAndCarrier

/-!
A cut is a question about two groups of origins. After each division
both children are traced back to the same origin. Membership never
enters the coefficient law or selects an allowed contact.
-/
set_option autoImplicit false

namespace JointDecision.Field.Cut
open Division
variable {I K : Type} {s t : Stock I K} {i j : I} {b : I → Bool} {d : ℤ}

def Divides (s : Stock I K) (b : I → Bool) (d : ℤ) :=
  ∀ i j, b i ≠ b j → ∀ k, d ∣ s i k * s j k

theorem Divides.amount [Fintype K] (h : Divides s b d) (ne : b i ≠ b j) :
    d ∣ gain (s i) (s j) := by
  apply dvd_neg.mpr
  exact Finset.dvd_sum fun k _ => h _ _ ne k

/-- Each new row is its old row plus a multiple of one old source.
If the source crosses the cut, the multiple must be divisible by d. -/
theorem Divides.update (h : Divides s b d) (p : I) (c : I → ℤ)
    (allowed : ∀ i, b i ≠ b p → d ∣ c i)
    (rule : ∀ i k, t i k = s i k + c i * s p k) : Divides t b d := by
  have extend (r : I) (u : K → ℤ) (ok : ∀ j, b r ≠ b j → ∀ k, d ∣ u k * s j k)
      (j : I) (off : b r ≠ b j) (k : K) : d ∣ u k * t j k := by
    rw [rule,mul_add,mul_left_comm (u k) (c j)]
    refine dvd_add (ok j off k) ?_
    by_cases e : b r = b p
    · exact dvd_mul_of_dvd_left (allowed j (by rw [← e];exact off.symm)) _
    · exact dvd_mul_of_dvd_right (ok p e k) _
  intro i j ne k
  apply extend i (t i) _ j ne k
  intro r off l
  rw [mul_comm]
  exact extend r (s r) (h r) _ off.symm l

variable [Fintype K] [DecidableEq I]

theorem Divides.keep (h : Divides s b d) (p q : I) : Divides (retain s p q) b d := by
  apply h.update p (spike q (gain (s p) (s q)))
  · intro i ne
    by_cases iq : i = q
    · subst i;simpa [spike] using h.amount ne.symm
    · simp [spike,iq]
  · intro i k
    by_cases iq : i = q <;> simp [retain,effect,spike,iq,mul_comm]

theorem Divides.pay (h : Divides s b d) (p q : I) :
    Divides (Division.pay s p q) b d := by
  apply h.update p (fun i => if i = p then -gain (s p) (s q)
    else spike q (gain (s p) (s q)) i)
  · intro i ne
    have off : i ≠ p := fun e => ne (congrArg b e)
    by_cases iq : i = q
    · subst i;simpa [spike,off] using h.amount ne.symm
    · simp [spike,off,iq]
  · intro i k
    by_cases ip : i = p
    · subst i; simp [Division.pay,sub_eq_add_neg]
    · by_cases iq : i = q
      · subst i; simp [Division.pay,ip,spike,retain,effect,mul_comm]
      · simp [Division.pay,ip,spike,retain,effect,iq]

end JointDecision.Field.Cut
