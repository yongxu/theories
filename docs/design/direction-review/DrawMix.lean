import DrawAgreement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Independent randomization under the signed transfer

The two inward probabilities are p on the left and q on the right. The four
weights are their product law. Payoffs are evaluated after the actual ledger
transfer, and failure means missing the tick-9 target on the whole line.
-/

namespace DrawMix

open DrawGame DrawAgreement
noncomputable section

def independent (p q : ℝ) (f : Bool → Bool → ℝ) : ℝ :=
  (1-p)*(1-q)*f false false + p*(1-q)*f true false +
  (1-p)*q*f false true + p*q*f true true

variable (b r s : Bool) (g ℓ c : ℝ)

def leftPay (p q : ℝ) : ℝ :=
  independent p q (fun x y => (settled b r s g ℓ c x y).1)

def rightPay (p q : ℝ) : ℝ :=
  independent p q (fun x y => (settled b r s g ℓ c x y).2)

def failure (p q : ℝ) : ℝ :=
  independent p q (fun x y => if Recovered b r s x y then 0 else 1)

theorem failureEq (p q : ℝ) : failure b r s p q = p*q := by
  simp [failure, independent, recoveryIff]

theorem leftEq (p q : ℝ) :
    leftPay b r s g ℓ c p q = c + p * (g - 2*c - q*(ℓ-c)) := by
  simp only [leftPay, independent, settledEq]
  ring

theorem rightEq (p q : ℝ) :
    rightPay b r s g ℓ c p q = -c + 2*p*c + q * (g - p*(ℓ+c)) := by
  simp only [rightPay, independent, settledEq]
  ring

/-- Every unilateral change of probability leaves that drawer's expectation
unchanged. This is stronger than the weak best-response inequalities. -/
def Indifferent (p q : ℝ) : Prop :=
  (∀ u : ℝ, 0 ≤ u → u ≤ 1 → leftPay b r s g ℓ c u q = leftPay b r s g ℓ c p q) ∧
  (∀ v : ℝ, 0 ≤ v → v ≤ 1 → rightPay b r s g ℓ c p v = rightPay b r s g ℓ c p q)

def InteriorWithRisk (p q : ℝ) : Prop :=
  (0 < p ∧ p < 1) ∧ (0 < q ∧ q < 1) ∧ Indifferent b r s g ℓ c p q ∧
    0 < failure b r s p q

/-- The early record makes both single-inward profiles strict pure equilibria,
but it does not prevent a mixed equilibrium with a positive chance of failure. -/
theorem mixed (hg : 0 < g) (lower : g-ℓ < c) (upper : c < g/2) :
    InteriorWithRisk b r s g ℓ c (g/(ℓ+c)) ((g-2*c)/(ℓ-c)) := by
  have sum : 0 < ℓ+c := by linarith
  have diff : 0 < ℓ-c := by linarith
  have hp := div_pos hg sum
  have hq := div_pos (show 0 < g-2*c by linarith) diff
  refine ⟨⟨hp, (div_lt_one sum).mpr (by linarith)⟩,
    ⟨hq, (div_lt_one diff).mpr (by linarith)⟩, ⟨?_, ?_⟩, ?_⟩
  · intro u _ _
    rw [leftEq, leftEq, div_mul_cancel₀ _ diff.ne', sub_self, mul_zero, mul_zero]
  · intro v _ _
    rw [rightEq, rightEq, div_mul_cancel₀ _ sum.ne', sub_self, mul_zero, mul_zero]
  · rw [failureEq]
    exact mul_pos hp hq

theorem sevenSixteenths :
    InteriorWithRisk b r s 7 5 3 (7/8) (1/2) ∧ failure b r s (7/8) (1/2) = 7/16 := by
  have h := mixed b r s 7 5 3 (by norm_num) (by norm_num) (by norm_num)
  constructor
  · norm_num at h ⊢
    exact h
  · rw [failureEq]
    norm_num

end

#print axioms failureEq
#print axioms leftEq
#print axioms rightEq
#print axioms mixed
#print axioms sevenSixteenths

end DrawMix
