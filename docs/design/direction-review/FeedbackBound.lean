import Dao.Core.CausalPosetAndFeedback

/-!
A scoped converse for the actual simultaneous inequalities. Fix the
coefficients before quantifying over pairs. The bound is uniform in
the pairs. No dynamics or convergence assertion is part of this iff.
-/

set_option autoImplicit false
namespace FeedbackBound

open Dao.Core.CausalPosetAndFeedback Dao.Core.Arithmetic

def feasible (d n₁ n₂ c₁ c₂ x y : Nat) : Prop :=
  d * x ≤ n₁ * y + d * c₁ ∧ d * y ≤ n₂ * x + d * c₂

/-- At or above the threshold the same fixed data admit a whole ray. -/
theorem ray (d n₁ n₂ c₁ c₂ t : Nat) (h : d * d ≤ n₁ * n₂) :
    feasible d n₁ n₂ c₁ c₂ (n₁ * t) (d * t) := by
  constructor
  · rw [mulTurn d n₁ t]
    exact Nat.le_add_right _ _
  · have scaled := Nat.mul_le_mul_right t h
    rw [Nat.mul_comm n₁ n₂, Dao.Core.Arithmetic.mulAssocNat d d t,
      Dao.Core.Arithmetic.mulAssocNat n₂ n₁ t] at scaled
    exact Nat.le_trans scaled (Nat.le_add_right _ _)

theorem exactRange (d n₁ n₂ c₁ c₂ : Nat) (hd : 0 < d) :
    (∃ M : Nat, ∀ x y : Nat, feasible d n₁ n₂ c₁ c₂ x y → x ≤ M) ↔
      n₁ * n₂ < d * d := by
  constructor
  · rintro ⟨M, hb⟩
    apply Nat.lt_of_not_ge
    intro h
    have hp : 0 < n₁ := by
      apply Nat.pos_of_ne_zero
      intro e
      rw [e, Nat.zero_mul] at h
      exact (Nat.not_le_of_lt (Nat.mul_pos hd hd)) h
    have hi := hb _ _ (ray d n₁ n₂ c₁ c₂ (M+1) h)
    exact Nat.not_succ_le_self M (Nat.le_trans (Nat.le_mul_of_pos_left (M+1) hp) hi)
  · intro small
    refine ⟨d * (d * c₁ + n₁ * c₂), ?_⟩
    intro x y h
    let z : IntGainFeedback := ⟨d,n₁,n₂,c₁,c₂,x,y,small,h.1,h.2⟩
    exact Nat.le_trans (Nat.le_mul_of_pos_left x (subPosOfLt small))
      (discreteSmallGainUniformBound z)

#print axioms ray
#print axioms exactRange
end FeedbackBound
