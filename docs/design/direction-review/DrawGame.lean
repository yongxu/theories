import JointTrace
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Two simultaneous draws, no subsequent repair

Both drawers take one actual light at tick 6. The private increment for choosing
the inward end is g. Each incurs loss ℓ if the whole line misses its target at
tick 9. These valuations and this action menu are supplied. Recovery itself is
the physical outcome proved by JointTrace.restores for the no-write branch.
-/

namespace DrawGame

open Dao.Core.LocalRegeneration JointTrace OtherWrite PlacementTable

variable (b r s : Bool)

def Recovered (x y : Bool) : Prop :=
  Same (finish b (eight b r s x y) false) (goal (!b) B)

theorem recoveryIff (x y : Bool) :
    Recovered b r s x y ↔ (x && y) = false := by
  refine (restores b r s x y false).trans ?_
  exact ⟨fun h => h.elim id (fun e => Bool.noConfusion e), Or.inl⟩

instance (x y : Bool) : Decidable (Recovered b r s x y) :=
  decidable_of_iff _ (recoveryIff b r s x y).symm

noncomputable section

variable (g ℓ : ℝ)

def payoff (x y : Bool) : ℝ × ℝ :=
  let cost := if Recovered b r s x y then 0 else ℓ
  ((if x then g else 0) - cost, (if y then g else 0) - cost)

def total (x y : Bool) : ℝ :=
  (payoff b r s g ℓ x y).1 + (payoff b r s g ℓ x y).2

def Nash (x y : Bool) : Prop :=
  (∀ u, (payoff b r s g ℓ u y).1 ≤ (payoff b r s g ℓ x y).1) ∧
  (∀ v, (payoff b r s g ℓ x v).2 ≤ (payoff b r s g ℓ x y).2)

private theorem payoffEq (x y : Bool) :
    payoff b r s g ℓ x y =
      ((if x then g else 0) - (if (x && y) = false then 0 else ℓ),
       (if y then g else 0) - (if (x && y) = false then 0 else ℓ)) := by
  unfold payoff
  by_cases h : (x && y) = false
  · rw [if_pos ((recoveryIff b r s x y).mpr h), if_pos h]
  · rw [if_neg (fun e => h ((recoveryIff b r s x y).mp e)), if_neg h]

/-- For g = ℓ > 0 both asymmetric profiles and the joint inward draw are equilibria. -/
theorem nashIff (hg : 0 < g) (x y : Bool) :
    Nash b r s g ℓ x y ↔
      (x = true ∧ y = true ∧ ℓ ≤ g) ∨ (x ≠ y ∧ g ≤ ℓ) := by
  cases x <;> cases y <;>
    simp [Nash, payoffEq, Bool.forall_bool, hg.le, not_le.mpr hg, sub_nonneg]

/-- The sum comparison is strict exactly below twice the loss. -/
theorem totalIff (x y : Bool) (single : x ≠ y) :
    total b r s g ℓ true true < total b r s g ℓ x y ↔ g < 2 * ℓ := by
  have one : total b r s g ℓ x y = g := by
    cases x <;> cases y <;> simp_all [total, payoffEq]
  rw [one]
  simp only [total, payoffEq, Bool.and_self, Bool.true_eq_false, if_false, if_true]
  constructor <;> intro h <;> linarith

/-- In the strict joint-draw regime, the outward drawer earns less under any
single-inward allocation. An increase in the sum need not benefit both drawers. -/
theorem someoneLoses (h : ℓ < g) (x y : Bool) (single : x ≠ y) :
    (payoff b r s g ℓ x y).1 < (payoff b r s g ℓ true true).1 ∨
    (payoff b r s g ℓ x y).2 < (payoff b r s g ℓ true true).2 := by
  cases x <;> cases y <;> simp_all [payoffEq, sub_pos]

def Dilemma : Prop :=
  (∀ x y, Nash b r s g ℓ x y ↔ x = true ∧ y = true) ∧
  ¬ Recovered b r s true true ∧
  ∀ x y, x ≠ y → Recovered b r s x y ∧
    total b r s g ℓ true true < total b r s g ℓ x y

/-- Sharp range for a unique failed equilibrium with lower total payoff than
either successful single-inward outcome. No transfers or further actions. -/
theorem dilemmaIff (hg : 0 < g) :
    Dilemma b r s g ℓ ↔ ℓ < g ∧ g < 2 * ℓ := by
  constructor
  · rintro ⟨unique, _, strict⟩
    have diff : false ≠ true := Bool.noConfusion
    refine ⟨lt_of_not_ge ?_, (totalIff b r s g ℓ false true diff).mp
      (strict false true diff).2⟩
    intro cheap
    have eq := (nashIff b r s g ℓ hg false true).mpr (.inr ⟨diff, cheap⟩)
    exact diff ((unique false true).mp eq).1
  · rintro ⟨lower, upper⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      rw [nashIff b r s g ℓ hg]
      simp [lower.le, not_le.mpr lower]
    · intro h
      exact Bool.noConfusion ((recoveryIff b r s true true).mp h)
    · intro x y diff
      refine ⟨(recoveryIff b r s x y).mpr ?_, (totalIff b r s g ℓ x y diff).mpr upper⟩
      cases x <;> cases y <;> first | rfl | exact False.elim (diff rfl)

end

#print axioms recoveryIff
#print axioms nashIff
#print axioms totalIff
#print axioms someoneLoses
#print axioms dilemmaIff

end DrawGame
