import PlacementTable
import SignalDeadline
import Dao.Analysis.ActionValue

/-!
# What can the writer actually save?

The payoff is minus loss, weighted by 1/3 for each placement conditional on
the phase and first loss. Only two actions are allowed here. The price of a
write is 2 even at a lit site. Failing the second test costs 3 in addition.
-/

namespace PlacementValue

open Dao.Analysis.Probability Dao.Analysis.ActionValue PlacementTable SignalDeadline
open Classical
noncomputable section

def reward (b right act : Bool) (p : Fin 3) : ℝ :=
  -((if act then 2 else 0) + (if success b right p act then 0 else 3)) / 3

def channel (f : Fin 3 → Bool) : FinKernel (Fin 3) Bool :=
  fun p => diracDist (f p)

def informed (b right : Bool) (f : Fin 3 → Bool) : ℝ :=
  value (through (channel f) (reward b right false)) (through (channel f) (reward b right true))

private theorem bits (b right : Bool) :
    readU b right = (fun p => decide (p = A)) ∧
    readLeft b right = (fun p => decide (p = B)) := by
  constructor <;> funext p <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [decide_eq_true_eq, readUIff, readLeftIff]

/-- All three values are computed from the two whole-line tests. -/
theorem values (b right : Bool) :
    value (reward b right false) (reward b right true) = -5 / 3 ∧
    informed b right (readU b right) = -2 ∧
    informed b right (readLeft b right) = -5 / 3 := by
  rw [(bits b right).1, (bits b right).2]
  norm_num [informed, channel, value, through, diracDist, Fintype.sum_bool,
    Fin.sum_univ_three, reward, successIff, A, B, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, max_def]

/-- The diagnosis pools strict opponents. The second reading never does. -/
theorem conflicts (b right : Bool) :
    ¬ noConflict (channel (readU b right)) (reward b right false) (reward b right true) ∧
    noConflict (channel (readLeft b right)) (reward b right false) (reward b right true) := by
  obtain ⟨all, past, help⟩ := values b right
  unfold informed at past help
  rw [← valueThroughEqIff, ← valueThroughEqIff, past, help, all]
  norm_num

def returns (b right : Bool) (policy : Fin 3 → Bool) : ℝ :=
  score (reward b right false) (reward b right true) policy

/-- A policy which cannot separate B from C is no better than waiting. -/
theorem pooled (b right : Bool) (policy : Fin 3 → Bool) (eqv : policy B = policy C) :
    returns b right policy ≤ -2 := by
  change policy 1 = policy 2 at eqv
  unfold returns score
  rw [Fin.sum_univ_three, eqv]
  cases policy 0 <;> cases policy 2 <;> norm_num [reward, successIff, A, B, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

def deploy (b right : Bool) (act : Dao.Core.LocalRegeneration.State → Bool) (p : Fin 3) : Bool :=
  act (atTwo b right (center p))

/-- All accessible tick-2 data are allowed, even with phase and first
damage supplied. The constant action witnesses that this bound is sharp. -/
theorem deadlineOptimum (b right : Bool) :
    (∀ act, Causal b 1 act → returns b right (deploy b right act) ≤ -2) ∧
    Causal b 1 (fun _ => false) ∧ returns b right (deploy b right (fun _ => false)) = -2 := by
  refine ⟨fun act h => pooled b right _ (sameAction b right act h), fun _ _ _ => rfl, ?_⟩
  norm_num [returns, deploy, score, Fin.sum_univ_three, reward, successIff, A, B, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

#print axioms values
#print axioms conflicts
#print axioms deadlineOptimum

end
end PlacementValue
