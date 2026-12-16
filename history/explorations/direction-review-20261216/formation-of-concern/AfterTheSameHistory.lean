import DuplicateProduction
import AnActionAndItsRemainder

/-! Change only the treatment of a duplicate. On the actual common
preparation this changes the need for information about the pending call. -/
set_option autoImplicit false
namespace Concern.Arrangements
open Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures
open JointDecision.Attempts.Futures.Handoff Shared Four Four.Local
open JointDecision.Attempts.Futures.Handoff.Shared.Pending
set_option maxRecDepth 4096
variable {G : Type*} [Group G] [DecidableEq G]

def involutiveLeft : Rule G := fun _ p => decide (p.1*p.1 = 1)

theorem follow_append (F : Rule G) (s : State G) (l k : Script G) :
    follow (applyRule F) s (l ++ k) =
      follow (applyRule F) (follow (applyRule F) s l) k := by
  induction l generalizing s with
  | nil => rfl
  | cons p l ih => rw [List.cons_append, follow, follow, ih]

theorem sameEnd (F : Rule G) {s : State G} {l : Script G}
    (matchFilm : film F s l = film old s l) :
    follow (applyRule F) s l = run s l := by
  rw [← original]
  induction l generalizing s with
  | nil => rfl
  | cons p l ih =>
    rw [film, film, List.cons.injEq] at matchFilm
    rw [follow, follow, matchFilm.1]
    exact ih (matchFilm.1 ▸ matchFilm.2)

/-- Same histories even when the untouched remainder is shown.
Both include the original two-item start, not just the last six hits. -/
theorem matchesHistory (j : Bool) :
    film involutiveLeft source (before j) = film old source (before j) ∧
    film involutiveLeft source (before j ++ remaining j) =
      film old source (before j ++ remaining j) := by
  cases j <;> decide

def intervene (ask : Bool) : Script M :=
  if ask then [(key 4,u),(b,g)] else []

def success (law : Rule M) (spent ask : Bool) :=
  u ∈ follow (applyRule law) source (before spent ++ intervene ask ++ remaining spent)

/-- Link the scripted intervention to the existing authorized caller's
actual two attempts. No learner is claimed to have selected this script. -/
theorem originalQuestion (spent ask : Bool) : success old spent ask ↔ met spent ask := by
  unfold success
  rw [original, Composite.append, Composite.append]
  change u ∈ run (run (now spent) (intervene ask)) (remaining spent) ↔ _
  obtain ⟨x, initial, _⟩ := (used spent).1
  obtain ⟨eq, calls, _⟩ := (used spent).2 x initial
  rw [eq] at calls
  cases ask <;> simp only [met, Shared.Pending.after, finish, calls, intervene, Bool.false_eq_true,
    ↓reduceIte, run]

/-- Only one bit of the rule can influence this material outcome once
the previous film is fixed. The probe misses, then the target is new.
Only the pending call after an early question can repeat it. -/
theorem result (law : Rule M) (spent ask : Bool)
    (same : film law source (before spent) = film old source (before spent)) :
    success law spent ask ↔
      ask = spent ∨ (ask = true ∧ law (insert u (now false)) (b,g) = true) := by
  unfold success
  rw [follow_append, follow_append, sameEnd _ same]
  change u ∈ follow (applyRule law)
    (follow (applyRule law) (now spent) (intervene ask)) (remaining spent) ↔ _
  have missing (j : Bool) : u ∉ now j := (stillMissing j).1
  have hits (j : Bool) : enabled (now j) b g := by cases j <;> decide
  have prod : b*g = u := by decide
  have hit2 : enabled (insert u (now false)) b g := by decide
  have off (j : Bool) : ¬ enabled (now j) (key 4) u := fun h => missing j h.2.1
  have test (j : Bool) : applyRule law (now j) (key 4,u) = now j := by
    simp [applyRule, off, step]
  have add (j : Bool) : applyRule law (now j) (b,g) = insert u (now j) := by
    simp [applyRule, hits, step, prod, missing, Composite.flip]
  cases spent <;> cases ask <;>
    simp only [intervene, order.2.2.1, order.2.2.2.1, Bool.false_eq_true, ↓reduceIte,
      follow, test, add, missing, mem_insert_self,
      Bool.true_eq_false, or_false, false_and, true_and, true_or, false_or]
  rw [applyRule]
  cases law (insert u (now false)) (b,g) <;> simp [prod, hit2, step, Composite.flip]

/-- An exact guarantee with a single blind decision for both histories.
The policy must ask; whether this suffices is a property of the law. -/
theorem commonChoice (law : Rule M)
    (same : ∀ j, film law source (before j) = film old source (before j)) :
    (∃ ask, ∀ spent, success law spent ask) ↔
      law (insert u (now false)) (b,g) = true := by
  simp only [Bool.exists_bool, Bool.forall_bool, result law _ _ (same _)]
  simp

theorem difference :
    (¬∃ ask, ∀ spent, success old spent ask) ∧
    (∀ spent, success involutiveLeft spent true) := by
  constructor
  · rw [commonChoice old (fun _ => rfl)]
    decide
  · intro j
    exact (result _ _ _ (matchesHistory j).1).mpr (Or.inr ⟨rfl, by decide⟩)

end Concern.Arrangements
