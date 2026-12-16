import CorrectionMenu
import Funded

/-!
The issuer of an outcome may use the full physical state. The decision
tree cannot. The same transition supplies the receipt, the changed
physical state and every wallet used at its successor. No independent
predicate "can afford the next revision" is supplied.
-/

namespace Correction.Paid

structure State (X J : Type) where
  body : X
  cash : J → Int

structure Change (X J O : Type) where
  body : X
  receipt : O
  protectedCash : J → Nat
  entries : J → List Int

variable {X J O A : Type}

/-- A missing offer also models lack of authority. An offer may depend on
the previous rule, the physical environment and all current balances. -/
abbrev Law (X J O A : Type) := State X J → A → Option (Change X J O)

def paidFor (s : State X J) (c : Change X J O) : Prop :=
  ∀ j, Funded.clears (c.entries j) (s.cash j - c.protectedCash j)

def post (s : State X J) (c : Change X J O) : State X J :=
  ⟨c.body, fun j => s.cash j + (c.entries j).sum⟩

variable [Fintype J]

def test (s : State X J) (c : Change X J O) : Bool :=
  decide (∀ j, Funded.check (c.entries j) (s.cash j - c.protectedCash j) = true)

theorem testIff (s : State X J) (c : Change X J O) :
    test s c = true ↔ paidFor s c := by
  simp only [test, decide_eq_true_eq, Funded.fromPrice, paidFor]

variable (law : Law X J O A)

def run (s : State X J) (a : A) : Option (O × State X J) := do
  let c ← law s a
  if test s c then some (c.receipt, post s c) else none

theorem runIff (s : State X J) (a : A) (z : O × State X J) :
    run law s a = some z ↔
      ∃ c, law s a = some c ∧ paidFor s c ∧ (c.receipt, post s c) = z := by
  cases l : law s a with
  | none => simp [run, l]
  | some c =>
    by_cases ok : paidFor s c
    · simp [run, l, (testIff ..).mpr ok, ok]
    · have fail := Bool.eq_false_iff.mpr (mt (testIff s c).mp ok)
      simp [run, l, fail, ok]

#print axioms testIff
#print axioms runIff
end Correction.Paid
