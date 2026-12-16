import TwoReadings
import JointPracticeContinuation

/-!
The same roster both selects voters on a new admission and changes through
that admission. Test the very same practice and ballots at two reachable
points of the archived protocol. The voting rule and eligible pool are given.
-/
namespace Admission
open JointPracticeContinuation TwoReadings

/-- Preserve failure of the whole attempted word, as in the original run. -/
def play (s : Option State) (a : Event) : Option State := s.bind fun t => step t a
def succeeds (_ : Unit) (s : Option State) : Prop := s.isSome = true

theorem agrees (s : State) (w : List Event) :
    w.foldl play (some s) = run s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    change w.foldl play (step s a) = (step s a).bind (fun t => run t w)
    cases step s a with
    | some u => exact ih u
    | none =>
      change w.foldl play none = none
      clear ih
      induction w with
      | nil => rfl
      | cons _ _ h => exact h

def admit (i : Nat) (yes : List Nat) : Event :=
  .organizational (.enroll i ⟨yes, [], 14⟩)
def train (i : Nat) (yes : List Nat) := practice 0 i ++ [admit i yes]

def originalVote := after initial (practice 0 1)
def earlier := train 2 [0]
def ready := after initial (earlier ++ practice 0 1)
def accepted := after ready [admit 1 [0,2]]
def respond := [Event.attempt 3 false, .respond 1]

/-- Training has already succeeded at the fork. Admission changes whose
response is usable without changing the method. The first reviewer may leave. -/
theorem whoseVoice :
    run initial (practice 0 1) = some originalVote ∧
    originalVote.org.roster = [0] ∧ OrganizationalRuleInheritance.voters originalVote.org [0,2] = [0] ∧
    run initial (earlier ++ practice 0 1) = some ready ∧
    OrganizationalRuleInheritance.voters ready.org [0,2] = [0,2] ∧
    ready.org.roster = [0,2] ∧ methodAt ready 1 = true ∧
    step ready (admit 1 [0]) = none ∧
    step ready (admit 1 [0,2]) = some accepted ∧
    accepted.org.roster = [0,2,1] ∧ accepted.methods = ready.methods ∧
    run ready respond = none ∧ (run accepted respond).isSome = true ∧
    (run accepted (.organizational (.handoff [1,2,3]) :: respond)).isSome = true := by
  decide

/-- From the original start even the full resulting state is the same.
The earlier admission of 2 makes the two procedures distinguishable. -/
theorem sameHere :
    let u := train 1 [0]
    let v := train 1 [0,2]
    run initial u = some first ∧ run initial v = some first ∧
    asRecord play succeeds (some initial) u v ∧
    ¬ asRule play succeeds (some initial) u v := by
  intro u v
  have hu : run initial u = some first := rfl
  have hv : run initial v = some first := rfl
  refine ⟨hu, hv, ?_, ?_⟩
  · unfold asRecord
    rw [agrees, agrees, hu, hv]
    exact fun _ => Iff.rfl
  · intro h
    have e := h earlier ([], ())
    change (false = true ↔ true = true) at e
    exact Bool.false_ne_true (e.mpr rfl)

/-- Applying the identical word to its own result fails at readmission,
although practice can be repeated and the ballot still has enough votes.
The newly admitted reviewer can instead make a different practice possible. -/
theorem again :
    run initial firstHistory = some first ∧
    run first (practice 0 1) = some (after first (practice 0 1)) ∧
    OrganizationalRuleInheritance.governance (after first (practice 0 1)).org ballot = true ∧
    run first firstHistory = none ∧
    run initial secondHistory = none ∧
    run first secondHistory = some second ∧
    run second continuationHistory = some continued :=
  ⟨first_history_enacts_revision.1, by decide, by decide, by decide, by decide,
    acquired_participation_forms_next_review.1, continuation_without_first_reviewer.1⟩

#print axioms again
#print axioms agrees
#print axioms whoseVoice
#print axioms sameHere
end Admission
