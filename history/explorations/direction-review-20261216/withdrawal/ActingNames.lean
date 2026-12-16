import Revocable
import Relearned

/-!
Bridge the abstract alphabet result to the actual learned installation.
false names the repaired contribution, true names the earlier surviving
one. These are slots of this episode, not authenticated personal identities.
In a protected event, the message must support counterfactual re-evaluation
of that event, without retaining the raw input as side information.
-/

namespace ActingNames

open EncounterEntry PendingEntry AfterLoss Relearned Revocable Dao.Core.Observation

/-- The two slots can each be active, or both. The environment lights
all the candidate channels together when it wants the learned one.
This construction does not use the hidden selector h. -/
def event (x : fired Bool) : World :=
  ⟨true, true, fun i => decide ((i == 1) ∈ x.val)⟩

/-- Remove index one before zero so indices refer to the original list. -/
def omitNames (d : Finset Bool) (st : ProcState) :=
  let z := if true ∈ d then withdraw st else st
  if false ∈ d then Overlap.undo z else z

theorem second (p : Pair) (r s : Nat) (h : Bool) (st : ProcState)
    (same : st.installed = (finished p r s h true).installed)
    (d : Finset Bool) (x : fired Bool) :
    matchesInstalled (omitNames d st).installed (event x) = true ↔ ¬ x.val ⊆ d := by
  have a : (install (proposal p r s h true)).query (event x) = decide (false ∈ x.val) := by
    change (proposal p r s h true).query _ = _
    rw [shape]
    cases p <;> cases h <;> rfl
  have ta : (install (proposal p r s h true)).triggerVal = true := by
    cases p <;> cases h <;> rfl
  have b : (install entrant2Sub).query (event x) = decide (true ∈ x.val) := rfl
  have tb : (install entrant2Sub).triggerVal = true := rfl
  have sub : x.val ⊆ d ↔ (false ∈ x.val → false ∈ d) ∧ (true ∈ x.val → true ∈ d) :=
    ⟨fun z => ⟨fun h => z h, fun h => z h⟩, fun z i => by cases i; exact z.1; exact z.2⟩
  rw [sub]
  by_cases l : false ∈ d <;> by_cases m : true ∈ d <;>
    simp only [omitNames, if_pos, if_neg, l, m, not_false_eq_true,
      Overlap.undo, withdraw, same, finished, List.eraseIdx_cons_succ,
      List.eraseIdx_cons_zero, List.tail_cons, matchesInstalled, a, ta, b, tb] <;>
    by_cases u : false ∈ x.val <;> by_cases v : true ∈ x.val <;>
    simp [boolEq, u, v]

/-- All three profiles reach the same protected state. The first command
uses the real storage and actuator in the learning run. -/
def firstAct (p : Pair) (r s : Nat) (h : Bool) (x : fired Bool) : Option ProcState := do
  let st ← patch p (r+15) (s+5) h true
  execStep st (.actuate (event x))

def common (p : Pair) (r s : Nat) (h : Bool) : ProcState :=
  let z := finished p r (s+1) h true
  { z with
    reserve := z.reserve - 1
    lastAct := .protect
    stepsLeft := s+1
    drawTotal := z.drawTotal + 1 }

theorem reached (p : Pair) (r s : Nat) (h : Bool) (x : fired Bool) :
    firstAct p r s h x = some (common p r s h) := by
  let z := finished p r (s+1) h true
  have sub : ¬ x.val ⊆ ∅ := by
    obtain ⟨i, hi⟩ := x.property
    exact fun e => Finset.notMem_empty i (e hi)
  have hit := (second p r (s+1) h z rfl ∅ x).mpr sub
  have acts : policyAct z (event x) = .protect := by
    change matchesInstalled z.installed (event x) = true at hit
    unfold policyAct
    rw [hit]
    rfl
  unfold firstAct
  rw [show patch p (r+15) (s+5) h true = some z from (Relearned.installed p r (s+1) h true).1]
  change execStep z (.actuate (event x)) = some (common p r s h)
  have time : natLeBool 1 z.stepsLeft = true := rfl
  simp only [execStep, time, acts]
  rfl

def answer (p : Pair) (r s : Nat) (h : Bool) (k : ℕ)
    (d : Subtype (within (I := Bool) k)) (x : fired Bool) : Prop :=
  ((firstAct p r s h x).bind (fun st => execStep (omitNames d.val st)
    (.actuate (event x)))).map ProcState.lastAct = some .protect

theorem reads (p : Pair) (r s : Nat) (h : Bool) (k : ℕ) :
    answer p r s h k = survives (within k) (fun x : fired Bool => x.val) := by
  funext d x
  apply propext
  unfold answer
  rw [reached]
  let st := omitNames d.val (common p r s h)
  have time : natLeBool 1 st.stepsLeft = true := by
    unfold st omitNames
    split <;> split <;> rfl
  change (execStep st (.actuate (event x))).map _ = _ ↔ _
  refine Iff.trans ?_ (second p r (s+1) h (common p r s h) rfl d.val x)
  change _ ↔ matchesInstalled st.installed (event x) = true
  have good : publicRead (event x) = true := rfl
  simp only [execStep, time, policyAct, good]
  cases matchesInstalled st.installed (event x) <;> simp

/-- This counts messages, not steps or fuel. The state after the first
actuation is the same for all three cases, even including its private list. -/
theorem three (p : Pair) (r s : Nat) (h : Bool) (M : Type) [Fintype M] :
    (∃ say : fired Bool → M, ExactSummary (answer p r s h 1) say) ↔
      3 ≤ Fintype.card M := by
  rw [reads]
  exact (Revocable.price (I := Bool) 1 M).trans (by rw [Fintype.card_bool, one 2 (by decide)])

#print axioms second
#print axioms reached
#print axioms reads
#print axioms three

end ActingNames
