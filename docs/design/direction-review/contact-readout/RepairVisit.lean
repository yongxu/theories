import AfterLoss

/-! A surviving record is read only after the loss. The two competing
repairs both pass the original verification. A new combination tests them. -/
namespace RepairVisit
open EncounterEntry AfterLoss

/-- A single ordinary, low-cost visit is used to charge the read. It is
an explicit cost convention, not a thermodynamic conversion. -/
def debit := ProcOp.actuate worldSafeBase

def paid := {lost 10 4 with reserve := 9, stepsLeft := 4, drawTotal := 15}

/-- No access to h or to a named pair when choosing the replacement.
The two surviving channels come from the receipts. true chooses the left. -/
def choose (xs : List Nat) (left : Bool) : Nat :=
  match xs with
  | [i,j] => if left then i else j
  | _ => 1

def offer (p : Pair) (left : Bool) :=
  combine p paid (choose (candidates p 10 4) left)

/-- Shared state reached from the same 24 units and 14 steps as AfterLoss.late. -/
theorem paidHistory (p : Pair) (h : Bool) :
    runOps (initResolved 24 14) (overwrite p h ++
      [.actuate worldSafeBase, .actuate (incident p), debit]) = some paid := by
  obtain ⟨_, _, start, safe, bad⟩ := history p 10 4 h
  refine runOps_append _ _ _ _ _ start ?_
  simp only [runOps, safe, bad]
  rfl

theorem choice (p : Pair) (left : Bool) :
    offer p left = combine p paid (cause p (!left)) := by
  rw [offer, (question p 10 4).1]
  cases left <;> rfl

theorem accepted (p : Pair) (left : Bool) :
    verifyPasses canonicalObserver (offer p left) = true := by
  rw [choice]
  exact (passes _ _ _ (by cases p <;> rfl) (by cases left <;> cases p <;> decide)).2

def revise (p : Pair) (left : Bool) :=
  [ProcOp.submit (offer p left), .verifyHead canonicalObserver, .applyRevision true]

def changed (p : Pair) (left : Bool) : ProcState :=
  {paid with reserve := 6, stepsLeft := 1, drawTotal := 18
             installed := PendingEntry.install (offer p left) :: paid.installed}

theorem installed (p : Pair) (left : Bool) :
    runOps paid (revise p left) = some (changed p left) := by
  cases p <;> cases left <;> rfl

/-- A correct reading recovers the decisions on every world, not just
the examples. The list itself is not the original list. -/
theorem transfer (p : Pair) (h : Bool) (w : World) :
    policyAct (changed p (!h)) w = policyAct (intact p h) w := by
  have eq : (changed p (!h)).installed = (restored p 0 0 h).installed := by
    cases p <;> cases h <;> rfl
  unfold policyAct
  rw [eq]
  exact AfterLoss.transfer p 0 0 h w

def outcome (p : Pair) (h left : Bool) :=
  (runOps paid (revise p left ++ [.actuate (newRisk p h)])).map
    (fun st => (st.lastAct, st.reserve, st.stepsLeft))

theorem finish (p : Pair) (h : Bool) :
    outcome p h (!h) = some (.protect, 5, 0) ∧
    outcome p h h = some (.normalOp, 0, 0) := by
  cases p <;> cases h <;> exact ⟨rfl, rfl⟩

theorem correctIff (p : Pair) (h left : Bool) :
    outcome p h left = some (.protect, 5, 0) ↔ left = !h := by
  by_cases he : left = !h
  · rw [he, (finish p h).1]; simp
  · have other : left = h := by cases h <;> cases left <;> simp_all
    rw [other, (finish p h).2]; cases h <;> simp

/-- A second paid visit would already close the old submission gate. -/
theorem noSecondRead (t : Submission) :
    (execStep paid debit).map (fun z => openGate z t) = some false := rfl

#print axioms paidHistory
#print axioms choice
#print axioms accepted
#print axioms installed
#print axioms transfer
#print axioms finish
#print axioms correctIff
#print axioms noSecondRead
end RepairVisit
