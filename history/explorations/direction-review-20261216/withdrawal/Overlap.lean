import PendingEntry
import Dao.Core.Continuation

/-!
Local audit. The two histories below have the SAME submissions. The second
query is PendingEntry.combined, not the narrow query in PendingEntry.order.
The old observer sees termination/failure and the entire remaining state
except the installed list. It may use the old commands for any finite time.
Deleting the latest installed rule is a new, external intervention.
-/

namespace Overlap

open EncounterEntry Dao.Core.Continuation

def step (s : Option ProcState) (a : ProcOp) := s.bind (fun x => execStep x a)

def readout (s : Option ProcState) := s.map (fun x => {x with installed := []})

def ask (target s : Option ProcState) : Prop := readout s = target

/-- Relate the two outcomes, including failures. All other fields coincide. -/
inductive Agree : Option ProcState → Option ProcState → Prop where
  | failed : Agree none none
  | live {ph i j q p f r t d a}
      (h : ∀ w, matchesInstalled i w = matchesInstalled j w) :
      Agree (some ⟨ph,i,q,p,f,r,t,d,a⟩) (some ⟨ph,j,q,p,f,r,t,d,a⟩)

theorem closed (s t : Option ProcState) (rel : Agree s t) (op : ProcOp) :
    Agree (step s op) (step t op) := by
  cases rel with
  | failed => exact .failed
  | @live ph i j q p f r t d a h =>
    have add (x : InstalledRule) (w : World) :
        matchesInstalled (x :: i) w = matchesInstalled (x :: j) w := by
      simp only [matchesInstalled, h]
    cases op with
    | submit u =>
      simp only [step, Option.bind, execStep, openGate]
      split <;> first | exact .failed | exact .live h
    | verifyHead o =>
      simp only [step, Option.bind, execStep]
      repeat' first | exact .failed | exact .live h | split
    | applyRevision deliver =>
      cases deliver <;> cases p <;> simp only [step, Option.bind, execStep]
      all_goals repeat' first | exact .failed | exact .live h | exact .live (add _) | split
    | actuate w =>
      simp only [step, Option.bind, execStep, policyAct, h]
      split <;> first | exact .failed | exact .live h

theorem allChecks {s t} (h : Agree s t) : Same step ask s t :=
  sameOfClosed Agree (by intro x y z target; cases z <;> exact Iff.rfl) closed s t h

theorem replay (s : ProcState) (ops : List ProcOp) :
    ops.foldl step (some s) = runOps s ops := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    change ops.foldl step (execStep s op) = _
    rw [runOps]
    cases execStep s op with
    | none =>
      change ops.foldl step none = none
      clear ih
      induction ops with
      | nil => rfl
      | cons _ _ h => exact h
    | some m => exact ih m

/-- The two orders differ at operations four and five alone. -/
def history (early : Bool) : List ProcOp :=
  PendingEntry.checkedFirst ++ [.submit PendingEntry.combined] ++
    (if early then [.applyRevision true, .verifyHead canonicalObserver]
     else [.verifyHead canonicalObserver, .applyRevision true]) ++
    [.applyRevision true, .actuate worldRisk2]

def result (r n : Nat) (early : Bool) : ProcState :=
  { initResolved (r + 6) (n + 1) with
    installed := PendingEntry.install PendingEntry.combined ::
      (if early then [PendingEntry.install entrant1Sub] else [])
    lastAct := .protect, drawTotal := 7 }

theorem reached (r n : Nat) (early : Bool) :
    runOps (initResolved (r+13) (n+8)) (history early) = some (result r n early) := by
  cases early <;> rfl

theorem agreement (r n : Nat) :
    Agree (some (result r n true)) (some (result r n false)) := by
  apply Agree.live
  intro w
  cases a : w.channels 0 <;> cases b : w.channels 1 <;>
    simp [matchesInstalled, PendingEntry.install, PendingEntry.combined,
      entrant1Sub, entrant2Sub, worldRisk1, worldRisk2, a, b, boolEq]

/-- Agreement after every original sequence, including all its prefixes
when each prefix is taken as the input. Budgets can be arbitrarily large. -/
theorem indistinguishable (r n : Nat) (ops : List ProcOp) :
    readout (runOps (result r n true) ops) = readout (runOps (result r n false) ops) := by
  rw [← replay, ← replay]
  exact (allChecks (agreement r n) (ops, readout (ops.foldl step
    (some (result r n false))))).mpr rfl

/-- A hypothetical removal of the most recently installed rule. This
does not implement authorization, a provenance audit, or a cost model. -/
def undo (s : ProcState) : ProcState := {s with installed := s.installed.tail}

def probe (s : ProcState) := (execStep (undo s) (.actuate worldRisk1)).map
  (fun u => (u.lastAct, u.reserve))

theorem separated (r n : Nat) :
    probe (result r n true) = some (.protect, r+5) ∧
    probe (result r n false) = some (.normalOp, r) := by
  exact ⟨rfl, rfl⟩

#print axioms reached
#print axioms indistinguishable
#print axioms separated
end Overlap
