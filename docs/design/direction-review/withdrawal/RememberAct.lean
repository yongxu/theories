import RepeatedRead

/-!
An already present field of the archived controller can change the price.
Only a replay with B alone can end with normalOp in these rounds. A
single unrelated safe event destroys that inference.
-/

namespace RememberAct

open EncounterEntry PendingEntry ActingNames LaterNotice ReturnVisit LivingRecord GuidedVisit
open Dao.Core.LocalRegeneration RepeatedRead
open Retest (Input Mask both post)

def missed (st : ProcState) : Bool :=
  match st.lastAct with
  | .normalOp => true
  | _ => false

/-- A previous missed replay is already informative. Repeat that trial
while the line just advances. Do not treat this as restoring the line. -/
def resume (y : Joint) : Option (Mask × Joint) := do
  if missed y.1 then
    let z ← execStep y.1 (.actuate (event Retest.right))
    return (Retest.right.val, z, step y.2)
  consult false y

def history : Protocol := ⟨resume, fun y =>
  if missed y.1 then Retest.right.val else readLast 0 y⟩

def saved (x : Input) (y : Joint) :=
  coded x y ∧ missed y.1 = false

def trace (y : Joint) := able y.1 ∧
  (missed y.1 = true ∨ ∃ p, y.2 = shape Retest.right p)

theorem staysA (x : Input) (on : false ∈ x.val) :
    Stable history x 1 1 (saved x) where
  setup := by
    intro y ok
    have h := (litA false x on).setup y ok.1
    simp only [plain] at h
    simp [history, ok.2, h]
  step := by
    rintro ⟨st, book⟩ ⟨⟨ok, p, rfl⟩, no⟩ t
    let q := EncounterTrace.advance p t
    refine ⟨(post st true true, shape x (!q)),
      ⟨⟨readyNext ok true, !q, rfl⟩, rfl⟩, rfl, rfl, ?_⟩
    change missed st = false at no
    simp [history, resume, waitFor, no, quiet, immediate ok x _ _ on, q]

theorem staysB : Stable history Retest.right 6 1 trace where
  setup := by
    rintro ⟨st,b⟩ ⟨ok, h⟩
    refine ⟨ok, ?_⟩
    change missed st = true ∨ _ at h
    rcases h with yes | ⟨p,rfl⟩
    · simp [history, yes]
    · simp [history, readLast, quiet, last]
  step := by
    rintro ⟨st,b⟩ ⟨ok, h⟩ t
    change missed st = true ∨ (∃ p, b = shape Retest.right p) at h
    cases e : missed st
    · obtain ⟨p, rfl⟩ := h.resolve_left (by simp [e])
      refine ⟨(post st true false, shape both (!(EncounterTrace.advance p t))),
        ⟨readyNext ok false, Or.inl rfl⟩, rfl, rfl, ?_⟩
      simp [history, resume, waitFor, e, quiet, drift ok]
    · refine ⟨(post st true false, step (evolve b t)),
        ⟨readyNext ok false, Or.inl rfl⟩, rfl, rfl, ?_⟩
      have miss : decide (false ∈ Retest.right.val) = false := rfl
      by_cases time : st.stepsLeft = 0 <;>
        simp [history, resume, waitFor, e, act ok, time, miss]

/-- A safe unrelated request can set the very same last-action field.
A history rule that relies on uninterrupted replay will now answer B
even though the untouched line says both. -/
def interrupted : Option (Mask × Mask × Act) := do
  let y ← KeptAfterLoss.start .zeroTwo 7 5 false true false both
  let z ← execStep y.1 (.actuate worldSafeBase)
  let next := (z, step y.2)
  let (msg, following) ← history.run next
  return (readLast 0 next, msg, following.1.lastAct)

theorem fragile :
    interrupted = some (both.val, Retest.right.val, .normalOp) := by rfl

#print axioms staysA
#print axioms staysB
#print axioms fragile

end RememberAct
