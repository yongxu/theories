import AfterLoss
import Overlap

/-!
A repair can silently carry forward a rule that will later be withdrawn.

Use AfterLoss.replay itself.  The alternative submits the same learned
question on an input with the old channel muted. The two examples and
the verifier are unchanged.  The new operation is withdrawal of the
second entry in a two-entry installation list, NOT deletion of every
occurrence of its logic.  No hazard or hidden selector is read by the edit.
-/

namespace Relearned

open EncounterEntry PendingEntry AfterLoss

def mute (w : World) : World :=
  { w with channels := fun i => if i = 1 then false else w.channels i }

def unionRule (a : World → Bool) (w : World) := w.channels 1 || a w

/-- A precise scope for the proposed edit. -/
theorem isolateIff (a : World → Bool) :
    (∀ w, unionRule a (mute w) = a w) ↔ ∀ w, a (mute w) = a w := by
  simp [unionRule, mute]

/-- Even the entire combined function need not identify the remainder. -/
theorem ambiguity :
    ¬ ∃ f : (World → Bool) → World → Bool, ∀ a, f (unionRule a) = a := by
  rintro ⟨f, all⟩
  have same : unionRule (fun _ => false) = unionRule (fun w => w.channels 1) := by
    funext w
    simp [unionRule]
  have eq := (all (fun _ => false)).symm.trans ((congrArg f same).trans (all _))
  exact Bool.noConfusion (congrFun eq worldRisk2)

/-- Only the query changes. The index of the discovered channel is not
passed to the transformer. Channel 1 is the given surviving rule. -/
def edit (split : Bool) (t : Submission) : Submission :=
  if split then { t with query := fun w => t.query (mute w) } else t

def patch (p : Pair) (r s : Nat) (h split : Bool) : Option ProcState := do
  let (st,t) ← AfterLoss.replay p r s h
  runOps st [.submit (edit split t), .verifyHead canonicalObserver, .applyRevision true]

def proposal (p : Pair) (r s : Nat) (h split : Bool) :=
  edit split (combine p (lastVisit p (r+15) (s+4) h) (cause p h))

def finished (p : Pair) (r s : Nat) (h split : Bool) :=
  { restored p r s h with
    installed := [install (proposal p r s h split), install entrant2Sub] }

theorem installed (p : Pair) (r s : Nat) (h split : Bool) :
    patch p (r+15) (s+4) h split = some (finished p r s h split) ∧
    verifyPasses canonicalObserver (proposal p r s h split) = true := by
  cases split
  · exact ⟨AfterLoss.installed p r s h, (learned p _ _ h).2.2⟩
  · unfold patch
    rw [(learned p _ _ h).2.1]
    cases p <;> cases h <;> exact ⟨rfl, rfl⟩

private theorem original (p : Pair) (h : Bool) (w : World) :
    originalRule p h w = unionRule (fun v => v.channels (cause p h)) w := by
  have risk : (first p h).query (first p h).probeRisk = true := by cases p <;> cases h <;> rfl
  unfold originalRule install
  rw [risk]
  change matchesInstalled [⟨fun x => x.channels 1, true⟩, ⟨fun x => x.channels (cause p h), true⟩] w = _
  simp only [matchesInstalled, unionRule]
  cases w.channels 1 <;> cases w.channels (cause p h) <;> rfl

theorem shape (p : Pair) (r s : Nat) (h split : Bool) (w : World) :
    (proposal p r s h split).query w =
      if split then w.channels (cause p h) else w.channels 1 || w.channels (cause p h) := by
  cases split
  · exact (AfterLoss.policy p _ _ h w).trans (original p h w)
  · have alone : ∀ v : World, (mute v).channels (cause p h) = v.channels (cause p h) := by
      intro v
      cases p <;> cases h <;> rfl
    exact (AfterLoss.policy p _ _ h (mute w)).trans
      ((original p h (mute w)).trans ((isolateIff _).mpr alone w))

private theorem trigger (p : Pair) (r s : Nat) (h split : Bool) :
    (install (proposal p r s h split)).triggerVal = true := by
  cases p <;> cases split <;> cases h <;> rfl

/-- For the intervention in this experiment the latest rule is the
learned one, and the next one is the surviving rule of the second visitor. -/
def withdraw (s : ProcState) := { s with installed := s.installed.eraseIdx 1 }

def finalState (p : Pair) (r s : Nat) (h split remove : Bool) :=
  if remove then withdraw (finished p r s h split) else finished p r s h split

theorem effects (p : Pair) (r s : Nat) (h split remove : Bool) (w : World) :
    matchesInstalled (finalState p r s h split remove).installed w =
      if split && remove then w.channels (cause p h)
      else w.channels 1 || w.channels (cause p h) := by
  have b : (install entrant2Sub).triggerVal = true := rfl
  have q : (install entrant2Sub).query w = w.channels 1 := rfl
  have a : (install (proposal p r s h split)).query w = _ := shape p r s h split w
  cases remove <;>
    simp only [finalState, withdraw, finished, Bool.false_eq_true, if_false, if_true,
      List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, matchesInstalled, trigger, a, b, q] <;>
    cases split <;> cases w.channels 1 <;> cases w.channels (cause p h) <;> rfl

/-- Ignoring installation lists, even arbitrary finite continuations of
the old program cannot distinguish the two successful repairs. -/
theorem oldOperations (p : Pair) (r s : Nat) (h : Bool) (ops : List ProcOp) :
    Overlap.readout (runOps (finished p r s h false) ops) =
    Overlap.readout (runOps (finished p r s h true) ops) := by
  have related : Overlap.Agree (some (finished p r s h false)) (some (finished p r s h true)) := by
    apply Overlap.Agree.live
    intro w
    exact (effects p r s h false false w).trans (effects p r s h true false w).symm
  rw [← Overlap.replay, ← Overlap.replay]
  exact (Overlap.allChecks related (ops, Overlap.readout (ops.foldl Overlap.step
    (some (finished p r s h true))))).mpr rfl

/-- Removing the old list entry leaves its effect in the unedited repair.
The edited repair keeps the recovered response even when both signals fire. -/
theorem removal (p : Pair) (r s : Nat) (h : Bool) :
    policyAct (withdraw (finished p r s h false)) worldRisk2 = .protect ∧
    policyAct (withdraw (finished p r s h true)) worldRisk2 = .normalOp ∧
    (∀ w, matchesInstalled (withdraw (finished p r s h true)).installed w =
      w.channels (cause p h)) := by
  refine ⟨?_, ?_, effects p r s h true true⟩ <;> cases p <;> cases h <;> rfl

#print axioms isolateIff
#print axioms ambiguity
#print axioms installed
#print axioms shape
#print axioms effects
#print axioms oldOperations
#print axioms removal

end Relearned
