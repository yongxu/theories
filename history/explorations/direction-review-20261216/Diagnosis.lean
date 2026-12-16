import JointTrigger

/-!
An experiment on JointTrigger at 8170651bc5. The prefix, including acquisition,
is held fixed. Only future visits may change. Each compared future law is fixed within its continuation. A request is either a common
processor command or a row to be resolved by the current environment.
The choice of a command cannot directly read the hidden field.
-/
namespace Diagnosis

open EncounterEntry JointTrigger PendingEntry

abbrev Request := Sum ProcOp Row

def resolve (g : Outcome) : Request → ProcOp
  | .inl op => op
  | .inr xs => .actuate (event g xs)

def Same (s : ProcState) (f g : Outcome) :=
  ∀ qs : List Request, runOps s (qs.map (resolve f)) = runOps s (qs.map (resolve g))

/-- Generalize the preserved coverage argument of ProtectAfterLoss.permanent
    from a pair of single signals to any two laws on rows. -/
theorem hidden {s : ProcState} {f g : Outcome}
    (cover : ∀ xs, f xs ≠ g xs → ∀ k : Outcome,
      AfterLoss.label s (event k xs) = true) : Same s f g := by
  intro qs
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    have e : execStep s (resolve f q) = execStep s (resolve g q) := by
      cases q with
      | inl => rfl
      | inr xs =>
        by_cases a : f xs = g xs
        · simp only [resolve, event, a]
        have prot (k : Outcome) : policyAct s (event k xs) = .protect := by
          change (match AfterLoss.label s (event k xs) with
            | true => Act.protect | false => Act.normalOp) = _
          rw [cover xs a k]
        simp only [resolve, execStep, prot, actDraw]
    simp only [List.map_cons, runOps, e]
    cases step : execStep s (resolve g q) with
    | none => rfl
    | some z =>
      have reach : ReachableProc s [resolve g q] z := .cons step (.nil _)
      exact ih (fun xs a k => (reachable_preserves_phase_and_installed_mono reach).2
        _ (cover xs a k))

/-- Use the actual paid installation. Increasing the time allowance changes
    no earlier action. It does not add reserves. -/
def ready (n : Nat) : ProcState := { (united field 3).getD start with stepsLeft := n + 1 }

set_option maxHeartbeats 600000 in
theorem reached (n : Nat) :
    united field (n + 3) = some (ready n) ∧
    (ready n).reserve = 8 ∧ (ready n).stepsLeft = n + 1 := by
  refine ⟨?_, rfl, rfl⟩
  unfold united residual covered equipped
  rw [Nat.add_comm 11, AfterLoss.installed .zeroTwo 17 (n+10) false]
  rfl

theorem decision (n : Nat) (k : Outcome) (xs : Row) :
    policyAct (ready n) (event k xs) = (bif field xs then .protect else .normalOp) := by
  let s := AfterLoss.restored .zeroTwo 17 10 false
  let a := {s with installed := install ProtectAfterLoss.fourth :: s.installed}
  let t := report [5,6] (event field [5,6])
  change policyAct {a with installed := install t :: a.installed} (event k xs) = _
  have add (z : ProcState) (u : Submission) (yes : u.query u.probeRisk = true) :
      policyAct {z with installed := install u :: z.installed} (event k xs) =
        bif u.query (event k xs) then .protect else policyAct z (event k xs) := by
    simp only [policyAct, event, publicRead, matchesInstalled, install, yes]
    cases u.query ⟨true, k xs, signals xs⟩ <;> rfl
  rw [add a t rfl, add s ProtectAfterLoss.fourth rfl]
  unfold s
  rw [AfterLoss.transfer]
  simp only [t, report, List.all_cons, List.all_nil, Bool.and_true, event,
    ProtectAfterLoss.fourth, policyAct, publicRead, AfterLoss.intact, matchesInstalled,
    install, entrant2Sub, worldRisk2, AfterLoss.first, AfterLoss.scene, AfterLoss.alone,
    AfterLoss.cause, AfterLoss.Pair.left, field, Bool.false_eq_true, if_false]
  cases signals xs 0 <;> cases signals xs 1 <;> cases signals xs 4 <;>
    cases signals xs 5 <;> cases signals xs 6 <;> rfl

/-- Future laws may violate earlier observations. Precisely the previously
    unprotected rows must still agree for internal tests to be silent. -/
theorem scope (n : Nat) (f g : Outcome) :
    Same (ready n) f g ↔ ∀ xs, field xs = false → f xs = g xs := by
  constructor
  · intro same xs openRow
    have e := congrArg (Option.map (fun s => s.drawTotal)) (same [.inr xs])
    have time : natLeBool 1 (ready n).stepsLeft = true := rfl
    simp only [List.map_cons, List.map_nil, resolve, runOps, execStep, time, decision,
      openRow, cond_false, actDraw, Option.map, Option.some.injEq] at e
    simp only [event] at e
    cases a : f xs <;> cases b : g xs <;> first | rfl | simp [a,b] at e
  · intro agree
    apply hidden
    intro xs diff k
    have h : field xs = true := by
      cases a : field xs
      · exact False.elim (diff (agree xs a))
      · rfl
    have p := decision n k xs
    rw [h] at p
    change (match AfterLoss.label (ready n) (event k xs) with
      | true => Act.protect | false => Act.normalOp) = Act.protect at p
    cases a : AfterLoss.label (ready n) (event k xs) <;> simp [a] at p ⊢

/-- Only the joint danger disappears after the paid installation. -/
def eased (xs : Row) : Bool := signals xs 0 || signals xs 1 || signals xs 4

theorem missedChange (n : Nat) :
    field [5,6] = true ∧ eased [5,6] = false ∧
    united field (n + 3) = some (ready n) ∧ Same (ready n) field eased := by
  refine ⟨rfl,rfl,(reached n).1,(scope n field eased).mpr ?_⟩
  intro xs h
  change (eased xs || (signals xs 5 && signals xs 6)) = false at h
  rw [show field xs = false from h]
  cases t : eased xs <;> simp [t] at h ⊢

/-- The current processor's receipt omits the answer on this row,
    even though the step was executed and paid. The same return value can
    also arise when there is no time to act. -/
theorem absent (k : Outcome) :
    sample k (ready 0) [5,6] = none ∧
    (execStep (ready 0) (.actuate (event k [5,6]))).map
      (fun z => (z.lastAct, z.reserve, z.stepsLeft)) = some (.protect,7,0) ∧
    sample k {ready 0 with stepsLeft := 0} [5,6] = none ∧
    execStep {ready 0 with stepsLeft := 0} (.actuate (event k [5,6])) = none :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- A separate observer at a reachable earlier stage, after accepting the
    report on 4, but without the joint rule. The prefix is fixed. This is
    one NEW contact under k, not reuse of an earlier bill. No assumption
    that a second participant, channel or permission is freely available. -/
def witness (k : Outcome) : Option (Bool × Nat × Nat) := do
  let s ← covered field 3
  let (hit,z) ← sample k s [5,6]
  return (hit, z.reserve, z.stepsLeft)

theorem fresh (k : Outcome) :
    (covered field 3).map (fun z => (z.reserve, z.stepsLeft)) = some (19,7) ∧
    witness k = some (k [5,6], (bif k [5,6] then 13 else 18), 6) := by
  refine ⟨rfl, ?_⟩
  unfold witness sample event
  cases k [5,6] <;> rfl

/-- The new evidence settles one judgment. It need not identify the
    full law and does not retract a rule from the first processor. -/
theorem reviewOne (n : Nat) (f g : Outcome) :
    Same (ready n) f g ∧ witness f = witness g ↔
    (∀ xs, field xs = false → f xs = g xs) ∧ f [5,6] = g [5,6] := by
  rw [scope, (fresh f).2, (fresh g).2]
  simp only [Option.some.injEq, Prod.mk.injEq]
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · rintro ⟨a,b⟩
    rw [b]
    exact ⟨a,rfl,rfl,True.intro⟩

/-- Even among increasing future laws, the new reading does not
    revalidate the other participant's original report on 4. -/
theorem fourthStillHidden (n : Nat) :
    Increasing field ∧ Increasing withoutFour ∧
    field [4] = true ∧ withoutFour [4] = false ∧
    Same (ready n) field withoutFour ∧ witness field = witness withoutFour := by
  refine ⟨monotone, limits.1, rfl, rfl, (reviewOne n field withoutFour).mpr ⟨?_,rfl⟩⟩
  intro xs h
  simp only [field, withoutFour, Bool.or_eq_false_iff] at h ⊢
  simp [h.1.1, h.1.2, h.2]

#print axioms hidden
#print axioms reached
#print axioms decision
#print axioms scope
#print axioms missedChange
#print axioms absent
#print axioms fresh
#print axioms reviewOne
#print axioms fourthStillHidden
end Diagnosis
