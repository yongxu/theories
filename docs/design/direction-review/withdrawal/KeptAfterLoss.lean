import ReturnVisit

/-!
What survives a later withdrawal? A terminal answer must be determined
by the joint state itself, with no access to the list of earlier answers.
It concerns the original event under either possible single deletion.
The physical withdrawal controls power for *later* visits.
-/

namespace KeptAfterLoss

open EncounterEntry PendingEntry AfterLoss Relearned ActingNames LaterNotice
open Dao.Core.Observation LivingRecord ReturnVisit
open Retest (Input Mask left)

def cut (cancel : Bool) (st : ProcState) := if cancel then withdraw st else st

/-- Hook the two tests of the real installation to the old oscillator.
The cancellation, if requested, is effective *after* this event. -/
def start (p : Pair) (r s : Nat) (h cancel phase : Bool) (x : Input) : Option Joint := do
  let (st, live) ← Retest.recordAndAct p r s h x
  return (cut cancel st, imprint phase live)

def episode (p : Pair) (r s : Nat) (h cancel phase : Bool) (vs : List Visit) (x : Input) :=
  (start p r s h cancel phase x).bind (go vs)

/-- Every visitor gets the correct output. The *next* reader, who
receives no output from earlier visitors, must still be able to recover
the effect of either deletion. Also leave a complete fourth correction. -/
def handoff (p : Pair) (r s : Nat) (h cancel phase : Bool) (vs : List Visit) :=
  ∃ z : Input → Joint, ExactSummary (answer p r s h 1) z ∧
    ∀ x : Input, episode p r s h cancel phase vs x =
      some (List.replicate vs.length x.val, z x) ∧ Together (z x).1 fourth

theorem startEq (p : Pair) (r s : Nat) (h cancel phase : Bool) (x : Input) :
    start p r s h cancel phase x = some (cut cancel (common p r s h), shape x (!phase)) := by
  simp [start, Retest.sameVisit, written]

theorem reports (p : Pair) (r s : Nat) (h cancel phase : Bool) (vs : List Visit) :
    handoff p r s h cancel phase vs ↔
    preserves vs.length (starts (cut cancel (common p r s h)) (!phase) vs) := by
  have run (x : Input) : episode p r s h cancel phase vs x =
      starts (cut cancel (common p r s h)) (!phase) vs x := by rw [episode, startEq]; rfl
  unfold handoff
  simp only [Retest.sufficientIff, run]
  constructor
  · rintro ⟨z, distinguishes, works⟩
    letI : Nonempty Input := ⟨left⟩
    refine ⟨fun y => (Function.invFun z y).val, fun x =>
      ⟨z x, (works x).1, ?_, (works x).2⟩⟩
    exact congrArg Subtype.val (Function.leftInverse_invFun distinguishes x)
  · rintro ⟨read, works⟩
    let z := fun x => (works x).choose
    have check := fun x => (works x).choose_spec
    refine ⟨z, ?_, fun x => ⟨(check x).1, (check x).2.2⟩⟩
    intro x y same
    exact Subtype.ext ((check x).2.1.symm.trans ((congrArg read same).trans (check y).2.1))

def live (cancel : Bool) (v : Visit) :=
  v.connected = true ∧ (cancel = true → false ∈ v.source.val)

theorem supply (p : Pair) (r s : Nat) (h cancel : Bool) (v : Visit) :
    returns (cut cancel (common p r s h)) v = true ↔ live cancel v := by
  have same : (cut cancel (common p r s h)).installed =
      (finalState p r (s+1) h true cancel).installed := by cases cancel <;> rfl
  have ne : (cause p h == 1) = false := by cases p <;> cases h <;> rfl
  unfold returns ReturnVisit.passes live
  rw [same, effects, Bool.and_eq_true]
  apply and_congr Iff.rfl
  cases cancel
  · obtain ⟨i, mem⟩ := v.source.property
    cases i <;> simp [event, ne, mem]
  · simp [event, ne]

/-- A necessary and sufficient condition in the initial resources of
the *same* overwrite, loss, discovery, repair and local handoff. -/
theorem threshold (p : Pair) (r s : Nat) (h cancel phase : Bool) (vs : List Visit) :
    handoff p r s h cancel phase vs ↔
      (∀ v ∈ vs, live cancel v) ∧
      27 + trialBill h + vs.length ≤ r + 29 ∧ 18 + vs.length ≤ s + 15 := by
  let st := cut cancel (common p r s h)
  have empty : st.queue = [] := by cases cancel <;> rfl
  have clear : st.pending = none := by cases cancel <;> rfl
  have money : st.reserve + 18 + trialBill h = r + 29 := by
    cases cancel <;> cases p <;> cases h <;> rfl
  have time : st.stepsLeft = s + 1 := by cases cancel <;> rfl
  rw [reports, criterion _ st _ empty clear]
  apply and_congr
  · exact forall_congr' fun v => forall_congr' fun _ => supply p r s h cancel v
  · omega

/-- The final report can be recovered by a fixed local read, even
after further silent line ticks. No earlier receipt goes to this reader. -/
theorem localAnswer (p : Pair) (r s : Nat) (h cancel phase : Bool) (vs : List Visit)
    (ok : handoff p r s h cancel phase vs) (x : Input) (lag : Nat) :
    (episode p r s h cancel phase vs x).map (fun t => readLast lag t.2) = some x.val := by
  let st := cut cancel (common p r s h)
  have time : st.stepsLeft = s + 1 := by cases cancel <;> rfl
  obtain ⟨on, _, enough⟩ := (threshold p r s h cancel phase vs).mp ok
  have sends : ∀ v ∈ vs, returns st v = true := fun v mem =>
    (supply p r s h cancel v).mpr (on v mem)
  obtain ⟨z, run, yes⟩ := localRead vs st (!phase) lag x sends (by omega)
  rw [episode, startEq]
  change (starts st (!phase) vs x).map _ = _
  rw [run]
  exact congrArg some yes

def one (u : Input) (wire : Bool) : Visit := ⟨0, u, wire⟩

/-- Merely cutting the return does not affect the first payment, report,
processor, or fourth admission. But the second person no longer obtains
the right record. Both runs here include the fourth person's operations. -/
def replay (wire : Bool) (u : Input) (r : Nat) :
    Option (List Mask × Nat × Nat × Option (Act × Nat × Nat)) := do
  let (answers, st, _) ← episode .zeroTwo r 5 false true false
    [one u wire, one left true] Retest.both
  let outcome := (runOps st (accept fourth)).map fun z => (z.lastAct, z.reserve, z.stepsLeft)
  return (answers, st.reserve, st.stepsLeft, outcome)

theorem divergence :
    replay true left 6 = some ([Retest.both.val, Retest.both.val], 9, 4, some (.protect,5,0)) ∧
    replay false left 6 = some ([Retest.both.val, left.val], 9, 4, some (.protect,5,0)) ∧
    replay true Retest.right 6 = some ([Retest.both.val, left.val], 4, 4, none) ∧
    replay true Retest.right 11 = some ([Retest.both.val, left.val], 9, 4, some (.protect,5,0)) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms startEq
#print axioms reports
#print axioms supply
#print axioms threshold
#print axioms localAnswer
#print axioms divergence

end KeptAfterLoss
