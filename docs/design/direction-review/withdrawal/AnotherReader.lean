import PatchControls

/-!
Can the next reader interpret the post-write observations differently?
A is impossible as an original event on the restricted pair B and AB.
Only the local observation reaches the reader. The choice of a safe or
dangerous replay belongs to the environment. The fourth correction is
executed separately after the terminal check.
-/

namespace AnotherReader

open EncounterEntry PendingEntry ActingNames ReturnVisit
open LaterNotice (fourth)
open GuidedVisit RepeatedRead RememberAct PatchChoice
open EncounterTrace EncounterRenewal
open Retest (Input Mask left both post signal)

/-- The two-event promise is shared, not the particular old event.
No switch output, old input, or old receipt is given to this reader. -/
def infer (revise : Bool) (seen : Input) : Input :=
  if revise && !decide (true ∈ seen.val) then both else seen

/-- R = 35 + e, T = 20. Change the hazard of the later replay only. -/
def check (revise risk : Bool) (e : Nat) (m d : Bool) :
    Option (Mask × Mask × ProcState) := do
  let y ← front .zeroTwo (e+6) 4 false false m
  let s := applyLight y.2 d
  let before := register s
  let t := hit s
  let report := infer revise (query before (register t))
  let z ← execStep y.1 (.actuate {event report with hazard := risk})
  let book := if signal z.lastAct && !before then renew t else t
  return (report.val, history.read (z,book), z)

def paid (e : Nat) := charged .zeroTwo (e+6) 4 false

theorem run (revise risk : Bool) (e : Nat) (m d : Bool) :
    check revise risk e m d = some ((infer revise (sees m d)).val,
      (original (m || d)).val, post (paid e) risk (m || d)) := by
  rw [check, PatchChoice.reached]
  cases m <;> cases d <;> cases revise <;> cases risk <;> rfl

theorem control (e : Nat) (m d : Bool) :
    check false true e m d = PatchControls.experiment .memory e 0 m d := by
  rw [run, PatchControls.trace]
  cases m <;> cases d <;> rfl

def bothRight (revise risk : Bool) (e : Nat) (m d : Bool) :=
  (check revise risk e m d).map (fun a => (a.1,a.2.1)) =
    some ((original m).val,(original m).val)

theorem reads (revise risk : Bool) (e : Nat) (m d : Bool) :
    bothRight revise risk e m d ↔ d = m ∨ (m = true ∧ revise = true) := by
  rw [bothRight, run]
  change some ((infer revise (sees m d)).val, (original (m || d)).val) = _ ↔ _
  cases revise <;> cases m <;> cases d <;> decide

def allowed (revise risk : Bool) (e : Nat) (m d : Bool) :=
  ∃ x y st, check revise risk e m d = some (x,y,st) ∧ Together st fourth

private theorem bill {st : ProcState} (ok : able st) (e : Nat)
    (bal : st.reserve = e+10) (time : st.stepsLeft = 5) (risk pulsed : Bool) :
    Together (post st risk pulsed) fourth ↔ pulsed = true ∨ risk = false ∨ 5 ≤ e := by
  have data : able (post st risk pulsed) := ⟨ok.1,ok.2.1,ok.2.2⟩
  rw [endAtFourth data]
  cases pulsed <;> cases risk <;>
    simp [post, Retest.draw, Retest.miss, bal, time]

theorem cost (revise risk : Bool) (e : Nat) (m d : Bool) :
    allowed revise risk e m d ↔ (m || d) = true ∨ risk = false ∨ 5 ≤ e := by
  have ok : able (paid e) := readyNext (readyAfter .zeroTwo (e+6) 5 false) true
  rw [← bill ok e rfl rfl risk (m || d)]
  unfold allowed
  rw [run]
  constructor
  · rintro ⟨_,_,z,h,can⟩
    have eq : post (paid e) risk (m || d) = z := congrArg (fun a => a.2.2) (Option.some.inj h)
    subst z
    exact can
  · exact fun can => ⟨_,_,_,rfl,can⟩

/-- Independent of how a reader selected B. The actual dangerous B
trial exhausts the opportunity even when the old event is known. -/
theorem exclusion {e : Nat} (tight : e < 5) {z : ProcState}
    (trial : execStep (paid e) (.actuate (event Retest.right)) = some z) :
    ¬ Together z fourth := by
  have ok : able (paid e) := readyNext (readyAfter .zeroTwo (e+6) 5 false) true
  rw [act ok] at trial
  have eq : post (paid e) true false = z := Option.some.inj trial
  subst z
  rw [bill ok e rfl rfl]
  simp [Nat.not_le.mpr tight]

/-- Always write outside. The later interpretation recovers the two
answers without restoring the full old service in the AB case. -/
theorem noBit (risk : Bool) (e : Nat) (m : Bool) :
    bothRight true risk e m false ∧
    (allowed true risk e m false ↔ m = true ∨ risk = false ∨ 5 ≤ e) ∧
    (Service m false (applyLight (used m false) false) ↔ m = false) := by
  rw [reads, cost, service]
  cases m <;> simp

def finish (revise risk m : Bool) : Option (Mask × Mask × Nat × Option (Act × Nat × Nat)) := do
  let (x,y,z) ← check revise risk 0 m false
  let last := (runOps z (accept fourth)).map fun t => (t.lastAct,t.reserve,t.stepsLeft)
  return (x,y,z.reserve,last)

theorem crossed :
    finish false true false = some (Retest.right.val, Retest.right.val,4,none) ∧
    finish false false true = some (left.val,both.val,9,some (.protect,5,0)) ∧
    finish true true true = some (both.val,both.val,9,some (.protect,5,0)) ∧
    finish true true false = some (Retest.right.val,Retest.right.val,4,none) ∧
    finish true false false = some (Retest.right.val,Retest.right.val,9,some (.protect,5,0)) ∧
    finish true false true = some (both.val,both.val,9,some (.protect,5,0)) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms run
#print axioms control
#print axioms reads
#print axioms cost
#print axioms exclusion
#print axioms noBit
#print axioms crossed

end AnotherReader
