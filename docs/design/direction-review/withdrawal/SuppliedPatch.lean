import SharedHandoff
import PatchControls

/-!
The light chosen by the receiver now leaves its site before the vote
on the same line. The first actuator is held fixed. The next actuator
is actually chosen by the two observations on the repaired field.
-/
namespace SuppliedPatch

open EncounterEntry PendingEntry ActingNames GuidedVisit
open Dao.Core.LocalRegeneration EncounterTrace EncounterRenewal
open Retest (Mask left both signal)
open SharedLamp (bed feed out join)
open PatchChoice (original applyLight)

def draw (e : Nat) (other m : Bool) : Option (ProcState × State × Bool) := do
  let (st,s) ← SharedHandoff.start .zeroTwo (e+6) 5 false false (original m)
  let z ← execStep st (.actuate (event left))
  let l := feed s (signal z.lastAct)
  return (z,hit (FixedContact.leave s l (out s other)),FixedContact.any l)

def ready (e : Nat) := PatchChoice.charged .zeroTwo (e+6) 4 false

theorem sent (e : Nat) (other m : Bool) :
    draw e other m = some (ready e,join (bed false (!other)) (used m false),true) := by
  have step : draw e other m =
      let s := SharedLamp.line (original m) true true
      some (ready e,hit (FixedContact.leave s (feed s true) (out s other)),
        FixedContact.any (feed s true)) := by
    rw [draw,SharedHandoff.entry]
    rfl
  rw [step]
  dsimp only
  rw [SharedLamp.beforeWrite, (SharedLamp.sends _ _ _ _ other).1]
  have book : hit (LivingRecord.shape (original m) true) = used m false := by
    cases m
    · exact funext (strikes true).1
    · exact funext (strikes true).2.1
  rw [book]
  cases m <;> cases other <;> rfl

/-- In the second visit there is no competing draw. Take the lamp
before the vote. The subsequent controller action can use it or let
it go, but it cannot influence the readings that chose that action. -/
def strike (s : State) (l : FixedContact.Port) :=
  hit (FixedContact.leave s l (out s false))

theorem early (s : State) (l : FixedContact.Port) :
    register (strike s l) = register (hit s) := by rfl

/-- Taking a single lamp before the action, even if it is discarded,
leaves the same post-vote field on an intact record. -/
theorem single (x : Retest.Input) (p live : Bool) :
    let s := SharedLamp.line x p live
    strike s (feed s true) = strike s (feed s false) := by
  simp only [strike,SharedLamp.beforeWrite,SharedLamp.keep,Bool.and_false]

/-- The old memory terminal rule, or an interpretation of the last
action using the additional fact that the original was B or AB. -/
def finish (interpret : Bool) (z : ProcState) (s : State) : Mask :=
  if RememberAct.missed z then Retest.right.val
  else if interpret then both.val else SharedVisits.last s

def test (e : Nat) (other interpret m d : Bool) : Option (Mask × Mask × ProcState) := do
  let (z,t,powered) ← draw e other m
  let s := if powered then applyLight t d else t
  let l := feed s true
  let t := strike s l
  let ask := query (register s) (register t)
  let w ← execStep z (.actuate (event ask))
  let book := if signal w.lastAct && FixedContact.any l then renew t else t
  return (ask.val,finish interpret w book,w)

def correct (e : Nat) (other interpret m d : Bool) :=
  (test e other interpret m d).map (fun t => (t.1,t.2.1)) =
    some ((original m).val,(original m).val)

def allowed (e : Nat) (other interpret m d : Bool) :=
  ∃ a b z, test e other interpret m d = some (a,b,z) ∧ Together z LaterNotice.fourth

/-- At either load the trial receipts and ledger are those of the
old experiment. Only the terminal report may differ. -/
theorem receipts (e : Nat) (other interpret m d : Bool) :
    (test e other interpret m d).map (fun t => (t.1,t.2.2)) =
      (PatchControls.experiment .memory e 0 m d).map (fun t => (t.1,t.2.2)) := by
  rw [test,sent,PatchControls.trace]
  cases other <;> cases m <;> cases d <;> rfl

theorem samePrice (e : Nat) (other interpret m d : Bool) :
    allowed e other interpret m d ↔ PatchControls.delivered .memory e 0 m d := by
  have matchBoth (t : Option (Mask × Mask × ProcState)) :
      (∃ a b z, t = some (a,b,z) ∧ Together z LaterNotice.fourth) ↔
        ∃ a z, t.map (fun w => (w.1,w.2.2)) = some (a,z) ∧ Together z LaterNotice.fourth := by
    rcases t with _|⟨a,b,z⟩ <;> simp
  rw [allowed,PatchControls.delivered,matchBoth,matchBoth,receipts]

theorem reports (e : Nat) (other interpret m d : Bool) :
    (test e other interpret m d).map (fun t => (t.1,t.2.1)) =
      some ((PatchChoice.sees m d).val, if !(m || d) then Retest.right.val
        else if other && !interpret && d then left.val else both.val) := by
  rw [test,sent]
  cases other <;> cases interpret <;> cases m <;> cases d <;> rfl

theorem two (e : Nat) (other interpret m d : Bool) :
    correct e other interpret m d ↔
      d = m ∧ (m = false ∨ other = false ∨ interpret = true) := by
  rw [correct,reports]
  cases other <;> cases interpret <;> cases m <;> cases d <;> decide

theorem contrast (e : Nat) :
    test e false false true true =
      some (both.val,both.val,PatchControls.finalState .memory e 0 true true) ∧
    test e true false true true =
      some (both.val,left.val,PatchControls.finalState .memory e 0 true true) ∧
    test e true true true true =
      some (both.val,both.val,PatchControls.finalState .memory e 0 true true) := by
  simp only [test,sent]
  exact ⟨rfl,rfl,rfl⟩

#print axioms sent
#print axioms early
#print axioms single
#print axioms receipts
#print axioms samePrice
#print axioms reports
#print axioms two
#print axioms contrast

end SuppliedPatch
