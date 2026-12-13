import PatchChoice
import RememberAct

/-!
Same first visit, same uncertain repair, three choices for the next
reader. Check the answer, the *following* local read, and the fourth
correction separately. R = 35 + extra, T = 20 + time. These runs reuse
all three actual protocols; the first visit is now the common A trial.
-/
namespace PatchControls

open EncounterEntry PendingEntry ActingNames ReturnVisit GuidedVisit RepeatedRead
open PatchChoice (front charged original applyLight sees)
open Retest (Input Mask left both post)

inductive Mode where
  | bare | memory | repair

open Mode

def how : Mode → Protocol
  | bare => plain false
  | memory => RememberAct.history
  | repair => plain true

def experiment (mode : Mode) (extra time : Nat) (m d : Bool) :
    Option (Mask × Mask × ProcState) := do
  let y ← front .zeroTwo (extra+6) (time+4) false false m
  let (msg,z) ← (how mode).run (y.1, applyLight y.2 d)
  return (msg, (how mode).read z, z.1)

def terminal (mode : Mode) (m d : Bool) : Input :=
  if m || d then both else
    match mode with
    | bare => both
    | memory | repair => Retest.right

def spend (st : ProcState) (mode : Mode) (pulsed : Bool) :=
  if pulsed then post st true true else
    match mode with
    | bare | memory => post st true false
    | repair => GuidedVisit.second st

def finalState (mode : Mode) (extra time : Nat) (m d : Bool) :=
  spend (charged .zeroTwo (extra+6) (time+4) false) mode (m || d)

/-- When the event was AB, an outer write puts the next observation
wrong, but one more step restores the AB reading. In the B-only case
the bare reader can be right once and still leave AB. -/
theorem trace (mode : Mode) (extra time : Nat) (m d : Bool) :
    experiment mode extra time m d =
      some ((sees m d).val, (terminal mode m d).val, finalState mode extra time m d) := by
  rw [experiment, PatchChoice.reached]
  cases mode <;> cases m <;> cases d <;> rfl

def delivered (mode : Mode) (extra time : Nat) (m d : Bool) :=
  ∃ a b z, experiment mode extra time m d = some (a,b,z) ∧ Together z LaterNotice.fourth

def ready (mode : Mode) (extra time : Nat) :=
  match mode with
  | bare | memory => 5 ≤ extra
  | repair => 6 ≤ extra ∧ 1 ≤ time

private theorem chargedIff {st : ProcState} (mode : Mode) (power : Bool)
    (extra time : Nat) (ok : able st) (bal : st.reserve = extra + 10)
    (clock : st.stepsLeft = time + 5) :
    Together (spend st mode power) LaterNotice.fourth ↔
      power = true ∨ ready mode extra time := by
  have good : able (spend st mode power) := by
    cases power
    · cases mode
      · exact readyNext ok false
      · exact readyNext ok false
      · exact readyNext (readyNext ok false) true
    · exact readyNext ok true
  rw [endAtFourth good]
  cases power <;> cases mode <;>
    simp [spend, ready, GuidedVisit.second, post, Retest.draw, Retest.miss, bal, clock]

theorem allowed (mode : Mode) (extra time : Nat) (m d : Bool) :
    delivered mode extra time m d ↔ (m || d) = true ∨ ready mode extra time := by
  let st := finalState mode extra time m d
  have eq : delivered mode extra time m d ↔ Together st LaterNotice.fourth := by
    unfold delivered
    rw [trace]
    constructor
    · rintro ⟨_, _, z, same, ok⟩
      have e : st = z := congrArg (fun t => t.2.2) (Option.some.inj same)
      subst z
      exact ok
    · exact fun ok => ⟨_, _, _, rfl, ok⟩
  rw [eq]
  exact chargedIff (st := charged .zeroTwo (extra+6) (time+4) false) mode (m || d)
    extra time (readyNext (readyAfter .zeroTwo (extra+6) (time+5) false) true) rfl rfl

def bothReads (mode : Mode) (extra time : Nat) (m d : Bool) :=
  (experiment mode extra time m d).map (fun t => (t.1,t.2.1)) =
    some ((original m).val,(original m).val)

theorem faithfulIff (mode : Mode) (extra time : Nat) (m d : Bool) :
    bothReads mode extra time m d ↔ d = m ∧ (m = true ∨ mode ≠ bare) := by
  rw [bothReads, trace]
  change some ((sees m d).val, (terminal mode m d).val) = _ ↔ _
  cases mode <;> cases m <;> cases d <;> simp [terminal, original, sees, both, left, Retest.right] <;> decide

def finish (mode : Mode) (extra time : Nat) (m d : Bool) :
    Option (Mask × Mask × Nat × Nat × Option (Act × Nat × Nat)) := do
  let (x,y,z) ← experiment mode extra time m d
  return (x, y, z.reserve, z.stepsLeft,
    (runOps z (accept LaterNotice.fourth)).map fun e => (e.lastAct,e.reserve,e.stepsLeft))

theorem witnesses :
    finish bare 5 0 false false =
      some (Retest.right.val, both.val, 9, 4, some (.protect,5,0)) ∧
    finish memory 5 0 false false =
      some (Retest.right.val, Retest.right.val, 9, 4, some (.protect,5,0)) ∧
    finish repair 5 0 false false =
      some (Retest.right.val, Retest.right.val, 8, 3, none) ∧
    finish repair 6 1 false false =
      some (Retest.right.val, Retest.right.val, 9, 4, some (.protect,5,0)) ∧
    finish repair 0 0 true false =
      some (left.val, both.val, 9, 4, some (.protect,5,0)) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms trace
#print axioms allowed
#print axioms faithfulIff
#print axioms witnesses

end PatchControls
