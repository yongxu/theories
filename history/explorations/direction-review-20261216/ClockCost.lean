import ClockAction

/-! Carry the world beyond the decision and count writes by owner.
The times are lengths of the agreed slots, excluding negotiation.
-/
namespace ClockCost
open EncounterStart EncounterSuccession VoiceOrder VoiceOverlap VoiceSplit
open VoiceReturn (signal)
open BillAction SoloClock ClockAction

abbrev Writes := Nat × Nat × Nat

-- The same sign, fallback, and jobs as BillAction.act.
def next (x : Three) (early : Bool) (v : Consent) (m : Bool) :=
  if sign x early v then endJob (insert (enter x m) 2 0)
  else swap (closeSolo (beforeC (pause x) false) (!early && v.c))

def raw (x : Three) (early : Bool) (v : Consent) (m : Bool) : Writes :=
  if sign x early v then
    let r := enter x m
    (cost (insert r 2 0).lines true,r.paid,cost (swap (wait 2 r.lines)) false)
  else
    (cost (pause x) false,0,cost (beforeC (pause x) false) (!early && v.c))

def writes (s : Score) : Writes := if s.1 then (2,1,s.2.1) else (1,0,s.2.1)
def ticks (s : Score) : Nat := if s.1 then 1+2+2+2 else 1+2+2

private theorem desk {x : Three} {d : Bool} (h : Valid d x) : AskAgain.desk x = !d := by
  unfold AskAgain.desk VoicePause.ready
  dsimp only
  rw [h.2.2]
  exact signal h.1

theorem accounting {x : Three} {d : Bool} (h : Valid d x) (early : Bool)
    (v : Consent) (m : Bool) :
    let s := act x early v m
    Valid (!s.2.2) (next x early v m) ∧ raw x early v m = writes s := by
  unfold next raw act
  dsimp only
  cases e : sign x early v
  · have p := (bothSolo (paused h) (!early && v.c)).2.1
    repeat rw [if_neg Bool.false_ne_true]
    dsimp only [apart,writes,cost]
    rw [if_neg Bool.false_ne_true,desk p,Bool.not_not,(lastSolo (paused h) false).2]
    exact ⟨p,rfl⟩
  · have ok : Valid false x := by
      rw [lock,desk h] at e
      cases d
      · exact h
      · revert e
        cases early <;> cases v.b <;> exact fun bad => Bool.noConfusion bad
    have p := between ok m 2 0
    have q := p.2.2.2.2.2.1
    repeat rw [if_pos (rfl : true = true)]
    dsimp only [together,writes,cost]
    rw [if_pos (rfl : true = true),desk q,p.2.2.2.2.1,p.2.1]
    exact ⟨q,rfl⟩

-- All three people can be affected. Keeping B eligible for one more
-- entry does not by itself fix total cost or even its direction.
theorem priceOfEntry :
    writes (outcome true yes) = (2,1,1) ∧ ticks (outcome true yes) = 7 ∧
    writes (outcome false yes) = (1,0,2) ∧ ticks (outcome false yes) = 5 :=
  ⟨rfl,rfl,rfl,rfl⟩

def probeBill (x : Three) (c : Shift) (a : Ticket) (b : Bool) : Writes :=
  let r := play x c a b
  let f := raw r.world false yes false
  (r.note.2.1.1 + r.note.2.2.1 + f.1,f.2.1,r.note.2.1.2 + r.note.2.2.2 + f.2.2)

theorem probeCost {x : Three} {d : Bool} (h : Valid d x) (c : Shift) (a : Ticket) (b : Bool) :
    probeBill x c a b = (if b then (5,0,4) else (3,0,6)) ∧
    14 + 14 + ticks (act (play x c a b).world false yes false) = 33 := by
  have p := played h c a b
  have e := (accounting p.1 false yes false).2
  unfold probeBill
  dsimp only
  rw [e,(paid h c a b).2.2.1,p.2]
  cases b <;> exact ⟨rfl,rfl⟩

#print axioms accounting
#print axioms priceOfEntry
#print axioms probeCost
end ClockCost
