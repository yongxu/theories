import VoiceOrder

/-!
# A second check at entry

Only the reader's first visit now requires the lamp still to be on.
The collaborating owner checks out with both lines lit as before.
Orient the two owners by role. The partner is in pair.2, the solo
owner in other. Visits stay atomic. Idle ticks advance all three lines.
-/

namespace VoiceSplit

open Dao.Core.LocalRegeneration Dao.Core.RepairEvidence
open EncounterStart EncounterSuccession VoiceReturn VoiceOverlap VoiceOrder

def wait (n : Nat) (x : Three) := Nat.repeat pause n x

theorem waiting {x : Three} {d : Bool} (h : Valid d x) (n : Nat) :
    Valid d (wait n x) := by
  induction n
  · exact h
  · exact paused ‹_›

def alone (x : Three) := swap (closeSolo (swap x) false)

theorem solo {x : Three} {d : Bool} (h : Valid d x) :
    Valid true (alone x) ∧ (visit (swap x).pair (true,false)).bill.length = 1 := by
  have t := lastSolo (swapped h) false
  exact ⟨swapped t.1,t.2⟩

/-- Stay within the old blocks. Whenever the solo job goes first,
the reader cannot enter. Whenever the solo job goes last, the reader
cannot book again. Even a fully informed scheduler can only pick one
of the two orders. Waiting before, between or after them cannot help. -/
theorem intact {x : Three} {d : Bool} (h : Valid d x) (i j k : Nat) :
    lit (wait j (alone (wait i x))).pair = false ∧
    lit (wait k (alone (wait j (work (wait i x) true)))).pair = false :=
  ⟨signal (waiting (solo (waiting h i)).1 j).1,
   signal (waiting (solo (waiting (worked (waiting h i) true).1 j)).1 k).1⟩

/-- Every order that puts the reader before its partner places the
single solo job either before, between, or after those visits. -/
inductive Slot where
  | before | between | after

/-- A one-bit sample is bound to this job. Carry the billed advance
until settlement. The physical lamp is not the evidence register. -/
structure Pending where
  lines : Three
  sample : Bool
  paid : Nat

def enter (x : Three) (m : Bool) : Pending :=
  ⟨⟨hand x.pair (false,false),step x.other,x.cash⟩,
    second (fault m),(visit x.pair (false,false)).bill.length⟩

theorem entry {x : Three} (h : Valid false x) (m : Bool) :
    Valid false (enter x m).lines ∧ (enter x m).paid = 1 := by
  obtain ⟨t,bill⟩ := bVisit h.1
  exact ⟨⟨t,(paused h).2.1,h.2.2⟩,congrArg List.length bill⟩

/-- i and j count idle ticks before and after the inserted solo job. -/
def insert (z : Pending) (i j : Nat) :=
  { z with lines := wait j (alone (wait i z.lines)) }

def endJob (z : Pending) :=
  { closeSolo z.lines true with cash := z.lines.cash - z.paid + wage .early }

def command (z : Pending) (m : Bool) := decideWrite (first (fault m)) z.sample

theorem between {x : Three} (h : Valid false x) (m : Bool) (i j : Nat) :
    let b := enter x m
    let s := wait i b.lines
    let z := insert b i j
    lit x.pair = true ∧ b.paid = 1 ∧
    (visit (swap s).pair (true,false)).bill.length = 1 ∧
    lit z.lines.pair = false ∧
    (visit z.lines.pair (true,true)).bill.length = 2 ∧
    Valid false (endJob z) ∧
    Same (step (intervene (fault m) (command z m))) (Dao.Core.LocalRegeneration.run .six 2) ∧
    (command z m = false ↔ recovers (fault m)) := by
  obtain ⟨b,coin⟩ := entry h m
  obtain ⟨s,bill⟩ := solo (waiting b i)
  have z : Valid true (insert (enter x m) i j).lines := waiting s j
  obtain ⟨t,fee⟩ := lastSolo z true
  refine ⟨signal h.1,coin,bill,signal z.1,fee,⟨t.1,t.2.1,?_⟩,selectiveRepair _⟩
  change (insert (enter x m) i j).lines.cash - (enter x m).paid + wage .early = 1
  rw [z.2.2,coin]
  rfl

/-- Evaluate the reader's entry lamp and the final lamp. The second
component on an inadmissible trace is only a hypothetical readout. -/
def lamps (x : Three) (m : Bool) (i j k l : Nat) (slot : Slot) : Bool × Bool :=
  let y := wait i x
  match slot with
  | .before =>
    let a := wait j (alone y)
    (lit a.pair, lit (wait l (closeSolo (wait k (enter a m).lines) true)).pair)
  | .between =>
    (lit y.pair, lit (wait l (endJob (insert (enter y m) j k))).pair)
  | .after =>
    let z := closeSolo (wait j (enter y m).lines) true
    (lit y.pair, lit (wait l (alone (wait k z))).pair)

theorem unique {x : Three} (h : Valid false x) (m : Bool) (i j k l : Nat) (slot : Slot) :
    lamps x m i j k l slot = (true,true) ↔ slot = .between := by
  have y := waiting h i
  cases slot
  · have off := (intact h i j l).1
    exact ⟨fun bad => Bool.noConfusion (off.symm.trans (congrArg Prod.fst bad)),
      fun impossible => nomatch impossible⟩
  · have good := (between y m j k).2.2.2.2.2.1
    exact ⟨fun _ => rfl,fun _ =>
      (congrArg (fun b => (b,_)) (signal y.1)).trans
        (congrArg (Prod.mk true) (signal (waiting good l).1))⟩
  · have b := (entry y m).1
    have z := (lastSolo (waiting b j) true).1
    have off := signal (waiting (solo (waiting z k)).1 l).1
    exact ⟨fun bad => Bool.noConfusion (off.symm.trans (congrArg Prod.snd bad)),
      fun impossible => nomatch impossible⟩

/-- One common tick reserved for the reader, even when nobody signed.
The receipt and all three visits are unchanged. E's owner now spends
only two ticks in its own slot. No bit about the other booking is sent. -/
def aStart (signed : Bool) := if signed then 5 else 1
def cStart (_ : Bool) := 3

theorem slots :
    1 ≤ aStart false ∧ aStart false + 2 ≤ cStart false ∧ cStart false + 2 ≤ 7 ∧
    1 ≤ cStart false ∧ cStart false + 2 ≤ aStart true ∧ aStart true + 2 ≤ 7 ∧
    aStart false + 2 ≤ cStart true ∧ cStart true + 2 ≤ 7 := by decide

/-- x is in the original owner order A,C. Only the proof reorients it
by role. With no agreement nobody enters in the first tick. -/
def clocked (x : Three) (a c ma mc : Bool) : Three :=
  if a then endJob (insert (enter x ma) 2 0)
  else if c then swap (endJob (insert (enter (swap x) mc) 0 0))
  else finish (pause x) false false

theorem fixed {x : Three} (h : Valid false x) {a c : Bool} (ok : Book x a c) (ma mc : Bool) :
    Valid (!(a || c)) (clocked x a c ma mc) := by
  cases a <;> cases c
  · exact closed (paused h) (options (paused h)).2.2.1
  · exact swapped (between (swapped h) mc 0 0).2.2.2.2.2.1
  · exact (between h ma 2 0).2.2.2.2.2.1
  · exact False.elim ((options h).2.2.2 ok)

/-- Dropping the booking check alone cannot reopen a dark line. Even
if a request is now allowed, the first actual visit by B is still gated.
Before that visit only waits and solos are possible in this menu. -/
inductive Move where
  | tick | soloA | soloC

def withoutB (x : Three) : Move → Three
  | .tick => pause x
  | .soloA => closeSolo x false
  | .soloC => alone x

theorem noEntry {x : Three} (h : Valid true x) (w : List Move) :
    lit (w.foldl withoutB x).pair = false := by
  induction w generalizing x with
  | nil => exact signal h.1
  | cons a w ih =>
    apply ih
    cases a
    · exact paused h
    · exact (lastSolo h false).1
    · exact (solo h).1

/-- A report after the solo job is correct but cannot get B into the
same round. After an actual refusal, the same obstruction recurs even
in the next round, for every allowed prefix without B. -/
theorem tooLate {x : Three} (h : Valid false x) (w : List Move) :
    lit (w.foldl withoutB (alone x)).pair = false ∧
    ∀ a c ma mc, deals x none a c = (false,false) ∧
      lit (w.foldl withoutB (clocked x false false ma mc)).pair = false :=
  ⟨noEntry (solo h).1 w,fun _ _ ma mc =>
    ⟨rfl,noEntry (fixed h (options h).2.2.1 ma mc) w⟩⟩

/-- The alternative costs one extra light and requires its own permission.
The reader still did not come. At the next opening either E can be offered. -/
theorem reopen {x : Three} (h : Valid true x) :
    let y := beforeC x false
    let z := swap (closeSolo y true)
    (visit y.pair (true,true)).bill.length = 2 ∧
    Book z false true ∧ Book z true false ∧ Book z false false :=
  have k := bothSolo h true
  have opt := options k.2.1
  ⟨k.2.2,opt.2.1,opt.1,opt.2.2.1⟩

#print axioms waiting
#print axioms solo
#print axioms intact
#print axioms entry
#print axioms between
#print axioms unique
#print axioms slots
#print axioms fixed
#print axioms noEntry
#print axioms tooLate
#print axioms reopen

end VoiceSplit
