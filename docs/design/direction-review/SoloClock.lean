import ChooseTrial

/-!
How much can the two owners' notes say about the order of their visits?
Each owner first acts on a standing instruction, then on its own reading.
No visit needs access to the other schedule.
-/
namespace SoloClock
open Dao.Core.LocalRegeneration EncounterStart EncounterSuccession
open VoiceReturn VoiceOverlap VoiceOrder VoiceSplit BillAction RememberLook LearnContact

inductive Shift where | s0 | s1 | s2 | s3
inductive Ticket where | left | mid | right
open Ticket Shift

def aTime : Ticket → Nat | left => 2 | mid => 6 | right => 10
def cTime : Shift → Nat | s0 => 0 | s1 => 4 | s2 => 8 | s3 => 12

-- The observer merges two fixed schedules. Each solo lasts two ticks.
structure Plan where
  cFirst : Bool
  before : Nat
  gap : Nat
  tail : Nat

def plan (c : Shift) (a : Ticket) : Plan :=
  let i := aTime a
  let j := cTime c
  if j < i then ⟨true,j,i-j-2,14-i-2⟩ else ⟨false,i,j-i-2,14-j-2⟩

theorem timing (c : Shift) (a : Ticket) :
    let t := plan c a
    let next := t.before + 2 + t.gap
    (if t.cFirst then (next,t.before) else (t.before,next)) = (aTime a,cTime c) ∧
    next + 2 + t.tail = 14 := by
  cases c <;> cases a <;> exact ⟨rfl,rfl⟩

abbrev Fee := Nat × Nat
structure PairRun where
  world : Three
  eyes : Bits × Bits
  fee : Fee

-- none authorizes one extra write precisely when this owner sees darkness.
def spend (x : Three) (b : Option Bool) := b.getD (!sees x)
def cost (x : Three) (b : Bool) := (visit x.pair (true,b)).bill.length
def row (z : Three) (t : Plan) (first second : Option Bool) : PairRun :=
  let x := wait t.before z
  let p := spend x first
  let y := swap (wait t.gap (closeSolo x p))
  let q := spend y second
  ⟨swap (wait t.tail (closeSolo y q)),(eyesAt x,eyesAt y),(cost x p,cost y q)⟩

-- First prepay exactly one extra write. On the repeat both owners
-- adjust locally. The outgoing light after each pass is the same.
def laps (z : Three) (t : Plan) (lastPays : Bool) : PairRun × PairRun :=
  let r := row z t (some (!lastPays)) (some lastPays)
  (r,row r.world t none none)

def charge (b : Bool) : Fee := (1 + b.toNat,1 + (!b).toNat)

private theorem passes {x : Three} {d : Bool} (h : Valid d x) (t : Plan) (b : Bool) :
    let r := laps x t b
    Valid (!b) r.2.world ∧ r.1.fee = charge (!b) ∧ r.2.fee = charge (!b) ∧
    r.2.eyes = (if b then on else off,if b then off else on) := by
  let y := (laps x t b).1
  have i := lastSolo (waiting h t.before) (!b)
  have j := lastSolo (swapped (waiting i.1 t.gap)) b
  have k : Valid (!b) y.world := swapped (waiting j.1 t.tail)
  have bill : y.fee = charge (!b) := by
    unfold charge
    rw [Bool.not_not]
    exact Prod.ext i.2 j.2
  have u := waiting k t.before
  have v := lastSolo u (!b)
  have w := swapped (waiting v.1 t.gap)
  have l := lastSolo w b
  have e : row y.world t none none = row y.world t (some (!b)) (some b) := by
    have a : spend (wait t.before y.world) none = !b :=
      congrArg Bool.not ((atContact u).trans (Bool.not_not b))
    have c : spend (swap (wait t.gap (closeSolo (wait t.before y.world) (!b)))) none = b :=
      (congrArg Bool.not (atContact w)).trans (by cases b <;> rfl)
    unfold row
    dsimp only
    rw [a,c]
    rfl
  change Valid (!b) (row y.world t none none).world ∧ y.fee = _ ∧
    (row y.world t none none).fee = _ ∧ (row y.world t none none).eyes = _
  rw [e]
  refine ⟨swapped (waiting l.1 t.tail),bill,?_,?_⟩
  · unfold charge
    rw [Bool.not_not]
    exact Prod.ext v.2 l.2
  · exact Prod.ext ((observations u).trans (by cases b <;> rfl))
      ((observations w).trans (by cases b <;> rfl))

abbrev Note := Panel × Fee × Fee
structure Round where
  world : Three
  note : Note
  pre : Panel

-- Return to name order A, C. The public note excludes the preliminary
-- readings. A separate experiment lets the keeper record those too.
def play (z : Three) (c : Shift) (a : Ticket) (byA : Bool) : Round :=
  let t := plan c a
  if t.cFirst then
    let r := laps (swap z) t byA
    ⟨swap r.2.world,(six r.2.eyes.2 r.2.eyes.1,r.1.fee.swap,r.2.fee.swap),
      six r.1.eyes.2 r.1.eyes.1⟩
  else
    let r := laps z t (!byA)
    ⟨r.2.world,(six r.2.eyes.1 r.2.eyes.2,r.1.fee,r.2.fee),
      six r.1.eyes.1 r.1.eyes.2⟩

def note (byA : Bool) : Note :=
  (if byA then six off on else six on off,charge byA,charge byA)

-- A formula for verification only. No participant is sent c or cFirst.
def label (c : Shift) (a : Ticket) (byA : Bool) :=
  if (plan c a).cFirst then byA else !byA

theorem played {x : Three} {d : Bool} (h : Valid d x) (c : Shift) (a : Ticket) (b : Bool) :
    let r := play x c a b
    Valid (!(label c a b)) r.world ∧ r.note = note b := by
  have i := passes h (plan c a) (!b)
  have j := passes (swapped h) (plan c a) b
  unfold play label
  dsimp only
  cases (plan c a).cFirst
  · refine ⟨i.1,?_⟩
    dsimp only [Bool.false_eq_true,↓reduceIte]
    rw [i.2.1,i.2.2.1,i.2.2.2]
    cases b <;> rfl
  · refine ⟨swapped j.1,?_⟩
    dsimp only [↓reduceIte]
    rw [j.2.1,j.2.2.1,j.2.2.2]
    cases b <;> rfl

-- The preliminary observations at the two named positions, computed
-- from the very same visits. Take care of a dark opening as well.
private theorem preliminary {x : Three} {d : Bool} (h : Valid d x) (t : Plan) (b : Bool) :
    (laps x t b).1.eyes = (if d then off else on,if b then off else on) := by
  have u := waiting h t.before
  have v := swapped (waiting (lastSolo u (!b)).1 t.gap)
  exact Prod.ext ((observations u).trans (by cases d <;> rfl))
    ((observations v).trans (by cases b <;> rfl))

def initialPanel (dark byA finalLight : Bool) : Panel :=
  let first := if dark then off else on
  let second := if finalLight then off else on
  if finalLight == byA then six second first else six first second

theorem capture {x : Three} {d : Bool} (h : Valid d x) (c : Shift) (a : Ticket) (b : Bool) :
    (play x c a b).pre = initialPanel d b (label c a b) := by
  unfold play label
  dsimp only
  cases (plan c a).cFirst
  · rw [preliminary h]
    cases b <;> rfl
  · rw [preliminary (swapped h)]
    cases b <;> rfl

-- All four solo visits have ended. The public view contains the
-- delayed report only after the separate maintenance commitment.
def answer (z : Three) (c : Shift) (a : Ticket) (b : Bool) :=
  late (play z c a b).world
def resume (z : Three) (c : Shift) (a : Ticket) (b : Bool) :=
  kept (play z c a b).world

theorem paid {x : Three} {d : Bool} (h : Valid d x) (c : Shift) (a : Ticket) (b : Bool) :
    answer x c a b = label c a b ∧ Valid false (resume x c a b) ∧
    act (play x c a b).world false yes false = (false,2,true) ∧
    (visit (pause (play x c a b).world).pair (true,false)).bill.length = 1 := by
  have p := (played h c a b).1
  have r := report p
  exact ⟨r.1.trans (Bool.not_not _),r.2.1,r.2.2,(lastSolo (paused p) false).2⟩

-- Same notes and individual charges. A decoder, even given the ticket
-- and payment instruction, cannot tell whether B can come.
theorem collision {x : Three} {d : Bool} (h : Valid d x) (a : Ticket) (b : Bool)
    (f : Note → Bool) :
    (play x s0 a b).note = (play x s3 a b).note ∧
    ¬ (f (play x s0 a b).note = answer x s0 a b ∧
       f (play x s3 a b).note = answer x s3 a b) := by
  have eq := (played h s0 a b).2.trans (played h s3 a b).2.symm
  refine ⟨eq,fun both => ?_⟩
  have bad := (paid h s0 a b).1.symm.trans (both.1.symm.trans
    ((congrArg f eq).trans (both.2.trans (paid h s3 a b).1)))
  cases a <;> cases b <;> exact Bool.noConfusion bad

#print axioms timing
#print axioms played
#print axioms capture
#print axioms paid
#print axioms collision
end SoloClock
