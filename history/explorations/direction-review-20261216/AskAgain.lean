import VoiceOverlap
import LearnContact

/-!
One shared reference, two bookings, three questions. No testimony or
timestamps are added to the owners' original receipts. Optional queries
need a dispatcher or technician who retained the indicated fact.
-/
namespace AskAgain
open Dao.Core.LocalRegeneration VoiceOverlap VoiceReturn VoicePause
open LearnContact

-- Bits a,c are agreements, not unconstrained classifier inputs.
-- 'aFirst' is the dispatcher's branch. Only a purchased lookup exposes it.
structure Run where
  a : Bool
  c : Bool
  aFirst : Bool

def startX (x : Three) (r : Run) := if r.aFirst then x else swap x
def byFirst {α : Type} (r : Run) (a c : α) := if r.aFirst then a else c
def lead (r : Run) := byFirst r r.a r.c
def tailJob (r : Run) := byFirst r r.c r.a
def after (x : Three) (r : Run) := finish (startX x r) (lead r) (tailJob r)
def lawful (x : Three) (r : Run) := Book (startX x r) (lead r) (tailJob r)

-- The pair is in execution order. The extract is refiled by owner.
def bills (x : Three) (r : Run) (m n : Bool) :=
  VoiceOverlap.receipts (startX x r) (lead r) (tailJob r)
    (byFirst r m n) (byFirst r n m)

structure Input where
  paidA : Bool
  paidC : Bool
  firstWrite : Bool
  firstID : Bool

structure Mark where
  seen : Input
  ok : Bool

def extract (x : Three) (r : Run) (m n : Bool) : Input :=
  let b := bills x r m n
  let i := b.1.2.2 == 1
  let j := b.2.2.2 == 1
  ⟨byFirst r i j,byFirst r j i,
   write (kind (lead r)) (fault (byFirst r m n)),r.aFirst⟩

-- Label released by the eligibility desk AFTER committing to a forecast.
-- Cash is settled. No later invitation has been issued at this point.
def desk (z : Three) := ready true ⟨z.pair,z.cash⟩
def marked (x : Three) (r : Run) (m n : Bool) : Mark :=
  ⟨extract x r m n,desk (after x r)⟩

private theorem origin {x : Three} (h : Valid false x) (r : Run) :
    Valid false (startX x r) := by
  unfold startX
  split
  · exact h
  · exact swapped h

theorem settlement {x : Three} {r : Run} (h : Valid false x) (k : lawful x r) :
    (after x r).cash = 1 ∧ desk (after x r) = lit (after x r).pair ∧
    desk (after x r) = tailJob r ∧
    (back (after x r) ↔ desk (after x r) = true) ∧
    (back (swap (after x r)) ↔ desk (after x r) = true) := by
  have v : Valid (!(tailJob r)) (after x r) := VoiceOverlap.closed (origin h r) k
  have d : desk (after x r) = lit (after x r).pair := by
    unfold desk ready
    dsimp only
    rw [v.2.2]
    rfl
  have l := (d.trans (signal v.1)).trans (Bool.not_not (tailJob r))
  refine ⟨v.2.2,d,l,?_⟩
  rw [l]
  exact lastEntry (origin h r) k

def reduced (r : Run) (m n : Bool) : Mark :=
  ⟨⟨r.a,r.c,write (kind (lead r)) (fault (byFirst r m n)),r.aFirst⟩,tailJob r⟩

theorem actual {x : Three} {r : Run} (h : Valid false x) (k : lawful x r) (m n : Bool) :
    marked x r m n = reduced r m n := by
  have u := worked (origin h r) (lead r)
  have v := worked (swapped u.1) (tailJob r)
  unfold marked extract bills VoiceOverlap.receipts VoiceOverlap.log
  dsimp only
  rw [u.2,v.2,(settlement h k).2.2.1]
  rcases r with ⟨a,c,b⟩
  cases a <;> cases c <;> cases b <;> rfl

-- Site 0 certifies completion only on these specified jobs.
theorem completed (b m : Bool) :
    Same (result (kind b) (fault m)) (Dao.Core.LocalRegeneration.run .six 2) := by
  cases b
  · exact Dao.Core.RepairEvidence.alwaysWrite _
  · exact (Dao.Core.RepairEvidence.selectiveRepair _).1

-- F is outside the two booked jobs. If authorized AND accepted it
-- works even from darkness. Its permission isn't learned from a lamp.
theorem invitation {z : Three} {d : Bool} (h : Valid d z) :
    lit (shift z.pair .invite).lines = true ∧
    (shift z.pair .invite).a = 2 ∧ (shift z.pair .invite).b = 1 := by
  have j := handoff h.1 .invite
  exact ⟨signal j.1,j.2⟩

theorem collision {x : Three} (h : Valid false x) (m n : Bool) :
    bills x ⟨false,true,true⟩ m n = (bills x ⟨false,true,false⟩ m n).swap ∧
    back (after x ⟨false,true,true⟩) ∧ ¬ back (swap (after x ⟨false,true,false⟩)) :=
  ⟨(orderMatters h m n).1,(orderMatters h m n).2.1,(orderMatters h m n).2.2.1⟩

-- Same learner as for the contact experiments. A one-bit auxiliary
-- source can switch the two inputs. We supply this wiring, not the
-- choice of source, or which of the resulting inputs to use.
inductive Query where
  | neither | technician | dispatcher
  deriving DecidableEq
open Query

def wire (i : Input) : Query → Bool
  | neither => true
  | technician => i.firstWrite
  | dispatcher => i.firstID

def encode (q : Query) (i : Input) : Panel :=
  let b := wire i q
  (if b then i.paidA else i.paidC,if b then i.paidC else i.paidA,
   false,false,false,false)

abbrev Data := List Mark
def fit (d : Data) (q : Query) :=
  learn (d.map fun r => (encode q r.seen,r.ok))

-- The order of trying the channels is given. Charge the whole archive
-- per attempted channel, even for records that would not need a lookup.
def choose (d : Data) : Option (Query × Rule) × Nat :=
  match fit d neither with
  | some rule => (some (neither,rule),0)
  | none =>
    match fit d technician with
    | some rule => (some (technician,rule),d.length)
    | none => ((fit d dispatcher).map fun f => (dispatcher,f),d.length + d.length)

def forecast (d : Data) (i : Input) : Option Bool :=
  (choose d).1.map fun z => predict z.2 (encode z.1 i)

-- Control: same order information, as a third literal with no rewiring.
def appendID (i : Input) : Panel :=
  (i.paidA,i.paidC,i.firstID,false,false,false)
def flat (d : Data) :=
  learn (d.map fun r => (appendID r.seen,r.ok))

-- Five independently replayable legal openings. 'aFirst' unknown unless
-- bought. Both injuries mild in this course. No held-out case here.
def old (x : Three) : Data :=
  [marked x ⟨false,false,false⟩ true true,
   marked x ⟨false,false,true⟩ true true,
   marked x ⟨false,true,true⟩ true true,
   marked x ⟨true,false,false⟩ true true]

def failure (x : Three) := marked x ⟨false,true,false⟩ true true
def changed (x : Three) := old x ++ [failure x]
def unseen : Run := ⟨true,false,true⟩

private theorem book {x : Three} (h : Valid false x) (a c b : Bool)
    (ok : (a && c) = false) : lawful x ⟨a,c,b⟩ := by
  have k := options h
  have j := options (swapped h)
  cases a <;> cases c <;> cases b
  · exact j.2.2.1
  · exact k.2.2.1
  · exact j.1
  · exact k.2.1
  · exact j.2.1
  · exact k.1
  · exact Bool.noConfusion ok
  · exact Bool.noConfusion ok

def ledger : Data :=
  [⟨⟨false,false,true,false⟩,false⟩,⟨⟨false,false,true,true⟩,false⟩,
   ⟨⟨false,true,true,true⟩,true⟩,⟨⟨true,false,true,false⟩,true⟩]
def reversed : Mark := ⟨⟨false,true,false,false⟩,false⟩

theorem replay {x : Three} (h : Valid false x) :
    old x = ledger ∧ failure x = reversed := by
  unfold old failure
  rw [actual h (book h false false false rfl),actual h (book h false false true rfl),
      actual h (book h false true true rfl),actual h (book h true false false rfl),
      actual h (book h false true false rfl)]
  exact ⟨rfl,rfl⟩

def initialRule : Rule := [[(.oldSide,true)],[(.oldRight,true)]]
def sortedRule : Rule := [[(.oldSide,true)],[(.oldSide,true)]]
def rawRule : Rule := [[(.oldSide,true),(.event,true)],[(.oldRight,true)]]

theorem before {x : Three} (h : Valid false x) :
    choose (old x) = (some (neither,initialRule),0) ∧
    (old x).all (fun r => forecast (old x) r.seen == some r.ok) = true ∧
    forecast (old x) (failure x).seen = some true ∧ (failure x).ok = false := by
  rw [(replay h).1,(replay h).2]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem discovery {x : Three} (h : Valid false x) :
    fit (changed x) neither = none ∧ fit (changed x) technician = none ∧
    choose (changed x) = (some (dispatcher,sortedRule),10) ∧
    flat (changed x) = some rawRule := by
  unfold changed
  rw [(replay h).1,(replay h).2]
  exact ⟨rfl,rfl,rfl,rfl⟩

-- Return the first contrary observed case, not a theoretical label.
def contradiction (d : Data) (r : Mark) :=
  d.find? fun t => t.seen.paidA == r.seen.paidA && t.seen.paidC == r.seen.paidC &&
    t.ok != r.ok

theorem witness {x : Three} (h : Valid false x) :
    contradiction (old x) (failure x) =
      some (marked x ⟨false,true,true⟩ true true) := by
  rw [(replay h).1,(replay h).2,actual h (book h false true true rfl)]
  rfl

-- Allow even the full pair of receipts plus a technician's answer.
-- On two severe jobs, the technician always says the first job wrote.
theorem insufficient {x : Three} (h : Valid false x) :
    let u : Run := ⟨false,true,true⟩
    let v : Run := ⟨false,true,false⟩
    bills x u false false = (bills x v false false).swap ∧
    (extract x u false false).firstWrite = (extract x v false false).firstWrite ∧
    desk (after x u) ≠ desk (after x v) := by
  refine ⟨(collision h false false).1,rfl,?_⟩
  rw [(settlement h (book h false true true rfl)).2.2.1,
      (settlement h (book h false true false rfl)).2.2.1]
  exact fun bad => Bool.noConfusion bad

-- Handwritten one-query comparator.
def fixed (i : Input) := if i.firstID then i.paidC else i.paidA

theorem tie {x : Three} (h : Valid false x) (i : Input) :
    forecast (changed x) i = some (fixed i) := by
  unfold forecast
  rw [(discovery h).2.2.1]
  rcases i with ⟨a,c,w,b⟩
  cases a <;> cases c <;> cases b <;> rfl

theorem exactAfter {x : Three} (h : Valid false x) {r : Run} (k : lawful x r) (m n : Bool) :
    forecast (changed x) (extract x r m n) = some (desk (after x r)) := by
  rw [tie h]
  have eq := congrArg Mark.seen (actual h k m n)
  change extract x r m n = _ at eq
  rw [eq,(settlement h k).2.2.1]
  rcases r with ⟨a,c,b⟩
  cases b <;> rfl

theorem heldOut {x : Three} (h : Valid false x) (m n : Bool) :
    let i := extract x unseen m n
    forecast (old x) i = some true ∧
    ((flat (changed x)).map fun rule => predict rule (appendID i)) = some true ∧
    forecast (changed x) i = some false ∧ desk (after x unseen) = false := by
  have k : lawful x unseen := (options h).1
  have eq := congrArg Mark.seen (actual h k m n)
  change extract x unseen m n = _ at eq
  dsimp only
  rw [exactAfter h k,(settlement h k).2.2.1,eq,(discovery h).2.2.2]
  unfold forecast
  rw [(before h).1]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem oldRule {x : Three} (h : Valid false x) (i : Input) :
    forecast (old x) i = some (i.paidA || i.paidC) := by
  unfold forecast
  rw [(before h).1]
  rcases i with ⟨a,c,w,b⟩
  cases a <;> cases c <;> rfl

-- A tempting fixed use of the technician's bit. It separates the exact
-- twins, fits ALL five records, then fails on a heavy first joint job.
def shortcut (i : Input) := (i.paidA || i.paidC) && i.firstWrite

theorem falseLead {x : Three} (h : Valid false x) :
    (changed x).all (fun r => shortcut r.seen == r.ok) = true ∧
    shortcut (extract x unseen false false) = true ∧
    desk (after x unseen) = false := by
  have k : lawful x unseen := (options h).1
  have eq := congrArg Mark.seen (actual h k false false)
  change extract x unseen false false = _ at eq
  unfold changed
  rw [(replay h).1,(replay h).2,eq,(settlement h k).2.2.1]
  exact ⟨rfl,rfl,rfl⟩

-- A charged prediction interface. It takes the cheap pair first.
-- The caller supplies a lookup only when the two paid amounts differ.
def execute (rule : Rule) (a c : Bool) (lookup : Unit → Bool) : Bool × Nat :=
  let eval := fun b => predict rule (encode dispatcher ⟨a,c,false,b⟩)
  if a == c then (eval true,0) else (eval (lookup ()),1)

theorem price {x : Three} (h : Valid false x) (i : Input) :
    (choose (changed x)).1.map (fun z =>
      execute z.2 i.paidA i.paidC (fun _ => i.firstID)) =
      some (fixed i,(i.paidA != i.paidC).toNat) := by
  rw [(discovery h).2.2.1]
  rcases i with ⟨a,c,w,b⟩
  cases a <;> cases c <;> cases b <;> rfl

#print axioms witness
#print axioms insufficient
#print axioms settlement
#print axioms actual
#print axioms completed
#print axioms invitation
#print axioms collision
#print axioms replay
#print axioms before
#print axioms discovery
#print axioms oldRule
#print axioms tie
#print axioms exactAfter
#print axioms heldOut
#print axioms falseLead
#print axioms price
end AskAgain
