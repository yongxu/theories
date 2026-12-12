import ClockCost

/-!
Change the recording permission from the start. Which of the two
passes should be retained? Both owners keep their original positions.
-/
namespace KeepLook
open VoiceOverlap LearnContact RememberLook BillAction SoloClock ClockCost ClockAction
open Ticket Shift

-- A baseline for a dispatcher who already understands payment and order.
def payerSawDark (r : Round) (byA : Bool) :=
  !(if byA then r.pre.2.1 else r.pre.2.2.2.2.1)

theorem oneBit {x : Three} (h : Valid false x) (c : Shift) (a : Ticket) (b : Bool) :
    payerSawDark (play x c a b) b = answer x c a b := by
  unfold payerSawDark
  rw [capture h,(paid h c a b).1]
  cases b <;> cases label c a _ <;> rfl

-- The fitter gets the two raw observations and a delayed report, with
-- no time, payer, script, or clock. It tries the later view first.
abbrev Entry := Panel × Panel × Bool
abbrev Log := List Entry

def data (log : Log) (early : Bool) : List Receipt :=
  log.map fun r => (if early then r.1 else r.2.1,r.2.2)

def select (log : Log) (prefer : Bool) : Option (Bool × Rule) :=
  match learn (data log prefer) with
  | some f => some (prefer,f)
  | none => (learn (data log (!prefer))).map (Prod.mk (!prefer))

def decideWith (log : Log) (r : Round) : Bool :=
  match select log false with
  | none => false
  | some (early,f) => predict f (if early then r.pre else r.note.1)

def entry (x : Three) (c : Shift) (a : Ticket) (b : Bool) : Entry :=
  let r := play x c a b
  (r.pre,r.note.1,late r.world)

def archive (x : Three) :=
  let y := resume x s3 mid true
  (resume y s0 mid true,[entry x s3 mid true,entry y s0 mid true])

def p := six on on
def q := six off on
def r := six on off
def pair : Log := [(p,q,false),(q,q,true)]
def three : Log := pair ++ [(r,r,true)]

private theorem seen {x : Three} (h : Valid false x) (c : Shift) (a : Ticket) (b : Bool) :
    entry x c a b = (initialPanel false b (label c a b),(note b).1,label c a b) := by
  unfold entry
  dsimp only
  rw [capture h,(played h c a b).2]
  exact congrArg (fun l => (_,_,l)) (paid h c a b).1

theorem collected {x : Three} (h : Valid false x) :
    Valid false (archive x).1 ∧ (archive x).2 = pair ∧
    data (archive x).2 true = ChooseTrial.old := by
  have a := (paid h s3 mid true).2.1
  have b := (paid a s0 mid true).2.1
  have w : (archive x).2 = pair := by
    unfold archive
    dsimp only
    rw [seen h,seen a]
    rfl
  refine ⟨b,w,?_⟩
  rw [w]
  exact learned.2.1.symm

-- The two later notes alone defeat every Boolean reader. Either
-- tie-breaking order recovers the same earlier phase and clause.
theorem learnsWhen (prefer : Bool) :
    (∀ f : Panel → Bool, ¬ ChooseTrial.fits f (data pair false)) ∧
    learn (data pair false) = none ∧
    select pair prefer = some (true,[[(.oldSide,false)]]) ∧
    select three prefer = some (true,[[(.oldSide,false)],[(.nowSide,false)]]) := by
  refine ⟨fun f ok => ?_,rfl,?_,?_⟩
  · have a := ok q false (.head _)
    have b := ok q true (.tail _ (.head _))
    exact Bool.noConfusion (a.symm.trans b)
  · cases prefer <;> rfl
  · cases prefer <;> rfl

-- Sending the report is possible after an actual maintenance choice.
-- A veto of the extra payment affects the next opening, even if A reports.
structure Result where
  world : Three
  log : Log
  score : Score

def move (x : Three) (log : Log) (c : Shift) (a : Ticket) (b : Bool)
    (v : Consent) (m heard : Bool) : Result :=
  let z := play x c a b
  let useB := decideWith log z
  ⟨next z.world useB v m,
    if !useB && heard then log ++ [entry x c a b] else log,act z.world useB v m⟩

-- Hold out the first change of payer. The previously sufficient bit
-- loses B's visit. That very choice permits A's delayed report.
def learnThird (x : Three) (v : Consent) (heard : Bool) :=
  let s := archive x
  move s.1 s.2 s3 mid false v false heard

private theorem miss {x : Three} (h : Valid false x) (v : Consent) (heard : Bool) :
    let z := move x pair s3 mid false v false heard
    z.world = next (play x s3 mid false).world false v false ∧
    z.score = (false,1 + v.c.toNat,v.c) ∧ z.log = if heard then three else pair := by
  have no : decideWith pair (play x s3 mid false) = false := by
    unfold decideWith
    rw [(learnsWhen false).2.2.1,capture h]
    rfl
  unfold move
  dsimp only
  rw [no,seen h]
  refine ⟨rfl,(outcomes (played h s3 mid false).1 v false).2,?_⟩
  cases heard <;> rfl

theorem correction {x : Three} (h : Valid false x) (v : Consent) (heard : Bool) :
    let z := learnThird x v heard
    (data (archive x).2 true).any (fun u => u.1 == (play (archive x).1 s3 mid false).pre)
      = false ∧
    z.world = (learnThird x v (!heard)).world ∧ Valid (!v.c) z.world ∧
    z.score = (false,1 + v.c.toNat,v.c) ∧ z.log = if heard then three else pair := by
  obtain ⟨u,k,_⟩ := collected h
  have j := miss u v heard
  have n := miss u v (!heard)
  have w := (played u s3 mid false).1
  have z := (accounting w false v false).1
  rw [(outcomes w v false).2] at z
  unfold learnThird
  dsimp only
  rw [k,capture u]
  refine ⟨rfl,j.1.trans n.1.symm,?_,j.2⟩
  rw [j.1]
  exact z

#print axioms oneBit
#print axioms collected
#print axioms learnsWhen
#print axioms correction
end KeepLook
