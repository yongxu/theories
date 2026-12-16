import SoloClock

/-!
Four earlier timetables supply actual examples. The old keeper can group
visits on the same timetable, but does not tell the reader C's time.
Only the middle ticket is repeated after exchanging the advance.
-/
namespace ClockArchive
open VoiceOverlap LearnContact RememberLook SoloClock
open Ticket Shift

abbrev Word := Bool × Bool × Bool
def read (w : Word) : Ticket → Bool
  | left => w.1
  | mid => w.2.1
  | right => w.2.2

structure Card where
  word : Word
  usual : Panel
  changed : Panel
  reply : Bool

-- The four jobs run in order, including the maintenance between jobs.
def day (x : Three) (c : Shift) : Three × Card :=
  let y := resume x c left true
  let z := resume y c mid true
  let u := resume z c right true
  (resume u c mid false,
   ⟨(answer x c left true,answer y c mid true,answer z c right true),
    (play y c mid true).note.1,(play u c mid false).note.1,answer u c mid false⟩)

def collect (x : Three) : List Shift → Three × List Card
  | [] => (x,[])
  | c :: cs =>
    let d := day x c
    let rest := collect d.1 cs
    (rest.1,d.2 :: rest.2)

-- Truth tables appear only in proofs. The reader receives cards.
def pattern (c : Shift) : Word :=
  (label c left true,label c mid true,label c right true)
def card (c : Shift) : Card :=
  ⟨pattern c,(note true).1,(note false).1,label c mid false⟩

private theorem oneDay {x : Three} (h : Valid false x) (c : Shift) :
    Valid false (day x c).1 ∧ (day x c).2 = card c := by
  have a := paid h c left true
  have b := paid a.2.1 c mid true
  have e := paid b.2.1 c right true
  have f := paid e.2.1 c mid false
  refine ⟨f.2.1,?_⟩
  unfold day
  dsimp only
  rw [a.1,b.1,e.1,f.1,(played a.2.1 c mid true).2,(played e.2.1 c mid false).2]
  rfl

theorem progress {x : Three} (h : Valid false x) (cs : List Shift) :
    Valid false (collect x cs).1 ∧ (collect x cs).2 = cs.map card := by
  induction cs generalizing x with
  | nil => exact ⟨h,rfl⟩
  | cons c cs ih =>
    obtain ⟨u,e⟩ := oneDay h c
    obtain ⟨v,f⟩ := ih u
    exact ⟨v,(congrArg (fun k => k :: (collect (day x c).1 cs).2) e).trans
      (congrArg (List.cons (card c)) f)⟩

def past := [s1,s3,s0,s2]
def history (z : Three) := collect z past

-- Two bits identify this ticket, three come from A's own eyes, one
-- is the old (or now predicted) response under A's advance.
def features (a : Ticket) (p : Panel) (prior : Bool) : Panel :=
  (p.1,p.2.1,p.2.2.1,Ticket.casesOn a true false false,
    Ticket.casesOn a false false true,prior)

def pairs (k : Card) : List Receipt :=
  [(features mid k.usual k.word.2.1,k.word.2.1),
   (features mid k.changed k.word.2.1,k.reply)]
def training (old : List Card) := old.flatMap pairs
def fit (old : List Card) := (learn (training old)).getD []
def words (old : List Card) := old.map Card.word

-- No new rule syntax or fitting routine is supplied.
def sample : List Word :=
  [(false,true,true),(false,false,false),(true,true,true),(false,false,true)]

theorem actual {x : Three} (h : Valid false x) :
    Valid false (history x).1 ∧ words (history x).2 = sample ∧
    learn (training (history x).2) =
      some [[(.oldSide,false),(.prior,true)],[(.oldSide,true),(.prior,false)],
            [(.oldSide,false),(.prior,true)],[(.oldSide,true),(.prior,false)]] := by
  have j := progress h past
  refine ⟨j.1,?_⟩
  have e : (history x).2 = past.map card := j.2
  rw [e]
  exact ⟨rfl,rfl⟩

theorem reuse {x : Three} (h : Valid false x) (c : Shift) (a : Ticket) (b : Bool) :
    predict (fit (history x).2) (features a (note b).1 (read (pattern c) a)) =
      label c a b := by
  unfold fit
  rw [(actual h).2.2]
  cases c <;> cases a <;> cases b <;> rfl

-- At either outer ticket the transferred features are fresh, even
-- relative to ALL the old jobs. No non-middle advance by C occurred.
theorem fresh {x : Three} (h : Valid false x) (a : Ticket) (e : a ≠ mid) (p : Bool) :
    (training (history x).2).any
      (fun r => r.1 == features a (note false).1 p) = false ∧
    (note true).1 ≠ (note false).1 := by
  have k : (history x).2 = past.map card := (progress h past).2
  rw [k]
  cases a
  · exact ⟨by cases p <;> rfl,fun bad => Bool.noConfusion
      (congrArg (fun w : Panel => w.2.1) bad)⟩
  · exact False.elim (e rfl)
  · exact ⟨by cases p <;> rfl,fun bad => Bool.noConfusion
      (congrArg (fun w : Panel => w.2.1) bad)⟩

#print axioms progress
#print axioms actual
#print axioms reuse
#print axioms fresh
end ClockArchive
