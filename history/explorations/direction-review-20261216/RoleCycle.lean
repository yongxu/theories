import WorkReserve
import EncounterSuccession

/-!
# A turn paid for by the previous round

Three separate integer lines advance together. The two holders see their
own central right bit and can also compare the two bits. Both records
suffer one hit per round. The struck light is lost. A collected light
may be consumed OR used immediately to renew the holder's own record.
This transport, the damage schedule and the menu are supplied couplings.

The two-bit record is deliberately repurposed. After the first common
hit it ceases to be a protected historical archive. Next round's bit
reports investment this round, even if nobody follows the proposed rule.
-/

namespace RoleCycle

open Dao.Core.LocalRegeneration WorkReserve EncounterStart EncounterSuccession
open EncounterRenewal EncounterTrace

inductive Act where
  | rest | outer | inner | saveOuter | saveInner

def cut : Act → Cut
  | .rest => .skip
  | .outer => .outer
  | .inner => .inner
  | .saveOuter => .outer
  | .saveInner => .inner

def pledge : Act → Bool
  | .rest => false
  | .outer => false
  | .inner => false
  | .saveOuter => true
  | .saveInner => true

def mark (b : Bool) := if b then once else twice
def Flag (t : State) (b : Bool) := ∃ p, Same t (mark b p)

theorem readFlag {s : State} {b : Bool} (h : Flag s b) : right s = b := by
  obtain ⟨p,e⟩ := h
  unfold right
  rw [e 1,e 2]
  cases p <;> cases b <;> rfl

def write (s : State) (paid : Bool) := if paid then renew (hit s) else hit s
def record (s : State) (paid : Bool) := step (step (write s paid))

private theorem cleared {s : State} {b p : Bool} (h : Same s (mark b p)) :
    Same (hit s) (twice (!p)) := by
  apply (h.remove _).step.trans
  cases b
  · exact (strikes p).2.2
  · exact (strikes p).2.1

/-- At the write deadline, a real dark site has to be relit. -/
theorem charge {s : State} {b p : Bool} (h : Same s (mark b p)) :
    hit s (address (hit s)) = false ∧
    ∀ i, Same (addAt (hit s) i) (once (!p)) ↔ i = address (hit s) :=
  (oneWrite (m := true) (p := !p) (cleared h)).2

theorem recordedAt {s : State} {b p : Bool} (e : Same s (mark b p)) (paid : Bool) :
    Same (record s paid) (mark paid (!p)) := by
  have start : Same (write s paid) (mark paid (!p)) := by
    cases paid
    · exact cleared e
    · exact ((charge e).2 _).mpr rfl
  have idleMark (m q : Bool) : Same (step (mark m q)) (mark m (!q)) := by
    cases m
    · exact (cycles q).2.2
    · exact (cycles q).2.1
  have result := (start.step.trans (idleMark _ _)).step.trans (idleMark _ _)
  cases p <;> exact result

theorem recorded {s : State} {b : Bool} (h : Flag s b) (paid : Bool) :
    Flag (record s paid) paid := by
  obtain ⟨_,e⟩ := h
  exact ⟨_,recordedAt e paid⟩

structure World where
  work : State
  tags : Pair

/-- A finite description from the left holder's point of view. -/
inductive Stage where
  | ready (mine other : Bool)
  | spent (mine other : Bool)

def flip : Stage → Stage
  | .ready l r => .ready r l
  | .spent l r => .spent r l

def FitsWorld (w : World) : Stage → Prop
  | .ready l r => (∃ b, Same w.work (full b)) ∧ Flag w.tags.1 l ∧ Flag w.tags.2 r
  | .spent l r => ∃ b, Same w.work (remnant b l r)

def see (w : World) : Stage :=
  let b := w.work 7
  if w.work (JointTrace.pickL b true) then .ready (right w.tags.1) (right w.tags.2)
  else .spent (w.work (JointTrace.pickL b false)) (w.work (JointTrace.pickR b false))

theorem readable {w : World} {s : Stage} (h : FitsWorld w s) : see w = s := by
  unfold see
  dsimp only
  cases s with
  | ready l r =>
    obtain ⟨⟨b,z⟩,u,v⟩ := h
    rw [z 7,(phase b false false).1,z _,(available b true false).1,
      if_pos rfl,readFlag u,readFlag v]
  | spent l r =>
    obtain ⟨b,z⟩ := h
    obtain ⟨off,_,a,c⟩ := stock b l r
    rw [z 7,(phase b l r).2,z _,off,if_neg Bool.false_ne_true,z _,a,z _,c]

/-- No start flag or identity is used. A common hit after the previous
visits activates the distinction even when the last repair was deferred. -/
def launch (s : State) (x : Pair) : World := ⟨s,(hit x.1,hit x.2)⟩

theorem openForUse {s : State} {b r due : Bool} {x : Pair} (job : Same s (full b))
    (prior : Named r due x) : FitsWorld (launch s x) (.ready r (!r)) := by
  obtain ⟨⟨p,h⟩,⟨q,k⟩,_⟩ := prior
  have a := post h
  have c := post k
  refine ⟨⟨b,job⟩,⟨!p,?_⟩,⟨!q,?_⟩⟩
  · cases r <;> exact a
  · cases r <;> exact c

def openHistory (b u v p q : Bool) (first : Visit) (w : List Visit) :=
  launch (DistributedReturn.six b u PlacementTable.B v)
    (w.foldl hand (hand (virgin p q) first))

theorem openHistoryOk (b u v p q : Bool) (first : Visit) (w : List Visit) :
    FitsWorld (openHistory b u v p q first w) (.ready first.1 (!first.1)) :=
  openForUse (reached b u v) (history p q first w)

/-- Physical receipt. A requested but missing light yields no token. -/
def receipt (s : State) (f : Bool → Int) (x : Act) : Bool :=
  match cut x with
  | .skip => false
  | .outer => s (f false)
  | .inner => s (f true)

def pocket (x : Act) (got : Bool) := if got && !(pledge x) then cut x else Cut.skip

def moveWorld (w : World) (x y : Act) : World :=
  let b := w.work 7
  let l := receipt w.work (JointTrace.pickL b) x
  let r := receipt w.work (JointTrace.pickR b) y
  ⟨collect w.work b (cut x) (cut y),
    record w.tags.1 (l && pledge x), record w.tags.2 (r && pledge y)⟩

def consume (w : World) (x : Act) (left : Bool) : Cut :=
  let b := w.work 7
  pocket x (receipt w.work (if left then JointTrace.pickL b else JointTrace.pickR b) x)

def next : Stage → Act → Act → Stage
  | .ready _ _, x, y =>
    if inside (cut x) && inside (cut y) then .spent true true else .ready (pledge x) (pledge y)
  | .spent l r, x, y => .spent (l && !outside (cut x)) (r && !outside (cut y))

def income : Stage → Act → Cut
  | .ready _ _, x => pocket x true
  | .spent l _, x => pocket x (l && outside (cut x))

private theorem real (s : State) (f : Bool → Int) (on : ∀ b, s (f b) = true) (x : Act) :
    (receipt s f x && pledge x) = pledge x ∧ pocket x (receipt s f x) = pocket x true := by
  cases x <;> first | exact ⟨rfl,rfl⟩ |
    (unfold receipt; dsimp only [cut]; rw [on]; exact ⟨rfl,rfl⟩)

private theorem leftOver (s : State) (f : Bool → Int) (l : Bool)
    (off : s (f true) = false) (on : s (f false) = l) (x : Act) :
    receipt s f x = (l && outside (cut x)) := by
  cases x <;> cases l <;> first | rfl | exact on | exact off

/-- Both the next description and BOTH actual incomes are preserved for
all pairs of moves, including failures and attempts at empty sites. -/
theorem realizes {w : World} {a : Stage} (h : FitsWorld w a) (x y : Act) :
    FitsWorld (moveWorld w x y) (next a x y) ∧
    consume w x true = income a x ∧ consume w y false = income (flip a) y := by
  cases a with
  | ready l r =>
    obtain ⟨⟨b,job⟩,f,g⟩ := h
    have clock := (job 7).trans (phase b false false).1
    have L := real _ (JointTrace.pickL b) (fun i => (job _).trans (available b i i).1) x
    have R := real _ (JointTrace.pickR b) (fun i => (job _).trans (available b i i).2.1) y
    unfold moveWorld consume
    rw [clock]
    dsimp only
    rw [L.1,R.1]
    refine ⟨?_,L.2,R.2⟩
    have j := live job (cut x) (cut y)
    unfold outcome at j
    rw [next]
    cases e : (inside (cut x) && inside (cut y)) <;> rw [e] at j
    · exact ⟨⟨!b,j⟩,recorded f _,recorded g _⟩
    · exact ⟨!b,j⟩
  | spent l r =>
    obtain ⟨b,job⟩ := h
    have clock := (job 7).trans (phase b l r).2
    obtain ⟨u,v,j,k⟩ := stock b l r
    have L := leftOver _ (JointTrace.pickL b) l ((job _).trans u) ((job _).trans j) x
    have R := leftOver _ (JointTrace.pickR b) r ((job _).trans v) ((job _).trans k) y
    unfold moveWorld consume
    rw [clock]
    exact ⟨⟨!b,depleted job _ _⟩,congrArg (pocket x) L,congrArg (pocket y) R⟩

def localAct (lit : Bool) : Act := if lit then .inner else .saveOuter

def takeTurns (w : World) :=
  moveWorld w (localAct (right w.tags.1)) (localAct (right w.tags.2))

theorem swapRoles {w : World} {l : Bool} (h : FitsWorld w (.ready l (!l))) :
    FitsWorld (takeTurns w) (.ready (!l) l) ∧
    consume w (localAct (right w.tags.1)) true = (if l then Cut.inner else Cut.skip) ∧
    consume w (localAct (right w.tags.2)) false = (if l then Cut.skip else Cut.inner) := by
  unfold takeTurns
  rw [readFlag h.2.1,readFlag h.2.2]
  cases l <;> exact realizes h _ _

def runRounds (w : World) : Nat → World
  | 0 => w
  | n+1 => takeTurns (runRounds w n)

theorem throughTurnover {w : World} {l : Bool} (h : FitsWorld w (.ready l (!l))) (n : Nat) :
    FitsWorld (runRounds w n) (.ready (advance l n) (!(advance l n))) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have e := (swapRoles ih).1
    rw [advance]
    cases g : advance l n <;> rw [g] at e <;> exact e

#print axioms charge
#print axioms readFlag
#print axioms readable
#print axioms recordedAt
#print axioms recorded
#print axioms openHistoryOk
#print axioms realizes
#print axioms swapRoles
#print axioms throughTurnover

end RoleCycle
