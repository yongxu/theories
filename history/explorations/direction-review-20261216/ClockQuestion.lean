import ClockLesson

/-!
The new job has no label at decision time. A holds a sheet of past
observations and feedback with A's own two fields. Each other party
may fit its own sheet on the public disagreements and advertise a fit.
The fitting rule, fields, pooling convention and permissions are given.
-/
namespace ClockQuestion
open VoiceOverlap LearnContact BillAction SoloClock OpeningReport ClockDesk ClockLesson
open ClockEyes (File file)
open Shift Ticket

inductive Seat where | a | b | c
abbrev Sheet := List (Two × Panel × Bool)

def fields (t : Record) : Seat → Two
  | .a => t.1
  | .b => t.2.1
  | .c => t.2.2

def sheet (d : List Example) (s : Seat) : Sheet :=
  d.map fun e => (fields e.1 s,e.2)

-- No previous fields are inspected to find the contested rows.
def conflicts (d : Sheet) : Sheet :=
  d.filter fun i => d.any fun j => i.2.1 == j.2.1 && i.2.2 != j.2.2

def pack (t : Two) : Panel := (t.1,t.2,false,false,false,false)

def fit (d : Sheet) : Option Rule :=
  learn ((conflicts d).map fun e => (pack e.1,e.2.2))

inductive Advice where
  | known (y : Bool)
  | seek (s : Seat)
  | unknown

def vote (d : Sheet) (split : Unit → Advice) : Advice :=
  match d with
  | [] => .unknown
  | e :: rest =>
      if rest.any fun j => j.2.2 != e.2.2 then split () else .known e.2.2

-- Try the current panel, then A's fields across all contested panels.
-- Ask only if both comparisons split and exactly one fit is advertised.
def consult (d : Sheet) (available : Seat → Bool) (own : Two) (now : Panel) : Advice :=
  vote (d.filter fun e => e.2.1 == now) fun _ =>
    vote ((conflicts d).filter fun e => e.1 == own) fun _ =>
      match [Seat.a,.b,.c].filter available with
      | [] => .unknown
      | [s] => .seek s
      | _ :: _ :: _ => .unknown

def request (d : List Example) (r : File) :=
  consult (sheet d .a) (fun s => (fit (sheet d s)).isSome)
    (r.proposal,r.previousFees.1 == 2) r.present.1

def respond (d : Sheet) (t : Two) :=
  (fit d).map fun f => predict f (pack t)

def either : Rule := [[(.oldSide,true)],[(.oldRight,true)]]

theorem training :
    (conflicts (sheet sixRows .a)).map Prod.snd =
      [(KeepLook.q,true),(KeepLook.r,true),(KeepLook.q,false),(KeepLook.r,false)] ∧
    fit (sheet sixRows .a) = none ∧ fit (sheet sixRows .b) = none ∧
    fit (sheet sixRows .c) = some either := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem learnedBit (p : Past) :
    respond (sheet sixRows .c) (fields (record p) .c) = some (eligible p) := by
  unfold respond
  rw [training.2.2.2,← (records p).2]
  generalize record p = t
  obtain ⟨_,_,u,v⟩ := t
  cases u <;> cases v <;> rfl

private theorem ownFields (p : Past) :
    (p.early,myBill p) = (p.early,p.early && eligible p) := by
  change (record p).1 = _
  rw [← (records p).2,(records p).1]
  unfold light profile
  dsimp only
  cases p.early
  · rfl
  · cases true && p.agree.b && !p.dark && p.agree.a <;> rfl

-- On every admissible file the learned trigger recovers the same
-- boundary as the hand-built rule, without calling that rule.
theorem trigger (p : Past) (c : Shift) (a : Ticket) (b : Bool) :
    request sixRows (file p c a b) =
      match self (file p c a b) with
      | some y => Advice.known y
      | none => Advice.seek .c := by
  rw [answerShape]
  change consult _ _ (p.early,myBill p) (play (start p) c a b).pre = _
  rw [ownFields,capture (opens p)]
  cases p.early <;> cases eligible p <;> cases label c a b <;> cases b <;> rfl

-- The recipient can decline to investigate. A fit is no permission
-- to release a new reply. No reply never counts as a dark reading.
def receive (step : Advice) (check : Bool) (grant : Seat → Bool)
    (reply : Seat → Option Bool) : Option Bool :=
  match step with
  | .known y => some y
  | .unknown => none
  | .seek s => if check && grant s then reply s else none

def decide (d : List Example) (p : Past) (c : Shift) (a : Ticket) (b check : Bool)
    (grant : Seat → Bool) :=
  receive (request d (file p c a b)) check grant
    (fun s => respond (sheet d s) (fields (record p) s))

theorem decision (p : Past) (c : Shift) (a : Ticket) (b check : Bool)
    (grant : Seat → Bool) :
    decide sixRows p c a b check grant =
      if (self (file p c a b)).isSome || (check && grant .c)
      then some (label c a b) else none := by
  unfold decide
  rw [trigger]
  cases e : self (file p c a b) with
  | some y =>
    have eq := (knows p c a b y e).symm.trans (paid (opens p) c a b).1
    rw [eq]
    rfl
  | none =>
    have k : eligible p = label c a b := by
      rw [answerShape] at e
      split at e
      · rename_i h
        revert h
        cases p.early <;> cases eligible p <;> cases label c a b <;>
          intro r <;> first | rfl | exact Bool.noConfusion r
      · exact nomatch e
    change (if check && grant .c then respond (sheet sixRows .c) (fields (record p) .c)
            else none) = _
    rw [learnedBit,k]
    rfl

-- The hand-built criterion here is a comparison, not training data.
theorem asksIff {x : Three} (h : Valid false x) (p : Past) (c : Shift)
    (a : Ticket) (b : Bool) :
    request (ClockLesson.school h false true) (file p c a b) = .seek .c ↔
      ¬ Settled p c a b := by
  rw [(course h).1,trigger]
  cases s : self (file p c a b) with
  | none => exact ⟨fun _ ok => (settledIff p c a b).mp ok s,fun _ => rfl⟩
  | some y =>
    have ok : Settled p c a b := (settledIff p c a b).mpr fun deny =>
      nomatch s.symm.trans deny
    exact ⟨(fun bad => nomatch bad),fun e => False.elim (e ok)⟩

def perform (d : List Example) (p : Past) (c : Shift) (a : Ticket)
    (b check : Bool) (grant : Seat → Bool) (release : Bool)
    (v : Consent) (m : Bool) (n : Nat) : Option Score :=
  if release then (decide d p c a b check grant).map fun y =>
    act (VoiceSplit.wait n (play (start p) c a b).world) y v m
  else none

theorem acts {x : Three} (h : Valid false x) (p : Past) (c : Shift) (a : Ticket)
    (b check : Bool) (grant : Seat → Bool) (release : Bool)
    (v : Consent) (m : Bool) (n : Nat) :
    perform (ClockLesson.school h false true) p c a b check grant release v m n =
      if release && ((self (file p c a b)).isSome || (check && grant .c))
      then some (ClockAction.outcome (label c a b) v) else none := by
  unfold perform
  rw [(course h).1,decision]
  cases release
  · rfl
  · cases (self (file p c a b)).isSome || (check && grant .c)
    · rfl
    · exact congrArg some (ClockReply.defer p c a b m v n).2.1

#print axioms training
#print axioms learnedBit
#print axioms trigger
#print axioms decision
#print axioms asksIff
#print axioms acts
end ClockQuestion
