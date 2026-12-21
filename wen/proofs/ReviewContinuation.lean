import Dao.Core.Kernel.Continuation
import Lean.Data.Json

/-!
What must survive a handoff to answer "would this word replay successfully and
be ready?" for every finite continuation? One draft before execution, three
named seats, fresh ballots in delivery order, and no limit on fresh numbers.
A rejected word has no successful extension. Real sequence numbers, stale or
conflicting mail, version changes and conditions outside replayConsent are
out of scope. The words are tests of a model. Access to other seats' actions
and the willingness to take them do not follow.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace ReviewContinuation

open Dao.Core.Kernel.Continuation Dao.Core.Kernel.Observation

inductive Seat where | a | b | c

structure Seats where
  a : Bool
  b : Bool
  c : Bool

def Seats.get (s : Seats) : Seat → Bool
  | .a => s.a
  | .b => s.b
  | .c => s.c

def Seats.set (s : Seats) (i : Seat) (v : Bool) : Seats :=
  match i with
  | .a => {s with a := v}
  | .b => {s with b := v}
  | .c => {s with c := v}

private theorem seatsEq (s t : Seats) (h : ∀ i, s.get i = t.get i) : s = t := by
  change Seats.mk s.a s.b s.c = Seats.mk t.a t.b t.c
  rw [show s.a = t.a from h .a, show s.b = t.b from h .b, show s.c = t.c from h .c]

inductive Quorum where | one | two | three

def Quorum.size : Quorum → Nat
  | .one => 1
  | .two => 2
  | .three => 3

structure Review where
  quorum : Quorum
  active : Seats
  paused : Seats

inductive Event where
  | ballot (i : Seat) (endorse : Bool)
  | hold (i : Seat) (pause : Bool)

def step : Option Review → Event → Option Review
  | none, _ => none
  | some r, .ballot i v => some {r with active := r.active.set i v}
  | some r, .hold i v =>
    if r.paused.get i == v then none else some {r with paused := r.paused.set i v}

def ready : Option Review → Bool
  | none => false
  | some r =>
    let v := r.active
    !(r.paused.a || r.paused.b || r.paused.c) &&
      decide (r.quorum.size ≤ v.a.toNat + v.b.toNat + v.c.toNat)

def ask (_ : Unit) (s : Option Review) : Prop := ready s = true

private def holds (p : Seats) (pause : Bool) : List Event :=
  (if p.a then [.hold .a pause] else []) ++ (if p.b then [.hold .b pause] else []) ++
    (if p.c then [.hold .c pause] else [])

private def fill (a b c : Bool) : List Event := [.ballot .a a, .ballot .b b, .ballot .c c]

private def empty : Seats := ⟨false, false, false⟩

private theorem clearOwn (q : Quorum) (v p : Seats) :
    (holds p false).foldl step (some ⟨q, v, p⟩) = some ⟨q, v, empty⟩ := by
  obtain ⟨a,b,c⟩ := p
  cases a <;> cases b <;> cases c <;> rfl

private theorem stuck (w : List Event) : w.foldl step none = none := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem advance {s t : Option Review} (h : Same step ask s t) (w : List Event) :
    Same step ask (w.foldl step s) (w.foldl step t) := by
  induction w generalizing s t with
  | nil => exact h
  | cons e _ ih => exact ih (sameStep h e)

/-- Every live state can still reach readiness in this action language. -/
private theorem live {s t : Option Review} (h : Same step ask s t) : s.isSome = t.isSome := by
  have possible (q : Quorum) (v p : Seats) :
      ¬ Same step ask (some ⟨q, v, p⟩) none := by
    intro eq
    have both := advance eq (holds p false)
    rw [clearOwn, stuck] at both
    exact nomatch (both (fill true true true, ())).mp (by cases q <;> rfl)
  match s, t with
  | none, none | some _, some _ => rfl
  | some ⟨q,v,p⟩, none => exact False.elim (possible q v p h)
  | none, some ⟨q,v,p⟩ => exact False.elim (possible q v p (fun k => (h k).symm))

private theorem readEq {s t : Option Review} (h : Same step ask s t) (w : List Event) :
    ready (w.foldl step s) = ready (w.foldl step t) := by
  have eq (a b : Bool) (test : a = true ↔ b = true) : a = b := by
    cases a <;> cases b
    · rfl
    · exact test.mpr rfl
    · exact (test.mp rfl).symm
    · rfl
  exact eq _ _ (h (w, ()))

private def inferQuorum (one two : Bool) : Quorum :=
  if one then .one else if two then .two else .three

private theorem readQuorum (q : Quorum) (v : Seats) :
    let s : Option Review := some ⟨q,v,empty⟩
    inferQuorum (ready ((fill true false false).foldl step s))
      (ready ((fill true true false).foldl step s)) = q := by
  cases q <;> rfl

/-- Leave one seat untouched. Set exactly quorum minus one of the others. -/
private def pivotal (q : Quorum) (i : Seat) : List Event :=
  let x := decide (2 ≤ q.size)
  let y := decide (3 ≤ q.size)
  match i with
  | .a => [.ballot .b x, .ballot .c y]
  | .b => [.ballot .a x, .ballot .c y]
  | .c => [.ballot .a x, .ballot .b y]

private theorem readSeat (q : Quorum) (v : Seats) (i : Seat) :
    ready ((pivotal q i).foldl step (some ⟨q, v, empty⟩)) = v.get i := by
  obtain ⟨a,b,c⟩ := v
  cases i
  · cases q <;> cases a <;> rfl
  · cases q <;> cases b <;> rfl
  · cases q <;> cases c <;> rfl

/-- Resuming identifies each outstanding hold. After clearing those, ballots
can test the threshold, then make any one seat decisive. -/
theorem sameIff (s t : Option Review) : Same step ask s t ↔ s = t := by
  refine ⟨fun h => ?_, by rintro rfl k; exact Iff.rfl⟩
  have valid := live h
  match s, t with
  | none, none => rfl
  | none, some _ | some _, none => exact nomatch valid
  | some ⟨q,v,p⟩, some ⟨r,u,l⟩ =>
    have pauses : p = l := by
      apply seatsEq
      intro i
      have legal := live (sameStep h (.hold i false))
      dsimp only [step] at legal
      cases a : p.get i <;> cases b : l.get i <;> first
        | rfl
        | rw [a, b] at legal; exact nomatch legal
    subst l
    have both := advance h (holds p false)
    rw [clearOwn, clearOwn] at both
    have threshold : q = r := by
      rw [← readQuorum q v, ← readQuorum r u, readEq both, readEq both]
    subst r
    have votes : v = u := by
      apply seatsEq
      intro i
      rw [← readSeat q v i, ← readSeat q u i]
      exact readEq both _
    subst u
    rfl

/-- A proposal starts empty. Store the log newest first so adding an event
is constant time. The fold replays oldest first. -/
structure History where
  quorum : Quorum
  newestFirst : List Event

def record (h : History) (e : Event) : History := ⟨h.quorum, e :: h.newestFirst⟩

def History.project (h : History) : Option Review :=
  h.newestFirst.foldr (fun e s => step s e) (some ⟨h.quorum, empty, empty⟩)

def witness (q : Quorum) (v p : Seats) : History :=
  ⟨q, holds p true ++ fill v.a v.b v.c⟩

/-- The log used for the JS comparison realizes every live projection. -/
theorem reachable (q : Quorum) (v p : Seats) :
    (witness q v p).project = some ⟨q, v, p⟩ := by
  obtain ⟨a,b,c⟩ := p
  cases a <;> cases b <;> cases c <;> rfl

private theorem replay (w : List Event) (h : History) :
    (w.foldl record h).project = w.foldl step h.project := by
  induction w generalizing h with
  | nil => rfl
  | cons e _ ih => exact ih (record h e)

/-- A summary can answer every test iff equal summaries have equal projections.
A failed prefix has its own outcome. Different histories with the same
projection can share a summary, including redundant or withdrawn votes. -/
theorem exactIff {X : Type} (encode : History → X) :
    ExactSummary (after record (fun c h => ask c h.project)) encode ↔
      ∀ s t, encode s = encode t → s.project = t.project := by
  apply (exactSummaryIffSame _ _ _).trans
  constructor
  · intro h s t eq
    apply (sameIff _ _).mp
    intro k
    have test := h s t eq k
    dsimp only [after] at test
    rw [replay, replay] at test
    exact test
  · intro h s t eq k
    dsimp only [after]
    rw [replay, replay, h s t eq]

/-- The same valid release reveals either a withdrawal or an additional hold.
The option distinguishes failure to replay from a valid "still waiting". -/
theorem releaseSplits :
    let base : Option Review := some ⟨.two, ⟨true,true,false⟩, empty⟩
    let b := step base (.hold .b true)
    let c := step base (.hold .c true)
    let result (s : Option Review) := s.map (fun r => ready (some r))
    let test (s : Option Review) (i : Seat) := (result s, result (step s (.hold i false)))
    test c .c = (some false, some true) ∧
    test (step c (.ballot .b false)) .c = (some false, some false) ∧
    test b .b = (some false, some true) ∧
    test (step b (.hold .c true)) .b = (some false, some false) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- If only words legal on *both* sides count, holds by B versus C
cannot be told apart by readiness. Neither hold can be lifted jointly. -/
theorem jointlyLegal (w : List Event) (q : Quorum) (v : Seats) (a : Bool) (s t : Review)
    (left : w.foldl step (some ⟨q, v, ⟨a,true,false⟩⟩) = some s)
    (right : w.foldl step (some ⟨q, v, ⟨a,false,true⟩⟩) = some t) :
    ready (some s) = false ∧ ready (some t) = false := by
  induction w generalizing v a with
  | nil =>
    cases left
    cases right
    cases a <;> exact ⟨rfl,rfl⟩
  | cons e w ih =>
    have invalid {r : Review} (h : w.foldl step none = some r) : False := by
      rw [stuck] at h
      exact nomatch h
    cases e with
    | ballot i x => exact ih (v.set i x) a left right
    | hold i x =>
      cases i <;> cases x <;> cases a <;> first
        | exact (invalid left).elim
        | exact (invalid right).elim
        | exact ih v true left right
        | exact ih v false left right

#print axioms sameIff
#print axioms reachable
#print axioms exactIff
#print axioms releaseSplits
#print axioms jointlyLegal

/- Finite comparison with replayConsent. Emit each starting projection, then
   all twelve one-step projections. JSON null means replay was rejected. -/
private def groups : List Seats :=
  let bit := [false, true]
  bit.flatMap fun a => bit.flatMap fun b => bit.map fun c => ⟨a,b,c⟩

private def names (v : Seats) : List String :=
  (if v.a then ["甲"] else []) ++ (if v.b then ["乙"] else []) ++ (if v.c then ["丙"] else [])

private def snapshot : Option Review → Lean.Json
  | none => .null
  | some r => Lean.Json.mkObj [
      ("quorum", Lean.toJson r.quorum.size), ("active", Lean.toJson (names r.active)),
      ("paused", Lean.toJson (names r.paused)), ("ready", Lean.toJson (ready (some r)))]

def rows : List (List Lean.Json) :=
  let events : List Event := [Seat.a, .b, .c].flatMap fun i =>
    [.ballot i true, .ballot i false, .hold i true, .hold i false]
  [Quorum.one, .two, .three].flatMap fun q => groups.flatMap fun v => groups.map fun p =>
    let s := (witness q v p).project
    snapshot s :: events.map (fun e => snapshot (step s e))

end ReviewContinuation

def main (args : List String) : IO Unit := do
  let [dest] := args | throw (IO.userError "expected one output path")
  IO.FS.writeFile dest (Lean.toJson ReviewContinuation.rows).compress
