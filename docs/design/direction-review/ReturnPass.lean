/-!
# One carrier can both replenish a source and turn its next delivery

An independent discrete process. Tags are for tracing carriers only.
No route is chosen by a tag, a score, a detector of success or a goal.
The geometry of the passage, expiry times and clock are supplied.
-/

namespace ReturnPass

inductive Piece where
  | a | b | c

open Piece

inductive Cell where
  | empty | last (p : Piece) | spare (p : Piece)

open Cell

def idle : Cell → Cell
  | .spare p => .last p
  | .empty | .last _ => .empty

def held : Cell → Option Piece
  | .empty => none
  | .last p | .spare p => some p

structure State where
  stock : List Piece
  right : Bool
  leftCell : Cell
  rightCell : Cell

/-- A normal outbound passage turns the vane. The return path can be
altered without altering the outbound path. A pin fixes it both ways. -/
inductive Path where
  | normal | bypass | lostAfterTurn | pinned

def cross (r : Bool) := !r

def out (path : Path) (r : Bool) :=
  match path with
  | .pinned => r
  | .normal | .bypass | .lostAfterTurn => cross r

def back (path : Path) (r : Bool) (queue : List Piece) (old : Option Piece) :
    Bool × List Piece :=
  match old with
  | none => (r,queue)
  | some p =>
    match path with
    | .normal => (cross r,queue ++ [p])
    | .bypass | .pinned => (r,queue ++ [p])
    | .lostAfterTurn => (cross r,queue)

/-- First displace a resident, if present. Unvisited cells age once.
The left cell has one spare tick. The right one has it only if wide.
The outgoing route does not inspect the cells. -/
def tick (wide : Bool) (path : Path) (s : State) : State :=
  match s.stock with
  | [] => ⟨[],s.right,idle s.leftCell,idle s.rightCell⟩
  | p :: rest =>
    let r := out path s.right
    if s.right then
      let z := back path r rest (held s.rightCell)
      ⟨z.2,z.1,idle s.leftCell,if wide then spare p else last p⟩
    else
      let z := back path r rest (held s.leftCell)
      ⟨z.2,z.1,spare p,idle s.rightCell⟩

/-- This is the observer's question, not a test executed by the vane.
On a tick with a delivery, exactly when will the next direction be
the same? An old resident, however close to expiry, is enough. -/
theorem reuse (w r : Bool) (p : Piece) (q : List Piece) (l t : Cell) :
    (tick w .normal ⟨p :: q,r,l,t⟩).right = r ↔
      held (if r then t else l) ≠ none := by
  cases r
  · cases l
    · exact ⟨fun bad => Bool.noConfusion bad,fun bad => False.elim (bad rfl)⟩
    all_goals exact ⟨fun _ bad => (nomatch bad),fun _ => rfl⟩
  · cases t
    · exact ⟨fun bad => Bool.noConfusion bad,fun bad => False.elim (bad rfl)⟩
    all_goals exact ⟨fun _ bad => (nomatch bad),fun _ => rfl⟩

def seed : State := ⟨[a,b,c],false,empty,empty⟩
def two (w : Bool) := tick w .normal (tick w .normal seed)
def run (w : Bool) (k : Path) (s : State) (n : Nat) := Nat.repeat (tick w k) n s

/-- Nothing has returned before the third delivery. -/
theorem start (w : Bool) :
    tick w .normal seed = ⟨[b,c],true,spare a,empty⟩ ∧
    two w = ⟨[c],false,last a,if w then spare b else last b⟩ := by
  cases w <;> exact ⟨rfl,rfl⟩

/-- The next three histories share the entire outbound event. -/
theorem separate :
    tick false .normal (two false) = ⟨[a],false,spare c,empty⟩ ∧
    tick false .bypass (two false) = ⟨[a],true,spare c,empty⟩ ∧
    tick false .lostAfterTurn (two false) = ⟨[],false,spare c,empty⟩ :=
  ⟨rfl,rfl,rfl⟩

/-- For all future ticks the source and left cell exchange their
actual occupants. The same observation of one unit hides this exchange. -/
def loop (u v : Piece) : State := ⟨[u],false,spare v,empty⟩

theorem exchange (w : Bool) (u v : Piece) :
    tick w .normal (loop u v) = loop v u := rfl

theorem persists (w : Bool) (u v : Piece) (n : Nat) :
    run w .normal (loop u v) n = loop u v ∨
    run w .normal (loop u v) n = loop v u := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    change tick w .normal (run w .normal (loop u v) n) = _ ∨
      tick w .normal (run w .normal (loop u v) n) = _
    rcases ih with e | e
    · exact .inr (congrArg (tick w .normal) e)
    · exact .inl (congrArg (tick w .normal) e)

def gone (r : Bool) : State := ⟨[],r,empty,empty⟩

theorem staysGone (w : Bool) (k : Path) (r : Bool) :
    tick w k (gone r) = gone r := rfl

/-- Alter just one return, then restore the entire old law. Bypass means
no missing carrier at the handoff. Losing it after crossing leaves the old
direction intact. Each break alone ends the exchange, even much later. -/
theorem breakOnce (w : Bool) (u v : Piece) :
    tick w .bypass (loop u v) = ⟨[v],true,spare u,empty⟩ ∧
    tick w .lostAfterTurn (loop u v) = ⟨[],false,spare u,empty⟩ ∧
    run w .normal (tick w .bypass (loop u v)) 3 = gone false ∧
    run w .normal (tick w .lostAfterTurn (loop u v)) 2 = gone false := by
  cases w <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem firstBreak :
    tick false .normal (tick false .bypass (two false)) =
        ⟨[],false,last c,last a⟩ ∧
    run false .normal (tick false .bypass (two false)) 2 = gone false ∧
    run false .normal (tick false .lostAfterTurn (two false)) 2 = gone false :=
  ⟨rfl,rfl,rfl⟩

/-- With both cells long enough to wait through one skipped visit, the
first return still locks the ordinary system to one side. -/
theorem abandoned :
    tick true .normal (two true) = ⟨[a],false,spare c,last b⟩ ∧
    run true .normal (two true) 2 = loop c a :=
  ⟨rfl,rfl⟩

/-- One repeated intervention: let each displaced piece return by a path
that misses the vane. Both cells remain occupied. Reorienting the whole
description is unnecessary: the right-going state is the second clause. -/
def alternating : Bool → Piece → Piece → Piece → State
  | false,u,v,z => ⟨[u],false,last v,spare z⟩
  | true,u,v,z => ⟨[u],true,spare z,last v⟩

theorem turns (r : Bool) (u v z : Piece) :
    tick true .bypass (alternating r u v z) = alternating (!r) v z u := by
  cases r <;> rfl

theorem both (n : Nat) :
    ∃ r u v z, run true .bypass (two true) n = alternating r u v z := by
  induction n with
  | zero => exact ⟨false,c,a,b,rfl⟩
  | succ n ih =>
    obtain ⟨r,u,v,z,e⟩ := ih
    exact ⟨!r,v,z,u,(congrArg (tick true .bypass) e).trans (turns r u v z)⟩

/-- Locking the vane from the very beginning works even for a short
cell. Persistence alone cannot diagnose discrimination. -/
def fixed (r : Bool) (u v z : Piece) : State :=
  if r then ⟨[u,v],true,empty,last z⟩ else ⟨[u,v],false,spare z,empty⟩

theorem pin (r : Bool) :
    tick false .pinned ⟨[a,b,c],r,empty,empty⟩ = fixed r b c a ∧
    ∀ u v z, tick false .pinned (fixed r u v z) = fixed r v z u := by
  cases r <;> exact ⟨rfl,fun _ _ _ => rfl⟩

/-- After the first ordinary displacement the other cell is either on
its last tick or empty. The next ordinary return visits the left again. -/
def thin : Option Piece → Cell
  | none => empty
  | some p => last p

theorem afterFirst (n : Nat) :
    ∃ u v z, run true .normal (two true) (n+1) = ⟨[u],false,spare v,thin z⟩ := by
  induction n with
  | zero => exact ⟨a,c,some b,rfl⟩
  | succ n ih =>
    obtain ⟨u,v,z,e⟩ := ih
    refine ⟨v,u,none,(congrArg (tick true .normal) e).trans ?_⟩
    cases z <;> rfl

theorem sameStock (n : Nat) :
    (run true .normal (two true) n).stock.length = 1 ∧
    (run true .bypass (two true) n).stock.length = 1 := by
  constructor
  · cases n with
    | zero => rfl
    | succ n =>
      obtain ⟨_,_,_,e⟩ := afterFirst n
      rw [e]
      rfl
  · obtain ⟨r,_,_,_,e⟩ := both n
    rw [e]
    cases r <;> rfl

/-- Intervene at *any* later tick. A permanent bypass is now fatal,
despite the unchanged one-piece stock immediately before the change. -/
theorem late (n : Nat) :
    run true .bypass (run true .normal (two true) (n+1)) 4 = gone false := by
  obtain ⟨_,_,z,e⟩ := afterFirst n
  rw [e]
  cases z <;> rfl

/-- Exact timing boundary for switching once, permanently, at or
after the first two deliveries. No claim about other interventions. -/
theorem window (n : Nat) :
    (∀ k, (run true .bypass (run true .normal (two true) n) k).stock.length = 1) ↔ n = 0 := by
  cases n with
  | zero => exact ⟨fun _ => rfl,fun _ k => (sameStock k).2⟩
  | succ n =>
    constructor
    · intro h
      have atFour := h 4
      rw [late] at atFour
      exact Nat.noConfusion (show 0 = 1 from atFour)
    · intro impossible
      exact Nat.noConfusion impossible

#print axioms reuse
#print axioms start
#print axioms separate
#print axioms exchange
#print axioms persists
#print axioms staysGone
#print axioms breakOnce
#print axioms firstBreak
#print axioms abandoned
#print axioms turns
#print axioms both
#print axioms pin
#print axioms afterFirst
#print axioms sameStock
#print axioms late
#print axioms window

end ReturnPass
