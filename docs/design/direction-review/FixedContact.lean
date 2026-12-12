import WorkReserve
import EncounterRenewal

/-!
# A fixed coupling, with no policy or payoff

All three lines advance on the same tick. Positions 1 and 2 on either
side are consumed on contact. A coincident work light leaves its site
before the four-neighbour update and reaches one destination afterwards,
at the opposite member of {1,2}. There is no clock input, incoming label
or discretionary write. The destructive contacts and fixed wires are
extra physical rules, not a consequence of an isolated integer line.
-/

namespace FixedContact

open Dao.Core.LocalRegeneration EncounterTrace WorkReserve

abbrev Port := Bool × Bool

def mouth (s : State) : Port := (s 1,s 2)
def any (p : Port) := p.1 || p.2
def pulse (b lit : Bool) : Port := if b then (lit,false) else (false,lit)
def senses (p : Port) (b : Bool) := if b then p.1 else p.2

/-- The first outgoing slot is fed by the second incoming slot. -/
def sendL (s : State) (p : Port) : Port := (s (-7) && p.2, s (-6) && p.1)
def sendR (s : State) (p : Port) : Port := (s (-4) && p.2, s (-5) && p.1)

def leave (s : State) (l r : Port) : State := fun i =>
  if i = -7 then s i && !l.1 else if i = -6 then s i && !l.2
  else if i = -4 then s i && !r.1 else if i = -5 then s i && !r.2 else s i

def receive (s : State) (p : Port) : State := fun i =>
  hit s i || (if i = 1 then p.1 else if i = 2 then p.2 else false)

inductive End where
  | lost | left | right

structure Wires where
  fromL : End
  fromR : End

def wire (e : End) (right : Bool) : Bool :=
  match e with
  | .lost => false
  | .left => !right
  | .right => right

def arriving (f : Wires) (l r dest : Bool) :=
  (l && wire f.fromL dest) || (r && wire f.fromR dest)

def route (f : Wires) (l r : Port) (dest : Bool) : Port :=
  (arriving f l.1 r.1 dest,arriving f l.2 r.2 dest)

def crossed : Wires := ⟨.right,.left⟩

structure Body where
  work : State
  a : State
  b : State

/-- Only an observer computes the two booleans in activity. -/
def activity (w : Body) : Port :=
  (any (sendL w.work (mouth w.a)),any (sendR w.work (mouth w.b)))

def tick (f : Wires) (w : Body) : Body :=
  let l := sendL w.work (mouth w.a)
  let r := sendR w.work (mouth w.b)
  ⟨step (leave w.work l r),receive w.a (route f l r false),receive w.b (route f l r true)⟩

def small (b live : Bool) : State :=
  if b then
    (if live then sites [-10,-9,-6,-5,-2,-1] else sites [-10,-9,-2,-1])
  else
    (if live then sites [-11,-8,-7,-4,-3,0] else sites [-11,-8,-3,0])

/-- The smaller supply and the earlier, actually constructed work line. -/
def source (wide b live : Bool) : State :=
  if wide then (if live then full b else remnant b true true) else small b live

def Clean (s : State) : Prop :=
  (∃ p, Same (hit s) (twice p)) ∨ Same (hit s) (sites [])

def Fits (w : Body) :=
  (∃ wide b live, Same w.work (source wide b live)) ∧ Clean w.a ∧ Clean w.b

theorem receipt {s : State} (h : Clean s) (p : Port) :
    mouth (receive s p) = p ∧ Clean (receive s p) := by
  have cleared : Same (remove [1,2] (receive s p)) (remove [1,2] (hit s)) := by
    intro i
    by_cases u : i = 1
    · rw [u]
      unfold remove
      cases receive s p 1 <;> cases hit s 1 <;> rfl
    by_cases v : i = 2
    · rw [v]
      unfold remove
      cases receive s p 2 <;> cases hit s 2 <;> rfl
    unfold remove receive
    rw [if_neg u,if_neg v]
    cases hit s i <;> rfl
  rcases h with ⟨q,e⟩ | e
  · refine ⟨?_,Or.inl ⟨!q,cleared.step.trans (((e.remove _).step).trans (strikes q).2.2)⟩⟩
    unfold mouth receive
    rw [e 1,e 2]
    cases q <;> rfl
  · refine ⟨?_,Or.inr (cleared.step.trans ((e.remove _).step.trans ?_))⟩
    · unfold mouth receive
      rw [e 1,e 2]
      rfl
    · exact checked rfl (fun _ => rfl)

theorem signals {s : State} {wide b live : Bool} (h : Same s (source wide b live))
    (p q : Port) :
    sendL s p = pulse (!b) (live && senses p b) ∧
    sendR s q = pulse (!b) (live && senses q b) := by
  unfold sendL sendR
  rw [h _,h _,h _,h _]
  cases wide <;> cases b <;> cases live <;> exact ⟨rfl,rfl⟩

private theorem supplyStep (wide b live x y : Bool) :
    Same (step (leave (source wide b live)
        (pulse (!b) (live && x)) (pulse (!b) (live && y))))
      (source wide (!b) (live && !(x && y))) := by
  cases wide <;> cases b <;> cases live <;> cases x <;> cases y <;>
    refine checked rfl ?_ <;> intro n <;>
      match n with | 0 | 1 | 2 | 3 | _+4 => rfl

theorem supply {s : State} {wide b live : Bool} (h : Same s (source wide b live))
    (x y : Bool) :
    Same (step (leave s (pulse (!b) (live && x)) (pulse (!b) (live && y))))
      (source wide (!b) (live && !(x && y))) := by
  apply Same.trans _ (supplyStep wide b live x y)
  apply Same.step
  intro i
  unfold leave
  rw [h i]

def next (f : Wires) (p : Port) : Port :=
  if p.1 && p.2 then (false,false)
  else (arriving f p.1 p.2 false,arriving f p.1 p.2 true)

private theorem sendTo (f : Wires) (b x y d : Bool) :
    route f (pulse b x) (pulse b y) d = pulse b (arriving f x y d) := by
  cases b <;> rfl

private theorem seen (b x : Bool) : any (pulse b x) = x := by cases b <;> cases x <;> rfl

/-- The same two-bit law holds for both sizes, after every possible
rewiring, including loss, local return, crossing and coalescence. -/
theorem reduced (f : Wires) {w : Body} (h : Fits w) :
    Fits (tick f w) ∧ activity (tick f w) = next f (activity w) := by
  obtain ⟨⟨wide,b,live,job⟩,a,c⟩ := h
  obtain ⟨l,r⟩ := signals job (mouth w.a) (mouth w.b)
  unfold tick
  dsimp only
  unfold activity
  rw [l,r,sendTo,sendTo]
  have p := supply job (senses (mouth w.a) b) (senses (mouth w.b) b)
  refine ⟨⟨⟨_,_,_,p⟩,(receipt a _).2,(receipt c _).2⟩,?_⟩
  dsimp only
  rw [(receipt a _).1,(receipt c _).1]
  rw [(signals p _ (false,false)).1,(signals p (false,false) _).2,seen,seen,seen,seen]
  cases b <;> cases live <;> cases u : senses (mouth w.a) _ <;>
    cases v : senses (mouth w.b) _ <;> rfl

/-- A finite word may include interventions on the wiring. -/
theorem trace {w : Body} (h : Fits w) (fs : List Wires) :
    activity (fs.foldl (fun z f => tick f z) w) =
      fs.foldl (fun p f => next f p) (activity w) := by
  induction fs generalizing w with
  | nil => rfl
  | cons f fs ih =>
    rw [List.foldl_cons,List.foldl_cons,ih (reduced f h).1,(reduced f h).2]

#print axioms receipt
#print axioms signals
#print axioms supply
#print axioms reduced
#print axioms trace

end FixedContact
