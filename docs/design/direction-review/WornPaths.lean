import FixedContact
import LearnContact

/-!
# The first use leaves a route

At the left there is now only one physical pickup, −7. At the right
only −5. A gated pickup transfers that very light to the next gate and
the supply line advances once. A local return reaches its gate when
its pickup is dark. The two destinations exist from the start, but
no preference between them is recorded.

There are two ordinary encounter lines at each switch. A passage hits
the chosen line. On a subsequent passage, only one line with a missing
outer light directs the switch that way. In a tie the current cue sets
the direction. The same wiring is used at both locations. The rules for
routing, sensing and absorption are given. There is no payoff, target,
external lamp supply, success signal, teaching bit or first-use flag.
-/

namespace WornPaths

open Dao.Core.LocalRegeneration EncounterTrace EncounterRenewal FixedContact LearnContact

abbrev Paths := State × State
def worn (x : State) := !(x 3 || x 4)
def choose (p : Paths) (cue : Bool) :=
  if worn p.1 == worn p.2 then cue else worn p.2

def travel (p : Paths) (active dir : Bool) :=
  (move p.1 (active && !dir),move p.2 (active && dir))

def usedBefore : Level → Bool
  | .new => false
  | .marked => true
  | .spent => true

def Known (s : State) (b : Bool) :=
  ∃ k p, Same s (line k p) ∧ usedBefore k = b

def Memory (p : Paths) : Option Bool → Prop
  | none => Known p.1 false ∧ Known p.2 false
  | some b => Known p.1 (!b) ∧ Known p.2 b

theorem flag {s : State} {b : Bool} (h : Known s b) : worn s = b := by
  obtain ⟨k,p,e,rfl⟩ := h
  unfold worn
  rw [e 3,e 4]
  cases k <;> cases p <;> rfl

private theorem touch {s : State} {b : Bool} (h : Known s b) (a : Bool) :
    Known (move s a) (b || a) := by
  obtain ⟨k,p,e,rfl⟩ := h
  refine ⟨_,_,closed e a,?_⟩
  cases k <;> cases a <;> rfl

theorem direction {p : Paths} {m : Option Bool} (h : Memory p m) (c : Bool) :
    choose p c = m.getD c := by
  cases m with
  | none => unfold choose; rw [flag h.1,flag h.2]; rfl
  | some b => unfold choose; rw [flag h.1,flag h.2]; cases b <;> rfl

theorem change {p : Paths} {m : Option Bool} (h : Memory p m) (c a : Bool) :
    Memory (travel p a (choose p c)) (if a then some (m.getD c) else m) := by
  rw [direction h c]
  cases m with
  | none =>
    have l := touch h.1 (a && !c)
    have r := touch h.2 (a && c)
    cases c <;> cases a <;> exact ⟨l,r⟩
  | some b =>
    have l := touch h.1 (a && !b)
    have r := touch h.2 (a && b)
    cases b <;> cases a <;> exact ⟨l,r⟩

structure Device where
  work : State
  gates : Port
  l : Paths
  r : Paths

def leftOn (u : Device) := u.gates.1 && u.work (-7)
def rightOn (u : Device) := u.gates.2 && u.work (-5)
def running (u : Device) := leftOn u || rightOn u

def operate (u : Device) (x y : Bool) : Device :=
  let l := leftOn u
  let r := rightOn u
  ⟨step (leave u.work (l,false) (false,r)),
    ((l && !x) || (r && !y),(l && x) || (r && y)),travel u.l l x,travel u.r r y⟩

/-- Blind retains the same physical changes to the paths, but disconnects
the readout. This switch is an intervention held fixed for a trial. -/
def advanceWith (read : Bool) (u : Device) (cue : Bool) :=
  operate u (if read then choose u.l cue else cue) (if read then choose u.r cue else cue)

def gatesAt (u : Device) (b : Bool) := if b then u.gates.2 else u.gates.1
def pathsAt (u : Device) (b : Bool) := if b then u.r else u.l

def Frame (u : Device) (b active : Bool) :=
  (∃ wide, Same u.work (source wide b true)) ∧ gatesAt u b = active

def Form (u : Device) (b active : Bool) (m n : Option Bool) :=
  Frame u b active ∧ Memory (pathsAt u b) m ∧ Memory (pathsAt u (!b)) n

theorem outlets {u : Device} {b a : Bool} (h : Frame u b a) :
    leftOn u = (a && !b) ∧ rightOn u = (a && b) := by
  obtain ⟨⟨wide,e⟩,g⟩ := h
  unfold leftOn rightOn
  rw [e _,e _,← g]
  unfold gatesAt
  cases b <;> cases wide <;> cases u.gates.1 <;> cases u.gates.2 <;> exact ⟨rfl,rfl⟩

theorem reads {u : Device} {b a : Bool} (h : Frame u b a) : running u = a := by
  unfold running
  rw [(outlets h).1,(outlets h).2]
  cases b <;> cases a <;> rfl

/-- Only the destination of a real transfer matters. A delivery to the
same side finds no matching light at the next tick. -/
theorem shift {u : Device} {b a : Bool} (h : Frame u b a) (x y : Bool) :
    Frame (operate u x y) (!b) (a && ((if b then y else x) != b)) := by
  obtain ⟨l,r⟩ := outlets h
  obtain ⟨⟨wide,e⟩,_⟩ := h
  unfold operate
  rw [l,r]
  cases b <;> cases a
  · exact ⟨⟨wide,supply e false false⟩,rfl⟩
  · refine ⟨⟨wide,supply e true false⟩,?_⟩
    cases x <;> rfl
  · exact ⟨⟨wide,supply e false false⟩,rfl⟩
  · refine ⟨⟨wide,supply e false true⟩,?_⟩
    cases y <;> rfl

theorem nextForm {u : Device} {b a : Bool} {m n : Option Bool} (h : Form u b a m n)
    (c : Bool) :
    Form (advanceWith true u c) (!b) (a && (m.getD c != b)) n
      (if a then some (m.getD c) else m) := by
  have clock := shift h.1 (choose u.l c) (choose u.r c)
  have seen := direction h.2.1 c
  have took := change h.2.1 c a
  have idle := change h.2.2 c false
  obtain ⟨l,r⟩ := outlets h.1
  constructor
  · rw [← seen]
    cases b <;> exact clock
  · unfold advanceWith operate
    rw [l,r]
    cases b <;> cases a <;> exact ⟨idle,took⟩

theorem withoutRead {u : Device} {b a : Bool} (h : Frame u b a) (c : Bool) :
    Frame (advanceWith false u c) (!b) (a && (c != b)) := by
  cases b <;> exact shift h c c

def pair (p q : Bool) : Paths := (fresh p,fresh q)
def start (wide b p q x y : Bool) : Device :=
  ⟨source wide b true,(true,true),pair p q,pair x y⟩

theorem blank (p q : Bool) : Memory (pair p q) none :=
  ⟨⟨.new,p,fun _ => rfl,rfl⟩,⟨.new,q,fun _ => rfl,rfl⟩⟩

theorem initial (wide b p q x y : Bool) :
    Form (start wide b p q x y) b true none none := by
  cases b
  · exact ⟨⟨⟨wide,fun _ => rfl⟩,rfl⟩,blank p q,blank x y⟩
  · exact ⟨⟨⟨wide,fun _ => rfl⟩,rfl⟩,blank x y,blank p q⟩

#print axioms flag
#print axioms direction
#print axioms change
#print axioms outlets
#print axioms reads
#print axioms shift
#print axioms nextForm
#print axioms withoutRead
#print axioms initial

end WornPaths
