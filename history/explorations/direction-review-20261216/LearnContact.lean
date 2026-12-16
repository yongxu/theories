import EncounterRenewal

/-!
# When a counterexample changes what the next reader remembers

A trial has five public bits and a prediction slot (initially blank/false). Its label is the light seen *after* a further
contact. We supply the sensors, task, two replayable seeds, and learning bias.
The orbit class, phase and response law are not training inputs.
-/
namespace LearnContact

open Dao.Core.LocalRegeneration EncounterTrace EncounterRenewal

inductive Pin where
  | oldRight | oldSide | event | nowRight | nowSide | prior
  deriving DecidableEq
open Pin

abbrev Panel := Bool × Bool × Bool × Bool × Bool × Bool
abbrev Receipt := Panel × Bool
abbrev Clause := List (Pin × Bool)
abbrev Rule := List Clause

def readPin (v : Panel) : Pin → Bool
  | oldRight => v.1
  | oldSide => v.2.1
  | event => v.2.2.1
  | nowRight => v.2.2.2.1
  | nowSide => v.2.2.2.2.1
  | prior => v.2.2.2.2.2

def pins := [oldRight, oldSide, event, nowRight, nowSide, prior]
def matchesOn (c : Clause) (v : Panel) :=
  c.all fun (i,b) => readPin v i == b
def predict (f : Rule) (v : Panel) := f.any fun c => matchesOn c v

/-- A negative record differing only at i forces i in every conjunction
which accepts v but rejects that record. All six channels are treated alike. -/
def forces (data : List Receipt) (v : Panel) (i : Pin) :=
  data.any fun (w,y) => !y && (readPin w i != readPin v i) &&
    pins.all fun j => (j == i) || (readPin w j == readPin v j)

def describe (v : Panel) (mask : List Pin) : Clause :=
  mask.map fun i => (i, readPin v i)

def cover (data : List Receipt) (v : Panel) : Clause :=
  let c := describe v (pins.filter (forces data v))
  if data.any (fun (w,y) => !y && matchesOn c w) then describe v pins else c

/-- One clause per positive record, refit on each prefix. None means
the same panel was assigned conflicting labels. No positives predicts dark. -/
def learn (data : List Receipt) : Option Rule :=
  let f := (data.filter fun r => r.2).map fun r => cover data r.1
  if data.all (fun (w,y) => predict f w == y) then some f else none

def panel (flip : Bool) (s : State) (a : Bool) (t : State) (z : Bool) : Panel :=
  (right s, s 3, a ^^ flip, right t, t 3, z)

def view (flip : Bool) (s : State) (a : Bool) :=
  panel flip s a (move s a) false

def receipt (flip : Bool) (s : State) (a : Bool) : Receipt :=
  (view flip s a, right (hit (move s a)))

/-- The task is forecasting a contact. Retain a label only when the
following action actually is a contact. The label may overlap the next trial. -/
def gather (flip : Bool) (s : State) : List Bool → List Receipt
  | [] => []
  | a :: rest =>
    let later := gather flip (move s a) rest
    if rest.head? == some true then receipt flip s a :: later else later

def runA := [false,true,false,true]
def runB := [false,false,true,true]
def school (flip : Bool) := gather flip (fresh false) runA ++ gather flip (fresh false) runB

def panels (flip : Bool) : List Receipt :=
  [((true,true,flip,true,false,false),true),
   ((true,false,flip,true,false,false),false),
   ((true,false,flip,true,true,false),true),
   ((true,true,!flip,true,false,false),false)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem observed (flip : Bool) : school flip = panels flip := by
  cases flip <;> rfl

def firstRule : Rule := [[(oldSide,true)],[(nowSide,true)]]
def learned (flip : Bool) : Rule :=
  [[(oldSide,true),(event,flip)],[(nowSide,true)]]

theorem stages (flip : Bool) :
    learn [] = some [] ∧
    learn ((school flip).take 1) = some [[]] ∧
    learn ((school flip).take 2) = some [[(oldSide,true)]] ∧
    learn ((school flip).take 3) = some firstRule ∧
    learn (school flip) = some (learned flip) := by
  rw [observed]
  cases flip <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- All later uses run the fitting procedure. The witness in stages
rules out taking the default branch. -/
def fitted (flip : Bool) := (learn (school flip)).getD []
theorem fitEq (flip : Bool) : fitted flip = learned flip := by
  unfold fitted
  rw [(stages flip).2.2.2.2]
  rfl

theorem formula (flip : Bool) (v : Panel) :
    predict (fitted flip) v =
      ((v.2.1 && (v.2.2.1 == flip)) || v.2.2.2.2.1) := by
  rw [fitEq]
  rcases v with ⟨_,a,b,_,c,_⟩
  cases flip <;> cases a <;> cases b <;> cases c <;> rfl

/-- Before the fourth feedback, the learned rule gives the wrong answer on
the last opportunity in B. No prediction had access to its own feedback. -/
theorem corrected (flip : Bool) :
    let t := receipt flip (step (step (fresh false))) true
    predict firstRule t.1 = true ∧ t.2 = false ∧ predict (fitted flip) t.1 = false := by
  rw [fitEq]
  cases flip <;> exact ⟨rfl,rfl,rfl⟩

/-- An alternative rule fits all four records but differs on a reachable
interval. Negating the labels and learning again is a second baseline. -/
def contrary (v : Panel) := (v.2.1 != v.2.2.1) || v.2.2.2.2.1
def invert (r : Receipt) : Receipt := (r.1,!r.2)
def dark : Rule := [[(oldSide,false),(nowSide,false)],[(event,true)]]

theorem withheld :
    let h := receipt false (step (fresh false)) true
    (school false).all (fun r => contrary r.1 == r.2) = true ∧
    (school false).any (fun r => r.1 == h.1) = false ∧
    h.2 = false ∧ contrary h.1 = true ∧ predict (fitted false) h.1 = false ∧
    learn ((school false).map invert) = some dark ∧ predict dark h.1 = true := by
  rw [fitEq, observed]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def onLine (s : State) := ∃ k p, Same s (line k p)

theorem closed {s : State} {k : Level} {p : Bool} (h : Same s (line k p)) (a : Bool) :
    Same (move s a) (line (update k a) (!p)) := by
  cases a
  · apply h.step.trans
    cases k
    · exact (cycles p).1
    · exact (cycles p).2.1
    · exact (cycles p).2.2
  · apply (h.remove [1,2]).step.trans
    cases k
    · exact (strikes p).1
    · exact (strikes p).2.1
    · exact (strikes p).2.2

theorem onward {s : State} (h : onLine s) (a : Bool) : onLine (move s a) := by
  obtain ⟨k,p,u⟩ := h
  exact ⟨_,_,closed u a⟩

theorem reached (p : Bool) (w : List Bool) : onLine (w.foldl move (fresh p)) := by
  suffices ∀ s, onLine s → onLine (w.foldl move s) from
    this _ ⟨.new,p,fun _ => rfl⟩
  induction w with
  | nil => exact fun _ h => h
  | cons a w ih => exact fun s h => ih _ (onward h a)

def boot (flip : Bool) (s : State) (a : Bool) := predict (fitted flip) (view flip s a)

theorem bootIff {s : State} (h : onLine s) (a flip : Bool) :
    boot flip s a = right (hit (move s a)) := by
  obtain ⟨k,p,u⟩ := h
  have j := closed u a
  have z : Same (hit (move s a)) _ := closed j true
  unfold boot
  rw [formula]
  change ((s 3 && ((a ^^ flip) == flip)) || move s a 3) = _
  unfold right
  rw [u 3,j 3,z 1,z 2]
  cases k <;> cases p <;> cases a <;> cases flip <;> rfl

theorem invertedCorrect {s : State} (h : onLine s) (a : Bool) :
    predict dark (view false s a) = !(right (hit (move s a))) := by
  obtain ⟨k,p,u⟩ := h
  have j := closed u a
  have z : Same (hit (move s a)) _ := closed j true
  unfold view panel right
  rw [u 3,j 3,z 1,z 2]
  cases k <;> cases p <;> cases a <;> rfl

#print axioms withheld
#print axioms reached
#print axioms bootIff
#print axioms invertedCorrect
#print axioms observed
#print axioms stages
#print axioms formula
#print axioms corrected
end LearnContact
