import ReturnPass

/-!
# Can the waiting side affect the return in time?

Keep the outgoing vane and both cell lifetimes of ReturnPass. Split a
tick so the unvisited cell ages before the returning piece passes the
junction. Occupancy there after ageing diverts the return. The rule
is fixed. It gets no input naming a lifetime, tag, score or clock.
-/

namespace ReturnPressure

open ReturnPass Piece Cell

def occupied : Cell → Bool
  | .empty => false
  | .last _ | .spare _ => true

def other (s : State) := if s.right then s.leftCell else s.rightCell
def pressure (s : State) := occupied (idle (other s))

/-- A contact on just the spare position already gives the very same
input before the tick. No future occupancy needs to be predicted. -/
def onSpare : Cell → Bool
  | .spare _ => true
  | .last _ | .empty => false

theorem before (s : State) : onSpare (other s) = pressure s := by
  unfold pressure
  cases other s <;> rfl

/-- The unvisited cell is aged exactly once by tick. Its intermediate
value supplies the pressure. No second ageing is applied to that result. -/
def send (wide divert : Bool) :=
  tick wide (if divert then .bypass else .normal)

def coupled (w : Bool) (s : State) := send w (pressure s) s
def first (w : Bool) := coupled w (coupled w seed)

theorem reached (w : Bool) : first w = two w := by cases w <;> rfl

/-- Before release, even the identity of the waiting piece agrees.
Immediately afterwards only the long cell is still occupied. -/
theorem timing (w : Bool) :
    held (other (first w)) = some b ∧ pressure (first w) = w ∧
    (first w).stock = [c] ∧ (first w).right = false ∧
    (first w).leftCell = last a := by
  cases w <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

inductive Where where
  | source | left | right

def present (s : State) : Where → Bool
  | .source => !s.stock.isEmpty
  | .left => occupied s.leftCell
  | .right => occupied s.rightCell

/-- All return itineraries: true bypasses the vane. The first decision
is on tick three. Even choices based on a longer history realize some
such itinerary on each run. -/
def trace (w : Bool) (f : Nat → Bool) : Nat → State
  | 0 => first w
  | n+1 => send w (f n) (trace w f n)

def stays (w : Bool) (f : Nat → Bool) (i : Where) :=
  ∀ n, present (trace w f n) i = true

/-- Compare by inclusion. Max asks to attain the union, if possible.
This is an observer's question, never an argument to coupled. -/
def Max (w : Bool) (f : Nat → Bool) :=
  ∀ g i, stays w g i → stays w f i

private def possible (w : Bool) : Where → Bool
  | .source | .left => true
  | .right => w

private inductive Good : Bool → State → Prop where
  | initial : Good false (two false)
  | looping (u v : Piece) : Good false (loop u v)
  | both (r : Bool) (u v z : Piece) : Good true (alternating r u v z)

private theorem base (w : Bool) : Good w (first w) := by
  cases w
  · exact .initial
  · exact .both false c a b

private theorem keeps {w : Bool} {s : State} (h : Good w s) :
    pressure s = w ∧ Good w (send w w s) ∧
    ∀ i, possible w i = true → present s i = true := by
  cases h with
  | initial =>
    refine ⟨rfl,.looping a c,?_⟩
    intro i _
    cases i <;> rfl
  | looping u v =>
    refine ⟨rfl,.looping v u,?_⟩
    intro i p
    cases i
    · rfl
    · rfl
    · exact Bool.noConfusion p
  | both r u v z =>
    refine ⟨?_,?_,?_⟩
    · cases r <;> rfl
    · change Good true (tick true .bypass (alternating r u v z))
      rw [turns]
      exact .both (!r) v z u
    · intro i _
      cases r <;> cases i <;> rfl

/-- The first deviation cannot be repaired by a better choice one
tick later. No comparison of tag values is involved. -/
private theorem loses {w : Bool} {s : State} (h : Good w s) (next : Bool) :
    ∃ i, possible w i = true ∧ present (send w next (send w (!w) s)) i = false := by
  cases h with
  | initial => exact ⟨.source,rfl,by cases next <;> rfl⟩
  | looping u v => exact ⟨.source,rfl,by cases next <;> rfl⟩
  | both r u v z =>
    cases r
    · exact ⟨.right,rfl,by cases next <;> rfl⟩
    · exact ⟨.left,rfl,by cases next <;> rfl⟩

private theorem goodTrace (w : Bool) (n : Nat) :
    Good w (trace w (fun _ => w) n) := by
  induction n
  · exact base w
  · exact (keeps ‹_›).2.1

/-- For the weaker question one blind schedule already works in both
settings, with no new coupling at all. -/
theorem sourceOnly (w : Bool) : stays w (fun _ => false) .source := by
  intro n
  cases w
  · exact (keeps (goodTrace false n)).2.2 .source rfl
  · have eq : trace true (fun _ => false) n = run true .normal (two true) n := by
      induction n with
      | zero => exact reached true
      | succ n ih => exact congrArg (tick true .normal) ih
    rw [eq]
    cases n with
    | zero => rfl
    | succ n =>
      obtain ⟨u,v,z,h⟩ := afterFirst n
      rw [h]
      rfl

theorem field (w : Bool) (i : Where) :
    (∃ g, stays w g i) ↔ stays w (fun _ => w) i := by
  constructor
  · rintro ⟨g,h⟩ n
    apply (keeps (goodTrace w n)).2.2 i
    cases i
    · rfl
    · rfl
    · cases w
      · have bad := h 1
        change present (send false (g 0) (first false)) .right = true at bad
        cases e : g 0 <;> rw [e] at bad <;> exact Bool.noConfusion (show false = true from bad)
      · rfl
  · exact fun h => ⟨_,h⟩

theorem exactItinerary (w : Bool) (f : Nat → Bool) :
    Max w f ↔ ∀ n, f n = w := by
  constructor
  · intro best
    have next (n : Nat) (h : Good w (trace w f n)) : f n = w := by
      obtain ⟨i,p,miss⟩ := loses h (f (n+1))
      have live : stays w (fun _ => w) i := fun k => (keeps (goodTrace w k)).2.2 i p
      have eq := best _ i live (n+2)
      change present (send w (f (n+1)) (send w (f n) (trace w f n))) i = true at eq
      have diff : f n ≠ !w := by
        intro wrong
        rw [wrong] at eq
        exact Bool.noConfusion (miss.symm.trans eq)
      revert diff
      cases f n <;> cases w <;> intro hh <;> first | rfl | exact False.elim (hh rfl)
    have all (n : Nat) : Good w (trace w f n) := by
      induction n with
      | zero => exact base w
      | succ n ih =>
        rw [trace,next n ih]
        exact (keeps ih).2.1
    exact fun n => next n (all n)
  · intro same g i alive n
    have eq : trace w f n = trace w (fun _ => w) n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [trace,trace,same n,ih]
    rw [eq]
    exact (field w i).mp ⟨g,alive⟩ n

/-- Derive the entire route from the moving state without a clock. -/
def live (w : Bool) (n : Nat) := Nat.repeat (coupled w) n (first w)

theorem generated (w : Bool) (n : Nat) :
    live w n = trace w (fun _ => w) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change coupled w (live w n) = send w w (trace w (fun _ => w) n)
    rw [ih,coupled,(keeps (goodTrace w n)).1]

theorem reachesUnion (w : Bool) :
    Max w (fun n => pressure (live w n)) := by
  apply (exactItinerary w _).mpr
  intro n
  rw [generated]
  exact (keeps (goodTrace w n)).1

/-- Only the two destination indicators are compared with a crossed
pair of wires. This projection forgets the stock and the waiting times. -/
def destination (n : Nat) : Bool × Bool :=
  let r := (live true n).right
  (!r,r)

theorem swap (n : Nat) :
    destination (n+1) = ((destination n).2,(destination n).1) := by
  have flip (s : State) (h : Good true s) : (send true true s).right = !s.right := by
    cases h with
    | both r u v z => cases r <;> rfl
  unfold destination
  rw [generated,generated,trace,flip _ (goodTrace true n)]
  cases (trace true (fun _ => true) n).right <;> rfl

/-- A single early distinction also suffices if a latch is supplied.
Even an infinite preset script cannot use one common first action. -/
theorem firstBit {X : Type} [DecidableEq X] (read : Bool → X) :
    (∃ schedule : X → Nat → Bool, ∀ w, Max w (schedule (read w))) ↔
      read false ≠ read true := by
  constructor
  · rintro ⟨f,h⟩ eq
    have a := (exactItinerary false _).mp (h false) 0
    have b := (exactItinerary true _).mp (h true) 0
    rw [eq] at a
    exact Bool.noConfusion (a.symm.trans b)
  · intro h
    refine ⟨fun x _ => decide (x = read true),fun w => (exactItinerary w _).mpr ?_⟩
    cases w
    · exact fun _ => decide_eq_false h
    · exact fun _ => decide_eq_true rfl

/-- The only intervention here forces the return path on tick 3.
No carrier is added or removed. Restore the local coupling immediately. -/
theorem clamp (w : Bool) :
    let ok := coupled w (first w)
    let cut := send w (!w) (first w)
    ok.stock = cut.stock ∧ ok.leftCell = cut.leftCell ∧
    ok.rightCell = cut.rightCell ∧ ok.right ≠ cut.right ∧
    (if w then present (coupled w cut) .right else present (coupled w cut) .source) = false ∧
    (if w then present (coupled w ok) .right else present (coupled w ok) .source) = true := by
  cases w <;> exact ⟨rfl,rfl,rfl,fun bad => Bool.noConfusion bad,rfl,rfl⟩

/-- Force the first actual return across the vane without changing the
stored schedule or the carrier. In the long setting this is the same
one-tick cut as in clamp. All previously successful open-loop schedules
run out on tick five. The coupled process loses the right cell too,
but from tick four it keeps exchanging the other two pieces forever. -/
theorem oneMiss (f : Nat → Bool) (h : Max true f) :
    let cut := send true false (first true)
    (send true (f 2) (send true (f 1) cut)).stock = [] ∧
    ∀ n, Nat.repeat (coupled true) n (coupled true cut) = loop c a ∨
      Nat.repeat (coupled true) n (coupled true cut) = loop a c := by
  intro cut
  constructor
  · rw [(exactItinerary _ _).mp h 1,(exactItinerary _ _).mp h 2]
    rfl
  · intro n
    induction n with
    | zero => exact .inl rfl
    | succ n ih =>
      rcases ih with e | e
      · exact .inr (congrArg (coupled true) e)
      · exact .inl (congrArg (coupled true) e)

#print axioms reached
#print axioms before
#print axioms timing
#print axioms sourceOnly
#print axioms field
#print axioms exactItinerary
#print axioms generated
#print axioms reachesUnion
#print axioms swap
#print axioms firstBit
#print axioms clamp
#print axioms oneMiss

end ReturnPressure
