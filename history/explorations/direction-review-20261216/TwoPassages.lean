import WornPaths

/-!
# Two passages form a route able to survive the loss of its cue

No further pattern of cues matters after two effective crossings. A cue
source for which this distinction matters is itself one more fresh line,
struck every tick. Its first two readings are opposite. All later ones
are dark. Erasing access to the tracks leaves the early history unchanged.
-/

namespace TwoPassages

open Dao.Core.LocalRegeneration EncounterTrace WornPaths

abbrev Cue := Nat → Bool

def runWith (read : Bool) (u : Device) (c : Cue) : Nat → Device
  | 0 => u
  | n+1 => advanceWith read (runWith read u c n) (c n)

def active (read : Bool) (u : Device) (c : Cue) (n : Nat) :=
  running (runWith read u c n)

def Continues (read : Bool) (u : Device) (c : Cue) := ∀ n, active read u c n = true

def FitsFirst (b : Bool) (c : Cue) := c 0 = !b ∧ c 1 = b

def SetBoth (u : Device) (b : Bool) := Form u b true (some (!b)) (some b)

variable {u : Device} {b : Bool} {c : Cue}

theorem two (h : Form u b true none none) (c : Cue) :
    active true u c 2 = true ↔ FitsFirst b c := by
  have r := reads (nextForm (nextForm h (c 0)) (c 1)).1
  unfold active
  rw [show runWith true u c 2 = advanceWith true (advanceWith true u (c 0)) (c 1) from rfl,r]
  unfold FitsFirst
  cases b <;> cases c 0 <;> cases c 1 <;> decide

theorem formed (h : Form u b true none none) (good : FitsFirst b c) :
    SetBoth (runWith true u c 2) b := by
  have k := nextForm (nextForm h (c 0)) (c 1)
  rw [good.1,good.2] at k
  change SetBoth (advanceWith true (advanceWith true u (c 0)) (c 1)) b
  rw [good.1,good.2]
  cases b <;> exact k

theorem stable (h : SetBoth u b) (v : Bool) :
    SetBoth (advanceWith true u v) (!b) := by
  have e := nextForm h v
  cases b <;> exact e

/-- Even the full next device, including both tracks, is unaffected
by changing a cue after both crossings. -/
theorem independent (h : SetBoth u b) (x y : Bool) :
    advanceWith true u x = advanceWith true u y := by
  have l : choose (pathsAt u b) x = choose (pathsAt u b) y :=
    (direction h.2.1 x).trans (direction h.2.1 y).symm
  have r : choose (pathsAt u (!b)) x = choose (pathsAt u (!b)) y :=
    (direction h.2.2 x).trans (direction h.2.2 y).symm
  have together (i j k m : Bool) (a : i = k) (e : j = m) :
      operate u i j = operate u k m := by rw [a,e]
  cases b
  · exact together _ _ _ _ l r
  · exact together _ _ _ _ r l

theorem later (h : Form u b true none none) (good : FitsFirst b c) (n : Nat) :
    ∃ p, SetBoth (runWith true u c (n+2)) p := by
  induction n with
  | zero => exact ⟨b,formed h good⟩
  | succ n ih =>
    obtain ⟨p,e⟩ := ih
    exact ⟨!p,stable e _⟩

theorem criterion (h : Form u b true none none) (c : Cue) :
    Continues true u c ↔ FitsFirst b c := by
  constructor
  · exact fun e => (two h c).mp (e 2)
  · intro good n
    cases n with
    | zero => exact reads h.1
    | succ n =>
      cases n with
      | zero =>
        have e := reads (nextForm h (c 0)).1
        rw [good.1] at e
        change running (advanceWith true u (c 0)) = true
        rw [good.1]
        cases b <;> exact e
      | succ n =>
        obtain ⟨_,e⟩ := later h good n
        exact reads e.1

/-- The same apparatus deprived of its path readings needs the cue
to be right every single time. -/
theorem blindStep (h : Frame u b true) (c : Cue) (n : Nat) :
    Frame (runWith false u c n) (advance b n) (active false u c n) ∧
    active false u c (n+1) = (active false u c n && (c n != advance b n)) := by
  have fit (k : Nat) : Frame (runWith false u c k) (advance b k) (active false u c k) := by
    induction k with
    | zero =>
      change Frame u b (running u)
      rw [reads h]
      exact h
    | succ k ih =>
      have f := withoutRead ih (c k)
      unfold active
      rw [runWith,advance,reads f]
      exact f
  exact ⟨fit n,reads (withoutRead (fit n) _)⟩

theorem blind (h : Frame u b true) (c : Cue) :
    Continues false u c ↔ ∀ n, c n = !(advance b n) := by
  constructor
  · intro ok n
    have e := (blindStep h c n).2
    rw [ok _,ok _] at e
    revert e
    cases c n <;> cases advance b n <;> decide
  · intro all n
    induction n with
    | zero => exact reads h
    | succ k ih =>
      rw [(blindStep h c k).2,all,ih]
      cases advance b k <;> rfl

def struck (p : Bool) : Nat → State
  | 0 => fresh p
  | n+1 => hit (struck p n)

def fromLine (p : Bool) : Cue := fun t => struck p t 1

theorem fades (p : Bool) :
    fromLine p 0 = p ∧ fromLine p 1 = !p ∧ ∀ n, fromLine p (n+2) = false := by
  have e (n : Nat) : ∃ q, Same (struck p (n+2)) (twice q) := by
    induction n with
    | zero => exact ⟨_,((strikes p).1.remove _).step.trans (strikes _).2.1⟩
    | succ n ih =>
      obtain ⟨q,k⟩ := ih
      exact ⟨_,(k.remove _).step.trans (strikes q).2.2⟩
  refine ⟨by cases p <;> rfl,by cases p <;> rfl,?_⟩
  intro n
  obtain ⟨q,k⟩ := e n
  apply (k 1).trans
  cases q <;> rfl

/-- No external sequence is needed for this contrast. Besides the work
line and four path lines, one more line supplies its own pulse. -/
theorem autonomous (h : Form u b true none none) (p : Bool) :
    (Continues true u (fromLine p) ↔ p ≠ b) ∧ ¬ Continues false u (fromLine p) := by
  obtain ⟨a,d,k⟩ := fades p
  constructor
  · apply (criterion h _).trans
    unfold FitsFirst
    rw [a,d]
    cases p <;> cases b <;> decide
  · intro bad
    have z := (blind h.1 _).mp bad
    have l := z 2
    have r := z 3
    rw [k 0] at l
    rw [k 1,advance] at r
    cases v : advance b 2 <;> rw [v] at l r <;> first | exact Bool.noConfusion l | exact Bool.noConfusion r

#print axioms two
#print axioms formed
#print axioms stable
#print axioms independent
#print axioms later
#print axioms criterion
#print axioms blind
#print axioms fades
#print axioms autonomous

end TwoPassages
