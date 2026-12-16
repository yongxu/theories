import ReturnLink

/-!
One additional idle tick on the same physical two-state register on each
side. Nothing is emitted or read. Only continuations after an actual visit
are compared. Rational rates make the terminal equality questions exact.
-/

namespace WaitLink

open Echo.Port ReturnLink Dao.Core.Continuation

structure Idle where
  down : Rat -- + to -
  up : Rat   -- - to +
  down_ok : 0 ≤ down ∧ down ≤ 1
  up_ok : 0 ≤ up ∧ up ≤ 1

variable (k : Idle)

def idle (v : Weight) : Weight :=
  ⟨v.w, (1 - k.down - k.up) * v.d + (k.up - k.down) * v.w⟩

theorem transition (v : Weight) :
    part (idle k v) false = (1-k.down) * part v false + k.up * part v true ∧
    part (idle k v) true = k.down * part v false + (1-k.up) * part v true := by
  simp only [part, idle, Bool.false_eq_true, ↓reduceIte]
  constructor <;> grind

/-- A common space that also contains the weights reached by waiting.
The preservation theorem below starts only from old, nonempty histories. -/
structure Frame where
  encoded : Bool
  actual : Weight

def start (s : State) : Frame := ⟨s.encoded, run s.encoded s.past⟩

def coord (s : Frame) := view s.encoded s.actual

def tick (s : Frame) : Option Move → Frame
  | none => ⟨s.encoded, idle k s.actual⟩
  | some (.inl p) => ⟨s.encoded, visit s.encoded s.actual p⟩
  | some (.inr p) => ⟨s.encoded, route s.encoded s.actual p⟩

def mass (q : Rat) (s : Frame) := s.actual.w = q

def Preserves : Prop :=
  ∀ s t : State, s.past ≠ [] → t.past ≠ [] → Same step ask s t →
    Same (tick k) mass (start s) (start t)

/-- With equal rates the same physical tick intertwines both encodings. -/
theorem symmetric (h : k.down = k.up) : Preserves k := by
  have wait (s : Frame) : coord (tick k s none) = idle k (coord s) := by
    obtain ⟨b,v⟩ := s
    cases b
    · rfl
    · simp only [coord, tick, view, idle, h, ↓reduceIte, Weight.mk.injEq]
      grind
  intro s t _ _ eq
  refine sameOfClosed (fun x y => coord x = coord y) ?_ ?_ _ _ ((sameIff s t).mp eq)
  · intro x y e q
    change (coord x).w = q ↔ (coord y).w = q
    rw [e]
  · intro x y e a
    cases a with
    | none => rw [wait, wait, e]
    | some a =>
      cases a with
      | inl p =>
        exact (transport x.encoded x.actual p).trans
          ((congrArg (fun v => visit false v p) e).trans (transport y.encoded y.actual p).symm)
      | inr p =>
        exact (transportRoute x.encoded x.actual p).trans
          ((congrArg (fun v => route false v p) e).trans (transportRoute y.encoded y.actual p).symm)

/-- North, insert g idle ticks, then east. The first paper is summed out.
The output is the unconditional probability of a positive second paper. -/
def northBranch (b r : Bool) := step ⟨b,[]⟩ (north,r)
def tail (g : Nat) : List (Option Move) :=
  List.replicate g none ++ [some (.inl (east,false))]

def joint (g : Nat) (b r : Bool) :=
  ((tail g).foldl (tick k) (start (northBranch b r))).actual.w

def second (g : Nat) (b : Bool) := joint k g b false + joint k g b true

theorem baseline (b : Bool) : second k 0 b = 14/25 := by
  change (visit b (start (northBranch b false)).actual (east,false)).w +
    (visit b (start (northBranch b true)).actual (east,false)).w = 14/25
  cases b <;> decide +kernel

private theorem afterOne (b r : Bool) :
    joint k 1 b r =
      let d := if b then (if r then 1/20 else 1/4) else (if r then 1/10 else 1/2)
      (5 * (1/2) + (if b then 2 else 1) *
        ((1 - k.down - k.up) * d + (k.up - k.down) * (1/2))) / 10 := by
  have first (u v : Bool) :
      (start (northBranch u v)).actual =
        ⟨1/2, if u then (if v then 1/20 else 1/4) else (if v then 1/10 else 1/2)⟩ := by
    cases u <;> cases v <;> decide +kernel
  change (visit b (idle k (start (northBranch b r)).actual) (east,false)).w = _
  rw [first]
  have x : (Feedback.sign false : Rat) * (Echo.xy east).1 = 1 := by decide +kernel
  cases b <;> simp only [visit, x, idle, update, Bool.false_eq_true, ↓reduceIte] <;> grind

theorem signedGap :
    second k 1 true - second k 1 false = (k.up - k.down) / 10 := by
  simp only [second, afterOne, Bool.false_eq_true, ↓reduceIte]
  grind

/-- Only one experiment is needed to decide preservation in this class. -/
theorem oneTest : Preserves k ↔ second k 1 false = second k 1 true := by
  constructor
  · intro keep
    have branch (r : Bool) : joint k 1 false r = joint k 1 true r := by
      have h := keep (northBranch false r) (northBranch true r)
        (by intro h; cases h) (by intro h; cases h) (samePast _)
      exact (h (tail 1, joint k 1 true r)).mpr rfl
    unfold second
    rw [branch false, branch true]
  · intro h
    have e := signedGap k
    rw [h] at e
    apply symmetric
    grind

theorem criterion : Preserves k ↔ k.down = k.up := by
  refine ⟨?_, symmetric k⟩
  intro h
  have e := signedGap k
  rw [(oneTest k).mp h] at e
  grind

def balanced : Idle := ⟨1/4, 1/4, by decide +kernel, by decide +kernel⟩
def biased : Idle := ⟨0, 1/2, by decide +kernel, by decide +kernel⟩

theorem examples :
    second balanced 1 false = 53/100 ∧ second balanced 1 true = 53/100 ∧
    second biased 1 false = 58/100 ∧ second biased 1 true = 63/100 := by
  decide +kernel

#print axioms transition
#print axioms symmetric
#print axioms baseline
#print axioms signedGap
#print axioms oneTest
#print axioms criterion
#print axioms examples

end WaitLink
