import Feedback
import Dao.Core.Continuation

/-!
Joint probabilities as answers to finite continuation tests. The controller
chooses each port, never the result bit. A letter indexes one outcome branch.
All common states below come from the two initial laws by finite words that
may already contain two-visit policies. False denotes + throughout.
-/

namespace ReturnLink

open Echo Echo.Port Dao.Core.Continuation

/-- Total branch mass and difference of the two hidden-sign masses. -/
structure Weight where
  w : Rat
  d : Rat
  deriving DecidableEq

def part (v : Weight) (s : Bool) :=
  if s then (v.w - v.d) / 2 else (v.w + v.d) / 2

def plus (v u : Weight) : Weight := ⟨v.w + u.w, v.d + u.d⟩

/-- b=false is (1/5,3/5,2/5), b=true is (2/5,3/5,1/5). -/
def kernel (b : Bool) := if b then Feedback.table 2 1 else Feedback.table 1 2

def point (h : Bool) : Weight := ⟨1, if h then -1 else 1⟩

def update (v : Weight) (a y c : Rat) : Weight :=
  ⟨(5 * v.w + a * v.d) / 10, (y * v.d + c * v.w) / 10⟩

def visit (b : Bool) (v : Weight) (p : Feedback.Record) : Weight :=
  let x := (Feedback.sign p.2 : Rat) * (xy p.1).1
  let y := 3 * ((xy p.1).2 : Rat)
  let r := (Feedback.sign p.2 : Rat)
  if b then update v (2*x) y r else update v x y (2*r)

private theorem onPoint (b h s : Bool) (p : Feedback.Record) :
    part (visit b (point h) p) s = (Feedback.step (kernel b) p h s : Rat) / 20 := by
  obtain ⟨j,r⟩ := p
  cases b <;> cases j <;> cases r <;> cases h <;> cases s <;> decide +kernel

private theorem linear (v : Weight) (a y c : Rat) (s : Bool) :
    part (update v a y c) s =
      part v false * part (update (point false) a y c) s +
      part v true * part (update (point true) a y c) s := by
  cases s <;> simp only [part, point, update, Bool.false_eq_true, ↓reduceIte] <;> grind

/-- Agreement with the original bag counts on *all* input weights. -/
theorem fromTable (b : Bool) (v : Weight) (p : Feedback.Record) (s : Bool) :
    part (visit b v p) s =
      part v false * ((Feedback.step (kernel b) p false s : Rat) / 20) +
      part v true * ((Feedback.step (kernel b) p true s : Rat) / 20) := by
  rw [← onPoint, ← onPoint]
  cases b <;> exact linear v _ _ _ s

/-- Undo the factor 1/2 on the signed coordinate, not on the mass. -/
def view (b : Bool) (v : Weight) : Weight := ⟨v.w, if b then 2*v.d else v.d⟩

theorem transport (b : Bool) (v : Weight) (p : Feedback.Record) :
    view b (visit b v p) = visit false (view b v) p := by
  cases b
  · rfl
  · simp only [view, visit, update, Bool.false_eq_true, ↓reduceIte, Weight.mk.injEq]
    constructor <;> grind

structure Plan where
  first : Port
  next : Bool → Port
  lastResult : Bool

/-- Keep the second paper but forget the first, after using it. -/
def route (b : Bool) (v : Weight) (p : Plan) : Weight :=
  let branch := fun r => visit b (visit b v (p.first,r)) (p.next r,p.lastResult)
  plus (branch false) (branch true)

theorem transportRoute (b : Bool) (v : Weight) (p : Plan) :
    view b (route b v p) = route false (view b v) p := by
  have add (x y : Weight) : view b (plus x y) = plus (view b x) (view b y) := by
    cases b
    · rfl
    · simp only [view, plus, ↓reduceIte, Weight.mk.injEq]
      exact ⟨True.intro, Rat.mul_add ..⟩
  unfold route
  dsimp only
  rw [add, transport, transport, transport, transport]

abbrev Move := Feedback.Record ⊕ Plan

/-- Reverse chronological order. No arbitrary memory preparation. -/
def run (b : Bool) : List Move → Weight
  | [] => ⟨1, if b then 1/2 else 1⟩
  | .inl p :: past => visit b (run b past) p
  | .inr p :: past => route b (run b past) p

structure State where
  encoded : Bool
  past : List Move

def profile (s : State) := view s.encoded (run s.encoded s.past)

def step (s : State) (p : Feedback.Record) : State := ⟨s.encoded, .inl p :: s.past⟩
def extra (s : State) (p : Plan) : State := ⟨s.encoded, .inr p :: s.past⟩

def ask (q : Rat) (s : State) : Prop := (run s.encoded s.past).w = q

theorem profileStep (s : State) (p : Feedback.Record) :
    profile (step s p) = visit false (profile s) p := transport ..

theorem profileExtra (s : State) (p : Plan) :
    profile (extra s p) = route false (profile s) p := transportRoute ..

private theorem eastMass (v : Weight) :
    (visit false v (east,false)).w = (5 * v.w + v.d) / 10 := by
  have h : (Feedback.sign false : Rat) * (xy east).1 = 1 := by decide +kernel
  change (5 * v.w + ((Feedback.sign false : Rat) * (xy east).1) * v.d) / 10 = _
  rw [h, Rat.one_mul]

/-- The signed coordinate itself is recoverable by the two mass tests. -/
theorem recover (s : State) :
    profile s = ⟨(profile s).w, 10 * (profile (step s (east,false))).w -
      5 * (profile s).w⟩ := by
  rw [profileStep, eastMass]
  cases profile s
  grind

/-- The empty word and a single east/+ branch already decide all tests. -/
theorem sameIff (s t : State) :
    Same step ask s t ↔ profile s = profile t := by
  have mass {x y : State} (h : Same step ask x y) : (profile x).w = (profile y).w :=
    (sameNow h (profile y).w).mpr rfl
  constructor
  · intro h
    apply (recover s).trans
    rw [mass h, mass (sameStep h (east,false))]
    exact (recover t).symm
  · apply sameOfClosed (fun x y => profile x = profile y)
    · intro x y h q
      change (profile x).w = q ↔ (profile y).w = q
      rw [h]
    · intro x y h p
      rw [profileStep, profileStep, h]

def noQuestion (e : Empty) (_ : State) : Prop := nomatch e

/-- Every interleaving of old visits and paper-controlled, pooled visits.
The check is on all old-equivalent states in the common language. -/
theorem feedbackSafe :
    ∀ s t, Same (extendStep step extra) (extendAsk ask noQuestion) s t ↔ Same step ask s t := by
  apply (extensionIff step ask extra noQuestion).mpr
  constructor
  · intro _ _ _ e; exact nomatch e
  · intro s t h p
    rw [sameIff, profileExtra, profileExtra, (sameIff s t).mp h]

theorem samePast (past : List Move) : Same step ask ⟨false,past⟩ ⟨true,past⟩ := by
  induction past with
  | nil => apply (sameIff ..).mpr; decide +kernel
  | cons a past ih =>
    cases a with
    | inl p => exact sameStep ih p
    | inr p =>
      exact (feedbackSafe _ _).mp (sameStep ((feedbackSafe _ _).mpr ih) (.inr p))

/-- In profile coordinates this is the entire extension test for an
additional terminal question. The feedback closure is already discharged. -/
theorem questionIff {Q : Type} (more : Q → State → Prop) :
    (∀ s t, Same (extendStep step extra) (extendAsk ask more) s t ↔ Same step ask s t) ↔
    (∀ s t, profile s = profile t → ∀ q, more q s ↔ more q t) := by
  rw [extensionIff]
  constructor
  · exact fun h s t e => h.1 s t ((sameIff s t).mpr e)
  · exact fun h => ⟨fun s t e => h s t ((sameIff s t).mp e),
      ((extensionIff step ask extra noQuestion).mp feedbackSafe).2⟩

private theorem positive (b : Bool) (past : List Move) :
    ∀ s, 0 ≤ part (run b past) s := by
  have move (v : Weight) (h : ∀ s, 0 ≤ part v s) (p : Feedback.Record) :
      ∀ s, 0 ≤ part (visit b v p) s := by
    intro s
    have count (n : Nat) : 0 ≤ (n : Rat) / 20 := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel)
    rw [fromTable]
    exact Rat.add_nonneg (Rat.mul_nonneg (h false) (count _))
      (Rat.mul_nonneg (h true) (count _))
  induction past with
  | nil => intro s; cases b <;> cases s <;> decide +kernel
  | cons a past ih =>
    cases a with
    | inl p => exact move _ ih p
    | inr p =>
      intro s
      have add (x y : Weight) : part (plus x y) s = part x s + part y s := by
        cases s <;> simp only [part, plus, Bool.false_eq_true, ↓reduceIte] <;> grind
      rw [run]
      unfold route
      dsimp only
      rw [add]
      exact Rat.add_nonneg (move _ (move _ ih _) _ s) (move _ (move _ ih _) _ s)

/-- A perfectly positive *encoded* switch at mass one would require
negative probability for the minus sign of the original machine. -/
theorem unreachable (past : List Move) : run true past ≠ point false := by
  intro h
  have e := (sameIff ..).mp (samePast past)
  change run false past = view true (run true past) at e
  have hn := positive false past true
  rw [e, h] at hn
  exact (by decide +kernel : ¬ 0 ≤ part (view true (point false)) true) hn

/-- Read only a written switch, as a terminal joint event. -/
def peek (q : Rat) (s : State) : Prop :=
  match s.past with
  | [] => False
  | _ :: _ => part (run s.encoded s.past) false = q

def northPlus (b : Bool) := step ⟨b,[]⟩ (north,false)
def bothPlus (b : Bool) := step (northPlus b) (east,false)

theorem oneWrite :
    Same step ask (northPlus false) (northPlus true) ∧
    peek (1/2) (northPlus false) ∧ peek (3/8) (northPlus true) ∧
    ¬ peek (1/2) (northPlus true) := by
  refine ⟨samePast _, ?_⟩
  change _ = (1/2 : Rat) ∧ _ = (3/8 : Rat) ∧ ¬ _ = (1/2 : Rat)
  decide +kernel

theorem twoWrites :
    Same step ask (bothPlus false) (bothPlus true) ∧
    ask (3/10) (bothPlus false) ∧ ask (3/10) (bothPlus true) ∧
    peek (1/5) (bothPlus false) ∧ peek (7/40) (bothPlus true) := by
  refine ⟨samePast _, ?_⟩
  unfold ask peek
  dsimp only [bothPlus, northPlus, step]
  decide +kernel

/-- North then follow the first paper. Keep only the second positive.
The first paper and its branch are gone from the controller's record. -/
def pooled (b : Bool) := extra ⟨b,[]⟩ ⟨north, fun r => if r then west else east, false⟩

theorem pooledMass (b : Bool) :
    ask (27/50) (pooled b) ∧
    (profile (pooled b)).w = (profile (bothPlus b)).w +
      (profile (step (step ⟨b,[]⟩ (north,true)) (west,false))).w := by
  unfold ask
  cases b <;> decide +kernel

theorem peekBreaks :
    ¬ (∀ s t, Same (extendStep step extra) (extendAsk ask peek) s t ↔ Same step ask s t) := by
  intro h
  have n := (questionIff peek).mp h _ _ ((sameIff ..).mp oneWrite.1) (1/2)
  exact oneWrite.2.2.2 (n.mp oneWrite.2.1)

#print axioms fromTable
#print axioms transport
#print axioms recover
#print axioms sameIff
#print axioms feedbackSafe
#print axioms samePast
#print axioms questionIff
#print axioms unreachable
#print axioms pooledMass
#print axioms oneWrite
#print axioms twoWrites
#print axioms peekBreaks

end ReturnLink
