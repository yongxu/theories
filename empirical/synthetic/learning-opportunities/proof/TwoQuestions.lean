import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Two post-hoc explanations of V2. The analyst knows the threshold family.
On the two recorded menus A's bit is zero, and C's tie break is item 0.
C's first prediction stays with A, and C's second comes from the new B.
The squared distances and the four separating rows are checked in reopen/why.py. -/
set_option autoImplicit false
namespace Asked.TwoQuestions

/-- A private absolute reading. The agent receives only disagreement of two such readings. -/
def high (k c x y : ℝ) : Prop := c ≤ 17 * (x - 11) + k * (y - 11)

/-- With these choices of neighbours, B's alternative must disagree with B's initial
point and C's alternative must disagree with C's initial point. -/
def useful (b bNext d dNext : Prop) : Prop := (¬ (b ↔ bNext)) ∧ (¬ (d ↔ dNext))

/-- Row 536. A's original agreement fixes the new reference. B's original
agreement is enough to read the effect off C's unused item. -/
theorem fixedNew (k c : ℝ) (lo : -15 ≤ k) (hi : k ≤ 15)
    (bottom : -128 ≤ c) (top : c ≤ 128)
    (a : high k c 19 20 ↔ high k c 7 17)
    (b : high k c 6 6 ↔ high k c 2 5) :
    high k c 19 4 ∧
    (useful (high k c 6 6) (high k c 18 2) (high k c 2 4) (high k c 4 16)
      ↔ high k c 4 16) := by
  unfold useful high at *
  constructor
  · by_cases sign : k ≤ 0
    · linarith only [sign, top]
    have fromA := a.mp (by linarith only [sign, top])
    linarith only [hi, fromA]
  constructor
  · rintro ⟨move, real⟩
    by_contra absent
    apply real
    constructor
    · intro cOld
      apply False.elim
      apply move
      exact ⟨fun _ => by linarith only [hi, cOld], fun _ => by linarith only [lo, cOld]⟩
    · exact fun t => (absent t).elim
  · intro other
    have dark : ¬ (c ≤ 17 * (6 - 11) + k * (6 - 11)) := by
      intro lit
      have also := b.mp lit
      linarith only [other, also, bottom]
    constructor
    · intro unchanged
      exact dark (unchanged.mpr (by linarith only [other, hi]))
    · intro unchanged
      have old := unchanged.mpr other
      exact dark (by linarith only [lo, old])

/-- Row 1460. A's old item was already a reference. The new item now carries
the changing bit. Both proofs allow all real parameters in the stated rectangle. -/
theorem fixedOld (k c : ℝ) (lo : -15 ≤ k) (hi : k ≤ 15)
    (bottom : -128 ≤ c)
    (a : high k c 1 15 ↔ high k c 0 2)
    (b : high k c 5 19 ↔ high k c 10 18)
    (d : high k c 7 12 ↔ high k c 7 0) :
    (¬ high k c 1 15) ∧
    (useful (high k c 5 19) (high k c 20 21) (high k c 7 12) (high k c 1 16)
      ↔ high k c 1 0) := by
  unfold useful high at *
  constructor
  · intro old
    have selected := a.mp old
    linarith only [bottom, old, selected]
  constructor
  · rintro ⟨move, real⟩
    have old : c ≤ 17 * (7 - 11) + k * (12 - 11) := by
      by_contra dark
      exact real ⟨fun h => (dark h).elim, fun h => by linarith only [hi, h]⟩
    have missed : ¬ (c ≤ 17 * (10 - 11) + k * (18 - 11)) := by
      intro h
      apply move
      exact ⟨fun _ => by linarith only [old, lo], fun _ => b.mpr h⟩
    linarith only [old, missed]
  · intro new
    constructor
    · intro unchanged
      have before := unchanged.mpr (by linarith only [new, lo])
      linarith only [before, bottom, new]
    · intro unchanged
      have old := d.mpr (by linarith only [new])
      have also := unchanged.mp old
      linarith only [new, bottom, also]

/-- Each failing example keeps all three original agreements. -/
theorem limits :
    (let r := high 16 25
     (r 19 20 ↔ r 7 17) ∧ (r 6 6 ↔ r 2 5) ∧ (r 2 4 ↔ r 9 3) ∧
     (r 19 4 ↔ r 4 16) ∧ ¬ useful (r 6 6) (r 18 2) (r 2 4) (r 4 16)) ∧
    (let r := high (-4) (-134)
     (r 1 15 ↔ r 0 2) ∧ (r 5 19 ↔ r 10 18) ∧ (r 7 12 ↔ r 7 0) ∧
     (¬ (r 1 0 ↔ r 1 15)) ∧ ¬ useful (r 5 19) (r 20 21) (r 7 12) (r 1 16)) := by
  norm_num [high, useful]

def parity (a b c d : Bool) := (a ^^ b) ^^ (c ^^ d)

private theorem distribute : ∀ a b c d e f g h : Bool,
    parity (a ^^ e) (b ^^ f) (c ^^ g) (d ^^ h) = (parity a b c d ^^ parity e f g h) := by
  decide

variable {X : Type}

/-- Any fixed list of pairwise comparisons, summed modulo two, optionally flipped. -/
def combined (w : X → Bool) (flip : Bool) : List (X × X) → Bool
  | [] => flip
  | (x,y) :: rest => (w x ^^ w y) ^^ combined w flip rest

/-- Four compatible places suffice to rule out every such answer if the desired
effects have odd parity but the original columns all have the same parity. -/
theorem evenAnswers (a b c d : X → Bool)
    (columns : ∀ x y, parity (a x) (b x) (c x) (d x) = parity (a y) (b y) (c y) (d y))
    (flip : Bool) (pairs : List (X × X)) :
    parity (combined a flip pairs) (combined b flip pairs)
      (combined c flip pairs) (combined d flip pairs) = false := by
  induction pairs with
  | nil => cases flip <;> rfl
  | cons p rest ih =>
    rcases p with ⟨x,y⟩
    simp only [combined, distribute, columns x y, ih, Bool.xor_self]

/-- The agreement of two readings cannot tell which endpoint is absolutely high
without more restrictions on the admissible readers. -/
theorem complement (f : X → Bool) (x : X) :
    ∃ g : X → Bool, (∀ u v, (f u ^^ f v) = (g u ^^ g v)) ∧ f x ≠ g x := by
  refine ⟨fun t => !(f t), ?_, ?_⟩
  · intro u v
    change (f u ^^ f v) = (!(f u) ^^ !(f v))
    cases f u <;> cases f v <;> rfl
  · change f x ≠ !(f x)
    cases f x <;> decide

end Asked.TwoQuestions
