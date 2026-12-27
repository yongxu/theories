/- STATUS 2026-12-21: NARROWED to a minimal worked example.
What is proved: two 1-bit carriers can jointly store a 2-bit answer for every allowed
pair of histories (and support local flips) iff the pair graph is 3-colourable
(`losslessIff`, `flipsIff`).
Mathematical kernel: a lossless bit must split the four answers 2+2. Up to complement
there are exactly three such splits (x, y, x xor y), so they act as three colours.
Fragility: the number 3 is an accident of zero slack (four answers, two 1-bit carriers).
With a spare state per carrier the palette changes and this iff no longer holds as
stated. The surviving shape is "lossless pair code iff the conflict graph is colourable
by the available split functionals". See docs/design/REDISCOVERING-CONCEPTS.zh.md#roles.
-/
import Init

set_option genInjectivity false
set_option autoImplicit false

/-!
# Two anonymous bits with a joint reader

**Main theorem.** `flipsIff`: Lossless encoding with local coordinate flips over allowed history pairs exists if and only if the pair graph is three-colourable.

Each carrier has a fixed local history and one writable bit. Both use the
same encoder. For each allowed pair of histories, all four answers must
be distinguishable. The external reader knows which history goes with
each bit. Neither carrier is given its partner's history or stored bit.

The encoder describes the desired representation. A flip command names
one coordinate of the answer and reaches both carriers. Updating the
representation takes only the command, the local history and the old bit.
This does not give a carrier a local reader for the named coordinate.
-/

namespace Dao.Alignment.Quarantined.PairReadout

universe u v

abbrev Answer := Bool × Bool
abbrev Encoder (H : Type u) := H → Answer → Bool

variable {H : Type u} {f g : Answer → Bool}

def Joint (f g : Answer → Bool) : Prop :=
  ∀ p q : Answer, f p = f q → g p = g q → p = q

theorem Joint.symm (ok : Joint f g) : Joint g f :=
  fun p q b a => ok p q a b

def Lossless (pair : H → H → Prop) (enc : Encoder H) : Prop :=
  ∀ a b, pair a b → Joint (enc a) (enc b)

def Colorable (pair : H → H → Prop) (C : Type v) : Prop :=
  ∃ c : H → C, ∀ a b, pair a b → c a ≠ c b

inductive Color where
  | x | y | parity

def read (c : Color) (p : Answer) : Bool :=
  match c with
  | .x => p.1
  | .y => p.2
  | .parity => p.1 ^^ p.2

def color (f : Answer → Bool) : Color :=
  if f (false, false) == f (false, true) then .x
  else if f (false, false) == f (true, false) then .y
  else .parity

private theorem collision (a b c : Bool) : a = b ∨ a = c ∨ b = c := by
  cases a <;> cases b <;> cases c <;>
    first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

/-- If one bit were constant on three answers, the other would have to
distinguish all three. -/
private theorem noTriple (ok : Joint f g) (p q r : Answer)
    (distinct : ¬ (p = q ∨ p = r ∨ q = r)) :
    f p = f q → f p = f r → False := by
  intro a b
  apply distinct
  rcases collision (g p) (g q) (g r) with e | e | e
  · exact .inl (ok p q a e)
  · exact .inr (.inl (ok p r b e))
  · exact .inr (.inr (ok q r (a.symm.trans b) e))

/-- On a paired history the two fibres each contain two answers. The
partner of 00 in its fibre determines the split, up to complement. -/
theorem normal (ok : Joint f g) (p : Answer) :
    f p = (f (false, false) ^^ read (color f) p) := by
  have rows :
      f (false, false) = (f (false, false) ^^ read (color f) (false, false)) ∧
      f (false, true) = (f (false, false) ^^ read (color f) (false, true)) ∧
      f (true, false) = (f (false, false) ^^ read (color f) (true, false)) ∧
      f (true, true) = (f (false, false) ^^ read (color f) (true, true)) := by
    have a := noTriple ok (false, false) (false, true) (true, false)
      (by rintro (h | h | h) <;> cases h)
    have b := noTriple ok (false, false) (false, true) (true, true)
      (by rintro (h | h | h) <;> cases h)
    have c := noTriple ok (false, false) (true, false) (true, true)
      (by rintro (h | h | h) <;> cases h)
    have d := noTriple ok (false, true) (true, false) (true, true)
      (by rintro (h | h | h) <;> cases h)
    unfold color
    revert a b c d
    cases f (false, false) <;> cases f (false, true) <;>
      cases f (true, false) <;> cases f (true, true) <;> intro a b c d <;>
      first
      | exact ⟨rfl, rfl, rfl, rfl⟩
      | exact False.elim (a rfl rfl)
      | exact False.elim (b rfl rfl)
      | exact False.elim (c rfl rfl)
      | exact False.elim (d rfl rfl)
  match p with
  | (false, false) => exact rows.1
  | (false, true) => exact rows.2.1
  | (true, false) => exact rows.2.2.1
  | (true, true) => exact rows.2.2.2

theorem separate (ok : Joint f g) : color f ≠ color g := by
  intro eq
  obtain ⟨p, ne, zero⟩ : ∃ p, p ≠ (false, false) ∧ read (color f) p = false := by
    cases color f
    · exact ⟨(false, true), ⟨(by intro h; cases h), rfl⟩⟩
    · exact ⟨(true, false), ⟨(by intro h; cases h), rfl⟩⟩
    · exact ⟨(true, true), ⟨(by intro h; cases h), rfl⟩⟩
  have left := normal ok p
  have right := normal ok.symm p
  have clear (b : Bool) : (b ^^ false) = b := by cases b <;> rfl
  rw [zero, clear] at left
  rw [← eq, zero, clear] at right
  exact ne (ok _ _ left right)

/-- The reader receives both colours in the same order as the bits. -/
def decode (c d : Color) (i j : Bool) : Answer :=
  match c, d with
  | .x, .y => (i, j)
  | .y, .x => (j, i)
  | .x, .parity => (i, i ^^ j)
  | .parity, .x => (j, i ^^ j)
  | .y, .parity => (i ^^ j, i)
  | .parity, .y => (i ^^ j, j)
  | .x, .x | .y, .y | .parity, .parity => (false, false)

theorem decodeRead {c d : Color} (h : c ≠ d) (p : Answer) :
    decode c d (read c p) (read d p) = p := by
  obtain ⟨x, y⟩ := p
  cases c <;> cases d <;> first | exact False.elim (h rfl) | cases x <;> cases y <;> rfl

theorem recover {c d : Color} (h : c ≠ d) : Joint (read c) (read d) := by
  intro p q a b
  have e := decodeRead h p
  rw [a, b] at e
  exact e.symm.trans (decodeRead h q)

/-- Undo the two possible complements before decoding. -/
def restore (f g : Answer → Bool) (i j : Bool) : Answer :=
  decode (color f) (color g) (f (false, false) ^^ i) (g (false, false) ^^ j)

theorem restoreBits (ok : Joint f g) (x y : Bool) :
    f (restore f g x y) = x ∧ g (restore f g x y) = y := by
  have inv (c d : Color) (ne : c ≠ d) (i j : Bool) :
      read c (decode c d i j) = i ∧ read d (decode c d i j) = j := by
    cases c <;> cases d <;>
      first | exact False.elim (ne rfl) | cases i <;> cases j <;> exact ⟨rfl, rfl⟩
  have cancel (b a : Bool) : (b ^^ (b ^^ a)) = a := by cases b <;> cases a <;> rfl
  have both := inv _ _ (separate ok) (f (false, false) ^^ x) (g (false, false) ^^ y)
  rw [normal ok (restore f g x y), normal ok.symm (restore f g x y)]
  unfold restore
  rw [both.1, both.2, cancel, cancel]
  exact ⟨rfl, rfl⟩

theorem full (ok : Joint f g) (x y : Bool) : ∃ p, f p = x ∧ g p = y :=
  ⟨_, restoreBits ok x y⟩

theorem restoreAnswer (ok : Joint f g) (p : Answer) : restore f g (f p) (g p) = p :=
  let both := restoreBits ok (f p) (g p)
  ok _ _ both.1 both.2

theorem losslessIff (pair : H → H → Prop) :
    (∃ enc, Lossless pair enc) ↔ Colorable pair Color := by
  constructor
  · rintro ⟨enc, ok⟩
    exact ⟨fun a => color (enc a), fun a b e => separate (ok a b e)⟩
  · rintro ⟨c, good⟩
    exact ⟨fun a => read (c a), fun a b e => recover (good a b e)⟩

/-- Command false flips x and true flips y. -/
def flip (axis : Bool) (p : Answer) : Answer :=
  if axis then (p.1, !p.2) else (!p.1, p.2)

def LocalFlips (enc : Encoder H) : Prop :=
  ∃ update : H → Bool → Bool → Bool, ∀ h axis p,
    update h axis (enc h p) = enc h (flip axis p)

theorem flips (c : H → Color) : LocalFlips (fun h => read (c h)) := by
  refine ⟨fun h axis bit => bit ^^ read (c h) (flip axis (false, false)), ?_⟩
  rintro h axis ⟨x, y⟩
  dsimp only
  cases c h <;> cases axis <;> cases x <;> cases y <;> rfl

theorem flipsIff (pair : H → H → Prop) :
    (∃ enc, Lossless pair enc ∧ LocalFlips enc) ↔ Colorable pair Color := by
  constructor
  · rintro ⟨enc, ok, _⟩
    exact (losslessIff pair).mp ⟨enc, ok⟩
  · rintro ⟨c, good⟩
    exact ⟨_, fun a b e => recover (good a b e), flips c⟩

def triangle (a b : Color) : Prop := a ≠ b

theorem triangleFlips : Lossless triangle read ∧ LocalFlips read :=
  ⟨fun _ _ edge => recover edge, flips (fun a => a)⟩

theorem triangleNotTwo : ¬ Colorable triangle Bool := by
  rintro ⟨c, good⟩
  rcases collision (c .x) (c .y) (c .parity) with e | e | e
  · exact good .x .y (by intro h; cases h) e
  · exact good .x .parity (by intro h; cases h) e
  · exact good .y .parity (by intro h; cases h) e

end Dao.Alignment.Quarantined.PairReadout
