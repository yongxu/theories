import Questions

/-! A two-site comparison at a fixed request. Scores can be arbitrary naturals.
 The candidate menu and scores are the same under the two arrangements being
 compared. The free common reference can choose one of the candidates, not
 decide whether to change the menu, the future history, or recipients' ends. -/
set_option autoImplicit false

namespace Asked.Opportunity

abbrev Pay := Bool → Nat

def best (p : Pay) := max (p false) (p true)
def both (p o : Pay) : Pay := fun a => p a + o a
def common (p o : Pay) := best (both p o)
def separate (p o : Pay) := best p + best o

theorem canTake (p : Pay) (a : Bool) : p a ≤ best p := by
  cases a
  · exact Nat.le_max_left ..
  · exact Nat.le_max_right ..

theorem commonAttained (p o : Pay) :
    let a := decide (p false + o false < p true + o true)
    p a + o a = common p o := by
  dsimp [common, best, both]
  by_cases h : p false + o false < p true + o true <;> simp [h] <;> omega

theorem jointBound (p o : Pay) : common p o ≤ separate p o := by
  simp only [common, separate, best, both]
  omega

/-- No value for distinguishing the two if one candidate can maximize both. -/
theorem noRoom (p o : Pay) :
    common p o = separate p o ↔ ∃ a, p a = best p ∧ o a = best o := by
  constructor
  · intro eq
    let a := decide (p false + o false < p true + o true)
    refine ⟨a, ?_⟩
    have h : p a + o a = best p + best o := (commonAttained p o).trans eq
    have := canTake p a
    have := canTake o a
    omega
  · rintro ⟨a, hp, ho⟩
    apply Nat.le_antisymm (jointBound p o)
    rw [separate, ← hp, ← ho]
    exact canTake (both p o) a

/-- A distinction is available if the received histories differ at the time
 of choice. Knowing what to do with that distinction is charged separately. -/
def upper (p o : Pay) (apart : Bool) :=
  if apart then separate p o else common p o

def paid (p : Pay) (openNow : Bool) : Pay := fun a => if openNow then p a else 0

theorem usedBound (p o : Pay) (s a b : Bool) (same : s = false → a = b) :
    p a + o b ≤ upper p o s := by
  cases s
  · rw [same rfl]
    exact canTake (both p o) b
  · exact Nat.add_le_add (canTake p a) (canTake o b)

theorem upperPaid (p o : Pay) (s i j : Bool) :
    upper (paid p i) (paid o j) s ≤ upper p o s := by
  cases s <;> cases i <;> cases j <;>
    simp [upper, paid, separate, common, both, best] <;> omega

structure Slot where
  p : Pay
  o : Pay
  apart : Bool
  payP : Bool
  payO : Bool
  a : Bool
  b : Bool
  consistent : apart = false → a = b

namespace Slot
variable (s : Slot)

def base := common s.p s.o
def available := upper s.p s.o s.apart
def funded := upper (paid s.p s.payP) (paid s.o s.payO) s.apart
def actual := paid s.p s.payP s.a + paid s.o s.payO s.b

def room := s.available - s.base
def missed := s.available - s.funded
def unused := s.funded - s.actual

theorem identity : s.actual + s.missed + s.unused = s.base + s.room := by
  have h1 : s.base ≤ s.available := by
    simp only [base, available, upper]
    split
    · exact jointBound ..
    · exact Nat.le_refl _
  have h2 : s.funded ≤ s.available := upperPaid ..
  have h3 : s.actual ≤ s.funded := usedBound _ _ _ _ _ s.consistent
  unfold missed unused room
  omega

theorem roomIff : 0 < s.room ↔ s.apart = true ∧
    ¬∃ a, s.p a = best s.p ∧ s.o a = best s.o := by
  rw [← noRoom]
  have bound := jointBound s.p s.o
  simp only [room, available, base, upper]
  cases s.apart <;> simp <;> omega

end Slot

theorem account (ss : List Slot) :
    (ss.map Slot.actual).sum + (ss.map Slot.missed).sum + (ss.map Slot.unused).sum =
    (ss.map Slot.base).sum + (ss.map Slot.room).sum := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, List.sum_cons]
    have hs := s.identity
    omega

theorem beatsCommon (ss : List Slot) :
    (ss.map Slot.base).sum < (ss.map Slot.actual).sum ↔
    (ss.map Slot.missed).sum + (ss.map Slot.unused).sum < (ss.map Slot.room).sum := by
  have := account ss
  omega

/-- A returned distinction and conflicting best responses are both necessary.
 Even the best observer cannot split an identical record. -/
theorem needsQuestion {X : Type} (r : Rule X) (f g : X → Bool) (n : Nat)
    (pick : Log X → Bool) (p o : Pay)
    (win : common p o < p (pick (log r f n)) + o (pick (log r g n))) :
    (∃ q b, (q,b) ∈ log r f n ∧ answer f q ≠ answer g q) ∧
    ¬∃ a, p a = best p ∧ o a = best o := by
  constructor
  · apply Classical.byContradiction
    intro none
    have eq := (sameLog r f g n).mpr (fun q b mem =>
      Classical.byContradiction (fun diff => none ⟨q,b,mem,diff⟩))
    rw [eq] at win
    exact Nat.not_lt_of_le (canTake (both p o) (pick (log r g n))) win
  · rw [← noRoom]
    intro eq
    rw [eq] at win
    exact Nat.not_lt_of_le (Nat.add_le_add (canTake p _) (canTake o _)) win

end Asked.Opportunity
