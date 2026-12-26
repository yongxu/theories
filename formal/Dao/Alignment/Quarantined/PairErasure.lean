/- STATUS 2026-12-21: RETRACTED as evidence of role formation; kept as a checked
finite lemma.
What is proved: an injective self-map of a finite list is onto (`onto`, `full`). If an
injective recoding of the 4 x 4 board is followed by two local maps whose joint kernel
is "erase one bit", exactly one local map is injective (`split`).
Mathematical kernel: pigeonhole on 16 points with no spare codeword.
The general finite fact `onto` is correct and reusable. The role-formation reading built
on `split` (see PhasedCopy) is retracted because it collapses with one extra state.
See docs/design/REDISCOVERING-CONCEPTS.zh.md#roles.
-/
import Init

set_option genInjectivity false
set_option autoImplicit false

/-!
# Which side of a pair can forget?

**Main theorem.** `split`: If two local maps on an injectively encoded two-cell board keep exactly the distinctions remaining after erasing one bit, one map is one-to-one.

Allow an arbitrary injective recoding of the four bits into two cells.
If two local maps jointly preserve exactly the distinctions left after
erasing one bit, exactly one local map must be one-to-one. There is no
assumption that the encoding respects the partition into cells.
-/

namespace Dao.Alignment.Theory.PairErasure

abbrev Cell := Bool × Bool
abbrev Board := Cell × Cell

def OneToOne (f : Cell → Cell) : Prop := ∀ a b, f a = f b → a = b

def erase (p : Board) : Board := (p.1, (p.2.1, false))

/-! ## No unused codeword -/

private theorem member {X : Type} [DecidableEq X] (x : X) (xs : List X) :
    x ∈ xs ∨ x ∉ xs := by
  induction xs with
  | nil => exact .inr (fun h => by cases h)
  | cons a xs ih =>
    if e : x = a then exact .inl (e.symm ▸ List.Mem.head xs)
    else
      rcases ih with h | h
      · exact .inl (.tail _ h)
      · right
        intro hx
        cases hx with
        | head => exact e rfl
        | tail _ ht => exact h ht

/-- Remove the head of a finite list closed under an injection. Redirect
the arrow entering the head to its successor and apply induction. -/
private theorem onto {X : Type} [DecidableEq X] (xs : List X) (f : X → X)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y)
    (closed : ∀ x ∈ xs, f x ∈ xs) :
    ∀ z ∈ xs, ∃ p ∈ xs, f p = z := by
  induction xs generalizing f with
  | nil =>
    intro z h
    cases h
  | cons a xs ih =>
    intro z hz
    have tail {x : X} (h : x ∈ xs) : x ∈ a :: xs := .tail _ h
    have reduce {x : X} (h : x ∈ a :: xs) (ne : x ≠ a) : x ∈ xs := by
      cases h with
      | head => exact absurd rfl ne
      | tail _ hx => exact hx
    rcases member a xs with ha | ha
    · have drop {x : X} (h : x ∈ a :: xs) : x ∈ xs := by
        cases h with
        | head => exact ha
        | tail _ hx => exact hx
      obtain ⟨p, hp, e⟩ := ih f (fun x hx y hy => inj x (tail hx) y (tail hy))
        (fun x hx => drop (closed x (tail hx))) z (drop hz)
      exact ⟨p, tail hp, e⟩
    · have apart (x : X) (hx : x ∈ xs) : f x ≠ f a := by
        intro e
        exact ha ((inj x (tail hx) a (.head _) e) ▸ hx)
      let g (x : X) := if f x = a then f a else f x
      have gi : ∀ x ∈ xs, ∀ y ∈ xs, g x = g y → x = y := by
        intro x hx y hy e
        unfold g at e
        apply inj x (tail hx) y (tail hy)
        by_cases ex : f x = a <;> by_cases ey : f y = a
        · exact ex.trans ey.symm
        · rw [if_pos ex, if_neg ey] at e
          exact absurd e.symm (apart y hy)
        · rw [if_neg ex, if_pos ey] at e
          exact absurd e (apart x hx)
        · rw [if_neg ex, if_neg ey] at e
          exact e
      have gc : ∀ x ∈ xs, g x ∈ xs := by
        intro x hx
        unfold g
        if e : f x = a then
          rw [if_pos e]
          exact reduce (closed a (.head _)) (fun h => apart x hx (e.trans h.symm))
        else
          rw [if_neg e]
          exact reduce (closed x (tail hx)) e
      if ez : z = a then
        if fixed : f a = a then exact ⟨a, .head _, fixed.trans ez.symm⟩
        else
          obtain ⟨p, hp, e⟩ := ih g gi gc (f a) (reduce (closed a (.head _)) fixed)
          if hit : f p = a then exact ⟨p, tail hp, hit.trans ez.symm⟩
          else
            unfold g at e
            rw [if_neg hit] at e
            exact absurd e (apart p hp)
      else
        obtain ⟨p, hp, e⟩ := ih g gi gc z (reduce hz ez)
        unfold g at e
        if hit : f p = a then
          rw [if_pos hit] at e
          exact ⟨a, .head _, e⟩
        else
          rw [if_neg hit] at e
          exact ⟨p, tail hp, e⟩

private def cells : List Cell :=
  [(false, false), (false, true), (true, false), (true, true)]

private def boards := cells.flatMap fun a => cells.map fun b => (a, b)

private theorem listed (z : Board) : z ∈ boards := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := z
  cases a <;> cases b <;> cases c <;> cases d <;>
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail)

theorem full (encode : Board → Board)
    (injective : ∀ p q, encode p = encode q → p = q) (z : Board) :
    ∃ p, encode p = z := by
  obtain ⟨p, _, e⟩ := onto boards encode (fun x _ y _ => injective x y)
    (fun x _ => listed (encode x)) z (listed z)
  exact ⟨p, e⟩

/-! ## A finite test for retaining all distinctions -/

private def Collision (f : Cell → Cell) : Prop := ∃ a b, a ≠ b ∧ f a = f b

private def someCell (P : Cell → Prop) [∀ x, Decidable (P x)] :
    Decidable (∃ x, P x) :=
  if a : P (false, false) then .isTrue ⟨_, a⟩
  else if b : P (false, true) then .isTrue ⟨_, b⟩
  else if c : P (true, false) then .isTrue ⟨_, c⟩
  else if d : P (true, true) then .isTrue ⟨_, d⟩
  else .isFalse (by
    rintro ⟨⟨x,y⟩, h⟩
    cases x <;> cases y <;> first | exact a h | exact b h | exact c h | exact d h)

private instance collisionTest (f : Cell → Cell) : Decidable (Collision f) :=
  @someCell (fun a => ∃ b, a ≠ b ∧ f a = f b) fun a =>
    someCell (fun b => a ≠ b ∧ f a = f b)

def retained (f : Cell → Cell) : Bool := if Collision f then false else true

private theorem lost (f : Cell → Cell) (h : retained f = false) : Collision f := by
  if bad : Collision f then exact bad
  else
    unfold retained at h
    rw [if_neg bad] at h
    cases h

theorem retainedIff (f : Cell → Cell) : retained f = true ↔ OneToOne f := by
  constructor
  · intro h a b e
    if same : a = b then exact same
    else
      unfold retained at h
      rw [if_pos (show Collision f from ⟨a, b, same, e⟩)] at h
      cases h
  · intro inj
    cases e : retained f with
    | true => rfl
    | false =>
      obtain ⟨a, b, ne, same⟩ := lost f e
      exact absurd (inj a b same) ne

/-! ## The erasure fibres have exactly two points -/

private theorem recover {p q : Board} (h : erase p = erase q) (bit : p.2.2 = q.2.2) :
    p = q :=
  let a := congrArg Prod.fst h
  let b := congrArg (fun z => z.2.1) h
  Prod.ext a (Prod.ext b bit)

private theorem atMostTwo {p q r : Board} (a : erase p = erase q) (b : erase p = erase r) :
    p = q ∨ p = r ∨ q = r := by
  have pair (x y z : Bool) : x = y ∨ x = z ∨ y = z := by
    cases x <;> cases y <;> cases z <;>
      first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
  rcases pair p.2.2 q.2.2 r.2.2 with h | h | h
  · exact .inl (recover a h)
  · exact .inr (.inl (recover b h))
  · exact .inr (.inr (recover (a.symm.trans b) h))

theorem split (encode : Board → Board) (f g : Cell → Cell)
    (injective : ∀ p q, encode p = encode q → p = q)
    (kernel : ∀ p q, (f (encode p).1 = f (encode q).1 ∧
      g (encode p).2 = g (encode q).2) ↔ erase p = erase q) :
    retained f ≠ retained g := by
  intro eq
  cases e : retained f with
  | true =>
    -- Both injective would preserve the erased bit too.
    let p : Board := ((false, false), (false, false))
    let q : Board := ((false, false), (false, true))
    have h := (kernel p q).2 rfl
    have same := injective p q (Prod.ext ((retainedIff f).1 e _ _ h.1)
      ((retainedIff g).1 (eq.symm.trans e) _ _ h.2))
    exact Bool.noConfusion (congrArg (fun z => z.2.2) same)
  | false =>
    -- Two collisions yield a rectangle. Three corners already suffice.
    obtain ⟨a, b, ab, left⟩ := lost f e
    obtain ⟨c, d, cd, right⟩ := lost g (eq.symm.trans e)
    obtain ⟨p, hp⟩ := full encode injective (a, c)
    obtain ⟨q, hq⟩ := full encode injective (b, c)
    obtain ⟨r, hr⟩ := full encode injective (a, d)
    have pq : erase p = erase q := by
      apply (kernel p q).1
      rw [hp, hq]
      exact ⟨left, rfl⟩
    have pr : erase p = erase r := by
      apply (kernel p r).1
      rw [hp, hr]
      exact ⟨rfl, right⟩
    rcases atMostTwo pq pr with h | h | h
    · exact ab (congrArg Prod.fst (hp.symm.trans ((congrArg encode h).trans hq)))
    · exact cd (congrArg Prod.snd (hp.symm.trans ((congrArg encode h).trans hr)))
    · exact cd (congrArg Prod.snd (hq.symm.trans ((congrArg encode h).trans hr)))

end Dao.Alignment.Theory.PairErasure
