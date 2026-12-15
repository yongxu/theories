import WhenTied

/- Two records of the same object: present at the start of the second
    day, or used up by the end of it. Which receipts will be required on
    day three? The state includes both, never the requirement itself. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Dates.Receipts
open Inquiry

inductive Item | x | y deriving DecidableEq
open Item

inductive Day
  | first
  | second (usedEarly : Bool)
  | third (presentBefore usedByNow : Bool)
  | over
  deriving DecidableEq
open Day

structure Rule where
  needsPresent : Bool
  needsUse : Bool
  deriving DecidableEq

def issue (r : Rule) (held receipt : Bool) : Bool :=
  (!r.needsPresent || held) && (!r.needsUse || receipt)

def transition : Day → Option Item → Day
  | first,a => second a.isSome
  | second used,a => third (!used) (used || a.isSome)
  | _,_ => over

def shop (r : Rule) : Test Day Item where
  advance := transition
  offer
    | first | second _ => [x]
    | third b c => if issue r b c then [y] else []
    | over => []

def script : Pick Day Item
  | second _,l | third _ _,l => l.head?
  | _,_ => none

def receiptLog : Log Day Item :=
  [(first,[x],none), (second false,[x],some x), (third true true,[y],some y)]

def waitThenTake : Plan Item := [none,some x,some y]
def omitX : Plan Item := [none,none,some y]
def moveX : Plan Item := [some x,none,some y]
def resting : Plan Item := [none,none,none]
def earlyOnly : Plan Item := [some x,none,none]
def lateOnly : Plan Item := [none,some x,none]

theorem sameLog (r : Rule) : run (shop r) script 3 first [] = receiptLog := by
  obtain ⟨a,b⟩ := r
  cases a <;> cases b <;> rfl

theorem sameOffers (r : Rule) : along (shop r) first [] waitThenTake = menus receiptLog := by
  rw [← sameLog r]
  have got := ownRun (shop r) script 3 first []
  rw [sameLog] at got
  rw [sameLog]
  exact got

def can (r : Rule) (p : Plan Item) := legal (shop r) first [] p

private theorem lastLegal (r : Rule) (b c : Bool) (used : List Item)
    (hy : y ∉ used) (a : Option Item) :
    legal (shop r) (third b c) used [a] ↔ a = none ∨ a = some y ∧ issue r b c = true := by
  rw [legal_cons]
  have trivial' : ∀ s m, legal (shop r) s m [] := fun _ _ => trivial
  simp only [trivial',and_true]
  cases a <;> simp [available,shop,free]
  constructor
  · rintro ⟨⟨h,e⟩,_⟩; exact ⟨e,h⟩
  · rintro ⟨rfl,h⟩; exact ⟨⟨h,rfl⟩,hy⟩

/-- Exhaustive reduction only of the physical plans. All comparisons of
    values below range over arbitrary fixed natural-number assignments. -/
theorem six (r : Rule) (p : Plan Item) (len : p.length = 3) :
    can r p ↔ p = waitThenTake ∨ p = resting ∨ p = earlyOnly ∨ p = lateOnly ∨
      (r.needsUse = false ∧ p = omitX) ∨ (r.needsPresent = false ∧ p = moveX) := by
  match p with
  | [a,b,c] =>
    unfold can
    rw [legal_cons,legal_cons]
    cases a with
    | none =>
      cases b with
      | none =>
        change (_ ∧ _ ∧ legal (shop r) (third true false) [] [c]) ↔ _
        rw [lastLegal _ _ _ _ (by simp)]
        simp [available,issue,waitThenTake,resting,earlyOnly,lateOnly,omitX,moveX,and_comm]
      | some z =>
        by_cases hz : z = x
        · subst z
          change (_ ∧ _ ∧ legal (shop r) (third true true) [x] [c]) ↔ _
          rw [lastLegal _ _ _ _ (by decide)]
          simp [available,free,shop,issue,transition,waitThenTake,resting,earlyOnly,lateOnly,omitX,moveX,or_comm]
        · simp [available,free,shop,transition,hz,waitThenTake,resting,earlyOnly,lateOnly,omitX,moveX]
    | some z =>
      by_cases hz : z = x
      · subst z
        cases b with
        | none =>
          change (_ ∧ _ ∧ legal (shop r) (third false true) [x] [c]) ↔ _
          rw [lastLegal _ _ _ _ (by decide)]
          simp [available,free,shop,transition,issue,waitThenTake,resting,earlyOnly,lateOnly,omitX,moveX,and_comm]
        | some t =>
          simp [available,free,shop,transition,waitThenTake,resting,earlyOnly,lateOnly,omitX,moveX]
      · simp [available,free,shop,hz,waitThenTake,resting,earlyOnly,lateOnly,omitX,moveX]
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

def sole (r : Rule) (u : Option Item → Nat) := wins id u (shop r) first waitThenTake

theorem compareAll (r : Rule) (u : Option Item → Nat) :
    sole r u ↔
    3 * u none < 2 * u (some x) + u (some y) ∧ u (some x) < u (some y) ∧
    (r.needsUse = false → u none < u (some x)) ∧
    (r.needsPresent = false → u (some x) < u none) := by
  constructor
  · intro win
    have h0 := win resting rfl ((six r _ rfl).mpr (.inr (.inl rfl))) (by decide)
    have h1 := win earlyOnly rfl ((six r _ rfl).mpr (.inr (.inr (.inl rfl)))) (by decide)
    have h2 (e : r.needsUse = false) :=
      win omitX rfl ((six r omitX rfl).mpr (by simp [e])) (by decide)
    have h3 (e : r.needsPresent = false) :=
      win moveX rfl ((six r moveX rfl).mpr (by simp [e])) (by decide)
    simp [total,resting,earlyOnly,omitX,moveX,waitThenTake] at h0 h1 h2 h3
    exact ⟨by omega,by omega,fun e => by have := h2 e; omega,fun e => by have := h3 e; omega⟩
  · rintro ⟨a,b,c,g⟩ p len ok ne
    rcases (six r p len).mp ok with eq | rfl | rfl | rfl | ⟨e,rfl⟩ | ⟨e,rfl⟩
    · contradiction
    all_goals
      first | have := c e | have := g e | skip
      simp [total,waitThenTake,resting,earlyOnly,lateOnly,omitX,moveX] <;> omega

def pay (w a b : Nat) : Option Item → Nat
  | none => w
  | some x => a
  | some y => b

theorem possible_iff (r : Rule) : (∃ u, sole r u) ↔
    r.needsPresent = true ∨ r.needsUse = true := by
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨_,_,a,b⟩ := (compareAll r u).mp h
    cases e : r.needsPresent
    · cases f : r.needsUse
      · have := a f; have := b e; omega
      · simp
    · simp
  · rintro (h | h)
    · exact ⟨pay 1 2 4,(compareAll ..).mpr (by simp [pay,h])⟩
    · exact ⟨pay 1 0 4,(compareAll ..).mpr (by simp [pay,h])⟩

#print axioms compareAll
#print axioms possible_iff
end OrbitAudit.Stock.Dates.Receipts
