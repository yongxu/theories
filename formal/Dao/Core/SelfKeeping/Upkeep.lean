import Dao.Core.Kernel.Arithmetic
import Dao.Core.SelfKeeping.GoingOn

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# What is used up must be brought again

There is a stock of each condition. An act takes some, needs some to be there without using them,
and gives some. At each moment any list of acts the stock allows is done together, and what was left
unused wears. Nothing marks which conditions are the thing and which its surroundings; that cut is
drawn afterwards, anywhere.

**Main theorem.** `drawsIn`: take a family of conditions with a finite weight that wear does not
raise. If something is taken from it again and again, then again and again some act gives it
something, and no less than that same act takes from it; an act that only puts back what it took
counts.

**Main theorem.** `drawsFromOutside`: take besides finitely many conditions outside the family. If
an act that takes none of them and gives the family something always gives it less than it takes
from it, then again and again some act gives the family something, no less than it takes from it,
and takes something from outside it; what it takes outside it may put back. `closedStops`: if every
act loses by one such weight, nothing is done again and again; `closedRunsDown` counts how much can
be done in all.

**Main theorem.** `goneForGood`: if every way of making any of certain conditions takes or needs one
of them, and wear makes none of them, then once all are gone they never return.

**Assumes.** Having more never hurts: what is spoiled by excess, such as poison or crowding, is
outside this file, and so is a full store that blocks an act. One act may be done any number of
times in one moment, and one helper may help any number of acts at once. What helps may itself be
taken in that same moment, by another act or by the one it helps: a need asks only what was there
when the moment began. What is made is whole at the next moment. What comes in from beyond the
listed conditions has to be written as an act that takes nothing or gives more than it takes, or as
a wear that makes something. An act that takes and needs nothing can be done at every moment, as
often as one likes, for ever: that the supply keeps up is assumed, not shown.

**Does not show.** Where the acts come from, or how the first thing arose. That what can go on will
go on. Doing nothing is always allowed, so an unending history by itself says nothing here; what is
asked is that something be done again and again, or be there at every moment. The accounting is
known: what is gone for good is a siphon of a Petri net (Commoner 1972; Angeli, De Leenheer and
Sontag 2007), and that what is used must be made again has been argued for living things by Montévil
and Mossio (2015). No novelty is claimed. Section 3 has an ancestor,
`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Dissipation.lean`.
Not repeated here: worlds with conditions without end, where every step loses and one eater is still
fed for ever, by a fresh fuel at each step; that where one member of a losing family rises another
falls in the same step; and that a family whose members rise again and again, or that feeds more and
more, must draw from beyond.
-/

namespace Dao.Core.SelfKeeping.Upkeep

open Dao.Core.SelfKeeping.GoingOn
open Dao.Core.Kernel.Arithmetic

universe u v

variable {C : Type u} {P : Type v}

/-! ## 1. A world of stocks -/

/-- No less of anything. -/
def Le (m n : C → Nat) : Prop := ∀ c, m c ≤ n c

theorem leRefl (m : C → Nat) : Le m m := fun _ => Nat.le_refl _

theorem leTrans {a b d : C → Nat} (h : Le a b) (k : Le b d) : Le a d :=
  fun c => Nat.le_trans (h c) (k c)

/-- What each act takes, needs to be there, and gives, and what becomes of what is left unused. -/
structure World (C : Type u) (P : Type v) where
  take : P → C → Nat
  need : P → C → Nat
  give : P → C → Nat
  wear : (C → Nat) → C → Nat
  wearUp : ∀ {m n : C → Nat}, Le m n → Le (wear m) (wear n)

/-- What a list of acts comes to. -/
def total (f : P → C → Nat) : List P → C → Nat
  | [], _ => 0
  | p :: l, c => f p c + total f l c

theorem subMono {a b : Nat} (h : a ≤ b) : ∀ d, a - d ≤ b - d
  | 0 => h
  | d + 1 => Nat.pred_le_pred (subMono h d)

theorem subLe (a : Nat) : ∀ b, a - b ≤ a
  | 0 => Nat.le_refl _
  | b + 1 => Nat.le_trans (Nat.pred_le _) (subLe a b)

namespace World

variable (W : World C P)

/-- What is left after `l` has taken its share. -/
def rest (l : List P) (m : C → Nat) : C → Nat := fun c => m c - total W.take l c

/-- The world as acts done moment by moment, any number of them together. -/
def doing : Doing (C → Nat) (List P) where
  le := Le
  same := leRefl
  trans := leTrans
  can l m := Le (total W.take l) m ∧ ∀ p, p ∈ l → Le (W.need p) m
  after l m c := total W.give l c + W.wear (W.rest l m) c
  canUp h k := ⟨leTrans k.1 h, fun p hp => leTrans (k.2 p hp) h⟩
  afterUp h c := Nat.add_le_add_left (W.wearUp (fun d => subMono (h d) _) c) _

/-- With finitely many conditions, some later stock is at least as large as an earlier one. -/
theorem rises {all : List C} (hall : ∀ c, c ∈ all) :
    AlmostFull (fun x y : C → Nat => True → True → W.doing.le x y) :=
  (amountsRise (fun (m : C → Nat) c => m c) all).weaken (fun _ _ h _ _ c => h c (hall c))

end World

/-- All the acts of a course, one after another. -/
def acts : List (List P) → List P
  | [] => []
  | l :: ls => l ++ acts ls

theorem memSplit {p : P} : ∀ {l k : List P}, p ∈ l ++ k → p ∈ l ∨ p ∈ k
  | [], _, h => Or.inr h
  | q :: l, k, h => by
      have h' : p ∈ q :: (l ++ k) := h
      cases h' with
      | head => exact Or.inl (.head _)
      | tail _ m => exact (memSplit m).elim (fun a => Or.inl (.tail _ a)) Or.inr

theorem memLeft {p : P} : ∀ {l : List P} (k : List P), p ∈ l → p ∈ l ++ k
  | _ :: _, _, .head _ => .head _
  | _ :: _, k, .tail _ h => .tail _ (memLeft k h)

theorem memRight {p : P} : ∀ (l : List P) {k : List P}, p ∈ k → p ∈ l ++ k
  | [], _, h => h
  | _ :: l, _, h => .tail _ (memRight l h)

theorem memActs {p : P} {l : List P} (hp : p ∈ l) : ∀ {ls : List (List P)}, l ∈ ls → p ∈ acts ls
  | _ :: _, .head _ => memLeft _ hp
  | _ :: _, .tail _ h => memRight _ (memActs hp h)

theorem ofActs {p : P} : ∀ {ls : List (List P)}, p ∈ acts ls → ∃ l, l ∈ ls ∧ p ∈ l
  | l :: ls, h => (memSplit h).elim (fun a => ⟨l, .head _, a⟩) (fun a => by
      obtain ⟨k, hk, e⟩ := ofActs a; exact ⟨k, .tail _ hk, e⟩)

theorem totalAppend (f : P → C → Nat) (c : C) :
    ∀ l k : List P, total f (l ++ k) c = total f l c + total f k c
  | [], _ => (Nat.zero_add _).symm
  | p :: l, k => by
      show f p c + total f (l ++ k) c = f p c + total f l c + total f k c
      rw [totalAppend f c l k, Nat.add_assoc]

theorem leTotal (f : P → C → Nat) (c : C) {p : P} : ∀ {l : List P}, p ∈ l → f p c ≤ total f l c
  | _ :: _, .head _ => Nat.le_add_right _ _
  | _ :: _, .tail _ h => Nat.le_trans (leTotal f c h) (Nat.le_add_left _ _)

theorem zeroOrPos : ∀ n : Nat, n = 0 ∨ 0 < n
  | 0 => Or.inl rfl
  | n + 1 => Or.inr (Nat.succ_pos n)

theorem someGives (f : P → C → Nat) (c : C) : ∀ {l : List P}, 0 < total f l c →
    ∃ p, p ∈ l ∧ 0 < f p c
  | p :: l, h => by
      cases zeroOrPos (f p c) with
      | inr k => exact ⟨p, .head _, k⟩
      | inl k =>
          have h' : 0 < f p c + total f l c := h
          rw [k, Nat.zero_add] at h'
          obtain ⟨q, hq, e⟩ := someGives f c h'
          exact ⟨q, .tail _ hq, e⟩

/-! ## 2. Keeping books -/

/-- A weight of stocks that adds up. -/
def Adds (φ : (C → Nat) → Nat) : Prop :=
  ∀ a b d : C → Nat, (∀ c, a c = b c + d c) → φ a = φ b + φ d

/-- The amount of one condition adds up. -/
theorem amountAdds (c : C) : Adds (fun m : C → Nat => m c) := fun _ _ _ h => h c

theorem addsZero {φ : (C → Nat) → Nat} (h : Adds φ) : φ (fun _ => 0) = 0 := by
  have e := h (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => rfl)
  exact addLeftCancel (k := φ (fun _ => 0)) (b := 0) e.symm

/-- More never weighs less. -/
theorem Adds.up {φ : (C → Nat) → Nat} (h : Adds φ) {m n : C → Nat} (k : Le m n) : φ m ≤ φ n := by
  rw [h n m (fun c => n c - m c) (fun c => (addSubOfLe (k c)).symm)]
  exact Nat.le_add_right _ _

/-- The weight of what a list of acts comes to. -/
def sum (φ : (C → Nat) → Nat) (f : P → C → Nat) : List P → Nat
  | [] => 0
  | p :: l => φ (f p) + sum φ f l

theorem addsTotal {φ : (C → Nat) → Nat} (h : Adds φ) (f : P → C → Nat) :
    ∀ l, φ (total f l) = sum φ f l
  | [] => addsZero h
  | p :: l => by
      have e := h (total f (p :: l)) (f p) (total f l) (fun _ => rfl)
      rw [addsTotal h f l] at e; exact e

theorem sumAppend (φ : (C → Nat) → Nat) (f : P → C → Nat) :
    ∀ l k, sum φ f (l ++ k) = sum φ f l + sum φ f k
  | [], _ => (Nat.zero_add _).symm
  | p :: l, k => by
      show φ (f p) + sum φ f (l ++ k) = φ (f p) + sum φ f l + sum φ f k
      rw [sumAppend φ f l k, Nat.add_assoc]

theorem somePos (φ : (C → Nat) → Nat) (f : P → C → Nat) : ∀ {l : List P}, 0 < sum φ f l →
    ∃ p, p ∈ l ∧ 0 < φ (f p)
  | p :: l, h => by
      cases zeroOrPos (φ (f p)) with
      | inr k => exact ⟨p, .head _, k⟩
      | inl k =>
          have h' : 0 < φ (f p) + sum φ f l := h
          rw [k, Nat.zero_add] at h'
          obtain ⟨q, hq, e⟩ := somePos φ f h'
          exact ⟨q, .tail _ hq, e⟩

theorem findOr {K : C → Prop} (dec : ∀ c, K c ∨ ¬ K c) : ∀ l : List C,
    (∃ c, K c) ∨ ∀ c, c ∈ l → ¬ K c
  | [] => Or.inr (fun _ h => nomatch h)
  | c :: l => by
      cases dec c with
      | inl h => exact Or.inl ⟨c, h⟩
      | inr h =>
          cases findOr dec l with
          | inl k => exact Or.inl k
          | inr k =>
              refine Or.inr (fun d hd => ?_)
              cases hd with
              | head => exact h
              | tail _ m => exact k d m

namespace World

variable (W : World C P)

/-- Something holds of the list done and the stock at some moment of the course. -/
def During (K : List P → (C → Nat) → Prop) : List (List P) → (C → Nat) → Prop
  | [], _ => False
  | l :: ls, m => K l m ∨ During K ls (W.doing.after l m)

/-- At this moment some of the weight is lost to wear. -/
def Worn (φ : (C → Nat) → Nat) (l : List P) (m : C → Nat) : Prop :=
  φ (W.wear (W.rest l m)) < φ (W.rest l m)

/-- One moment: what is there after, and what was taken, come from what was there and what was
given. -/
theorem bookOne {φ : (C → Nat) → Nat} (h : Adds φ) {l : List P} {m : C → Nat}
    (k : W.doing.can l m) :
    φ (W.doing.after l m) + sum φ W.take l + φ (W.rest l m) =
      φ m + sum φ W.give l + φ (W.wear (W.rest l m)) := by
  have e1 := h (W.doing.after l m) (total W.give l) (W.wear (W.rest l m)) (fun _ => rfl)
  have e2 := h m (total W.take l) (W.rest l m) (fun c => (addSubOfLe (k.1 c)).symm)
  rw [addsTotal h] at e1 e2
  rw [e1, e2]
  generalize φ (W.wear (W.rest l m)) = a
  generalize φ (W.rest l m) = b
  generalize sum φ W.give l = g
  generalize sum φ W.take l = t
  rw [Nat.add_assoc (g + a), Nat.add_comm (g + a), ← Nat.add_assoc]

/-- A whole course, for a weight that wear does not raise: what is there after and all that was
taken are covered by what was there and all that was given, with something over if any weight was
lost to wear. -/
theorem books {φ : (C → Nat) → Nat} (h : Adds φ) (wears : ∀ m, φ (W.wear m) ≤ φ m) :
    ∀ (ls : List (List P)) {m : C → Nat}, W.doing.Goes ls m →
      φ (W.doing.run ls m) + sum φ W.take (acts ls) ≤ φ m + sum φ W.give (acts ls) ∧
        (W.During (W.Worn φ) ls m →
          φ (W.doing.run ls m) + sum φ W.take (acts ls) < φ m + sum φ W.give (acts ls))
  | [], _, _ => ⟨Nat.le_refl _, fun f => f.elim⟩
  | l :: ls, m, g => by
      have one := W.bookOne h g.1
      have ih := books h wears ls g.2
      have w := wears (W.rest l m)
      show φ (W.doing.run ls (W.doing.after l m)) + sum φ W.take (l ++ acts ls) ≤
          φ m + sum φ W.give (l ++ acts ls) ∧
        (φ (W.wear (W.rest l m)) < φ (W.rest l m) ∨ W.During (W.Worn φ) ls (W.doing.after l m) →
          φ (W.doing.run ls (W.doing.after l m)) + sum φ W.take (l ++ acts ls) <
            φ m + sum φ W.give (l ++ acts ls))
      rw [sumAppend, sumAppend]
      generalize φ (W.doing.run ls (W.doing.after l m)) = x at *
      generalize φ (W.doing.after l m) = y at *
      generalize φ m = z at *
      generalize φ (W.wear (W.rest l m)) = a at *
      generalize φ (W.rest l m) = b at *
      generalize sum φ W.take l = t1 at *
      generalize sum φ W.take (acts ls) = t2 at *
      generalize sum φ W.give l = g1 at *
      generalize sum φ W.give (acts ls) = g2 at *
      have e1 : x + (t1 + t2) = t1 + (x + t2) := Nat.add_left_comm x t1 t2
      have e2 : t1 + (y + g2) = (y + t1) + g2 := by rw [← Nat.add_assoc, Nat.add_comm t1 y]
      have here : y + t1 ≤ z + g1 := leOfAddLeAddRight b (by
        rw [one]; exact Nat.add_le_add_left w _)
      rw [e1, ← Nat.add_assoc z]
      refine ⟨Nat.le_trans (Nat.add_le_add_left ih.1 t1) (by
        rw [e2]; exact Nat.add_le_add_right here g2), fun lost => ?_⟩
      cases lost with
      | inr k =>
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (ih.2 k) t1) (by
            rw [e2]; exact Nat.add_le_add_right here g2)
      | inl k =>
          have strict : y + t1 < z + g1 := leOfAddLeAddRight b (by
            rw [Nat.succ_add, one]; exact Nat.add_lt_add_left k _)
          exact Nat.lt_of_le_of_lt (Nat.add_le_add_left ih.1 t1) (by
            rw [e2]; exact Nat.add_lt_add_right strict g2)

/-- In a round, if some of a weight that wear does not raise is taken or lost to wear, some act of
the round gives some of it. -/
theorem paidBack {φ : (C → Nat) → Nat} (h : Adds φ) (wears : ∀ m, φ (W.wear m) ≤ φ m)
    {ls : List (List P)} {m : C → Nat} (g : W.doing.Goes ls m) (back : Le m (W.doing.run ls m))
    (used : 0 < sum φ W.take (acts ls) ∨ W.During (W.Worn φ) ls m) :
    ∃ p, p ∈ acts ls ∧ 0 < φ (W.give p) := by
  have b := W.books h wears ls g
  have r := h.up back
  refine somePos φ W.give ?_
  cases used with
  | inl t =>
      exact Nat.lt_of_lt_of_le t (leOfAddLeAddLeft
        (Nat.le_trans (Nat.add_le_add_right r _) b.1))
  | inr w =>
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (ltOfAddLtAddLeft
        (Nat.lt_of_le_of_lt (Nat.add_le_add_right r _) (b.2 w)))

/-! ## 3. A circle that loses must draw from outside -/

/-- What a list of acts costs, act by act. -/
def cost (k : P → Nat) : List P → Nat
  | [] => 0
  | p :: l => k p + cost k l

theorem costLe (φ : (C → Nat) → Nat) (k : P → Nat) : ∀ {l : List P},
    (∀ p, p ∈ l → φ (W.give p) + k p ≤ φ (W.take p)) →
      cost k l + sum φ W.give l ≤ sum φ W.take l
  | [], _ => Nat.le_refl _
  | p :: l, h => by
      show k p + cost k l + (φ (W.give p) + sum φ W.give l) ≤ φ (W.take p) + sum φ W.take l
      rw [Nat.add_add_add_comm, Nat.add_comm (k p)]
      exact Nat.add_le_add (h p (.head _)) (costLe φ k (fun q hq => h q (.tail _ hq)))

/-- If every act done costs the weight something and wear does not raise it, all the costs of a
course are met from the weight at its start. -/
theorem closedRunsDown {φ : (C → Nat) → Nat} (h : Adds φ) (wears : ∀ m, φ (W.wear m) ≤ φ m)
    (k : P → Nat) {ls : List (List P)} {m : C → Nat} (g : W.doing.Goes ls m)
    (costs : ∀ p, p ∈ acts ls → φ (W.give p) + k p ≤ φ (W.take p)) :
    φ (W.doing.run ls m) + cost k (acts ls) ≤ φ m := by
  have b := (W.books h wears ls g).1
  have l := W.costLe φ k costs
  refine leOfAddLeAddRight (sum φ W.give (acts ls)) ?_
  rw [Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left l _) b

theorem costPos {k : P → Nat} {p : P} : ∀ {l : List P}, p ∈ l → 0 < k p → 0 < cost k l
  | _ :: _, .head _, h => Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
  | _ :: _, .tail _ m, h => Nat.lt_of_lt_of_le (costPos m h) (Nat.le_add_left _ _)

/-- An act that gives the family something, and no less than it takes from it. -/
def Brings (φ : (C → Nat) → Nat) (p : P) : Prop := 0 < φ (W.give p) ∧ φ (W.take p) ≤ φ (W.give p)

theorem bringsOr (φ : (C → Nat) → Nat) : ∀ l : List P,
    (∃ p, p ∈ l ∧ W.Brings φ p) ∨ ∀ p, p ∈ l → φ (W.give p) = 0 ∨ φ (W.give p) < φ (W.take p)
  | [] => Or.inr (fun _ h => nomatch h)
  | p :: l => by
      cases bringsOr φ l with
      | inl h => obtain ⟨q, hq, e⟩ := h; exact Or.inl ⟨q, .tail _ hq, e⟩
      | inr h =>
          have mine : W.Brings φ p ∨ (φ (W.give p) = 0 ∨ φ (W.give p) < φ (W.take p)) := by
            cases zeroOrPos (φ (W.give p)) with
            | inl z => exact Or.inr (Or.inl z)
            | inr pos =>
                exact (Nat.lt_or_ge (φ (W.give p)) (φ (W.take p))).elim
                  (fun k => Or.inr (Or.inr k)) (fun k => Or.inl ⟨pos, k⟩)
          cases mine with
          | inl k => exact Or.inl ⟨p, .head _, k⟩
          | inr k =>
              refine Or.inr (fun q hq => ?_)
              cases hq with
              | head => exact k
              | tail _ m => exact h q m

/-- If a family that wear does not add to is taken from again and again, then from any moment on
some act brings it something or its weight falls. -/
theorem bringsOrFalls {φ : (C → Nat) → Nat} (h : Adds φ) (wears : ∀ m, φ (W.wear m) ≤ φ m)
    {m : C → Nat} {does : Nat → List P} (e : W.doing.Endless m does)
    (again : Doing.Again (fun l => ∃ p, p ∈ l ∧ 0 < φ (W.take p)) does) (i : Nat) :
    (∃ t, i ≤ t ∧ ∃ p, p ∈ does t ∧ W.Brings φ p) ∨
      ∃ j, i ≤ j ∧ φ (W.doing.state m does j) < φ (W.doing.state m does i) := by
  obtain ⟨t, ht, p, hp, pos⟩ := again i
  obtain ⟨n, hn⟩ := Nat.le.dest ht
  cases W.bringsOr φ (acts (Doing.stretch does i (n + 1))) with
  | inl found =>
      obtain ⟨q, hq, b⟩ := found
      obtain ⟨l, hl, hql⟩ := ofActs hq
      obtain ⟨u, hu, el⟩ := Doing.ofStretch does hl
      exact Or.inl ⟨u, hu, q, by rw [el]; exact hql, b⟩
  | inr none =>
      refine Or.inr ⟨i + (n + 1), Nat.le_add_right _ _, ?_⟩
      have b := W.closedRunsDown h wears (fun q => φ (W.take q) - φ (W.give q))
        (W.doing.stretchGoes e (n + 1) i) (fun q hq => (none q hq).elim
          (fun z => by rw [z, Nat.zero_add]; exact subLe _ _)
          (fun l => by rw [addSubOfLe (Nat.le_of_lt l)]; exact Nat.le_refl _))
      rw [W.doing.stretchRun m does (n + 1) i] at b
      have mem : p ∈ acts (Doing.stretch does i (n + 1)) :=
        memActs hp (Doing.inStretch does ht (by rw [← hn]; exact Nat.lt_succ_self _))
      refine Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (costPos mem ?_)) b
      exact (none p mem).elim (fun z => by
        show 0 < φ (W.take p) - φ (W.give p); rw [z]; exact pos) subPosOfLt

/-- A family of conditions with a finite weight, which wear does not raise. If something is taken
from it again and again, then again and again some act brings it as much as that act takes from it.
-/
theorem drawsIn {φ : (C → Nat) → Nat} (h : Adds φ) (wears : ∀ m, φ (W.wear m) ≤ φ m)
    {m : C → Nat} {does : Nat → List P} (e : W.doing.Endless m does)
    (again : Doing.Again (fun l => ∃ p, p ∈ l ∧ 0 < φ (W.take p)) does) :
    Doing.Again (fun l => ∃ p, p ∈ l ∧ W.Brings φ p) does := by
  have down : ∀ k i, φ (W.doing.state m does i) ≤ k →
      ∃ t, i ≤ t ∧ ∃ p, p ∈ does t ∧ W.Brings φ p := by
    intro k
    induction k with
    | zero =>
        intro i hi
        exact (W.bringsOrFalls h wears e again i).elim id (fun ⟨_, _, hj⟩ =>
          absurd (Nat.lt_of_lt_of_le hj hi) (Nat.not_lt_zero _))
    | succ k ih =>
        intro i hi
        refine (W.bringsOrFalls h wears e again i).elim id (fun ⟨j, hij, hj⟩ => ?_)
        obtain ⟨t, ht, r⟩ := ih j (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hj hi))
        exact ⟨t, Nat.le_trans hij ht, r⟩
  exact fun i => down _ i (Nat.le_refl _)

/-- The weight does not look at this condition: however much of it there is, the weight is the same.
-/
def Ignores (φ : (C → Nat) → Nat) (c : C) : Prop :=
  ∀ m m' : C → Nat, (∀ d, d ≠ c → m d = m' d) → φ m = φ m'

/-- Take a family of conditions with a finite weight that wear does not raise, and a list `out` of
conditions outside it, which the weight does not look at. Suppose an act that takes nothing on the
list and gives something to the family always gives it less than it takes from it. If the family is
drawn on for ever, then again and again some act gives it something, no less than it takes from it,
and takes something from outside. -/
theorem drawsFromOutside {φ : (C → Nat) → Nat} (h : Adds φ) (wears : ∀ m, φ (W.wear m) ≤ φ m)
    {out : List C} (outside : ∀ c, c ∈ out → Ignores φ c)
    (loses : ∀ p, (∀ c, c ∈ out → W.take p c = 0) → 0 < φ (W.give p) →
      φ (W.give p) < φ (W.take p))
    {m : C → Nat} {does : Nat → List P} (e : W.doing.Endless m does)
    (again : Doing.Again (fun l => ∃ p, p ∈ l ∧ 0 < φ (W.take p)) does) :
    Doing.Again (fun l => ∃ p, p ∈ l ∧ W.Brings φ p ∧ ∃ c, Ignores φ c ∧ 0 < W.take p c)
      does := by
  intro i
  obtain ⟨t, ht, p, hp, b⟩ := W.drawsIn h wears e again i
  refine ⟨t, ht, p, hp, b, ?_⟩
  cases zeroOrPos (Dao.Core.Kernel.Arithmetic.total out (W.take p)) with
  | inr pos =>
      obtain ⟨c, hc, taken⟩ := totalPos _ pos
      exact ⟨c, outside c hc, taken⟩
  | inl none =>
      exact absurd (Nat.lt_of_lt_of_le (loses p (fun c hc => Nat.le_antisymm (by
        rw [← none]; exact leTotalOfMem hc) (Nat.zero_le _)) b.1) b.2) (Nat.lt_irrefl _)

/-- If every act loses by one weight that wear does not raise, nothing can be done again and again.
-/
theorem closedStops {φ : (C → Nat) → Nat} (h : Adds φ) (wears : ∀ m, φ (W.wear m) ≤ φ m)
    (loses : ∀ p, φ (W.give p) < φ (W.take p)) {m : C → Nat} {does : Nat → List P}
    (e : W.doing.Endless m does) : ¬ Doing.Again (fun l => ∃ p, p ∈ l) does := by
  intro again
  obtain ⟨_, _, p, _, b⟩ := W.drawsIn h wears e (fun i => by
    obtain ⟨t, ht, p, hp⟩ := again i
    exact ⟨t, ht, p, hp, Nat.lt_of_le_of_lt (Nat.zero_le _) (loses p)⟩) 0
  exact absurd (Nat.lt_of_lt_of_le (loses p) b.2) (Nat.lt_irrefl _)

/-! ## 4. Gone for good -/

/-- If every way of making any of certain conditions takes or needs one of them, and wear makes none
of them, then once all are gone they never return, however much there is of everything else. -/
theorem goneForGood {gone : C → Prop}
    (wears : ∀ m : C → Nat, (∀ c, gone c → m c = 0) → ∀ c, gone c → W.wear m c = 0)
    (own : ∀ p d, gone d → 0 < W.give p d → ∃ c, gone c ∧ (0 < W.take p c ∨ 0 < W.need p c))
    {m : C → Nat} {does : Nat → List P} (e : W.doing.Endless m does)
    (empty : ∀ c, gone c → m c = 0) : ∀ t c, gone c → W.doing.state m does t c = 0
  | 0, c, hc => empty c hc
  | t + 1, c, hc => by
      have ih := goneForGood wears own e empty t
      have w := wears (W.rest (does t) (W.doing.state m does t)) (fun d hd =>
        Nat.le_antisymm (by rw [← ih d hd]; exact subLe _ _) (Nat.zero_le _)) c hc
      show total W.give (does t) c + W.wear (W.rest (does t) (W.doing.state m does t)) c = 0
      rw [w]
      cases zeroOrPos (total W.give (does t) c) with
      | inl h => exact h
      | inr h =>
          obtain ⟨p, hp, pos⟩ := someGives W.give c h
          obtain ⟨d, hd, u⟩ := own p c hc pos
          have a := Nat.le_trans (leTotal W.take d hp) ((e t).1 d)
          have b := (e t).2 p hp d
          rw [ih d hd] at a b
          exact u.elim (fun k => absurd (Nat.lt_of_lt_of_le k a) (Nat.lt_irrefl 0))
            (fun k => absurd (Nat.lt_of_lt_of_le k b) (Nat.lt_irrefl 0))

end World

end Dao.Core.SelfKeeping.Upkeep
