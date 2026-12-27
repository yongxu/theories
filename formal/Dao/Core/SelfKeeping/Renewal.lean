import Dao.Core.Kernel.Link
import Dao.Core.SelfKeeping.Upkeep

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# When a whole whose parts wear out can keep making its parts

There are finitely many stocks and finitely many kinds of part. A part of a kind lasts a fixed
number of turns, its span, and in each turn it is there it may bring in some of each stock. An act
takes from the stocks, gives to them, and may form parts. It is free, which means only that it needs
no part beside it, or it is done beside a part that supports it and will still be there next turn.
Nothing says which parts and stocks are the whole and which its surroundings; `MutualMaking` draws
that line.

**Main theorem.** `goesOnIffRenews`: acts of a chosen sort can be done again and again for ever,
from some state, exactly when some group that renews itself has an act of that sort. A group of
acts, repeats allowed and counted, renews itself if each of its acts is free or has a supporter that
some act of the group forms and that outlasts a turn, and if of every stock the group yields at
least what it takes, counting what its parts bring in over their spans.

**Main theorem.** `keepsOnIff`: a part of a chosen sort can be there at every moment, for ever, from
some state, exactly when some group that renews itself forms a part of that sort that lasts at least
a turn. `stayingIsRemakingWithin`: and wherever such a part is there at every moment, such a part is
formed within every `N + 1` turns, whatever the first state, the kinds and the stocks.

**Main theorem.** `helpedInCircle`: with finitely many acts, whatever is done late enough goes back, from
an act to one that formed a supporter it had, to a free act or to an act met twice on the way. There are
no more steps than acts, each of at most `N + 1` turns. This is `Link.lateOrRound` read in this world.

**Main theorem.** `lastTurn`: if every act takes something and there is no such group, then for
every state there is a number of turns such that no course has such a part there from that state on,
turn after turn, for longer. It need not be the same part each time. How long such a part may stay
if it is first formed later, or formed again after a lapse, is not bounded by this number; but by
`goesOnIffRenews` such parts cannot be formed again and again for ever.

`wholeWithoutThePart` is a small whole that can go on for ever while one of its parts cannot be
kept.

**Assumes.** The kinds are given as a list in which each is to stand once; one written twice would
bring in twice. More never hurts, any number of acts may be done in one turn, any one of its
supporters is enough for an act, and one supporter serves any number of acts at no cost to itself.
What an act gives is whole at the next turn. A stock does not fade: what is not taken stays, and no
act takes a part, so what both spoils and is used up is outside this file. Parts of a kind are
counted by the turns they have left after this one, up to a bound `N` that may be as large as one
likes. A part with more than that left is dropped by the model at its next turn, so where a theorem
does not ask that a span be at most `N` and one more, longer spans are cut short, not allowed for.
`lastTurn` also asks for finitely many acts, and that it is settled which acts are free, which kinds
support which acts, and which kinds are of the chosen sort. What comes in from beyond has to be
written as an act that takes nothing or gives more than it takes, or as what a part brings in; that
this keeps up is assumed.

**Does not show.** That a history which can go on will. How the first parts, the spans or the acts
came about. What a given state can keep up: `goesOnIff` in `GoingOn` answers that by a finite
course, and no general test is given. That the acts ever have to change in order to go on. The two
conditions are known apart: that the books balance over a group, from Petri nets (Memmi and
Roucairol 1980; Murata 1989), and that each member has a helper within, from self-sustaining
chemistry (Hordijk, Steel and Dittrich 2018; Dittrich and Speroni di Fenizio 2007). This form of the
two together was not found in the works read, and no more is claimed. The ancestors, with one stock
and one act for each kind, are in
`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/conditional/renewal/`.
Not repeated here: explicit formulas for how long a whole that cannot go on may last
(`RenewalCharacterization`); that finitely many kinds are needed, and a cost for every kind if the
number of turns is to be read from the start (`RenewalPremises`); that a state from which the whole
cannot go on never gains this by its own turns, that adding to it never takes this away, and one
kind of start from which it can go on (`RenewalConfigurations`). There every act needs a supporter, so
what is there late always descends from a circle (`RenewalClosure`, `RenewalLink`); here an act may be
free, and `helpedInCircle` says so.
-/

namespace Dao.Core.SelfKeeping.Renewal

open Dao.Core.SelfKeeping.GoingOn
open Dao.Core.SelfKeeping.Upkeep hiding total
open Dao.Core.SelfKeeping.Upkeep.World
open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Link

universe u v w

variable {Kind : Type u} {Stock : Type v} {P : Type w}

/-! ## 1. Sums -/

theorem belowOf : ∀ {n i : Nat}, i ∈ upto n → i < n
  | _ + 1, _, .head _ => Nat.lt_succ_self _
  | _ + 1, _, .tail _ h => Nat.lt_succ_of_lt (belowOf h)

theorem firstOut (f : Nat → Nat) : ∀ n,
    total (upto (n + 1)) f = f 0 + total (upto n) (fun i => f (i + 1))
  | 0 => rfl
  | n + 1 => by
      show f (n + 1) + total (upto (n + 1)) f =
        f 0 + (f (n + 1) + total (upto n) (fun i => f (i + 1)))
      rw [firstOut f n, Nat.add_left_comm]

/-- A sum with one term that counts. -/
theorem onlyOne {f : Nat → Nat} {x : Nat} (h : ∀ y, y ≠ x → f y = 0) : ∀ {n : Nat}, x < n →
    total (upto n) f = f x
  | n + 1, hx => by
      show f n + total (upto n) f = f x
      cases Nat.lt_or_ge x n with
      | inl l =>
          rw [h n (fun e => Nat.lt_irrefl x (by rw [e] at l; exact l)), onlyOne h l, Nat.zero_add]
      | inr g =>
          have e : x = n := Nat.le_antisymm (Nat.le_of_lt_succ hx) g
          rw [totalEqZero (fun y hy => h y (fun e' => Nat.lt_irrefl n (by
            rw [e', e] at hy; exact belowOf hy))), e]; rfl

theorem totalIs {C : Type u} {Q : Type v} (f : Q → C → Nat) (c : C) : ∀ l : List Q,
    Upkeep.total f l c = total l (fun p => f p c)
  | [] => rfl
  | p :: l => congrArg (f p c + ·) (totalIs f c l)

theorem sumOver {C : Type u} {Q : Type v} (φ : (C → Nat) → Nat) (f : Q → C → Nat) {g : Q → Nat}
    (h : ∀ p, φ (f p) = g p) : ∀ l : List Q, sum φ f l = total l g
  | [] => rfl
  | p :: l => addCongr (h p) (sumOver φ f h l)

/-! ## 2. Parts that last a while, among stocks that are used and made -/

/-- Parts of each kind last so many turns and bring in some of each stock in every turn they are
there. An act takes from the stocks, gives to them, and may form parts. It is free, or it is done
beside a part that supports it. -/
structure Make (Kind : Type u) (Stock : Type v) (P : Type w) where
  span : Kind → Nat
  brings : Kind → Stock → Nat
  takes : P → Stock → Nat
  gives : P → Stock → Nat
  forms : P → Kind → Nat
  free : P → Prop
  supports : Kind → P → Prop

/-- What there is: so much of each stock, and parts of each kind with so many turns left after this
one. -/
inductive Item (Kind : Type u) (Stock : Type v)
  | stock (s : Stock)
  | part (k : Kind) (left : Nat)

/-- What parts with a turn or more left after this one bring in next turn. -/
def income (M : Make Kind Stock P) (N : Nat) (m : Item Kind Stock → Nat) (s : Stock) (k : Kind) :
    Nat :=
  total (upto N) (fun n => M.brings k s * m (.part k (n + 1)))

/-- One turn older: each part has one turn less, those on their last turn are gone, and those still
there bring in what they bring. -/
def older (M : Make Kind Stock P) (kinds : List Kind) (N : Nat) (m : Item Kind Stock → Nat) :
    Item Kind Stock → Nat
  | .stock s => m (.stock s) + total kinds (income M N m s)
  | .part k n => if n < N then m (.part k (n + 1)) else 0

theorem olderUp (M : Make Kind Stock P) (kinds : List Kind) (N : Nat)
    {m m' : Item Kind Stock → Nat} (h : Le m m') : Le (older M kinds N m) (older M kinds N m')
  | .stock s => Nat.add_le_add (h (.stock s)) (totalLe _ (fun k _ => totalLe _ (fun n _ =>
      Nat.mul_le_mul_left _ (h (.part k (n + 1))))))
  | .part k n => by
      show (if n < N then _ else 0) ≤ (if n < N then _ else 0)
      cases Nat.decLt n N with
      | isTrue l => rw [if_pos l, if_pos l]; exact h _
      | isFalse l => rw [if_neg l, if_neg l]; exact Nat.le_refl _

/-- What an act gives: its parts, new, and to each stock what it gives at once and what its parts
bring in on their first turn. -/
def fresh (M : Make Kind Stock P) (kinds : List Kind) (p : P) : Item Kind Stock → Nat
  | .stock s =>
      M.gives p s + total kinds (fun k => if M.span k = 0 then 0 else M.forms p k * M.brings k s)
  | .part k n => if n + 1 = M.span k then M.forms p k else 0

/-- The acts and the ageing, as a world of stocks. -/
def forming (M : Make Kind Stock P) (kinds : List Kind) (N : Nat) : World (Item Kind Stock) P where
  take
    | p, .stock s => M.takes p s
    | _, .part _ _ => 0
  need _ _ := 0
  give := fresh M kinds
  wear := older M kinds N
  wearUp := olderUp M kinds N

/-- Each act is free, or has a supporter that will still be there next turn. -/
def Beside (M : Make Kind Stock P) (l : List P) (m : Item Kind Stock → Nat) : Prop :=
  ∀ p, p ∈ l → M.free p ∨ ∃ j n, M.supports j p ∧ 0 < m (.part j (n + 1))

/-- The turns of such a whole. -/
def turns (M : Make Kind Stock P) (kinds : List Kind) (N : Nat) :
    Doing (Item Kind Stock → Nat) (List P) :=
  (forming M kinds N).doing.only (Beside M) (fun h k p hp => (k p hp).imp id
    (fun ⟨j, n, e, there⟩ => ⟨j, n, e, Nat.lt_of_lt_of_le there (h _)⟩))

/-- Some part of the chosen sort is there. -/
def Here (sort : Kind → Prop) (m : Item Kind Stock → Nat) : Prop :=
  ∃ k n, sort k ∧ 0 < m (.part k n)

/-- The same, going on only while a part of the chosen sort is there. -/
def kept (M : Make Kind Stock P) (kinds : List Kind) (N : Nat) (sort : Kind → Prop) :
    Doing (Item Kind Stock → Nat) (List P) :=
  (turns M kinds N).only (fun _ m => Here sort m)
    (fun h ⟨k, n, e, there⟩ => ⟨k, n, e, Nat.lt_of_lt_of_le there (h _)⟩)

/-- No part has more than `N` turns left after this one. -/
def Bounded (N : Nat) (m : Item Kind Stock → Nat) : Prop := ∀ k n, N < n → m (.part k n) = 0

/-- What an act gives to a stock in all, over the spans of the parts it forms. -/
def yields (M : Make Kind Stock P) (kinds : List Kind) (s : Stock) (p : P) : Nat :=
  M.gives p s + total kinds (fun k => M.forms p k * (M.brings k s * M.span k))

/-- A group of acts, repeats allowed, renews itself: each is free or has a supporter that some act
of the group forms and that outlasts a turn; and of every stock the group yields at least what it
takes. -/
def Renews (M : Make Kind Stock P) (kinds : List Kind) (group : List P) : Prop :=
  (∀ p, p ∈ group → M.free p ∨
    ∃ q j, q ∈ group ∧ 0 < M.forms q j ∧ M.supports j p ∧ 2 ≤ M.span j) ∧
  ∀ s, total group (fun p => M.takes p s) ≤ total group (yields M kinds s)

/-! ## 3. Weighing parts by the turns they have left -/

/-- Parts of kind `k`, each weighed by `w` of the turns it has left after this one. -/
def tally (N : Nat) (w : Nat → Nat) (k : Kind) (m : Item Kind Stock → Nat) : Nat :=
  total (upto (N + 1)) (fun n => w n * m (.part k n))

theorem tallyAdds (N : Nat) (w : Nat → Nat) (k : Kind) :
    Adds (tally (Stock := Stock) N w k) := fun a b d h =>
  (totalCongr (fun n => by rw [h, Nat.mul_add]) _).trans (totalAdd _ _ _)

variable (M : Make Kind Stock P) (kinds : List Kind) (N : Nat)

theorem tallyOlder (w : Nat → Nat) (k : Kind) (m : Item Kind Stock → Nat) :
    tally N w k (older M kinds N m) = total (upto N) (fun n => w n * m (.part k (n + 1))) := by
  show w N * (if N < N then m (.part k (N + 1)) else 0) +
    total (upto N) (fun n => w n * (if n < N then m (.part k (n + 1)) else 0)) = _
  rw [if_neg (Nat.lt_irrefl N), Nat.mul_zero, Nat.zero_add]
  exact totalCongrOn (fun n hn => by rw [if_pos (belowOf hn)])

theorem tallyFirst (w : Nat → Nat) (k : Kind) (m : Item Kind Stock → Nat) :
    tally N w k m =
      w 0 * m (.part k 0) + total (upto N) (fun n => w (n + 1) * m (.part k (n + 1))) :=
  firstOut (fun n => w n * m (.part k n)) N

/-- If parts with more turns left weigh more, ageing adds no weight. -/
theorem tallyWears {w : Nat → Nat} (k : Kind) (rising : ∀ n, w n < w (n + 1))
    (m : Item Kind Stock → Nat) : tally N w k (older M kinds N m) ≤ tally N w k m := by
  rw [tallyOlder, tallyFirst]
  exact Nat.le_trans (totalLe _ (fun n _ => Nat.mul_le_mul_right _ (Nat.le_of_lt (rising n))))
    (Nat.le_add_left _ _)

/-- And it loses weight wherever there is any. -/
theorem tallyFalls {w : Nat → Nat} (k : Kind) (rising : ∀ n, w n < w (n + 1))
    {m : Item Kind Stock → Nat} {n : Nat} (short : n ≤ N) (weighs : 0 < w n)
    (there : 0 < m (.part k n)) : tally N w k (older M kinds N m) < tally N w k m := by
  have most : ∀ i, i ∈ upto N → w i * m (.part k (i + 1)) ≤ w (i + 1) * m (.part k (i + 1)) :=
    fun i _ => Nat.mul_le_mul_right _ (Nat.le_of_lt (rising i))
  rw [tallyOlder, tallyFirst]
  cases n with
  | zero =>
      refine Nat.lt_of_le_of_lt (totalLe _ most) ?_
      exact Nat.lt_add_of_pos_left (Nat.mul_pos weighs there)
  | succ n =>
      exact Nat.lt_of_lt_of_le (totalLtOfMem (memUpto short)
        (Nat.mul_lt_mul_of_pos_right (rising n) there) most) (Nat.le_add_left _ _)

/-- What the parts there will still bring in to stock `s` after this turn. -/
def ahead (s : Stock) (m : Item Kind Stock → Nat) : Nat :=
  total kinds (fun k => tally N (fun n => M.brings k s * n) k m)

/-- What there is of stock `s`, with what is still ahead. -/
def worth (s : Stock) (m : Item Kind Stock → Nat) : Nat := m (.stock s) + ahead M kinds N s m

theorem worthAdds (s : Stock) : Adds (worth M kinds N s) := fun a b d h => by
  show a (.stock s) + total kinds _ = b (.stock s) + total kinds _ + (d (.stock s) + total kinds _)
  rw [Nat.add_add_add_comm, ← totalAdd, h (.stock s)]
  exact congrArg _ (totalCongr (fun k => tallyAdds N _ k a b d h) kinds)

/-- Ageing turns what is ahead into what there is, and loses nothing. -/
theorem worthOlder (s : Stock) (m : Item Kind Stock → Nat) :
    worth M kinds N s (older M kinds N m) = worth M kinds N s m := by
  show m (.stock s) + total kinds (income M N m s) +
    total kinds (fun k => tally N (fun n => M.brings k s * n) k (older M kinds N m)) = _
  rw [Nat.add_assoc, ← totalAdd]
  refine congrArg (m (.stock s) + ·) (totalCongr (fun k => ?_) kinds)
  show income M N m s k + tally N (fun n => M.brings k s * n) k (older M kinds N m) =
    tally N (fun n => M.brings k s * n) k m
  rw [tallyOlder, tallyFirst, Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
  show total (upto N) _ + total (upto N) _ = _
  rw [← totalAdd]
  exact totalCongr (fun n => by
    show M.brings k s * m (.part k (n + 1)) + M.brings k s * n * m (.part k (n + 1)) =
      M.brings k s * (n + 1) * m (.part k (n + 1))
    rw [Nat.mul_succ, Nat.add_comm (M.brings k s * n), addMulSplit]) _

variable {M kinds N}

theorem bothPos {a b : Nat} (h : 0 < a * b) : 0 < a ∧ 0 < b :=
  ⟨(zeroOrPos a).elim (fun z => by rw [z, Nat.zero_mul] at h; exact absurd h (Nat.lt_irrefl 0)) id,
    (zeroOrPos b).elim (fun z => by rw [z, Nat.mul_zero] at h; exact absurd h (Nat.lt_irrefl 0)) id⟩

theorem tallyFresh {w : Nat → Nat} {j : Kind} {p : P} (h : 0 < tally N w j (fresh M kinds p)) :
    0 < M.forms p j ∧ ∃ n, n + 1 = M.span j ∧ 0 < w n := by
  obtain ⟨n, _, q⟩ := totalPos _ h
  have q' : 0 < w n * (if n + 1 = M.span j then M.forms p j else 0) := q
  cases Nat.decEq (n + 1) (M.span j) with
  | isTrue e =>
      rw [if_pos e] at q'
      exact ⟨(bothPos q').2, n, e, (bothPos q').1⟩
  | isFalse e => rw [if_neg e] at q'; exact absurd q' (Nat.lt_irrefl 0)

theorem worthFresh (fits : ∀ k, M.span k ≤ N + 1) (s : Stock) (p : P) :
    worth M kinds N s (fresh M kinds p) = yields M kinds s p := by
  show M.gives p s + total kinds _ + total kinds _ = M.gives p s + total kinds _
  rw [Nat.add_assoc, ← totalAdd]
  refine congrArg _ (totalCongr (fun k => ?_) kinds)
  show (if M.span k = 0 then 0 else M.forms p k * M.brings k s) + total (upto (N + 1))
    (fun n => M.brings k s * n * (if n + 1 = M.span k then M.forms p k else 0)) = _
  cases hs : M.span k with
  | zero =>
      rw [totalEqZero (fun n _ => by rw [if_neg (fun e => Nat.noConfusion e)]; rfl)]; rfl
  | succ t =>
      have short := fits k
      rw [hs] at short
      rw [onlyOne (x := t) (fun n hn => by
        rw [if_neg (fun e => hn (Nat.succ.inj e))]; rfl) short, if_pos rfl,
        if_neg (fun e => Nat.noConfusion e), Nat.mul_succ, Nat.mul_add, Nat.add_comm,
        Nat.mul_comm (M.forms p k) (M.brings k s * t)]

theorem worthTaken (s : Stock) (p : P) :
    worth M kinds N s ((forming M kinds N).take p) = M.takes p s := by
  have none : ∀ j, tally N (fun n => M.brings j s * n) j ((forming M kinds N).take p) = 0 :=
    fun j => totalEqZero (fun n _ => rfl)
  show M.takes p s + total kinds (fun j => tally N _ j ((forming M kinds N).take p)) = _
  rw [totalEqZero (fun j _ => none j)]; rfl

theorem sumTaken (s : Stock) (l : List P) :
    sum (worth M kinds N s) (forming M kinds N).take l = total l (fun p => M.takes p s) :=
  sumOver _ _ (worthTaken s) l

theorem sumGiven (fits : ∀ k, M.span k ≤ N + 1) (s : Stock) (l : List P) :
    sum (worth M kinds N s) (forming M kinds N).give l = total l (yields M kinds s) :=
  sumOver _ _ (worthFresh fits s) l

theorem partsUntaken (l : List P) (k : Kind) (n : Nat) :
    Upkeep.total (forming M kinds N).take l (.part k n) = 0 :=
  (totalIs _ _ _).trans (totalZero l)

theorem partsRest (l : List P) (m : Item Kind Stock → Nat) (k : Kind) (n : Nat) :
    (forming M kinds N).rest l m (.part k n) = m (.part k n) := by
  show m (.part k n) - Upkeep.total (forming M kinds N).take l (.part k n) = _
  rw [partsUntaken]; rfl

theorem staysBounded (fits : ∀ k, M.span k ≤ N + 1) (l : List P) (m : Item Kind Stock → Nat) :
    Bounded N ((forming M kinds N).doing.after l m) := fun k n hn => by
  show Upkeep.total (fresh M kinds) l (.part k n) + (if n < N then _ else 0) = 0
  rw [if_neg (fun h => Nat.lt_irrefl _ (Nat.lt_trans h hn)), totalIs]
  exact totalEqZero (fun p _ => if_neg (fun e => Nat.lt_irrefl _
    (Nat.lt_of_lt_of_le (Nat.succ_lt_succ hn) (Nat.le_trans (Nat.le_of_eq e) (fits k)))))

/-- Within the bound, some later state has at least as much of everything. -/
theorem boundedRises {stocks : List Stock} (hs : ∀ s, s ∈ stocks) (hk : ∀ k, k ∈ kinds) :
    AlmostFull (fun x y : Item Kind Stock → Nat => Bounded N x → Bounded N y → Le x y) := by
  have ages : ∀ l : List Nat, AlmostFull (fun x y : Item Kind Stock → Nat =>
      ∀ n, n ∈ l → ∀ k, k ∈ kinds → x (.part k n) ≤ y (.part k n)) := by
    intro l
    induction l with
    | nil => exact .now (fun _ _ _ h => nomatch h)
    | cons n l ih =>
        refine ((amountsRise (fun (m : Item Kind Stock → Nat) k => m (.part k n)) kinds).both
          ih).weaken (fun _ _ h i hi => ?_)
        cases hi with
        | head => exact h.1
        | tail _ hi => exact h.2 i hi
  refine ((amountsRise (fun (m : Item Kind Stock → Nat) s => m (.stock s)) stocks).both
    (ages (upto (N + 1)))).weaken (fun x y h bx _ c => ?_)
  cases c with
  | stock s => exact h.1 s (hs s)
  | part k n =>
      cases Nat.lt_or_ge N n with
      | inl far => rw [bx k n far]; exact Nat.zero_le _
      | inr near => exact h.2 n (memUpto (Nat.lt_succ_of_le near)) k (hk k)

/-! ## 4. A round is a group that renews itself -/

theorem turnsGoes : ∀ {ls : List (List P)} {m : Item Kind Stock → Nat},
    (turns M kinds N).Goes ls m → (forming M kinds N).doing.Goes ls m
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨h.1.2, turnsGoes h.2⟩

theorem turnsRun : ∀ (ls : List (List P)) (m : Item Kind Stock → Nat),
    (turns M kinds N).run ls m = (forming M kinds N).doing.run ls m
  | [], _ => rfl
  | l :: ls, m => turnsRun ls ((forming M kinds N).doing.after l m)

/-- Each list of acts of a course is done at some state within the bound, and what holds there holds
at some moment. -/
theorem doneAt (fits : ∀ k, M.span k ≤ N + 1) {l : List P} : ∀ {ls : List (List P)}
    {m : Item Kind Stock → Nat}, Bounded N m → l ∈ ls → (turns M kinds N).Goes ls m →
    ∃ s, Bounded N s ∧ (turns M kinds N).can l s ∧
      ∀ K : List P → (Item Kind Stock → Nat) → Prop, K l s → (forming M kinds N).During K ls m
  | _ :: _, m, b, .head _, g => ⟨m, b, g.1, fun _ k => Or.inl k⟩
  | l' :: _, m, _, .tail _ h, g => by
      obtain ⟨s, b, can, here⟩ := doneAt fits (staysBounded fits l' m) h g.2
      exact ⟨s, b, can, fun K k => Or.inr (here K k)⟩

/-- A part that is there at some moment of a round has another of its kind formed in the round. -/
theorem formedAgain {ls : List (List P)} {m s : Item Kind Stock → Nat} {l : List P}
    (g : (forming M kinds N).doing.Goes ls m) (back : Le m ((forming M kinds N).doing.run ls m))
    (bound : Bounded N s)
    (here : ∀ K : List P → (Item Kind Stock → Nat) → Prop, K l s →
      (forming M kinds N).During K ls m)
    {w : Nat → Nat} (rising : ∀ n, w n < w (n + 1)) {j : Kind} {n : Nat} (weighs : 0 < w n)
    (there : 0 < s (.part j n)) :
    ∃ q, q ∈ acts ls ∧ 0 < M.forms q j ∧ ∃ n, n + 1 = M.span j ∧ 0 < w n := by
  have short : n ≤ N := (Nat.lt_or_ge N n).elim
    (fun far => absurd there (by rw [bound j n far]; exact Nat.lt_irrefl 0)) id
  obtain ⟨q, hq, p⟩ := (forming M kinds N).paidBack (tallyAdds N w j)
    (tallyWears M kinds N j rising) g back (Or.inr (here _
      (tallyFalls M kinds N j rising short weighs (by rw [partsRest]; exact there))))
  exact ⟨q, hq, tallyFresh p⟩

/-- The acts of a round, taken together, renew themselves. -/
theorem roundRenews (fits : ∀ k, M.span k ≤ N + 1) {a : List P} {ls : List (List P)}
    {m : Item Kind Stock → Nat} (b : Bounded N m) (r : (turns M kinds N).Round a ls m) :
    Renews M kinds (acts (a :: ls)) := by
  have g := turnsGoes r.1
  have back := r.2
  rw [turnsRun] at back
  refine ⟨fun p hp => ?_, fun s => ?_⟩
  · obtain ⟨l, hl, hpl⟩ := ofActs hp
    obtain ⟨s, bs, can, here⟩ := doneAt fits b hl r.1
    refine (can.1 p hpl).imp id (fun ⟨j, n, sup, there⟩ => ?_)
    obtain ⟨q, hq, f, n', hn, pos⟩ := formedAgain g back bs here (w := fun n => n)
      (fun n => Nat.lt_succ_self n) (Nat.succ_pos n) there
    exact ⟨q, j, hq, f, sup, by rw [← hn]; exact Nat.succ_le_succ pos⟩
  · have book := ((forming M kinds N).books (worthAdds M kinds N s)
      (fun m => Nat.le_of_eq (worthOlder M kinds N s m)) _ g).1
    rw [sumTaken, sumGiven fits] at book
    exact leOfAddLeAddLeft
      (Nat.le_trans (Nat.add_le_add_right ((worthAdds M kinds N s).up back) _) book)

/-! ## 5. A group that renews itself goes round -/

/-- What an act takes, and its parts at every age. -/
def standing (M : Make Kind Stock P) (p : P) : Item Kind Stock → Nat
  | .stock s => M.takes p s
  | .part k n => if n < M.span k then M.forms p k else 0

/-- To have a turn left after this one is to be new or to have had one more. -/
theorem agesOn (x : Nat) {n t : Nat} (fits : t ≤ N + 1) : (if n < t then x else 0) =
    (if n + 1 = t then x else 0) + (if n < N then (if n + 1 < t then x else 0) else 0) := by
  have none : (if n < N then 0 else 0) = 0 := by
    cases Nat.decLt n N with
    | isTrue l => rw [if_pos l]
    | isFalse l => rw [if_neg l]
  cases Nat.decLt n t with
  | isFalse h =>
      rw [if_neg h, if_neg (fun k => h (Nat.le_of_eq k)), if_neg (c := n + 1 < t)
        (fun k => h (Nat.lt_of_succ_lt k)), none]
  | isTrue h =>
      rw [if_pos h]
      cases Nat.lt_or_ge (n + 1) t with
      | inl l =>
          rw [if_neg (fun k => Nat.lt_irrefl t (Nat.lt_of_le_of_lt (Nat.le_of_eq k.symm) l)),
            if_pos (Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_le l fits)), if_pos l, Nat.zero_add]
      | inr g =>
          rw [if_pos (Nat.le_antisymm h g), if_neg (c := n + 1 < t)
            (fun k => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le k g)), none]; rfl

/-- Of each part the group forms, there is one with `n` turns left if it lasts longer than that. -/
theorem standingThere {group : List P} {q : P} {j : Kind} {n : Nat} (hq : q ∈ group)
    (f : 0 < M.forms q j) (long : n < M.span j) :
    0 < Upkeep.total (standing M) group (.part j n) := by
  refine Nat.lt_of_lt_of_le ?_ (leTotal (standing M) (.part j n) hq)
  show 0 < if n < M.span j then M.forms q j else 0
  rw [if_pos long]; exact f

/-- With what the group takes in stock and its parts at every age, doing the whole group each turn
is a round of one turn. -/
theorem renewsRound (fits : ∀ k, M.span k ≤ N + 1) {group : List P}
    (renews : Renews M kinds group) :
    (turns M kinds N).Round group [] (Upkeep.total (standing M) group) := by
  let m := Upkeep.total (standing M) group
  have mine : ∀ s, m (.stock s) = total group (fun p => M.takes p s) := fun s => totalIs _ _ _
  have can : (forming M kinds N).doing.can group m := by
    refine ⟨fun c => ?_, fun _ _ _ => Nat.zero_le _⟩
    show Upkeep.total (forming M kinds N).take group c ≤ Upkeep.total (standing M) group c
    cases c with
    | stock s => rw [totalIs, totalIs]; exact Nat.le_refl _
    | part j n => rw [partsUntaken]; exact Nat.zero_le _
  have parts : ∀ j n, (forming M kinds N).doing.after group m (.part j n) = m (.part j n) := by
    intro j n
    show Upkeep.total (fresh M kinds) group (.part j n) +
      (if n < N then (forming M kinds N).rest group m (.part j (n + 1)) else 0) =
        Upkeep.total (standing M) group _
    rw [partsRest]
    show _ + (if n < N then Upkeep.total (standing M) group (.part j (n + 1)) else 0) = _
    rw [totalIs, totalIs, totalIs]
    have one : ∀ p, standing M p (.part j n) = fresh M kinds p (.part j n) +
        (if n < N then standing M p (.part j (n + 1)) else 0) := fun p => agesOn _ (fits j)
    rw [totalCongr one group, totalAdd]
    refine congrArg _ ?_
    cases Nat.decLt n N with
    | isTrue l => rw [if_pos l]; exact totalCongr (fun p => by rw [if_pos l]) _
    | isFalse l => rw [if_neg l]; exact (totalEqZero (fun p _ => by rw [if_neg l])).symm
  have stock : ∀ s, (forming M kinds N).doing.after group m (.stock s) =
      total group (yields M kinds s) := by
    intro s
    have book := (forming M kinds N).bookOne (worthAdds M kinds N s) can
    rw [sumTaken, sumGiven fits] at book
    have e := addRightCancel (worth M kinds N s ((forming M kinds N).rest group m))
      (book.trans (congrArg _ (worthOlder M kinds N s ((forming M kinds N).rest group m))))
    have same : ahead M kinds N s ((forming M kinds N).doing.after group m) =
        ahead M kinds N s m :=
      totalCongr (fun k => totalCongr (p := fun n => M.brings k s * n *
        (forming M kinds N).doing.after group m (.part k n))
          (fun n => congrArg _ (parts k n)) (upto (N + 1))) kinds
    have e' : (forming M kinds N).doing.after group m (.stock s) +
        ahead M kinds N s ((forming M kinds N).doing.after group m) +
          total group (fun p => M.takes p s) =
        m (.stock s) + ahead M kinds N s m + total group (yields M kinds s) := e
    rw [same, mine] at e'
    generalize ahead M kinds N s m = T at e'
    generalize total group (fun p => M.takes p s) = t at e'
    rw [Nat.add_right_comm, Nat.add_right_comm t, Nat.add_comm t] at e'
    exact addRightCancel _ (addRightCancel _ e')
  have beside : Beside M group m := fun p hp => (renews.1 p hp).imp id
    (fun ⟨_, j, hq, f, sup, two⟩ => ⟨j, 0, sup, standingThere hq f two⟩)
  have back : Le m ((forming M kinds N).doing.after group m) := by
    intro c
    cases c with
    | stock s => rw [stock, mine]; exact renews.2 s
    | part j n => rw [parts]; exact Nat.le_refl _
  exact ⟨⟨⟨beside, can⟩, trivial⟩, back⟩

theorem standingBounded (fits : ∀ k, M.span k ≤ N + 1) (group : List P) :
    Bounded N (Upkeep.total (standing M) group) := fun j n far => by
  rw [totalIs]
  exact totalEqZero (fun p _ => if_neg (fun h => Nat.lt_irrefl _
    (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h (fits j)) far)))

/-- A group that renews itself, done whole each turn, goes on for ever from what it takes and its
parts at every age. -/
theorem renewsEndless (fits : ∀ k, M.span k ≤ N + 1) {group : List P}
    (renews : Renews M kinds group) :
    (turns M kinds N).Endless (Upkeep.total (standing M) group) (Doing.over [] group []) :=
  (turns M kinds N).overEndless (first := []) trivial (renewsRound fits renews)

theorem queueNone {A : Type u} : ∀ t, Doing.queue ([] : List A) [] t = []
  | 0 => rfl
  | t + 1 => Doing.queueOpens (queueNone t)

theorem overOne {A : Type u} (a : A) (t : Nat) : Doing.over [] a [] t = a := by
  show Doing.next a (Doing.queue [] [] t) = a
  rw [queueNone t]; rfl

/-- Its state never falls below the one it began with. -/
theorem renewsHolds (fits : ∀ k, M.span k ≤ N + 1) {group : List P}
    (renews : Renews M kinds group) (t : Nat) : Le (Upkeep.total (standing M) group)
      ((turns M kinds N).state (Upkeep.total (standing M) group) (Doing.over [] group []) t) := by
  have h := ((turns M kinds N).overKeeps (first := []) trivial (renewsRound fits renews) t).2
  rw [queueNone t] at h
  exact h

/-! ## 6. What can go on -/

/-- Acts of a chosen sort can be done again and again for ever, from some state, exactly when some
group that renews itself has an act of that sort. -/
theorem goesOnIffRenews {stocks : List Stock} (hs : ∀ s, s ∈ stocks) (hk : ∀ k, k ∈ kinds)
    (fits : ∀ k, M.span k ≤ N + 1) (sort : P → Prop) :
    (∃ m does, Bounded N m ∧ (turns M kinds N).Endless m does ∧
      Doing.Again (fun l => ∃ p, p ∈ l ∧ sort p) does) ↔
      ∃ group, Renews M kinds group ∧ ∃ p, p ∈ group ∧ sort p := by
  constructor
  · intro ⟨m, does, b, e, again⟩
    have ins := (turns M kinds N).staysInside b (fun l s _ _ => staysBounded fits l s) e
    obtain ⟨i, k, _, r, d⟩ := (turns M kinds N).lateRound e ins (boundedRises hs hk)
      [fun l => ∃ p, p ∈ l ∧ sort p] (fun t ht => by
        cases ht with
        | head => exact again
        | tail _ h => exact nomatch h) 0
    obtain ⟨l, hl, p, hp, sp⟩ := d _ (.head _)
    exact ⟨_, roundRenews fits (ins i) r, p, memActs hp hl, sp⟩
  · intro ⟨group, renews, p, hp, sp⟩
    refine ⟨_, _, standingBounded fits group, renewsEndless fits renews, fun i => ?_⟩
    exact ⟨i, Nat.le_refl _, p, by rw [overOne]; exact hp, sp⟩

/-- A part of a chosen sort can be there at every moment, for ever, from some state. -/
def KeepsOn (M : Make Kind Stock P) (kinds : List Kind) (N : Nat) (sort : Kind → Prop) : Prop :=
  ∃ m does, Bounded N m ∧ (kept M kinds N sort).Endless m does

/-- The act forms a part of the chosen sort that lasts at least a turn. -/
def Forms (M : Make Kind Stock P) (sort : Kind → Prop) (p : P) : Prop :=
  ∃ k, sort k ∧ 0 < M.forms p k ∧ 0 < M.span k

theorem keptTurns {sort : Kind → Prop} {m : Item Kind Stock → Nat} {does : Nat → List P}
    (e : (kept M kinds N sort).Endless m does) : (turns M kinds N).Endless m does :=
  fun t => Doing.sameState (D := turns M kinds N) (D' := kept M kinds N sort) rfl m does t ▸ (e t).2

/-- **When a part there now was formed.** A part of a kind with `n` turns left has been there for as many
turns as it has lost, and an act formed it in the turn before that; or it has been there from the start. Nothing is asked of the acts, nor
whether they could be done. A part with more than `N` turns left is dropped at the next turn, so one that
is to last its whole span needs `N + 1` to be at least that span. -/
theorem formedWhen {m : Item Kind Stock → Nat} {does : Nat → List P} {k : Kind} : ∀ {t n : Nat},
    0 < (forming M kinds N).doing.state m does t (.part k n) →
      (∃ t' j, t = t' + 1 + j ∧ n + j + 1 = M.span k ∧ (j = 0 ∨ n + j ≤ N) ∧
        ∃ p, p ∈ does t' ∧ 0 < M.forms p k) ∨
      (0 < m (.part k (n + t)) ∧ (t = 0 ∨ n + t ≤ N))
  | 0, _, there => .inr ⟨there, .inl rfl⟩
  | t + 1, n, there => by
    have there : 0 < Dao.Core.SelfKeeping.Upkeep.total (fresh M kinds) (does t) (.part k n) +
        (if n < N then (forming M kinds N).rest (does t) ((forming M kinds N).doing.state m does t)
          (.part k (n + 1)) else 0) := there
    cases zeroOrPos (Dao.Core.SelfKeeping.Upkeep.total (fresh M kinds) (does t) (.part k n)) with
    | inr made =>
      obtain ⟨p, hp, f⟩ := someGives (fresh M kinds) (.part k n) made
      have f : 0 < (if n + 1 = M.span k then M.forms p k else 0) := f
      cases Nat.decEq (n + 1) (M.span k) with
      | isTrue h => rw [if_pos h] at f; exact .inl ⟨t, 0, rfl, h, .inl rfl, p, hp, f⟩
      | isFalse h => rw [if_neg h] at f; exact absurd f (Nat.lt_irrefl 0)
    | inl none =>
      rw [none, Nat.zero_add] at there
      cases Nat.decLt n N with
      | isFalse h => rw [if_neg h] at there; exact absurd there (Nat.lt_irrefl 0)
      | isTrue h =>
        rw [if_pos h, partsRest] at there
        have shift : ∀ j, n + 1 + j = n + (j + 1) := fun j => Nat.succ_add n j
        cases formedWhen there with
        | inl made =>
          obtain ⟨t', j, e, old, short, act⟩ := made
          refine .inl ⟨t', j + 1, congrArg Nat.succ e, by rw [← shift]; exact old, .inr ?_, act⟩
          cases short with
          | inl z => rw [z]; exact h
          | inr le => rw [← shift]; exact le
        | inr first =>
          obtain ⟨there, short⟩ := first
          rw [shift] at there
          refine .inr ⟨there, .inr ?_⟩
          cases short with
          | inl z => rw [z]; exact h
          | inr le => rw [← shift]; exact le

/-- What is there after more than `N` turns was formed on the way: `t'` is the turn, and the part has lost
as many turns as have passed since. -/
theorem formedLately {m : Item Kind Stock → Nat} {does : Nat → List P} {k : Kind} {t n : Nat}
    (late : N < t) (there : 0 < (forming M kinds N).doing.state m does t (.part k n)) :
    ∃ t', t' < t ∧ n + t = t' + M.span k ∧ (t = t' + 1 ∨ M.span k ≤ N + 1) ∧
      ∃ p, p ∈ does t' ∧ 0 < M.forms p k := by
  cases formedWhen there with
  | inl made =>
    obtain ⟨t', j, e, old, short, act⟩ := made
    refine ⟨t', ?_, ?_, short.imp (fun z => by rw [e, z]) fun le => ?_, act⟩
    · rw [e]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
    · rw [e, ← old, Nat.add_right_comm t' 1 j, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc,
        Nat.add_comm n t', Nat.add_assoc t' n j]
    · rw [← old]; exact Nat.succ_le_succ le
  | inr first =>
    exact absurd late (Nat.not_lt_of_le (first.2.elim (fun z => by rw [z]; exact Nat.zero_le _)
      (Nat.le_trans (Nat.le_add_left _ _))))

/-- And it was formed no more than `N + 1` turns ago. -/
theorem withinReach {t t' s : Nat} (le : t ≤ t' + s) (short : t = t' + 1 ∨ s ≤ N + 1) :
    t ≤ t' + (N + 1) :=
  short.elim (fun e => by rw [e]; exact Nat.add_le_add_left (Nat.le_add_left 1 N) t')
    fun h => Nat.le_trans le (Nat.add_le_add_left h t')

/-- **To stay is to be made again, and soon.** If a part of a chosen sort is there at every moment, such
a part is formed within every `N + 1` turns. -/
theorem stayingIsRemakingWithin {sort : Kind → Prop} {m : Item Kind Stock → Nat} {does : Nat → List P}
    (e : (kept M kinds N sort).Endless m does) (t : Nat) :
    ∃ t', t ≤ t' ∧ t' < t + (N + 1) ∧ ∃ p, p ∈ does t' ∧ Forms M sort p := by
  obtain ⟨k, n, sk, there⟩ := (e (t + (N + 1))).1
  rw [Doing.sameState (D := (forming M kinds N).doing) (D' := kept M kinds N sort) rfl] at there
  obtain ⟨t', lt, e, short, p, hp, f⟩ := formedLately (Nat.lt_of_lt_of_le (Nat.lt_succ_self N)
    (Nat.le_add_left _ t)) there
  have le : t + (N + 1) ≤ t' + M.span k := e ▸ Nat.le_add_left _ n
  refine ⟨t', leOfAddLeAddRight _ (withinReach le short), lt, p, hp, k, sk, f, ?_⟩
  cases zeroOrPos (M.span k) with
  | inr h => exact h
  | inl z => rw [z] at le; exact absurd (Nat.lt_of_lt_of_le lt le) (Nat.lt_irrefl _)

/-- So such parts are formed again and again. -/
theorem stayingIsRemaking {sort : Kind → Prop} {m : Item Kind Stock → Nat} {does : Nat → List P}
    (e : (kept M kinds N sort).Endless m does) :
    Doing.Again (fun l => ∃ p, p ∈ l ∧ Forms M sort p) does :=
  fun late => have ⟨t, le, _, h⟩ := stayingIsRemakingWithin e late; ⟨t, le, h⟩

/-- The act `c.2`, done at turn `c.1`, formed a part that supports the act `e.2`, is there at turn `e.1`,
and has at least one turn of its span left after that. The last clause says that the model has not dropped
it by turn `e.1`; if its span is more than `N + 1`, the model drops it at the next. -/
def Helped (M : Make Kind Stock P) (N : Nat) (e c : Nat × P) : Prop :=
  c.1 < e.1 ∧ ∃ j, M.supports j e.2 ∧ 0 < M.forms c.2 j ∧ e.1 < c.1 + M.span j ∧
    (e.1 = c.1 + 1 ∨ M.span j ≤ N + 1)

/-- **What is done late goes back to a free act, or to an act that comes round to itself.** Let there be
finitely many acts, and go back from an act to one that formed a supporter it had. Then any act done after
enough turns goes back so to an act that needs no supporter, or to one that is met twice on the way, at
two turns. There are no more steps than acts and none is longer than `N + 1` turns (`withinReach`), so
all of this happened lately. Nothing is asked of the stocks. -/
theorem helpedInCircle {all : List P} (cover : ∀ p, p ∈ all) {m : Item Kind Stock → Nat}
    {does : Nat → List P} (beside : ∀ t, Beside M (does t) ((forming M kinds N).doing.state m does t))
    {t : Nat} {p : P} (hp : p ∈ does t) (late : all.length * (N + 1) ≤ t) :
    (∃ i s, i < all.length ∧ Way (Helped M N) (fun e => e.2 ∈ does e.1) i (t, p) s ∧ M.free s.2) ∨
      ∃ i q t₁ t₂ r, i + (q + 1) ≤ all.length ∧
        Way (Helped M N) (fun e => e.2 ∈ does e.1) i (t, p) (t₁, r) ∧
        Way (Helped M N) (fun e => e.2 ∈ does e.1) (q + 1) (t₁, r) (t₂, r) := by
  have next : Accounted (Helped M N) (fun e : Nat × P => e.2 ∈ does e.1)
      (fun e => M.free e.2 ∨ e.1 ≤ N) := fun ⟨t, p⟩ hp =>
    match beside t p hp with
    | .inl free => .inl (.inl free)
    | .inr ⟨j, n, helps, there⟩ => match Nat.lt_or_ge N t with
      | .inr early => .inl (.inr early)
      | .inl late => have ⟨t', lt, e, short, q, hq, f⟩ := formedLately late there
        .inr ⟨(t', q), ⟨lt, j, helps, f, e ▸ Nat.lt_add_of_pos_left (Nat.succ_pos n), short⟩, hq⟩
  have back : ∀ {i e s}, Way (Helped M N) (fun e : Nat × P => e.2 ∈ does e.1) i e s →
      e.1 ≤ s.1 + i * (N + 1) := by
    intro i e s w
    induction w with
    | here _ => rw [Nat.zero_mul]; exact Nat.le_refl _
    | back _ r _ ih =>
      obtain ⟨_, _, _, _, lt, short⟩ := r
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact Nat.le_trans (withinReach (Nat.le_of_lt lt) short) (Nat.add_le_add_right ih _)
  cases lateOrRound next (fun e => e.2) (all := all) (fun _ d _ => cover d.2) (e := (t, p)) hp with
  | inr h =>
    obtain ⟨i, q, ⟨t₁, r⟩, ⟨t₂, r'⟩, le, w, w', same⟩ := h
    cases (show r = r' from same)
    exact .inr ⟨i, q, t₁, t₂, r, le, w, w'⟩
  | inl h =>
    obtain ⟨i, s, lt, w, a⟩ := h
    cases a with
    | inl free => exact .inl ⟨i, s, lt, w, free⟩
    | inr early =>
      have h : t < (i + 1) * (N + 1) := by
        rw [Nat.succ_mul, Nat.add_comm]
        exact Nat.lt_of_le_of_lt (back w) (Nat.add_lt_add_right (Nat.lt_succ_of_le early) _)
      exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right _ lt)) (Nat.not_lt_of_le late)

/-- What can be kept: a part of a chosen sort can be there at every moment, for ever, exactly when
some group that renews itself forms a part of that sort that lasts at least a turn. -/
theorem keepsOnIff {stocks : List Stock} (hs : ∀ s, s ∈ stocks) (hk : ∀ k, k ∈ kinds)
    (fits : ∀ k, M.span k ≤ N + 1) (sort : Kind → Prop) :
    KeepsOn M kinds N sort ↔ ∃ group, Renews M kinds group ∧ ∃ p, p ∈ group ∧ Forms M sort p := by
  constructor
  · intro ⟨m, does, b, e⟩
    exact (goesOnIffRenews hs hk fits (Forms M sort)).1
      ⟨m, does, b, keptTurns e, stayingIsRemaking e⟩
  · intro ⟨group, renews, p, hp, k, sk, f, lasts⟩
    have r := renewsRound fits renews
    exact ⟨_, _, standingBounded fits group, (kept M kinds N sort).overEndless (first := [])
      (a := group) (rest := []) trivial
        ⟨⟨⟨⟨k, 0, sk, standingThere hp f lasts⟩, r.1.1⟩, trivial⟩, r.2⟩⟩

/-! ## 7. Otherwise no course keeps it past some number of turns -/

theorem allOr {A : Type u} {Q : A → Prop} (dec : ∀ a, Q a ∨ ¬ Q a) : ∀ l : List A,
    (∀ a, a ∈ l → Q a) ∨ ¬ ∀ a, a ∈ l → Q a
  | [] => Or.inl (fun _ h => nomatch h)
  | a :: l => by
      cases dec a with
      | inr no => exact Or.inr (fun h => no (h a (.head _)))
      | inl yes =>
          cases allOr dec l with
          | inr no => exact Or.inr (fun h => no (fun b hb => h b (.tail _ hb)))
          | inl all =>
              refine Or.inl (fun b hb => ?_)
              cases hb with
              | head => exact yes
              | tail _ hb => exact all b hb

theorem posOr (n : Nat) : 0 < n ∨ ¬ 0 < n :=
  (zeroOrPos n).elim (fun z => Or.inr (fun p => Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le p
    (Nat.le_of_eq z)))) Or.inl

/-- Whether some part of a sort has at least `i` turns left after this one. -/
theorem partOr (hk : ∀ k, k ∈ kinds) {Q : Kind → Prop} (dec : ∀ k, Q k ∨ ¬ Q k) (i : Nat)
    {m : Item Kind Stock → Nat} (b : Bounded N m) :
    (∃ k n, Q k ∧ 0 < m (.part k (n + i))) ∨ ¬ ∃ k n, Q k ∧ 0 < m (.part k (n + i)) := by
  have one : ∀ k, (∃ n, 0 < m (.part k (n + i))) ∨ ¬ ∃ n, 0 < m (.part k (n + i)) := fun k => by
    cases findOr (K := fun n => 0 < m (.part k (n + i))) (fun n => posOr _) (upto (N + 1)) with
    | inl h => exact Or.inl h
    | inr none =>
        refine Or.inr (fun ⟨n, p⟩ => ?_)
        cases Nat.lt_or_ge N n with
        | inr near => exact none n (memUpto (Nat.lt_succ_of_le near)) p
        | inl far =>
            rw [b k _ (Nat.lt_of_lt_of_le far (Nat.le_add_right n i))] at p
            exact Nat.lt_irrefl 0 p
  have both : ∀ k, (Q k ∧ ∃ n, 0 < m (.part k (n + i))) ∨
      ¬ (Q k ∧ ∃ n, 0 < m (.part k (n + i))) := fun k =>
    (dec k).elim (fun q => (one k).elim (fun h => Or.inl ⟨q, h⟩) (fun h => Or.inr (fun a => h a.2)))
      (fun q => Or.inr (fun a => q a.1))
  exact (findOr both kinds).elim (fun ⟨k, q, n, p⟩ => Or.inl ⟨k, n, q, p⟩)
    (fun none => Or.inr (fun ⟨k, n, q, p⟩ => none k (hk k) ⟨q, n, p⟩))

theorem orOr {a b : Prop} (ha : a ∨ ¬ a) (hb : b ∨ ¬ b) : (a ∨ b) ∨ ¬ (a ∨ b) :=
  ha.elim (fun h => Or.inl (Or.inl h)) (fun na => hb.elim (fun h => Or.inl (Or.inr h))
    (fun nb => Or.inr (fun h => h.elim na nb)))

theorem keptOr {stocks : List Stock} (hs : ∀ s, s ∈ stocks) (hk : ∀ k, k ∈ kinds)
    (knownFree : ∀ p, M.free p ∨ ¬ M.free p) (known : ∀ j p, M.supports j p ∨ ¬ M.supports j p)
    {sort : Kind → Prop} (knownSort : ∀ k, sort k ∨ ¬ sort k) (l : List P)
    {m : Item Kind Stock → Nat} (b : Bounded N m) :
    (kept M kinds N sort).can l m ∨ ¬ (kept M kinds N sort).can l m := by
  cases partOr hk knownSort 0 b with
  | inr no => exact Or.inr (fun can => no can.1)
  | inl here =>
      cases allOr (fun p => orOr (knownFree p) (partOr hk (fun j => known j p) 1 b)) l with
      | inr no => refine Or.inr (fun can => no (fun p hp => (can.2.1 p hp).imp id ?_)); exact id
      | inl beside =>
          have stock : ∀ s, total l (fun p => M.takes p s) ≤ m (.stock s) ∨
              ¬ total l (fun p => M.takes p s) ≤ m (.stock s) := fun s =>
            (Nat.lt_or_ge (m (.stock s)) (total l (fun p => M.takes p s))).elim
              (fun h => Or.inr (fun k => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h k))) Or.inl
          cases allOr stock stocks with
          | inr no =>
              refine Or.inr (fun can => no (fun s _ => ?_))
              have pays := can.2.2.1 (.stock s)
              rw [totalIs] at pays
              exact pays
          | inl pays =>
              refine Or.inl ⟨here, beside, fun c => ?_, fun _ _ _ => Nat.zero_le _⟩
              show Upkeep.total (forming M kinds N).take l c ≤ m c
              cases c with
              | stock s => rw [totalIs]; exact pays s (hs s)
              | part j n => rw [partsUntaken]; exact Nat.zero_le _

/-- Each of the acts put before each of the lists. -/
def before : List P → List (List P) → List (List P)
  | [], _ => []
  | p :: ps, ls => ls.map (p :: ·) ++ before ps ls

/-- All lists of the acts no longer than `n`. -/
def listsUpTo (ps : List P) : Nat → List (List P)
  | 0 => [[]]
  | n + 1 => [] :: before ps (listsUpTo ps n)

theorem inBefore {p : P} {l : List P} {ls : List (List P)} (hl : l ∈ ls) :
    ∀ {ps : List P}, p ∈ ps → p :: l ∈ before ps ls
  | _ :: _, .head _ => memLeft _ (memMapOf (f := (p :: ·)) hl)
  | _ :: _, .tail _ h => memRight _ (inBefore hl h)

theorem inLists {ps : List P} (every : ∀ p, p ∈ ps) : ∀ {n : Nat} {l : List P}, l.length ≤ n →
    l ∈ listsUpTo ps n
  | 0, [], _ => .head _
  | _ + 1, [], _ => .head _
  | _ + 1, _ :: _, h =>
      .tail _ (inBefore (inLists every (Nat.le_of_succ_le_succ h)) (every _))

/-- If every act takes something, no more acts are done at once than there is stock. -/
theorem noMoreThanStock {stocks : List Stock} {f : P → Stock → Nat} {m : Stock → Nat}
    (hs : ∀ s, s ∈ stocks) (dear : ∀ p, ∃ s, 0 < f p s) {l : List P}
    (pays : ∀ s, total l (fun p => f p s) ≤ m s) : l.length ≤ total stocks m := by
  have swap : ∀ l : List P, l.length ≤ total stocks (fun s => total l (fun p => f p s)) := by
    intro l
    induction l with
    | nil => exact Nat.zero_le _
    | cons p l ih =>
        show l.length + 1 ≤ total stocks (fun s => f p s + total l (fun p => f p s))
        obtain ⟨s, pos⟩ := dear p
        rw [totalAdd, Nat.add_comm]
        exact Nat.add_le_add (totalPosOfMem (hs s) pos) ih
  exact Nat.le_trans (swap l) (totalLe _ (fun s _ => pays s))

/-- If every act takes something and no group that renews itself forms a lasting part of the chosen
sort, then for every state there is a number of turns such that no course has such a part there from
that state on, turn after turn, for longer. -/
theorem lastTurn {stocks : List Stock} (hs : ∀ s, s ∈ stocks) (hk : ∀ k, k ∈ kinds) {ps : List P}
    (every : ∀ p, p ∈ ps) (fits : ∀ k, M.span k ≤ N + 1) (dear : ∀ p, ∃ s, 0 < M.takes p s)
    (knownFree : ∀ p, M.free p ∨ ¬ M.free p) (known : ∀ j p, M.supports j p ∨ ¬ M.supports j p)
    {sort : Kind → Prop} (knownSort : ∀ k, sort k ∨ ¬ sort k)
    (none : ¬ ∃ group, Renews M kinds group ∧ ∃ p, p ∈ group ∧ Forms M sort p)
    {m : Item Kind Stock → Nat} (b : Bounded N m) :
    ∃ n, ∀ ls, (kept M kinds N sort).Goes ls m → ls.length ≤ n :=
  (kept M kinds N sort).hasADate b (fun l s _ _ => staysBounded fits l s) (boundedRises hs hk)
    (fun l _ bs => keptOr hs hk knownFree known knownSort l bs)
    (fun s _ => ⟨listsUpTo ps (total stocks (fun x => s (.stock x))), fun l can => inLists every
      (noMoreThanStock (m := fun x => s (.stock x)) hs dear (fun x => by
        have pays := can.2.2.1 (.stock x)
        rw [totalIs] at pays
        exact pays))⟩)
    (fun ⟨does, e⟩ => none ((keepsOnIff hs hk fits sort).1 ⟨m, does, b, e⟩))

/-! ## 8. A whole can go on without one of its parts -/

/-- Kind `false` holds up both kinds and pays for itself; kind `true` costs one more than it brings
in. There is one stock, and each act forms one part of the kind it is named after. -/
def lapsing : Make Bool Unit Bool where
  span _ := 3
  brings _ _ := 1
  takes p _ := if p then 4 else 3
  gives _ _ := 0
  forms p k := if p = k then 1 else 0
  free _ := False
  supports j _ := j = false

theorem bothKinds : ∀ k : Bool, k ∈ [false, true]
  | false => .head _
  | true => .tail _ (.head _)

theorem oneStock : ∀ s : Unit, s ∈ [()] := fun _ => .head _

/-- The whole can go on for ever, and the part that costs more than it brings in cannot be kept. -/
theorem wholeWithoutThePart : KeepsOn lapsing [false, true] 2 (fun _ => True) ∧
    ¬ KeepsOn lapsing [false, true] 2 (fun k => k = true) := by
  have fits : ∀ k, lapsing.span k ≤ 2 + 1 := fun _ => Nat.le_refl 3
  refine ⟨(keepsOnIff oneStock bothKinds fits _).2 ⟨[false], ⟨fun p hp => Or.inr ⟨false, false,
      .head _, by decide, rfl, by decide⟩, fun () => by decide⟩, false, .head _, false, trivial,
      by decide, by decide⟩, fun h => ?_⟩
  obtain ⟨group, r, p, hp, k, e, f, _⟩ := (keepsOnIff oneStock bothKinds fits _).1 h
  have isTrue : p = true := by
    cases p with
    | true => rfl
    | false => rw [e] at f; exact absurd f (by decide)
  rw [isTrue] at hp
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (totalLtOfMem hp (by decide)
    (fun q _ => by cases q <;> decide)) (r.2 ()))

end Dao.Core.SelfKeeping.Renewal
