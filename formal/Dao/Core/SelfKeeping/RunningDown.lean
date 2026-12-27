import Dao.Core.SelfKeeping.Renewal

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Either it can be paid for, or something runs down

Take a finite list of acts, each of which takes some of finitely many conditions and gives some, and
pick one act of the list. Can it be done as part of a group that gives back all it takes? If not,
there is always a reason of one kind: a way of weighing stocks under which no act of the list gains
and this act loses.

**Main theorem.** `paysOrRunsDown`: either the act belongs to a group from the list, repeats
allowed, that gives at least what it takes of every condition; or there is a weight that adds up,
that no act of the list raises, and that this act lowers. `notBoth`: never both.

**Main theorem.** `boundedOrForEver`: among parts that age and stocks that run out, as in `Renewal`,
if no act needs a supporter, then either from some state the act can be done again and again for
ever, or there is a weight of stocks such that, from any state, in any course, the act is done at
most as many times as the weight of what there is and what the parts there will still bring in.

**Assumes.** Finitely many conditions and a finite list of acts, any two of which can be told apart.
Amounts are whole numbers. The first two theorems look only at what is taken and given. The last
rests on what `Renewal` assumes, among it that each kind is listed once and that any number of acts
may be done in one turn.

**Does not show.** Which of the two holds in a given world. What the weight is made of, or that it
is anything one could see or measure. That the whole world declines: the weight depends on the act
that was picked and may leave other conditions out. That an act which can go on for ever from some
state can do so from the one at hand. Where acts need supporters the bound still holds when there is
no paying group, but a paying group is not enough. This is the known alternative of Gordan and
Farkas for linear inequalities, by the known elimination of Fourier and Motzkin; Murata's survey of
1989 lists it for Petri nets. No novelty is claimed.
-/

namespace Dao.Core.SelfKeeping.RunningDown

open Dao.Core.SelfKeeping.GoingOn
open Dao.Core.SelfKeeping.Upkeep
open Dao.Core.SelfKeeping.Upkeep.World (cost costPos)
open Dao.Core.Kernel.Arithmetic hiding total totalAppend

universe u v w

variable {C : Type u} {P : Type v}

/-! ## 1. Small sums -/

/-- What two groups pay together bounds how much of the first one's gain the second may use. -/
theorem shareLeft {e d G T k G' T' k' : Nat} (own : G + k ≤ T)
    (both : e * G + d * G' + (e * k + d * k') ≤ e * T + d * T') :
    e * (G + k) + (G' + k' - T') * d ≤ e * T := by
  cases Nat.le_total (G' + k') T' with
  | inl h =>
      rw [subEqZeroOfLe h, Nat.zero_mul]
      exact Nat.mul_le_mul_left e own
  | inr h =>
      refine leOfAddLeAddRight (d * T') ?_
      have over : (G' + k' - T') * d + d * T' = d * G' + d * k' := by
        rw [Nat.mul_comm _ d, ← Nat.mul_add, subAddCancel h, Nat.mul_add]
      rw [Nat.add_assoc, over, Nat.mul_add, Nat.add_add_add_comm]
      exact both

theorem gainStays {s x G T k g t : Nat} (pos : 0 < s) (gains : t ≤ g)
    (h : s * (G + k) + x * (g - t) ≤ s * T) : s * G + x * g + k ≤ s * T + x * t := by
  refine Nat.le_trans ?_ (Nat.add_le_add_right h (x * t))
  rw [Nat.add_assoc (s * (G + k)), ← Nat.mul_add, subAddCancel gains, Nat.mul_add,
    Nat.add_right_comm (s * G)]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_mul_of_pos_left k pos) _) _

theorem lossMet {s x G T k g t : Nat} (pos : 0 < s) (loses : g ≤ t)
    (h : s * (G + k - T) ≤ x * (t - g)) : s * G + x * g + k ≤ s * T + x * t := by
  have met : s * (G + k) ≤ s * T + x * (t - g) :=
    Nat.le_trans (Nat.mul_le_mul_left s (leAddSubSelfNat (G + k) T))
      (by rw [Nat.mul_add]; exact Nat.add_le_add_left h _)
  have all := Nat.add_le_add_right met (x * g)
  rw [Nat.add_assoc (s * T), ← Nat.mul_add, subAddCancel loses, Nat.mul_add,
    Nat.add_right_comm (s * G)] at all
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left k pos) _) all

/-- Among finitely many fractions, one is the largest; with none, take nothing. -/
theorem largest {α : Type v} (n e : α → Nat) : ∀ l : List α, (∀ a, a ∈ l → 0 < e a) →
    ∃ x s, 0 < s ∧ (∀ a, a ∈ l → s * n a ≤ x * e a) ∧
      ((x = 0 ∧ s = 1) ∨ ∃ a, a ∈ l ∧ x = n a ∧ s = e a)
  | [], _ => ⟨0, 1, Nat.succ_pos 0, fun _ h => (nomatch h), Or.inl ⟨rfl, rfl⟩⟩
  | a :: l, pos => by
      obtain ⟨x, s, hs, most, source⟩ := largest n e l (fun b hb => pos b (.tail _ hb))
      cases Nat.lt_or_ge (x * e a) (s * n a) with
      | inr h =>
          refine ⟨x, s, hs, fun b hb => ?_, source.imp id (fun ⟨b, hb, q⟩ => ⟨b, .tail _ hb, q⟩)⟩
          cases hb with
          | head => exact h
          | tail _ m => exact most b m
      | inl h =>
          refine ⟨n a, e a, pos a (.head _), fun b hb => ?_, Or.inr ⟨a, .head _, rfl, rfl⟩⟩
          cases hb with
          | head => rw [Nat.mul_comm]; exact Nat.le_refl _
          | tail _ m =>
              refine Nat.le_of_mul_le_mul_left ?_ hs
              rw [mulTurn s (e a) (n b), ← mulAssocNat s (n a) (e b)]
              refine Nat.le_trans (Nat.mul_le_mul_left (e a) (most b m)) ?_
              rw [← mulAssocNat, Nat.mul_comm (e a) x]
              exact Nat.mul_le_mul_right (e b) (Nat.le_of_lt h)

/-! ## 2. Lists of groups -/

/-- Split a list by a question that has an answer each time. -/
theorem sorted {α : Type v} {A B : α → Prop} (dec : ∀ a, A a ∨ B a) : ∀ l : List α,
    ∃ as bs : List α, (∀ a, a ∈ as → a ∈ l ∧ A a) ∧ (∀ b, b ∈ bs → b ∈ l ∧ B b) ∧
      ∀ a, a ∈ l → a ∈ as ∨ a ∈ bs
  | [] => ⟨[], [], fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | a :: l => by
      obtain ⟨as, bs, ha, hb, each⟩ := sorted dec l
      have ha' : ∀ b, b ∈ as → b ∈ a :: l ∧ A b := fun b m => ⟨.tail _ (ha b m).1, (ha b m).2⟩
      have hb' : ∀ b, b ∈ bs → b ∈ a :: l ∧ B b := fun b m => ⟨.tail _ (hb b m).1, (hb b m).2⟩
      cases dec a with
      | inl h =>
          refine ⟨a :: as, bs, fun b m => ?_, hb', fun b m => ?_⟩
          · cases m with
            | head => exact ⟨.head _, h⟩
            | tail _ m => exact ha' b m
          · cases m with
            | head => exact Or.inl (.head _)
            | tail _ m => exact (each b m).imp (.tail _) id
      | inr h =>
          refine ⟨as, a :: bs, ha', fun b m => ?_, fun b m => ?_⟩
          · cases m with
            | head => exact ⟨.head _, h⟩
            | tail _ m => exact hb' b m
          · cases m with
            | head => exact Or.inr (.head _)
            | tail _ m => exact (each b m).imp id (.tail _)

/-- Everything made from one of the first list and one of the second. -/
theorem paired {α : Type v} (f : α → α → α) (bs : List α) : ∀ as : List α,
    ∃ l : List α, (∀ d, d ∈ l → ∃ a b, a ∈ as ∧ b ∈ bs ∧ f a b = d) ∧
      ∀ a b, a ∈ as → b ∈ bs → f a b ∈ l
  | [] => ⟨[], fun _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
  | a :: as => by
      obtain ⟨l, only, each⟩ := paired f bs as
      refine ⟨bs.map (f a) ++ l, fun d hd => ?_, fun a' b ha hb => ?_⟩
      · cases memSplit hd with
        | inl m =>
            obtain ⟨b, hb, same⟩ := memMapIff.mp m
            exact ⟨a, b, .head _, hb, same⟩
        | inr m =>
            obtain ⟨a', b, ha, hb, same⟩ := only d m
            exact ⟨a', b, .tail _ ha, hb, same⟩
      · cases ha with
        | head => exact memLeft _ (memMapOf hb)
        | tail _ m => exact memRight _ (each a' b m hb)

/-- The same group, `n` times over. -/
def times (B : List P) : Nat → List P
  | 0 => []
  | n + 1 => B ++ times B n

theorem totalTimes (f : P → C → Nat) (B : List P) (c : C) : ∀ n,
    total f (times B n) c = n * total f B c
  | 0 => (Nat.zero_mul _).symm
  | n + 1 => by
      show total f (B ++ times B n) c = _
      rw [totalAppend, totalTimes f B c n, Nat.succ_mul, Nat.add_comm]

/-- A property of counted groups that joining keeps. -/
structure Joins (K : Nat → List P → Prop) : Prop where
  none : K 0 []
  join : ∀ {n m : Nat} {A B : List P}, K n A → K m B → K (n + m) (A ++ B)

theorem Joins.often {K : Nat → List P → Prop} (j : Joins K) {n : Nat} {B : List P} (h : K n B) :
    ∀ a : Nat, K (a * n) (times B a)
  | 0 => by rw [Nat.zero_mul]; exact j.none
  | a + 1 => by
      rw [Nat.succ_mul, Nat.add_comm]
      exact j.join h (j.often h a)

theorem sumTimes (φ : (C → Nat) → Nat) (f : P → C → Nat) (B : List P) :
    ∀ n, sum φ f (times B n) = n * sum φ f B
  | 0 => (Nat.zero_mul _).symm
  | n + 1 => by
      show sum φ f (B ++ times B n) = _
      rw [sumAppend, sumTimes φ f B n, Nat.succ_mul, Nat.add_comm]

theorem addsJoined {φ : (C → Nat) → Nat} (h : Adds φ) (f : P → C → Nat) (A B : List P)
    (a b : Nat) : φ (total f (times A a ++ times B b)) =
      a * φ (total f A) + b * φ (total f B) := by
  rw [addsTotal h, addsTotal h, addsTotal h, sumAppend, sumTimes, sumTimes]

/-- Two weights, each taken a number of times, make a weight. -/
theorem addsMixed {φ : (C → Nat) → Nat} (h : Adds φ) (s x : Nat) (c : C) :
    Adds (fun m => s * φ m + x * m c) := by
  intro a b d e
  show s * φ a + x * a c = s * φ b + x * b c + (s * φ d + x * d c)
  rw [h a b d e, e c, Nat.mul_add, Nat.mul_add, Nat.add_add_add_comm]

/-! ## 3. One condition at a time -/

/-- The weight falls by at least the count that goes with the group. -/
def Falls (W : World C P) (φ : (C → Nat) → Nat) (v : Nat × List P) : Prop :=
  φ (total W.give v.2) + v.1 ≤ φ (total W.take v.2)

/-- The group gives back what it takes of this condition. -/
def Pays (W : World C P) (c : C) (B : List P) : Prop := total W.take B c ≤ total W.give B c

/-- The first group and the second, each done so often that together they pay for this condition. -/
def balance (W : World C P) (c : C) (p q : Nat × List P) : Nat × List P :=
  let e := total W.take q.2 c - total W.give q.2 c
  let d := total W.give p.2 c - total W.take p.2 c
  (e * p.1 + d * q.1, times p.2 e ++ times q.2 d)

theorem balancePays (W : World C P) (c : C) {p q : Nat × List P} (hp : Pays W c p.2)
    (hq : total W.give q.2 c ≤ total W.take q.2 c) : Pays W c (balance W c p q).2 := by
  show total W.take (times p.2 _ ++ times q.2 _) c ≤ total W.give (times p.2 _ ++ times q.2 _) c
  have hp' : total W.take p.2 c ≤ total W.give p.2 c := hp
  rw [totalAppend, totalAppend, totalTimes, totalTimes, totalTimes, totalTimes]
  generalize total W.take p.2 c = a at *
  generalize total W.give p.2 c = b at *
  generalize total W.take q.2 c = t at *
  generalize total W.give q.2 c = g at *
  obtain ⟨d, rfl⟩ := leDest hp'
  obtain ⟨e, rfl⟩ := leDest hq
  rw [addSubCancelLeft, addSubCancelLeft, Nat.mul_add, Nat.mul_add, Nat.mul_comm d e,
    Nat.add_assoc, Nat.add_comm (d * g)]
  exact Nat.le_refl _

/-- To settle one condition, trade the list of groups for another whose groups all pay for it. A
weight that serves the new list gives one that serves the old. -/
theorem settleOne (W : World C P) (c : C) {K : Nat → List P → Prop} (j : Joins K)
    (V : List (Nat × List P)) (hV : ∀ v, v ∈ V → K v.1 v.2) :
    ∃ V' : List (Nat × List P), (∀ v, v ∈ V' → K v.1 v.2 ∧ Pays W c v.2) ∧
      ∀ φ : (C → Nat) → Nat, Adds φ → (∀ v, v ∈ V' → Falls W φ v) →
        ∃ φ' : (C → Nat) → Nat, Adds φ' ∧ ∀ v, v ∈ V → Falls W φ' v := by
  obtain ⟨ps, qs, hp, hq, each⟩ := sorted (A := fun v : Nat × List P => Pays W c v.2)
    (B := fun v => total W.give v.2 c < total W.take v.2 c)
    (fun v => (Nat.lt_or_ge (total W.give v.2 c) (total W.take v.2 c)).symm) V
  obtain ⟨l, only, both⟩ := paired (balance W c) qs ps
  refine ⟨ps ++ l, fun v hv => ?_, fun φ h falls => ?_⟩
  · cases memSplit hv with
    | inl m => exact ⟨hV v (hp v m).1, (hp v m).2⟩
    | inr m =>
        obtain ⟨p, q, mp, mq, rfl⟩ := only v m
        exact ⟨j.join (j.often (hV p (hp p mp).1) _) (j.often (hV q (hq q mq).1) _),
          balancePays W c (hp p mp).2 (Nat.le_of_lt (hq q mq).2)⟩
  · obtain ⟨x, s, hs, most, source⟩ := largest
      (fun q : Nat × List P => φ (total W.give q.2) + q.1 - φ (total W.take q.2))
      (fun q => total W.take q.2 c - total W.give q.2 c) qs (fun q m => subPosOfLt (hq q m).2)
    refine ⟨fun m => s * φ m + x * m c, addsMixed h s x c, fun v hv => ?_⟩
    cases each v hv with
    | inr m => exact lossMet hs (Nat.le_of_lt (hq v m).2) (most v m)
    | inl m =>
        have own : φ (total W.give v.2) + v.1 ≤ φ (total W.take v.2) := falls v (memLeft _ m)
        refine gainStays hs (hp v m).2 ?_
        cases source with
        | inl z => rw [z.1, z.2, Nat.zero_mul]; exact Nat.mul_le_mul_left 1 own
        | inr some =>
            obtain ⟨q, mq, hx, hs'⟩ := some
            have pair : φ (total W.give (balance W c v q).2) + (balance W c v q).1 ≤
              φ (total W.take (balance W c v q).2) := falls _ (memRight _ (both v q m mq))
            rw [show (balance W c v q).2 = times v.2 _ ++ times q.2 _ from rfl,
              addsJoined h, addsJoined h] at pair
            rw [hx, hs']
            exact shareLeft own pair

theorem someCounts : ∀ V : List (Nat × List P), (∃ v, v ∈ V ∧ 0 < v.1) ∨ ∀ v, v ∈ V → v.1 = 0
  | [] => Or.inr (fun _ h => nomatch h)
  | v :: V => by
      cases zeroOrPos v.1 with
      | inr h => exact Or.inl ⟨v, .head _, h⟩
      | inl h =>
          refine (someCounts V).imp (fun ⟨w, m, k⟩ => ⟨w, .tail _ m, k⟩) (fun none w m => ?_)
          cases m with
          | head => exact h
          | tail _ m => exact none w m

/-- The alternative for counted groups, settling the conditions of a list one after another. -/
theorem settleAll (W : World C P) : ∀ (cs : List C) {K : Nat → List P → Prop}, Joins K →
    ∀ V : List (Nat × List P), (∀ v, v ∈ V → K v.1 v.2) →
      (∃ n B, 0 < n ∧ K n B ∧ ∀ c, c ∈ cs → Pays W c B) ∨
        ∃ φ : (C → Nat) → Nat, Adds φ ∧ ∀ v, v ∈ V → Falls W φ v
  | [], _, _, V, hV => (someCounts V).imp
      (fun ⟨v, m, pos⟩ => ⟨v.1, v.2, pos, hV v m, fun _ h => (nomatch h)⟩)
      (fun none => ⟨fun _ => 0, fun _ _ _ _ => rfl, fun v m => by
        show 0 + v.1 ≤ 0
        rw [none v m]; exact Nat.le_refl 0⟩)
  | c :: cs, K, j, V, hV => by
      obtain ⟨V', hV', back⟩ := settleOne W c j V hV
      have j' : Joins (fun n B => K n B ∧ Pays W c B) := ⟨⟨j.none, Nat.le_refl 0⟩, fun a b =>
        ⟨j.join a.1 b.1, by
          show total W.take _ c ≤ total W.give _ c
          rw [totalAppend, totalAppend]; exact Nat.add_le_add a.2 b.2⟩⟩
      cases settleAll W cs j' V' hV' with
      | inr h => obtain ⟨φ, adds, falls⟩ := h; exact Or.inr (back φ adds falls)
      | inl h =>
          obtain ⟨n, B, pos, k, pays⟩ := h
          refine Or.inl ⟨n, B, pos, k.1, fun d hd => ?_⟩
          cases hd with
          | head => exact k.2
          | tail _ m => exact pays d m

/-! ## 4. The alternative -/

/-- Either the act belongs to a group from the list that gives back all it takes, or some weight is
raised by no act of the list and lowered by this one. -/
theorem paysOrRunsDown (W : World C P) {all : List C} (hall : ∀ c, c ∈ all) (ps : List P) (r : P)
    (hr : r ∈ ps) :
    (∃ B : List P, r ∈ B ∧ (∀ p, p ∈ B → p ∈ ps) ∧ Le (total W.take B) (total W.give B)) ∨
      (∃ φ : (C → Nat) → Nat, Adds φ ∧ (∀ p, p ∈ ps → φ (W.give p) ≤ φ (W.take p)) ∧
        φ (W.give r) < φ (W.take r)) := by
  have j : Joins (fun n (B : List P) => (0 < n → r ∈ B) ∧ ∀ p, p ∈ B → p ∈ ps) :=
    ⟨⟨fun h => absurd h (Nat.lt_irrefl 0), fun _ h => (nomatch h)⟩, fun {n m A B} a b =>
      ⟨fun pos => (zeroOrPos n).elim
          (fun z => memRight _ (b.1 (by rw [z, Nat.zero_add] at pos; exact pos)))
          (fun k => memLeft _ (a.1 k)),
        fun p hp => (memSplit hp).elim (a.2 p) (b.2 p)⟩⟩
  have alone : ∀ {q p : P}, q ∈ ps → p ∈ [q] → p ∈ ps := fun hq hp => by
    cases hp with
    | head => exact hq
    | tail _ m => exact nomatch m
  cases settleAll W all j ((1, [r]) :: ps.map (fun p => (0, [p]))) (fun v hv => by
      cases hv with
      | head => exact ⟨fun _ => .head _, fun _ => alone hr⟩
      | tail _ m =>
          obtain ⟨p, hp, rfl⟩ := memMapIff.mp m
          exact ⟨fun h => absurd h (Nat.lt_irrefl 0), fun _ => alone hp⟩) with
  | inl h =>
      obtain ⟨_, B, pos, k, pays⟩ := h
      exact Or.inl ⟨B, k.1 pos, k.2, fun c => pays c (hall c)⟩
  | inr h =>
      obtain ⟨φ, adds, falls⟩ := h
      have one : ∀ (f : P → C → Nat) (p : P), φ (total f [p]) = φ (f p) := fun f p => by
        rw [addsTotal adds]; exact Nat.add_zero _
      refine Or.inr ⟨φ, adds, fun p hp => ?_, ?_⟩
      · have l : φ (total W.give [p]) + 0 ≤ φ (total W.take [p]) :=
          falls (0, [p]) (.tail _ (memMapOf (f := fun p => (0, [p])) hp))
        rw [one, one] at l; exact l
      · have l : φ (total W.give [r]) + 1 ≤ φ (total W.take [r]) := falls (1, [r]) (.head _)
        rw [one, one] at l; exact l

/-- The two never hold together. -/
theorem notBoth (W : World C P) {ps : List P} {r : P} :
    ¬ ((∃ B : List P, r ∈ B ∧ (∀ p, p ∈ B → p ∈ ps) ∧ Le (total W.take B) (total W.give B)) ∧
      (∃ φ : (C → Nat) → Nat, Adds φ ∧ (∀ p, p ∈ ps → φ (W.give p) ≤ φ (W.take p)) ∧
        φ (W.give r) < φ (W.take r))) := by
  intro ⟨⟨B, hr, inside, pays⟩, ⟨φ, adds, noGain, loses⟩⟩
  have back := adds.up pays
  rw [addsTotal adds, addsTotal adds] at back
  have spent := W.costLe φ (fun p => φ (W.take p) - φ (W.give p)) (l := B)
    (fun p hp => by rw [addSubOfLe (noGain p (inside p hp))]; exact Nat.le_refl _)
  exact absurd (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left
    (costPos (k := fun p => φ (W.take p) - φ (W.give p)) hr (subPosOfLt loses)))
      (Nat.le_trans spent back)) (Nat.lt_irrefl _)

/-! ## 5. For ever, or only so many times -/

/-- How many times the act is in the list. -/
def timesDone [DecidableEq P] (r : P) (l : List P) : Nat :=
  cost (fun p => if p = r then 1 else 0) l

open Dao.Core.SelfKeeping.Renewal in
/-- Among parts that age and stocks that run out, with no act that needs a supporter: either from
some state the act can be done again and again for ever, or some weight bounds how many times it is
done in any course, by what there is and what the parts there will still bring in. -/
theorem boundedOrForEver {Kind : Type u} {Stock : Type w} [DecidableEq P]
    (M : Make Kind Stock P) {kinds : List Kind} {N : Nat} {stocks : List Stock}
    (hs : ∀ s, s ∈ stocks) (fits : ∀ k, M.span k ≤ N + 1) (free : ∀ p, M.free p) {ps : List P}
    (every : ∀ p, p ∈ ps) (r : P) :
    (∃ m does, Bounded N m ∧ (turns M kinds N).Endless m does ∧
      Doing.Again (fun l => r ∈ l) does) ∨
    ∃ φ : (Stock → Nat) → Nat, Adds φ ∧ ∀ ls m, (turns M kinds N).Goes ls m →
      timesDone r (acts ls) ≤ φ (fun s => worth M kinds N s m) := by
  let W : World Stock P :=
    { take := M.takes, need := fun _ _ => 0, give := fun p s => yields M kinds s p,
      wear := id, wearUp := fun h => h }
  cases paysOrRunsDown W hs ps r (every r) with
  | inl h =>
      obtain ⟨B, hr, _, pays⟩ := h
      have renews : Renews M kinds B := ⟨fun p _ => Or.inl (free p), fun s => by
        have k : total M.takes B s ≤ total (fun p s => yields M kinds s p) B s := pays s
        rw [totalIs, totalIs] at k; exact k⟩
      exact Or.inl ⟨_, _, standingBounded fits B, renewsEndless fits renews, fun i =>
        ⟨i, Nat.le_refl i, by rw [overOne]; exact hr⟩⟩
  | inr h =>
      obtain ⟨φ, adds, noGain, loses⟩ := h
      have whole : Adds (fun m => φ (fun s => worth M kinds N s m)) := fun a b d e =>
        adds _ _ _ (fun s => worthAdds M kinds N s a b d e)
      refine Or.inr ⟨φ, adds, fun ls m g => ?_⟩
      refine Nat.le_trans (Nat.le_add_left _ _) ((forming M kinds N).closedRunsDown whole
        (fun m => adds.up (fun s => Nat.le_of_eq (worthOlder M kinds N s m)))
        (fun p => if p = r then 1 else 0) (turnsGoes g) (fun p _ => ?_))
      have gives : φ (fun s => worth M kinds N s ((forming M kinds N).give p)) ≤ φ (W.give p) :=
        adds.up (fun s => Nat.le_of_eq (worthFresh fits s p))
      have takes : φ (W.take p) ≤ φ (fun s => worth M kinds N s ((forming M kinds N).take p)) :=
        adds.up (fun s => Nat.le_of_eq (worthTaken s p).symm)
      refine Nat.le_trans (Nat.add_le_add_right gives _) (Nat.le_trans ?_ takes)
      show φ (W.give p) + (if p = r then 1 else 0) ≤ φ (W.take p)
      cases decEq p r with
      | isTrue same => rw [itePos' same, same]; exact loses
      | isFalse other => rw [iteNeg' other]; exact noGain p (every p)

end Dao.Core.SelfKeeping.RunningDown
