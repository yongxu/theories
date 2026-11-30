import Becoming.UnreadStandings
import Becoming.Premises

/-!
# Standings not read up to a unit, where there is exchange (`Becoming.UnreadUnderExchange`)

Row UX, 30 November 2026. `Init`-only, no axioms.

`World.standing_not_read_up_to_unit` (`Becoming.UnreadStandings`) shows that no reading of a
world's selected relations gives its standings up to a unit for every world. The two worlds that
refute it are still: nothing is taken or given in them, and they fail embodiment. Its record leaves
open "what conservation's equation fixes of the standings in worlds with exchange", and says that a
reading up to a unit on worlds with exchange is not ruled out.

This module rules it out for every class of worlds that holds two named worlds, each of which
meets all eight premises of the World and has something taken in it.

**The two worlds.** Two relata: a condition (`true`) and a formation (`false`). The formation
takes part at every step, stands at 1, is active, draws on the condition, takes from it and gives
nothing. The condition takes no part in the flow and is active exactly while it stands. Nothing is
required or needed. What is taken enters no standing: the exchange is a one-way take.

* `World.UnderExchange.linear`: the condition stands at 2, 1 and then 0; the takes are 1, 1 and
  then 0.
* `World.UnderExchange.squared`: the condition stands at 4, 1 and then 0; the takes are 3, 1 and
  then 0.

Each meets every premise (`linear_premised`, `squared_premised`): activity needing support,
balance, only active relata giving, only active relata taking and only from what they draw on,
dissipation, embodiment, a census and bounded transmission. Activity needing support, bounded
transmission and only active relata giving hold because nothing is required or given; balance,
only active relata taking, dissipation, embodiment and the census bind. In each something is taken
across the first step (`linear_takes`, `squared_takes`).

**They agree on every selected relation** (`squared_agree`): conservation's step, activity,
standing, presence, requiring, drawing, a need met, giving, taking, falling and the order of
standings, each pointwise on the same occurrences. The standings of the second are the squares of
the first's, so sign, order and falling agree as in the still worlds; taking agrees in sign; and
conservation's step agrees at each of the twelve cases of a step and two relata
(`conserves_alike`).

**Their standings have no common factor** (`not_scaled`).

**No reading up to a unit** (`standing_not_read_up_to_unit_under_exchange`): on any class of worlds
holding both, no reading of the selected relations that keeps pointwise agreement has, for every
world of the class, positive whole factors `p` and `q` with `q` times every standing equal to `p`
times what it reads. The proof is the one of `World.standing_not_read_up_to_unit`, through its
`ratio_apart`, at the condition's standings 1, 2 and 1, 4 across two steps. The worlds meeting
every premise are such a class (`not_read_on_premised_worlds`), and so are those of them in which
something is taken (`not_read_on_premised_worlds_with_taking`). The still pair of
`Becoming.UnreadStandings` fails embodiment and is in neither. The first of these two results does
not need exchange: a still pair whose relata are active exactly while they stand would meet every
premise too. What needs exchange is the second, and the general statement for a class that
excludes still worlds.

**A remark, not a theorem.** In `linear` the two takes are equal and in `squared` they are not
(`linear_equal_takes`, `squared_unequal_takes`), and the two worlds agree on the selection. No
selected relation compares two takes: apart from conservation's equation, which reads what is
taken from one relatum across one step against standings and what is given, the selection reads a
take by its sign.

What is not shown:
* what conservation's equation does fix of the standings in worlds with exchange: only that it
  does not fix them up to a unit on a class holding these two;
* a class of worlds with exchange on which a reading up to a unit does exist;
* that adding a comparison of two takes to the selection would give such a reading;
* a family of relabellings, as `stillAt_relabel_agree` gives for still worlds: here there is one
  pair, the squares, with takes chosen so that conservation agrees;
* a refuting pair among worlds with giving, with needs or requirements, with more than one relatum
  taken from, with what is taken entering a standing, or with amounts other than whole numbers:
  these two have none of those, so a class that excludes them is not reached.
-/

namespace Becoming

namespace World

namespace UnderExchange

open UnreadStandings

/-! ## The two worlds -/

/-- The condition (`true`) stands at 2, 1 and then nothing; the formation (`false`) at 1. -/
def level : Bool → Nat → Nat
  | false, _ => 1
  | true, 0 => 2
  | true, 1 => 1
  | true, _ + 2 => 0

/-- What the formation (`false`) takes from the condition (`true`): `a` across the first step,
`b` across the second, then nothing. Nothing else is taken. -/
def take (a b : Nat) : Bool → Bool → Nat → Nat
  | true, _, _ => 0
  | false, false, _ => 0
  | false, true, 0 => a
  | false, true, 1 => b
  | false, true, _ + 2 => 0

/-- The formation takes part at every step and gives nothing. -/
def drainFlow (a b : Nat) : Flow Bool Bool :=
  ⟨fun _ => [false], fun t f c => take a b f c t, fun _ _ _ => 0⟩

/-- The web: the standings relabelled by `σ`; a relatum active exactly while it stands before the
relabelling; the formation drawing on the condition; nothing required or needed. -/
def drainWeb (σ : Nat → Nat) : Web Bool Bool :=
  ⟨fun t x => σ (level x t), fun t x => 0 < level x t, fun _ _ _ => False, fun _ _ _ => 0,
    fun _ f c => f = false ∧ c = true⟩

/-- The world with the standings relabelled by `σ` and the takes `a`, `b`. -/
def drained (σ : Nat → Nat) (a b : Nat) : World :=
  World.of Bool (drainFlow a b) (drainWeb σ)

/-- Standings 2, 1, 0 with takes 1, 1. -/
def linear : World := drained (fun n => n) 1 1

/-- Standings 4, 1, 0 with takes 3, 1. -/
def squared : World := drained (fun n => n * n) 3 1

/-- Two numbers that the whole-number test tells apart are not equal. -/
theorem apart {a b : Nat} (e : a = b) (h : Nat.beq a b = false) : False :=
  Nat.ne_of_beq_eq_false h e

/-! ## Conservation's step is the same in both -/

/-- Conservation across a step relates the same relata in both worlds, at each of the twelve
cases. -/
theorem conserves_alike :
    ∀ (g f : Bool) (t : Nat), squared.Conserves t g f ↔ linear.Conserves t g f
  | true, true, 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | true, true, 1 => ⟨fun _ => rfl, fun _ => rfl⟩
  | true, true, _ + 2 => ⟨fun _ => rfl, fun _ => rfl⟩
  | true, false, 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | true, false, 1 => ⟨fun h => (apart h rfl).elim, fun h => (apart h rfl).elim⟩
  | true, false, _ + 2 => ⟨fun h => (apart h rfl).elim, fun h => (apart h rfl).elim⟩
  | false, true, 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | false, true, 1 => ⟨fun h => (apart h rfl).elim, fun h => (apart h rfl).elim⟩
  | false, true, _ + 2 => ⟨fun h => (apart h rfl).elim, fun h => (apart h rfl).elim⟩
  | false, false, _ => ⟨fun _ => rfl, fun _ => rfl⟩

/-- Each relatum is conserved to itself in the first world. -/
theorem linear_conserves_self : ∀ (c : Bool) (t : Nat), linear.Conserves t c c
  | true, 0 => rfl
  | true, 1 => rfl
  | true, _ + 2 => rfl
  | false, _ => rfl

/-! ## The eight premises -/

/-- **The first world balances.** -/
theorem linear_balanced : linear.Balanced :=
  balanced_iff_conserves.mpr fun t c => linear_conserves_self c t

/-- **The second world balances.** -/
theorem squared_balanced : squared.Balanced :=
  balanced_iff_conserves.mpr fun t c => (conserves_alike c c t).mpr (linear_conserves_self c t)

/-- Whatever is taken is taken by the formation from the condition. -/
theorem take_pos (a b : Nat) : ∀ (f c : Bool) (t : Nat), 0 < take a b f c t → f = false ∧ c = true
  | true, _, _, h => absurd h (Nat.lt_irrefl 0)
  | false, false, _, h => absurd h (Nat.lt_irrefl 0)
  | false, true, _, _ => ⟨rfl, rfl⟩

/-- Only active relata give: nothing gives. -/
theorem drained_acting (σ : Nat → Nat) (a b : Nat) : (drained σ a b).Acting :=
  fun _ _ _ _ pos => absurd pos (Nat.lt_irrefl 0)

/-- Only active relata take, and only from what they draw on. -/
theorem drained_taking (σ : Nat → Nat) (a b : Nat) : (drained σ a b).Taking :=
  fun t f c _ pos =>
    match f, c, take_pos a b f c t pos with
    | _, _, ⟨rfl, rfl⟩ => ⟨Nat.succ_pos 0, rfl, rfl⟩

/-- Activity needs support: nothing is required. -/
theorem drained_dependent (σ : Nat → Nat) (a b : Nat) : (drained σ a b).Dependent :=
  fun _ _ _ _ req => req.elim

/-- Dissipation: a formation that gives nothing dissipates on every family. -/
theorem drained_dissipative (σ : Nat → Nat) (a b : Nat) : (drained σ a b).Dissipative :=
  fun cs _ _ _ _ _ => gives_nothing (total_zero cs)

/-- Bounded transmission: nothing is required, so nothing is transmitted. -/
theorem drained_transmitting (σ : Nat → Nat) (a b : Nat) : (drained σ a b).Transmitting :=
  ⟨0, fun _ _ _ _ _ req => req.elim⟩

/-- The relata active at each step. -/
def alive : Nat → List Bool
  | 0 => [true, false]
  | 1 => [true, false]
  | _ + 2 => [false]

theorem true_not_in_false : ¬ true ∈ [false] :=
  fun h => match h with
    | .tail _ h' => nomatch h'

theorem distinct_false : Distinct [false] :=
  ⟨(fun h => nomatch h), trivial⟩

theorem alive_distinct : ∀ t, Distinct (alive t)
  | 0 => ⟨true_not_in_false, distinct_false⟩
  | 1 => ⟨true_not_in_false, distinct_false⟩
  | _ + 2 => distinct_false

theorem alive_iff : ∀ (t : Nat) (x : Bool), 0 < level x t ↔ x ∈ alive t
  | 0, true => ⟨fun _ => .head _, fun _ => Nat.succ_pos 1⟩
  | 0, false => ⟨fun _ => .tail _ (.head _), fun _ => Nat.succ_pos 0⟩
  | 1, true => ⟨fun _ => .head _, fun _ => Nat.succ_pos 0⟩
  | 1, false => ⟨fun _ => .tail _ (.head _), fun _ => Nat.succ_pos 0⟩
  | _ + 2, true => ⟨fun h => absurd h (Nat.lt_irrefl 0), fun h => (true_not_in_false h).elim⟩
  | _ + 2, false => ⟨fun _ => .head _, fun _ => Nat.succ_pos 0⟩

/-- A census: the active relata of each step are listed, each once. -/
theorem drained_counted (σ : Nat → Nat) (a b : Nat) : (drained σ a b).Counted :=
  ⟨alive, fun t => ⟨alive_distinct t, fun x => alive_iff t x⟩⟩

/-- Embodiment in the first world: active exactly while standing. -/
theorem linear_embodied : linear.Embodied :=
  fun _ _ => Iff.rfl

/-- Embodiment in the second world. -/
theorem squared_embodied : squared.Embodied :=
  fun _ _ => (pos_squared _).symm

/-- **The first world meets every premise.** -/
theorem linear_premised : linear.Premised :=
  Premised.of (drained_dependent _ _ _) linear_balanced (drained_acting _ _ _)
    (drained_taking _ _ _) (drained_dissipative _ _ _) linear_embodied (drained_counted _ _ _)
    (drained_transmitting _ _ _)

/-- **The second world meets every premise.** -/
theorem squared_premised : squared.Premised :=
  Premised.of (drained_dependent _ _ _) squared_balanced (drained_acting _ _ _)
    (drained_taking _ _ _) (drained_dissipative _ _ _) squared_embodied (drained_counted _ _ _)
    (drained_transmitting _ _ _)

/-! ## Exchange, and a difference the selection does not carry -/

/-- Taking has the same sign in both worlds. -/
theorem takes_iff : ∀ (f c : Bool) (t : Nat), 0 < take 3 1 f c t ↔ 0 < take 1 1 f c t
  | true, _, _ => Iff.rfl
  | false, false, _ => Iff.rfl
  | false, true, 0 => ⟨fun _ => Nat.succ_pos 0, fun _ => Nat.succ_pos 2⟩
  | false, true, 1 => Iff.rfl
  | false, true, _ + 2 => Iff.rfl

/-- In the first world something is taken across the first step. -/
theorem linear_takes : 0 < linear.flow.take 0 false true :=
  Nat.succ_pos 0

/-- In the second world something is taken across the first step. -/
theorem squared_takes : 0 < squared.flow.take 0 false true :=
  Nat.succ_pos 2

/-- In the first world the two takes are equal. -/
theorem linear_equal_takes : linear.flow.take 0 false true = linear.flow.take 1 false true :=
  rfl

/-- In the second world they are not. -/
theorem squared_unequal_takes :
    ¬ squared.flow.take 0 false true = squared.flow.take 1 false true :=
  fun e => apart e rfl

/-! ## Every selected relation agrees -/

/-- **The two worlds agree on every selected relation.** -/
theorem squared_agree : squared.modelRelations.Agree linear.modelRelations :=
  ⟨fun x y => ⟨fun ⟨next, c⟩ => ⟨next, (conserves_alike x.2 y.2 x.1).mp c⟩,
     fun ⟨next, c⟩ => ⟨next, (conserves_alike x.2 y.2 x.1).mpr c⟩⟩,
   fun _ _ => Iff.rfl,
   fun _ _ => ⟨fun ⟨same, p⟩ => ⟨same, (pos_squared _).mp p⟩,
     fun ⟨same, p⟩ => ⟨same, (pos_squared _).mpr p⟩⟩,
   fun _ _ => Iff.rfl,
   fun _ _ => Iff.rfl,
   fun _ _ => Iff.rfl,
   fun _ _ => ⟨fun ⟨same, _⟩ => ⟨same, Nat.zero_le _⟩, fun ⟨same, _⟩ => ⟨same, Nat.zero_le _⟩⟩,
   fun _ _ => Iff.rfl,
   fun x y => ⟨fun ⟨same, p⟩ => ⟨same, (takes_iff x.2 y.2 x.1).mp p⟩,
     fun ⟨same, p⟩ => ⟨same, (takes_iff x.2 y.2 x.1).mpr p⟩⟩,
   fun _ _ => ⟨fun ⟨same, f⟩ => ⟨same, (lt_relabelled (σ := fun a => a * a) le_squared _ _).mp f⟩,
     fun ⟨same, f⟩ => ⟨same, (lt_relabelled (σ := fun a => a * a) le_squared _ _).mpr f⟩⟩,
   fun _ _ => le_squared _ _⟩

/-! ## No common factor, and no reading up to a unit -/

/-- **Their standings have no common factor.** No positive whole `p` and `q` have `q` times every
standing of the first equal to `p` times the same standing of the second. -/
theorem not_scaled :
    ¬ ∃ p q : Nat, 0 < p ∧ 0 < q ∧ ∀ (t : Nat) (x : Bool),
      q * linear.web.level t x = p * squared.web.level t x :=
  fun ⟨p, q, pp, _, scaled⟩ =>
    have one : q = p := (Nat.mul_one q).symm.trans ((scaled 1 true).trans (Nat.mul_one p))
    apart (Nat.eq_of_mul_eq_mul_left pp ((congrArg (· * 2) one).symm.trans (scaled 0 true))) rfl

/-- **No reading of the selected relations gives the standings up to a unit on a class of worlds
holding the two.** For any class `K` of worlds with `linear` and `squared` in it, no `Ψ` that reads
a number at each occurrence from a world's model relations as selected, the same wherever two
readings agree pointwise, has, for every world of `K`, positive whole factors `p` and `q` with `q`
times every standing equal to `p` times what `Ψ` reads. -/
theorem standing_not_read_up_to_unit_under_exchange (K : World → Prop)
    (holdsLinear : K linear) (holdsSquared : K squared) :
    ¬ ∃ Ψ : (R : Type) → ModelRelations R → Nat × R → Nat,
      (∀ R (a b : ModelRelations R), a.Agree b → ∀ x, Ψ R a x = Ψ R b x) ∧
      ∀ w : World, K w → ∃ p q : Nat, 0 < p ∧ 0 < q ∧ ∀ x : Nat × w.Relatum,
        q * w.web.level x.1 x.2 = p * Ψ w.Relatum w.modelRelations x :=
  fun ⟨_, keeps, reads⟩ =>
    match reads linear holdsLinear, reads squared holdsSquared with
    | ⟨_, _, pp, _, first⟩, ⟨p', _, _, qq', second⟩ =>
      have same := keeps Bool _ _ squared_agree
      ratio_apart pp qq' (first (1, true)) (first (0, true))
        ((second (1, true)).trans (congrArg (p' * ·) (same (1, true))))
        ((second (0, true)).trans (congrArg (p' * ·) (same (0, true))))

/-- **The worlds meeting every premise: no reading up to a unit on that class.** -/
theorem not_read_on_premised_worlds :
    ¬ ∃ Ψ : (R : Type) → ModelRelations R → Nat × R → Nat,
      (∀ R (a b : ModelRelations R), a.Agree b → ∀ x, Ψ R a x = Ψ R b x) ∧
      ∀ w : World, w.Premised → ∃ p q : Nat, 0 < p ∧ 0 < q ∧ ∀ x : Nat × w.Relatum,
        q * w.web.level x.1 x.2 = p * Ψ w.Relatum w.modelRelations x :=
  standing_not_read_up_to_unit_under_exchange Premised linear_premised squared_premised

/-- **The worlds meeting every premise in which something is taken: no reading up to a unit on
that class.** -/
theorem not_read_on_premised_worlds_with_taking :
    ¬ ∃ Ψ : (R : Type) → ModelRelations R → Nat × R → Nat,
      (∀ R (a b : ModelRelations R), a.Agree b → ∀ x, Ψ R a x = Ψ R b x) ∧
      ∀ w : World, (w.Premised ∧ ∃ (t : Nat) (f c : w.Relatum), 0 < w.flow.take t f c) →
        ∃ p q : Nat, 0 < p ∧ 0 < q ∧ ∀ x : Nat × w.Relatum,
          q * w.web.level x.1 x.2 = p * Ψ w.Relatum w.modelRelations x :=
  standing_not_read_up_to_unit_under_exchange
    (fun w => w.Premised ∧ ∃ (t : Nat) (f c : w.Relatum), 0 < w.flow.take t f c)
    ⟨linear_premised, 0, false, true, linear_takes⟩
    ⟨squared_premised, 0, false, true, squared_takes⟩

end UnderExchange

end World

end Becoming
