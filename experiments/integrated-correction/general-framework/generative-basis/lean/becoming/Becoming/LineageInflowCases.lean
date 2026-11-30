import Becoming.LineageInflow
import Becoming.WhatLasts

/-!
# Lineage inflow: the witnesses

Built worlds for `Becoming.LineageInflow`, each checked against every premise of the law it
witnesses.

* **W1, the bound attained for every stock and inflow** (`Pool.attains`, `Pool.outnumbering_applies`).
  A feeder giving `I` a step and `I + 1` takers each taking one, with the census of the takers, on
  one condition draining from `S` (`Pool.flow`, `Pool.census`, `Pool.draining`): every premise of
  `outnumbering_within_stock` at `d = 1`, the bound `I`, the margin `1` holds across the first `S`
  steps. Equality at step `S` and the bound exclude balance on the whole stretch of `S + 1` steps. The flow and census
  are independent of `S`. `Pool.selection_on_draining_source` holds the local stock and both selection terms
  fixed while a separate feeder reserve varies. The two conditions balance through the first
  `S` transfers and the joint balance fails at the next transfer.
* **W1b, at matching positive inflow a nonempty lineage lasts without end** (`Pool.lasts`): with `I` takers on a steady
  level, `members_within_inflow` holds with equality at every length, whatever the stock. At `I = 0` the census is empty.
  `LineageRegimes.FromOutside.from_outside` has the same shape at `I = 2`, `S = 2` (a reading).
* **W2, exact doubling attains the growth bound** (`Doubling.attains`, `Doubling.lowered_by_three`).
  A founder, two offspring, four, on a pool fed one unit a step from a source beyond the family:
  read by offspring number, every premise of `exact_growth_within_inflow` and
  `growth_within_inflow` at `T = 2` holds and both bounds hold with equality (`4 = 2 + 2`); at `T = 3`
  the premises of `open_lineage_lowered` hold together and it finds the lowered step. The source's
  fall at the first step meets `inflow_within_beyond` with equality. The lineage stops at step `2`
  because the witness lists no offspring there, not because the flow forces it.
* **W3a, `upkeep` is needed** (`Lossless.needs_upkeep`): a formation that takes one and gives one
  back meets every other premise of `outnumbering_within_stock`, and its conclusion fails.
* **W3c, `oneWay` is needed, and the return is attained** (`Recycling.needs_oneWay`,
  `Recycling.returns`): a member drawing on its own condition and giving to the source, a feeder
  carrying back, both at one: every other premise of `members_within_two_stocks` holds and its
  conclusion fails at `T = 1`; `return_of_outlasting` names the member's return.

* **The selection verdict and the drain.** `Doubling.selected_and_drained` applies both landed
  laws to an inherited drawing kind in a mixed generation. The gate is the founder’s own
  condition. `Doubling.exactness_fails_while_met`
  realizes the all-member obstruction with a required pool and a lowered step while its gate is met.
* **The pair feeds from within.** With both formations listed and each consuming its required
  condition, `Recycling.loop_reaches_member` applies `WhatLasts.renew_or_store` to the pair.
  With the same stocks, flow and census but no requirements, `Recycling.returns_without_loop`
  certifies the numerical return and rules out every feeding loop.

No axiom.
-/

namespace Becoming

namespace LineageInflowCases

open SelectionTerm

/-- A number exceeds zero by itself. -/
theorem excess_zero_right : ∀ a : Nat, excess a 0 = a
  | 0 => rfl
  | _ + 1 => rfl

/-- Below `S`, one step on lowers `S`'s excess over the step by one. -/
theorem excess_step : ∀ S t, t < S → excess S t = excess S (t + 1) + 1
  | 0, _, lt => absurd lt (Nat.not_lt_zero _)
  | S + 1, 0, _ => congrArg (· + 1) (excess_zero_right S).symm
  | S + 1, t + 1, lt => excess_step S t (Nat.lt_of_succ_lt_succ lt)

/-- A quantity equal to `b` at every successor totals `n * b` over `n` steps from a successor. -/
theorem total_from_succ {q : Nat → Nat} {b : Nat} (at_succ : ∀ k, q (k + 1) = b) :
    ∀ T n, total (steps (T + 1) n) q = n * b
  := fun T n => (Regulation.total_steps_congr (q := fun _ => b) (T := T + 1) (n := n)
    fun s lo _ => match s with
      | 0 => absurd lo (Nat.not_succ_le_zero _)
      | k + 1 => at_succ k).trans (Regulation.total_steps_const b (T + 1) n)

/-! ## W1: a pool drained for exactly its stock's many steps -/

namespace Pool

/-- Formation `0` takes nothing; every other formation takes one unit. -/
def take : Nat → Nat → Unit → Nat
  | _, 0, _ => 0
  | _, _ + 1, _ => 1

/-- Formation `0` gives `I` units; every other formation gives nothing. -/
def give (I : Nat) : Nat → Nat → Unit → Nat
  | _, 0, _ => I
  | _, _ + 1, _ => 0

/-- The feeder `0` and the takers `1 … n` take part at every step; one condition. The flow does not
depend on any stock. -/
def flow (n I : Nat) : Flow Nat Unit where
  present _ := 0 :: steps 1 n
  take := take
  give := give I

/-- The census of the takers: the same `n` at every step, each leaving itself. -/
def census (n : Nat) : Generations Nat where
  first := steps 1 n
  kids _ p := [p]
  amount _ _ := 0

/-- The condition stands at `S` less the step, never below zero. -/
def draining (S : Nat) : Web Nat Unit where
  level t _ := excess S t
  active _ _ := True
  requires _ _ _ := False
  need _ _ _ := 0
  draws _ _ _ := False

/-- The condition stands at `S` at every step. -/
def steady (S : Nat) : Web Nat Unit where
  level _ _ := S
  active _ _ := True
  requires _ _ _ := False
  need _ _ _ := 0
  draws _ _ _ := False

/-- The `n` takers take `n` units from the condition at every step. -/
theorem taken_eq (n I t : Nat) (c : Unit) : (flow n I).taken t c = n :=
  (Nat.zero_add _).trans ((total_from_succ (q := fun f => take t f c) (fun _ => rfl) 0 n).trans
    (Nat.mul_one n))

/-- The feeder gives `I` units to the condition at every step. -/
theorem given_eq (n I t : Nat) (c : Unit) : (flow n I).given t c = I :=
  (congrArg (I + ·) ((total_from_succ (q := fun f => give I t f c) (fun _ => rfl) 0 n).trans
    (Nat.mul_zero n))).trans (Nat.add_zero I)

/-- What flows into `[()]` at every step is `I`: the feeder's giving; each taker gives nothing. -/
theorem inflow_eq (n I t : Nat) : (flow n I).inflow [()] t = I :=
  (congrArg (excess I 0 + ·) ((total_from_succ
      (q := fun f => excess (total [()] ((flow n I).give t f)) (total [()] ((flow n I).take t f)))
      (fun _ => rfl) 0 n).trans (Nat.mul_zero n))).trans
    ((Nat.add_zero _).trans (excess_zero_right I))

/-- The census lists the takers `1 … n` at every step. -/
theorem family_eq (n : Nat) : ∀ t, (census n).family t = steps 1 n
  | 0 => rfl
  | t + 1 => (congrArg (fun l => l.flatMap fun p => [p]) (family_eq n t)).trans
      (SelectionShift.flatMap_singleton _)

/-- So every generation of the census has `n` members. -/
theorem size_eq (n t : Nat) : (census n).size t = n :=
  (congrArg List.length (family_eq n t)).trans (steps_length 1 n)

/-- No generation of the census lists a member twice. -/
theorem distinct (n t : Nat) : Distinct ((census n).family t) :=
  Eq.subst (motive := fun l => Distinct l) (family_eq n t).symm (steps_distinct 1 n)

/-- Each member of the census takes part and draws one unit. -/
theorem upkeep (n I t : Nat) : ∀ p, p ∈ (census n).family t →
    p ∈ (flow n I).present t ∧ 1 ≤ (flow n I).residue [()] t p :=
  fun p mp =>
    have listed : p ∈ steps 1 n := Eq.subst (motive := fun l => p ∈ l) (family_eq n t) mp
    match p, listed with
    | 0, listed => absurd (between_of_mem_steps listed).1 (Nat.not_succ_le_zero 0)
    | _ + 1, listed => ⟨.tail _ listed, Nat.le_refl 1⟩

/-- Draining: the `I + 1` takers of the flow fed `I` balance the draining level below `S`. -/
theorem drains (S I t : Nat) (lt : t < S) : (flow (I + 1) I).BalancesOn (draining S) [()] t :=
  fun c _ => (congrArg (excess S (t + 1) + ·) ((taken_eq (I + 1) I t c).trans
      (Nat.add_comm I 1))).trans ((Nat.add_assoc _ _ _).symm.trans
    ((congrArg (· + I) (excess_step S t lt).symm).trans
      (congrArg (excess S t + ·) (given_eq (I + 1) I t c).symm)))

/-- **The bound of `outnumbering_within_stock` attained, for every stock and every inflow.** For
every `S` and `I`, on the flow `flow (I + 1) I` and the census `census (I + 1)`, the same for every
`S`, the web `draining S` meets every premise of `outnumbering_within_stock` at `d = 1`, the bound
`I` and the margin `e = 1` across each of the first `S` steps: balance on `[()]`, no member listed
twice, each member taking part and drawing one, an inflow of exactly `I`, and `I + 1` members. Its
stock is `S` at the start and zero at step `S`, so the law's conclusion holds with equality. -/
theorem attains (S I : Nat) :
    (draining S).stock [()] 0 = S ∧ (draining S).stock [()] S = 0 ∧
    (∀ t, t < S → (flow (I + 1) I).BalancesOn (draining S) [()] t ∧
      Distinct ((census (I + 1)).family t) ∧
      (∀ p, p ∈ (census (I + 1)).family t →
        p ∈ (flow (I + 1) I).present t ∧ 1 ≤ (flow (I + 1) I).residue [()] t p) ∧
      (flow (I + 1) I).inflow [()] t = I ∧ I + 1 ≤ 1 * (census (I + 1)).size t) ∧
    (draining S).stock [()] S + S * 1 = (draining S).stock [()] 0 :=
  ⟨excess_zero_right S, excess_self S,
   fun t lt => ⟨drains S I t lt, distinct (I + 1) t, upkeep (I + 1) I t, inflow_eq (I + 1) I t,
     Nat.le_of_eq ((Nat.one_mul _).trans (size_eq (I + 1) t)).symm⟩,
   (congrArg (· + S * 1) (excess_self S)).trans ((Nat.zero_add _).trans
     ((Nat.mul_one S).trans (excess_zero_right S).symm))⟩

/-- The same, read through the law: `outnumbering_within_stock` applies to the pool, and its
inequality is the equality of `attains`. -/
theorem outnumbering_applies (S I : Nat) :
    (draining S).stock [()] S + S * 1 ≤ (draining S).stock [()] 0 :=
  by
    have h := LineageInflow.outnumbering_within_stock (G := census (I + 1)) (ds := [()])
      (W := draining S) (L := flow (I + 1) I) (d := 1) (I := I) (e := 1) (S := 0) (T := S)
    rw [Nat.zero_add S] at h
    apply h
    · intro k lt; rw [Nat.zero_add]; exact drains S I k lt
    · exact fun k _ => distinct (I + 1) (0 + k)
    · exact fun k p _ => upkeep (I + 1) I (0 + k) p
    · exact fun k _ => Nat.le_of_eq (inflow_eq (I + 1) I (0 + k))
    · exact fun k _ => Nat.le_of_eq ((Nat.one_mul _).trans (size_eq (I + 1) (0 + k))).symm

/-- **At the inflow a lineage lasts without end (W1b).** For every `S`, `I` and `T`, on the flow
`flow I I`, the census `census I` and the web `steady S`: balance on `[()]` at every step, each of
the `I` members taking part and drawing one, an inflow of `I`; and the conclusion of
`members_within_inflow` at `d = 1` holds with equality at every length `T`, whatever the stock,
zero included. -/
theorem lasts (S I : Nat) :
    (∀ t, (flow I I).BalancesOn (steady S) [()] t) ∧
    (∀ t, Distinct ((census I).family t)) ∧
    (∀ t p, p ∈ (census I).family t →
      p ∈ (flow I I).present t ∧ 1 ≤ (flow I I).residue [()] t p) ∧
    (∀ t, (flow I I).inflow [()] t = I) ∧
    ∀ T, (steady S).stock [()] T + 1 * total (steps 0 T) (census I).size =
      (steady S).stock [()] 0 + total (steps 0 T) ((flow I I).inflow [()]) :=
  ⟨fun t c _ => (congrArg (S + ·) (taken_eq I I t c)).trans
      (congrArg (S + ·) (given_eq I I t c).symm),
   distinct I, fun t => upkeep I I t, fun t => inflow_eq I I t,
   fun T => congrArg (S + 0 + ·) ((Nat.one_mul _).trans
     (total_congr (fun t => (size_eq I t).trans (inflow_eq I I t).symm) (steps 0 T)))⟩

/-- Member one leaves both members; member two leaves none. The amount is offspring number. -/
def mixed : Generations Nat where
  first := [1, 2]
  kids _ p := if p = 1 then [1, 2] else []
  amount _ p := if p = 1 then 2 else 0

/-- The mixed census repeats the same two distinct members. -/
theorem mixed_family : ∀ t, mixed.family t = [1, 2]
  | 0 => rfl
  | t + 1 => (congrArg (fun xs => xs.flatMap (mixed.kids t)) (mixed_family t)).trans rfl

/-- The feeder transfers two units from the source (`false`) to the pool (`true`).
The two census members each draw one from the pool. -/
def sourcedFlow : Flow Nat Bool where
  present _ := [0, 1, 2]
  take t p c := match c with
    | true => take t p ()
    | false => give 2 t p ()
  give t p c := match c with
    | true => give 2 t p ()
    | false => 0

/-- The pool stays at two. Its source has two units for each of the remaining steps. -/
def fedPool (S : Nat) : Web Nat Bool where
  level t c := match c with
    | true => 2
    | false => 2 * excess S t
  active _ _ := True
  requires _ _ _ := False
  need _ _ _ := 0
  draws _ _ _ := False

/-- Vary only the source's reserve. The family stock, inflow and strictly positive selection
term agree throughout. Their joint balance holds up to exhaustion. At the next transfer the source balance fails. -/
theorem selection_on_draining_source (S : Nat) :
    (fedPool S).level 0 false = 2 * S ∧ (fedPool S).level S false = 0 ∧
    (∀ t, (fedPool S).level t true = 2 ∧ sourcedFlow.inflow [true] t = 2 ∧
      mixed.discordAt t = 0 ∧ mixed.concordAt t = 4) ∧
    (∀ t, t < S → sourcedFlow.BalancesOn (fedPool S) [true, false] t) ∧
    ¬ sourcedFlow.BalancesOn (fedPool S) [true, false] S := by
  refine ⟨congrArg (2 * ·) (excess_zero_right S),
    (congrArg (2 * ·) (excess_self S)).trans (Nat.mul_zero _), ?_, ?_, ?_⟩
  · intro t
    refine ⟨rfl, rfl, ?_⟩
    unfold Generations.discordAt Generations.concordAt
    rw [mixed_family]
    exact ⟨rfl, rfl⟩
  · intro t lt c _
    cases c with
    | true => rfl
    | false =>
      change 2 * excess S (t + 1) + 2 = 2 * excess S t + 0
      rw [excess_step S t lt, Nat.mul_succ]
  · intro bal
    have h := bal false (.tail _ (.head _))
    change 2 * excess S (S + 1) + 2 = 2 * excess S S + 0 at h
    rw [Becoming.Flow.excess_zero_of_le (Nat.le_succ S), excess_self] at h
    exact Nat.noConfusion h

end Pool

/-! ## W2: exact doubling attains the growth bound with equality -/

namespace Doubling

/-- A pool, a founder, its two offspring, their four, and a source beyond the family. -/
inductive Relatum where
  | pool
  | founder
  | left
  | right
  | leftLeft
  | leftRight
  | rightLeft
  | rightRight
  | source

open Relatum

/-- Standings at the first step: the pool and the founder one each, the source two. -/
def levelFirst : Relatum → Nat
  | pool => 1
  | founder => 1
  | left => 0
  | right => 0
  | leftLeft => 0
  | leftRight => 0
  | rightLeft => 0
  | rightRight => 0
  | source => 2

/-- At the second step: the pool, the two offspring and the source one each. -/
def levelSecond : Relatum → Nat
  | pool => 1
  | founder => 0
  | left => 1
  | right => 1
  | leftLeft => 0
  | leftRight => 0
  | rightLeft => 0
  | rightRight => 0
  | source => 1

/-- From the third step on: the four of the third generation one each. -/
def levelLater : Relatum → Nat
  | pool => 0
  | founder => 0
  | left => 0
  | right => 0
  | leftLeft => 1
  | leftRight => 1
  | rightLeft => 1
  | rightRight => 1
  | source => 0

def level : Nat → Relatum → Nat
  | 0 => levelFirst
  | 1 => levelSecond
  | _ + 2 => levelLater

def web : Web Relatum Relatum where
  level := level
  active _ _ := True
  requires _ _ _ := False
  need _ _ _ := 0
  draws _ _ _ := False

/-- The founder takes one unit from itself and one from the pool. -/
def fromFounder : Relatum → Nat
  | pool => 1
  | founder => 1
  | left => 0
  | right => 0
  | leftLeft => 0
  | leftRight => 0
  | rightLeft => 0
  | rightRight => 0
  | source => 0

/-- The left offspring takes one unit from itself and one from the pool. -/
def fromLeft : Relatum → Nat
  | pool => 1
  | founder => 0
  | left => 1
  | right => 0
  | leftLeft => 0
  | leftRight => 0
  | rightLeft => 0
  | rightRight => 0
  | source => 0

/-- The right offspring takes one unit from itself and one from the pool. -/
def fromRight : Relatum → Nat
  | pool => 1
  | founder => 0
  | left => 0
  | right => 1
  | leftLeft => 0
  | leftRight => 0
  | rightLeft => 0
  | rightRight => 0
  | source => 0

/-- The source takes one unit from itself. -/
def fromSource : Relatum → Nat
  | pool => 0
  | founder => 0
  | left => 0
  | right => 0
  | leftLeft => 0
  | leftRight => 0
  | rightLeft => 0
  | rightRight => 0
  | source => 1

/-- The founder gives one unit to each of its two offspring. -/
def toPair : Relatum → Nat
  | pool => 0
  | founder => 0
  | left => 1
  | right => 1
  | leftLeft => 0
  | leftRight => 0
  | rightLeft => 0
  | rightRight => 0
  | source => 0

/-- The left offspring gives one unit to each of its own two. -/
def toLeftPair : Relatum → Nat
  | pool => 0
  | founder => 0
  | left => 0
  | right => 0
  | leftLeft => 1
  | leftRight => 1
  | rightLeft => 0
  | rightRight => 0
  | source => 0

/-- The right offspring gives one unit to each of its own two. -/
def toRightPair : Relatum → Nat
  | pool => 0
  | founder => 0
  | left => 0
  | right => 0
  | leftLeft => 0
  | leftRight => 0
  | rightLeft => 1
  | rightRight => 1
  | source => 0

/-- The source gives one unit to the pool. -/
def toPool : Relatum → Nat
  | pool => 1
  | founder => 0
  | left => 0
  | right => 0
  | leftLeft => 0
  | leftRight => 0
  | rightLeft => 0
  | rightRight => 0
  | source => 0

def takeFirst : Relatum → Relatum → Nat
  | pool => fun _ => 0
  | founder => fromFounder
  | left => fun _ => 0
  | right => fun _ => 0
  | leftLeft => fun _ => 0
  | leftRight => fun _ => 0
  | rightLeft => fun _ => 0
  | rightRight => fun _ => 0
  | source => fromSource

def takeSecond : Relatum → Relatum → Nat
  | pool => fun _ => 0
  | founder => fun _ => 0
  | left => fromLeft
  | right => fromRight
  | leftLeft => fun _ => 0
  | leftRight => fun _ => 0
  | rightLeft => fun _ => 0
  | rightRight => fun _ => 0
  | source => fromSource

def giveFirst : Relatum → Relatum → Nat
  | pool => fun _ => 0
  | founder => toPair
  | left => fun _ => 0
  | right => fun _ => 0
  | leftLeft => fun _ => 0
  | leftRight => fun _ => 0
  | rightLeft => fun _ => 0
  | rightRight => fun _ => 0
  | source => toPool

def giveSecond : Relatum → Relatum → Nat
  | pool => fun _ => 0
  | founder => fun _ => 0
  | left => toLeftPair
  | right => toRightPair
  | leftLeft => fun _ => 0
  | leftRight => fun _ => 0
  | rightLeft => fun _ => 0
  | rightRight => fun _ => 0
  | source => toPool

def take : Nat → Relatum → Relatum → Nat
  | 0 => takeFirst
  | 1 => takeSecond
  | _ + 2 => fun _ _ => 0

def give : Nat → Relatum → Relatum → Nat
  | 0 => giveFirst
  | 1 => giveSecond
  | _ + 2 => fun _ _ => 0

def present : Nat → List Relatum
  | 0 => [founder, source]
  | 1 => [left, right, source]
  | _ + 2 => []

/-- At the first step the founder takes one unit from itself and one from the pool and gives one to
each offspring, and the source takes one from itself and gives one to the pool; at the second each offspring does the same for
its own two, and the source again transfers one from itself to the pool; nothing takes part after. -/
def flow : Flow Relatum Relatum where
  present := present
  take := take
  give := give

/-- The lineage's family of conditions: everything but the source. -/
def family : List Relatum :=
  [pool, founder, left, right, leftLeft, leftRight, rightLeft, rightRight]

/-- The flow balances the web at every step and on every relatum. -/
theorem balances : flow.Balances web
  | 0, pool => rfl
  | 0, founder => rfl
  | 0, left => rfl
  | 0, right => rfl
  | 0, leftLeft => rfl
  | 0, leftRight => rfl
  | 0, rightLeft => rfl
  | 0, rightRight => rfl
  | 0, source => rfl
  | 1, pool => rfl
  | 1, founder => rfl
  | 1, left => rfl
  | 1, right => rfl
  | 1, leftLeft => rfl
  | 1, leftRight => rfl
  | 1, rightLeft => rfl
  | 1, rightRight => rfl
  | 1, source => rfl
  | _ + 2, pool => rfl
  | _ + 2, founder => rfl
  | _ + 2, left => rfl
  | _ + 2, right => rfl
  | _ + 2, leftLeft => rfl
  | _ + 2, leftRight => rfl
  | _ + 2, rightLeft => rfl
  | _ + 2, rightRight => rfl
  | _ + 2, source => rfl

def kidsFirst : Relatum → List Relatum
  | pool => []
  | founder => [left, right]
  | left => []
  | right => []
  | leftLeft => []
  | leftRight => []
  | rightLeft => []
  | rightRight => []
  | source => []

def kidsSecond : Relatum → List Relatum
  | pool => []
  | founder => []
  | left => [leftLeft, leftRight]
  | right => [rightLeft, rightRight]
  | leftLeft => []
  | leftRight => []
  | rightLeft => []
  | rightRight => []
  | source => []

def kids : Nat → Relatum → List Relatum
  | 0 => kidsFirst
  | 1 => kidsSecond
  | _ + 2 => fun _ => []

/-- The founder, its two offspring, their four; each read by its offspring number. -/
def generations : Generations Relatum where
  first := [founder]
  kids := kids
  amount t p := (kids t p).length

/-- The generations are read by offspring number. -/
theorem number : Reproduction.Generations.ByNumber generations := fun _ _ => rfl

/-- An index for each relatum, to read lists of them as lists of numbers. -/
def index : Relatum → Nat
  | pool => 0
  | founder => 1
  | left => 2
  | right => 3
  | leftLeft => 4
  | leftRight => 5
  | rightLeft => 6
  | rightRight => 7
  | source => 8

/-- The third generation, `[leftLeft, leftRight, rightLeft, rightRight]`, lists no member twice. -/
theorem distinct_two : Distinct (generations.family 2) :=
  distinct_of_map (f := index) (steps_distinct 4 4)

/-- The fourth generation is empty. -/
theorem distinct_three : Distinct (generations.family 3) := trivial

/-- Each member of the third generation is in the family and stands at one at step `2`. -/
theorem stands_two : ∀ p, p ∈ generations.family 2 → p ∈ family ∧ 1 ≤ web.level 2 p
  | _, .head _ => ⟨.tail _ (.tail _ (.tail _ (.tail _ (.head _)))), Nat.le_refl 1⟩
  | _, .tail _ (.head _) => ⟨.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), Nat.le_refl 1⟩
  | _, .tail _ (.tail _ (.head _)) =>
    ⟨.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), Nat.le_refl 1⟩
  | _, .tail _ (.tail _ (.tail _ (.head _))) =>
    ⟨.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), Nat.le_refl 1⟩
  | _, .tail _ (.tail _ (.tail _ (.tail _ mem))) => nomatch mem

/-- Vacuously, each member of the empty fourth generation stands in the family. -/
theorem stands_three : ∀ p, p ∈ generations.family 3 → p ∈ family ∧ 1 ≤ web.level 3 p :=
  fun _ mem => nomatch (show _ ∈ ([] : List Relatum) from mem)

/-- Transmission lowers no offspring number at step `0`, the one step `t` with `t + 1 < 2`. -/
theorem unlowered : ∀ t, t + 1 < 2 → generations.loweredAt t = 0
  | 0, _ => rfl
  | t + 1, lt => absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ lt)) (Nat.not_succ_le_zero t)

/-- **The growth bound attained with equality.** On this flow, web and generations, every premise
of `exact_growth_within_inflow` and `growth_within_inflow` holds at `T = 2`, `m = 1`, `k = 2`, and
both conclusions hold with equality: `1 * (2 ^ 2 * 1) = 4 = 2 + (1 + 1)`, the starting stock of the
family two and one unit flowing in at each of the two steps, and in the ratio form
`1 * (2 ^ 2 * 1) = 1 ^ 2 * 4`. The source falls by the inflow at the first step: `inflow_within_beyond`
with `rest = [source]` holds with equality there. -/
theorem attains :
    2 * generations.size 0 ≤ generations.size 1 ∧
    (∀ t, t < 2 → flow.BalancesOn web family t) ∧
    1 * (2 ^ 2 * generations.size 0) =
      web.stock family 0 + total (steps 0 2) (flow.inflow family) ∧
    1 * (generations.size 1 ^ 2 * generations.size 0) =
      generations.size 0 ^ 2 * (web.stock family 0 + total (steps 0 2) (flow.inflow family)) ∧
    1 * (2 ^ 2 * generations.size 0) ≤
      web.stock family 0 + total (steps 0 2) (flow.inflow family) ∧
    web.stock [source] 1 + flow.inflow family 0 =
      web.stock [source] 0 + flow.inflow [source] 0 + flow.inflow (family ++ [source]) 0 :=
  ⟨Nat.le_refl 2, fun t _ => balances.on family t, rfl, rfl,
   LineageInflow.exact_growth_within_inflow number (Nat.le_refl 2) 2 unlowered
     (fun t _ => balances.on family t) distinct_two stands_two,
   rfl⟩

/-- **Past the bound, transmission lowers.** At `T = 3` every premise of `open_lineage_lowered`
holds at `m = 1` (the generation at `3` is empty; `1 ^ 3 * (2 + 2) = 4 < 8 = 1 * (2 ^ 3 * 1)`), so
the law finds a step `t` with `t + 1 < 3` at which transmission lowered offspring number by more
than selection and what transmission raised. -/
theorem lowered_by_three :
    ∃ t, t + 1 < 3 ∧ generations.concordAt t + generations.size t * generations.raisedAt t <
      generations.size t * generations.loweredAt t :=
  LineageInflow.open_lineage_lowered (L := flow) (W := web) (ds := family) (m := 1) number
    (fun t _ => balances.on family t) distinct_three stands_three (by decide)

section Gate

open SelectionHorizon

/-- The source is the sole non-drawer in the mixed founding generation. -/
def kind : Relatum → Bool
  | pool => true
  | founder => true
  | left => true
  | right => true
  | leftLeft => true
  | leftRight => true
  | rightLeft => true
  | rightRight => true
  | source => false

/-- Each listed child comes to stand by its parent's gift and has its parent's kind. -/
theorem child_facts (t : Nat) (p k : Relatum) (mk : k ∈ kids t p) :
    flow.DescendsAt web t k p ∧ kind k = kind p := by
  cases t with
  | zero =>
    cases p <;> first | exact absurd mk ListTests.not_mem_nil | skip
    rcases ListTests.mem_cons_iff.mp mk with rfl | tail
    · exact ⟨⟨.head _, Nat.le_refl 1, Nat.not_lt_zero _, Nat.le_refl 1⟩, rfl⟩
    · obtain rfl := ListTests.mem_singleton_iff.mp tail
      exact ⟨⟨.head _, Nat.le_refl 1, Nat.not_lt_zero _, Nat.le_refl 1⟩, rfl⟩
  | succ t =>
    cases t with
    | zero =>
      cases p <;> first | exact absurd mk ListTests.not_mem_nil | skip
      all_goals
        rcases ListTests.mem_cons_iff.mp mk with rfl | tail
        · refine ⟨⟨?_, Nat.le_refl 1, Nat.not_lt_zero _, Nat.le_refl 1⟩, rfl⟩
          first | exact .head _ | exact .tail _ (.head _)
        · obtain rfl := ListTests.mem_singleton_iff.mp tail
          refine ⟨⟨?_, Nat.le_refl 1, Nat.not_lt_zero _, Nat.le_refl 1⟩, rfl⟩
          first | exact .head _ | exact .tail _ (.head _)
    | succ t => exact absurd mk ListTests.not_mem_nil

/-- Extend the census by one childless non-drawing founder. -/
def mixed : Generations Relatum := { generations with first := [founder, source] }

/-- The founder's own standing meets gate one precisely at step zero. -/
theorem founder_met : ∀ t, 1 ≤ web.level t founder → t = 0
  | 0, _ => rfl
  | 1, met => absurd met (Nat.not_succ_le_zero _)
  | _ + 2, met => absurd met (Nat.not_succ_le_zero _)

/-- No formation gives to the founder at any step. -/
theorem founder_gated (t : Nat) (p : Relatum) (_ : p ∈ flow.present t)
    (gives : 0 < flow.give t p founder) :
    web.requires t p founder ∧ 1 ≤ web.need t p founder := by
  cases t with
  | zero => cases p <;> exact absurd gives (Nat.not_lt_zero _)
  | succ t => cases t <;> cases p <;> exact absurd gives (Nat.not_lt_zero _)

/-- Exactness holds on the sole met step, for both founding kinds.
Only the drawing founder needs to leave two children. -/
theorem mixed_course : DrawingCourse flow web mixed kind founder 0 1 1 0 := by
  apply LineageInflow.drawingCourse_of_exact_kind (G := mixed) (kind := kind)
    (S := 0) (c := founder) (m := 1) (d := 1) (R := 0)
    (fun _ _ => rfl) (fun t p k _ mk => (child_facts t p k mk).1)
    balances (fun _ _ _ _ _ => trivial) (fun _ _ _ _ req => req.elim) founder_gated
    (Nat.le_refl 1) (Nat.le_refl 1) (fun i p _ k mk => (child_facts (0 + i) p k mk).2)
  · intro p mp
    obtain rfl := ListTests.mem_singleton_iff.mp (show p ∈ [founder] from mp)
    exact Nat.le_refl 2
  · intro i met
    obtain h := founder_met _ met
    rw [h]
    intro p mp k mk
    rcases ListTests.mem_cons_iff.mp mp with rfl | tail
    · rcases ListTests.mem_cons_iff.mp mk with rfl | tail
      · rfl
      · obtain rfl := ListTests.mem_singleton_iff.mp tail; rfl
    · obtain rfl := ListTests.mem_singleton_iff.mp tail
      exact absurd mk ListTests.not_mem_nil
  · intro i met; rw [founder_met _ met]
    exact distinct_of_map (f := index) (steps_distinct 1 1)
  · intro i met; rw [founder_met _ met]
    intro p mp
    obtain rfl := ListTests.mem_singleton_iff.mp (show p ∈ [founder] from mp)
    exact Nat.le_refl 1
  · intro i met; rw [founder_met _ met]; exact Nat.le_refl 0

/-- Both kinds are present at the met step. The non-drawer has no offspring and the drawer has two. -/
theorem compared_founders : ComparedGroup mixed kind 0 mixed.first := by
  refine ⟨fun _ mp => mp, fun _ mp => (ListTests.mem_filter_iff.mp mp).1,
    ⟨source, .tail _ (.head _), rfl⟩, ?_⟩
  intro q mq hq p mp hp
  rcases ListTests.mem_cons_iff.mp mq with rfl | tail
  · exact absurd hq Bool.noConfusion
  · obtain rfl := ListTests.mem_singleton_iff.mp tail
    rcases ListTests.mem_cons_iff.mp mp with rfl | tail
    · exact Nat.zero_lt_succ _
    · obtain rfl := ListTests.mem_singleton_iff.mp tail
      exact absurd hp Bool.noConfusion

/-- In this mixed census selection favours drawing at step zero, the gate fails at step one,
and the same course certifies the named kind's drain. Calls both landed laws. -/
theorem selected_and_drained :
    FavoursDrawing mixed kind 0 mixed.first ∧
    (∀ k, web.level (1 + k) founder < 1) ∧
    (WhatLasts.DrawGate.mk founder 1
      (0 + firstDrawStep (drawersAt mixed kind 0).length 1 (0 + 1)) 1).DrainedBy flow web kind := by
  have acting : flow.Acting web := fun _ _ _ _ _ => trivial
  have dependent : web.Dependent := fun _ _ _ _ req => req.elim
  have verdict := selected_draw_ends mixed_course balances acting dependent founder_gated
    (Nat.succ_pos 0) (fun _ => mixed.first) (fun i met => by rw [founder_met _ met]; exact compared_founders)
  have crossing : crossingStep web mixed kind founder 0 1 1 0 1 = 1 := rfl
  rw [crossing] at verdict
  exact ⟨verdict.2.1 0 (Nat.le_refl 1), fun k => (verdict.2.2.2 k).1,
    WhatLasts.drainedBy_of_drawingCourse mixed_course balances acting dependent founder_gated (Nat.succ_pos 0)⟩

/-- Give every participant the pool as a requirement of one unit. -/
def dependentWeb : Web Relatum Relatum := { web with
  active := fun t _ => 1 ≤ level t pool
  requires := fun _ _ c => c = pool
  need := fun _ _ _ => 1 }

/-- All the hypotheses of the all-member exactness obstruction coexist here. The pool meets
its gate at steps zero and one. Offspring number is lowered at the second met step. -/
theorem exactness_fails_while_met :
    (1 ≤ dependentWeb.level 1 pool ∧ generations.loweredAt 1 = 8) ∧
    ¬ ∀ i, 1 ≤ dependentWeb.level (0 + i) pool →
      Exact (generations.family (0 + i)) (generations.kids (0 + i))
        (generations.amount (0 + i)) (generations.amount (0 + i + 1)) := by
  refine ⟨⟨Nat.le_refl 1, rfl⟩, ?_⟩
  apply LineageInflow.exact_number_not_kept_while_met (L := flow) (W := dependentWeb) (d := 1) (R := 1)
    number (fun t p k _ mk => (child_facts t p k mk).1) balances
  · intro t p _ present _
    cases t with
    | zero => exact Nat.le_refl 1
    | succ t => cases t with
      | zero => exact Nat.le_refl 1
      | succ t => exact absurd present ListTests.not_mem_nil
  · exact fun _ _ active _ req => req ▸ active
  · exact fun _ _ _ _ => ⟨rfl, Nat.le_refl 1⟩
  · exact Nat.le_refl 1
  · exact Nat.le_refl 1
  · intro p mp; obtain rfl := ListTests.mem_singleton_iff.mp mp; exact Nat.le_refl 2
  · intro i met
    rw [Nat.zero_add] at met ⊢
    cases i with
    | zero => exact distinct_of_map (f := index) (steps_distinct 1 1)
    | succ i => cases i with
      | zero => exact distinct_of_map (f := index) (steps_distinct 2 2)
      | succ i => exact absurd met (Nat.not_succ_le_zero _)
  · intro i met
    rw [Nat.zero_add] at met ⊢
    cases i with
    | zero =>
      intro p mp; obtain rfl := ListTests.mem_singleton_iff.mp mp; exact Nat.le_refl 1
    | succ i => cases i with
      | zero =>
        intro p mp
        rcases ListTests.mem_cons_iff.mp mp with rfl | tail
        · exact Nat.le_refl 1
        · obtain rfl := ListTests.mem_singleton_iff.mp tail; exact Nat.le_refl 1
      | succ i => exact absurd met (Nat.not_succ_le_zero _)
  · intro i met
    rw [Nat.zero_add] at met ⊢
    cases i with
    | zero => exact Nat.le_refl 1
    | succ i => cases i with
      | zero => exact Nat.le_refl 1
      | succ i => exact absurd met (Nat.not_succ_le_zero _)
  · exact fun _ _ _ => ⟨rfl, Nat.le_refl 1⟩

end Gate

end Doubling

/-! ## W3a: without upkeep, a lossless relay outlasts the stock -/

namespace Lossless

/-- One formation takes one unit from the one condition and gives one back, at every step. -/
def flow : Flow Unit Unit where
  present _ := [()]
  take _ _ _ := 1
  give _ _ _ := 1

def web : Web Unit Unit where
  level _ _ := 1
  active _ _ := True
  requires _ _ _ := False
  need _ _ _ := 0
  draws _ _ _ := False

def census : Generations Unit where
  first := [()]
  kids _ p := [p]
  amount _ _ := 0

/-- The census lists the one formation at every step. -/
theorem family_eq : ∀ t, census.family t = [()]
  | 0 => rfl
  | t + 1 => (congrArg (fun l => l.flatMap fun p => [p]) (family_eq t)).trans
      (SelectionShift.flatMap_singleton _)

/-- **`upkeep` is needed in `outnumbering_within_stock`.** At every step: balance on `[()]`, the one
member listed once and taking part, no inflow, and `0 + 1 ≤ 1 * size`; but the member draws
nothing (its residue is zero), and at `T = 2` the law's conclusion at `d = 1`, `I = 0`, `e = 1`
fails: `1 + 2 * 1 ≤ 1` does not hold. -/
theorem needs_upkeep :
    (∀ t, flow.BalancesOn web [()] t ∧ Distinct (census.family t) ∧
      (∀ p, p ∈ census.family t → p ∈ flow.present t) ∧ flow.inflow [()] t ≤ 0 ∧
      0 + 1 ≤ 1 * census.size t ∧ flow.residue [()] t () = 0) ∧
    ¬ web.stock [()] 2 + 2 * 1 ≤ web.stock [()] 0 :=
  ⟨fun t => ⟨fun _ _ => rfl,
     Eq.subst (motive := fun l => Distinct l) (family_eq t).symm
       (show Distinct [()] from ⟨(fun mem => nomatch mem), trivial⟩),
     fun _ _ => .head _, Nat.le_refl 0,
     Nat.le_of_eq ((congrArg (fun l => 1 * List.length l) (family_eq t)).symm), rfl⟩,
   fun h => Nat.not_succ_le_zero 1 (Nat.le_of_succ_le_succ (show 3 ≤ 1 from h))⟩

end Lossless

/-! ## W3c: a lineage that returns to its source outlasts the two stocks -/

namespace Recycling

/-- The member and the feeder. -/
inductive Former where
  | member
  | feeder

/-- The lineage's own condition and the source. -/
inductive Cond where
  | own
  | source

open Former Cond

/-- The member takes one unit from its own condition; the feeder one from the source. -/
def take : Former → Cond → Nat
  | member, own => 1
  | member, source => 0
  | feeder, own => 0
  | feeder, source => 1

/-- The member gives one unit to the source; the feeder one to the member's own condition. -/
def give : Former → Cond → Nat
  | member, own => 0
  | member, source => 1
  | feeder, own => 1
  | feeder, source => 0

def flow : Flow Former Cond where
  present _ := [member, feeder]
  take _ := take
  give _ := give

def required : Former → Cond
  | member => own
  | feeder => source

def web : Web Former Cond where
  level _ _ := 1
  active _ _ := True
  requires _ f c := c = required f
  need _ _ _ := 1
  draws _ _ _ := False

def census : Generations Former where
  first := [member]
  kids _ p := [p]
  amount _ _ := 0

/-- The census lists the member at every step. -/
theorem family_eq : ∀ t, census.family t = [member]
  | 0 => rfl
  | t + 1 => (congrArg (fun l => l.flatMap fun p => [p]) (family_eq t)).trans
      (SelectionShift.flatMap_singleton _)

/-- The flow balances on every family of conditions at every step: each condition is given one and has one taken. -/
theorem balances (cs : List Cond) (t : Nat) : flow.BalancesOn web cs t
  | own, _ => rfl
  | source, _ => rfl

/-- No generation lists the member twice. -/
theorem distinct (t : Nat) : Distinct (census.family t) :=
  Eq.subst (motive := fun l => Distinct l) (family_eq t).symm
    (show Distinct [member] from ⟨(fun mem => nomatch mem), trivial⟩)

/-- The member takes part at every step and draws one unit from `[own]`. -/
theorem upkeep (t : Nat) : ∀ p, p ∈ census.family t →
    p ∈ flow.present t ∧ 1 ≤ flow.residue [own] t p :=
  fun p mp => match p, Eq.subst (motive := fun l => p ∈ l) (family_eq t) mp with
    | member, _ => ⟨.head _, Nat.le_refl 1⟩
    | feeder, mem => nomatch mem

/-- The two families together gain nothing at any step: each formation gives them what it takes. -/
theorem closed (t : Nat) : flow.GainlessOn ([own] ++ [source]) t
  | member, _ => Nat.le_refl 1
  | feeder, _ => Nat.le_refl 1

/-- **`oneWay` is needed in `members_within_two_stocks`, and the return is attained.** At every
step: both families balanced on, the one member listed once, taking part and drawing one from
`[own]`, the two together gaining nothing; but the member gives the source one unit and takes
nothing from it, and at `T = 1` the conclusion of `members_within_two_stocks` at `d = 1`,
`1 + 1 + 1 ≤ 1 + 1`, fails. At `T = 3` the member-steps, three, exceed the two stocks, two, and
`return_of_outlasting` names the member's return. -/
theorem needs_oneWay :
    (∀ t, flow.BalancesOn web [own] t ∧ flow.BalancesOn web [source] t ∧
      Distinct (census.family t) ∧
      (∀ p, p ∈ census.family t → p ∈ flow.present t ∧ 1 ≤ flow.residue [own] t p) ∧
      flow.GainlessOn ([own] ++ [source]) t ∧
      total [source] (flow.take t member) < total [source] (flow.give t member)) ∧
    ¬ web.stock [own] 1 + web.stock [source] 1 + 1 * total (steps 0 1) census.size ≤
      web.stock [own] 0 + web.stock [source] 0 :=
  ⟨fun t => ⟨balances [own] t, balances [source] t, distinct t, upkeep t, closed t, Nat.le_refl 1⟩,
   fun h => Nat.not_succ_le_self 2 h⟩

/-- **The return named.** At `T = 3` the member-steps, three, exceed the two stocks, two; `return_of_outlasting` finds a step and a member of the census giving the source more than it takes from it. -/
theorem returns :
    ∃ t p, t < 3 ∧ p ∈ census.family t ∧
      total [source] (flow.take t p) < total [source] (flow.give t p) :=
  by
    obtain ⟨t, p, _, lt, mp, gave⟩ := LineageInflow.return_of_outlasting
      (L := flow) (W := web) (G := census) (d := 1) (S := 0) (T := 3)
      (fun t _ _ => balances [own] t) (fun t _ _ => balances [source] t)
      (fun t _ _ => distinct t) (fun t p _ _ => upkeep t p) (fun t _ _ => closed t) (by decide)
    exact ⟨t, p, lt, mp, gave⟩

/-- The two formations exhaust this world. Both consume their required condition at every step.
After two steps, the finite closed-list renewal theorem gives a loop in time reaching either
formation. The alternative of living off stored stock is excluded by the constant levels. -/
theorem loop_reaches_member (f : Former) (t : Nat) (late : 2 ≤ t) :
    ∃ g s s', g ∈ [member, feeder] ∧ t ≤ s + 2 ∧ s' ≤ t ∧
      WhatLasts.LoopInTime flow web [member, feeder] g s s' ∧
      «所闭» (WhatLasts.FeedsBefore flow web [member, feeder]) (g, s') (f, t) := by
  have listed : ∀ p : Former, p ∈ [member, feeder]
    | member => .head _
    | feeder => .tail _ (.head _)
  have closedList : flow.FedClosed web (fun p => p ∈ [member, feeder]) := fun _ p _ _ => listed p
  have consumes (p : Former) (k : Nat) : web.requires k p (required p) ∧ p ∈ flow.present k ∧
      0 < flow.take k p (required p) := by cases p <;> exact ⟨rfl, listed _, Nat.le_refl 1⟩
  have renewal := WhatLasts.renew_or_store (T := 0) (N := t) required closedList
    (fun p _ k _ => balances [required p] (0 + k))
    (fun p _ k _ => consumes p (0 + k)) 0 f (listed f) t late (Nat.le_of_eq (Nat.zero_add t).symm)
  rcases renewal with ⟨g, _, k, _, _, _, _, falls⟩ | loop
  · exact absurd falls (Nat.not_succ_le_self 1)
  · exact loop

/-- The same stocks, flow and census with no required condition. -/
def withoutNeeds : Web Former Cond := { web with requires := fun _ _ _ => False }

/-- The three member-steps still exceed both opening stocks and the member still returns
to the source. With no required condition there is no first feeding edge of any loop. -/
theorem returns_without_loop :
    (∀ t, flow.BalancesOn withoutNeeds [own] t ∧ flow.BalancesOn withoutNeeds [source] t ∧
      Distinct (census.family t) ∧
      (∀ p, p ∈ census.family t → p ∈ flow.present t ∧ 1 ≤ flow.residue [own] t p) ∧
      flow.GainlessOn ([own] ++ [source]) t) ∧
    withoutNeeds.stock [own] 0 + withoutNeeds.stock [source] 0 < 1 * total (steps 0 3) census.size ∧
    (∃ t p, t < 3 ∧ p ∈ census.family t ∧ total [source] (flow.take t p) < total [source] (flow.give t p)) ∧
    ∀ members f s s', ¬ WhatLasts.LoopInTime flow withoutNeeds members f s s' := by
  refine ⟨fun t => ⟨balances _ t, balances _ t, distinct t, upkeep t, closed t⟩,
    (by decide), returns, ?_⟩
  intro members f s s' loop
  obtain ⟨_, edge⟩ := «及之首步» loop
  obtain ⟨_, required, _, _⟩ := edge.2.2.2.2
  exact required

end Recycling

end LineageInflowCases

end Becoming
