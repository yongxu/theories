import Becoming.FoundedWholes
import Becoming.NeededParts

/-!
# A founding hidden in the totals and a handover with two dates

On the web of `WhatLasts.TwoPairs`, switch from two internal partner exchanges to one four-member
ring. Each formation still takes one unit from its condition, and each condition still receives one.

* `Founded.founds` proves founding of the two pairs, closure before the switch, resident conservation,
  directed member reach afterwards and failure of closure of a single post-switch pair.
  `Founded.unseen` proves that the permanent-pairs control never founds under the same grouping.
  All its singleton-whole fields agree pointwise with those of the switched flow.
* At four singleton labels the step before the switch has resident deficits and future reach between
  every two members, yet its own interval has two disconnected pairs (`Founded.singles_across_not_one`).
  In a separate course each singleton first renews itself, then every inhabited proper side
  receives a ring gift from outside (`Founded.four_founders`). For the two-pair course,
  `Founded.listed_from_founding` lists the common whole from step S+1 and proves balance there.
* In the ring, actual dependence across coexists with an admissible alternative to the outside
  class for consumer a on [a] (`Founded.depends_not_needing`). Capping the resident partner at zero makes the outside
  class necessary, with either member individually dispensable (`Founded.needs_capped_class`).
* A second flow gains outside giving across step zero, retains resident cover at one and loses it
  across one (`Handover.course`). An actual drawing flow exists on both two-step windows. The active
  own alternative is active at step 1 on both windows and lapses at step 2 (`Handover.need_changes`).

The observation comparison concerns presence, takes and gifts at the singleton-whole scale on the
same web. The two flows differ in the identities of the individual donors. No axiom.
-/

namespace Becoming.FoundedWholes

open FiniteCycles
open NeededParts

local instance instDecidableMemFoundedWholesCases [DecidableEq α] (a : α) (xs : List α) : Decidable (a ∈ xs) := decideMem a xs

abbrev PairMember := Bool × Bool
abbrev pairs : List Bool := [true, false]
abbrev oneCond (d : Bool) : List Bool := [d]
abbrev pairCond (d : Bool) : List PairMember := [(d, true), (d, false)]
abbrev sideOf (x : PairMember) : Bool := x.1
abbrev a : PairMember := (true, true)
abbrev b : PairMember := (true, false)
abbrev c : PairMember := (false, true)
abbrev d₀ : PairMember := (false, false)
abbrev whole (_ : PairMember) : Unit := ()
abbrev Wd := WhatLasts.TwoPairs.web
abbrev basePair := WhatLasts.TwoPairs.flow

namespace Founded
def across (x : PairMember) : PairMember := (!x.1, if x.1 then x.2 else !x.2)
private def ringGift (x z : PairMember) : Nat := if z = across x then 1 else 0

def flow (S : Nat) : Flow PairMember PairMember :=
  ⟨basePair.present, basePair.take, fun t => if t ≤ S then basePair.give t else ringGift⟩

/-- Through S the entire gift function is the original pair permutation. -/
private theorem beforeGift {t S : Nat} (h : t ≤ S) : (flow S).give t = basePair.give t := if_pos h

/-- After S the gift function circulates around the four members. -/
private theorem afterGift {t S : Nat} (h : S < t) : (flow S).give t = ringGift := if_neg (Nat.not_le_of_gt h)

/-- On either side of the switch each condition receives one unit. -/
private theorem unitGiven (S t : Nat) (z : PairMember) : (flow S).given t z = 1 := by
  unfold Flow.given
  cases Nat.decLe t S with
  | isTrue h => rw [beforeGift h]; exact (WhatLasts.TwoPairs.amounts t z).2
  | isFalse h =>
    rw [afterGift (Nat.lt_of_not_ge h)]
    rcases z with ⟨p, m⟩
    cases p <;> cases m <;> rfl

/-- The switched flow balances on the two-pair web at every step and condition. -/
private theorem balance (S : Nat) : (flow S).Balances Wd := by
  intro t z
  change 1 + basePair.taken t z = 1 + (flow S).given t z
  rw [(WhatLasts.TwoPairs.amounts t z).1, unitGiven]

/-- Each condition of a pair has an active resident requirer, and a resident actively takes. -/
private theorem pairUse (S t : Nat) (p : Bool) : (flow S).UsedBy Wd sideOf p (pairCond p) t := by
  constructor
  · intro z hz
    refine ⟨z, ?_, trivial, rfl⟩
    exact (mem_cons_cases hz).elim (fun eq => eq ▸ rfl) (fun m => (ListTests.mem_singleton_iff.mp m) ▸ rfl)
  · refine ⟨(p, true), rfl, trivial, WhatLasts.TwoPairs.listed _, ?_⟩
    cases p <;> exact Nat.zero_lt_one

/-- Before switching, closure of each pair is inherited from the original pair flow. -/
private theorem closedBefore {S t : Nat} (h : t ≤ S) (p : Bool) :
    (flow S).FedClosedAt Wd (fun x => sideOf x = p) t := by
  rintro x y hx ⟨_, z, req, mem, gift⟩
  rw [beforeGift h] at gift
  exact WhatLasts.TwoPairs.pair_closed p x y hx ⟨t, rfl, z, req, mem, gift⟩

/-- Any positive stretch ending by S + 1 has separately closed, used, balanced pairs with constant
stock. -/
private theorem oldStretch (S T n : Nat) (pos : 0 < n) (early : T + n ≤ S + 1) :
    (flow S).LastsApart Wd sideOf pairs pairCond T n := by
  exact ⟨fun p _ t ht => closedBefore (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (between_of_mem_steps ht).2 early)) p,
    fun p _ t _ => pairUse S t p, fun p _ t _ => (balance S).on _ t,
    fun _ _ => Nat.lt_add_of_pos_right pos⟩

/-- On every positive post-switch interval each pair depends across through its two conditions. -/
private theorem dependentAfter {S U m : Nat} (after : S < U) (pos : 0 < m) (p : Bool) :
    (flow S).DependsAcross Wd sideOf p (pairCond p) U m := by
  refine ⟨fun t _ => pairUse S t p, fun t _ => (balance S).on _ t, ?_, Nat.lt_add_of_pos_right pos⟩
  intro t ht
  unfold Flow.givenBy
  rw [afterGift (Nat.lt_of_lt_of_le after (steps_mem ht))]
  cases p <;> exact Nat.succ_pos 1

/-- The pairs live as one on every positive post-switch stretch. -/
private theorem newStretch {S U m : Nat} (after : S < U) (pos : 0 < m) :
    (flow S).LiveAsOne Wd sideOf pairs pairCond U m :=
  liveAsOne_of_two (fun _ _ _ g _ _ => ListTests.mem_bools (sideOf g))
    (dependentAfter after pos true) (dependentAfter after pos false)

/-- After the switch, each member feeds its successor at that step. -/
private theorem ringEdge {S U : Nat} (after : S < U) (g : PairMember) :
    (flow S).FedBy Wd (across g, U) (g, U) := by
  refine ⟨rfl, across g, rfl, WhatLasts.TwoPairs.listed _, ?_⟩
  rw [afterGift after]
  unfold ringGift
  rw [if_pos rfl]
  exact Nat.zero_lt_one

/-- Going back around the four ring edges reaches every member from any member. -/
private theorem around {P : PairMember → Prop} (pass : ∀ g, P (across g) → P g)
    {x : PairMember} (hx : P x) (y : PairMember) : P y := by
  have seed : P a := by
    rcases x with ⟨p, m⟩
    cases p <;> cases m
    · exact pass a (pass c (pass b hx))
    · exact pass a hx
    · exact pass a (pass c hx)
    · exact hx
  rcases y with ⟨p, m⟩
  cases p <;> cases m
  · exact pass d₀ seed
  · exact pass c (pass b (pass d₀ seed))
  · exact pass b (pass d₀ seed)
  · exact seed

/-- From every post-switch start each member lies within every other member's feeding closure. -/
private theorem reachAfter {S U : Nat} (after : S < U) (x y : PairMember) :
    (flow S).WithinFeedingFrom Wd U x y := by
  intro P closed hx
  exact around (fun g h => closed _ _ h ⟨U, Nat.le_refl _, ringEdge after g⟩) hx y

/-- For every switch S, the balanced, acting, taking ring on the dependent two-pair web has closed
fibres through S, a first cross gift, funded family exports, and a founding on every positive
post-switch window from the initial stretch. All four members reach each other afterwards, while a
single label depends across and lacks closure. -/
theorem founds (S : Nat) :
    (flow S).Balances Wd ∧ (flow S).Acting Wd ∧ (flow S).Taking Wd ∧ Wd.Dependent ∧
    ComesToBe ((flow S).GivesAt a c) S ∧ Wd.requires (S + 1) c c ∧
    (∀ t, t ≤ S → ∀ p, (flow S).FedClosedAt Wd (fun x => sideOf x = p) t) ∧
    (∀ t x, x ∈ (flow S).present t → ∀ p, sideOf x = p →
      total (pairCond p ++ pairCond (!p)) ((flow S).give t x) ≤
        total (pairCond p) ((flow S).take t x)) ∧
    (∀ U m, S < U → 0 < m → (flow S).FoundedAcross Wd sideOf pairs pairCond 0 (S + 1) U m) ∧
    (∀ U, S < U → ∀ x y, (flow S).WithinFeedingFrom Wd U x y) ∧
    (∀ U m, S < U → 0 < m →
      (flow S).DependsAcross Wd sideOf true (pairCond true) U m ∧
      OneOn [true] ((flow S).PartFedByOn Wd sideOf (fun t => t ∈ steps U m)) ∧
      ¬ (flow S).FedClosedAt Wd (fun x => sideOf x ∈ [true]) U) := by
  have beginning : ComesToBe ((flow S).GivesAt a c) S := by
    constructor
    · rintro ⟨_, gift⟩
      rw [beforeGift (Nat.le_refl S)] at gift
      exact Nat.lt_irrefl 0 gift
    · refine ⟨WhatLasts.TwoPairs.listed _, ?_⟩
      rw [afterGift (Nat.lt_succ_self S)]
      exact Nat.zero_lt_one
  refine ⟨balance S, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => ⟨trivial, trivial⟩,
    fun _ _ _ _ _ => Nat.le_refl 1, beginning, rfl, fun _ => closedBefore, ?_, ?_, fun _ => reachAfter, ?_⟩
  · intro t x _ p eq
    subst p
    cases Nat.decLe t S with
    | isTrue h => rw [beforeGift h]; rcases x with ⟨p, m⟩; cases p <;> cases m <;> exact Nat.le_refl _
    | isFalse h => rw [afterGift (Nat.lt_of_not_ge h)]; rcases x with ⟨p, m⟩; cases p <;> cases m <;> exact Nat.le_refl _
  · intro U m after pos
    exact ⟨Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) after, oldStretch S 0 (S + 1) (Nat.succ_pos _) (Nat.le_of_eq (Nat.zero_add _)), newStretch after pos⟩
  · intro U m after pos
    refine ⟨dependentAfter after pos true, fun x hx y hy => ?_, ?_⟩
    · have eq := (ListTests.mem_singleton_iff.mp hx).trans (ListTests.mem_singleton_iff.mp hy).symm
      rw [eq]
      exact «所闭之自反» _ _
    · intro closed
      have e : (flow S).FedBy Wd (a, U) (d₀, U) := ringEdge after d₀
      exact Bool.noConfusion (ListTests.mem_singleton_iff.mp (closed a d₀ (.head _) e))

/-- For any switch, member presence and takes, condition totals given and all singleton-whole flow
fields agree with the permanent pairs. The pairs never found under these labels, while the switched
course founds on the adjacent single steps. -/
theorem unseen (S : Nat) :
    (∀ t, (flow S).present t = basePair.present t) ∧
    (∀ t x z, (flow S).take t x z = basePair.take t x z) ∧
    (∀ t z, (flow S).given t z = basePair.given t z) ∧
    (∀ t, ((flow S).wholes whole [()]).present t = (basePair.wholes whole [()]).present t) ∧
    (∀ t z, ((flow S).wholes whole [()]).take t () z = (basePair.wholes whole [()]).take t () z ∧
      ((flow S).wholes whole [()]).give t () z = (basePair.wholes whole [()]).give t () z) ∧
    (∀ T n U m, ¬ basePair.FoundedAcross Wd sideOf pairs pairCond T n U m) ∧
    (flow S).FoundedAcross Wd sideOf pairs pairCond S 1 (S + 1) 1 := by
  refine ⟨fun _ => rfl, fun _ _ _ => rfl, fun t z => (unitGiven S t z).trans (WhatLasts.TwoPairs.amounts t z).2.symm,
    fun _ => rfl, ?_, ?_, ⟨Nat.le_refl _, oldStretch _ _ _ Nat.zero_lt_one (Nat.le_refl _), newStretch (Nat.lt_succ_self S) Nat.zero_lt_one⟩⟩
  · intro t z
    refine ⟨rfl, ?_⟩
    have coarse (L : Flow PairMember PairMember) :
        (L.wholes whole [()]).give t () z = L.given t z :=
      Flow.wholes_given (ws := [()]) ⟨ListTests.not_mem_nil, trivial⟩ (fun _ _ => .head _) z
    exact (coarse _).trans (((unitGiven S t z).trans (WhatLasts.TwoPairs.amounts t z).2.symm).trans (coarse _).symm)
  · rintro T n U m ⟨_, _, live⟩
    obtain ⟨t, _, f, g, hf, diff, _, edge⟩ := (live.across true (.head _)).fed_across
    exact diff (WhatLasts.TwoPairs.pair_closed true f g hf ⟨t, edge⟩)

/-- On step zero of the switch at zero each singleton depends across and the four labels are
closed. Future edges connect all members, but their one-step relation leaves the two original pairs
apart. -/
theorem singles_across_not_one :
    (∀ x, (flow 0).DependsAcross Wd id x [x] 0 1) ∧
    (flow 0).FedClosedAt Wd (fun x => x ∈ WhatLasts.TwoPairs.all) 0 ∧
    (∀ x y, (flow 0).WithinFeedingFrom Wd 0 x y) ∧
    ¬ OneOn WhatLasts.TwoPairs.all ((flow 0).PartFedByOn Wd id (fun t => t ∈ steps 0 1)) := by
  refine ⟨?_, fun _ g _ _ => WhatLasts.TwoPairs.listed g, ?_, ?_⟩
  · intro x
    refine ⟨?_, fun t _ => (balance 0).on _ t, ?_, Nat.lt_succ_self _⟩
    · intro t _
      refine ⟨fun z hz => ⟨x, rfl, trivial, ListTests.mem_singleton_iff.mp hz⟩,
        x, rfl, trivial, WhatLasts.TwoPairs.listed _, ?_⟩
      rcases x with ⟨p, m⟩; cases p <;> cases m <;> exact Nat.zero_lt_one
    · intro t ht
      have eq : t = 0 := ListTests.mem_singleton_iff.mp ht
      subst t
      rcases x with ⟨p, m⟩; cases p <;> cases m <;> exact Nat.zero_lt_one
  · intro x y
    exact Flow.WithinFeedingFrom.earlier (Nat.zero_le 1) (reachAfter (S := 0) (U := 1) Nat.zero_lt_one x y)
  · intro one
    have bad := one a (WhatLasts.TwoPairs.listed _) c (WhatLasts.TwoPairs.listed _) (fun x => sideOf x = true)
    apply Bool.noConfusion (bad ?_ rfl)
    rintro _ _ inside ⟨_, _, f, g, rfl, ⟨t, ht, edge⟩, rfl⟩
    have eq : t = 0 := ListTests.mem_singleton_iff.mp ht
    subst t
    exact closedBefore (Nat.le_refl 0) true f g inside edge

/-- At zero every member returns its own unit. From one on it feeds its successor in the ring. -/
def fourFlow : Flow PairMember PairMember :=
  { basePair with give := fun t => match t with | 0 => basePair.take 0 | _ + 1 => ringGift }

/-- Four singleton fibres self-renew at zero and found on every positive window from one on.
For every inhabited proper side, the family of its own conditions has zero outside takes and
positive outside giving. This supplies the larger-side premise as well as the singleton deficits. -/
theorem four_founders (U m : Nat) (later : 1 ≤ U) (pos : 0 < m) :
    fourFlow.FoundedAcross Wd id WhatLasts.TwoPairs.all (fun x => [x]) 0 1 U m ∧
    ∀ side, Side WhatLasts.TwoPairs.all side →
      let p := fun x : PairMember => decide (x ∈ side)
      total (steps U m) (fourFlow.takenAcross p true side) = 0 ∧
        0 < total (steps U m) (fourFlow.givenAcross p true side) := by
  have bal : fourFlow.Balances Wd := by
    rintro (_ | t) ⟨p, b⟩ <;> cases p <;> cases b <;> rfl
  have useAt (x : PairMember) (t : Nat) : fourFlow.UsedBy Wd id x [x] t := by
    refine ⟨fun z hz => ⟨x, rfl, trivial, ListTests.mem_singleton_iff.mp hz⟩,
      x, rfl, trivial, WhatLasts.TwoPairs.listed _, ?_⟩
    rcases x with ⟨p, b⟩; cases p <;> cases b <;> exact Nat.zero_lt_one
  have old : fourFlow.LastsApart Wd id WhatLasts.TwoPairs.all (fun x => [x]) 0 1 := by
    refine ⟨?_, fun x _ t _ => useAt x t, fun _ _ t _ => bal.on _ t, fun _ _ => Nat.lt_succ_self _⟩
    rintro _ _ t ht x y hx ⟨_, z, req, _, gift⟩
    obtain rfl : t = 0 := ListTests.mem_singleton_iff.mp ht
    change z = x at req
    subst z
    change 0 < (if x = y then 1 else 0) at gift
    exact if h : x = y then h ▸ hx else by rw [if_neg h] at gift; exact (Nat.lt_irrefl _ gift).elim
  have cuts (side : List PairMember) (split : Side WhatLasts.TwoPairs.all side) :
      let p := fun x : PairMember => decide (x ∈ side)
      total (steps U m) (fourFlow.takenAcross p true side) = 0 ∧
        0 < total (steps U m) (fourFlow.givenAcross p true side) := by
    let p := fun x : PairMember => decide (x ∈ side)
    have connected : OneOn WhatLasts.TwoPairs.all (fun x y => x = across y) := by
      intro x _ y _ P closed hx
      exact around (P := P) (fun g h => closed (across g) g h
        ⟨WhatLasts.TwoPairs.listed _, WhatLasts.TwoPairs.listed _, rfl⟩) hx y
    obtain ⟨_, g, inside, _, outside, rfl⟩ := (oneOn_iff_crosses _ _).mp connected side split
    constructor
    · apply total_eq_zero
      intro t _
      apply total_eq_zero
      intro f _
      change (if p f = true then 0 else total side (fourFlow.take t f)) = 0
      exact if h : p f = true then if_pos h else by
        rw [if_neg h]
        apply total_eq_zero
        intro z hz
        exact if_neg (show z ≠ f from fun eq => h (decide_eq_true (eq ▸ hz)))
    · have ht : U ∈ steps U m := steps_of_within (Nat.le_refl _) (Nat.lt_add_of_pos_right pos)
      apply total_pos_of_mem ht
      apply total_pos_of_mem (WhatLasts.TwoPairs.listed g)
      change 0 < (if p g = true then 0 else total side (fourFlow.give U g))
      rw [if_neg (show p g ≠ true from fun h => outside (of_decide_eq_true h))]
      apply total_pos_of_mem inside
      cases U with
      | zero => exact (Nat.not_succ_le_zero _ later).elim
      | succ u => change 0 < (if across g = across g then 1 else 0); rw [if_pos rfl]; exact Nat.zero_lt_one
  refine ⟨⟨later, old, ?_⟩, cuts⟩
  apply liveAsOne_of_short_sides ⟨a, WhatLasts.TwoPairs.listed _⟩
    (fun _ _ _ g _ _ => WhatLasts.TwoPairs.listed g)
  · intro x _
    refine ⟨fun t _ => useAt x t, fun t _ => bal.on _ t, ?_, Nat.lt_add_of_pos_right pos⟩
    intro t ht
    have late := Nat.le_trans later (steps_mem ht)
    cases t with
    | zero => exact (Nat.not_succ_le_zero _ late).elim
    | succ t => rcases x with ⟨p, b⟩; cases p <;> cases b <;> exact Nat.zero_lt_one
  · intro side split _
    refine ⟨side, fun t _ => bal.on side t, fun _ _ z hz => ⟨z, hz, rfl⟩, ?_⟩
    apply (net_import_iff (fun t (_ : t ∈ steps U m) => bal.on side t)).mp
    obtain ⟨zero, gift⟩ := cuts side split
    rw [zero]
    exact gift

/-- List the single common whole from the switch's successor onwards. Its flow then balances
on every family, with acting and taking at any reading of need. -/
theorem listed_from_founding (S : Nat) (nd : Nat → Unit → PairMember → Nat) :
    let roster := fun t => if S < t then [()] else []
    let coarse := (flow S).wholesAlong whole roster
    (flow S).FoundedAcross Wd sideOf pairs pairCond S 1 (S + 1) 1 ∧
    (∀ t, () ∈ coarse.present t ↔ S < t) ∧
    (∀ t, S < t → ∀ cs, coarse.BalancesOn (Wd.wholesWith whole nd) cs t) ∧
    coarse.Acting (Wd.wholesWith whole nd) ∧ coarse.Taking (Wd.wholesWith whole nd) := by
  let roster := fun t => if S < t then [()] else []
  have course := founds S
  refine ⟨(unseen S).2.2.2.2.2.2, ?_, ?_, Flow.wholes_acting course.2.1, Flow.wholes_taking course.2.2.1⟩
  · intro t
    change () ∈ (if S < t then [()] else []) ↔ S < t
    exact if h : S < t then by rw [if_pos h]; exact ⟨fun _ => h, fun _ => .head _⟩
      else by rw [if_neg h]; exact ⟨fun m => (ListTests.not_mem_nil m).elim, fun yes => (h yes).elim⟩
  · intro t late cs
    have listed : roster t = [()] := if_pos late
    apply (Flow.wholesAlong_balancesOn_iff (ws := roster) (by rw [listed]; exact ⟨ListTests.not_mem_nil, trivial⟩)
      (fun _ _ => listed ▸ List.Mem.head _) ).mpr ((balance S).on cs t)

abbrev feeders : List PairMember := [b, c, d₀]
abbrev others : List PairMember := [c, d₀]
def cap (_ : Nat) (x : PairMember) : Nat := if sideOf x then 0 else 1

local instance instDecidableWdActive (t : Nat) (x : PairMember) : Decidable (Wd.active t x) := isTrue trivial

/-- With the resident alternative capped at zero, the ring draws through a and stays within the
listed capacities after the switch for at least two steps. -/
private theorem feasibleRing {S U n : Nat} (after : S < U) (long : 2 ≤ n) :
    Flow.FedOnlyWithin Wd cap [a] (· ∈ feeders) U n (flow S) ∧
    Flow.DrawsPast [a] U n (flow S, Wd) a := by
  refine ⟨⟨⟨fun t _ _ => (balance S).on _ t, fun _ _ _ _ _ => trivial, ?_⟩, ?_⟩,
    long, fun _ _ _ => ⟨trivial, WhatLasts.TwoPairs.listed _, Nat.zero_lt_one⟩⟩
  · intro t x z hz _ gift
    obtain rfl := ListTests.mem_singleton_iff.mp hz
    rcases x with ⟨p, m⟩
    cases p <;> cases m
    · exact .tail _ (.tail _ (.head _))
    · exact .tail _ (.head _)
    · exact .head _
    · cases Nat.decLe t S with
      | isTrue h => rw [beforeGift h] at gift; exact (Nat.lt_irrefl 0 gift).elim
      | isFalse h => rw [afterGift (Nat.lt_of_not_ge h)] at gift; exact (Nat.lt_irrefl 0 gift).elim
  · intro t lo _
    refine ⟨⟨by decide, by decide, by decide, ListTests.not_mem_nil, trivial⟩, ?_⟩
    intro x _
    rw [afterGift (Nat.lt_of_lt_of_le after lo)]
    rcases x with ⟨p, m⟩
    cases p <;> cases m <;> first | exact Nat.le_refl _ | exact Nat.zero_le _

/-- After the switch on any stretch of length at least two, the true pair depends across and the
ring is an admissible capped drawing flow at a, although the outside pair is unnecessary among
uncapped alternatives. -/
theorem depends_not_needing (S U n : Nat) (after : S < U) (long : 2 ≤ n) :
    (flow S).DependsAcross Wd sideOf true (pairCond true) U n ∧
    Flow.FedOnlyWithin Wd cap [a] (· ∈ feeders) U n (flow S) ∧
    Flow.DrawsPast [a] U n (flow S, Wd) a ∧
    ¬ NeedsOf Wd [a] feeders U n a others := by
  obtain ⟨fed, draws⟩ := feasibleRing after long
  refine ⟨dependentAfter after (Nat.lt_of_lt_of_le (by decide : 0 < 2) long) true, fed, draws, ?_⟩
  intro needs
  obtain ⟨t, _, _, _, only⟩ := (needs_part_iff_alone (W := Wd) (c₀ := a) (.head []) (k₀ := b)
    (by decide : ¬ a ∈ feeders) (show b ∈ feeders from .head _) (fun _ _ _ => trivial) long).mp needs
  exact (by decide : ¬ b ∈ others) (only b (.head _) trivial)

/-- On every post-switch stretch of length at least two the admissible ring draws past stock at a,
the class of two outside feeders is necessary at the displayed capacities, and neither outside
singleton is necessary. -/
theorem needs_capped_class (S U n : Nat) (after : S < U) (long : 2 ≤ n) :
    Flow.FedOnlyWithin Wd cap [a] (· ∈ feeders) U n (flow S) ∧
    Flow.DrawsPast [a] U n (flow S, Wd) a ∧
    NeedsCapped Wd cap [a] feeders U n a others ∧
    (∀ h, h ∈ others → ¬ NeedsCapped Wd cap [a] feeders U n a [h]) := by
  obtain ⟨fed, draws⟩ := feasibleRing after long
  have criterion (B : List PairMember) := needs_part_iff_capacity_short (W := Wd) (cap := cap)
    (B := B) (T := U) (cs := [a]) ⟨ListTests.not_mem_nil, trivial⟩ (c₀ := a) (.head [])
    (ks := feeders) ⟨by decide, by decide, ListTests.not_mem_nil, trivial⟩
    (by decide : ¬ a ∈ feeders) (fun _ _ _ => trivial) long
  refine ⟨fed, draws, (criterion others).mpr ⟨U, Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide : 0 < 2) long), ?_⟩, ?_⟩
  · exact Nat.zero_lt_one
  · intro h mem needed
    obtain ⟨t, _, _, bad⟩ := (criterion [h]).mp needed
    rcases mem_cons_cases mem with eq | rest
    · subst h; exact Nat.lt_irrefl 1 bad
    · obtain rfl := ListTests.mem_singleton_iff.mp rest
      exact Nat.lt_irrefl 1 bad
end Founded

namespace Handover
def flow : Flow PairMember Bool :=
  ⟨fun _ => WhatLasts.TwoPairs.all, fun _ x z => if x = (z, true) then 1 else 0,
   fun t x z => match t with
     | 0 => if x = (z, false) then 1 else 0
     | 1 => (if x = (z, false) then 1 else 0) + (if x = (!z, true) then 1 else 0)
     | _ + 2 => if x = (!z, true) then 1 else 0⟩
def web : Web PairMember Bool :=
  ⟨fun t _ => match t with | 0 => 1 | 1 => 1 | _ + 2 => 2, fun t x => x.2 = true ∨ t < 2,
   fun _ x z => x = (z, true), fun _ _ _ => 1, fun _ x z => x = (z, true)⟩

/-- The handover flow balances both conditions at every step, including the rise across step one. -/
private theorem balance : flow.Balances web := by
  intro t z
  cases t with
  | zero => cases z <;> rfl
  | succ t => cases t <;> cases z <;> rfl

/-- Early donors are active, and from step two every positive donor is a consumer. -/
private theorem acting : flow.Acting web := by
  intro t x z _ gift
  cases t with
  | zero => exact .inr (by decide)
  | succ t =>
    cases t with
    | zero => exact .inr (by decide)
    | succ k =>
      change 0 < (if x = (!z, true) then 1 else 0) at gift
      cases decEq x (!z, true) with
      | isTrue eq => exact .inl (congrArg Prod.snd eq)
      | isFalse no => rw [if_neg no] at gift; exact (Nat.lt_irrefl _ gift).elim

/-- Only the active consumer takes, on exactly the condition it draws on. -/
private theorem taking : flow.Taking web := by
  intro t x z _ pos
  change 0 < (if x = (z, true) then 1 else 0) at pos
  cases decEq x (z, true) with
  | isTrue eq => exact ⟨.inl (congrArg Prod.snd eq), eq⟩
  | isFalse no => rw [if_neg no] at pos; exact (Nat.lt_irrefl _ pos).elim

/-- Each label's active consumer requires and takes its sole condition at every step. -/
private theorem useAt (t : Nat) (p : Bool) : flow.UsedBy web sideOf p [p] t := by
  refine ⟨fun z hz => ⟨(p, true), rfl, .inl rfl, ?_⟩, (p, true), rfl, .inl rfl, WhatLasts.TwoPairs.listed _, ?_⟩
  · rw [ListTests.mem_singleton_iff.mp hz]
    rfl
  · cases p <;> exact Nat.zero_lt_one

/-- In the balanced, acting, taking handover on a dependent web, both parts last apart on step
zero. Each gains outside giving across zero, still covers at one, loses cover across one, and lives
as one with its partner on every positive stretch starting at two or later. -/
theorem course :
    flow.Balances web ∧ flow.Acting web ∧ flow.Taking web ∧ web.Dependent ∧
    flow.LastsApart web sideOf pairs oneCond 0 1 ∧
    (∀ p, flow.FedBy web ((p, true), 1) ((!p, true), 1) ∧
      flow.givenBy sideOf p [p] 1 = flow.takenOwn sideOf p [p] 1 ∧
      CeasesToBe (fun t => flow.takenOwn sideOf p [p] t ≤ flow.givenBy sideOf p [p] t) 1 ∧
      ComesToBe (fun t => 0 < flow.givenAcross sideOf p [p] t) 0) ∧
    (∀ U m, 2 ≤ U → 0 < m → flow.FoundedAcross web sideOf pairs oneCond 0 1 U m) := by
  have old : flow.LastsApart web sideOf pairs oneCond 0 1 := by
    refine ⟨?_, fun p _ t _ => useAt t p, fun _ _ t _ => balance.on _ t, fun _ _ => Nat.lt_succ_self _⟩
    intro p _ t ht x y hx edge
    obtain rfl : t = 0 := ListTests.mem_singleton_iff.mp ht
    obtain ⟨_, z, req, _, gift⟩ := edge
    change x = (z, true) at req
    subst x
    have eq : y = (z, false) := by
      cases decEq y (z, false) with
      | isTrue h => exact h
      | isFalse h => change 0 < (if y = (z, false) then 1 else 0) at gift; rw [if_neg h] at gift; exact (Nat.lt_irrefl _ gift).elim
    exact eq ▸ hx
  refine ⟨balance, acting, taking, ?_, old, ?_, ?_⟩
  · intro t _ _ z _
    cases t with
    | zero => exact Nat.le_refl 1
    | succ t => cases t <;> first | exact Nat.le_refl 1 | exact (by decide : 1 ≤ 2)
  · intro p
    refine ⟨⟨rfl, p, rfl, WhatLasts.TwoPairs.listed _, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    all_goals cases p <;> first | rfl | exact Nat.zero_lt_one | exact Nat.le_refl _ | exact Nat.not_succ_le_zero _ | exact Nat.lt_irrefl 0
  · intro U m late pos
    have dep (p : Bool) : flow.DependsAcross web sideOf p [p] U m := by
      refine ⟨fun t _ => useAt t p, fun t _ => balance.on _ t, ?_, ?_⟩
      · intro t ht
        obtain ⟨j, rfl⟩ := le_dest (Nat.le_trans late (steps_mem ht))
        rw [Nat.add_comm 2 j]
        cases p <;> exact Nat.zero_lt_one
      · obtain ⟨j, rfl⟩ := le_dest late
        rw [Nat.add_comm 2 j, Nat.add_right_comm j 2 m]
        exact Nat.lt_add_of_pos_right pos
    exact ⟨Nat.le_trans (by decide : 1 ≤ 2) late, old, liveAsOne_of_two (fun _ _ _ g _ _ => ListTests.mem_bools _) (dep true) (dep false)⟩

local instance instDecidableWebActive (t : Nat) (x : PairMember) : Decidable (web.active t x) :=
  inferInstanceAs (Decidable (x.2 = true ∨ t < 2))

/-- For either consumer, both two-step windows admit the actual drawing flow. The outside consumer
gives in the first window while an own alternative remains, and is necessary in the second when the
own renewer lapses. -/
theorem need_changes (p : Bool) :
    let ks : List PairMember := [(p, false), (!p, true)]
    let B : List PairMember := [(!p, true)]
    Flow.FedOnlyOn web [p] (· ∈ ks) 0 2 flow ∧ Flow.DrawsPast [p] 0 2 (flow, web) (p, true) ∧
    Flow.GivesWithin [p] 0 2 (flow, web) (!p, true) ∧ ¬ NeedsOf web [p] ks 0 2 (p, true) B ∧
    Flow.FedOnlyOn web [p] (· ∈ ks) 1 2 flow ∧ Flow.DrawsPast [p] 1 2 (flow, web) (p, true) ∧
    NeedsOf web [p] ks 1 2 (p, true) B := by
  let ks : List PairMember := [(p, false), (!p, true)]
  let B : List PairMember := [(!p, true)]
  have fed (T : Nat) : Flow.FedOnlyOn web [p] (· ∈ ks) T 2 flow := by
    refine ⟨fun t _ _ => balance.on _ t, acting, ?_⟩
    intro t x z hz _ gift
    have same := ListTests.mem_singleton_iff.mp hz
    subst z
    rcases x with ⟨side, m⟩
    cases t with
    | zero => cases p <;> cases side <;> cases m <;> first | exact .head _ | exact .tail _ (.head _) | exact (Nat.lt_irrefl 0 gift).elim
    | succ t =>
      cases t <;> cases p <;> cases side <;> cases m <;> first | exact .head _ | exact .tail _ (.head _) | exact (Nat.lt_irrefl 0 gift).elim
  have draws T (below : web.stock [p] T < 2) : Flow.DrawsPast [p] T 2 (flow, web) (p, true) := by
    exact ⟨below, fun _ _ _ => ⟨.inl rfl, WhatLasts.TwoPairs.listed _, by cases p <;> exact Nat.zero_lt_one⟩⟩
  have outside : ¬ (p, true) ∈ ks := by cases p <;> decide
  have crit (T : Nat) (low : web.stock [p] T < 2) := needs_part_iff_alone (W := web) (cs := [p]) (c₀ := p)
    (.head []) (ks := ks) (B := B) (T := T) outside (show (p, false) ∈ ks from .head _)
    (fun _ _ _ => Or.inl rfl) low
  refine ⟨fed 0, draws 0 (Nat.lt_succ_self 1), ⟨1, by decide, by decide, WhatLasts.TwoPairs.listed _, ?_⟩,
    ?_, fed 1, draws 1 (Nat.lt_succ_self 1), (crit 1 (Nat.lt_succ_self 1)).mpr ?_⟩
  · cases p <;> exact Nat.zero_lt_one
  · intro needed
    obtain ⟨t, _, early, _, only⟩ := (crit 0 (Nat.lt_succ_self 1)).mp needed
    have wrong := ListTests.mem_singleton_iff.mp (only (p, false) (.head _) (.inr early))
    exact Bool.noConfusion (congrArg Prod.snd wrong)
  · refine ⟨2, by decide, by decide, .inr ?_, ?_⟩
    · rintro ⟨z, _, fall⟩
      exact Nat.lt_irrefl 2 fall
    · intro h mem active
      rcases mem_cons_cases mem with eq | tail
      · subst h
        exact active.elim (fun no => (Bool.noConfusion no)) (fun no => (Nat.lt_irrefl 2 no).elim)
      · exact tail
end Handover

end Becoming.FoundedWholes
